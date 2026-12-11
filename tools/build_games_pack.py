#!/usr/bin/env python3
"""
build_games_pack.py - builds the games pack that SGS OS downloads when you open Games.

  python tools/build_games_pack.py init  editable-source.html    one time: saves your current games as games-src/base-pack.json
  python tools/build_games_pack.py check                         looks for mistakes in games-src/add.txt and remove.txt
  python tools/build_games_pack.py build [--out dist]            writes games-pack.json and games-pack.meta.json into dist/

You normally only edit these files (everything else is automatic):
  games-src/add.txt      one line per game to add
  games-src/remove.txt   one line per game (or group of games) to hide
  games-src/html/        self-contained .html games you want stored inside the pack

Needs Python 3.8 or newer and nothing else (no packages).
"""
import argparse
import base64
import gzip
import hashlib
import json
import re
import sys
from datetime import datetime, timezone
from pathlib import Path
from urllib.parse import urlparse

FORMAT = 1
CATALOG, ADDED = "tg-catalog", "sgs-added-games"
URL_SOURCE = "SGS OS"           # the library (group) your add.txt games appear in
HTML_SOURCE = "SGS OS"           # same library for games stored inside the pack
# Links on these sites are plain game files that SGS OS fetches and runs itself; any other link opens as a normal page.
FETCH_HOSTS = {"cdn.jsdelivr.net", "fastly.jsdelivr.net", "gcore.jsdelivr.net", "testingcf.jsdelivr.net",
               "raw.githubusercontent.com", "rawcdn.githack.com", "raw.githack.com"}
MB = 1048576


class Problem(Exception):
    pass


def gz64(data):
    return base64.b64encode(gzip.compress(data, 9, mtime=0)).decode("ascii")   # mtime=0 so the same input always gives the same output


def un64(text):
    return gzip.decompress(base64.b64decode(text))


def dump(obj):
    return json.dumps(obj, ensure_ascii=False, separators=(",", ":")).encode("utf-8")


# ---------------------------------------------------------------- game ids (the SGS-XXXX-XXXX ids shown on each game in SGS OS)
JS_SPACE = " \t\n\r\x0b\x0c\xa0\u1680\u2000\u2001\u2002\u2003\u2004\u2005\u2006\u2007\u2008\u2009\u200a\u2028\u2029\u202f\u205f\u3000\ufeff"
ID_ALPHABET = "0123456789ABCDEFGHJKMNPQRSTVWXYZ"
ID_RE = re.compile(r"^(?:SGS-)?([0-9A-Z]{4})-([0-9A-Z]{4})$")


def _imul(a, b):
    return (a * b) & 0xFFFFFFFF


def _h53(text):
    """The same hash SGS OS uses (it works on 16-bit text units, so emoji count as two)."""
    raw = text.encode("utf-16-le", "surrogatepass")
    h1, h2 = 0xDEADBEEF, 0x41C6CE57
    for i in range(0, len(raw), 2):
        ch = raw[i] | (raw[i + 1] << 8)
        h1 = _imul(h1 ^ ch, 2654435761)
        h2 = _imul(h2 ^ ch, 1597334677)
    h1 = _imul(h1 ^ (h1 >> 16), 2246822507)
    h1 ^= _imul(h2 ^ (h2 >> 13), 3266489909)
    h2 = _imul(h2 ^ (h2 >> 16), 2246822507)
    h2 ^= _imul(h1 ^ (h1 >> 13), 3266489909)
    return 4294967296 * (h2 & 2097151) + h1


def game_id(library, name, link):
    n = _h53("|".join([library, name, link])) % 1099511627776
    code = ""
    for _ in range(8):
        code = ID_ALPHABET[n % 32] + code
        n //= 32
    return "SGS-" + code[:4] + "-" + code[4:]


def entry_id(entry, kind):
    """The id SGS OS will show for this entry. kind is 'catalog' or 'added'."""
    name = str(entry.get("name") or "").strip(JS_SPACE)
    lib = str(entry.get("source") if entry.get("source") is not None else "")
    if kind == "catalog" and entry.get("extra"):
        link = str(entry["extra"])
    elif kind == "catalog" and entry.get("arcadeId"):
        link = str(entry["arcadeId"])
    else:
        link = str(entry.get("url") or "")
    if not link:   # SGS OS falls back to its own internal id here; these entries are not playable and are never shown
        link = "t:%s:%s" % (lib, entry["id"] if entry.get("id") is not None else name)
    return game_id(lib, name, link)


def parse_ids(text):
    """'SGS-ABCD-1234, EFGH-5678' -> ({'SGS-ABCD-1234', 'SGS-EFGH-5678'}, [bad pieces])"""
    ids, bad = set(), []
    for piece in re.split(r"[,\s]+", text.strip()):
        if not piece:
            continue
        m = ID_RE.match(piece.upper())
        if m:
            ids.add("SGS-%s-%s" % (m.group(1), m.group(2)))
        else:
            bad.append(piece)
    return ids, bad


def slug(text):
    return re.sub(r"[^a-z0-9]+", "-", text.lower()).strip("-")[:40] or "game"


def unique(base, taken):
    out, n = base, 2
    while out in taken:
        out = "%s-%d" % (base, n)
        n += 1
    taken.add(out)
    return out


# ---------------------------------------------------------------- add.txt / remove.txt
def parse_add(text, html_dir):
    """One game per line:  Name | https://link | optional cover image | optional fetch/direct
                           Name | html:file.html | optional cover image"""
    urls, embeds, errors = [], [], []
    for n, line in enumerate(text.splitlines(), 1):
        s = line.strip().lstrip("\ufeff")
        if not s or s.startswith("#"):
            continue
        parts = [p.strip() for p in s.split("|")]
        if len(parts) < 2 or len(parts) > 4 or (parts[0] == "" or parts[1] == ""):
            errors.append((n, "use  Name | link  (a link is needed after the | )"))
            continue
        name, target = parts[0], parts[1]
        img = parts[2] if len(parts) > 2 else ""
        mode = parts[3].lower() if len(parts) > 3 else ""
        if len(name) > 100:
            errors.append((n, "the name is too long (100 characters is the most)"))
        elif img and not re.match(r"(?i)^(https?://|data:image/)", img):
            errors.append((n, "the cover image must be a link starting with https://"))
        elif mode not in ("", "fetch", "direct"):
            errors.append((n, "the last part can only be 'fetch' or 'direct'"))
        elif target.lower().startswith("html:"):
            fname = target[5:].strip()
            path = html_dir / fname
            if not fname or "/" in fname or "\\" in fname or ".." in fname:
                errors.append((n, "write just a file name after html:  (for example  html:my-game.html)"))
            elif Path(fname).suffix.lower() not in (".html", ".htm"):
                errors.append((n, "stored games must be .html files"))
            elif not path.is_file():
                errors.append((n, "the file %s is not in games-src/html/" % fname))
            else:
                embeds.append({"name": name, "file": path, "fname": fname, "img": img})
        elif re.match(r"(?i)^https://[^\s/]+", target) and not re.search(r"\s", target):
            urls.append({"name": name, "url": target, "img": img, "mode": mode})
        else:
            errors.append((n, "the link must start with https://  (or use html:file.html)"))
    return urls, embeds, errors


def parse_remove(text):
    """One rule per line:  a game name | re:pattern | url:text | id:SGS-XXXX-XXXX, SGS-... | ex: ids (with a blank name before the |)"""
    rules, errors, keep = [], [], None
    for n, line in enumerate(text.splitlines(), 1):
        s = line.strip().lstrip("\ufeff")
        if not s or s.startswith("#"):
            continue
        low = s.lower()
        m = re.match(r"(?i)^(?:all)?\s*\|\s*ex\s*:(.*)$", s)
        if m:                                          # blank name = all games;  | ex: ids  = all EXCEPT these
            ids, bad = parse_ids(m.group(1))
            if bad or not ids:
                errors.append((n, "after ex: write the game ids to keep, separated by commas (they look like SGS-ABCD-1234)" + (", not '%s'" % bad[0] if bad else "")))
            else:
                keep = (keep or set()) | ids
        elif low.startswith("id:"):
            ids, bad = parse_ids(s[3:])
            if bad or not ids:
                errors.append((n, "after id: write game ids separated by commas (they look like SGS-ABCD-1234)" + (", not '%s'" % bad[0] if bad else "")))
            else:
                rules.append(("id", ids))
        elif low.startswith("re:"):
            try:
                rules.append(("re", re.compile(s[3:].strip(), re.I)))
            except re.error as e:
                errors.append((n, "that pattern is not valid (%s)" % e))
        elif low.startswith("url:"):
            val = s[4:].strip().casefold()
            if len(val) < 3:
                errors.append((n, "url: needs at least 3 characters"))
            else:
                rules.append(("url", val))
        elif "|" in s:
            errors.append((n, "a | line must start with a blank name and then ex:  for example   | ex: SGS-ABCD-1234"))
        else:
            rules.append(("name", s.casefold()))
    return rules, keep, errors


def is_removed(entry, rules, keep, kind):
    name = str(entry.get("name") or "").strip().casefold()
    url = str(entry.get("url") or "")
    url = "" if url.startswith("data:") else url.casefold()
    gid = None
    if keep is not None or any(k == "id" for k, _ in rules):
        gid = entry_id(entry, kind)
    if keep is not None and gid not in keep:
        return True
    for kind_, val in rules:
        if kind_ == "name" and name == val:
            return True
        if kind_ == "re" and val.search(str(entry.get("name") or "")):
            return True
        if kind_ == "url" and url and val in url:
            return True
        if kind_ == "id" and gid in val:
            return True
    return False


# ---------------------------------------------------------------- commands
def cmd_init(a):
    src = Path(a.src)
    html = Path(a.html).read_text(encoding="utf-8")
    blobs = {}
    for m in re.finditer(r'<script id="([^"]+)" type="application/octet-stream">([A-Za-z0-9+/=\s]*)</script>', html):
        blobs[m.group(1)] = re.sub(r"\s", "", m.group(2))
    for need in (CATALOG, ADDED):
        if need not in blobs:
            raise Problem("%s does not contain the game data (%s). Use the full SGS OS html file." % (a.html, need))
    for k, v in blobs.items():
        try:
            un64(v)
        except Exception as e:
            raise Problem("the data block %s is damaged (%s)" % (k, e))
    (src / "html").mkdir(parents=True, exist_ok=True)
    (src / "base-pack.json").write_bytes(dump({"format": FORMAT, "blobs": blobs}))
    for fname, body in (("add.txt", ADD_TEMPLATE), ("remove.txt", REMOVE_TEMPLATE), ("html/README.txt", HTML_README)):
        p = src / fname
        if not p.exists():
            p.write_text(body, encoding="utf-8")
    print("Saved %d game data blocks to %s (%.1f MB)." % (len(blobs), src / "base-pack.json", (src / "base-pack.json").stat().st_size / MB))
    print("Created add.txt, remove.txt and html/ (left alone if they already existed).")


def make_pack(src, out_dir, write):
    base_path = src / "base-pack.json"
    if not base_path.is_file():
        raise Problem("games-src/base-pack.json is missing. Run the init step first (see the guide).")
    base = json.loads(base_path.read_text(encoding="utf-8"))
    if base.get("format") != FORMAT:
        raise Problem("base-pack.json is from a different version of this tool")
    blobs = dict(base["blobs"])
    catalog = json.loads(un64(blobs[CATALOG]))
    added = json.loads(un64(blobs[ADDED]))
    n_cat, n_add = len(catalog), len(added)

    def read(name):
        p = src / name
        return p.read_text(encoding="utf-8") if p.is_file() else ""

    rules, keep, e1 = parse_remove(read("remove.txt"))
    urls, embeds, e2 = parse_add(read("add.txt"), src / "html")
    errs = [("remove.txt", n, m) for n, m in e1] + [("add.txt", n, m) for n, m in e2]
    if errs:
        raise Problem("Please fix these first:\n" + "\n".join("  %s line %d: %s" % e for e in errs))

    notes = []
    wanted = set(keep or set())
    for kind_, val in rules:
        if kind_ == "id":
            wanted |= val
    if wanted:
        existing = {entry_id(e, "catalog") for e in catalog} | {entry_id(e, "added") for e in added}
        for missing in sorted(wanted - existing):
            notes.append("the id %s does not match any game (check it for typing mistakes)" % missing)
        if keep is not None and not (keep & existing):
            raise Problem("None of the ids after  | ex:  match a game, so this would remove EVERY game. Check the ids in remove.txt.")
    catalog = [e for e in catalog if not is_removed(e, rules, keep, "catalog")]
    added = [e for e in added if not is_removed(e, rules, keep, "added")]
    gone = (n_cat - len(catalog)) + (n_add - len(added))
    if keep is not None:
        notes.append("ex: kept %d of the %d games that were there (everything else was removed)" % (len(catalog) + len(added), n_cat + n_add))

    names = {str(e.get("name") or "").strip().casefold() for e in catalog + added}
    ids = {str(e.get("id")) for e in added}
    blob_ids = set(blobs)
    for u in urls:
        if u["name"].casefold() in names:
            notes.append("'%s' was already in the list, so it will appear twice" % u["name"])
        names.add(u["name"].casefold())
        entry = {"name": u["name"], "source": URL_SOURCE, "id": unique(slug(u["name"]), ids), "url": u["url"]}
        host = (urlparse(u["url"]).hostname or "").lower()
        if u["mode"] == "fetch" or (u["mode"] == "" and host in FETCH_HOSTS):
            entry["fetch"] = True
        if u["img"]:
            entry["img"] = u["img"]
        added.append(entry)
    for e in embeds:
        if e["name"].casefold() in names:
            notes.append("'%s' was already in the list, so it will appear twice" % e["name"])
        names.add(e["name"].casefold())
        data = e["file"].read_bytes()
        if len(data) > 5 * MB:
            notes.append("%s is %.1f MB, which makes everyone's first download bigger" % (e["fname"], len(data) / MB))
        blob_id = unique("usr-" + slug(Path(e["fname"]).stem), blob_ids)
        blobs[blob_id] = gz64(data)
        catalog.append({"name": e["name"], "url": "", "image": e["img"], "source": HTML_SOURCE, "kind": "extra",
                        "extra": blob_id, "filename": e["fname"], "id": "u-" + blob_id[4:]})
    if gone or embeds:
        blobs[CATALOG] = gz64(dump(catalog))
    if gone or urls:
        blobs[ADDED] = gz64(dump(added))

    digest = hashlib.sha256(json.dumps(blobs, sort_keys=True, separators=(",", ":")).encode()).hexdigest()[:16]
    pack_bytes = dump({"format": FORMAT, "hash": digest, "count": len(blobs), "blobs": blobs})
    meta = {"format": FORMAT, "hash": digest, "size": len(pack_bytes), "count": len(blobs),
            "games": len(catalog) + len(added), "built": datetime.now(timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ")}
    old = out_dir / "games-pack.meta.json"
    if old.is_file():
        try:
            prev = json.loads(old.read_text(encoding="utf-8"))
            if prev.get("hash") == digest:
                meta["built"] = prev.get("built", meta["built"])    # nothing changed: keep the old build time
        except ValueError:
            pass
    if write:
        out_dir.mkdir(parents=True, exist_ok=True)
        (out_dir / "games-pack.json").write_bytes(pack_bytes)
        old.write_text(json.dumps(meta, indent=2) + "\n", encoding="utf-8")
    print("Games in the pack: %d  (%d from the main catalog, %d added by link)" % (meta["games"], len(catalog), len(added)))
    print("This run: +%d added by link, +%d stored in the pack, -%d removed" % (len(urls), len(embeds), gone))
    for n in notes:
        print("Note: " + n)
    print("Pack size: %.1f MB   version: %s" % (len(pack_bytes) / MB, digest))
    if len(pack_bytes) > 20 * MB:
        print("WARNING: bigger than 20 MB. jsDelivr will not serve it (GitHub Raw still does). Remove some stored games.")
    if len(pack_bytes) > 90 * MB:
        print("WARNING: close to GitHub's 100 MB file limit.")
    return meta


ADD_TEMPLATE = """# Games to add. One game per line. Lines starting with # are just notes and are ignored.
#
#   Name | link to the game
#   Name | link to the game | link to a cover picture (optional)
#   Name | html:my-game.html | link to a cover picture (optional)
#
# Use html:file.html for a game file you put in the games-src/html folder: it is stored inside the pack.
# Links must start with https://  and the name cannot contain the | character.
# Links on jsDelivr or GitHub raw sites run inside SGS OS; other links open as a normal page.
# (To force one way, add  | fetch  or  | direct  as a 4th part, leaving the cover picture part empty if you do not have one.)
#
# Every game you add here shows up in the SGS OS library in the Games window.
#
# Examples (delete the # to turn one on):
#   My Cool Game | https://example.com/my-cool-game/
#   Another Game | https://cdn.jsdelivr.net/gh/someone/their-repo@main/game.html | https://example.com/cover.png
#   Stored Game | html:stored-game.html
"""
REMOVE_TEMPLATE = """# Games to hide. One rule per line. Lines starting with # are just notes and are ignored.
#
#   Game Name              hides every game with exactly that name (capital letters do not matter)
#   re:pattern             hides every game whose name matches the pattern, for example  re:zombie
#   url:text               hides every game whose link contains that text, for example  url:badsite.com
#   id:SGS-ABCD-1234       hides one exact game. Use the game id shown under the game in SGS OS (click it to copy).
#                          Several at once:  id:SGS-ABCD-1234, SGS-EFGH-5678
#   | ex: SGS-ABCD-1234, SGS-EFGH-5678
#                          "all except": a blank name, then a |, then ex: and the ids to KEEP. Every other game
#                          that was there before is removed. Games you add in add.txt are not affected.
#
# Examples (delete the # to turn one on):
#   Some Game I Do Not Want
#   re:^test
#   url:example-bad-host.com
#   id:SGS-ABCD-1234
"""
HTML_README = "Put self-contained .html game files here, then add a line to games-src/add.txt like:\n  My Game | html:my-game.html\nThe file name must match exactly.\n"


def main(argv=None):
    ap = argparse.ArgumentParser(description="Builds the SGS OS games pack.")
    sub = ap.add_subparsers(dest="cmd", required=True)
    p = sub.add_parser("init", help="one time: save the games inside your current SGS OS html file")
    p.add_argument("html")
    p.add_argument("--src", default="games-src")
    p = sub.add_parser("check", help="look for mistakes in add.txt and remove.txt")
    p.add_argument("--src", default="games-src")
    p = sub.add_parser("build", help="write games-pack.json and games-pack.meta.json")
    p.add_argument("--src", default="games-src")
    p.add_argument("--out", default="dist")
    a = ap.parse_args(argv)
    try:
        if a.cmd == "init":
            cmd_init(a)
        elif a.cmd == "check":
            make_pack(Path(a.src), Path("dist"), False)
            print("No mistakes found.")
        else:
            make_pack(Path(a.src), Path(a.out), True)
            print("Done. Files are in %s/" % a.out)
    except Problem as e:
        print("\nERROR: %s" % e, file=sys.stderr)
        return 1
    return 0


if __name__ == "__main__":
    sys.exit(main())
