#!/usr/bin/env python3
"""Resolve the Lean names of the side-by-side cards and write them as JSON.

Usage: python3 site/scripts/resolve-cards.py [--rev REV] <out.json> <cards.toml>...

Each TOML file names Markdown tables (file and first header cell) and gives, for each row
of that table, the RFC sections and the Lean names of the row. The script:

  1. checks that the table exists and that each `match` string starts the first cell of
     its row, in the same order and with the same number of rows,
  2. finds each Lean name in the Lean files under `roots` (a declaration whose last name
     component is the given name; the name must be unique),
  3. writes the file, the lines, the docstring and the statement (up to `:=`) of each name,
     and a GitHub link to the lines at REV.

REV defaults to `git rev-parse HEAD`. The script exits with 1 if a check fails.
"""

import json
import re
import subprocess
import sys
import tomllib
from pathlib import Path

REPO_URL = "https://github.com/Beneficial-AI-Foundation/ref-impl-simulation"
ROOT = Path(__file__).resolve().parents[2]

DECL = re.compile(
    r"^\s*(?:@\[[^\]]*\]\s*)*(?:(?:private|protected|noncomputable|partial|unsafe)\s+)*"
    r"(?:theorem|lemma|def|abbrev|structure|instance|opaque|axiom)\s+([^\s(:{\[]+)"
)


def table_rows(md_path, header):
    """The first cells of the body rows of the table whose first header cell is `header`."""
    lines = md_path.read_text().splitlines()
    for i, line in enumerate(lines):
        cells = [c.strip() for c in line.strip().strip("|").split("|")]
        if line.startswith("|") and cells and cells[0] == header:
            rows = []
            for row in lines[i + 2:]:
                if not row.startswith("|"):
                    break
                rows.append(row.strip().strip("|").split("|")[0].strip())
            return rows
    return None


def index_decls(roots):
    """Map each last name component to the list of (path, line) of its declarations."""
    index = {}
    for root in roots:
        for path in sorted((ROOT / root).rglob("*.lean")):
            if ".lake" in path.parts:
                continue
            for n, line in enumerate(path.read_text().splitlines(), 1):
                m = DECL.match(line)
                if m:
                    short = m.group(1).split(".")[-1]
                    index.setdefault(short, []).append((path, n))
    return index


def docstring_before(lines, i):
    """The docstring that ends on the line before index i, as one string, or None."""
    j = i - 1
    while j >= 0 and lines[j].strip().startswith("@["):
        j -= 1
    if j < 0 or not lines[j].rstrip().endswith("-/"):
        return None
    k = j
    while k >= 0 and "/--" not in lines[k]:
        k -= 1
    if k < 0:
        return None
    text = "\n".join(lines[k:j + 1])
    text = text[text.index("/--") + 3:text.rindex("-/")]
    return " ".join(text.split())


def statement(lines, i):
    """The declaration from index i up to its `:=`, and the index of its last line."""
    out = []
    for j in range(i, len(lines)):
        line = lines[j]
        if ":=" in line:
            out.append(line[:line.index(":=")].rstrip())
            return "\n".join(out).rstrip(), j
        out.append(line)
    return "\n".join(out), len(lines) - 1


def main():
    args = sys.argv[1:]
    rev = None
    if "--rev" in args:
        k = args.index("--rev")
        rev = args[k + 1]
        del args[k:k + 2]
    if len(args) < 2:
        print(__doc__)
        return 2
    out_path = Path(args[0])
    card_paths = [Path(a) for a in args[1:]]
    if rev is None:
        rev = subprocess.run(["git", "rev-parse", "HEAD"], cwd=ROOT, check=True,
                             capture_output=True, text=True).stdout.strip()
    specs = [t for p in card_paths for t in tomllib.loads(p.read_text())["table"]]
    errors = []
    tables = []
    for t in specs:
        md = ROOT / t["doc"]
        firsts = table_rows(md, t["header"])
        if firsts is None:
            errors.append(f"{t['doc']}: no table with first header cell {t['header']!r}")
            continue
        rows = t.get("row", [])
        if len(rows) != len(firsts):
            errors.append(f"{t['doc']}: the table has {len(firsts)} rows, the cards "
                          f"{len(rows)}")
        index = index_decls(t["roots"])
        out_rows = []
        for k, row in enumerate(rows):
            if k < len(firsts) and not firsts[k].startswith(row["match"]):
                errors.append(f"{t['doc']}: row {k + 1} starts with {firsts[k][:40]!r}, "
                              f"not {row['match']!r}")
            rfc = [{"label": f"RFC {t['rfc']}, section {s}",
                    "url": f"https://www.rfc-editor.org/rfc/rfc{t['rfc']}#section-{s}"}
                   for s in row.get("sections", [])]
            decls = []
            for name in row.get("lean", []):
                hits = index.get(name, [])
                if len(hits) != 1:
                    where = ", ".join(f"{p.relative_to(ROOT)}:{n}" for p, n in hits)
                    errors.append(f"{name}: {len(hits)} declarations ({where or 'none'})")
                    continue
                path, n = hits[0]
                lines = path.read_text().splitlines()
                stmt, last = statement(lines, n - 1)
                rel = path.relative_to(ROOT).as_posix()
                decls.append({
                    "name": name,
                    "path": rel,
                    "line": n,
                    "url": f"{REPO_URL}/blob/{rev}/{rel}#L{n}-L{last + 1}",
                    "doc": docstring_before(lines, n - 1),
                    "statement": stmt,
                })
            files = []
            for f in row.get("files", []):
                if not (ROOT / f).is_file():
                    errors.append(f"{f}: no such file")
                files.append({"path": f, "url": f"{REPO_URL}/blob/{rev}/{f}"})
            out_rows.append({"rfc": rfc, "lean": decls, "files": files})
        tables.append({"doc": t["doc"], "header": t["header"], "rows": out_rows})
    if errors:
        for e in errors:
            print(f"error: {e}", file=sys.stderr)
        return 1
    out_path.parent.mkdir(parents=True, exist_ok=True)
    out_path.write_text(json.dumps({"rev": rev, "repo": REPO_URL, "tables": tables},
                                   indent=1) + "\n")
    print(f"wrote {out_path}: {sum(len(t['rows']) for t in tables)} cards")
    return 0


if __name__ == "__main__":
    sys.exit(main())
