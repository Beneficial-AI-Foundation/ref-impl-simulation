#!/usr/bin/env python3
"""Check the cards of the RFC chapters: RFC 7748 (RefImplSite/Rfc7748.lean) and RFC 9180
(RefImplSite/Rfc9180.lean and RefImplSite/HpkeMultishot.lean).

1. Each card has the five columns rfc, ref-rust, ref-lean, real-rust and real-lean, in
   this order.
2. Quotes (lines that start with `>`, after any spaces) occur only in rfc columns. The rfc columns hold only quotes (`> "..."` lines) and code blocks, and each one occurs
   in the text of the RFC (rfc7748.txt or rfc9180.txt). Quotes are compared after the page breaks of the
   RFC are removed, a line that ends in a hyphen is joined to the next without a space, and
   all white space is collapsed. Code blocks are compared line by line, with their
   indentation relative to the first column of the block, without empty lines.
3. The other columns hold only the commands that extract code from the sources (rustItem,
   rustOf, leanSource, leanText, sourceLines) and notes in a `:::box "col-none"` block of
   one line. No column is empty.

If the text of an RFC is not in site/, the check fails. Exits with status 1 and lists every
item that fails.
"""
import re
import sys
from pathlib import Path

SITE = Path(__file__).resolve().parent.parent
# For each chapter: its file, the text of its RFC and the page breaks of that text.
CHAPTERS = [
    ("Rfc7748.lean", "rfc7748.txt",
     re.compile(r"^(Langley, et al\. .*\[Page \d+\]|RFC 7748 .* January 2016)$")),
    ("Rfc9180.lean", "rfc9180.txt",
     re.compile(r"^(Barnes, et al\. .*\[Page \d+\]|RFC 9180 .* February 2022)$")),
    ("HpkeMultishot.lean", "rfc9180.txt",
     re.compile(r"^(Barnes, et al\. .*\[Page \d+\]|RFC 9180 .* February 2022)$")),
]

KINDS = ["rfc", "ref-rust", "ref-lean", "real-rust", "real-lean"]
COMMAND = re.compile(r'^\{(rustItem|rustOf|leanSource|leanText|definition|statement|sourceLines) "[^"]*"( "[^"]*")?\}$')


def rfc_lines(rfc, page_break):
    out = []
    for line in rfc.read_text().replace("\f", "\n").splitlines():
        if page_break.match(line.strip()):
            continue
        out.append(line.rstrip())
    return out


def unescape(text):
    return re.sub(r"\\([_\[\]*`])", r"\1", text)


def dedent(lines):
    n = min(len(l) - len(l.lstrip()) for l in lines)
    return [l[n:] for l in lines]


def parse(chapter):
    """The cards: for each, its line and its columns as (kind, line, body lines)."""
    cards = []
    col = None
    for n, line in enumerate(chapter.read_text().splitlines(), 1):
        if re.match(r"^:{4,}card\s*$", line):
            cards.append((n, []))
            continue
        m = re.match(r'^:+col "([^"]+)"', line)
        if m and cards:
            col = (m.group(1), n, [])
            cards[-1][1].append(col)
            continue
        if col is not None:
            if re.match(r"^:{5,}\s*$", line):
                col = None
            else:
                col[2].append((n, line))
    return cards


def check_rfc(body, prose, code_lines, bad):
    """Check an rfc column. If `prose` is None, the text of the RFC is missing, and only the
    form of the quotes is checked."""
    count = 0
    code = None
    for n, line in body:
        if code is not None:
            if line.startswith("```"):
                count += 1
                block = [l.rstrip() for l in code if l.strip()]
                k = len(block)
                want = dedent(block) if block else []
                found = code_lines is None or any(
                    [l.strip() for l in code_lines[i:i + k]] == [l.strip() for l in block]
                    and dedent(code_lines[i:i + k]) == want
                    for i in range(len(code_lines) - k + 1)
                ) if k else False
                if not found:
                    bad.append((start, "code block not found in the RFC, with this indentation"))
                code = None
            else:
                code.append(line)
        elif line.startswith("```"):
            code, start = [], n
        elif line.startswith("> "):
            count += 1
            q = unescape(line[2:]).strip()
            if not (q.startswith('"') and q.endswith('"')):
                bad.append((n, "quote is not in double quotes"))
            elif prose is not None and " ".join(q[1:-1].split()) not in prose:
                bad.append((n, "quote not found in the RFC"))
        elif line.strip():
            bad.append((n, "text in an rfc column that is not a quote or a code block"))
    if code is not None:
        bad.append((start, "code block is not closed"))
    return count


def check_other(body, bad, col_line):
    lines = [(n, l) for n, l in body if l.strip()]
    if not lines:
        bad.append((col_line, "the column is empty: it needs a command or a col-none note"))
    i = 0
    while i < len(lines):
        n, line = lines[i]
        if COMMAND.match(line.strip()):
            i += 1
        elif line.strip() == ':::box "col-none"':
            if i + 2 < len(lines) and lines[i + 2][1].strip() == ":::" \
                    and not lines[i + 1][1].startswith(":"):
                i += 3
            else:
                bad.append((n, "a col-none box must hold one line of text"))
                i += 1
        else:
            bad.append((n, "text in a code column that is not an extraction command or a note"))
            i += 1


def check_chapter(name, rfc_name, page_break):
    chapter = SITE / "RefImplSite" / name
    rfc = SITE / rfc_name
    prose = code_lines = None
    if rfc.exists():
        lines = rfc_lines(rfc, page_break)
        # A line that ends in a hyphen continues the same word: RFCs do not split words.
        joined = ""
        for l in lines:
            s = l.strip()
            joined += s if joined.endswith("-") else " " + s
        prose = " ".join(joined.split())
        code_lines = [l for l in lines if l.strip()]
    bad = []
    quotes = 0
    cards = parse(chapter)
    for n, cols in cards:
        kinds = [k for k, _, _ in cols]
        if kinds != KINDS:
            bad.append((n, f"card has the columns {kinds}, not {KINDS}"))
        for kind, col_line, body in cols:
            if kind == "rfc":
                if not any(l.strip() for _, l in body):
                    bad.append((col_line, "the rfc column is empty"))
                quotes += check_rfc(body, prose, code_lines, bad)
            else:
                check_other(body, bad, col_line)
    # A quote outside an rfc column is not checked against the RFC, so it is an error.
    in_rfc = {n for _, cols in cards for kind, _, body in cols if kind == "rfc" for n, _ in body}
    for n, line in enumerate(chapter.read_text().splitlines(), 1):
        # Lean also reads a blockquote after leading spaces and without a space after `>`.
        if line.lstrip().startswith(">") and n not in in_rfc:
            bad.append((n, "quote outside an rfc column"))
    for n, why in sorted(bad):
        print(f"{chapter.relative_to(SITE)}:{n}: {why}")
    if not cards or quotes == 0:
        print(f"{name}: no cards or no RFC quotes found: the parser does not match the chapter")
        return False
    if bad:
        return False
    if prose is None:
        print(f"{name}: {rfc_name} is not in site/, so the quotes cannot be compared with the RFC")
        return False
    print(f"{name}: {len(cards)} cards, {quotes} RFC quotes and code blocks, all found in {rfc_name}")
    return True


def main():
    ok = True
    for chapter in CHAPTERS:
        ok = check_chapter(*chapter) and ok
    return 0 if ok else 1


if __name__ == "__main__":
    sys.exit(main())
