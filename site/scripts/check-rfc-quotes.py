#!/usr/bin/env python3
"""Check that the RFC 7748 columns of the site quote the RFC without changes.

Every quote (a `> "..."` line) and every code block in a `col "rfc"` block of
RefImplSite/Rfc7748.lean must occur in rfc7748.txt. Other text in an rfc column is an error. Quotes are compared after the
page breaks of the RFC are removed, a line that ends in a hyphen is joined to the next
without a space, and all white space is collapsed. Code blocks are
compared line by line, without leading white space and without empty lines.
Exits with status 1 and lists the items that do not match.
"""
import re
import sys
from pathlib import Path

SITE = Path(__file__).resolve().parent.parent
RFC = SITE / "rfc7748.txt"
CHAPTER = SITE / "RefImplSite" / "Rfc7748.lean"

PAGE_BREAK = re.compile(r"^(Langley, et al\. .*\[Page \d+\]|RFC 7748 .* January 2016)$")


def rfc_lines():
    out = []
    for line in RFC.read_text().replace("\f", "\n").splitlines():
        if PAGE_BREAK.match(line.strip()):
            continue
        out.append(line.rstrip())
    return out


def unescape(text):
    return re.sub(r"\\([_\[\]*`])", r"\1", text)


def rfc_items():
    """The quotes and code blocks of the rfc columns, with their line numbers."""
    items = []
    in_col = False
    code = None
    for n, line in enumerate(CHAPTER.read_text().splitlines(), 1):
        if re.match(r'^:+col "rfc"', line):
            in_col = True
            continue
        if not in_col:
            continue
        if code is not None:
            if line.startswith("```"):
                items.append(("code", start, code))
                code = None
            else:
                code.append(line)
            continue
        if line.startswith("```"):
            code, start = [], n
        elif re.match(r"^:+\s*$", line):
            in_col = False
        elif line.startswith("> "):
            items.append(("quote", n, unescape(line[2:]).strip()))
        elif line.strip():
            items.append(("other", n, line))
    return items


def main():
    lines = rfc_lines()
    # A line that ends in a hyphen continues the same word: RFCs do not split words.
    joined = ""
    for l in lines:
        s = l.strip()
        joined += s if joined.endswith("-") else " " + s
    prose = " ".join(joined.split())
    code_lines = [l.strip() for l in lines if l.strip()]
    bad = []
    count = 0
    for kind, n, item in rfc_items():
        count += 1
        if kind == "other":
            bad.append((n, "text in an RFC column that is not a quote or a code block"))
        elif kind == "quote":
            q = item
            if not (q.startswith('"') and q.endswith('"')):
                bad.append((n, "quote is not in double quotes"))
                continue
            if " ".join(q[1:-1].split()) not in prose:
                bad.append((n, "quote not found in the RFC"))
        else:
            block = [l.strip() for l in item if l.strip()]
            k = len(block)
            if k == 0 or not any(code_lines[i:i + k] == block for i in range(len(code_lines) - k + 1)):
                bad.append((n, "code block not found in the RFC"))
    for n, why in bad:
        print(f"{CHAPTER.relative_to(SITE)}:{n}: {why}")
    if count == 0:
        print("no RFC quotes found: the parser does not match the chapter")
        return 1
    if bad:
        return 1
    print(f"{count} RFC quotes and code blocks, all found in rfc7748.txt")
    return 0


if __name__ == "__main__":
    sys.exit(main())
