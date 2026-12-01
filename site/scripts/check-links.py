#!/usr/bin/env python3
"""Check the internal links and images of the rendered site.

Usage: python3 site/scripts/check-links.py [site/_out/html-multi]

Each page sets `<base href>`, so a relative URL resolves against the site root. For each
link or image that stays in the site, the script checks that the target file exists, and
that the target page has an element with the id of the fragment. A link to the top of a page
(`page/#<tag of the page>`) has no such element, so the script accepts a fragment that ends
the path of the page. It also rejects links that leave the project path of the published
site, root-relative links among them, because they break either on GitHub Pages or in a
local preview. It exits with 1 if a target is missing or a link leaves the site.
"""

import posixpath
import re
import sys
from pathlib import Path
from urllib.parse import unquote, urljoin, urlparse

SITE_URL = "https://beneficial-ai-foundation.github.io/ref-impl-simulation/"
root = Path(sys.argv[1] if len(sys.argv) > 1 else Path(__file__).parents[1] / "_out/html-multi")
pages = sorted(root.rglob("index.html"))
if not pages:
    print(f"error: no index.html under {root}", file=sys.stderr)
    sys.exit(1)
bad = []
count = 0
for page in pages:
    rel = page.relative_to(root).as_posix()
    if rel.startswith(("search/", "find/")):
        continue
    html = page.read_text()
    base = re.search(r'<base href="([^"]*)"', html)
    # The site is served below a project path on GitHub Pages. The prefix /r/ stands for it.
    page_url = urljoin("http://site/r/" + rel, base.group(1) if base else "")
    for attr, url_dq, url_sq in re.findall(
        r"""<(?:a|img)\b[^>]*?\s(href|src)=(?:"([^"]*)"|'([^']*)')""", html
    ):
        url = url_dq or url_sq
        if url.startswith(SITE_URL):
            # A full URL into the published site. Check it as a path from the site root.
            url = "http://site/r/" + url[len(SITE_URL):]
        elif url.startswith(("http:", "https:", "mailto:", "javascript:", "data:")):
            continue
        count += 1
        if url.startswith("/"):
            # The site is served below /ref-impl-simulation/, so such a link leaves it.
            bad.append(f"{rel}: {url} (root-relative)")
            continue
        target = urlparse(urljoin(page_url, url))
        # A browser also reads %2e%2e as "..", so normalize the decoded path.
        full = posixpath.normpath(unquote(target.path))
        if not (full + "/").startswith("/r/"):
            bad.append(f"{rel}: {url} (outside the site)")
            continue
        path = full[len("/r/"):]
        is_file = "." in Path(path).name
        if is_file and target.path.endswith("/"):
            bad.append(f"{rel}: {url} (file with a trailing slash)")
            continue
        file = root / path if is_file else root / path / "index.html"
        if not file.exists():
            bad.append(f"{rel}: {url} (no file)")
            continue
        frag = unquote(target.fragment)
        if not frag or (not is_file and frag == Path(path).name):
            continue
        if not re.search(r'\sid="' + re.escape(frag) + '"', file.read_text()):
            bad.append(f"{rel}: {url} (no id)")
for b in bad:
    print(f"error: {b}", file=sys.stderr)
print(f"{count} internal links and images, {len(bad)} broken")
sys.exit(1 if bad else 0)
