#!/usr/bin/env bash
# Build the blog figures: TikZ -> PDF (lualatex) -> SVG (pdftocairo).
set -euo pipefail
cd "$(dirname "$0")"
for f in *fig*.tex; do
  b="${f%.tex}"
  lualatex -interaction=nonstopmode -halt-on-error "$f" > "$b.build.log"
  pdftocairo -svg "$b.pdf" "$b.svg"
done
rm -f *fig*.aux *fig*.log
