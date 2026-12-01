#!/usr/bin/env bash
# Build the docs site into site/_out/html-multi.
# Usage: site/build.sh [--rev REV]
# REV is the commit that the links to GitHub use. It defaults to `git rev-parse HEAD`.
set -euo pipefail
cd "$(dirname "$0")"
mkdir -p _out/figures
python3 scripts/resolve-cards.py "$@" _out/cards.json cards/*.toml
cp ../blog/figures/*.svg _out/figures/
lake build
lake exe refImplSite
