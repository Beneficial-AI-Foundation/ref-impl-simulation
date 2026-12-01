#!/usr/bin/env bash
# Build the docs site into site/_out/html-multi.
# Run site/bootstrap.sh once first: it creates the Aeneas backend and PrimeCert that track B
# needs. The site imports track B, so this script builds track B and the shared dalek library,
# and the checks of track B (the axiom lists and the RFC test vectors).
set -euo pipefail
cd "$(dirname "$0")"
# Tracks B and D and this site share the build folders of shared/dalek/lean. The lock is the
# one that tracks/x25519/check.sh and tracks/ristretto/check.sh take.
mkdir -p ../shared/dalek/lean/.lake
if command -v flock > /dev/null; then
  exec 9> ../shared/dalek/lean/.lake/check.lock
  flock 9
else
  echo "flock not found: do not run a check of track B or D at the same time" >&2
fi
lake build Checks
lake build
# Verso copies into the existing output and keeps old files, so clear the figures there too.
rm -rf _out/figures _out/html-multi/figures
mkdir -p _out/figures
cp ../blog/figures/*.svg _out/figures/
lake exe refImplSite
