#!/usr/bin/env bash
# Create the two inputs of shared/dalek/lean that git does not track, so that the site can
# import track B:
#   - shared/dalek/lean/aeneas-backend: the Lean backend of the Aeneas release below,
#   - shared/dalek/lean/primecert: PrimeCert at the commit below.
# These pins are the ones of scripts/fetch-upstreams.sh and shared/dalek/README.md.
# The script replaces a backend whose content hash differs from the recorded one.
# Run from anywhere. It needs curl, git, tar and sha256sum.
set -euo pipefail
cd "$(dirname "$0")/../shared/dalek/lean"

AENEAS_RELEASE=nightly-2026.10.12-d119a47
AENEAS_URL=https://github.com/AeneasVerif/aeneas/releases/download/$AENEAS_RELEASE/aeneas-linux-x86_64.tar.gz
# sha256sum of the sorted list of "sha256  path" lines of the files of backends/lean.
AENEAS_BACKEND_HASH=7e3db13731322ebeb25e3dbe9f0db3496c0acee449f538930c9c294b915e45db
PRIMECERT_URL=https://github.com/b-mehta/PrimeCert.git
PRIMECERT_REV=f699a3e5d3efb381b9ddfb61a1ca51be25f456bd

backend_hash() {
  (cd aeneas-backend && find . -type f -not -path './.lake/*' | sort | xargs sha256sum | sha256sum | cut -d' ' -f1)
}

if [ -d aeneas-backend ] && [ "$(backend_hash)" = "$AENEAS_BACKEND_HASH" ]; then
  echo "aeneas-backend: up to date"
else
  echo "aeneas-backend: fetching $AENEAS_RELEASE"
  tmp=$(mktemp -d)
  curl -sSfL "$AENEAS_URL" | tar -xz -C "$tmp" backends/lean
  rm -rf aeneas-backend
  mv "$tmp/backends/lean" aeneas-backend
  rm -rf "$tmp"
  if [ "$(backend_hash)" != "$AENEAS_BACKEND_HASH" ]; then
    echo "error: the Aeneas backend of $AENEAS_RELEASE does not have the recorded hash" >&2
    exit 1
  fi
fi

[ -d primecert/.git ] || git clone -q "$PRIMECERT_URL" primecert
if [ "$(git -C primecert rev-parse HEAD)" != "$PRIMECERT_REV" ]; then
  git -C primecert fetch -q origin
  git -C primecert checkout -q "$PRIMECERT_REV"
fi
echo "primecert: $PRIMECERT_REV"
