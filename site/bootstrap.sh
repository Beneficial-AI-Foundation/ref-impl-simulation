#!/usr/bin/env bash
# Create the inputs of the site that git does not track:
#   - shared/dalek/lean/aeneas-backend: the Lean backend of the Aeneas release below,
#   - shared/dalek/lean/primecert: PrimeCert at the commit below,
#   - tracks/hpke/hpke-spec: the fork of hpke-spec at the commit below, the reference of
#     track C. The HPKE chapters show its Rust code.
# The first two let the site import track B. These pins are the ones of
# scripts/fetch-upstreams.sh and shared/dalek/README.md.
# The script replaces a backend whose content hash differs from the recorded one.
# Run from anywhere. It needs curl, git, tar and sha256sum.
set -euo pipefail
cd "$(dirname "$0")/../shared/dalek/lean"

AENEAS_RELEASE=nightly-2026.10.12-d119a47
AENEAS_URL=https://github.com/AeneasVerif/aeneas/releases/download/$AENEAS_RELEASE/aeneas-linux-x86_64.tar.gz
# sha256sum of the list of "sha256  path" lines of the files of backends/lean, sorted
# bytewise (LC_ALL=C), so that the hash does not depend on the locale.
AENEAS_BACKEND_HASH=872e7f1bb0387474c63d1f89d3d75cfe9046f90cf055bb63693ba911b7974df2
PRIMECERT_URL=https://github.com/b-mehta/PrimeCert.git
PRIMECERT_REV=f699a3e5d3efb381b9ddfb61a1ca51be25f456bd
HPKE_SPEC_URL=https://github.com/Beneficial-AI-Foundation/hpke-spec.git
HPKE_SPEC_REV=50f1ca614fbf54f9625633ea2bad2c44c841548b

# The hash of the backend in the folder $1.
backend_hash() {
  (cd "$1" && find . -type f -not -path './.lake/*' -print0 | LC_ALL=C sort -z \
    | xargs -0 sha256sum | sha256sum | cut -d' ' -f1)
}

if [ -d aeneas-backend ] && [ "$(backend_hash aeneas-backend)" = "$AENEAS_BACKEND_HASH" ]; then
  echo "aeneas-backend: up to date"
else
  echo "aeneas-backend: fetching $AENEAS_RELEASE"
  tmp=$(mktemp -d)
  trap 'rm -rf "$tmp"' EXIT
  curl -sSfL "$AENEAS_URL" | tar -xz -C "$tmp" backends/lean
  # Check the download before it replaces the current backend.
  if [ "$(backend_hash "$tmp/backends/lean")" != "$AENEAS_BACKEND_HASH" ]; then
    echo "error: the Aeneas backend of $AENEAS_RELEASE does not have the recorded hash" >&2
    exit 1
  fi
  rm -rf aeneas-backend
  mv "$tmp/backends/lean" aeneas-backend
fi

[ -d primecert/.git ] || git clone -q "$PRIMECERT_URL" primecert
if [ "$(git -C primecert rev-parse HEAD)" != "$PRIMECERT_REV" ]; then
  git -C primecert fetch -q origin
  git -C primecert checkout -q "$PRIMECERT_REV"
fi
echo "primecert: $PRIMECERT_REV"

HPKE_SPEC=../../../tracks/hpke/hpke-spec
[ -d "$HPKE_SPEC/.git" ] || git clone -q "$HPKE_SPEC_URL" "$HPKE_SPEC"
if [ "$(git -C "$HPKE_SPEC" rev-parse HEAD)" != "$HPKE_SPEC_REV" ]; then
  git -C "$HPKE_SPEC" fetch -q origin
  git -C "$HPKE_SPEC" checkout -q "$HPKE_SPEC_REV"
fi
echo "hpke-spec: $HPKE_SPEC_REV"
