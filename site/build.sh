#!/usr/bin/env bash
# Build the docs site into site/_out/html-multi.
# Run site/bootstrap.sh once first: it creates the Aeneas backend and PrimeCert that track B
# needs, and the clone of the hpke-spec fork that the HPKE chapters show. The site imports
# track B, so this script builds track B, the shared dalek library and the checks of track B
# (the axiom lists and the RFC test vectors). The site does not import track C, which builds on
# another Lean version: the HPKE chapters read its files as text.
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
# The cards of the RFC 7748 and RFC 9180 chapters: five columns, RFC text only in the RFC
# columns, and only extraction commands and notes in the other columns.
python3 scripts/check-rfc-chapter.py
lake build Checks
# The highlighted source of the two small modules whose definitions the RFC 7748 chapter
# shows ({leanSource}, RefImplSite/Source.lean). Curve25519Dalek.Funs is not among them:
# its extraction takes more than 10 minutes.
lake build +X25519Ref.Funs:highlighted +X25519Dalek.Funs:highlighted
# The RFC 7748, HPKE and RFC 9180 chapters read Rust and Lean files when they build
# (RefImplSite/Extract.lean). Lake does not track those files, so remove the traces of the
# chapters: they build again and read the current files.
rm -f .lake/build/lib/lean/RefImplSite/{Rfc7748,Hpke,Rfc9180}.trace
lake build
# Verso writes into the existing output and keeps old files, so start from an empty output.
rm -rf _out/figures _out/html-multi
mkdir -p _out/figures
cp figures/*.svg _out/figures/
lake exe refImplSite
