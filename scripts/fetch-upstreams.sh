#!/usr/bin/env bash
# Re-create what .gitignore excludes: the upstream clones at the recorded commits, the
# track C reference tree built from hpke-spec, and the copies of the Aeneas Lean backend.
# Run from the repository root, after unpacking the Aeneas releases into .aeneas/ and
# .aeneas-2026.12.17/.
set -euo pipefail
clone() { # dir url commit
  [ -d "$1/.git" ] || git clone -q "$2" "$1"
  # An older clone can come from another URL. Fetch the commit if it is missing.
  git -C "$1" cat-file -e "$3^{commit}" 2>/dev/null || git -C "$1" fetch -q "$2" "$3"
  git -C "$1" checkout -q "$3"
}
# Track C: the hacspec commit that the hpke-spec fork pins. The build replaces its library with
# tracks/hpke/shim/, so this clone is for reading only.
clone tracks/hpke/hacspec    https://github.com/hacspec/hacspec.git  476eed67bf90660c6b35fce0159e23a108a7bcd6
clone tracks/hpke/hpke-spec  https://github.com/Beneficial-AI-Foundation/hpke-spec.git 50f1ca614fbf54f9625633ea2bad2c44c841548b
clone tracks/hpke/hpke-rs    https://github.com/cryspen/hpke-rs.git   e1a4b12d3e630c713a89e97a2a91e4a597f3fc82
clone tracks/chacha20poly1305/upstream/hacspec https://github.com/hacspec/hacspec.git 4ecc847fc944fe996e19423aa41f002f2039dab0
clone tracks/chacha20poly1305/upstream/hax     https://github.com/cryspen/hax.git     a1ddcfffd617a9f29442acb900a01df7339f3ea8
clone tracks/x25519/hacspec-specs  https://github.com/hacspec/specs.git           c511110d6f4bb4628da193a2c8e44c928d9555b8
clone tracks/x25519/hacspec-old    https://github.com/hacspec/hacspec.git         4ecc847fc944fe996e19423aa41f002f2039dab0
clone tracks/x25519/aeneas-src     https://github.com/AeneasVerif/aeneas.git      ab0f2177190919e93e9ad19ede397c239ab229eb
# Track D uses the track B clones of hacspec-specs and hacspec-old.
# The shared curve25519-dalek library of tracks B and D.
clone shared/dalek/lean/primecert  https://github.com/b-mehta/PrimeCert.git       facd28a9b31c0434ed9b486efb0bfbcbc5505598
# tracks/fork requires curve25519-dalek-fork as a Lake package, so `lake build` fetches it:
# https://github.com/Beneficial-AI-Foundation/curve25519-dalek-fork.git at
# 95b5831c63ff1c5f6287bd3a77569412a9afdbfb (tracks/fork/lean/lakefile.toml).
# tracks/fork/extract-ref.sh and tracks/fork/extract-ristretto-ref.sh need the Aeneas release
# nightly-2026.10.30-de16f3c in .aeneas-fork/.
# tracks/fork/extract-x25519.sh also needs it, and takes x25519-dalek 3.0.0 from that Lake package.

# Track C: the patched hpke-spec tree is built here from the clone and a patch, not committed.
tracks/hpke/make-ref-shim.sh

# Each Lean project requires the Aeneas Lean library from lean/aeneas-backend. Tracks B and D
# get it, with PrimeCert and Mathlib, from the shared library.
# Track A uses the Aeneas release in .aeneas/. Tracks B, C and D use the release
# nightly-2026.12.17-ab0f217 in .aeneas-2026.12.17/.
# A copy that differs from its release (for example from an older release) is replaced.
backend() { # release project
  [ -d "$1/backends/lean" ] || { echo "missing $1/backends/lean" >&2; exit 1; }
  if [ -d "$2/aeneas-backend" ] && ! diff -rq -x .lake "$1/backends/lean" "$2/aeneas-backend" >/dev/null; then
    rm -rf "$2/aeneas-backend"
  fi
  [ -d "$2/aeneas-backend" ] || cp -r "$1/backends/lean" "$2/aeneas-backend"
}
backend .aeneas tracks/chacha20poly1305/lean
backend .aeneas-2026.12.17 shared/dalek/lean
backend .aeneas-2026.12.17 tracks/hpke/lean
