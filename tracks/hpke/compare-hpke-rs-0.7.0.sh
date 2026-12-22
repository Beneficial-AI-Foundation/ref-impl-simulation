#!/bin/bash
# Compare the hpke-rs source that track C translates (commit e1a4b12d) with the hpke-rs
# 0.7.0 release that libsignal locks.
#
# The script compares the Rust sources of two crates. hpke-rs: src/ of the clone at
# e1a4b12d against src/ of hpke-rs-0.7.0.crate. hpke-rs-crypto: traits/src/ of the clone
# against src/ of hpke-rs-crypto-0.7.0.crate. It fails when the difference is not the
# expected one, which is recorded below.
#
# The crate files come from the local cargo cache. If they are missing, the script
# downloads them from static.crates.io. The script checks both files against the checksums
# in libsignal's Cargo.lock at fc90b90f.
#
# Run scripts/fetch-upstreams.sh first: it clones hpke-rs into tracks/hpke/hpke-rs.
set -euo pipefail

T="$(cd "$(dirname "$0")" && pwd)"
REV=e1a4b12d
CACHE="${CARGO_HOME:-$HOME/.cargo}/registry/cache/index.crates.io-1949cf8c6b5b557f"

declare -A SHA=(
  [hpke-rs]=812de62ab573b876c6c40d7553bae9402ae3bad95b64af06f964388eecb9b7b1
  [hpke-rs-crypto]=d2c461da2e0c9c93d875b597f0c78214fb0d2d5c57834b2ef2a2fa057fa20e24
)

W="$(mktemp -d)"
trap 'rm -rf "$W"' EXIT

for c in hpke-rs hpke-rs-crypto; do
  f="$c-0.7.0.crate"
  if [ -f "$CACHE/$f" ]; then
    cp "$CACHE/$f" "$W/$f"
  else
    curl -sSfL -o "$W/$f" "https://static.crates.io/crates/$c/$f"
  fi
  echo "${SHA[$c]}  $W/$f" | sha256sum -c --quiet
  tar -xzf "$W/$f" -C "$W"
done

git -C "$T/hpke-rs" archive "$REV" src traits/src | tar -x -C "$W" --one-top-level=pin

actual="$(
  diff -r "$W/pin/src" "$W/hpke-rs-0.7.0/src" | sed "s#$W/##g" || true
  diff -r "$W/pin/traits/src" "$W/hpke-rs-crypto-0.7.0/src" | sed "s#$W/##g" || true
)"

# The expected difference. hpke-rs: one line of test_util::hex_to_bytes. hpke-rs-crypto:
# one rustfmt change of a match arm. Neither is on the path of seal or open.
expected='diff -r pin/src/lib.rs hpke-rs-0.7.0/src/lib.rs
1080c1080
<         assert!(hex.len() % 2 == 0);
---
>         assert!(hex.len().is_multiple_of(2));
diff -r pin/traits/src/types.rs hpke-rs-crypto-0.7.0/src/types.rs
265,267c265
<             KemAlgorithm::MlKem768 | KemAlgorithm::MlKem1024 => {
<                 KdfAlgorithm::HkdfSha256
<             }
---
>             KemAlgorithm::MlKem768 | KemAlgorithm::MlKem1024 => KdfAlgorithm::HkdfSha256,'

if [ "$actual" = "$expected" ]; then
  echo "OK: hpke-rs $REV and 0.7.0 differ only by the expected two changes."
else
  echo "FAIL: the difference is not the expected one."
  echo "$actual"
  exit 1
fi
