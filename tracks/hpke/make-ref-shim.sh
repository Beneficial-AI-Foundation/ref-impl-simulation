#!/usr/bin/env bash
# Build ref-shim/ from the hpke-spec clone and patches/hpke-spec.patch.
# hpke-spec is under the Apache-2.0 license (its LICENSE file, added at commit 7ec8ab0).
# This repository commits the result, ref-shim/, with that LICENSE and a README.md that
# lists the changes. Each modified file starts with a comment that says so.
# To rebuild it, run scripts/fetch-upstreams.sh first: it clones hpke-spec into hpke-spec/.
# The patch points the spec crates at the shims in shim/ and pins the toolchain.
set -euo pipefail
T=$(cd "$(dirname "$0")" && pwd)
rm -rf "$T/ref-shim"
mkdir "$T/ref-shim"
for f in aead errors hpke kdf kem Cargo.toml Readme.md doc.sh test_and_check.sh rust-toolchain LICENSE; do
  cp -r "$T/hpke-spec/$f" "$T/ref-shim/"
done
(cd "$T/ref-shim" && patch -s -p1 < "$T/patches/hpke-spec.patch")
# The test vector file (8 MB) is left out. The tests do not compile against the shim.
rm "$T/ref-shim/hpke/tests/test_vectors.json"
# Section 4(b) of the license: each modified file states that it was changed.
for f in Cargo.toml aead/Cargo.toml kdf/Cargo.toml kem/Cargo.toml; do
  printf '%s\n' '# Modified by ref-impl-simulation. README.md lists the changes.' | cat - "$T/ref-shim/$f" > "$T/ref-shim/$f.new"
  mv "$T/ref-shim/$f.new" "$T/ref-shim/$f"
done
printf '%s\n' '# Modified by ref-impl-simulation. README.md lists the changes.' '[toolchain]' 'channel = "nightly-2026-09-17"' > "$T/ref-shim/rust-toolchain"
cat > "$T/ref-shim/README.md" <<'README'
# hpke-spec, patched for extraction

This directory is a modified copy of
[hpke-spec](https://github.com/celabshq/hpke-spec/tree/7ec8ab0989229b93ddcf20357aa8545e57c3c82e)
at commit `7ec8ab0989229b93ddcf20357aa8545e57c3c82e`, under the Apache License 2.0
(`LICENSE`, Copyright 2026 CE Labs). `tracks/hpke/make-ref-shim.sh` builds it with the
patch `tracks/hpke/patches/hpke-spec.patch`.

The copy holds the crates `aead`, `errors`, `hpke`, `kdf` and `kem`, the root manifest and
toolchain file, and the files `Readme.md`, `doc.sh` and `test_and_check.sh`. It leaves out
`hacspec_cryptolib`, `evercrypt_cryptolib`, `fstar`, `.github` and `.gitignore`, and the
test vector file `hpke/tests/test_vectors.json`.

Changes made by this repository:

1. `aead/Cargo.toml`, `kdf/Cargo.toml` and `kem/Cargo.toml`: the dependency
   `hacspec_cryptolib` points to the shim `tracks/hpke/shim/hacspec_cryptolib`, and the
   optional dependency `evercrypt_cryptolib` and the feature `evercrypt` are removed.
2. `Cargo.toml`: the workspace leaves out `evercrypt_cryptolib` and `hacspec_cryptolib`,
   and a `[patch]` section points `hacspec-lib` to the shim `tracks/hpke/shim/hacspec-lib`.
3. `rust-toolchain`: the toolchain `nightly-2026-09-17` replaces `nightly-2022-07-04`.
4. `aead/rust-toolchain`, `errors/rust-toolchain`, `hpke/rust-toolchain`,
   `kdf/rust-toolchain` and `kem/rust-toolchain`: removed.
5. `Cargo.lock`: added.
6. `README.md`: this file, added.

Each file of items 1 to 3 starts with a comment that says that it was modified. The Rust
source files are unchanged.
README
