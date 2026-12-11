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
