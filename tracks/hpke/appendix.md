# Track C appendix: details

This file holds the details behind [the track C README](README.md). All paths are relative
to `tracks/hpke/`, except the paths that start with `scripts/`. Those are relative to the
repository root.

1. [Sources](#1-sources)
2. [Full refinement: what is missing](#2-full-refinement-what-is-missing)
3. [Translation](#3-translation)
4. [Statements](#4-statements)
5. [Trusted base](#5-trusted-base)
6. [Proof structure](#6-proof-structure)
7. [Checks](#7-checks)
8. [Reproduce](#8-reproduce)

## 1. Sources

| Role | Code | Commit |
|---|---|---|
| Reference | [`celabshq/hpke-spec`](https://github.com/celabshq/hpke-spec/tree/7ec8ab0989229b93ddcf20357aa8545e57c3c82e), old hacspec, Apache-2.0 | `7ec8ab09` (2026-12-07). It differs from `85429a9a` (2022-09-15) by the license and one word in a comment |
| Reference library | [`hacspec/hacspec`](https://github.com/hacspec/hacspec/tree/4ecc847fc944fe996e19423aa41f002f2039dab0): `lib/` and the primitives under `examples/` | `4ecc847f` |
| Real | [`cryspen/hpke-rs`](https://github.com/cryspen/hpke-rs/tree/e1a4b12d3e630c713a89e97a2a91e4a597f3fc82), manifest version 0.6.1 | `e1a4b12d` (2026-07-16) |

This commit is 21 commits after the release 0.6.1, and its manifest still gives version 0.6.1. Between the tag `v0.6.1` and this commit, `Hpke::key_schedule` and `src/kdf.rs` did not change. Other files changed, among them `dh_kem::derive_key_pair` and the random-generator traits.

The manifests of hpke-spec do not pin the hacspec revision, and hpke-spec has no lockfile.
This project compares against hacspec at `4ecc847f`.

The unit is the key schedule of RFC 9180, section 5.1, in base mode (`KeySchedule`), and
the labeled KDF functions of section 4 (`LabeledExtract` and `LabeledExpand`). The theorems cover these three functions only. The
[README](README.md#how-the-proof-goes) shows where it sits in the full HPKE API.

libsignal `fc90b90f` (2026-10-23) locks hpke-rs and hpke-rs-crypto 0.7.0 in its
`Cargo.lock`. `rust/crypto/src/hpke.rs` uses one suite, `Base_X25519_HkdfSha256_Aes256Gcm`:
base mode, DHKEM(X25519, HKDF-SHA256), HKDF-SHA256 and AES-256-GCM. It calls `seal` and
`open` of hpke-rs with its own provider `CryptoProvider` (`rust/crypto/src/hpke/provider.rs`),
which implements `HpkeCrypto`. This track proves the base-mode key schedule and the labeled
KDF functions of hpke-rs at commit `e1a4b12d`, with HKDF-SHA256, under premises on the provider and hypotheses on the inputs. This repository has no checked comparison of this commit with 0.7.0.

`ref-shim/` is a modified copy of hpke-spec under its Apache-2.0 license. `make-ref-shim.sh`
builds it from a clone and `patches/hpke-spec.patch`, and `ref-shim/README.md` lists the
changes.

## 2. Full refinement: what is missing

Full refinement for HPKE is a theorem about the public API. For single-shot encryption,
it relates the real `Hpke::seal` and `Hpke::open` to the reference `HpkeSeal` and
`HpkeOpen`. The layer table in the [README](README.md#how-the-proof-goes) lists the
corresponding functions from this pair down to the unit. A full proof relates the setup,
the KEM, the key schedule and the first context step. hpke-rs implements single-shot encryption with the context methods.
The reference `HpkeSeal` and `HpkeOpen` call the AEAD directly with the key and the base
nonce of the setup. So a single-shot theorem needs only the first context step. In base
mode, hpke-rs takes optional PSK arguments and rejects a nonempty PSK, as RFC 9180
requires. The reference single-shot functions ignore them in base mode. So a single-shot
theorem needs absent or empty PSK inputs on the hpke-rs side.

The reference extraction starts from `KeySchedule` (`ref-extract.sh`), so the reference
functions above it are not in Lean. The real extraction starts from all public items, with no Cargo feature enabled. 44
function bodies remain axioms (section 3).

Full refinement of base-mode HPKE needs five more results:

1. Extraction of the reference API. The reference extraction must start from the
   functions above `KeySchedule`. An earlier run extracted the whole spec with
   `--start-from-pub`, and the result built. It is not in this repository. The proofs use
   the extraction from `KeySchedule`, and no proof uses the functions above it.
2. The KEM. On the reference side, the Diffie-Hellman functions of the crypto library are
   opaque. On the real side, they are methods of the provider. A shared model of X25519,
   with premises on the provider, can play the same role as the shared HKDF model. DHKEM
   derives the shared secret with `LabeledExtract` and `LabeledExpand` under the KDF of the
   KEM. For a DHKEM with HKDF-SHA256, the labeled KDF theorems apply once the provider
   premises and the argument hypotheses hold for that KDF. For the DHKEMs with HKDF-SHA384
   or HKDF-SHA512 the reference returns an error, and the theorems do not apply. `Encap` is
   randomized: the reference takes the ephemeral randomness as an argument, and hpke-rs
   draws it from the random generator of the provider. A theorem needs a premise or a
   hypothesis that makes the two equal. On the real side, `dh_kem::derive_key_pair` is an
   axiom of the extraction, and the public key comes from the provider method
   `secret_to_public`. RFC 9180, section 7.1.4, requires recipients to abort when the
   X25519 Diffie-Hellman output is all zero. hpke-spec and its original crypto library
   pass this output to `ExtractAndExpand` without the check. That library implements
   Diffie-Hellman only for P-256 and X25519. The RustCrypto provider rejects X25519 keys
   that do not have 32 bytes. The reference checks the length only with a debug assertion
   of hacspec, so in a release build it pads a shorter key with zeros and panics on a
   longer key. A DHKEM theorem must require 32-byte keys or relate these behaviors.
   Track B uses the hacspec curve25519 spec of hacspec/specs as its reference. The reference
   of this track calls `x25519_scalarmult` of the hacspec/hacspec repository. A proof or a
   review must also relate these two X25519 functions. hpke-rs leaves the check to
   the provider, and the RustCrypto provider rejects the all-zero value. A DHKEM theorem
   must exclude these inputs or relate the error of hpke-rs to a success of the reference.
3. The context API. `seal` and `open` change the sequence number, and `export` reads the
   exporter secret. So the context needs a forward simulation: a relation between the two
   contexts that holds at the start. On success, matching calls of `seal` and `open` must
   return related results and related next contexts. On failure, the two errors must
   correspond. `KsRel`, the relation of the key schedule theorem, gives the start for the
   key, the base nonce, the sequence number and the exporter secret. The relation must also
   carry the correspondence of the configuration, which hpke-rs stores in its context and
   the reference takes as an argument. The nonce computation of hpke-rs calls
   `util::xor_bytes`, which is an axiom in the extraction. The context proof needs a model
   of it and a lemma that equal base nonces and sequence numbers give equal nonces.
   The reference counter is a `u32`, and its increment overflows at $2^{32} - 1$, before
   the reference reaches its own limit of $2^{96} - 1$. The counter of hpke-rs is a `u64`
   with an overflow check. So the simulation needs the counter to stay below $2^{32} - 1$
   before each increment, which allows $2^{32} - 1$ messages. For the export-only AEAD,
   the context functions `seal` and `open` of hpke-rs return `InvalidConfig`, but the
   reference context functions underflow in `ComputeNonce`. Context `export` computes no
   nonce, and both programs accept it with the export-only AEAD. In the single-shot API, both
   sides return an error for this AEAD.
4. The AEAD. It is opaque on both sides, like HMAC. A shared AEAD model, with premises on
   the provider, can play the role of the HKDF model. The original crypto library of
   hpke-spec implements only AES-128-GCM and ChaCha20-Poly1305, and it returns an error
   for AES-256-GCM. So a `seal` or `open` theorem for the libsignal suite needs a
   reference that implements AES-256-GCM. That library also subtracts the tag length from
   the ciphertext length without a check.
5. Composition. The theorems for `seal`, `open` and the secret export functions chain the
   results of all layers.

The other modes need more. The key schedule theorem covers base mode with an empty PSK
only. The PSK, Auth and AuthPSK modes need the same chain with their own setup functions.
The PSK and AuthPSK modes also need hypotheses on the PSK inputs. For HKDF-SHA384 and
HKDF-SHA512 the reference returns an error (section 5). So a theorem with the relation
`KsRel`, which needs `Ok` on both sides, cannot relate the two programs there.

## 3. Translation

Both programs go through Charon and Aeneas into one Lake project (`lean/`), in the
namespaces `Ref` and `Real`.

Reference. Aeneas fails on the original `hacspec_lib`, because of the supertraits of
`SeqTrait` (Aeneas issue #1164). A plain-Rust shim with the same names replaces it
(`shim/hacspec-lib`, 119 lines). A second shim gives the signatures of the crypto library
(`shim/hacspec_cryptolib`, 60 lines). Charon treats its 8 functions as opaque. The spec
source files are unchanged. The patch changes the manifests and the root toolchain file,
removes the 5 per-crate toolchain files and adds a lockfile.
`ref-extract.sh` runs the extraction, starting from `KeySchedule`.

Real. hpke-rs is generic over the trait `HpkeCrypto`, which supplies the primitives. Aeneas
turns the trait into a structure. Each Lean function that translates a function generic
over `HpkeCrypto` takes an instance as a parameter. One
source line changed: `label: &'static str` became `label: &str` (`real-work/src/kdf.rs`).
`util::xor_bytes` is opaque. `real-extract.sh` starts the extraction from all public items, with no Cargo feature
enabled. The
RustCrypto provider does not extract (Charon issue #1519, then Aeneas issue #1112).

Hand-written Lean. `lean/patch-externals.py` turns the generated templates into the
`FunsExternal.lean` files. On the reference side, it defines `hkdf_extract` and
`hkdf_expand` from the shared model (section 5). On the real side, it replaces 6 of the 50
function axioms with models of `std` functions. 44 function axioms remain. Section 5 lists
the ones that the theorem uses. One `sed` line in `ref-extract.sh` removes a `discriminant` attribute that clashes
with an instance name on the real side. No reference code reads that discriminant.
`patch-externals.py` also copies `Real/TypesExternal_Template.lean` to
`Real/TypesExternal.lean`, which
keeps 2 type axioms (`core.fmt.builders.DebugStruct`, `Real.subtle.Choice`).
`patch-externals.py` moves five external names into the namespace `Real`: `subtle.Choice`,
`Bool.Insts.CoreConvertFromChoice.from`, the two `SubtleConstantTimeEq.ct_eq` axioms and
`zeroize.Zeroize.Blanket.zeroize`. The shared dalek library declares the same names, and the
docs site imports both. The generated `Real` code is in the namespace `Real`, so it uses the
moved names. The Lean library of the proofs is `HpkeSim`, not `Sim`, because track B has a
library `Sim`. The theorems keep the namespace `Sim`.

## 4. Statements

`lean/HpkeSim/Rel.lean` defines a relational triple over two Aeneas programs:

```lean
def rel (m₁ : Result α) (m₂ : Result β) (R : α → β → Prop) : Prop :=
  m₁ ⦃ a => m₂ ⦃ b => R a b ⦄ ⦄
```

`⦃ ⦄` is the Aeneas total-correctness triple. If `rel m₁ m₂ R` holds, the real program
`m₁` returns `ok a`, the reference `m₂` returns `ok b`, and `R a b` holds. A panic, an overflow
or divergence on either side makes it false.

The main theorem is `Sim.key_schedule_base_refines` (`lean/HpkeSim/KeySchedule.lean`). The
README gives its statement.

`KsRel r s` states that both sides return `Ok` and that the two contexts have equal key,
base nonce, sequence number and exporter secret. The relation does not compare the `Hpke`
value with a fresh PRNG that the real context also carries.

Three lemma-level theorems in `lean/HpkeSim/Kdf.lean` have the same form:
`labeled_extract_refines`, `labeled_extract_refines_zero_salt` (real salt `[0x00]` against
reference salt empty) and `labeled_expand_refines`. Their relation `OkRel` states that both
sides return `Ok` with equal bytes.

`lean/HpkeSim/Witness.lean` shows that the premises can hold together. It defines a provider
`inst` whose `kdf_extract` and `kdf_expand` compute the shared model, whose three length
functions return the values of premise 3 of section 5, and whose `prng` returns `ok`.
Every other operation of `inst` panics. It
then applies the theorem to the suite DHKEM(X25519, HKDF-SHA256), HKDF-SHA256,
AES-128-GCM, with empty shared secret, `info`, PSK and PSK identifier
(`Sim.Witness.key_schedule_instance`).

## 5. Trusted base

Premises. They appear in the statement.

1. `ExtractIsShared inst alg`: for the KDF of the suite, the provider's `kdf_extract`
   returns the shared model's HKDF-Extract.
2. `ExpandIsShared inst alg`: for the KDF of the suite and a PRK of hash length, the
   provider's `kdf_expand` returns `ok (.Ok v)` when the model returns `v`, and
   `ok (.Err e)` for some error `e` when the model fails. RFC 5869 requires a PRK of at least the hash length, and
   the key schedule passes exactly that length.
3. `LengthsStd inst`: for every AEAD and KDF, the provider's methods `aead_key_length`,
   `aead_nonce_length` and `kdf_digest_length` (the lengths `Nk`, `Nn` and `Nh` of RFC 9180)
   return `ok` with the values of the default methods of `HpkeCrypto`. These are the RFC 9180 values, and 0 for
   the export-only AEAD, for which the RFC gives no value.
4. The provider's random generator constructor `prng` returns `ok`.
5. The KDF is HKDF-SHA256 (`hS`). The original hacspec cryptolib supports only SHA-256 for
   HKDF. For SHA-384 and SHA-512 the reference fails, and the theorem does not apply.
6. Base mode, with an empty PSK and PSK identifier on both sides.
7. `200 + |info| ≤ Usize.max`, so that no concatenation overflows.
8. The inputs correspond: equal shared secret and `info` bytes, and matching KEM, KDF and
   AEAD identifiers.

The HKDF premises cover only the KDF of the suite. `ExtractIsShared` requires the model
value for every salt and input. `ExpandIsShared` covers only PRKs of hash length and allows
any Rust error value when the model fails. `LengthsStd` covers every AEAD and KDF. `ExpandIsShared` still quantifies over every output length. The
RustCrypto provider allocates the output before it checks the length, so in Rust it panics
or aborts on a very large length instead of returning an error. To cover this provider, the
premise must be restricted to the lengths that hpke-rs passes, and the theorems restated and
proved again with the restricted premise. hpke-rs is generic, so the theorem holds
for every provider that satisfies them. No extracted provider discharges premises 1 to 4,
because the RustCrypto provider does not extract. The witness of section 4 is a model, not
a real provider. For an extracted provider, premise 3 also needs models of the three trait
default methods, which are axioms in the generated Lean today.

Trusted definitions. `#print axioms` does not show them.

9. The shared HKDF model (`lean/Shared/Hkdf.lean`). `hmacBlock` (HMAC on a normalized key)
   and `longKey` (the hash of a key longer than the block, padded with zero bytes to the block
   length) are opaque. The RFC 2104
   key padding (`normKey`), HKDF-Extract and HKDF-Expand (RFC 5869) are defined from them.
   Both sides use this one model. The theorem says nothing about HMAC or SHA-2.
10. The reference model of the crypto library (`lean/Ref/FunsExternal.lean`). It defines
    `hkdf_extract` and `hkdf_expand` from the shared model for SHA-256. For SHA-384 and
    SHA-512 it returns `UNSUPPORTED_ALGORITHM`, as the original cryptolib does. On a 32-bit
    platform, the original hacspec SHA-256 computes the bit length of its input in `usize`
    and overflows for inputs of $2^{29}$ bytes or more. So the model can differ from the
    original library for HKDF inputs of about $2^{29}$ bytes or more: `info` and the shared
    secret (the salt of the extraction of `secret`) in the key schedule, and the suite
    identifier, the label, `ikm`, `info` and the salt of `labeled_extract_refines` in the
    labeled KDF theorems. A salt longer than the block is hashed as the HMAC key. A shared
    secret from one of the five DHKEMs has at most 64 bytes, so for these KEMs only `info`
    can reach the limit in the key schedule.
11. The `hacspec_lib` shim computes the same as the original library. Nothing checks this.
    The spec's known-answer tests do not compile against the shim, so the shimmed reference
    never ran the RFC test vectors.
12. The models of 6 `std` functions on the real side: `Borrow::borrow`, `str::as_bytes`,
    `<[T]>::join` and its `Join` impl, `hint::must_use` and `fmt::format`. `format` is
    modeled as total and returns the opaque string `Real.fmtString`. If a `Display` impl
    fails, Rust's `format!` panics. The helper `Real.vecOfList` builds a `Vec` and panics
    if the length exceeds `Usize.max`.
13. The key schedule and the labeled KDF functions of hpke-spec are a correct reading of RFC 9180, sections 4 and 5.1. This project does not check it. Other parts of
    hpke-spec differ from the RFC, for example in the all-zero check (section 2).

Axioms. `lake env lean HpkeSim/Axioms.lean` gives, for `key_schedule_base_refines`:

- `propext`, `Classical.choice`, `Quot.sound`.
- 4 formatting axioms. `Aeneas.Std.core.fmt.Formatter` comes from the Aeneas library.
  `Str.Insts.CoreFmtDisplay.fmt`, `hpke_rs_crypto.error.Error.Insts.CoreFmtDisplay.fmt` and
  `alloc.string.ToString.Blanket.to_string` come from the real extraction
  (`lean/Real/FunsExternal.lean`). `Formatter` occurs in the type of the provider
  structure. In the code that the key schedule calls, the three functions occur only on
  error paths. Each is a type or a
  function into an inhabited type, so they are consistent.
- 24 `native_decide` auxiliary axioms. 11 come from `toStr` in the generated `Real` code.
  13 come from the proofs: the 6 label lemmas `Sim.str_*` give 12, and the theorem itself
  gives 1. They trust the Lean compiler as well as the kernel. The kernel cannot evaluate
  `String.toByteArray`, so `decide` does not replace them.

The three KDF theorems depend on the three standard axioms and on the library axiom
`Aeneas.Std.core.fmt.Formatter`.

## 6. Proof structure

The proof uses two rules: `rel_bind_left` takes a step on the real side, and
`rel_bind_right` a step on the reference side. `Rel.lean` also defines the lockstep rule
`rel_bind`, for a matched pair of steps. The two control flows do not match call for call,
so the proof does not use it. hpke-rs groups calls into helper
functions, maps errors after each primitive call and joins several slices in one
`concat`. The reference uses label functions and binary `concat`. The two sides meet only
at the calls of the shared HKDF functions. The proof is manual. Each side needs closed
forms of its small functions, and no lockstep tactic exists yet.

Five representation gaps need a lemma or a relation:

1. HKDF salt. hpke-rs passes `[0x00]`, and RFC 9180 and the reference pass the empty
   string. The two give the same PRK because HMAC pads short keys with zeros
   (`Shared.extract_salt_zero`).
2. Big-endian encoding: `to_be_bytes` against shifts.
3. Identifiers: lookup tables against enum casts.
4. Lengths: values from the provider against constants.
5. Byte strings: `Seq U8` against `Vec U8`.

Under `LengthsStd`, each HKDF-Expand in the key schedule requests at most 255 times the
hash length, so the model cannot fail there (`Shared.expand_ne_none`). This is why `KsRel` has no error case.

A comparison of the two programs during the proof also found two differences outside the
premises. In the PSK and AuthPSK modes, with a nonempty PSK identifier, hpke-rs rejects a
nonempty PSK of fewer than 32 bytes, and the reference accepts it. RFC 9180 puts no length
check in the pseudocode of `VerifyPSKInputs`, and the reference follows it. RFC 9180,
section 9.5, requires at least 32 bytes of entropy in the PSK. For `LabeledExpand`, the reference rejects `L > 255 * Nh`, but hpke-rs checks
only `L > 65535` and leaves the rest to the provider.

## 7. Checks

1. `lake build` in `lean/` passes. No file in `lean/HpkeSim/` or `lean/Shared/` has a `sorry`
   or sets `maxHeartbeats`.
2. `lake env lean HpkeSim/Axioms.lean` prints the axiom lists of section 5.
3. Running `make-ref-shim.sh`, `ref-extract.sh`, `real-extract.sh` and
   `patch-externals.py` again gives files in `lean/Ref` and `lean/Real` that are identical
   to the committed ones (2026-11-02).
4. `scripts/check-short-names.py` finds no name in `lean/Ref` and `lean/Real` that Lean
   binds to a different declaration from the crate-level one
   (Aeneas issue #1458). The script reads text and does not elaborate.

## 8. Reproduce

From the repository root, run `scripts/fetch-upstreams.sh` once. Then, in `tracks/hpke/`:

```bash
./ref-extract.sh && ./real-extract.sh
cd lean && python3 patch-externals.py && lake build
lake env lean HpkeSim/Axioms.lean
for d in Ref Real; do ../../../scripts/check-short-names.py $(ls $d/*.lean | grep -v _Template); done
```

The extraction scripts and `patch-externals.py` overwrite `lean/Ref` and `lean/Real`. The committed files are their
output.
