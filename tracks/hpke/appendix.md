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
9. [Contracts of the replaced crypto functions](#9-contracts-of-the-replaced-crypto-functions)

## 1. Sources

| Role | Code | Commit |
|---|---|---|
| Reference | [`Beneficial-AI-Foundation/hpke-spec`](https://github.com/Beneficial-AI-Foundation/hpke-spec/tree/6d07f6c5d9e0c314d2720bf2903cb91b274912af), old hacspec, a fork of [`cryspen/hpke-spec`](https://github.com/cryspen/hpke-spec/tree/85429a9ab519ca6eb5b286294203cefe75399223) (`85429a9a`) | `6d07f6c5` |
| Reference library | [`hacspec/hacspec` `lib/`](https://github.com/hacspec/hacspec/tree/476eed67) as the fork pins it, replaced by the shim of section 3. `scripts/fetch-upstreams.sh` clones it for reading | `476eed67` |
| Real | [`cryspen/hpke-rs`](https://github.com/cryspen/hpke-rs/tree/e1a4b12d3e630c713a89e97a2a91e4a597f3fc82), manifest version 0.6.1 | `e1a4b12d` (2026-07-16) |

libsignal `fc90b90f` (2026-10-23) locks hpke-rs and hpke-rs-crypto 0.7.0 in its
`Cargo.lock`. `rust/crypto/src/hpke.rs` uses one suite, `Base_X25519_HkdfSha256_Aes256Gcm`:
base mode, DHKEM(X25519, HKDF-SHA256), HKDF-SHA256 and AES-256-GCM. It calls `seal` and
`open` of hpke-rs with its own provider `CryptoProvider` (`rust/crypto/src/hpke/provider.rs`),
which implements `HpkeCrypto`. This track proves `e1a4b12d`. `compare-hpke-rs-0.7.0.sh` takes the
0.7.0 crate files whose checksums libsignal's `Cargo.lock` records and compares their sources
with `e1a4b12d`. They differ only in a `test_util` helper and in formatting in hpke-rs-crypto.

The fork fixes RFC 9180 deviations of the original: a 64-bit sequence counter, length and
all-zero checks in `DH`, a length check in `DeserializePublicKey` and in `AeadOpen`, and no
panic on a missing PSK. Its single-shot `HpkeSeal` and `HpkeOpen` call `ContextS_Seal` and
`ContextR_Open`, as the template of RFC 9180 section 6.1 does. The original called
`AeadSeal` and `AeadOpen` with the base nonce. The results are the same, because a new
context has sequence number 0. The fork test `single_shot_context.rs` compares the two for
every mode and every AEAD. The crypto library of the reference implements only AES-128-GCM
and ChaCha20-Poly1305, so the test expects `CryptoError` for AES-256-GCM and
`UnsupportedAlgorithm` for export-only. It shows a round trip only for the other two AEADs.
The fork is under the Apache License 2.0. The original has no license.
This repository does not include either. `make-ref-shim.sh` builds the work tree
`ref-shim/` from a clone of the fork and `patches/hpke-spec.patch`. Because the fork's
counter is a `U64`, `CtxRel` and `KsRel` in `HpkeSim/KeySchedule/Defs.lean` use `U64` as well.

## 2. Full refinement: what is missing

Full refinement for HPKE is a theorem about the whole public API. The proved layers cover,
in base mode, single-shot `Hpke::seal` and `Hpke::open`, `Context::seal` and `Context::open`
at every sequence number, runs of these calls, `Context::export`, and single-shot
`Hpke::send_export` and `Hpke::receiver_export` (section 4). The reference extraction starts
from `KeySchedule`, `HpkeSeal`, `HpkeOpen`, `ContextS_Seal`, `ContextR_Open`,
`Context_Export`, `SendExport` and `ReceiveExport` (`ref-extract.sh`). The real extraction
covers the whole public surface (section 3). These results are missing:

1. A relational theorem for `Context::seal` and `Context::open` with the export-only AEAD
   (each side has only its own error lemma), and round
   trips (that `open` of the output of `seal` gives the plaintext back).
2. The behavior of a real provider's HKDF-Expand for `8160 < L ≤ 65535`. The export theorems
   take it as the premise `ExportSpec` (section 5).
3. The PSK, Auth and AuthPSK modes. They need the same chain, with their own setup
   functions and the PSK premises. The KEM theorems do not cover `AuthEncap` and
   `AuthDecap`.
4. The KDFs HKDF-SHA384 and HKDF-SHA512. The reference returns an error for them (section
   5, item 5), and `KsRel` needs `Ok` on both sides, so no current relation applies.
5. Keys of another length than 32 bytes in the KEM and setup theorems (section 6). The seal
   and open theorems cover them (section 4).

## 3. Translation

Both programs go through Charon and Aeneas into one Lake project (`lean/`), in the
namespaces `Ref` and `Real`. This track uses Aeneas `nightly-2026.12.17-ab0f217`, Charon
`0.1.343`, Rust `nightly-2026-11-25` and Lean `v4.36.0`, the versions of the SPQR bridge.
Tracks B and D use the same versions. Track A stays on Aeneas `nightly-2026.10.12-d119a47`
and Lean `v4.31.0`. The release bundle goes in `.aeneas-2026.12.17/` at the repository root.

Reference. Aeneas fails on the original `hacspec_lib`, because of the supertraits of
`SeqTrait` (Aeneas issue #1164). A plain-Rust shim with the same names replaces it
(`shim/hacspec-lib`, 147 lines, and 47 more lines of test helpers behind the `kat`
feature). A second shim gives the signatures of the crypto library
(`shim/hacspec_cryptolib`, 74 lines). Charon treats its 8 functions as opaque. With the
`kat` feature, `shim/hacspec_cryptolib/src/kat.rs` gives them real bodies for the tests
(section 5, item 11). The spec
source files are unchanged. The patch changes the manifests and the root toolchain file,
removes the 5 per-crate toolchain files and adds a lockfile.
`ref-extract.sh` runs the extraction, starting from `KeySchedule`, `HpkeSeal`, `HpkeOpen`,
`ContextS_Seal`, `ContextR_Open`, `Context_Export`, `SendExport` and `ReceiveExport`.

Real. hpke-rs is generic over the trait `HpkeCrypto`, which supplies the primitives. Aeneas
turns the trait into a structure, so every function takes an instance as a parameter. Two
source edits change the code. `label: &'static str` became `label: &str`
(`real-work/src/kdf.rs`). Aeneas rejects a `return` inside a loop. So in
`dh_kem::derive_key_pair` (`real-work/src/dh_kem.rs`), the P-curve loop now leaves with
`break Ok(..)` and `break Err(..)`, and a `?` follows the loop. No proof shows that the
edits keep the behavior. Differential tests in `edit-check/` give evidence that they do
(section 7, item 6). `util::xor_bytes` is opaque.
`real-extract.sh` extracts the whole public surface and the types of the trait crate
(`--include hpke_rs_crypto::types`), so the key lengths, the KDF conversion and the AEAD
equality are translated code. The
RustCrypto provider does not extract (Charon issue #1519, then Aeneas issue #1112).

Hand-written Lean. `lean/patch-externals.py` turns the generated templates into the
`FunsExternal.lean` files. On the reference side, it defines `hkdf_extract`, `hkdf_expand`,
`ecdh`, `secret_to_public`, `aead_encrypt` and `aead_decrypt` from the shared models
(section 5). It makes the 2 other functions, `valid_private_key` and `parse_public_key`,
`opaque` declarations, not axioms. It also adds the opaque helpers `Ref.ecdhOther` and
`Ref.secretToPublicOther` for the groups other than X25519. Base mode with X25519 reaches
none of these 4 declarations. On the real side, it replaces 11 of the 36 function axioms
with models. 25 function axioms remain, and section 5 lists the ones that the theorems use.
One `sed` line in `ref-extract.sh` removes a `discriminant` attribute that clashes with an
instance name on the real side. No reference code reads that discriminant.
`lean/patch-externals.py` copies `Real/TypesExternal_Template.lean` to
`Real/TypesExternal.lean`, which keeps 2 type axioms (`core.fmt.builders.DebugStruct`,
`Real.subtle.Choice`). The script moves the 5 externals of the `subtle` and `zeroize` crates
into the namespace `Real`, because the shared dalek library declares the same names and the
site imports both.

## 4. Statements

### 4.1 Definitions

This subsection defines the terms that the statements below use. Paths are relative to
`lean/`.

Notation. For a byte string `x`, `|x|` is the number of bytes of `x`. `Usize.max` is the
largest `usize` value. `maxInfoLen` is `2^61 - 91`, the bound on `info` of RFC 9180, section
7.2.1. Lengths are natural numbers, so `|ct| - 16` is 0 when `|ct| < 16`. A provider is an
instance `inst` of the trait `HpkeCrypto` of hpke-rs. In Lean it is a structure of functions.

Relational triple. `HpkeSim/Rel.lean` defines a relational triple over two Aeneas programs:

```lean
def rel (m₁ : Result α) (m₂ : Result β) (R : α → β → Prop) : Prop :=
  m₁ ⦃ a => m₂ ⦃ b => R a b ⦄ ⦄
```

`⦃ ⦄` is the Aeneas total-correctness triple. If `rel m₁ m₂ R` holds, the real program
`m₁` returns `ok a`, the reference `m₂` returns `ok b`, and `R a b` holds. A panic, an overflow
or divergence on either side makes it false.

Shared models. `Shared/` defines HKDF-Extract and HKDF-Expand, X25519, and for an AEAD model
`m` (`Shared.Aead`: AES-128-GCM, AES-256-GCM or ChaCha20-Poly1305) the functions
`aeadSeal m` and `aeadOpen m`. HMAC, X25519 and the AEAD are opaque (section 5). An AEAD
function or HKDF-Expand returns `some` bytes or `none`, and `none` is a failure. HKDF-Expand
returns `none` for an output of more than `255 * Nh` bytes.

Identifiers. `KemRel`, `KdfIdRel` and `AeadRel` (`HpkeSim/KeySchedule/Defs.lean`) relate a
reference identifier to the hpke-rs identifier of the same algorithm. `realAead` and
`refAead` map an AEAD identifier to `.seal m` for an AEAD with the shared model `m`, and to
`.exportOnly` for the export-only AEAD. `realKem` and `refKem` do the same for KEMs.

AEAD domain. An AEAD domain `D : AeadDomain` is a predicate `D aadLen ptLen` on two lengths.
The AEAD premises apply only to lengths in `D`. No theorem fixes `D`.

Spec. `Sim.RefPure` (`HpkeSim/RefPure.lean`) is a pure Lean form of hpke-spec over the
shared models, for example `keyScheduleBase`, `deriveKeyPair`, `encap` and `sealBase`. It
returns `Option` values. `Agrees r o same` (`HpkeSim/DhKem/Defs.lean`) states that the
program result `r` agrees with the spec value `o`. If `o` is `some v`, then `r` is `Ok a`
with `same a v`. If `o` is `none`, then `r` is an error.

Premises on the provider. `HpkeSim/Kdf/Defs.lean`, `HpkeSim/KeySchedule/Defs.lean` and
`HpkeSim/Provider.lean` define them. Section 5 says which theorem takes which premise.

1. `ExtractIsShared inst alg` and `ExpandIsShared inst alg`: HKDF-Extract and HKDF-Expand of
   `inst` for the KDF `alg` compute the shared model on all inputs, for Expand on every key
   of the hash length. `ExtractIsSharedOn inst alg D` and `ExpandIsSharedOn inst alg D` state
   the same only for lengths in `D`. `baseExtractDom` allows a salt of at most 64 bytes and
   an input of at most `2^61 - 65` bytes. `baseExpandDom` allows an info of at most
   `2^61 - 98` bytes and an output of at most `255 * 32` bytes.
2. `LengthsStd inst`: the key, nonce and digest lengths of `inst` are the RFC 9180 values,
   and 0 for the key and the nonce of the export-only AEAD.
3. `DhIsShared inst`: `dh` of X25519 on two 32-byte keys returns the shared `x25519`, and an
   error for the all-zero output, and only then.
4. `PkIsShared inst`: `secret_to_public` of X25519 on a 32-byte key returns the scalar
   multiplication of the base point.
5. `SealIsShared inst a m D` and `OpenIsShared inst a m D`: the AEAD `a` of the provider
   returns the shared `aeadSeal m` and `aeadOpen m`, for a key of `stdNk a` bytes (the RFC
   9180 key length of `a`) and a 12-byte nonce. Seal needs `D |aad| |pt|` and
   `|pt| + 16 ≤ Usize.max`. Open needs `D |aad| (|ct| - 16)`, where the subtraction gives 0
   when `|ct| < 16`. The AEAD returns an error when the model has no value, and only then.
6. `RngYields inst p rand`: `rand` has 32 bytes, and from the state `p`, the PRNG fills
   the zeroed 32-byte buffer of `Hpke::random` with `rand`.
7. `DhRejectsLen inst`: `dh` of X25519 returns an error when a key does not have 32 bytes.
8. `SetupSpec inst` groups `ExtractIsSharedOn` and `ExpandIsSharedOn` for HKDF-SHA256 on
   `baseExtractDom` and `baseExpandDom`, `LengthsStd`, the premise that the PRNG
   constructor succeeds, `DhIsShared` and `PkIsShared`. `ProviderSpec inst a m D` adds the
   two AEAD premises.

Halves. Most relational theorems below are proved in three parts. A real half states that
the hpke-rs function agrees with a pure Lean function `f`. A reference half states the same
for the hpke-spec function and the same `f`. From the key schedule up, `f` is a function of
`Sim.RefPure`. For the labeled KDF, `f` is the shared model `Shared.extract` or
`Shared.expand`. `rel_of_specs`
(`HpkeSim/Rel.lean`) turns two such one-sided triples and a pointwise implication into a
relational triple. The labeled KDF theorems make this step with `spec_mono`. Each half is
proved from the halves of the functions that its function calls on the same side, for
example `real_derive_key_pair` and `ref_derive_key_pair`. So a relational theorem does not
need a relational theorem about the functions that its programs call. Pairs such as
`GenerateKeyPair` and `derive_key_pair`, which take their arguments in a different form,
have no relational theorem, and no proof needs one. The any-key theorems apply the
single-shot theorems to 32-byte keys. For other key lengths, `rel_of_specs` joins two
one-sided lemmas (`real_seal_bad` and `ref_seal_bad`, or `real_open_bad` and `ref_open_bad`)
that state an error on each side. `real_random` states that `Hpke::random` returns the bytes
of the premise `RngYields`, not a value of `Sim.RefPure`.

### 4.2 Single-shot theorems

The key schedule theorem (`lean/HpkeSim/KeySchedule/Proofs.lean`):

```lean
theorem key_schedule_base_refines (inst : HpkeCrypto C P E1 E2)
    (self : Real.Hpke C P E1 E2) (hm : self.mode = .Base)
    (hX : ExtractIsShared inst self.kdf_id) (hE : ExpandIsShared inst self.kdf_id)
    (hL : LengthsStd inst) (hP : ∃ p, inst.prng = ok p)
    (k d a) (hS : d = .HKDF_SHA256)
    (hk : KemRel k self.kem_id) (hd : KdfIdRel d self.kdf_id) (ha : AeadRel a self.aead_id)
    (ss info psk psk_id rss rinfo rpsk rpsk_id)
    (h1 : rss.b.val = ss.val) (h2 : rinfo.b.val = info.val)
    (hpsk : psk.val = []) (hpsk_id : psk_id.val = [])
    (hrpsk : rpsk.b.val = []) (hrpsk_id : rpsk_id.b.val = [])
    (hinfo : 200 + info.val.length ≤ Usize.max) :
    rel (Real.Hpke.key_schedule inst self ss info psk psk_id)
        (Ref.KeySchedule (.mode_base, k, d, a) rss rinfo rpsk rpsk_id) KsRel
```

`KsRel r s` states that both sides return `Ok` and that the two contexts have equal key,
base nonce, sequence number and exporter secret. The relation does not compare the `Hpke`
value with a fresh PRNG that the real context also carries.

The relational key schedule theorems are corollaries of two unary theorems against
`Sim.RefPure.keyScheduleBase s ss info` (`lean/HpkeSim/RefPure.lean`). This function is a pure
Lean form of the hpke-spec `KeySchedule`, not a second reading of RFC 9180. The reference
theorem proves that hpke-spec computes it, so the relational theorems do not trust it.
`realCtx` and `refCtx` read the key, the base nonce, the sequence number and the exporter
secret of a context as a spec `Ctx`. The suite `s` comes from the configuration, through
`realKem` and `realAead` on the real side and `refKem` and `refAead` on the reference side.
`realKem` is `none` for the KEMs that RFC 9180 does not list.

1. `ref_key_schedule_base_spec`: for HKDF-SHA256, an empty PSK and PSK identifier and
   `200 + |info| ≤ Usize.max`, `KeySchedule` returns `Ok t` with
   `refCtx t = keyScheduleBase ⟨refKem k, refAead a⟩ ss info`. It takes no premise on the
   provider.
2. `real_key_schedule_base_spec_on`: for HKDF-SHA256, `realKem self.kem_id = some kem`,
   base mode with an empty PSK and PSK identifier, and `200 + |info| ≤ Usize.max`,
   `Hpke::key_schedule` returns `Ok c` with
   `realCtx c = keyScheduleBase ⟨kem, realAead self.aead_id⟩ ss info`. The context is well
   formed for the suite (`Ctx.Wf`), and its `Hpke` value keeps the mode and the three
   algorithms of `self`. It takes the HKDF premises on domains `DX` and `DE`, as
   `key_schedule_base_refines_on` does, with `LengthsStd` and the PRNG premise.
3. `real_key_schedule_base_spec`: item 2 with the premises on `baseExtractDom` and
   `baseExpandDom`, for `|ss| ≤ 64` and `|info| ≤ maxInfoLen`.

`key_schedule_base_refines_on` follows from items 1 and 2 with `rel_of_specs`. `key_schedule_base_refines` and `key_schedule_base_refines_base` are its instances.

Three lemma-level theorems in `lean/HpkeSim/Kdf/Proofs.lean` have the same form:
`labeled_extract_refines`, `labeled_extract_refines_zero_salt` (real salt `[0x00]` against
reference salt empty) and `labeled_expand_refines`. Their relation `OkRel` states that both
sides return `Ok` with equal bytes.

The DHKEM theorems (`lean/HpkeSim/DhKem/Proofs.lean`) have the same form, against `encap pkR rand`
and `decap enc skR` of `Sim.RefPure`, with `Agrees` of section 4.1.

1. `ref_encap_spec`: for a 32-byte `pkR` and `19 + |rand| ≤ Usize.max`,
   `Encap DHKEM_X25519_HKDF_SHA256 pkR rand` agrees with `encap pkR rand`: equal shared
   secret and equal `enc`. It takes no premise on the provider. The reference HKDF is the
   shared model (section 5), which accepts inputs of any length. The bound on `rand` only
   rules out an overflow of the concatenation. It is not the SHA-256 message limit.
   `encap_refines` uses 32 bytes of `rand`, because `RngYields` fixes the length.
2. `ref_decap_spec`: for a 32-byte `enc` and `skR`, `Decap` agrees with `decap enc skR`.
3. `real_encap_spec`: for `hpke.kem_id = DhKem25519`, a 32-byte `pkR`, the HKDF premises
   on the base-mode domains, `DhIsShared`, `PkIsShared` and `RngYields inst hpke.prng rand`,
   `kem::encaps` agrees with `encap pkR rand`. The returned `Hpke` value keeps the mode and
   the three algorithms of `hpke`.
4. `real_decap_spec`: for 32-byte `enc` and `skR` and the same premises without
   `RngYields`, `kem::decaps` for `DhKem25519` agrees with `decap enc skR`.

`encap_refines` and `decap_refines` follow from them with `rel_of_specs`. The inputs have
equal bytes, and the reference randomness is the `rand` of the real generator. `EncapRel`
and `DecapRel` state that both sides return `Ok` with the same bytes, or both sides return
an error. Both sides return an error exactly when the X25519 output is all zero.

The setup theorems (`lean/HpkeSim/Setup/Proofs.lean`) have the same form, against
`setupBaseS a pkR info rand` and `setupBaseR a enc skR info` of `Sim.RefPure`. These run
`encap` or `decap`, then `keyScheduleBase ⟨x25519, a⟩` on the shared secret. Both sides
use the suite DHKEM(X25519, HKDF-SHA256), HKDF-SHA256 and any AEAD `a`.

1. `ref_setup_base_s_spec`: for a 32-byte `pkR`, `19 + |rand| ≤ Usize.max` and
   `200 + |info| ≤ Usize.max`, `SetupBaseS (mode_base, DHKEM_X25519_HKDF_SHA256,
   HKDF_SHA256, a) pkR info rand` agrees with `setupBaseS (refAead a) pkR info rand`:
   equal `enc` and `refCtx` of the context equal to the spec context.
2. `ref_setup_base_r_spec`: for a 32-byte `enc` and `skR` and the same bound on `info`,
   `SetupBaseR` agrees with `setupBaseR (refAead a) enc skR info`.
3. `real_setup_sender_spec`: for base mode, `DhKem25519`, `HkdfSha256`, `SetupSpec inst`,
   `RngYields inst self.prng rand`, a 32-byte `pkR`, `200 + |info| ≤ Usize.max` and
   `|info| ≤ maxInfoLen`, `Hpke::setup_sender` with no PSK, no PSK identifier and no sender
   key agrees with `setupBaseS (realAead self.aead_id) pkR info rand`. The context keeps
   the mode and the three algorithms of `self`.
4. `real_setup_receiver_spec`: for 32-byte `enc` and `skR` and the same premises without
   `RngYields`, `Hpke::setup_receiver` agrees with `setupBaseR (realAead self.aead_id) enc
   skR info`. The context keeps the mode and the three algorithms of `self`.

`setup_sender_refines` and `setup_receiver_refines` follow from them with `rel_of_specs`,
for `AeadRel a self.aead_id`. The inputs have equal bytes, and the reference randomness is
the `rand` of the real generator. `SetupSRel` and `SetupRRel` state that both sides return
`Ok` with contexts that satisfy `CtxRel` (and on the sender side the same `enc` bytes), or
both sides return an error. Both sides return an error exactly when the X25519 output is
all zero.

The premises can hold together. `lean/HpkeSim/Witness/Defs.lean` defines a provider `instR rand`
that computes HKDF, X25519 and the three AEADs with the shared models, has the RFC lengths, and
has a PRNG that yields `rand` when `|rand| ≤ Usize.max`. Its AEAD methods return an error for
export-only. It fails on the other operations.
In `lean/HpkeSim/Witness/Proofs.lean`, `Sim.Witness.providerSpec` proves
`ProviderSpec (instR rand) a m D` for every AEAD `a` with `realAead a = .seal m` and every
domain `D`. `Sim.Witness.rngYields` proves `RngYields` for every 32-byte `rand`, and
`Sim.Witness.dhRejectsLen` proves `DhRejectsLen (instR rand)`.
`Sim.Witness.key_schedule_instance` applies the relational theorem to `inst`, the provider
with an all-zero PRNG output, for the suite DHKEM(X25519, HKDF-SHA256), HKDF-SHA256,
AES-128-GCM, with empty shared secret, `info`, PSK and PSK identifier.
`Sim.Witness.real_key_schedule_instance` applies the real half to `instR rand`, with the
premises taken from `providerSpec`.
`Sim.Witness.seal_instance` and `Sim.Witness.open_instance` apply `seal_base_refines_any_key`
and `open_base_refines_any_key` to `inst` for the suite DHKEM(X25519, HKDF-SHA256),
HKDF-SHA256, AES-256-GCM, with 32-byte keys equal to `x25519Base` and empty `info`, AAD and
plaintext or ciphertext.

The seal and open theorems (`lean/HpkeSim/SealOpen/Proofs.lean`) have the same form, against
`sealBase m pkR info aad pt rand` and `openBase m enc skR info aad ct` of `Sim.RefPure`.
These run `setupBaseS` or `setupBaseR` for the AEAD `.seal m`, then one `ctxSeal` or
`ctxOpen` on the new context (`sealBase_ctx`, `openBase_ctx`). `m` is one of the three AEADs
of `Shared.Aead`.

1. `ref_seal_base_spec`: for `refAead a = .seal m`, a 32-byte `pkR`,
   `19 + |rand| ≤ Usize.max`, `200 + |info| ≤ Usize.max` and `|pt| + 16 ≤ Usize.max`,
   `HpkeSeal (mode_base, DHKEM_X25519_HKDF_SHA256, HKDF_SHA256, a) pkR info aad pt none
   none none rand` agrees with `sealBase m pkR info aad pt rand`: equal `enc` and equal
   ciphertext.
2. `ref_open_base_spec`: for `refAead a = .seal m`, a 32-byte `enc` and `skR` and
   `200 + |info| ≤ Usize.max`, `HpkeOpen` on the ciphertext `(enc, ct)` agrees with
   `openBase m enc skR info aad ct`.
3. `real_seal_base_spec`: for base mode, `DhKem25519`, `HkdfSha256`,
   `realAead self.aead_id = .seal m`, `SetupSpec inst`, `SealIsShared inst self.aead_id m D`,
   `RngYields inst self.prng rand`, a 32-byte `pkR`, the two bounds on `info`,
   `|pt| + 16 ≤ Usize.max` and `D |aad| |pt|`, `Hpke::seal` with no PSK, no PSK identifier
   and no sender key agrees with `sealBase m pkR info aad pt rand`.
4. `real_open_base_spec`: for 32-byte `enc` and `skR`, the same premises without
   `RngYields`, `SealIsShared`, `|pt| + 16 ≤ Usize.max` and `D |aad| |pt|`, and with
   `OpenIsShared` and `D |aad| (|ct| - 16)`, `Hpke::open` with no PSK, no PSK identifier and no sender key
   agrees with `openBase m enc skR info aad ct`.

`seal_base_refines` and `open_base_refines` do not join these halves. They follow the two
programs instead, for `AeadRel a self.aead_id`. `setup_sender_sim` or `setup_receiver_sim`
(`lean/HpkeSim/Context/Proofs.lean`) relates the two setups and, on success, gives contexts
with `SimInv m a c t` and the AEAD of `self`. Then `context_seal_refines` or
`context_open_refines` relates the two context calls, and `rel_bind` joins the two
theorems. The inputs have equal bytes, and the reference randomness is the
`rand` of the real generator. `SealRel` states that both sides return `Ok` with equal `enc`
and ciphertext bytes, or both sides return an error. `OpenRel` states the same for the
plaintext. Both sides return an error exactly when the X25519 output is all zero or the
shared AEAD has no value.

`sealBase` and `openBase` take a `Shared.Aead`, so they do not exist for the export-only
AEAD. Four one-sided lemmas cover it. `real_seal_export_only` and `real_open_export_only`
state that `Hpke::seal` and `Hpke::open` return an error for `self.aead_id = HpkeExport`,
under the premises of the setup theorems. `ref_seal_export_only` and
`ref_open_export_only` state the same for `HpkeSeal` and `HpkeOpen` with `Export_only`.

`seal_base_refines_any_key` and `open_base_refines_any_key`
(`lean/HpkeSim/KeyLen/Proofs.lean`) drop the 32-byte conditions on `pkR`, `enc` and `skR`.
They take the premises of `seal_base_refines` and `open_base_refines` and one more,
`DhRejectsLen inst`: `dh` of X25519 returns an error when `pk` or `sk` does not have 32
bytes. If all keys have 32 bytes, they are the existing theorems. Otherwise both sides
return an error. The reference returns `DeserializeError` or `ValidationError` before the
X25519 call with the bad key. hpke-rs passes the key to `dh`, which returns an error by
`DhRejectsLen`.

### 4.3 Multi-shot contexts

The context theorems (`lean/HpkeSim/Context/`) relate `Context::seal` and `Context::open` of
hpke-rs to `ContextS_Seal` and `ContextR_Open` of the reference, for every sequence number,
against `ctxSeal`, `ctxOpen`, `ctxStep` and `ctxRun` of `Sim.RefPure`. `ctxSeal` and
`ctxOpen` call the shared AEAD with the key and `computeNonce`, the base nonce xor
`I2OSP(seq, Nn)`, with `Nn` the length of the base nonce. They return no value when the AEAD has none or when `seq ≥ maxSeq`, and
`maxSeq` is `2^64 - 1` for the three AEADs. `ctxStep` keeps the context when the call has no
value. `CtxLen m x` states that the key has `Nk` bytes, the base nonce has 12 bytes and
`seq ≤ maxSeq`.

1. `ref_context_s_seal_spec`: for `refAead a = .seal m`, `CtxLen m (refCtx t)` and
   `|pt| + 16 ≤ Usize.max`, `ContextS_Seal a t aad pt` agrees with `ctxSeal m (refCtx t)`:
   equal ciphertext, and `refCtx` of the new context is the spec context.
   `ref_context_r_open_spec` states the same for `ContextR_Open` and `ctxOpen`, without the
   bound on `pt`.
2. `real_context_seal_spec`: for `realAead c.hpke.aead_id = .seal m`, `LengthsStd`,
   `SealIsShared inst c.hpke.aead_id m D`, `CtxLen m (realCtx c)`, `D |aad| |pt|` and
   `|pt| + 16 ≤ Usize.max`, `Context::seal` agrees with one `ctxStep`. The new context is
   the context of the step, and its `hpke` field is the one of `c`. `real_context_open_spec`
   states the same with `OpenIsShared` and `D |aad| (|ct| - 16)`.
3. `ref_context_s_seal_export_only` and `ref_context_r_open_export_only`: if `refCtx t` is
   well formed for an export-only suite, `ContextS_Seal` and `ContextR_Open` with
   `Export_only` return an error. On the real side, `real_context_seal_export` and `real_context_open_export`
   (`lean/HpkeSim/SealOpen/Proofs.lean`) state that `Context::seal` and `Context::open` return
   `InvalidConfig` and keep the context. No relational lemma joins the two sides.

`SimInv m a c t` (`lean/HpkeSim/Context/Defs.lean`) is `CtxRel c t`, `refAead a = .seal m`,
`realAead c.hpke.aead_id = .seal m` and `(realCtx c).Wf ⟨x25519, .seal m⟩`. The step
theorems:

```lean
theorem context_seal_refines (inst : HpkeCrypto C P E1 E2)
    (hL : LengthsStd inst) (m : Shared.Aead) (D : AeadDomain) (a : Ref.hpke_aead.AEAD)
    (c : Real.Context C P E1 E2) (t : Seq U8 × Seq U8 × U64 × Seq U8)
    (h : SimInv m a c t) (hseal : SealIsShared inst c.hpke.aead_id m D)
    (aad pt : Slice U8) (raad rpt : Seq U8)
    (h1 : raad.b.val = aad.val) (h2 : rpt.b.val = pt.val)
    (hD : D aad.val.length pt.val.length) (hpt : pt.val.length + 16 ≤ Usize.max) :
    rel (Real.Context.seal inst c aad pt) (Ref.ContextS_Seal a t raad rpt) (StepRel m a t)
```

`StepRel m a t r s` states that both sides return `Ok` with equal bytes and new contexts
that satisfy `SimInv`, or both sides return an error and the new real context satisfies
`SimInv` with the old `t`. The relation takes `t`, because the reference returns no context
on error. `context_open_refines` has the same form with `OpenIsShared` and
`D |aad| (|ct| - 16)`.

A run is a list of calls. `RealOp` and `RefOp` are a seal or an open with its inputs.
`realRun` and `refRun` make the calls one after the other, and return the result of each
call and the last context. `refRun` keeps the old context after an error. They are Lean
definitions in the statement, not translated code. `OpOk D` gives the length conditions of
one call.

1. `real_run_spec`: for `realAead c.hpke.aead_id = .seal m`, `LengthsStd`, both AEAD
   premises, `CtxLen m (realCtx c)` and `OpOk D` for every call, `realRun` agrees with
   `ctxRun` call by call, and the last context is the last spec context.
2. `ref_run_spec`: for `refAead a = .seal m`, `CtxLen m (refCtx t)` and
   `|pt| + 16 ≤ Usize.max` for every seal, `refRun` agrees with `ctxRun`.
3. `run_refines`: for `SimInv m a c t`, `LengthsStd`, both AEAD premises, calls of equal
   kind and bytes and `OpOk D` for every call, `realRun` and `refRun` satisfy `RunRel m a`: the
   results satisfy `OutRel` call by call (equal bytes, or an error on both sides), and the
   last contexts satisfy `SimInv`.
4. `setup_sender_run_refines`: for the premises of `setup_sender_refines` with
   `ProviderSpec inst self.aead_id m D` in place of `SetupSpec`, and
   `realAead self.aead_id = .seal m`, both setups return an error, or both return `Ok` with
   equal `enc` and contexts `c` and `t` with `RunsAgree inst m a D c t`: `run_refines` holds
   from `c` and `t` for all lists of calls of equal kinds and bytes with `OpOk D`.
   `setup_receiver_run_refines` states the same for
   the receiver.

Three lemmas about the spec (`lean/HpkeSim/Context/SpecLemmas.lean`) need no translated code.
`ctxStep_at_limit` states that a step at `seq = 2^64 - 1` returns no value and keeps the
context. `ctxRun_limit` states that from `seq ≥ maxSeq` every call of a run returns no value
and the context stays. With items 1 and 2 above, both programs then return an error. No
theorem states this for the programs directly. `computeNonce_inj` states that two contexts
with the same base nonce of at least 8 bytes and sequence numbers below `2^64` have equal
nonces only if their sequence numbers are equal.

### 4.4 Secret export

The export theorems (`lean/HpkeSim/Export/Proofs.lean`) relate `Context::export`,
`Hpke::send_export` and `Hpke::receiver_export` to `Context_Export`, `SendExport` and
`ReceiveExport`, against `ctxExport`, `sendExportBase` and `receiveExportBase` of
`Sim.RefPure` and `lean/HpkeSim/Export/Defs.lean`. `ctxExport s x expCtx L` is
`LabeledExpand(exporter_secret, "sec", expCtx, L)` for `L ≤ 8160`, and has no value
above. The theorems hold for every AEAD identifier, export-only included, and every `L`.

1. `ref_context_export_spec`: for `22 + |expCtx| ≤ Usize.max`, `Context_Export` with the
   base-mode configuration agrees with `ctxExport`. It takes no premise on the provider.
2. `real_context_export_spec`: for `c.hpke.kem_id = DhKem25519`,
   `c.hpke.kdf_id = HkdfSha256`, `ExpandIsSharedOn inst .HkdfSha256 exportExpandDom`, a
   32-byte exporter secret, `|expCtx| ≤ 2^61 - 120` and `22 + |expCtx| ≤ Usize.max`,
   `Context::export` agrees with `ctxExport`.
3. `ref_send_export_spec` and `ref_receive_export_spec`: for 32-byte keys, the bounds on
   `rand`, `info` and `expCtx` of the reference halves, and `none` for the optional
   arguments, `SendExport` and `ReceiveExport` agree with `sendExportBase` and
   `receiveExportBase`. `ReceiveExport` does not use the ciphertext part of its input.
4. `real_send_export_spec` and `real_receiver_export_spec`: for base mode, `DhKem25519`,
   `HkdfSha256`, `ExportSpec inst`, 32-byte keys, the two bounds on `info`, the two bounds on
   `expCtx` and, for the sender, `RngYields`, `Hpke::send_export` and
   `Hpke::receiver_export` agree with `sendExportBase` and `receiveExportBase`.

The relational theorems follow with `rel_of_specs`:

```lean
theorem context_export_refines (inst : HpkeCrypto C P E1 E2) (c : Real.Context C P E1 E2)
    (hkem : c.hpke.kem_id = .DhKem25519) (hkdf : c.hpke.kdf_id = .HkdfSha256)
    (hE : ExpandIsSharedOn inst .HkdfSha256 exportExpandDom)
    (a : Ref.hpke_aead.AEAD) (ha : AeadRel a c.hpke.aead_id)
    (t : Seq U8 × Seq U8 × U64 × Seq U8)
    (hct : CtxRel c t) (hexp : c.exporter_secret.val.length = 32)
    (expCtx : Slice U8) (rexpCtx : Seq U8) (L : Usize)
    (h1 : rexpCtx.b.val = expCtx.val)
    (hctx : expCtx.val.length ≤ 2 ^ 61 - 120) (hctx' : 22 + expCtx.val.length ≤ Usize.max) :
    rel (Real.Context.export inst c expCtx L)
      (Ref.Context_Export (.mode_base, .DHKEM_X25519_HKDF_SHA256, .HKDF_SHA256, a) t rexpCtx L)
      ExportRel
```

`ExportRel` states that both sides return `Ok` with equal bytes, or both return an error.
`send_export_refines` takes the premises of item 4 for the sender, `AeadRel a self.aead_id`
and inputs with equal bytes, and its relation `SendExportRel` also compares `enc`.
`receiver_export_refines` has the same form with `ExportRel`.

For `8160 < L ≤ 65535`, the reference returns `InvalidParameters` from `LabeledExpand`, and
hpke-rs passes `L` to the provider. `ExportSpec` says that the provider then returns an
error, so both sides return an error. For `L > 65535`, `Context.export` and `Context_Export` both
return an error without an Expand call. `send_export` and `receiver_export` call the provider in
setup first, so for them the premises of setup still apply.

## 5. Trusted base

Premises. They appear in the statement.

1. `ExtractIsShared inst alg`: for the KDF of the suite, the provider's `kdf_extract`
   returns the shared model's HKDF-Extract. `key_schedule_base_refines_base` takes the
   weaker `ExtractIsSharedOn inst .HkdfSha256 baseExtractDom` in its place: only for a
   salt of at most 64 bytes and an input of at most `2^61 - 65` bytes. It then also needs
   `|ss| ≤ 64` and `|info| ≤ 2^61 - 91`, the limit of RFC 9180, 7.2.1.
2. `ExpandIsShared inst alg`: for the KDF of the suite and a PRK of hash length, the
   provider's `kdf_expand` returns the shared model's HKDF-Expand. If the model fails, the
   provider returns some error. RFC 5869 requires a PRK of at least the hash length, and
   the key schedule passes exactly that length. `key_schedule_base_refines_base` takes
   `ExpandIsSharedOn inst .HkdfSha256 baseExpandDom`: for every output of at most
   `255 * 32` bytes and every info of at most `2^61 - 98` bytes. All three key
   schedule theorems are instances of `key_schedule_base_refines_on`. It takes the
   premises on any domains `DX` and `DE` that contain the three extract inputs of the key
   schedule, and, for expansion, every labeled info of at most 200 bytes with every
   output of at most 64 bytes.
3. `LengthsStd inst`: the provider's `Nk`, `Nn` and `Nh` are the RFC 9180 values. For the
   export-only AEAD, where RFC 9180 Table 5 gives N/A, `Nk` and `Nn` are 0, as in hpke-rs.
4. The provider's PRNG call succeeds.
5. The KDF is HKDF-SHA256 (`hS`). The original hacspec cryptolib supports only SHA-256 for
   HKDF. For SHA-384 and SHA-512 the reference fails, and the theorem does not apply.
6. Base mode, with an empty PSK and PSK identifier on both sides.
7. `200 + |info| ≤ Usize.max`, so that no concatenation overflows.
8. The inputs correspond: equal shared secret and `info` bytes, and matching KEM, KDF and
   AEAD identifiers.

The KEM theorems (section 4) take a different set of premises. They take premises 1 and 2
on the base-mode domains (`ExtractIsSharedOn` and `ExpandIsSharedOn` for HKDF-SHA256),
`DhIsShared`, `PkIsShared` and, for encapsulation, `RngYields inst hpke.prng rand`
(section 4). Their keys have 32 bytes, and the inputs of the two sides have equal bytes.
They do not take premises 3 to 8: no condition on the mode, the PSK, `info` or the shared
secret applies to them.

The seal and open theorems take `SetupSpec inst`: premises 1 and 2 on the base-mode
domains, premises 3 and 4, `DhIsShared` and `PkIsShared`. Seal also takes the AEAD premise
`SealIsShared` on the AEAD domain `D`, and open takes `OpenIsShared`. Seal also takes `RngYields`.
They take premises 5 to 7 and the bound `|info| ≤ maxInfoLen`, 32-byte keys, equal bytes
on both sides, matching identifiers and an AEAD other than export-only. Seal also takes
`|pt| + 16 ≤ Usize.max` and `D |aad| |pt|`, and open takes `D |aad| (|ct| - 16)`. The
theorems say nothing outside `D`. `D` is a parameter, and no theorem fixes it.
`seal_base_refines_any_key` and `open_base_refines_any_key` take the same premises without
the 32-byte keys, and add `DhRejectsLen`.

The context step and run theorems take `LengthsStd` and the AEAD premises on `D`. The step
theorems take the premise of their direction. `real_run_spec`, `run_refines` and the two
setup corollaries take both, also for a run with one kind of call. They take no HKDF,
X25519 or PRNG premise, except the setup corollaries, which take `ProviderSpec` and, for the
sender, `RngYields`. The context is well formed, and every call satisfies `OpOk D`.

The export theorems take a wider HKDF-Expand premise. `exportExpandDom n L` is
`n ≤ 2^61 - 98 ∧ L ≤ 65535`. hpke-rs rejects `L > 65535` and passes every smaller `L` to the
provider, but `baseExpandDom` stops at `L ≤ 8160`. `ExportSpec inst` is `SetupSpec inst` and
`ExpandIsSharedOn inst .HkdfSha256 exportExpandDom`. The shared Expand has no value for
`L > 8160`, so for `8160 < L ≤ 65535` the premise asks the provider to return an error. The
RustCrypto `hkdf` crate returns `InvalidLength` there. `Sim.Witness.exportSpec` proves
`ExportSpec (instR rand)`. `real_context_export_spec` and `context_export_refines` take only
the Expand part. The export theorems also take `|exporter_context| ≤ 2^61 - 120`, the bound
of RFC 9180, Table 4, which keeps the labeled info in `exportExpandDom`, and
`22 + |exporter_context| ≤ Usize.max`, which rules out an overflow of the concatenation.

`ProviderSpec` and `hD` can be met for a real provider when its AEAD computes the shared
model on `D`. The table gives `D` for the two named providers. Each value is the largest
bound at which the provider returns a value without a panic. If the provider accepts more
than NIST SP 800-38D allows, the value is the NIST bound. No theorem proves these values,
because neither provider extracts.

| Provider | AEAD | `D aadLen ptLen` |
|---|---|---|
| RustCrypto (hpke-rs `rust_crypto_provider`) | AES-128-GCM, AES-256-GCM | `ptLen ≤ 2^36 - 32` and `aadLen ≤ 2^36` |
| RustCrypto | ChaCha20-Poly1305 | `ptLen ≤ 2^38 - 128` |
| libsignal `fc90b90f` | AES-256-GCM | `ptLen ≤ 2^36 - 48` and `aadLen ≤ 2^61 - 1` |

Outside `D`, the providers act as follows.

1. RustCrypto AES-GCM: `aes-gcm` 0.10.3 accepts up to `2^36` bytes, which is above the NIST
   bound. The bound is a condition on the caller, and the code does not enforce it.
2. RustCrypto ChaCha20-Poly1305: from `2^38 - 127` to `2^38 - 65` bytes, seal panics. Open
   panics only after a valid tag, and a wrong tag gives an error. From `2^38 - 64` bytes on,
   both return an error.
3. libsignal: above `2^36 - 48` bytes, the keystream call panics. The AAD bound comes from
   `8 * self.ad_len as u64` (`rust/crypto/src/aes_gcm.rs`, line 96), which overflows for
   `aadLen ≥ 2^61`.

The HKDF premises cover only the suite's KDF, only PRKs of hash length, and any error
value. Their unrestricted form still asks for every input length, which no real provider
meets. The `On` form of `key_schedule_base_refines_base` asks only for a length domain that
contains the base-mode inputs. A correct HKDF meets it.
`LengthsStd` fixes the lengths for every AEAD and KDF, and the PRNG premise asks the PRNG
call to succeed. hpke-rs is generic, so the theorem holds
for every provider that satisfies them. No extracted provider discharges premises 1 to 4,
because the RustCrypto provider does not extract. The witness of section 4 is a model, not
a real provider. For an extracted provider, premise 3 also needs models of the three trait
default methods, which are axioms in the generated Lean today.

Trusted definitions. `#print axioms` does not show them.

9. The shared HKDF model (`lean/Shared/Hkdf.lean`). `hmacBlock` (HMAC on a normalized key)
   and `longKey` (the hashed form of a key longer than the block) are opaque. The RFC 2104
   key padding (`normKey`), HKDF-Extract and HKDF-Expand (RFC 5869) are defined from them.
   Both sides use this one model. The theorem says nothing about HMAC or SHA-2. The model
   has no SHA-256 message limit. hacspec's SHA-256 computes `msg.len() * 8` as a `usize`.
   On a 64-bit target, a debug build panics on a message of `2^61` bytes or more, and a
   release build wraps. So the unrestricted theorems also cover inputs of that size, where
   hacspec does not compute SHA-256. `key_schedule_base_refines_base` excludes them through
   `baseExtractDom` and `baseExpandDom`. On a 32-bit target the limit is `2^29` bytes, and
   these domains do not exclude it.
10. The reference model of the crypto library (`lean/Ref/FunsExternal.lean`). It defines
    `hkdf_extract` and `hkdf_expand` from the shared model for SHA-256. For SHA-384 and SHA-512
    it returns `UNSUPPORTED_ALGORITHM`, as the original cryptolib does. It defines `ecdh` and
    `secret_to_public` for X25519 from the opaque shared X25519 (`lean/Shared/X25519.lean`), and
    `aead_encrypt` and `aead_decrypt` for all three AEADs from the opaque shared AEAD
    (`lean/Shared/Aead.lean`). A key or a nonce of the wrong length panics, as a debug build
    does. A release build pads a short key with zeros, but every caller in base mode passes the
    right lengths. The models ignore the internal length and allocation limits of hacspec's
    primitives, for example an AES-GCM buffer of `2^63` bytes. hacspec panics there, and the
    models do not. No theorem excludes these lengths. A ciphertext shorter than 16 bytes panics
    in `aead_decrypt`, as `ciphertext.len() - 16` does. The model differs from hacspec in two
    ways. hacspec returns `UNSUPPORTED_ALGORITHM` for AES-256-GCM, and the model uses the shared
    AEAD. A failure of the shared seal is `CRYPTO_ERROR`, but hacspec never fails there. The
    real side calls the provider. `SealIsShared` and `OpenIsShared` (section 4) tie the
    provider's AEAD to the same shared model, and the seal and open theorems use them. The other
    groups stay opaque (`Ref.ecdhOther`, `Ref.secretToPublicOther`, `valid_private_key`,
    `parse_public_key`). They are `opaque` declarations, not axioms, so `#print axioms` does not
    show them. The KEM theorems do not reach them.
11. The `hacspec_lib` shim computes the same as the original library, with two known
    differences. If the right operand of XOR on `Seq<u8>` is shorter than the left, the
    shim panics, and the original fills the rest of the result with zeros. If `update_slice`
    copies 0 bytes to a start past the end, the shim panics, and the release build of the
    original does nothing. The reference calls each of them once, in `ComputeNonce`: XOR on
    two operands of `Nn` bytes, and `update_slice` of 8 bytes at `Nn - 8` with `Nn ≥ 8`.
    No proof checks the rest of the shim. The test vectors below run the parts of it that
    they reach.
    With the `kat` Cargo feature, the shim also gives real bodies to the 8 crypto functions
    of section 9, and the test helpers of `hacspec_lib`. The bodies use x25519-dalek for
    X25519 and RustCrypto crates for P-256, HMAC-SHA256 and the AEADs. Then
    `cargo test --features kat` runs the tests of hpke-spec on the shimmed reference: RFC
    9180 test vectors, 4 single vectors, `DeriveKeyPair` and 15 error and boundary tests.
    They pass. On x86-64, the vector test runs 24 vectors: the four modes, X25519 and P-256,
    HKDF-SHA256, and AES-128-GCM, ChaCha20-Poly1305 or export-only. On other targets, it
    skips AES-128-GCM and runs 16. Unit tests in `shim/hacspec_cryptolib/src/kat.rs` check
    three points of the contracts: P-256 private keys reduced modulo `n`, the HKDF-Expand
    length limit and the AES-256-GCM error. The tests run the Rust code, not the Lean
    translation, and the Lean side uses the shared models in place of these crates. The
    extraction build does not turn on the feature, so the translation does not change.
12. The models of 11 functions on the real side: `Borrow::borrow`, `str::as_bytes`,
    `<[T]>::join` and its `Join` impl, `hint::must_use`, `fmt::format`,
    `Option::unwrap_or_default`, `Default` for slices, `Vec::as_slice`, `to_string` and
    `util::xor_bytes`. `format` and `to_string` are modeled as total and return the opaque
    string `Real.fmtString`. Every formatted string is the same in Lean: error messages and also
    the `Display` output of `Hpke`, where Rust gives distinct names such as `Base`. No theorem
    reads these strings. If a `Display` impl fails, Rust panics. `xor_bytes` panics when the
    lengths differ, as its `assert_eq!` does. The helper `Real.vecOfList` builds a `Vec` and
    panics if the length exceeds `Usize.max`. Rust caps an allocation at `isize::MAX` bytes, so
    the model accepts lengths between the two bounds where Rust panics.
13. The hacspec spec is a correct reading of RFC 9180. This project does not check it.

Axioms. `lake comparator` (section 7) permits these axioms, and `key_schedule_base_refines`
depends on all of them:

- `propext`, `Classical.choice`, `Quot.sound`.
- 2 formatting axioms, `Str.Insts.CoreFmtDisplay.fmt` and
  `hpke_rs_crypto.error.Error.Insts.CoreFmtDisplay.fmt`. They come from the real
  extraction (`lean/Real/FunsExternal.lean`), where Aeneas declares each function without
  a translated body as an `axiom`. The first is `impl Display for str` of Rust `core`
  (`core/src/fmt/mod.rs`), and the second is `impl Display for Error` of hpke-rs-crypto
  (`traits/src/error.rs`, line 55). hpke-rs uses them when it maps an error to an
  `HpkeError`. The first is an argument of the `to_string` model (item 12), which does not
  call it. The second is an argument of `core.fmt.rt.Argument.new_display` of the Aeneas
  library, which discards it and returns `ok ()`. They occur only on error paths. Each is a
  function into an inhabited type, so they are consistent.

`#print axioms` gives the same list for `key_schedule_base_refines_on`,
`key_schedule_base_refines_base`, `real_key_schedule_base_spec_on`, `real_key_schedule_base_spec`,
`real_setup_sender_spec`, `real_setup_receiver_spec`, `setup_sender_refines`,
`setup_receiver_refines`, `real_seal_base_spec`, `real_open_base_spec`,
`seal_base_refines`, `open_base_refines`, `real_seal_export_only`,
`real_open_export_only`, `seal_base_refines_any_key`, `open_base_refines_any_key`,
`Sim.Witness.key_schedule_instance`, `Sim.Witness.real_key_schedule_instance`,
`Sim.Witness.seal_instance`, `Sim.Witness.open_instance`, `setup_sender_run_refines`,
`setup_receiver_run_refines`, `real_send_export_spec`, `real_receiver_export_spec`,
`send_export_refines` and `receiver_export_refines`.
`real_encap_spec`, `encap_refines`, `real_context_seal_spec`, `real_context_open_spec`,
`context_seal_refines`, `context_open_refines`, `real_run_spec` and `run_refines` depend on
the three standard axioms and `Str.Insts.CoreFmtDisplay.fmt`. `real_context_export_spec` and
`context_export_refines` depend on the three standard axioms and
`hpke_rs_crypto.error.Error.Insts.CoreFmtDisplay.fmt`. `ref_key_schedule_base_spec`, the three KDF theorems,
`ref_encap_spec`, `ref_decap_spec`, `real_decap_spec`, `decap_refines`,
`ref_setup_base_s_spec`, `ref_setup_base_r_spec`, `ref_seal_base_spec`,
`ref_open_base_spec`, `ref_seal_export_only`, `ref_open_export_only`,
`Sim.Witness.providerSpec`, `Sim.Witness.rngYields`, `Sim.Witness.dhRejectsLen`,
`ref_context_s_seal_spec`, `ref_context_r_open_spec`, `ref_context_s_seal_export_only`,
`ref_context_r_open_export_only`, `ref_run_spec`, `ref_context_export_spec`,
`ref_send_export_spec`, `ref_receive_export_spec`, `Sim.Witness.exportSpec`,
`Sim.RefPure.computeNonce_inj`, `Sim.RefPure.ctxStep_at_limit` and
`Sim.RefPure.ctxRun_limit` depend on the three standard axioms only.

The definitions that the statements of the published theorems use are in ten modules that
prove nothing: `HpkeSim/Kdf/Defs.lean`, `HpkeSim/KeySchedule/Defs.lean`, `HpkeSim/KeySchedule/SpecDefs.lean`,
`HpkeSim/Provider.lean`, `HpkeSim/DhKem/Defs.lean`, `HpkeSim/Setup/Defs.lean`, `HpkeSim/SealOpen/Defs.lean`,
`HpkeSim/Context/Defs.lean`, `HpkeSim/Export/Defs.lean` and `HpkeSim/Witness/Defs.lean`. The
spec functions of a context (`ctxStep`, `ctxRun`, `ctxExport`, `CtxLen`) are in
`HpkeSim/RefPure.lean`. The `lake comparator` challenge imports them and no proof of
the theorems.

## 6. Proof structure

The proofs are in `lean/HpkeSim/`, one folder per protocol layer in RFC order. In each folder,
`Defs.lean` holds the definitions that the statements use and proves nothing, and
`Proofs.lean` holds the theorems. The comparator challenge imports directly only `Rel.lean`
and the `Defs.lean` and `SpecDefs.lean` modules. Through them it also imports
`Provider.lean`, which proves nothing, and `RefPure.lean`, which proves only lemmas about
its own functions. Paths are relative to `lean/`.

The table lists the layers from the API down. The status is for base mode with DHKEM(X25519,
HKDF-SHA256) and HKDF-SHA256.

| Layer | Reference (`lean/Ref`) | Real (`lean/Real`) | Status |
|---|---|---|---|
| Single-shot API | `HpkeSeal`, `HpkeOpen` | `Hpke::seal`, `Hpke::open` | proved |
| Setup | `SetupBaseS`, `SetupBaseR` | `Hpke::setup_sender`, `Hpke::setup_receiver` | proved |
| KEM | `Encap`, `Decap` | `kem::encaps`, `kem::decaps` | proved |
| Key schedule | `KeySchedule` | `Hpke::key_schedule` | proved |
| Labeled KDF | `LabeledExtract`, `LabeledExpand` | `kdf::labeled_extract`, `kdf::labeled_expand` | proved |
| Context | `ContextS_Seal`, `ContextR_Open`, `Context_Export` | `Context::seal`, `Context::open`, `Context::export` | proved for every sequence number. Seal and open: the three AEADs with a key |
| Secret export | `SendExport`, `ReceiveExport` | `Hpke::send_export`, `Hpke::receiver_export` | proved, every AEAD identifier and every `L` |

| File | Content | RFC 9180 |
|---|---|---|
| `HpkeSim/Rel.lean` | relational triple `rel` and `rel_of_specs` | |
| `HpkeSim/RefPure.lean` | pure form of hpke-spec, the proof intermediate | 4 to 6.1 |
| `HpkeSim/Provider.lean` | provider premises: X25519, AEAD, PRNG, `SetupSpec`, `ProviderSpec` | |
| `HpkeSim/Kdf/Defs.lean` | HKDF premises and their base-mode domains, `OkRel` | 4 |
| `HpkeSim/Kdf/Proofs.lean` | labeled Extract and Expand, both sides, and shared byte lemmas | 4 |
| `HpkeSim/KeySchedule/Defs.lean` | identifier relations, `LengthsStd`, `CtxRel`, `KsRel` | 5.1 |
| `HpkeSim/KeySchedule/SpecDefs.lean` | spec values of identifiers and contexts (`realCtx`, `refCtx`) | 5.1 |
| `HpkeSim/KeySchedule/Lemmas.lean` | closed forms of the key schedule helpers of both sides | 5.1 |
| `HpkeSim/KeySchedule/Proofs.lean` | key schedule halves and `key_schedule_base_refines` | 5.1 |
| `HpkeSim/DhKem/Defs.lean` | `Agrees`, `EncapRel`, `DecapRel` | 4.1 |
| `HpkeSim/DhKem/Proofs.lean` | DHKEM halves, `encap_refines`, `decap_refines` | 4.1, 7.1 |
| `HpkeSim/Setup/Defs.lean` | `SetupSRel`, `SetupRRel` | 5.1.1 |
| `HpkeSim/Setup/Proofs.lean` | setup halves, `setup_sender_refines`, `setup_receiver_refines` | 5.1.1 |
| `HpkeSim/SealOpen/Defs.lean` | `SealRel`, `OpenRel` | 6.1 |
| `HpkeSim/SealOpen/Lemmas.lean` | lemmas on `sealBase`, `openBase` and the setup, the reference AEAD calls, the real AEAD identifier | 5.2, 6.1 |
| `HpkeSim/SealOpen/Proofs.lean` | seal and open halves, `seal_base_refines`, `open_base_refines`, export-only lemmas | 5.2, 6.1 |
| `HpkeSim/Context/SpecLemmas.lean` | lemmas about `ctxStep`, `ctxRun` and `computeNonce`: the counter limit, nonce injectivity | 5.2 |
| `HpkeSim/Context/Defs.lean` | `SimInv`, `StepRel`, the run drivers `realRun` and `refRun`, `RunRel`, `RunsAgree` | 5.2 |
| `HpkeSim/Context/RefProofs.lean` | reference `ComputeNonce`, `IncrementSeq`, `ContextS_Seal` and `ContextR_Open` | 5.2 |
| `HpkeSim/Context/RealProofs.lean` | real `compute_nonce`, `increment_seq`, `Context::seal` and `Context::open` | 5.2 |
| `HpkeSim/Context/Proofs.lean` | step and run theorems, setup into `SimInv`, setup followed by a run | 5.2 |
| `HpkeSim/Export/Defs.lean` | `sendExportBase`, `receiveExportBase`, `ExportRel`, `SendExportRel` | 5.3, 6.2 |
| `HpkeSim/Export/Proofs.lean` | export halves and relational theorems, `Sim.Witness.exportSpec` | 5.3, 6.2 |
| `HpkeSim/Witness/Defs.lean` | witness provider `instR` and its inputs | |
| `HpkeSim/Witness/Proofs.lean` | `instR` meets `ProviderSpec`, `RngYields` and `DhRejectsLen`, and seal and open apply to it | |

The two control flows do not match call for call. hpke-rs groups calls into helper
functions, maps errors after each primitive call and joins several slices in one
`concat`. The reference uses label functions and binary `concat`. So the key schedule
proof never pairs a real step with a reference step. Each half steps one program with
`spec_bind` against `Sim.RefPure.keyScheduleBase`, and `rel_of_specs` joins the halves. The
three KDF theorems use `spec_mono` on the two sides in the same way. The rules
`rel_bind_left`, `rel_bind_right` and `rel_bind` of `lean/HpkeSim/Rel.lean` are not used. The
proof is manual. Each side needs closed forms of its small functions, and no lockstep tactic
exists.

In each half, the closed forms of `HpkeSim/Kdf/Proofs.lean` and `HpkeSim/KeySchedule/Lemmas.lean`
give the bytes of the program. Lemmas in `HpkeSim/KeySchedule/Proofs.lean` turn them into the
`Sim.RefPure` terms:
`be16_cast` (big-endian `u16` to `i2osp`), `suiteBytes_eq` (the suite id bytes),
`labeledExtract_eq`, `labeledExpand_of_expand`, and one lemma per label.

Five representation gaps need a lemma or a relation:

1. HKDF salt. hpke-rs passes `[0x00]`, and RFC 9180 and the reference pass the empty
   string. The two give the same PRK because HMAC pads short keys with zeros
   (`Shared.extract_salt_zero`).
2. Big-endian encoding: `to_be_bytes` against shifts.
3. Identifiers: lookup tables against enum casts.
4. Lengths: values from the provider against constants.
5. Byte strings: `Seq U8` against `Vec U8`.

Each HKDF-Expand in the key schedule requests at most 255 times the hash length, so the
model cannot fail there (`Shared.expand_ne_none`). This is why `KsRel` has no error case.

The DHKEM halves (`lean/HpkeSim/DhKem/Proofs.lean`) reuse the closed forms of the labeled KDF and the
lemmas above, with one label lemma per DHKEM label. Three steps are new. The reference
checks the all-zero X25519 output with a loop (`all_zero`). `ref_all_zero` proves with
`loop.spec_decr_nat` that it computes `Shared.allZero`. The real side checks it inside the
provider, and `DhIsShared` states the same check. The real `Hpke::random` fills a zeroed
32-byte buffer, and `RngYields` gives its bytes. The reference passes `rand` to
`DeriveKeyPair` directly. The reference half proves that `Sim.RefPure.encap` and
`Sim.RefPure.decap` compute what hpke-spec computes.

The setup halves (`lean/HpkeSim/Setup/Proofs.lean`) join the DHKEM half and the key schedule half of
each side with `spec_bind`. They need no further model: the real path calls
`Vec::as_slice`, `Option::unwrap_or_default` and `Default` for `&[u8]`, which have models
(section 5, item 12). Three steps are new. The real `Hpke::clone` gives the key schedule a copy of
`self` with a new PRNG from `inst.prng`, so it needs the PRNG premise of `SetupSpec`
(`real_clone`). `unwrap_or_default` of `none` gives the empty PSK and PSK identifier
(`real_unwrap_none`). On the error path, hpke-rs converts the KEM error into an
`HpkeError`, and `real_from_error` proves that this conversion always returns. The
conversion formats some errors as strings, so it depends on `Str.Insts.CoreFmtDisplay.fmt`.
The real key schedule half brings in `hpke_rs_crypto.error.Error.Insts.CoreFmtDisplay.fmt`
through its own error mapping. So the real setup theorems depend on both formatting axioms
of section 5. The reference passes an empty PSK and PSK identifier from
`default_psk` and `default_psk_id`. The reference half proves that `Sim.RefPure.setupBaseS`
and `Sim.RefPure.setupBaseR` compute what hpke-spec computes.

The seal and open halves (`lean/HpkeSim/SealOpen/Proofs.lean`) join the setup half of each side
with the context half of the same side: `ref_context_s_seal_spec` or `ref_context_r_open_spec`
of `lean/HpkeSim/Context/RefProofs.lean`, and `real_context_seal_spec` or
`real_context_open_spec` of `lean/HpkeSim/Context/RealProofs.lean`. These hold at every
sequence number, so no lemma about sequence number 0 is needed. The context premise `CtxLen`
comes from `setupBaseS_wf` or `setupBaseR_wf`. The lemmas that both files use are in
`lean/HpkeSim/SealOpen/Lemmas.lean`. The halves need no further model or axiom. Beyond the
setup premises, they take the AEAD premise of its direction (`SealIsShared` or
`OpenIsShared`), the domain hypothesis on `D` and, for seal, the bound
`|pt| + 16 ≤ Usize.max`. `sealBase_ctx` and `openBase_ctx` write the spec as a setup followed
by one context step. The reference `AeadOpen` returns `OpenError` for a ciphertext shorter
than 16 bytes. The shared `aeadOpen` has no value there, because its result type asks for a
plaintext `p` with `|p| + 16 = |ct|` (`aeadOpen_short`). The real side passes the short
ciphertext to the provider, and `OpenIsShared` gives an error. So both sides return an error.
The export-only lemmas follow the setup halves: the real `Context::seal` and `Context::open` return
`InvalidConfig`, and the reference `ContextS_Seal` and `ContextR_Open` return an error
(`ref_context_s_seal_export_only`, `ref_context_r_open_export_only`). The
reference half proves that `Sim.RefPure.sealBase` and `Sim.RefPure.openBase` compute what
hpke-spec computes.

The context halves need closed forms of the nonce and the counter on both sides. The
reference `ComputeNonce` writes `U64_to_be_bytes(seq)` into a zero sequence of `Nn` bytes
with `update_slice` and xors it with the base nonce in a loop. `ref_compute_nonce` proves
that this is `computeNonce` for a 12-byte base nonce. The real `compute_nonce` gives the same
for a nonce of at least 8 bytes (`real_compute_nonce`). Both `IncrementSeq` and
`increment_seq` add 1 below `2^64 - 1` and return an error at `2^64 - 1`
(`ref_increment_seq_ok`, `ref_increment_seq_limit`, `real_increment_seq`). Both sides call
the AEAD first and then increment, and on error hpke-rs returns the old context. The export
halves reuse the closed forms of `LabeledExpand` with the label `"sec"`.

The KEM theorems assume 32-byte keys, but a caller can pass keys of another length. No
relational KEM or setup theorem covers that case. `lean/HpkeSim/KeyLen/Proofs.lean` proves
one-sided lemmas: both KEM sides and the reference setup return an error for such a key.
The seal and open theorems for keys of every length use them (section 4). hpke-spec `Decap` returns `DeserializeError` for an `enc` that
does not have 32 bytes. hpke-spec `DH` returns `ValidationError` for a `pkR` or an `skR`
that does not have 32 bytes. hpke-rs `encaps` and `decaps` pass `pkR`, `enc` and `skR` to
the provider without a length check. The RustCrypto provider at `e1a4b12d` and the
libsignal provider at `fc90b90f` return an error for such a key, so in these cases both
sides return an error. `DhIsShared` and `PkIsShared` say nothing about these inputs.
`DhRejectsLen` states the behavior of `dh` on them.
hpke-rs `encaps` also checks with `debug_assert_eq!` that the randomness has the private
key length. A debug build panics otherwise. `Hpke::random` always passes 32 bytes for X25519.

The proof also found two differences between hpke-rs and the reference outside the
premises. In the PSK modes, hpke-rs rejects a PSK shorter than 32 bytes and the reference
accepts it. For `LabeledExpand`, the reference rejects `L > 255 * Nh`, but hpke-rs checks
only `L > 65535` and leaves the rest to the provider. The export theorems cover this gap
with the premise `ExportSpec` (section 5).

## 7. Checks

1. `lake build` in `lean/` passes. No file in `lean/HpkeSim/` or `lean/Shared/` has a `sorry`
   or sets `maxHeartbeats`, and no proof uses `native_decide`.
2. `lake comparator --config comparator.json` in `lean/` accepts the 66 theorems that
   `lean/comparator.json` lists. It fails if a statement differs from the challenge
   `lean/comparator/ComparatorChallenge.lean`, or if a proof uses an axiom outside the
   list of section 5. Run `lake build ComparatorChallenge ComparatorSolution` first. The
   statements of the relational theorems use from `Sim.RefPure` only the constant
   `maxInfoLen` and, through `realAead`, the type `AeadId`, for the single-shot layers and
   export. The context step and run theorems also use `Ctx.Wf`, `Suite` and `AeadId` through
   `SimInv`, and `Op` through `RealOp.spec` and `OpOk`. The statements of the halves also
   use its functions.
3. Running `make-ref-shim.sh`, `ref-extract.sh`, `real-extract.sh` and
   `patch-externals.py` again gives files in `lean/Ref` and `lean/Real` that are identical
   to the committed ones (2026-12-23). On 2026-12-26, `ref-extract.sh` gained the five
   context and export roots, and `lean/Ref/Funs.lean` was regenerated with them. This check
   was not repeated for all files after that change.
4. `cargo test --features kat` in `ref-shim/hpke` and `ref-shim/kem` passes the tests of
   hpke-spec, with the RFC 9180 test vectors (section 5, item 11). If `hkdf_extract` swaps
   its arguments, the vector test fails.
5. `scripts/check-short-names.py` finds no name in `lean/Ref` and `lean/Real` that Lean
   binds to a different declaration from the crate-level one
   (Aeneas issue #1458). The script reads text and does not elaborate.
6. `cargo test --release` in `edit-check/` passes. These are tests, not a proof. They give
   evidence that the two source edits of section 3 keep the behavior. Six of the 7 tests run
   the upstream hpke-rs at `e1a4b12d` and the edited copy in `real-work/` on the same
   inputs. They then check that the results are equal byte for byte, errors included. The
   seventh test checks that the two trees have the same trait crate and provider, which
   the upstream side takes from `real-work/`. The six tests cover these calls:
   - `derive_key_pair` for P-256, P-384, secp256k1 and X25519, on 500 inputs per KEM.
   - The key schedule in all four modes, with 3 KDFs and 3 AEADs, followed by export and
     seal. In each mode, some inputs pass the PSK check, and the test fails if none does.
   - `setup_receiver` in all four modes, followed by export and open.
   - The loop of `derive_key_pair`, with a mock provider. It stops the loop at each
     counter from 0 to 255, and it makes the loop fail after counter 255. A real provider
     reaches this error exit with negligible probability.

   If the loop bound in `real-work` changes from `u8::MAX` to 254, 3 of the 7 tests fail.
   The upstream hpke-rs tests `test_hpke` and `test_hpke_kat` also pass on `real-work`.
   `test_hpke_kat` runs the RFC 9180 test vectors.
7. The docs workflow builds the modules of `lean/HpkeSim`, because the site imports them.
   The other checks run by hand.

## 8. Reproduce

Unpack the Aeneas release `nightly-2026.12.17-ab0f217` into `.aeneas-2026.12.17/` at the
repository root. Then, from the repository root, run `scripts/fetch-upstreams.sh` once. Then, in `tracks/hpke/`:

```bash
./ref-extract.sh && ./real-extract.sh
cd lean && python3 patch-externals.py && lake build
lake build ComparatorChallenge ComparatorSolution
lake comparator --config comparator.json
for d in Ref Real; do ../../../scripts/check-short-names.py $(ls $d/*.lean | grep -v _Template); done
```

To run the tests of section 7, item 6, run these commands in `tracks/hpke/`:

```bash
(cd edit-check && cargo test --release)
(cd real-work && cargo test --features rustcrypto,hpke-test,hazmat --test test_hpke_kat --test test_hpke)
```

The extraction scripts overwrite `lean/Ref` and `lean/Real`. The committed files are their
output. To run the tests of hpke-spec and the RFC 9180 test vectors on the shimmed
reference, run in `tracks/hpke/`:

```bash
./make-ref-shim.sh
(cd ref-shim/hpke && cargo test --features kat) && (cd ref-shim/kem && cargo test --features kat)
(cd shim/hacspec_cryptolib && cargo test --features kat)
```

## 9. Contracts of the replaced crypto functions

The reference calls 8 functions of `hacspec_cryptolib`. Without the `kat` feature, the
shim gives only their signatures, and Aeneas makes each one an axiom in
`lean/Ref/FunsExternal_Template.lean`.
`lean/patch-externals.py` replaces `hkdf_extract` and `hkdf_expand` with the shared HKDF
model, and `ecdh`, `secret_to_public`, `aead_encrypt` and `aead_decrypt` with the shared
X25519 and AEAD models (section 5, item 10). `valid_private_key` and `parse_public_key`
become `opaque` declarations, not axioms. This section
gives the contract that each replacement must meet. The source is
`hacspec_cryptolib/src/cryptolib.rs` of the fork at `50f1ca61`, and the hacspec primitives
at `hacspec/hacspec` `476eed67`, the revision that the fork pins.

All byte strings are `Seq U8`. In Lean, each function returns
`Result (core.result.Result (Seq U8) U8)`, except `valid_private_key`, which returns
`Result Bool`. The `U8` error codes are `CRYPTO_ERROR` = 1, `HKDF_ERROR` = 2,
`MAC_FAILED` = 5 and `UNSUPPORTED_ALGORITHM` = 6. Each caller in hpke-spec maps every error
code to one `HpkeError`, so the reference never reads the code itself.

The crypto library converts a key or a nonce to a fixed-length array with `from_seq`. That
function has only a `debug_assert` on the length. A longer input panics on an index. A
shorter input panics in a debug build and is padded with zero bytes in a release build. The
"Lengths" column gives the length that the function requires. In base mode with
DHKEM(X25519, HKDF-SHA256), every caller meets these lengths, because `DH` checks the
lengths of its arguments and the key schedule makes keys of `Nk` bytes and nonces of `Nn`
bytes.

| Function | Arguments, in order | Lengths | Result | Error values | Caller maps an error to |
|---|---|---|---|---|---|
| `hkdf_extract` | `ha`, `k` (the input key material), `salt` | Any | SHA-256: `Ok` of `HKDF-Extract(salt, k)`, 32 bytes. An empty salt is 32 zero bytes (RFC 5869) | SHA-384, SHA-512: `6` | `LabeledExtract`: `CryptoError` |
| `hkdf_expand` | `ha`, `k` (the PRK), `info`, `len` | Any `k` and `info` | SHA-256: `Ok` of `HKDF-Expand(k, info, len)`, `len` bytes | SHA-256 with `ceil(len / 32) > 255`: `2`. SHA-384, SHA-512: `6` | `LabeledExpand`: `CryptoError` |
| `ecdh` | `g`, `x` (private key), `y` (public key) | X25519: `x` and `y` 32 bytes. P-256: `x` at most 32 bytes, left-padded with zeros | X25519: `Ok` of `X25519(x, y)` of RFC 7748, 32 bytes, also when it is all zero. P-256: `Ok` of the point `x * y`, as `X || Y`, 64 bytes | X25519: none. P-256: `1` if `y` is not 64 bytes or the point multiplication fails. X448, P-384, P-521: `6` | `DH`: `ValidationError` |
| `secret_to_public` | `g`, `x` (private key) | X25519: `x` 32 bytes. P-256: `x` at most 32 bytes, left-padded with zeros | X25519: `Ok` of `X25519(x, 9)`, 32 bytes. P-256: `Ok` of `x * G` as `X || Y`, 64 bytes | X25519: none. P-256: `1` if the multiplication fails. X448, P-384, P-521: `6` | `pk` (in `Decap`): `ValidationError`. `DeriveKeyPair`, `DeriveKeyPairX`: `CryptoError` |
| `valid_private_key` | `g`, `bytes` | P-256: at most 32 bytes, else `from_be_bytes` panics. Others: any | X25519: `bytes` is 32 bytes. X448: `bytes` is 56 bytes. P-256: `bytes` is 32 bytes and encodes, big-endian, a scalar in `[1, n - 1]`, with `n` the group order. P-384, P-521: `false` | None (returns `Bool`) | Not an error: `DeriveKeyPair` tries the next candidate |
| `parse_public_key` | `g`, `bytes` | P-256: at least 1 byte | X25519, X448: `Ok` of `bytes`. P-256: `Ok` of `bytes` without its first byte. It does not check that the first byte is `0x04` or that the point is on the curve | P-384, P-521: `6` | `DeserializePublicKey` (P-256, P-384, P-521 only): `DeserializeError` |
| `aead_encrypt` | `a`, `k`, `iv`, `msg`, `aad` | AES-128-GCM: `k` 16 bytes. ChaCha20Poly1305: `k` 32 bytes. Both: `iv` 12 bytes | `Ok` of `c || tag`, with `c` as long as `msg` and a 16-byte tag | AES-256-GCM: `6` | `AeadSeal`: `CryptoError` |
| `aead_decrypt` | `a`, `k`, `iv`, `ct`, `aad` | As `aead_encrypt`, and `ct` at least 16 bytes | `Ok` of the plaintext, 16 bytes shorter than `ct`, if the tag (the last 16 bytes of `ct`) verifies | Tag does not verify: `5`. AES-256-GCM: `6` | `AeadOpen`: `CryptoError` |

Notes on the table:

1. The argument order of `hkdf_extract` is the reverse of RFC 5869 `Extract(salt, IKM)`.
   The shared model takes the salt first, so the adapter swaps the arguments. The model in
   `lean/patch-externals.py` does this.
2. `LabeledExpand` returns `InvalidParameters` for `L > 255 * Nh` before it calls
   `hkdf_expand`. For SHA-256 with `Nh` = 32, `hkdf_expand` therefore never returns `2` on a
   call from hpke-spec.
3. `AeadSeal` and `AeadOpen` take `aad` before the text, and `aead_encrypt` and
   `aead_decrypt` take it after. `AeadOpen` returns `OpenError` for a `ct` shorter than
   `Nt` = 16 bytes, so `aead_decrypt` always gets at least 16 bytes. A tag that does not
   verify gives `CryptoError` in hpke-spec, not `OpenError`.
4. In base mode with DHKEM(X25519, HKDF-SHA256), `HpkeSeal` and `HpkeOpen` reach
   `hkdf_extract`, `hkdf_expand`, `ecdh`, `secret_to_public`, `aead_encrypt` and
   `aead_decrypt`. `valid_private_key` and `parse_public_key` are on the P-256, P-384 and
   P-521 paths only.
5. `DH` rejects an all-zero X25519 output with `ValidationError`, so `ecdh` itself does not
   need to.
