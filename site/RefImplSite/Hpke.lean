import VersoManual
import RefImplSite.Card
import RefImplSite.Extract
import RefImplSite.Heading
import RefImplSite.Rfc9180

/-! Chapter: HPKE (track C). Its sections are `heading` blocks, so that they stay on one page.
The RFC 9180 page is its only subchapter. Track C builds on Lean `v4.36.0` and the site on
Lean `v4.31.0`, so the site does not import track C. The chapter reads the Lean statements
as text from the files of track C (`RefImplSite/Extract.lean`). -/

open Verso.Genre Manual
open Verso.Genre.Manual.InlineLean
open RefImplSite

set_option doc.verso true
set_option verso.docstring.allowMissing true

#doc (Manual) "HPKE" =>
%%%
tag := "hpke"
file := "hpke"
%%%

:::box "site-lead"
*In short.* We proved in Lean that single-shot `seal` and `open` of hpke-rs at commit
`e1a4b12d` compute the same as the hpke-spec reference of RFC 9180, in base mode with
DHKEM(X25519, HKDF-SHA256), HKDF-SHA256 and one of AES-128-GCM, AES-256-GCM and
ChaCha20-Poly1305. Seal returns the same `enc` and the same ciphertext on both sides, open
returns the same plaintext, or both sides return an error. The theorems hold for every
crypto provider of hpke-rs that meets the premises `ProviderSpec` on HKDF, X25519, the AEAD,
the lengths and the generator, for 32-byte keys, for AEAD input lengths in a domain `D`, and
for bounded `info` lengths.

The theorems are about the Lean translations of the two programs. To read them as
statements about the Rust code, we trust:

* shared Lean models of HKDF, X25519 and the AEAD, in which HMAC, X25519 and the AEAD are
  opaque,
* a hand-written Lean model of the crypto library of the reference, and a 147-line Rust shim
  that replaces the hacspec library,
* 11 hand-written Lean models of functions on the hpke-rs side,
* 2 axioms of the translation of hpke-rs, for two `Display` functions on error paths,
* Charon, Aeneas and the Aeneas Lean library.

No proof shows that hpke-spec follows RFC 9180. Review and the RFC test vectors support it.
:::

This chapter applies the [refinement method](./) to HPKE
([RFC 9180](https://www.rfc-editor.org/rfc/rfc9180)). The reference $`S` is
[hpke-spec](https://github.com/Beneficial-AI-Foundation/hpke-spec/tree/50f1ca614fbf54f9625633ea2bad2c44c841548b),
a hacspec reference for RFC 9180. The implementation $`I` is
[hpke-rs at commit `e1a4b12d`](https://github.com/cryspen/hpke-rs/tree/e1a4b12d3e630c713a89e97a2a91e4a597f3fc82).
The result is full refinement for one pair of API functions in base mode: `Hpke::seal`
against `HpkeSeal`, and `Hpke::open` against `HpkeOpen`. The subchapter
{ref "rfc9180"}[RFC 9180 and the Lean proofs] puts each step of the RFC on this path next to
the code and the theorems.

The site does not import track C, because track C builds on Lean `v4.36.0` and the site on
Lean `v4.31.0`. So the statements on these pages are plain text. The site copies each
statement from its Lean file when it builds, and the build fails if it does not find it. The
statements have no hover and no links to their names.

:::heading "1. The two programs"
:::

The reference is `HpkeSeal` and `HpkeOpen` of the
[fork of hpke-spec](https://github.com/Beneficial-AI-Foundation/hpke-spec/tree/50f1ca614fbf54f9625633ea2bad2c44c841548b)
at commit `50f1ca61`, under the Apache License 2.0. The fork fixes RFC 9180 deviations of the
original [`cryspen/hpke-spec`](https://github.com/cryspen/hpke-spec/tree/85429a9ab519ca6eb5b286294203cefe75399223):
a 64-bit sequence counter, length and all-zero checks in `DH`, a length check in
`DeserializePublicKey` and in `AeadOpen`, and no panic on a missing PSK. Aeneas cannot read
the hacspec library, because of the supertraits of its sequence trait. A plain-Rust shim of
147 lines with the same names replaces that library. A second shim gives the signatures of
the 8 functions of the crypto library, and Charon treats them as opaque. The spec source
files are unchanged. A patch changes only the manifests and the toolchain files and adds a
lockfile. The extraction starts from `KeySchedule`, `HpkeSeal` and `HpkeOpen`.

The implementation is hpke-rs at commit `e1a4b12d`, whose manifest says version 0.6.1. On the
path of `seal` and `open`, its source is the same as hpke-rs 0.7.0, the version that
libsignal uses (section 9). hpke-rs is generic over the trait `HpkeCrypto`, which supplies
the primitives: HKDF, Diffie-Hellman, the AEAD and the random generator. In this chapter, a
_provider_ is an instance of `HpkeCrypto`. Aeneas turns the trait into a structure, so each
translated function that is generic over `HpkeCrypto` takes a provider as an argument. Two source edits keep the behavior:
`label: &'static str` became `label: &str`, and a `return` inside a loop of
`dh_kem::derive_key_pair` became `break` and `?`. The extraction covers the whole public
surface of hpke-rs. The RustCrypto provider does not extract, so the Lean code has no
translation of a real provider.

:::heading "2. The main theorems"
:::

*Relational triple.* For Lean programs `m₁` and `m₂` and a relation `R`, `rel m₁ m₂ R` holds
if `m₁` returns `ok a`, `m₂` returns `ok b`, and `R a b` holds. A panic, an overflow or
divergence on either side makes it false. In the notation of the
[refinement method](./), the hypotheses of a theorem are $`R_{in}`, and the relation of its
conclusion is $`R_{out}`.

{leanDecl "tracks/hpke/lean/Sim/Rel.lean" "def rel"}

*Seal.* Let the `Hpke` value of hpke-rs be in base mode with DHKEM(X25519, HKDF-SHA256),
HKDF-SHA256 and an AEAD whose shared model is `m`, and let the reference AEAD `a` correspond
to it. Let the provider meet `ProviderSpec` for this AEAD on the domain `D`, and let its
generator yield the 32 bytes `rand`. Let both sides get the same `pkR`, `info`, `aad` and
`pt`, with no PSK, no PSK identifier and no sender key, and let the reference get `rand` as
its randomness. Let `|pkR| = 32`, `200 + |info| ≤ Usize.max`, `|info| ≤ 2^61 - 91`,
`|pt| + 16 ≤ Usize.max` and `D |aad| |pt|`. Then both programs return, and both return `Ok`
with the same `enc` and the same ciphertext, or both return an error.

*Open.* Under the same premises without the generator, with 32-byte `enc` and `skR` and
`D |aad| (|ct| - 16)`, both programs return, and both return `Ok` with the same plaintext, or
both return an error.

Both sides return an error exactly when the X25519 output is all zero or the shared AEAD
has no value.

:::fold "seal_base_refines in Lean"
{leanDecl "tracks/hpke/lean/Sim/SealOpen/Proofs.lean" "theorem seal_base_refines"}

{leanDecl "tracks/hpke/lean/Sim/SealOpen/Defs.lean" "def SealRel"}
:::

:::fold "open_base_refines in Lean"
{leanDecl "tracks/hpke/lean/Sim/SealOpen/Proofs.lean" "theorem open_base_refines"}

{leanDecl "tracks/hpke/lean/Sim/SealOpen/Defs.lean" "def OpenRel"}
:::

For the export-only AEAD, `sealBase` and `openBase` do not exist. Four one-sided lemmas,
`real_seal_export_only`, `real_open_export_only`, `ref_seal_export_only` and
`ref_open_export_only`, show that both sides return an error for it.

:::heading "3. The layers below"
:::

The table lists the refinement theorems of each layer, from the API down. Each relational
theorem from the key schedule up is a corollary of two halves, one per side (section 6).

:::table +header
* * Layer
  * Reference
  * hpke-rs
  * Theorems
* * Single-shot API
  * `HpkeSeal`, `HpkeOpen`
  * `Hpke::seal`, `Hpke::open`
  * `seal_base_refines`, `open_base_refines`
* * Setup
  * `SetupBaseS`, `SetupBaseR`
  * `Hpke::setup_sender`, `Hpke::setup_receiver`
  * `setup_sender_refines`, `setup_receiver_refines`
* * KEM
  * `Encap`, `Decap`
  * `kem::encaps`, `kem::decaps`
  * `encap_refines`, `decap_refines`
* * Key schedule
  * `KeySchedule`
  * `Hpke::key_schedule`
  * `key_schedule_base_refines_on`, `key_schedule_base_refines_base`, `key_schedule_base_refines`
* * Labeled KDF
  * `LabeledExtract`, `LabeledExpand`
  * `kdf::labeled_extract`, `kdf::labeled_expand`
  * `labeled_extract_refines`, `labeled_extract_refines_zero_salt`, `labeled_expand_refines`
:::

The setup and KEM theorems have the same premises as seal and open, restricted to the parts
of the provider that they use. The setup theorems take `SetupSpec` in place of
`ProviderSpec`. The KEM theorems take the HKDF premises on the base-mode domains,
`DhIsShared`, `PkIsShared` and, for `Encap`, `RngYields`. The key schedule theorems need
base mode, HKDF-SHA256 and an empty PSK and PSK identifier, and hold for every KEM
identifier of RFC 9180. The labeled KDF theorems take on the provider only the HKDF premise
of their KDF, and on the inputs equal bytes and bounds on the lengths.

:::fold "The setup theorems in Lean"
{leanDecl "tracks/hpke/lean/Sim/Setup/Proofs.lean" "theorem setup_sender_refines"}

{leanDecl "tracks/hpke/lean/Sim/Setup/Proofs.lean" "theorem setup_receiver_refines"}
:::

:::fold "The KEM theorems in Lean"
{leanDecl "tracks/hpke/lean/Sim/DhKem/Proofs.lean" "theorem encap_refines"}

{leanDecl "tracks/hpke/lean/Sim/DhKem/Proofs.lean" "theorem decap_refines"}
:::

:::fold "The key schedule theorems in Lean"
{leanDecl "tracks/hpke/lean/Sim/KeySchedule/Proofs.lean" "theorem key_schedule_base_refines_on"}

{leanDecl "tracks/hpke/lean/Sim/KeySchedule/Proofs.lean" "theorem key_schedule_base_refines_base"}

{leanDecl "tracks/hpke/lean/Sim/KeySchedule/Proofs.lean" "theorem key_schedule_base_refines"}
:::

:::fold "The labeled KDF theorems in Lean"
{leanDecl "tracks/hpke/lean/Sim/Kdf/Proofs.lean" "theorem labeled_extract_refines"}

{leanDecl "tracks/hpke/lean/Sim/Kdf/Proofs.lean" "theorem labeled_extract_refines_zero_salt"}

{leanDecl "tracks/hpke/lean/Sim/Kdf/Proofs.lean" "theorem labeled_expand_refines"}
:::

:::heading "4. The premises"
:::

The theorems quantify over all providers. `ProviderSpec inst a m D` groups the premises on
the provider `inst` that seal and open take:

1. `ExtractIsSharedOn` and `ExpandIsSharedOn` for HKDF-SHA256 on the base-mode domains:
   HKDF-Extract on a salt of at most 64 bytes and an input of at most `2^61 - 65` bytes, and
   HKDF-Expand on a 32-byte key and a labeled info of at most `2^61 - 98` bytes with an
   output of at most `255 * 32` bytes, compute the shared HKDF model.
2. `LengthsStd`: the key, nonce and digest lengths of the provider are the RFC 9180 values,
   and 0 for the key and the nonce of the export-only AEAD.
3. The random generator constructor `prng` returns `ok`.
4. `DhIsShared`: `dh` of X25519 on two 32-byte keys returns the shared X25519, and an error
   for the all-zero output, and only then.
5. `PkIsShared`: `secret_to_public` of X25519 on a 32-byte key returns the scalar
   multiplication of the base point.
6. `SealIsShared` and `OpenIsShared`: the AEAD of the provider returns the shared AEAD model
   for a key of `Nk` bytes, a 12-byte nonce and lengths in the domain `D`, and an error when
   the model has no value, and only then.

Items 1 to 5 are `SetupSpec`. Seal also takes `RngYields inst p rand`: `rand` has 32 bytes,
and from the state `p` the generator fills the zeroed 32-byte buffer of `Hpke::random` with
`rand`. The other premises are on the inputs: 32-byte keys, equal bytes on both sides,
matching identifiers, `200 + |info| ≤ Usize.max` so that no concatenation overflows,
`|info| ≤ 2^61 - 91` (`maxInfoLen`, RFC 9180, section 7.2.1) and, for seal,
`|pt| + 16 ≤ Usize.max`.

:::fold "ProviderSpec, SetupSpec and RngYields in Lean"
{leanDecl "tracks/hpke/lean/Sim/Provider.lean" "structure ProviderSpec"}

{leanDecl "tracks/hpke/lean/Sim/Provider.lean" "structure SetupSpec"}

{leanDecl "tracks/hpke/lean/Sim/Provider.lean" "def RngYields"}

{leanDecl "tracks/hpke/lean/Sim/Provider.lean" "def SealIsShared"}

{leanDecl "tracks/hpke/lean/Sim/Provider.lean" "def OpenIsShared"}
:::

The seal and open theorems say nothing outside `D`. `D` is a parameter, and no theorem fixes
it. The table gives `D` for two providers. Each value is the largest bound at which the
provider returns a value without a panic, or the NIST SP 800-38D bound where the provider
accepts more. No theorem proves these values, because neither provider extracts.

:::table +header
* * Provider
  * AEAD
  * `D aadLen ptLen`
* * RustCrypto (hpke-rs `rust_crypto_provider`)
  * AES-128-GCM, AES-256-GCM
  * `ptLen ≤ 2^36 - 32` and `aadLen ≤ 2^36`
* * RustCrypto
  * ChaCha20-Poly1305
  * `ptLen ≤ 2^38 - 128`
* * libsignal `fc90b90f`
  * AES-256-GCM
  * `ptLen ≤ 2^36 - 48` and `aadLen ≤ 2^61 - 1`
:::

`key_schedule_base_refines` and the three labeled KDF theorems take their HKDF premises on
all inputs, for Expand on every key of the hash length. No real provider meets this form.
`key_schedule_base_refines_base` takes them on the base-mode domains, and
`key_schedule_base_refines_on` on domains that the caller chooses.

:::heading "5. The premises can hold together"
:::

`Sim.Witness.instR rand` is a provider written in Lean. It computes HKDF, X25519 and
AES-128-GCM with the shared models, has the RFC lengths, and has a generator that yields
`rand`. It fails on the other operations. `providerSpec` proves that it meets `ProviderSpec`
for AES-128-GCM and every domain `D`, and `rngYields` proves `RngYields` for every 32-byte
`rand`. So the premises of seal and open are consistent. The witness is a model, not a
provider of hpke-rs.

:::fold "The witness in Lean"
{leanDecl "tracks/hpke/lean/Sim/Witness/Proofs.lean" "theorem providerSpec"}

{leanDecl "tracks/hpke/lean/Sim/Witness/Proofs.lean" "theorem rngYields"}
:::

:::heading "6. Proof structure"
:::

hpke-rs groups the RFC steps into helper functions, maps errors after each primitive call
and joins several slices in one `concat`. The reference follows the RFC step by step, with
label functions and binary `concat`. So the proof cannot pair a real step with a reference
step. From the key schedule up, each side is proved alone against `Sim.RefPure`, a pure Lean
form of hpke-spec over the shared models. For each of these layers, a reference half proves
that hpke-spec computes the `Sim.RefPure` function, and a real half proves that hpke-rs
computes it. `rel_of_specs` joins the two halves into the relational theorem. The three
labeled KDF theorems state the closed form of each side with `spec_mono` in the same way. The relational theorems do
not trust `Sim.RefPure`: the reference half proves that hpke-spec computes it. Their
statements use from it only `maxInfoLen` and, through `realAead`, the type `AeadId`.

Five differences of representation need a lemma or a relation:

1. The HKDF salt. hpke-rs passes `[0x00]` where RFC 9180 and the reference pass the empty
   string. HMAC pads short keys with zeros, so both give the same key
   (`Shared.extract_salt_zero`).
2. Big-endian encoding: `to_be_bytes` against shifts.
3. Identifiers: lookup tables against enum casts.
4. Lengths: values from the provider against constants.
5. Byte strings: `Seq U8` against `Vec U8`.

The KEM halves add the all-zero check, which the reference makes with a loop and hpke-rs
leaves to the provider, and the randomness of `Hpke::random`. The seal and open halves add
the first context step of hpke-rs: at sequence number 0 the nonce is the base nonce, and the
increment succeeds. The reference computes no nonce in single-shot mode. Each half needs a
closed form of each small function of its side, written by hand. Lean checks these lemmas
like every other theorem, so they add work, not trust.

:::heading "7. The comparator check"
:::

`lake comparator`, the Lean audit tool, checks 35 theorems: the relational theorems, their
halves, the four export-only lemmas and the four witness theorems. The challenge
`ComparatorChallenge.lean` states them with `sorry` and imports only the translations,
`Sim/Rel.lean`, `Sim/RefPure.lean` and the `Sim` modules that prove nothing. Comparator checks
that the proofs have these statements and use only the permitted axioms:

* `propext`, `Quot.sound`, `Classical.choice`,
* `Str.Insts.CoreFmtDisplay.fmt` and `hpke_rs_crypto.error.Error.Insts.CoreFmtDisplay.fmt`.

The last two are `Display` functions that Aeneas declares as axioms, because their bodies
are outside the translation. They occur only on error paths, and each is a function into an
inhabited type. `seal_base_refines` and `open_base_refines` depend on all five. The proofs
contain no `sorry` and no `native_decide`, and no proof raises the heartbeat limit.

{sourceLines "tracks/hpke/lean/comparator.json" "\"permitted_axioms\""}

:::heading "8. What the theorems trust"
:::

The theorems are about the Lean translations, and their premises are about the shared
models. Their reading as statements about the Rust programs and RFC 9180 rests on these
parts, which no proof checks:

1. Charon, Aeneas and the Aeneas Lean library translate the two programs faithfully.
2. The shared models in `Shared/`. HMAC on a normalized key, the hash of a long key, X25519
   and the AEAD are opaque. The theorems say nothing about these algorithms. The HKDF model
   has no SHA-256 message limit.
3. The model of the crypto library of the reference (`Ref/FunsExternal.lean`). It connects
   the HKDF, X25519 and AEAD calls of the reference to the shared models. For AES-256-GCM it
   uses the shared AEAD, but the hacspec library returns an error. The model seal can fail,
   but the hacspec seal never fails.
4. The `hacspec_lib` shim, 147 lines of plain Rust. It has two known differences from the
   original library, in XOR and in `update_slice`. The reference calls these functions only
   in `ComputeNonce`, on inputs where the shim and the library agree.
5. 11 hand-written models on the hpke-rs side: 10 `std` functions and `util::xor_bytes`. The
   models ignore the allocation limits of Rust, so the theorems also cover lengths where a
   Rust program panics.
6. The two `Display` axioms of section 7.
7. hpke-spec is a correct reading of RFC 9180. With the `kat` feature, the shim gives the
   crypto functions real bodies, and the reference passes 24 RFC 9180 test vectors on
   x86-64.

:::heading "9. The libsignal version"
:::

libsignal `fc90b90f` encrypts with hpke-rs 0.7.0 in base mode with the suite
DHKEM(X25519, HKDF-SHA256), HKDF-SHA256, AES-256-GCM, through its own provider. The script
`compare-hpke-rs-0.7.0.sh` compares the 0.7.0 crate files whose checksums libsignal's
`Cargo.lock` records with the source at `e1a4b12d`. They differ in two places off the path of
seal and open: a line of a `test_util` helper and a formatting change in hpke-rs-crypto. This
comparison is a source check, not a proof. No theorem discharges `ProviderSpec` for the
libsignal provider or fixes its domain `D`.

:::heading "10. What is not covered"
:::

1. Single-shot only. Repeated `seal` and `open` on one context, sequence numbers other than
   0 and the counter limit are not proved. They need a forward simulation of the context.
2. No secret export, single-shot or from a context.
3. Base mode only. The PSK, Auth and AuthPSK modes, `AuthEncap` and `AuthDecap` are not
   proved.
4. One KEM and one KDF: DHKEM(X25519, HKDF-SHA256) and HKDF-SHA256. For HKDF-SHA384 and
   HKDF-SHA512 the reference returns an error.
5. 32-byte X25519 keys only. No theorem covers a private key, a public key or an `enc` of
   another length.
6. Outside the domain `D` and the length premises, the theorems say nothing.
7. No theorem proves `ProviderSpec` or `RngYields` for a real provider.
8. On a 32-bit target, the SHA-256 of hacspec overflows for a message of `2^29` bytes or
   more. The base-mode HKDF domains exclude only the 64-bit limit `2^61`.
9. CI does not build track C. The checks run by hand.

The proof found three differences between hpke-rs and the reference. hpke-rs passes the
salt `[0x00]` where the RFC passes the empty string, which gives the same key. In the PSK
modes, hpke-rs rejects a PSK shorter than 32 bytes, and the reference accepts any nonempty
PSK. In `LabeledExpand`, hpke-rs checks `L > 65535` where the reference rejects
`L > 255 * Nh`. The theorems exclude the last two by their premises.

The
[track README](https://github.com/Beneficial-AI-Foundation/ref-impl-simulation/blob/main/tracks/hpke/README.md)
gives the theorems, the trusted base and the limitations. Its
[appendix](https://github.com/Beneficial-AI-Foundation/ref-impl-simulation/blob/main/tracks/hpke/appendix.md)
gives the sources at their commits, every statement and its axioms, the edits and the steps
to reproduce the proofs.

{include 1 RefImplSite.Rfc9180}
