import VersoManual
import RefImplSite.Card
import RefImplSite.Extract
import RefImplSite.Heading
import RefImplSite.Rfc9180
import RefImplSite.HpkeMultishot
import HpkeSim

/-! Chapter: HPKE (track C). Its sections are `heading` blocks, so that they stay on one page.
Its subchapters are the RFC 9180 page and the page on multi-shot contexts and secret export. The chapter imports track C and shows its
declarations with `statement` and `definition` (`RefImplSite/Extract.lean`). -/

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
crypto provider of hpke-rs that meets the premises on HKDF, X25519, the AEAD, the lengths
and the generator, for 32-byte keys, for bounded `info` lengths, and for AEAD input lengths
on which the premises on the AEAD apply (section 2). Two more theorems cover keys of every length under one more
premise on X25519.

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
[hpke-spec](https://github.com/Beneficial-AI-Foundation/hpke-spec/tree/6d07f6c5d9e0c314d2720bf2903cb91b274912af),
a hacspec reference for RFC 9180. The implementation $`I` is
[hpke-rs at commit `e1a4b12d`](https://github.com/cryspen/hpke-rs/tree/e1a4b12d3e630c713a89e97a2a91e4a597f3fc82).
The result is full refinement for one pair of API functions in base mode: `Hpke::seal`
against `HpkeSeal`, and `Hpke::open` against `HpkeOpen`. The subchapter
{ref "rfc9180"}[RFC 9180 and the Lean proofs] puts each step of the RFC on this path next to
the code and the theorems. The subchapter
{ref "hpke-multishot"}[Multi-shot contexts and secret export] does the same for context
`seal` and `open` at every sequence number and for secret export.

:::heading "1. The two programs"
:::

On the path of `seal` and `open`, the source of hpke-rs is the same as hpke-rs 0.7.0, which
libsignal uses (section 9). hpke-rs is generic over the trait `HpkeCrypto`, which supplies
HKDF, Diffie-Hellman, the AEAD and the random generator. In this chapter, a _provider_ is an
instance of `HpkeCrypto`. In the Lean translation, each function that is generic over
`HpkeCrypto` takes a provider as an argument.

:::heading "Limitations" (level := 3)
:::

* Aeneas cannot read the hacspec library of the reference. A plain-Rust shim of 147 lines
  replaces it, and the 8 functions of the crypto library of the reference are opaque
  (section 8).
* Two source edits to hpke-rs make it extract. `label: &'static str` became `label: &str`,
  and a `return` inside a loop of `dh_kem::derive_key_pair` became `break` and `?`. No proof
  shows that the edits keep the behavior. Differential tests in `tracks/hpke/edit-check/`
  give evidence that they do. The tests run upstream hpke-rs and the edited copy on the
  same inputs and compare the results, errors included. A mock provider drives the edited
  loop through each of its exits.
* The RustCrypto provider of hpke-rs does not extract. The Lean code has no translation of
  a real provider, so no theorem is about one (section 10).

:::heading "2. Definitions"
:::

This section defines every term that the theorems of sections 3 and 4 use. Each definition
names its Lean declaration. The folds show the Lean source.

*Notation.* For a byte string `x`, `|x|` is the number of bytes of `x`. `Usize.max` is the
largest value of the Rust type `usize`. `maxInfoLen` is `2^61 - 91`, the bound on the length
of `info` for HKDF-SHA256 in RFC 9180, section 7.2.1. Lengths are natural numbers, so
`|ct| - 16` is 0 when `|ct| < 16`.

*Definition 1 (shared models).* The shared models are Lean functions that both sides reach
through their crypto layers. They are HKDF-Extract and HKDF-Expand over SHA-256, X25519, and
for each AEAD model `m` the functions `Shared.aeadSeal m` and `Shared.aeadOpen m`. An AEAD
model is one of AES-128-GCM, AES-256-GCM and ChaCha20-Poly1305. HMAC, X25519 and the AEAD
are opaque (section 8). An AEAD function returns bytes or no value. No value is an encryption
or decryption failure. HKDF-Expand has no value for an output of more than `255 * 32 = 8160`
bytes.

*Definition 2 (AEAD identifiers).* hpke-rs and the reference each have a type of AEAD
identifiers, with AES-128-GCM, AES-256-GCM, ChaCha20-Poly1305 and the export-only AEAD.
`AeadRel a id` holds when the reference identifier `a` and the hpke-rs identifier `id` name
the same AEAD. `realAead id = .seal m` states that `id` names an AEAD with a key and that `m`
is its shared model. For the export-only identifier, `realAead id = .exportOnly`.

*Definition 3 (AEAD domain).* An AEAD domain `D` is a predicate on two lengths
(`AeadDomain`). `D aadLen ptLen` states that the premises on the AEAD of the provider apply
to associated data of `aadLen` bytes and a plaintext of `ptLen` bytes. `D` is a parameter of
the theorems, and no theorem fixes it.

_Example._ The table gives `D` for two providers. Each value is the largest bound at which
the provider returns a value without a panic, or the NIST SP 800-38D bound where the provider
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

*Definition 4 (premises on the provider).* Let `inst` be a provider, `id` an hpke-rs AEAD
identifier, `m` an AEAD model and `D` an AEAD domain. The premises are:

1. `ExtractIsSharedOn inst .HkdfSha256 baseExtractDom`: HKDF-Extract of `inst` computes the
   shared model for a salt of at most 64 bytes and an input of at most `2^61 - 65` bytes.
2. `ExpandIsSharedOn inst .HkdfSha256 baseExpandDom`: HKDF-Expand of `inst` computes the
   shared model for every 32-byte key, every info of at most `2^61 - 98` bytes and every
   output of at most `255 * 32` bytes.
3. `LengthsStd inst`: the key, nonce and digest lengths of `inst` are the values of RFC 9180,
   and 0 for the key and the nonce of the export-only AEAD.
4. The constructor `prng` of the random generator of `inst` returns `ok`.
5. `DhIsShared inst`: `dh` of X25519 on two 32-byte keys returns the shared X25519 value, and
   an error if and only if that value is all zero.
6. `PkIsShared inst`: `secret_to_public` of X25519 on a 32-byte key returns the shared X25519
   multiple of the base point.
7. `SealIsShared inst id m D`: for a key of `stdNk id` bytes, a 12-byte nonce, associated data
   `aad` and a plaintext `pt` with `D |aad| |pt|` and `|pt| + 16 ≤ Usize.max`, `aead_seal`
   of `inst` returns `Ok` with the bytes of `Shared.aeadSeal m` when the model has a value,
   and an error when it has none.
8. `OpenIsShared inst id m D`: the same for `aead_open` and `Shared.aeadOpen m`, for a
   ciphertext `ct` with `D |aad| (|ct| - 16)`.
9. `RngYields inst p rand`: `rand` has 32 bytes, and from the generator state `p`, the
   generator fills the zeroed 32-byte buffer of `Hpke::random` with `rand`.
10. `DhRejectsLen inst`: `dh` of X25519 returns an error when a key does not have 32 bytes.

`stdNk id` is the key length that RFC 9180 gives for the AEAD `id`: 16 bytes for
AES-128-GCM, 32 bytes for AES-256-GCM and ChaCha20-Poly1305, and 0 for export-only.
`SetupSpec inst` is the conjunction of items 1 to 6. `ProviderSpec inst id m D` is
`SetupSpec inst` together with items 7 and 8.

:::fold "The premises on the provider in Lean"
{definition "Sim.SetupSpec"}

{definition "Sim.SealIsShared"}

{definition "Sim.OpenIsShared"}

{definition "Sim.RngYields"}

{definition "Sim.ProviderSpec"}

{definition "Sim.DhRejectsLen"}
:::

:::fold "stdNk in Lean"
{definition "Sim.stdNk"}
:::

The section {ref "rfc9180-definitions"}[Definitions used by the results] of the chapter
{ref "rfc9180"}[RFC 9180] shows the Lean source of `maxInfoLen`, `AeadRel`, `realAead` and
`AeadDomain`.

*Definition 5 (relational triple).* For Lean programs `m₁` and `m₂` and a relation `R`,
`rel m₁ m₂ R` holds if `m₁` returns `ok x`, `m₂` returns `ok y`, and `R x y` holds. A panic,
an overflow or divergence on either side makes it false. In the notation of the
[refinement method](./), the premises of a theorem are $`R_{in}`, and the relation of its
conclusion is $`R_{out}`.

{definition "Sim.rel"}

*Definition 6 (output relations).* `SealRel r s` holds if both results are `Ok` with the
same `enc` and the same ciphertext, or both results are errors. The Lean translation of
`Hpke::seal` returns a pair: the HPKE result and the updated `Hpke` value. The seal theorem
uses the relation `fun r s => SealRel r.1 s`, so it compares only the HPKE result and says
nothing about the updated `Hpke` value. `OpenRel r s` holds if both
results are `Ok` with the same plaintext, or both results are errors.

:::fold "SealRel and OpenRel in Lean"
{definition "Sim.SealRel"}

{definition "Sim.OpenRel"}
:::

:::heading "3. The main theorems"
:::

In the theorems below, `inst` is a provider, and `self` is an `Hpke` value of hpke-rs in base
mode, with the KEM DHKEM(X25519, HKDF-SHA256), the KDF HKDF-SHA256 and the AEAD identifier
`id`. `m` is an AEAD model with `realAead id = .seal m`, `a` is a reference AEAD identifier
with `AeadRel a id`, and `D` is an AEAD domain. Both programs get no PSK, no PSK identifier
and no sender key, and the reference gets the suite of `self` with `a` as its AEAD.

*Theorem 1 (`seal_base_refines`).* Assume `SetupSpec inst`, `SealIsShared inst id m D` and
`RngYields inst p rand`, where `p` is the generator state of `self`. Let `pkR`, `info`, `aad`
and `pt` be byte strings with

* `|pkR| = 32`,
* `200 + |info| ≤ Usize.max` and `|info| ≤ maxInfoLen`,
* `|pt| + 16 ≤ Usize.max` and `D |aad| |pt|`.

Let hpke-rs run `Hpke::seal` on these inputs, and let the reference run `HpkeSeal` on the
same bytes with the randomness `rand`. Then `rel` holds with `fun r s => SealRel r.1 s`:
both programs return,
and both return `Ok` with the same `enc` and the same ciphertext, or both return an error.

*Theorem 2 (`open_base_refines`).* Assume `SetupSpec inst` and `OpenIsShared inst id m D`.
Let `enc`, `skR`, `info`, `aad` and `ct` be byte strings with

* `|enc| = 32` and `|skR| = 32`,
* `200 + |info| ≤ Usize.max` and `|info| ≤ maxInfoLen`,
* `D |aad| (|ct| - 16)`.

Let hpke-rs run `Hpke::open` on these inputs, and let the reference run `HpkeOpen` on the
same bytes, with `enc` and `ct` as one pair. Then `rel` holds with `OpenRel`: both programs
return, and both return `Ok` with the same plaintext, or both return an error.

In both theorems, both sides return an error exactly when the X25519 output is all zero or
the shared AEAD has no value.

*Theorem 3 (`seal_base_refines_any_key`, `open_base_refines_any_key`).* Assume the premises
of Theorem 1 or Theorem 2 without the premises on the key lengths, and assume
`DhRejectsLen inst`. Then the conclusion of Theorem 1 or Theorem 2 holds. If a key does not
have 32 bytes, both sides return an error. RustCrypto and libsignal meet `DhRejectsLen`.

:::fold "seal_base_refines in Lean"
{statement "Sim.seal_base_refines"}
:::

:::fold "open_base_refines in Lean"
{statement "Sim.open_base_refines"}
:::

For the export-only AEAD, `realAead id = .exportOnly`, so the theorems do not apply. Four
one-sided lemmas, `real_seal_export_only`, `real_open_export_only`, `ref_seal_export_only`
and `ref_open_export_only`, show that both sides return an error for it.

:::heading "4. The layers below"
:::

![The call trees of seal](figures/hpke-fig1-calltree.svg)

_Figure 1. The call trees of `seal` in the two programs. A grey line goes from a function to
a function that it calls. A green arrow pairs two functions and names the refinement theorem
about them. A grey arrow pairs two calls that compute the same shared model. A function
without an arrow has no relational theorem. The subchapter on contexts proves
`context_seal_refines`. The two `labeled_extract` calls of
`key_schedule_context` pass the salt `[0x00]` where the reference passes the empty salt._

![The call trees of open](figures/hpke-fig2-open-calltree.svg)

_Figure 2. The call trees of `open`. The key schedule and the layers below it are the same as
in Figure 1. The KEM differs from the one of `seal`. The receiver deserializes `enc` and
computes its own public key. No key pair is derived, and `Hpke::random` does not run._

The table lists the refinement theorems of each layer, from the API down.

:::table +header
* * Layer
  * Reference
  * hpke-rs
  * Theorems
* * Single-shot API
  * `HpkeSeal`, `HpkeOpen`
  * `Hpke::seal`, `Hpke::open`
  * `seal_base_refines`, `open_base_refines`
* * Context step
  * `ContextS_Seal`, `ContextR_Open`
  * `Context::seal`, `Context::open`
  * `context_seal_refines`, `context_open_refines`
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

*Why some functions have no arrow.* In Figures 1 and 2, some functions of one side have no
partner on the other side. `Hpke::random` and `key_schedule_context` exist only in hpke-rs.
Other pairs derive a key pair in the same way, but with other arguments
and results. The reference `GenerateKeyPair` gets the randomness as an argument, and
hpke-rs draws it in `Hpke::random` and then calls `derive_key_pair`. The reference
`DeriveKeyPair` returns `(sk, pk)`, and `derive_key_pair` returns `(pk, sk)`. A relational
theorem for such a pair needs its own relation on inputs and results, and no theorem above
it uses one.

The proofs do not need these arrows, because no relational theorem from the setup down is
proved by pairing the steps of the two programs. Each of these theorems is proved in three
parts, as section 6 describes:

1. A real half: a Lean theorem that the hpke-rs function returns the value of a pure Lean
   function `f`, or an error when `f` has no value. Above the labeled KDF, `f` is a function
   of `Sim.RefPure`. For the labeled KDF, `f` is the shared model `Shared.extract` or
   `Shared.expand` itself.
2. A reference half: the same statement for the hpke-spec function and the same `f`.
3. `rel_of_specs`: if the real program returns a value with the property `P`, the reference
   program returns a value with the property `Q`, and `P x` and `Q y` imply `R x y`, then
   `rel` holds with `R`. The labeled KDF theorems make this step with `spec_mono`.

Each half is proved on its own side only. It uses the halves of the functions that its
function calls on that side, for example `real_derive_key_pair` and `ref_derive_key_pair`,
which state that each side computes `deriveKeyPair` of `Sim.RefPure`. The two sides meet only
in `f`. So a function without an arrow is still proved: it has a one-sided theorem, and the
relational theorem of the layer above uses it. Most of these theorems are against
`Sim.RefPure`. `real_random` is an exception: it states that `Hpke::random` returns the bytes
`rand` of the premise `RngYields`.

Theorems 1 and 2 pair two steps. Both programs run single-shot seal as RFC 9180 section 6.1
says: a setup, then one context call on the new context, and the context is then dropped.
`setup_sender_sim` relates the two setups. On success, it also gives contexts that satisfy
`SimInv`, the context invariant of the subchapter
{ref "hpke-multishot"}[Multi-shot contexts and secret export]. Then `context_seal_refines`
relates the two context calls. The lockstep rule `rel_bind` joins the two theorems. Open is
the same with `setup_receiver_sim` and `context_open_refines`. The one-sided halves
`real_seal_base_spec` and `ref_seal_base_spec` have the same shape on their own side: the
setup half, then the context half.

Theorem 3 is proved by cases. When the keys have 32 bytes, its proofs apply Theorem 1 or
Theorem 2. Otherwise, `rel_of_specs` joins two one-sided lemmas, `real_seal_bad` and
`ref_seal_bad` or `real_open_bad` and `ref_open_bad`, which state an error on each side. `Sim.RefPure` does not
enter the trusted base, because both halves are proved theorems.

The setup and KEM theorems have the same premises as seal and open, restricted to the parts
of the provider that they use. The setup theorems take `SetupSpec` without an
AEAD premise. The KEM theorems take the HKDF premises on the base-mode domains,
`DhIsShared`, `PkIsShared` and, for `Encap`, `RngYields`. The key schedule theorems need
base mode, HKDF-SHA256 and an empty PSK and PSK identifier, and hold for every KEM
identifier of RFC 9180. The labeled KDF theorems take on the provider only the HKDF premise
of their KDF, and on the inputs equal bytes and bounds on the lengths.

`key_schedule_base_refines` and the three labeled KDF theorems take their HKDF premises on
all inputs, for Expand on every key of the hash length. No real provider meets this form.
`key_schedule_base_refines_base` takes them on the base-mode domains, and
`key_schedule_base_refines_on` on domains that the caller chooses.

:::fold "The setup theorems in Lean"
{statement "Sim.setup_sender_refines"}

{statement "Sim.setup_receiver_refines"}
:::

:::fold "The KEM theorems in Lean"
{statement "Sim.encap_refines"}

{statement "Sim.decap_refines"}
:::

:::fold "The key schedule theorems in Lean"
{statement "Sim.key_schedule_base_refines_on"}

{statement "Sim.key_schedule_base_refines_base"}

{statement "Sim.key_schedule_base_refines"}
:::

:::fold "The labeled KDF theorems in Lean"
{statement "Sim.labeled_extract_refines"}

{statement "Sim.labeled_extract_refines_zero_salt"}

{statement "Sim.labeled_expand_refines"}
:::

:::heading "5. The premises can hold together"
:::

`Sim.Witness.instR rand` is a provider written in Lean. It computes HKDF, X25519 and
the three AEADs with the shared models, has the RFC lengths, and has a generator that yields
`rand`. It fails on the other operations. `providerSpec` proves that it meets `ProviderSpec`
for every AEAD except export-only and every domain `D`, and `rngYields` proves `RngYields`
for every 32-byte `rand`. `dhRejectsLen` proves `DhRejectsLen`. So the premises of seal and
open are consistent. `seal_instance` and `open_instance` apply the theorems for keys of every
length to this provider with AES-256-GCM. The witness is a model, not a provider of hpke-rs.

:::fold "The witness in Lean"
{statement "Sim.Witness.providerSpec"}

{statement "Sim.Witness.rngYields"}
:::

:::heading "6. Proof structure"
:::

hpke-rs groups the RFC steps into helper functions, maps errors after each primitive call
and joins several slices in one `concat`. The reference follows the RFC step by step, with
label functions and binary `concat`. So from the setup down, the proof cannot pair a real
step with a reference step. Instead, each side is proved alone against `Sim.RefPure`, a pure Lean form of
hpke-spec over the shared models. For each layer of the table of section 4 above the
labeled KDF, a reference half proves that hpke-spec computes a `Sim.RefPure` function, and a
real half proves that hpke-rs computes the same function. For the labeled KDF, both halves
state the shared model `Shared.extract` or `Shared.expand` directly. `rel_of_specs`, or `spec_mono` for the labeled KDF theorems,
joins the two halves into the relational theorem. Section 4 explains why this needs no
relational theorem for the functions below a layer. The single-shot theorems instead join
the relational setup and context theorems with `rel_bind` (section 4).

The relational theorems do not trust `Sim.RefPure`, because the reference half proves that
hpke-spec computes it. The statements of the single-shot theorems and of the export theorems
use from `Sim.RefPure` only `maxInfoLen` and, through `realAead`, the type `AeadId`. The
statements of the context step and run theorems of the subchapter
{ref "hpke-multishot"}[Multi-shot contexts and secret export] also use `Ctx.Wf`, `Suite` and
`AeadId` through `SimInv`, and `Op` through `RealOp.spec` and `OpOk`.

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
two lemmas, `sealBase_ctx` and `openBase_ctx`, which write the spec as a setup followed by
one context step. Each half binds the setup half and the context half of its side, and the
context halves hold at every sequence number. Each half needs a
closed form of each small function of its side, written by hand. Lean checks these lemmas
like every other theorem, so they add work, not trust.

:::heading "7. The comparator check"
:::

`lake comparator`, the Lean audit tool, checks 66 theorems: the relational theorems, their
halves, the export-only lemmas of single-shot seal and open and of the reference context
functions, the two theorems for keys of every length, three lemmas about
the spec of a context and the eight witness theorems. The challenge
`ComparatorChallenge.lean` states them with `sorry` and imports only the translations,
`HpkeSim/Rel.lean`, `HpkeSim/RefPure.lean` and the `HpkeSim` modules that prove nothing. Comparator checks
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
8. The two source edits to hpke-rs keep the behavior. Tests give evidence for this, not a
   proof (section 1, limitations).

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

1. Multi-shot contexts are now proved, in base mode for the three AEADs with a key.
   `context_seal_refines`, `context_open_refines` and `run_refines` cover `seal` and `open`
   at every sequence number and runs of these calls on one context, under `LengthsStd`, the
   AEAD premises and a simulation invariant on the two contexts. `setup_sender_run_refines`
   and `setup_receiver_run_refines` join them with the setup. Under the premises of the step
   halves, both programs return an error at the counter limit `2^64 - 1`. This follows from
   the step halves and `ctxStep_at_limit`. Round trips are not proved. For the export-only AEAD, each side has an
   error lemma, but no relational theorem joins them. The subchapter
   {ref "hpke-multishot"}[Multi-shot contexts and secret export] gives these theorems.
2. Secret export is now proved, in base mode for every AEAD identifier and every `L`:
   `context_export_refines`, `send_export_refines` and `receiver_export_refines`. `context_export_refines`
   takes `ExpandIsSharedOn` for HKDF-SHA256 on the wider domain `exportExpandDom`
   (`L ≤ 65535`). `send_export_refines` and `receiver_export_refines` take `ExportSpec`, which
   is `SetupSpec` plus that Expand premise. For `8160 < L ≤ 65535` the Expand premise says that
   the provider returns an error.
3. Base mode only. The PSK, Auth and AuthPSK modes, `AuthEncap` and `AuthDecap` are not
   proved.
4. One KEM and one KDF: DHKEM(X25519, HKDF-SHA256) and HKDF-SHA256. For HKDF-SHA384 and
   HKDF-SHA512 the reference returns an error.
5. Keys of another length. `seal_base_refines_any_key` and `open_base_refines_any_key`
   cover them under one more premise, `DhRejectsLen`, and both sides return an error. The
   KEM and setup theorems still take 32-byte keys.
6. Outside the domain `D` and the length premises, the theorems say nothing.
7. No theorem proves `ProviderSpec` or `RngYields` for a real provider.
8. On a 32-bit target, the SHA-256 of hacspec overflows for a message of `2^29` bytes or
   more. The base-mode HKDF domains exclude only the 64-bit limit `2^61`.
9. CI builds the Lean proofs of track C, because the site imports `HpkeSim`. The other
   checks run by hand, for example comparator and the Rust tests.

The proof found three differences between hpke-rs and the reference. hpke-rs passes the
salt `[0x00]` where the RFC passes the empty string, which gives the same key. In the PSK
modes, hpke-rs rejects a PSK shorter than 32 bytes, and the reference accepts any nonempty
PSK. In `LabeledExpand`, hpke-rs checks `L > 65535` where the reference rejects
`L > 255 * Nh`. The seal and open theorems exclude the last two by their premises. The export
theorems cover the last one with the premise `ExportSpec`.

The
[track README](https://github.com/Beneficial-AI-Foundation/ref-impl-simulation/blob/main/tracks/hpke/README.md)
gives the theorems, the trusted base and the limitations. Its
[appendix](https://github.com/Beneficial-AI-Foundation/ref-impl-simulation/blob/main/tracks/hpke/appendix.md)
gives the sources at their commits, every statement and its axioms, the edits and the steps
to reproduce the proofs.

{include 1 RefImplSite.Rfc9180}

{include 1 RefImplSite.HpkeMultishot}
