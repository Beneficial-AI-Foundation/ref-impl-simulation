import VersoManual
import RefImplSite.Card
import RefImplSite.Extract
import RefImplSite.Heading
import RefImplSite.Rfc9180
import RefImplSite.HpkeMultishot
import HpkeSim

/-! Chapter: HPKE (track C). Its sections are `heading` blocks, so that they stay on one page.
The chapter states the results in the order of the context API of RFC 9180: setup, one step,
runs of steps, then single-shot seal and open, then export. Its subchapters are the two RFC
9180 walkthrough pages. The chapter imports track C and shows its declarations with
`statement` and `definition` (`RefImplSite/Extract.lean`). -/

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
*In short.* We proved in Lean that hpke-rs at commit `e1a4b12d` computes the same as the
hpke-spec reference of RFC 9180, in base mode with DHKEM(X25519, HKDF-SHA256) and
HKDF-SHA256, for these API functions:

* the sender and receiver setup, and seal and open on a context at every sequence number,
  with AES-128-GCM, AES-256-GCM or ChaCha20-Poly1305 (Theorems 1 to 4),
* single-shot seal and open (Theorems 5 to 7),
* secret export, for every AEAD identifier and every output length (Theorems 8 and 9).

In each theorem, both programs return the same bytes, or both return an error. For a run of
calls on one context, this holds call by call, and an error does not stop the run. The theorems
hold for every crypto provider of hpke-rs that meets their premises on HKDF, X25519, the
AEAD, the lengths and the generator, and for bounded input lengths.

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
No theorem is about a real provider.
:::

This chapter applies the [refinement method](./) to HPKE
([RFC 9180](https://www.rfc-editor.org/rfc/rfc9180)). The reference $`S` is
[hpke-spec](https://github.com/Beneficial-AI-Foundation/hpke-spec/tree/6d07f6c5d9e0c314d2720bf2903cb91b274912af),
a hacspec reference for RFC 9180. The implementation $`I` is
[hpke-rs at commit `e1a4b12d`](https://github.com/cryspen/hpke-rs/tree/e1a4b12d3e630c713a89e97a2a91e4a597f3fc82).

RFC 9180 builds every operation on a _context_. A setup gives a context, and seal, open and
export use it. Single-shot seal is a setup followed by one seal at sequence number 0. The
chapter follows this order. Section 3 relates the setups and the context calls. Section 4
relates single-shot seal and open, and section 5 relates export. The subchapters
{ref "rfc9180"}[RFC 9180 walkthrough: single-shot seal and open] and
{ref "hpke-multishot"}[RFC 9180 walkthrough: contexts and export] put each step of the RFC
next to the code of both programs and the theorems of this chapter.

:::heading "1. The two programs"
:::

On the path of `seal` and `open`, the source of hpke-rs is the same as hpke-rs 0.7.0, which
libsignal uses (section 7). hpke-rs is generic over the trait `HpkeCrypto`, which supplies
HKDF, Diffie-Hellman, the AEAD and the random generator. In this chapter, a _provider_ is an
instance of `HpkeCrypto`. In the Lean translation, each function that is generic over
`HpkeCrypto` takes a provider as an argument.

:::heading "Limitations" (level := 3)
:::

* Aeneas cannot read the hacspec library of the reference. A plain-Rust shim of 147 lines
  replaces it, and the 8 functions of the crypto library of the reference are opaque
  (section 7).
* Two source edits to hpke-rs make it extract. `label: &'static str` became `label: &str`,
  and a `return` inside a loop of `dh_kem::derive_key_pair` became `break` and `?`. No proof
  shows that the edits keep the behavior. Differential tests in `tracks/hpke/edit-check/`
  give evidence that they do. The tests run upstream hpke-rs and the edited copy on the
  same inputs and compare the results, errors included. A mock provider drives the edited
  loop through each of its exits.
* The RustCrypto provider of hpke-rs does not extract. The Lean code has no translation of
  a real provider, so no theorem is about one (section 7).

:::heading "2. Definitions"
:::

This section defines the terms that all theorems use. Sections 3 to 5 define the other terms
before the theorems that use them. Each definition names its Lean declaration. The folds show
the Lean source.

*Notation.* For a byte string `x`, `|x|` is the number of bytes of `x`. `Usize.max` is the
largest value of the Rust type `usize`. `maxInfoLen` is `2^61 - 91`, the bound on the length
of `info` for HKDF-SHA256 in RFC 9180, section 7.2.1. Lengths are natural numbers, so
`|ct| - 16` is 0 when `|ct| < 16`.

*Definition 1 (shared models).* The shared models are Lean functions that both sides reach
through their crypto layers. They are HKDF-Extract and HKDF-Expand over SHA-256, X25519, and
for each AEAD model `m` the functions `Shared.aeadSeal m` and `Shared.aeadOpen m`. An AEAD
model is one of AES-128-GCM, AES-256-GCM and ChaCha20-Poly1305. HMAC, X25519 and the AEAD
are opaque (section 7). An AEAD function returns bytes or no value. No value is an encryption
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
the theorems, and no theorem fixes it. If `D` is empty, the theorems that take `D` say nothing
about seal and open. The theorems on keys of a wrong length do not take `D`.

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
AES-128-GCM, 32 bytes for AES-256-GCM and ChaCha20-Poly1305. For export-only, RFC 9180 gives
no key length, and `stdNk` is 0, as in hpke-rs.
`SetupSpec inst` is the conjunction of items 1 to 6. `ProviderSpec inst id m D` is
`SetupSpec inst` together with items 7 and 8. Section 5 adds `ExportSpec`.

:::fold "The premises on the provider in Lean"
{definition "Sim.SetupSpec"}

{definition "Sim.SealIsShared"}

{definition "Sim.OpenIsShared"}

{definition "Sim.RngYields"}

{definition "Sim.ProviderSpec"}

{definition "Sim.DhRejectsLen"}

{definition "Sim.stdNk"}
:::

*Definition 5 (relational triple).* For Lean programs `m₁` and `m₂` and a relation `R`,
`rel m₁ m₂ R` holds if `m₁` returns `ok x`, `m₂` returns `ok y`, and `R x y` holds. A panic,
an overflow or divergence on either side makes it false. An HPKE error is a value, so `R` can
relate two errors. In the notation of the [refinement method](./), the premises of a theorem
are $`R_{in}`, and the relation of its conclusion is $`R_{out}`.

{definition "Sim.rel"}

*Definition 6 (contexts).* A context holds the AEAD key, the base nonce, the sequence number
and the exporter secret. In the reference, a context is a tuple
`(key, base_nonce, seq, exporter_secret)`. In hpke-rs, a context is a `Context` value, which
also holds a clone of the `Hpke` value of the setup. The clone gets a new generator from the
constructor `prng` of the provider. `Context::seal` and `Context::open` take
`&mut self`, and in the Lean translation they return the new context. `Context::export`
takes `&self` and returns only the exported bytes. `CtxRel c t` holds when the real context `c` and
the reference context `t` have the same key, base nonce, sequence number and exporter
secret. It says nothing about lengths or about the AEAD.

*Definition 7 (well-formed context).* A context is well formed for a suite (`Ctx.Wf`) when
the key has `Nk` bytes, the base nonce has `Nn` bytes, the sequence number is at most
`maxSeq` and the exporter secret has 32 bytes. For the three AEADs with a key, `Nn` is 12
and `maxSeq` is `2^64 - 1`. For the export-only AEAD, `Nk` and `Nn` are 0 and `maxSeq` is 0.

*Definition 8 (simulation invariant).* Let `m` be an AEAD model and `a` a reference AEAD
identifier. `SimInv m a c t` holds when

1. `CtxRel c t`,
2. `a` and the AEAD identifier of `c` both name the AEAD with the shared model `m`, so they
   are not the export-only AEAD,
3. `c` is well formed.

`SimInv` does not fix the sequence number.

:::fold "CtxRel, Ctx.Wf and SimInv in Lean"
{definition "Sim.CtxRel"}

{definition "Sim.RefPure.Ctx.Wf"}

{definition "Sim.SimInv"}
:::

The section {ref "rfc9180-definitions"}[Definitions used by the results] of the first
walkthrough shows the Lean source of `maxInfoLen`, `AeadRel`, `realAead` and `AeadDomain`.

:::heading "3. Contexts and runs"
:::

In sections 3 to 5, `inst` is a provider, and `self` is an `Hpke` value of hpke-rs
in base mode, with the KEM DHKEM(X25519, HKDF-SHA256), the KDF HKDF-SHA256 and the AEAD
identifier `id`. `a` is a reference AEAD identifier with `AeadRel a id`, and `D` is an AEAD
domain. Both programs get no PSK, no PSK identifier and no sender key, and the reference gets
the suite of `self` with `a` as its AEAD. _Setup inputs_ are byte strings with these lengths:

* for the sender, `|pkR| = 32`, and for the receiver, `|enc| = 32` and `|skR| = 32`,
* `200 + |info| ≤ Usize.max` and `|info| ≤ maxInfoLen`.

*Definition 9 (setup relations).* `SetupSRel r s` holds if both results are `Ok` with the
same `enc` and contexts that satisfy `CtxRel`, or both results are errors. `SetupRRel r s`
is the same without `enc`.

*Theorem 1 (setup: `setup_sender_refines`, `setup_receiver_refines`).* Let `id` be any AEAD
identifier, export-only included. Assume `SetupSpec inst`, and for the sender,
`RngYields inst p rand`, where `p` is the generator state of `self`.

* Sender: let hpke-rs run `Hpke::setup_sender` and the reference run `SetupBaseS` on the same
  setup inputs, with `rand` as the randomness of the reference. Then `rel` holds with
  `fun r s => SetupSRel r.1 s`.
* Receiver: let hpke-rs run `Hpke::setup_receiver` and the reference run `SetupBaseR` on the
  same setup inputs. Then `rel` holds with `SetupRRel`.

The conclusion is `CtxRel`, not `SimInv`, so Theorem 1 holds for the export-only AEAD too.
Lemma 3 gives `SimInv` when the AEAD has a model.

:::fold "Theorem 1 in Lean"
{statement "Sim.setup_sender_refines"}

{statement "Sim.setup_receiver_refines"}

{definition "Sim.SetupSRel"}

{definition "Sim.SetupRRel"}
:::

*Definition 10 (step relation).* `StepRel m a t r s` relates the result `r` of a real call
and the result `s` of a reference call from the reference context `t`. It holds when both
results are `Ok` with the same bytes and the new contexts satisfy `SimInv m a`, or when both
results are errors and the new real context satisfies `SimInv m a` with the old context `t`.
The second case uses `t`, because the reference returns no context on error.

*Theorem 2 (one step: `context_seal_refines`, `context_open_refines`).* Let `c` be a real
context with AEAD identifier `id`, `t` a reference context and `m` an AEAD model. Assume
`LengthsStd inst` and `SimInv m a c t`.

* Seal: assume `SealIsShared inst id m D`. Let `aad` and `pt` be byte strings with
  `D |aad| |pt|` and `|pt| + 16 ≤ Usize.max`. Let hpke-rs run `Context::seal` on `c` and the
  reference run `ContextS_Seal` on `t`, with the same `aad` and `pt`.
* Open: assume `OpenIsShared inst id m D`. Let `aad` and `ct` be byte strings with
  `D |aad| (|ct| - 16)`. Let hpke-rs run `Context::open` on `c` and the reference run
  `ContextR_Open` on `t`, with the same `aad` and `ct`.

Then `rel` holds with `StepRel m a t`. On error, the key, the base nonce, the sequence
number and the exporter secret of the real context do not change.

:::fold "Theorem 2 in Lean"
{statement "Sim.context_seal_refines"}

{statement "Sim.context_open_refines"}

{definition "Sim.StepRel"}
:::

Both programs keep the sequence number in a `u64`, so they use a counter that is shorter
than the nonce, as the RFC allows. For a 12-byte nonce, the RFC pseudocode has the limit
`2^96 - 1`, and both programs have the limit `2^64 - 1`. Both call the AEAD before they
increment the counter. Two lemmas about `Sim.RefPure`, the pure Lean form of the reference
(section 6), describe the counter.

*Lemma 1 (counter limit: `ctxStep_at_limit`, `ctxRun_limit`).* In `Sim.RefPure`, a step from
a context with sequence number `2^64 - 1` returns no value and keeps the context. Every call
of a run from such a context does the same.

The proofs of Theorem 2 relate each program to the step of `Sim.RefPure`. So, under the
premises of Theorem 2, both programs return an error at sequence number `2^64 - 1`. No single
theorem states this for the two programs, and no proof runs `2^64` calls.

*Lemma 2 (nonce injectivity: `computeNonce_inj`).* In `Sim.RefPure`, two contexts with the
same base nonce of at least 8 bytes and sequence numbers below `2^64` give the same nonce only
if their sequence numbers are equal.

Lemma 2 is about the nonces of one base nonce. It says nothing about a copy of a context or
about a context that a caller restores.

:::fold "Lemmas 1 and 2 in Lean"
{statement "Sim.RefPure.ctxStep_at_limit"}

{statement "Sim.RefPure.ctxRun_limit"}

{statement "Sim.RefPure.computeNonce_inj"}
:::

*Definition 11 (run).* A real call is `seal aad pt` or `open aad ct` on slices (`RealOp`),
and a reference call is the same on `Seq U8` values (`RefOp`). `RealOp.spec` and `RefOp.spec`
map a call to its kind and its bytes. A run is a list of calls on one context, seals and
opens in any order. `realRun inst c ops` makes the calls of `ops` on `c` with `Context::seal`
and `Context::open`, one after the other. Each call starts from the context that the call
before it returned, also after an error. `realRun` returns the list of outputs and the last
context. `refRun a t rops` does the same with `ContextS_Seal` and `ContextR_Open`, and keeps
the old context after an error. `realRun` and `refRun` are Lean models of a caller, not
translated code.

*Definition 12 (`OpOk`, `OutRel`, `RunRel`).* `OpOk D` holds for a seal call when
`D |aad| |pt|` and `|pt| + 16 ≤ Usize.max`, and for an open call when `D |aad| (|ct| - 16)`.
These are the length premises of Theorem 2. `OutRel x y` holds when both outputs are `Ok`
with the same bytes, or both are errors. `RunRel m a r s` holds when the output lists satisfy
`OutRel` position by position and the last contexts satisfy `SimInv m a`.

*Theorem 3 (runs: `run_refines`).* Let `c`, `t` and `m` be as in Theorem 2. Assume
`LengthsStd inst`, `SealIsShared inst id m D`, `OpenIsShared inst id m D` and
`SimInv m a c t`. Let `ops` and `rops` be lists of calls with the same kinds and the same
bytes, call by call (`ops.map RealOp.spec = rops.map RefOp.spec`), and let every call
satisfy `OpOk D`. Then `rel (realRun inst c ops) (refRun a t rops) (RunRel m a)`.

The theorem takes both AEAD premises, also for a run with only one kind of call. The RFC says
that a sender context must not open and a receiver context must not seal. Neither program
checks this, so the theorem also covers such calls.

:::fold "Theorem 3 in Lean"
{statement "Sim.run_refines"}

{definition "Sim.realRun"}

{definition "Sim.refRun"}

{definition "Sim.OpOk"}

{definition "Sim.OutRel"}

{definition "Sim.RunRel"}
:::

*Lemma 3 (setup into the invariant: `setup_sender_sim`, `setup_receiver_sim`).* Let `m` be an
AEAD model with `realAead id = .seal m`. Assume `SetupSpec inst`, and for the sender,
`RngYields inst p rand` for the generator state `p` of `self`. Let both programs run the setup
of Theorem 1 on the same setup inputs. Then both setups return. Both return an error, or both
return `Ok` with contexts `c` and `t` such that `SimInv m a c t`, and the `Hpke` value of `c`
has the AEAD identifier `id`. On the sender side, both also return the same `enc`.

:::fold "Lemma 3 in Lean"
{statement "Sim.setup_sender_sim"}

{statement "Sim.setup_receiver_sim"}
:::

*Definition 13 (`RunsAgree`).* `RunsAgree inst m a D c t` holds when the conclusion of
Theorem 3 holds from `c` and `t` for every pair of lists of calls with the same kinds, the
same bytes and `OpOk D`.

*Theorem 4 (setup followed by a run: `setup_sender_run_refines`,
`setup_receiver_run_refines`).* Let `m` be an AEAD model with `realAead id = .seal m`, so
`id` is not the export-only AEAD. Assume `ProviderSpec inst id m D`, and for the sender,
`RngYields inst p rand` for the generator state `p` of `self`. Let both programs run the
setup of Theorem 1 on the same setup inputs. Then both setups return. Both return an error,
or both return `Ok` with contexts `c` and `t` such that `RunsAgree inst m a D c t`. On the
sender side, both also return the same `enc`.

Theorem 4 is the main result of this section. It starts at an API function of hpke-rs and
covers every run of seals and opens with `OpOk D` after it. It follows from Lemma 3 and
Theorem 3.

:::fold "Theorem 4 in Lean"
{statement "Sim.setup_sender_run_refines"}

{statement "Sim.setup_receiver_run_refines"}

{definition "Sim.RunsAgree"}
:::

:::heading "4. Single-shot seal and open"
:::

Single-shot seal runs a setup and then seals one message on the new context, as RFC 9180
section 6.1 says. Both programs do this: hpke-rs calls `Context::seal` and the reference calls
`ContextS_Seal`, and then both drop the context. Open is the same with `Context::open` and
`ContextR_Open`.

Theorems 5 and 6 follow the same shape. Each applies Lemma 3 and then Theorem 2 once. They do
not follow from Theorem 4, which takes both AEAD premises. Seal takes only `SealIsShared`, and
open only `OpenIsShared`.

*Definition 14 (`SealRel`, `OpenRel`).* `SealRel r s` holds if both results are `Ok` with
the same `enc` and the same ciphertext, or both results are errors. `OpenRel r s` holds if
both results are `Ok` with the same plaintext, or both results are errors.

*Theorem 5 (`seal_base_refines`).* Let `m` be an AEAD model with `realAead id = .seal m`.
Assume `SetupSpec inst`, `SealIsShared inst id m D` and `RngYields inst p rand`, where `p` is
the generator state of `self`. Let `pkR` and `info` be sender setup inputs, and let `aad` and
`pt` be byte strings with `|pt| + 16 ≤ Usize.max` and `D |aad| |pt|`. Let hpke-rs run
`Hpke::seal` on these inputs, and let the reference run `HpkeSeal` on the same bytes with the
randomness `rand`. Then `rel` holds with `fun r s => SealRel r.1 s`.

The Lean translation of `Hpke::seal` returns the HPKE result and the updated `Hpke` value.
The relation compares only the HPKE result.

*Theorem 6 (`open_base_refines`).* Let `m` be an AEAD model with `realAead id = .seal m`.
Assume `SetupSpec inst` and `OpenIsShared inst id m D`. Let `enc`, `skR` and `info` be
receiver setup inputs, and let `aad` and `ct` be byte strings with `D |aad| (|ct| - 16)`. Let
hpke-rs run `Hpke::open` on these inputs, and let the reference run `HpkeOpen` on the same
bytes, with `enc` and `ct` as one pair. Then `rel` holds with `OpenRel`.

The relations `SealRel` and `OpenRel` do not compare the errors. The one-sided theorems
`ref_seal_base_spec`, `real_seal_base_spec`, `ref_open_base_spec` and `real_open_base_spec`
show that each side returns an error exactly when `sealBase` or `openBase` returns `none`:
the X25519 output is all zero or the shared AEAD has no value.

*Theorem 7 (keys of every length: `seal_base_refines_any_key`, `open_base_refines_any_key`).*
Assume the premises of Theorem 5 or Theorem 6 without the premises on the key lengths, and
assume `DhRejectsLen inst`. Then the conclusion of Theorem 5 or Theorem 6 holds. If a key
does not have 32 bytes, both sides return an error. RustCrypto and libsignal meet
`DhRejectsLen`. Theorems 1, 4 and 9 still take 32-byte X25519 keys.

:::fold "Theorems 5 to 7 in Lean"
{statement "Sim.seal_base_refines"}

{statement "Sim.open_base_refines"}

{statement "Sim.seal_base_refines_any_key"}

{statement "Sim.open_base_refines_any_key"}

{definition "Sim.SealRel"}

{definition "Sim.OpenRel"}
:::

*Remark (export-only AEAD).* For the export-only AEAD, `realAead id = .exportOnly`, so
Lemma 3 and Theorems 2 to 7 do not apply. For single-shot seal and open, four one-sided lemmas,
`real_seal_export_only`, `real_open_export_only`, `ref_seal_export_only` and
`ref_open_export_only`, show that both sides return an error. For context seal and open,
`real_context_seal_export` and `real_context_open_export` show that hpke-rs returns
`InvalidConfig` and keeps the context. `ref_context_s_seal_export_only` and
`ref_context_r_open_export_only` show that the reference returns an error if the context is
well formed for an export-only suite. No relational theorem joins these lemmas.

:::heading "5. Secret export"
:::

Export does not use the AEAD, so the export theorems hold for every AEAD identifier,
export-only included. Export is not a call of a run, and Theorem 3 does not cover it.

*Definition 15 (`exportExpandDom`, `ExportSpec`).* `exportExpandDom n L` holds when
`n ≤ 2^61 - 98` and `L ≤ 65535`. `ExpandIsSharedOn inst .HkdfSha256 exportExpandDom` states
that HKDF-Expand of `inst` computes the shared model for every 32-byte key, every info of `n`
bytes and every output length `L` with `exportExpandDom n L`. `ExportSpec inst` is
`SetupSpec inst` together with this premise.

*Definition 16 (`ExportRel`, `SendExportRel`).* `ExportRel r s` holds when both results are
`Ok` with the same bytes, or both are errors. `SendExportRel r s` holds when both results are
`Ok` with the same `enc` and the same exported bytes, or both are errors.

The export theorems hold for every `usize` value `L`. From related contexts, three cases
occur:

1. `L ≤ 8160 = 255 * 32`: both sides return the `L` bytes of `LabeledExpand`.
2. `8160 < L ≤ 65535`: the reference rejects `L` in `LabeledExpand`. hpke-rs passes `L` to
   the provider. The shared model has no value above 8160 bytes, so the premise on Expand
   requires an error from the provider.
3. `L > 65535`: both sides reject `L` themselves, without a call to Expand.

*Theorem 8 (`context_export_refines`).* Let `c` be a real context whose `Hpke` value has the
KEM DHKEM(X25519, HKDF-SHA256), the KDF HKDF-SHA256 and any AEAD identifier `id`, and `t` a
reference context, and let `a` be a reference AEAD identifier with `AeadRel a id`. Assume
`ExpandIsSharedOn inst .HkdfSha256 exportExpandDom`, `CtxRel c t` and that the exporter
secret of `c` has 32 bytes. Let `exporter_context` be a byte string
with `|exporter_context| ≤ 2^61 - 120`, the bound of RFC 9180, section 7.2.1, and
`22 + |exporter_context| ≤ Usize.max`. Let hpke-rs run `Context::export` on `c`, and let the
reference run `Context_Export` on `t` in base mode with the same KEM and KDF and the AEAD
`a`, both with the same `exporter_context` and `L`. Then `rel` holds with `ExportRel`.

Theorem 8 takes no other premise on the provider, and it takes `CtxRel` in place of `SimInv`.

*Theorem 9 (`send_export_refines`, `receiver_export_refines`).* Assume `ExportSpec inst`, and
for the sender, `RngYields inst p rand` for the generator state `p` of `self`. Let hpke-rs run
`Hpke::send_export` and the reference run `SendExport`, or hpke-rs run
`Hpke::receiver_export` and the reference run `ReceiveExport`. Both get the same setup
inputs, the same `L` and the same `exporter_context` with the bounds of Theorem 8. The
reference sender gets `rand` as its randomness. Then `rel`
holds with `fun r s => SendExportRel r.1 s` for the sender and with `ExportRel` for the
receiver.

The Lean translation of `Hpke::send_export` returns the result and the updated `Hpke` value.
The sender relation compares only the result. The setup can fail for every `L`, for example when the X25519 output is all zero. Then both
sides return an error. The reference takes `enc` in a pair with a ciphertext, and
`ReceiveExport` does not use the ciphertext.

:::fold "Theorems 8 and 9 in Lean"
{statement "Sim.context_export_refines"}

{statement "Sim.send_export_refines"}

{statement "Sim.receiver_export_refines"}

{definition "Sim.exportExpandDom"}

{definition "Sim.ExportSpec"}

{definition "Sim.ExportRel"}

{definition "Sim.SendExportRel"}
:::

:::heading "6. Proof structure"
:::

hpke-rs groups the RFC steps into helper functions, maps errors after each primitive call
and joins several slices in one `concat`. The reference follows the RFC step by step, with
label functions and binary `concat`. So inside the setup, the context step and export, the
proof cannot pair a real step with a reference step. Instead, each side is proved alone
against `Sim.RefPure`, a pure Lean form of hpke-spec over the shared models. Theorems 1, 2, 3,
8 and 9, Lemma 3 and the layers below them are proved in three parts:

1. A real half: a Lean theorem that the hpke-rs function returns the value of a pure Lean
   function `f`, or an error when `f` has no value. Above the labeled KDF, `f` is a function
   of `Sim.RefPure`, or for `SendExport` and `ReceiveExport` the function `sendExportBase` or
   `receiveExportBase`, which joins the setup and the export of `Sim.RefPure`. For the labeled KDF, `f` is the shared model `Shared.extract` or
   `Shared.expand` itself.
2. A reference half: the same statement for the hpke-spec function and the same `f`.
3. `rel_of_specs`: if the real program returns a value with the property `P`, the reference
   program returns a value with the property `Q`, and `P x` and `Q y` imply `R x y`, then
   `rel` holds with `R`. The labeled KDF theorems make this step with `spec_mono`.

Each half uses the halves of the functions that its function calls on the same side. The two
sides meet only in `f`. The relational theorems do not trust `Sim.RefPure`, because both
halves are proved. Their statements use from `Sim.RefPure` only `maxInfoLen`, `AeadId`
through `realAead`, `Ctx.Wf` and `Suite` through `SimInv`, and `Op` through `RealOp.spec` and
`OpOk`.

For Theorem 3, `real_run_spec` and `ref_run_spec` relate each run to the run of `Sim.RefPure`,
each by induction on its own list of calls. The proof of Lemma 3 uses the setup halves and the
lemmas `setupBaseS_wf` and `setupBaseR_wf`, which state that a setup of `Sim.RefPure` gives a
well-formed context at sequence number 0.

Theorems 4, 5 and 6 pair two steps of the programs: the setup, then the calls on its context.
Theorem 4 applies Theorem 3 to the contexts of Lemma 3, which satisfy `SimInv`. Theorems 5 and
6 join Lemma 3 and Theorem 2 with the lockstep rule `rel_bind`. The one-sided halves of
single-shot seal and open, for example `real_seal_base_spec`, have the same shape on their own
side: the setup half, then the context half. `sealBase_ctx` and `openBase_ctx` write the spec
of `Sim.RefPure` in this form. Theorem 7 is proved by cases. For 32-byte keys it applies
Theorem 5 or 6. Otherwise, `rel_of_specs` joins two one-sided lemmas that state an error on
each side.

![The call trees of seal](figures/hpke-fig1-calltree.svg)

_Figure 1. The call trees of single-shot `seal` in the two programs. A grey line goes from a
function to a function that it calls. A green arrow pairs two functions and names the
refinement theorem about them. A grey arrow pairs two calls that compute the same shared
model. The two `labeled_extract`
calls of `key_schedule_context` pass the salt `[0x00]` where the reference passes the empty
salt._

![The call trees of open](figures/hpke-fig2-open-calltree.svg)

_Figure 2. The call trees of single-shot `open`. The key schedule and the layers below it are
the same as in Figure 1. The receiver deserializes `enc` and computes its own public key. No
key pair is derived, and `Hpke::random` does not run._

In the figures, some functions have no partner. `Hpke::random` and `key_schedule_context`
exist only in hpke-rs. The reference
`GenerateKeyPair` gets the randomness as an argument, and hpke-rs draws it in `Hpke::random`
and then calls `derive_key_pair`. The reference `DeriveKeyPair` returns `(sk, pk)`, and
`derive_key_pair` returns `(pk, sk)`. One-sided theorems cover these functions, for example
`real_derive_key_pair`, `ref_derive_key_pair` and `real_random`. Some of them, for example
`GenerateKeyPair`, have no theorem of their own, and the half of the function that calls them
covers them.

The table lists the relational theorems of each layer, from the API down.

:::table +header
* * Layer
  * Reference
  * hpke-rs
  * Theorems
* * Single-shot API
  * `HpkeSeal`, `HpkeOpen`
  * `Hpke::seal`, `Hpke::open`
  * Theorems 5 to 7
* * Export API
  * `SendExport`, `ReceiveExport`, `Context_Export`
  * `Hpke::send_export`, `Hpke::receiver_export`, `Context::export`
  * Theorems 8 and 9
* * Setup and runs
  * `SetupBaseS`, `SetupBaseR`, `refRun`
  * `Hpke::setup_sender`, `Hpke::setup_receiver`, `realRun`
  * Theorems 1, 3 and 4, Lemma 3
* * Context step
  * `ContextS_Seal`, `ContextR_Open`
  * `Context::seal`, `Context::open`
  * Theorem 2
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

The KEM theorems take the HKDF premises on the base-mode domains, `DhIsShared`, `PkIsShared`
and, for `Encap`, `RngYields`. The key schedule theorems need base mode, HKDF-SHA256 and an
empty PSK and PSK identifier, and hold for every KEM identifier of RFC 9180. The labeled KDF
theorems take on the provider only the HKDF premise of their KDF, and on the inputs bounds on
the lengths and equal bytes. In `labeled_extract_refines_zero_salt`, the salt is `[0x00]` for
hpke-rs and empty for the reference. `key_schedule_base_refines` and the three labeled KDF
theorems take their HKDF premises on all inputs, for Expand on every key of the hash length.
No real provider meets this form. `key_schedule_base_refines_base` takes them on the
base-mode domains, and `key_schedule_base_refines_on` on domains that the caller chooses.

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

Five differences of representation need a lemma or a relation:

1. The HKDF salt. hpke-rs passes `[0x00]` where RFC 9180 and the reference pass the empty
   string. HMAC pads short keys with zeros, so both give the same key
   (`Shared.extract_salt_zero`).
2. Big-endian encoding: `to_be_bytes` against shifts.
3. Identifiers: lookup tables against enum casts.
4. Lengths: values from the provider against constants.
5. Byte strings: `Seq U8` against `Vec U8`.

The KEM halves add the all-zero check, which the reference makes with a loop and hpke-rs
leaves to the provider, and the randomness of `Hpke::random`. Each half needs a closed form
of each small function of its side, written by hand. Lean checks these lemmas like every
other theorem, so they add work, not trust.

:::heading "A provider that meets the premises" (level := 3)
:::

`Sim.Witness.instR rand` is a provider written in Lean. It computes HKDF, X25519 and the
three AEADs with the shared models, has the RFC lengths, and has a generator that yields
`rand` if `|rand| ≤ Usize.max` and panics otherwise. It fails on the other operations. `providerSpec` proves that it meets `ProviderSpec`
for every AEAD except export-only and every domain `D`. `rngYields` proves `RngYields` for
every 32-byte `rand`, `dhRejectsLen` proves `DhRejectsLen`, and `exportSpec` proves
`ExportSpec`. So the premises on the provider can hold together. `seal_instance` and
`open_instance` apply Theorem 7 to this provider with AES-256-GCM, and
`key_schedule_instance` and `real_key_schedule_instance` apply the key schedule theorems to
it. No theorem applies Theorems 1 to 4, 8 or 9 to it. The witness is a model, not a provider of hpke-rs.

:::fold "The witness in Lean"
{statement "Sim.Witness.providerSpec"}

{statement "Sim.Witness.rngYields"}

{statement "Sim.Witness.exportSpec"}
:::

:::heading "7. Trust and scope"
:::

:::heading "What the audit checks" (level := 3)
:::

The Lean kernel checks every theorem when Lake builds its module. CI builds the Lean proofs
of track C, because the site imports `HpkeSim`. `lake comparator`, the Lean audit tool, runs
by hand, like the Rust tests and the other checks. It checks 66 theorems: the relational
theorems, their halves except those of the labeled KDF, the export-only lemmas
of single-shot seal and open and of the reference context functions, Theorem 7 without its
four one-sided lemmas for keys of a wrong length, Lemmas 1 and
2, and the eight witness theorems. It does not check the statements of the nonce and counter
lemmas of each side, of `real_context_seal_export` and `real_context_open_export`, and of
Lemma 3. It checks their proofs, because the proofs of the listed theorems use them. The challenge
`ComparatorChallenge.lean` states the theorems with `sorry` and imports only the
translations, `HpkeSim/Rel.lean`, `HpkeSim/RefPure.lean` and the `HpkeSim` modules that prove
nothing. Comparator checks that the proofs have these statements and use only these axioms:

* `propext`, `Quot.sound`, `Classical.choice`,
* `Str.Insts.CoreFmtDisplay.fmt` and `hpke_rs_crypto.error.Error.Insts.CoreFmtDisplay.fmt`.

{sourceLines "tracks/hpke/lean/comparator.json" "\"permitted_axioms\""}

The last two are `Display` functions that Aeneas declares as axioms, because their bodies
are outside the translation. They occur only on error paths, and each is a function into an
inhabited type. `#print axioms` gives these lists:

* The nonce and counter lemmas of both sides, the reference halves, the reference
  export-only lemmas, Lemmas 1 and 2 and `exportSpec` use only `propext`, `Classical.choice` and `Quot.sound`.
* Theorems 2 and 3, their real halves and the real export-only context lemmas add
  `Str.Insts.CoreFmtDisplay.fmt`.
* Theorem 8 and its real half add `hpke_rs_crypto.error.Error.Insts.CoreFmtDisplay.fmt`.
* Theorems 4, 5, 6 and 9 add both.

The proofs contain no `sorry` and no `native_decide`, and no proof raises the heartbeat
limit.

:::heading "What the reading as Rust needs" (level := 3)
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
6. The two `Display` axioms.
7. hpke-spec is a correct reading of RFC 9180. With the `kat` feature, the shim gives the
   crypto functions real bodies, and the reference passes 24 RFC 9180 test vectors on
   x86-64.
8. The two source edits to hpke-rs keep the behavior. Tests give evidence for this, not a
   proof (section 1, limitations).

:::heading "What is outside the result" (level := 3)
:::

1. Real providers. No theorem proves `ProviderSpec`, `ExportSpec` or `RngYields` for a real
   provider, or fixes its domain `D`. Outside `D` and the length premises, the theorems say
   nothing.
2. Round trips. No theorem states that `open` of the output of `seal` returns the plaintext.
3. Base mode only. The PSK, Auth and AuthPSK modes, `AuthEncap` and `AuthDecap` are not
   proved.
4. One KEM and one KDF: DHKEM(X25519, HKDF-SHA256) and HKDF-SHA256. For HKDF-SHA384 and
   HKDF-SHA512 the reference returns an error.
5. The export-only AEAD on seal and open. Each side has error lemmas, but no relational
   theorem joins them (section 4).
6. Callers. `realRun` and `refRun` are Lean models of a caller. No theorem is about two
   copies of a context, about concurrent calls or about a context that a caller restores.
7. The counter limit. No single theorem states the error at `2^64 - 1` for the two programs
   (Lemma 1).
8. Export for `8160 < L ≤ 65535` rests on the premise that the provider returns an error.
9. Side effects, for example the erasure of secrets. The theorems are about return values
   and contexts.
10. On a 32-bit target, the SHA-256 of hacspec overflows for a message of `2^29` bytes or
    more. The base-mode HKDF domains exclude only the 64-bit limit `2^61`.

libsignal `fc90b90f` encrypts with hpke-rs 0.7.0 in base mode with the suite
DHKEM(X25519, HKDF-SHA256), HKDF-SHA256, AES-256-GCM, through its own provider. The script
`compare-hpke-rs-0.7.0.sh` compares the 0.7.0 crate files whose checksums libsignal's
`Cargo.lock` records with the source at `e1a4b12d`. They differ in two places off the path of
single-shot seal and open: a line of a `test_util` helper and a formatting change in
hpke-rs-crypto. This comparison is a source check, not a proof. No theorem discharges
`ProviderSpec` for the libsignal provider or fixes its domain `D`.

:::heading "Differences that the proof found" (level := 3)
:::

hpke-rs passes the salt `[0x00]` where the RFC passes the empty string, which gives the same
key. In the PSK modes, hpke-rs rejects a PSK shorter than 32 bytes, and the reference accepts
any nonempty PSK. In `LabeledExpand`, hpke-rs checks `L > 65535` where the reference rejects
`L > 255 * Nh`. The theorems exclude the PSK difference, because they are about base mode.
Theorems 8 and 9 cover the last difference with the premise on Expand.

The
[track README](https://github.com/Beneficial-AI-Foundation/ref-impl-simulation/blob/main/tracks/hpke/README.md)
gives the theorems, the trusted base and the limitations. Its
[appendix](https://github.com/Beneficial-AI-Foundation/ref-impl-simulation/blob/main/tracks/hpke/appendix.md)
gives the sources at their commits, every statement and its axioms, the edits and the steps
to reproduce the proofs.

{include 1 RefImplSite.Rfc9180}

{include 1 RefImplSite.HpkeMultishot}
