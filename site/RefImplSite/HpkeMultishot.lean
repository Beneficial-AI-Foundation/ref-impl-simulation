import VersoManual
import RefImplSite.Card
import RefImplSite.Extract
import HpkeSim

/-! Chapter: multi-shot contexts and secret export of track C. The steps of RFC 9180 §5.2,
§5.3 and §6.2, each next to the code of hpke-spec and hpke-rs and the Lean theorems that
relate them. The page imports track C and uses the HPKE cards of `RefImplSite/Card.lean`. -/

open Verso.Genre Manual
open Verso.Genre.Manual.InlineLean
open RefImplSite

set_option doc.verso true
set_option verso.docstring.allowMissing true
set_option refImplSite.cards "hpke"

#doc (Manual) "Multi-shot contexts and secret export" =>
%%%
tag := "hpke-multishot"
file := "hpke-multishot"
htmlSplit := .never
%%%

:::box "site-lead"
*In short.* We proved in Lean that the context functions of hpke-rs at commit `e1a4b12d`
compute the same as the context functions of the hpke-spec reference, in base mode with
DHKEM(X25519, HKDF-SHA256) and HKDF-SHA256:

* `Context::seal` and `Context::open` against `ContextS_Seal` and `ContextR_Open`, at every
  sequence number, for AES-128-GCM, AES-256-GCM and ChaCha20-Poly1305,
* runs of seal and open calls on one context, mixed in any order, call by call,
* `Context::export`, `Hpke::send_export` and `Hpke::receiver_export` against
  `Context_Export`, `SendExport` and `ReceiveExport`, for every AEAD identifier and every
  value of `L`.

In each theorem, both sides return `Ok` with the same bytes, or both sides return an error.
The theorems hold for every crypto provider that meets their premises. No theorem states
that `open` gives back the plaintext of `seal`. A run is a Lean model of a caller, not
translated code. The trusted base is the one of the chapter {ref "hpke"}[HPKE], section 8.
:::

This page continues the subchapter {ref "rfc9180"}[RFC 9180 and the Lean proofs]. That page
covers single-shot `seal` and `open`. Both programs run them as a setup followed by one
context call, and the single-shot theorems apply the context step theorems of this page. This
page covers the context API of [RFC 9180](https://www.rfc-editor.org/rfc/rfc9180): seal and
open at every sequence number (section 5.2), and secret export (sections 5.3 and 6.2). The
cards have the same five columns, and a script checks each quote against the RFC text.

This page uses the definitions of section 2 of the chapter {ref "hpke"}[HPKE]: the
notation `|x|`, `Usize.max` and `maxInfoLen`, the shared models, the AEAD identifiers with
`AeadRel` and `realAead`, the AEAD domain `D`, the premises on the provider with `SetupSpec`
and `ProviderSpec`, and the relational triple `rel`. It defines the new terms before the
cards that use them.

The badges have the meaning of the RFC 9180 page:

* {badge "proved"}[proved against the reference] A Lean theorem relates the Aeneas
  translations of hpke-rs and of hpke-spec, under the hypotheses in its statement.
* {badge "open"}[open] The code exists on both sides, but no relational theorem covers it.

Every card is for base mode with DHKEM(X25519, HKDF-SHA256) and HKDF-SHA256. The theorems
take a provider as a parameter. They are about return values and contexts, not about side
effects such as the erasure of secrets.

:::table +header
* * Step of RFC 9180
  * Section
  * Status
* * {ref "ms-nonce"}[ComputeNonce]
  * 5.2
  * {badge "proved"}[proved, inside the step theorems]
* * {ref "ms-increment"}[IncrementSeq and the counter limit]
  * 5.2
  * {badge "proved"}[proved, inside the step theorems]
* * {ref "ms-seal"}[ContextS.Seal]
  * 5.2
  * {badge "proved"}[proved for every sequence number]
* * {ref "ms-open"}[ContextR.Open]
  * 5.2
  * {badge "proved"}[proved for every sequence number]
* * {ref "ms-runs"}[Runs of seal and open]
  * 5.2
  * {badge "proved"}[proved for a Lean model of a caller]
* * {ref "ms-setup-run"}[Setup followed by a run]
  * 5.1.1, 5.2
  * {badge "proved"}[proved]
* * {ref "ms-export-only"}[Seal and open with the export-only AEAD]
  * 5.2, 5.3
  * {badge "open"}[open: one-sided lemmas only]
* * {ref "ms-export"}[Context.Export]
  * 5.3
  * {badge "proved"}[proved]
* * {ref "ms-send-export"}[SendExport]
  * 6.2
  * {badge "proved"}[proved]
* * {ref "ms-receive-export"}[ReceiveExport]
  * 6.2
  * {badge "proved"}[proved]
:::

{colBar}

# Context seal and open
%%%
tag := "ms-context"
number := false
%%%

*Definition (context).* A context holds the AEAD key, the base nonce, the sequence number
and the exporter secret. In the reference, a context is a tuple
`(key, base_nonce, seq, exporter_secret)`, and `ContextS_Seal` and `ContextR_Open` return a
new tuple. In hpke-rs, a context is a `Context` value, and its methods take `&mut self`. In
the Lean translation, the methods return the new context.

*Definition (`CtxRel`, `Ctx.Wf`).* `CtxRel c t` holds when the real context `c` and the
reference context `t` have the same key, base nonce, sequence number and exporter secret. A
context is well formed for a suite (`Ctx.Wf`) when the key has `Nk` bytes, the base nonce
has `Nn` bytes, the sequence number is at most `maxSeq` and the exporter secret has 32
bytes. For the three AEADs with a key, `Nn` is 12 and `maxSeq` is `2^64 - 1`. For the
export-only AEAD, `Nk` and `Nn` are 0 and `maxSeq` is 0.

*Definition (simulation invariant).* Let `m` be an AEAD model and `a` a reference AEAD
identifier. `SimInv m a c t` holds when

1. `CtxRel c t`,
2. `a` and the AEAD identifier of `c` both name the AEAD with the shared model `m`, so they
   are not the export-only AEAD,
3. `c` is well formed.

{definition "Sim.SimInv"}

*Definition (step relation).* `StepRel m a t r s` relates the result `r` of a real call and
the result `s` of a reference call from the reference context `t`. It holds when both
results are `Ok` with the same bytes and the new contexts satisfy `SimInv m a`, or when both
results are errors and the new real context satisfies `SimInv m a` with the old context `t`.
The second case uses `t` because the reference returns no context on error.

{definition "Sim.StepRel"}

## ComputeNonce
%%%
tag := "ms-nonce"
number := false
%%%

:::::::card
::::::cols
:::::col "rfc" (sections := "5.2")
> "The nonce used for each encryption or decryption operation is the result of XORing base_nonce with the current sequence number, encoded as a big-endian integer of the same length as base_nonce."

```
def Context<ROLE>.ComputeNonce(seq):
  seq_bytes = I2OSP(seq, Nn)
  return xor(self.base_nonce, seq_bytes)
```
:::::
:::::col "ref-rust"
{rustOf "Ref.ComputeNonce"}
:::::
:::::col "ref-lean"
{definition "Ref.ComputeNonce"}
:::::
:::::col "real-rust"
{rustOf "Real.Context.compute_nonce"}
:::::
:::::col "real-lean"
{definition "Real.Context.compute_nonce"}
:::::
::::::
::::results
{badge "proved"}[proved against the reference, inside the step theorems]

Both programs keep the sequence number in a `u64`. The reference writes its 8 big-endian
bytes at the end of `Nn` zero bytes. hpke-rs writes `Nn - 8` zero bytes and then the 8 bytes.
The two lemmas below show that each side returns `computeNonce` of `Sim.RefPure`: the base
nonce xor `I2OSP(seq, Nn)`. The reference lemma needs an AEAD that is not export-only
(`refAead a = .seal m`) and a 12-byte base nonce. The hpke-rs lemma needs a nonce of at least
8 bytes. No relational theorem is about this step alone. The step
theorems of the cards {ref "ms-seal"}[ContextS.Seal] and {ref "ms-open"}[ContextR.Open] use
both lemmas.

{statement "Sim.ref_compute_nonce"}

{statement "Sim.real_compute_nonce"}

`computeNonce_inj` is a lemma about the spec only. For a base nonce of at least 8 bytes,
two sequence numbers below `2^64` give the same nonce only if they are equal.

{statement "Sim.RefPure.computeNonce_inj"}
::::
:::::::

## IncrementSeq and the counter limit
%%%
tag := "ms-increment"
number := false
%%%

:::::::card
::::::cols
:::::col "rfc" (sections := "5.2")
> "Implementations MAY use a sequence number that is shorter than the nonce length (padding on the left with zero), but MUST raise an error if the sequence number overflows."

```
def Context<ROLE>.IncrementSeq():
  if self.seq >= (1 << (8*Nn)) - 1:
    raise MessageLimitReachedError
  self.seq += 1
```
:::::
:::::col "ref-rust"
{rustOf "Ref.IncrementSeq"}
:::::
:::::col "ref-lean"
{definition "Ref.IncrementSeq"}
:::::
:::::col "real-rust"
{rustOf "Real.Context.increment_seq"}
:::::
:::::col "real-lean"
{definition "Real.Context.increment_seq"}
:::::
::::::
::::results
{badge "proved"}[proved against the reference, inside the step theorems]

For a 12-byte nonce, the limit of the RFC pseudocode is `2^96 - 1`. Both programs keep the
sequence number in a `u64`, so they use the shorter counter that the RFC allows. The
reference checks `seq = 2^64 - 1` in addition to the RFC test. hpke-rs makes the RFC test,
with the nonce length of the provider, and then a checked addition. Under `LengthsStd`, that
nonce length is 12. So both return an error at `seq = 2^64 - 1`, and hpke-rs then
keeps the context. The reference lemmas need `refAead a = .seal m`. The hpke-rs lemma needs
`LengthsStd` and an AEAD that is not `HpkeExport`.

{statement "Sim.ref_increment_seq_ok"}

{statement "Sim.ref_increment_seq_limit"}

{statement "Sim.real_increment_seq"}

`ContextS.Seal` and `ContextR.Open` call the AEAD before `IncrementSeq`. In the spec,
`ctxStep_at_limit` states that a step at `seq = 2^64 - 1` returns no value and keeps the
context, and `ctxRun_limit` states the same for every call of a run from that point. The
step halves of the next two cards relate each program to `ctxStep`. Together they give that,
under the premises of the halves, both programs return an error at this sequence number. No
single theorem states this for the two programs, and no proof runs `2^64` calls.

{statement "Sim.RefPure.ctxStep_at_limit"}

{statement "Sim.RefPure.ctxRun_limit"}
::::
:::::::

## ContextS.Seal
%%%
tag := "ms-seal"
number := false
%%%

:::::::card
::::::cols
:::::col "rfc" (sections := "5.2")
```
def ContextS.Seal(aad, pt):
  ct = Seal(self.key, self.ComputeNonce(self.seq), aad, pt)
  self.IncrementSeq()
  return ct
```
:::::
:::::col "ref-rust"
{rustOf "Ref.ContextS_Seal"}
:::::
:::::col "ref-lean"
{definition "Ref.ContextS_Seal"}
:::::
:::::col "real-rust"
{rustOf "Real.Context.seal"}
:::::
:::::col "real-lean"
{definition "Real.Context.seal"}
:::::
::::::
::::results
{badge "proved"}[proved against the reference, for every sequence number]

*Theorem (`context_seal_refines`).* Let `inst` be a provider, `c` a real context with
AEAD identifier `id`, `t` a reference context, `m` an AEAD model, `a` a reference AEAD
identifier and `D` an AEAD domain. Assume `LengthsStd inst`, `SealIsShared inst id m D` and
`SimInv m a c t`. Let `aad` and `pt` be byte strings with `D |aad| |pt|` and
`|pt| + 16 ≤ Usize.max`. Let hpke-rs run `Context::seal` on `c`, `aad` and `pt`, and let the
reference run `ContextS_Seal` on `t` and the same bytes. Then `rel` holds with
`StepRel m a t`. So both programs return the same ciphertext and new contexts that satisfy
`SimInv`, or both return an error, and the key, the base nonce, the sequence number and the
exporter secret of the real context do not change.

{statement "Sim.context_seal_refines"}

The theorem joins two halves with `rel_of_specs`. `ref_context_s_seal_spec` shows that
`ContextS_Seal` computes `ctxSeal` of `Sim.RefPure`, and `real_context_seal_spec` shows that
`Context::seal` computes one `ctxStep`.
::::
:::::::

## ContextR.Open
%%%
tag := "ms-open"
number := false
%%%

:::::::card
::::::cols
:::::col "rfc" (sections := "5.2")
```
def ContextR.Open(aad, ct):
  pt = Open(self.key, self.ComputeNonce(self.seq), aad, ct)
  if pt == OpenError:
    raise OpenError
  self.IncrementSeq()
  return pt
```
:::::
:::::col "ref-rust"
{rustOf "Ref.ContextR_Open"}
:::::
:::::col "ref-lean"
{definition "Ref.ContextR_Open"}
:::::
:::::col "real-rust"
{rustOf "Real.Context.open"}
:::::
:::::col "real-lean"
{definition "Real.Context.open"}
:::::
::::::
::::results
{badge "proved"}[proved against the reference, for every sequence number]

*Theorem (`context_open_refines`).* Let `inst`, `c`, `id`, `t`, `m`, `a` and `D` be as in
`context_seal_refines`. Assume `LengthsStd inst`, `OpenIsShared inst id m D` and
`SimInv m a c t`. Let `aad` and `ct` be byte strings with `D |aad| (|ct| - 16)`. Let hpke-rs
run `Context::open` on `c`, `aad` and `ct`, and let the reference run `ContextR_Open` on `t`
and the same bytes. Then `rel` holds with `StepRel m a t`: both programs return the same
plaintext and new contexts that satisfy `SimInv`, or both return an error and the real
context satisfies `SimInv` with `t`. The halves are `ref_context_r_open_spec` and
`real_context_open_spec`.

{statement "Sim.context_open_refines"}
::::
:::::::

## Runs of seal and open
%%%
tag := "ms-runs"
number := false
%%%

:::::::card
::::::cols
:::::col "rfc" (sections := "5.2")
> "It is up to the application to ensure that encryptions and decryptions are done in the proper sequence, so that encryption and decryption nonces align."

> "The sender's context MUST NOT be used for decryption. Similarly, the recipient's context MUST NOT be used for encryption."
:::::
:::::col "ref-rust"
:::box "col-none"
No Rust function: a run is the Lean definition refRun, shown below the columns.
:::
:::::
:::::col "ref-lean"
:::box "col-none"
No Aeneas translation: refRun calls the translated ContextS_Seal and ContextR_Open.
:::
:::::
:::::col "real-rust"
:::box "col-none"
No Rust function: a run is the Lean definition realRun, shown below the columns.
:::
:::::
:::::col "real-lean"
:::box "col-none"
No Aeneas translation: realRun calls the translated Context::seal and Context::open.
:::
:::::
::::::
::::results
{badge "proved"}[proved against the reference, for a Lean model of a caller]

*Definition (run).* A real call is `seal aad pt` or `open aad ct` on slices (`RealOp`), and
a reference call is the same on `Seq U8` values (`RefOp`). `RealOp.spec` and `RefOp.spec` map
a call to its kind and its bytes. A run is a list of calls on one context, seals and opens in
any order. `realRun inst c ops` makes the calls of `ops` on `c` with `Context::seal` and
`Context::open`, one after the other. Each call starts from the context that the call
before it returned, also after an error. `realRun` returns the list of outputs and the last
context. `refRun a t rops` does the same with `ContextS_Seal` and `ContextR_Open`. The
reference returns no context on error, so `refRun` then keeps the old context. `realRun` and
`refRun` are Lean definitions in the statement, not translated code.

*Definition (`OpOk`, `OutRel`, `RunRel`).* `OpOk D` holds for a seal call when
`D |aad| |pt|` and `|pt| + 16 ≤ Usize.max`, and for an open call when `D |aad| (|ct| - 16)`.
These are the length premises of the step theorems. `OutRel x y` holds when both outputs are
`Ok` with the same bytes, or both are errors. `RunRel m a r s` holds when the output lists
satisfy `OutRel` position by position and the last contexts satisfy `SimInv m a`.

*Theorem (`run_refines`).* Let `inst`, `c`, `id`, `t`, `m`, `a` and `D` be as in
`context_seal_refines`. Assume `LengthsStd inst`, `SealIsShared inst id m D`,
`OpenIsShared inst id m D` and `SimInv m a c t`. The theorem takes both AEAD premises, also
for a run with only one kind of call. Let `ops` and `rops` be lists of calls with
`ops.map RealOp.spec = rops.map RefOp.spec`, so that they have the same kinds and the same
bytes call by call, and let every call satisfy `OpOk D`. Then
`rel (realRun inst c ops) (refRun a t rops) (RunRel m a)`.

The RFC says that a sender context must not open and a receiver context must not seal.
Neither program checks this, so the theorem also covers such calls.

{statement "Sim.run_refines"}

{definition "Sim.realRun"}

{definition "Sim.refRun"}
::::
:::::::

## Setup followed by a run
%%%
tag := "ms-setup-run"
number := false
%%%

:::::::card
::::::cols
:::::col "rfc" (sections := "5.2")
> "Each of the setup procedures above produces a role-specific context object that stores the AEAD and secret export parameters."
:::::
:::::col "ref-rust"
{rustOf "Ref.SetupBaseS"}

{rustOf "Ref.SetupBaseR"}
:::::
:::::col "ref-lean"
{definition "Ref.SetupBaseS"}

{definition "Ref.SetupBaseR"}
:::::
:::::col "real-rust"
{rustOf "Real.Hpke.setup_sender"}

{rustOf "Real.Hpke.setup_receiver"}
:::::
:::::col "real-lean"
{definition "Real.Hpke.setup_sender"}

{definition "Real.Hpke.setup_receiver"}
:::::
::::::
::::results
{badge "proved"}[proved against the reference]

The step and run theorems take `SimInv` as a premise. The two theorems below show that the
base-mode setup gives contexts from which every run agrees.

*Definition (`RunsAgree`).* `RunsAgree inst m a D c t` holds when the conclusion of
`run_refines` holds from `c` and `t` for every pair of lists of calls with the same kinds,
the same bytes and `OpOk D`.

*Theorem (`setup_sender_run_refines`, `setup_receiver_run_refines`).* Let `inst` be a
provider and `self` an `Hpke` value as in Theorem 1 of the chapter {ref "hpke"}[HPKE], with
AEAD identifier `id`, `realAead id = .seal m` and `AeadRel a id`. Assume
`ProviderSpec inst id m D` and the premises on the inputs of `setup_sender_refines` or
`setup_receiver_refines`: the same inputs on both sides, 32-byte keys,
`200 + |info| ≤ Usize.max`, `|info| ≤ maxInfoLen`, and, for the sender,
`RngYields inst p rand` for the generator state `p` of `self`, with `rand` as the randomness
of the reference. Then both setups return. Both return an error, or both return `Ok` with
contexts `c` and `t` such that `RunsAgree inst m a D c t`. On the sender side, both also
return the same `enc`.

{statement "Sim.setup_sender_run_refines"}

{statement "Sim.setup_receiver_run_refines"}

Both theorems follow from `setup_sender_sim` and `setup_receiver_sim`. These lemmas state
that the two setups both return an error, or both return contexts `c` and `t` with
`SimInv m a c t` and the AEAD identifier of `self`. The single-shot theorems of the chapter
{ref "hpke"}[HPKE] use the same two lemmas.

{definition "Sim.RunsAgree"}
::::
:::::::

## Seal and open with the export-only AEAD
%%%
tag := "ms-export-only"
number := false
%%%

:::::::card
::::::cols
:::::col "rfc" (sections := "5.3")
> "Applications that do not use the encryption API in Section 5.2 can use the export-only AEAD ID 0xFFFF when computing the key schedule."
:::::
:::::col "ref-rust"
{rustOf "Ref.hpke_aead.AeadSeal"}
:::::
:::::col "ref-lean"
{definition "Ref.hpke_aead.AeadSeal"}
:::::
:::::col "real-rust"
:::box "col-none"
Context::seal and Context::open of the cards above return InvalidConfig for HpkeExport.
:::
:::::
:::::col "real-lean"
:::box "col-none"
Context.seal and Context.open of the cards above.
:::
:::::
::::::
::::results
{badge "open"}[open: one-sided lemmas, no relational theorem]

For the export-only AEAD, each side has its own lemmas, and no relational theorem joins
them. On the real side, `Context::seal` and `Context::open` return `InvalidConfig` and keep
the context. On the reference side, the base nonce is empty, `AeadSeal` and `AeadOpen` return
an error, and so `ContextS_Seal` and `ContextR_Open` return an error, if the context is well
formed for an export-only suite.

{statement "Sim.real_context_seal_export"}

{statement "Sim.real_context_open_export"}

{statement "Sim.ref_context_s_seal_export_only"}

{statement "Sim.ref_context_r_open_export_only"}
::::
:::::::

# Secret export
%%%
tag := "ms-export-group"
number := false
%%%

The export theorems hold for every AEAD identifier, export-only included, because export
does not use the AEAD. They hold for every value of `L`. After a setup that succeeds on both
sides, three cases occur:

1. `L ≤ 8160 = 255 * 32`: both sides return the `L` bytes of `LabeledExpand`.
2. `8160 < L ≤ 65535`: the reference rejects `L` in `LabeledExpand`. hpke-rs passes `L` to
   the provider, and the premise on Expand says that the provider returns an error.
3. `L > 65535`: both sides reject `L` themselves, without a call to Expand.

*Definition (`exportExpandDom`, `ExportSpec`).* `exportExpandDom n L` holds when
`n ≤ 2^61 - 98` and `L ≤ 65535`. The premise on Expand is
`ExpandIsSharedOn inst .HkdfSha256 exportExpandDom`: HKDF-Expand of `inst` computes the
shared model for every 32-byte key and every info of `n` bytes and output length `L` with
`exportExpandDom n L`. The shared model has no value above 8160 bytes, so in case 2 the
premise requires an error from the provider. `ExportSpec inst` is `SetupSpec inst` together
with this premise.

*Definition (`ExportRel`, `SendExportRel`).* `ExportRel r s` holds when both results are `Ok`
with the same bytes, or both are errors. `SendExportRel r s` holds when both results are `Ok`
with the same `enc` and the same exported bytes, or both are errors.

{definition "Sim.exportExpandDom"}

{definition "Sim.ExportSpec"}

## Context.Export
%%%
tag := "ms-export"
number := false
%%%

:::::::card
::::::cols
:::::col "rfc" (sections := "5.3, 7.2.1")
> "For the KDFs defined in this specification, L has a maximum value of 255\*Nh."

```
def Context.Export(exporter_context, L):
  return LabeledExpand(self.exporter_secret, "sec",
                       exporter_context, L)
```

```
| exporter_context | 2^{61} - 120 | 2^{125} - 200 | 2^{125} - 216 |
```
:::::
:::::col "ref-rust"
{rustOf "Ref.Context_Export"}
:::::
:::::col "ref-lean"
{definition "Ref.Context_Export"}
:::::
:::::col "real-rust"
{rustOf "Real.Context.export"}
:::::
:::::col "real-lean"
{definition "Real.Context.export"}
:::::
::::::
::::results
{badge "proved"}[proved against the reference]

*Theorem (`context_export_refines`).* Let `inst` be a provider, `c` a real context whose
`Hpke` value has the KEM DHKEM(X25519, HKDF-SHA256), the KDF HKDF-SHA256 and any AEAD
identifier `id`, and `t` a reference context. Let `a` be a reference AEAD identifier with
`AeadRel a id`. Assume `ExpandIsSharedOn inst .HkdfSha256 exportExpandDom`, `CtxRel c t` and
that the exporter secret of `c` has 32 bytes. The theorem takes no other premise on the
provider. Let `exporter_context` be a byte string with `|exporter_context| ≤ 2^61 - 120`, the
bound of RFC 9180, section 7.2.1, and `22 + |exporter_context| ≤ Usize.max`, and let `L` be
a `usize` value. Let hpke-rs run `Context::export` on `c`, and let the reference run
`Context_Export` in base mode with the same KEM and KDF and the AEAD `a` on `t`, both with
the same `exporter_context` and `L`. Then `rel` holds with `ExportRel`: both programs return
the same bytes, or both return an error. The halves are `ref_context_export_spec` and
`real_context_export_spec`.

{statement "Sim.context_export_refines"}
::::
:::::::

## SendExport
%%%
tag := "ms-send-export"
number := false
%%%

:::::::card
::::::cols
:::::col "rfc" (sections := "6.2")
```
def SendExport<MODE>(pkR, info, exporter_context, L, ...):
  enc, ctx = Setup<MODE>S(pkR, info, ...)
  exported = ctx.Export(exporter_context, L)
  return enc, exported
```
:::::
:::::col "ref-rust"
{rustOf "Ref.SendExport"}
:::::
:::::col "ref-lean"
{definition "Ref.SendExport"}
:::::
:::::col "real-rust"
{rustOf "Real.Hpke.send_export"}
:::::
:::::col "real-lean"
{definition "Real.Hpke.send_export"}
:::::
::::::
::::results
{badge "proved"}[proved against the reference]

*Theorem (`send_export_refines`).* Let `inst` be a provider and `self` an `Hpke` value of
hpke-rs in base mode with DHKEM(X25519, HKDF-SHA256), HKDF-SHA256 and any AEAD identifier
`id`. Let `a` be a reference AEAD identifier with `AeadRel a id`. Assume `ExportSpec inst`
and `RngYields inst p rand` for the generator state `p` of `self`. Let `pkR`, `info` and
`exporter_context` be byte strings and `L` a `usize` value with

* `|pkR| = 32`,
* `200 + |info| ≤ Usize.max` and `|info| ≤ maxInfoLen`,
* `|exporter_context| ≤ 2^61 - 120` and `22 + |exporter_context| ≤ Usize.max`.

Let hpke-rs run `Hpke::send_export` and the reference run `SendExport` on these inputs, with
no PSK, no PSK identifier and no sender key, and with `rand` as the randomness of the
reference. The Lean translation of `Hpke::send_export` returns the result and the updated
`Hpke` value. Then `rel` holds with `fun r s => SendExportRel r.1 s`, which compares only the
result: both programs return the same `enc` and
the same exported bytes, or both return an error. Setup runs first and can fail for every
`L`, for example when the X25519 output is all zero. Then both sides return an error.

{statement "Sim.send_export_refines"}
::::
:::::::

## ReceiveExport
%%%
tag := "ms-receive-export"
number := false
%%%

:::::::card
::::::cols
:::::col "rfc" (sections := "6.2")
```
def ReceiveExport<MODE>(enc, skR, info, exporter_context, L, ...):
  ctx = Setup<MODE>R(enc, skR, info, ...)
  return ctx.Export(exporter_context, L)
```
:::::
:::::col "ref-rust"
{rustOf "Ref.ReceiveExport"}
:::::
:::::col "ref-lean"
{definition "Ref.ReceiveExport"}
:::::
:::::col "real-rust"
{rustOf "Real.Hpke.receiver_export"}
:::::
:::::col "real-lean"
{definition "Real.Hpke.receiver_export"}
:::::
::::::
::::results
{badge "proved"}[proved against the reference]

*Theorem (`receiver_export_refines`).* Let `inst`, `self`, `id` and `a` be as in
`send_export_refines`. Assume `ExportSpec inst`. Let `enc`, `skR`, `info` and
`exporter_context` be byte strings and `L` a `usize` value with `|enc| = 32`, `|skR| = 32`
and the bounds on `info` and `exporter_context` of `send_export_refines`. Let hpke-rs run
`Hpke::receiver_export` and the reference run `ReceiveExport` on these inputs, with no PSK,
no PSK identifier and no sender key. The reference takes `enc` in a pair with a ciphertext,
and `ReceiveExport` does not use the ciphertext. Then `rel` holds with `ExportRel`.

{statement "Sim.receiver_export_refines"}
::::
:::::::

# The premises can hold together
%%%
tag := "ms-witness"
number := false
%%%

The witness provider `Sim.Witness.instR rand` of the chapter {ref "hpke"}[HPKE], section 5,
is a Lean model, not a provider of hpke-rs. `providerSpec` shows that it meets
`ProviderSpec`, which contains `LengthsStd`, `SealIsShared` and `OpenIsShared`, for the three
AEADs with a key and every domain `D`. `exportSpec` shows that it meets `ExportSpec`. So the
provider premises of this page are consistent. No theorem applies the run theorems to this
provider, and no theorem proves these premises for a real provider.

{statement "Sim.Witness.exportSpec"}

# Checks and axioms
%%%
tag := "ms-checks"
number := false
%%%

The Lean kernel checks every theorem on this page when Lake builds the module of the
theorem. The site build builds track C first, and Lake rebuilds a module when its source
changes. `lake comparator`
(chapter {ref "hpke"}[HPKE], section 7) also checks the statements and the axioms of 26
theorems of this work: the relational theorems of the cards, their halves,
`ref_context_s_seal_export_only`, `ref_context_r_open_export_only`, `exportSpec`,
`computeNonce_inj`, `ctxStep_at_limit` and `ctxRun_limit`. It does not check the nonce and
counter lemmas, `real_context_seal_export` or `real_context_open_export`.

`#print axioms` gives these lists. The nonce and counter lemmas of both sides, the reference
halves, the reference export-only lemmas, the spec lemmas and `exportSpec` use only
`propext`, `Classical.choice` and `Quot.sound`. The step and run theorems, their real halves
and the real export-only lemmas add `Str.Insts.CoreFmtDisplay.fmt`. `context_export_refines`
and its real half add `hpke_rs_crypto.error.Error.Insts.CoreFmtDisplay.fmt`. The setup run
theorems and the single-shot export theorems add both. These are the two `Display` axioms of
the chapter {ref "hpke"}[HPKE], section 7.

# Not covered
%%%
tag := "ms-not-covered"
number := false
%%%

1. Round trips. No theorem states that `open` of the output of `seal` returns the plaintext.
2. The export-only AEAD on context seal and open. Each side has error lemmas, but no
   relational theorem joins them.
3. Runs. `realRun` and `refRun` are Lean models of a caller. No translated program makes
   these calls.
4. The counter limit. No single theorem states the error at `seq = 2^64 - 1` for the two
   programs. It follows from the step halves and `ctxStep_at_limit`.
5. Base mode only, with DHKEM(X25519, HKDF-SHA256) and HKDF-SHA256. The PSK, Auth and
   AuthPSK modes are not proved.
6. Outside the domain `D` and the length premises, the theorems say nothing. No theorem fixes
   `D` for a real provider.
7. Export for `8160 < L ≤ 65535` rests on the premise that the provider returns an error.
8. No theorem proves `ProviderSpec`, `ExportSpec` or `RngYields` for a real provider.

# Lean definitions
%%%
tag := "ms-definitions"
number := false
%%%

The Lean source of the definitions of this page and of section 2 of the chapter
{ref "hpke"}[HPKE] that the theorems use.

The relations of the context theorems:

{definition "Sim.CtxRel"}

{definition "Sim.OutRel"}

{definition "Sim.RunRel"}

{definition "Sim.OpOk"}

{definition "Sim.RealOp"}

{definition "Sim.RefOp"}

{definition "Sim.RealOp.spec"}

{definition "Sim.RefOp.spec"}

{definition "Sim.realStep"}

{definition "Sim.refStep"}

The spec of a context in `Sim.RefPure`:

{definition "Sim.RefPure.Ctx"}

{definition "Sim.RefPure.Ctx.Wf"}

{definition "Sim.RefPure.CtxLen"}

{definition "Sim.RefPure.computeNonce"}

{definition "Sim.RefPure.ctxSeal"}

{definition "Sim.RefPure.ctxOpen"}

{definition "Sim.RefPure.Op"}

{definition "Sim.RefPure.ctxStep"}

{definition "Sim.RefPure.ctxRun"}

{definition "Sim.RefPure.ctxExport"}

{definition "Sim.ExportRel"}

{definition "Sim.SendExportRel"}

{definition "Sim.sendExportBase"}

{definition "Sim.receiveExportBase"}

The premises on the provider:

{definition "Sim.LengthsStd"}

{definition "Sim.SealIsShared"}

{definition "Sim.OpenIsShared"}

{definition "Sim.ExpandIsSharedOn"}

{definition "Sim.ProviderSpec"}

# Source of the RFC text
%%%
tag := "ms-source"
number := false
%%%

The quotes come from RFC 9180, _Hybrid Public Key Encryption_, by R. Barnes, K. Bhargavan,
B. Lipp and C. Wood, February 2022, an IRTF-stream RFC. Copyright (c) 2022 IETF Trust and the
persons identified as the document authors. The quotes and the pseudocode are unchanged, and
each card links to the sections from which its quotes come. Read the
[full text](https://www.rfc-editor.org/rfc/rfc9180) on rfc-editor.org.
