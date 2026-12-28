import VersoManual
import RefImplSite.Card
import RefImplSite.Extract
import HpkeSim

/-! Subchapter: RFC 9180 walkthrough of the context API and secret export (track C). The steps
of RFC 9180 §5.2, §5.3 and §6.2, each next to the code of hpke-spec and hpke-rs and the
theorems of the chapter HPKE that relate them. The page uses the HPKE cards of
`RefImplSite/Card.lean`. -/

open Verso.Genre Manual
open Verso.Genre.Manual.InlineLean
open RefImplSite

set_option doc.verso true
set_option verso.docstring.allowMissing true
set_option refImplSite.cards "hpke"

#doc (Manual) "RFC 9180 walkthrough: contexts and export" =>
%%%
tag := "hpke-multishot"
file := "hpke-multishot"
htmlSplit := .never
%%%

This page walks through the context API of
[RFC 9180](https://www.rfc-editor.org/rfc/rfc9180): seal and open at every sequence number
(section 5.2), and secret export (sections 5.3 and 6.2). The page
{ref "rfc9180"}[RFC 9180 walkthrough: single-shot seal and open] covers the steps of the
setup. The cards have the same five columns, and a script checks each quote against the RFC
text. Below the columns, each card names the theorem of the chapter {ref "hpke"}[HPKE] that covers the
step and shows its Lean statement. The chapter states the premises and defines the terms.

The badges have the meaning of the first walkthrough:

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

The chapter {ref "hpke"}[HPKE] defines contexts, `CtxRel`, `Ctx.Wf`, `SimInv` and `StepRel`
(Definitions 6 to 10).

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

`computeNonce_inj` is Lemma 2 of the chapter {ref "hpke"}[HPKE].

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

`ContextS.Seal` and `ContextR.Open` call the AEAD before `IncrementSeq`. Lemma 1 of the
chapter {ref "hpke"}[HPKE] gives the counter limit in `Sim.RefPure`, and the text after it explains why
both programs return an error at `seq = 2^64 - 1`.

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

Theorem 2 of the chapter {ref "hpke"}[HPKE], seal case.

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

Theorem 2 of the chapter {ref "hpke"}[HPKE], open case. The halves are `ref_context_r_open_spec` and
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

Theorem 3 of the chapter {ref "hpke"}[HPKE], with the runs of Definition 11. `realRun` and `refRun`
are Lean models of a caller, not translated code. Neither program checks the roles of the
RFC quote, so the theorem also covers a sender context that opens.

{statement "Sim.run_refines"}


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

Theorem 4 of the chapter {ref "hpke"}[HPKE]. Both setups return an error, or both return
contexts from which every run with `OpOk D` agrees. It follows from Lemma 3 of the chapter
(`setup_sender_sim`, `setup_receiver_sim`), which gives contexts that satisfy `SimInv`, and
Theorem 3. Single-shot seal and open use the same lemma.

{statement "Sim.setup_sender_run_refines"}

{statement "Sim.setup_receiver_run_refines"}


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
formed for an export-only suite. The chapter {ref "hpke"}[HPKE] lists these lemmas in the remark at the
end of section 4.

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

Section 5 of the chapter {ref "hpke"}[HPKE] defines `ExportSpec` and the export relations, and lists
the three cases of the output length `L`.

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

Theorem 8 of the chapter {ref "hpke"}[HPKE]. It takes `CtxRel` and no premise on the provider other
than the one on Expand. The halves are `ref_context_export_spec` and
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

Theorem 9 of the chapter {ref "hpke"}[HPKE], sender case.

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

Theorem 9 of the chapter {ref "hpke"}[HPKE], receiver case.

{statement "Sim.receiver_export_refines"}
::::
:::::::


# Lean definitions
%%%
tag := "ms-definitions"
number := false
%%%

The Lean source of the definitions that the cards use. The chapter {ref "hpke"}[HPKE] shows the
definitions that the theorems use.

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
