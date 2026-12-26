/-
Copyright (c) 2026 Beneficial AI Foundation. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Beneficial AI Foundation
-/

module

public import HpkeSim.Context.RefProofs
public import HpkeSim.Context.RealProofs

/-!
# Multi-shot contexts: relational step and run theorems

hpke-rs `Context::seal` and `Context::open` refine hpke-spec `ContextS_Seal` and
`ContextR_Open` for any sequence number (RFC 9180 §5.2). The proofs join the unary halves of
`RealProofs.lean` and `RefProofs.lean` with `rel_of_specs`.

1. `SimInv` is the simulation invariant: `CtxRel`, the AEAD on both sides and `Ctx.Wf`.
2. `context_seal_refines` and `context_open_refines`: one step keeps `SimInv`, on success
   and on error. The outputs have the same bytes, or both sides return an error.
3. `realRun` and `refRun` make a list of calls one after the other. A failed call keeps the
   context. `run_refines` states that the two runs agree call by call and keep `SimInv`.
4. `setup_sender_run_refines` and `setup_receiver_run_refines` join the setup of base mode
   with any run on the new contexts.
-/

@[expose] public section
open Aeneas Aeneas.Std Result WP

namespace Sim
open Sim.RefPure

/-! ### Definitions -/

/-- The simulation invariant of a real context `c` and a reference context `t` for the AEAD
`m`: `CtxRel c t`, the reference AEAD `a` and the real AEAD are `m`, and the spec context is
well formed for the suite with X25519 and `m`. -/
def SimInv {C P E1 E2 : Type} (m : Shared.Aead) (a : Ref.hpke_aead.AEAD)
    (c : Real.Context C P E1 E2)
    (t : Ref.hacspec_lib.Seq U8 × Ref.hacspec_lib.Seq U8 × U64 × Ref.hacspec_lib.Seq U8) : Prop :=
  CtxRel c t ∧ refAead a = .seal m ∧ realAead c.hpke.aead_id = .seal m ∧
    (realCtx c).Wf ⟨.x25519, .seal m⟩

/-- The output relation of one step from the reference context `t`. Both sides return `Ok`
with the same bytes and the new contexts satisfy `SimInv`. Or both sides return an error and
the new real context satisfies `SimInv` with the old `t`, because the reference returns no
context on error. -/
def StepRel {C P E1 E2 : Type} (m : Shared.Aead) (a : Ref.hpke_aead.AEAD)
    (t : Ref.hacspec_lib.Seq U8 × Ref.hacspec_lib.Seq U8 × U64 × Ref.hacspec_lib.Seq U8)
    (r : core.result.Result (alloc.vec.Vec U8) Real.HpkeError × Real.Context C P E1 E2)
    (s : core.result.Result (Ref.hacspec_lib.Seq U8 ×
      (Ref.hacspec_lib.Seq U8 × Ref.hacspec_lib.Seq U8 × U64 × Ref.hacspec_lib.Seq U8))
      Ref.hpke_errors.HpkeError) : Prop :=
  (∃ v q, r.1 = .Ok v ∧ s = .Ok q ∧ v.val = q.1.b.val ∧ SimInv m a r.2 q.2) ∨
  ((∃ e, r.1 = .Err e) ∧ (∃ e, s = .Err e) ∧ SimInv m a r.2 t)

/-- One call on a real context: `Context::seal` or `Context::open`. -/
inductive RealOp
  | seal (aad pt : Slice U8)
  | open_ (aad ct : Slice U8)

/-- One call on a reference context: `ContextS_Seal` or `ContextR_Open`. -/
inductive RefOp
  | seal (aad pt : Ref.hacspec_lib.Seq U8)
  | open_ (aad ct : Ref.hacspec_lib.Seq U8)

/-- The spec operation of a real call. -/
def RealOp.spec : RealOp → Op
  | .seal aad pt => .seal aad.val pt.val
  | .open_ aad ct => .open_ aad.val ct.val

/-- The spec operation of a reference call. -/
def RefOp.spec : RefOp → Op
  | .seal aad pt => .seal aad.b.val pt.b.val
  | .open_ aad ct => .open_ aad.b.val ct.b.val

/-- The length conditions of one operation for the AEAD domain `D`. A seal needs
`D |aad| |pt|` and `|pt| + 16 ≤ Usize.max`. An open needs `D |aad| (|ct| - 16)`. -/
def OpOk (D : AeadDomain) : Op → Prop
  | .seal aad pt => D aad.length pt.length ∧ pt.length + 16 ≤ Usize.max
  | .open_ aad ct => D aad.length (ct.length - 16)

/-- One call on the real context `c`. -/
noncomputable def realStep {C P E1 E2 : Type} (inst : Real.hpke_rs_crypto.HpkeCrypto C P E1 E2)
    (c : Real.Context C P E1 E2) :
    RealOp → Result (core.result.Result (alloc.vec.Vec U8) Real.HpkeError × Real.Context C P E1 E2)
  | .seal aad pt => Real.Context.seal inst c aad pt
  | .open_ aad ct => Real.Context.open inst c aad ct

/-- The calls `ops` on the real context `c`, one after the other. It returns the result of
each call and the last context. hpke-rs returns a context on every call. -/
noncomputable def realRun {C P E1 E2 : Type} (inst : Real.hpke_rs_crypto.HpkeCrypto C P E1 E2)
    (c : Real.Context C P E1 E2) :
    List RealOp →
      Result (List (core.result.Result (alloc.vec.Vec U8) Real.HpkeError) × Real.Context C P E1 E2)
  | [] => ok ([], c)
  | op :: ops => do
    let p ← realStep inst c op
    let q ← realRun inst p.2 ops
    ok (p.1 :: q.1, q.2)

/-- One call on the reference context `t`. On error the context stays `t`, because the
reference returns no context on error. -/
def refStep (a : Ref.hpke_aead.AEAD)
    (t : Ref.hacspec_lib.Seq U8 × Ref.hacspec_lib.Seq U8 × U64 × Ref.hacspec_lib.Seq U8)
    (op : RefOp) :
    Result (core.result.Result (Ref.hacspec_lib.Seq U8) Ref.hpke_errors.HpkeError ×
      (Ref.hacspec_lib.Seq U8 × Ref.hacspec_lib.Seq U8 × U64 × Ref.hacspec_lib.Seq U8)) := do
  let s ← match op with
    | .seal aad pt => Ref.ContextS_Seal a t aad pt
    | .open_ aad ct => Ref.ContextR_Open a t aad ct
  match s with
  | .Ok (o, t') => ok (.Ok o, t')
  | .Err e => ok (.Err e, t)

/-- The calls `ops` on the reference context `t`, one after the other. It returns the result
of each call and the last context. -/
def refRun (a : Ref.hpke_aead.AEAD)
    (t : Ref.hacspec_lib.Seq U8 × Ref.hacspec_lib.Seq U8 × U64 × Ref.hacspec_lib.Seq U8) :
    List RefOp →
      Result (List (core.result.Result (Ref.hacspec_lib.Seq U8) Ref.hpke_errors.HpkeError) ×
        (Ref.hacspec_lib.Seq U8 × Ref.hacspec_lib.Seq U8 × U64 × Ref.hacspec_lib.Seq U8))
  | [] => ok ([], t)
  | op :: ops => do
    let p ← refStep a t op
    let q ← refRun a p.2 ops
    ok (p.1 :: q.1, q.2)

/-- The output relation of one call in a run: both sides return `Ok` with the same bytes, or
both sides return an error. -/
def OutRel (x : core.result.Result (alloc.vec.Vec U8) Real.HpkeError)
    (y : core.result.Result (Ref.hacspec_lib.Seq U8) Ref.hpke_errors.HpkeError) : Prop :=
  (∃ v w, x = .Ok v ∧ y = .Ok w ∧ v.val = w.b.val) ∨ ((∃ e, x = .Err e) ∧ ∃ e, y = .Err e)

/-- The output relation of a run: the outputs satisfy `OutRel` call by call, and the last
contexts satisfy `SimInv`. -/
def RunRel {C P E1 E2 : Type} (m : Shared.Aead) (a : Ref.hpke_aead.AEAD)
    (r : List (core.result.Result (alloc.vec.Vec U8) Real.HpkeError) × Real.Context C P E1 E2)
    (s : List (core.result.Result (Ref.hacspec_lib.Seq U8) Ref.hpke_errors.HpkeError) ×
      (Ref.hacspec_lib.Seq U8 × Ref.hacspec_lib.Seq U8 × U64 × Ref.hacspec_lib.Seq U8)) : Prop :=
  List.Forall₂ OutRel r.1 s.1 ∧ SimInv m a r.2 s.2

/-- Every run from `c` and `t` agrees: for all lists of calls with the same bytes and the
length conditions `OpOk D`, `realRun` and `refRun` satisfy `RunRel`. -/
def RunsAgree {C P E1 E2 : Type} (inst : Real.hpke_rs_crypto.HpkeCrypto C P E1 E2)
    (m : Shared.Aead) (a : Ref.hpke_aead.AEAD) (D : AeadDomain) (c : Real.Context C P E1 E2)
    (t : Ref.hacspec_lib.Seq U8 × Ref.hacspec_lib.Seq U8 × U64 × Ref.hacspec_lib.Seq U8) : Prop :=
  ∀ (ops : List RealOp) (rops : List RefOp), ops.map RealOp.spec = rops.map RefOp.spec →
    (∀ op ∈ ops, OpOk D op.spec) → rel (realRun inst c ops) (refRun a t rops) (RunRel m a)

/-! ### Helper lemmas -/

/-- `CtxRel c t` gives the same spec context on both sides. -/
theorem CtxRel.eq {C P E1 E2 : Type} {c : Real.Context C P E1 E2}
    {t : Ref.hacspec_lib.Seq U8 × Ref.hacspec_lib.Seq U8 × U64 × Ref.hacspec_lib.Seq U8}
    (h : CtxRel c t) : realCtx c = refCtx t := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  simp [realCtx, refCtx, h1, h2, h3, h4]

/-- A seal step in the terms of `ctxSeal`. -/
theorem ctxStep_seal_eq (m : Shared.Aead) (x : Ctx) (aad pt : List U8) :
    ctxStep m x (.seal aad pt) =
      ((ctxSeal m x aad pt).map Prod.fst, ((ctxSeal m x aad pt).map Prod.snd).getD x) := by
  simp only [ctxStep]
  generalize ctxSeal m x aad pt = o
  rcases o with _ | ⟨c, x'⟩ <;> rfl

/-- An open step in the terms of `ctxOpen`. -/
theorem ctxStep_open_eq (m : Shared.Aead) (x : Ctx) (aad ct : List U8) :
    ctxStep m x (.open_ aad ct) =
      ((ctxOpen m x aad ct).map Prod.fst, ((ctxOpen m x aad ct).map Prod.snd).getD x) := by
  simp only [ctxStep]
  generalize ctxOpen m x aad ct = o
  rcases o with _ | ⟨c, x'⟩ <;> rfl

/-- The length conditions for one domain give those for the full domain. Only the machine
bound of a seal is left. -/
theorem OpOk.true {D : AeadDomain} {o : Op} (h : OpOk D o) : OpOk (fun _ _ => True) o := by
  rcases o with ⟨aad, pt⟩ | ⟨aad, ct⟩
  · exact ⟨trivial, h.2⟩
  · trivial

/-- The common end of the two step theorems. The spec step `o` is `ctxSeal` or `ctxOpen`. -/
theorem stepRel_of {C P E1 E2 : Type} {m : Shared.Aead} {a : Ref.hpke_aead.AEAD}
    {c : Real.Context C P E1 E2}
    {t : Ref.hacspec_lib.Seq U8 × Ref.hacspec_lib.Seq U8 × U64 × Ref.hacspec_lib.Seq U8}
    (o : Option (List U8 × Ctx)) (h : SimInv m a c t)
    (hwf : ((o.map Prod.snd).getD (realCtx c)).Wf ⟨.x25519, .seal m⟩)
    (r : core.result.Result (alloc.vec.Vec U8) Real.HpkeError × Real.Context C P E1 E2)
    (s : core.result.Result (Ref.hacspec_lib.Seq U8 ×
      (Ref.hacspec_lib.Seq U8 × Ref.hacspec_lib.Seq U8 × U64 × Ref.hacspec_lib.Seq U8))
      Ref.hpke_errors.HpkeError)
    (hr : Agrees r.1 (o.map Prod.fst) (fun v p => v.val = p) ∧
      realCtx r.2 = (o.map Prod.snd).getD (realCtx c) ∧ r.2.hpke = c.hpke)
    (hs : Agrees s o (fun q v => q.1.b.val = v.1 ∧ refCtx q.2 = v.2)) :
    StepRel m a t r s := by
  obtain ⟨hrel, ha, hma, -⟩ := h
  obtain ⟨hr1, hr2, hr3⟩ := hr
  have hma' : realAead r.2.hpke.aead_id = .seal m := by rw [hr3]; exact hma
  rcases o with _ | ⟨v, x'⟩
  · simp only [Agrees, Option.map, Option.getD] at hr1 hr2 hs hwf
    exact Or.inr ⟨hr1, hs, CtxRel.of_eq (hr2.trans (CtxRel.eq hrel)), ha, hma', hr2 ▸ hwf⟩
  · simp only [Agrees, Option.map, Option.getD] at hr1 hr2 hs hwf
    obtain ⟨w, hw, hw1⟩ := hr1
    obtain ⟨q, hq, hq1, hq2⟩ := hs
    exact Or.inl ⟨w, q, hw, hq, hw1.trans hq1.symm, CtxRel.of_eq (hr2.trans hq2.symm), ha, hma',
      hr2 ▸ hwf⟩

/-- Two results that agree with the same spec output satisfy `OutRel`. -/
theorem outRel_of_agrees {x : core.result.Result (alloc.vec.Vec U8) Real.HpkeError}
    {y : core.result.Result (Ref.hacspec_lib.Seq U8) Ref.hpke_errors.HpkeError}
    {o : Option (List U8)} (hx : Agrees x o (fun v p => v.val = p))
    (hy : Agrees y o (fun q p => q.b.val = p)) : OutRel x y := by
  cases o with
  | none => exact Or.inr ⟨hx, hy⟩
  | some v =>
    obtain ⟨w, hw, hw1⟩ := hx
    obtain ⟨q, hq, hq1⟩ := hy
    exact Or.inl ⟨w, q, hw, hq, hw1.trans hq1.symm⟩

/-- Two lists of results that agree with the same spec outputs satisfy `OutRel` pointwise. -/
theorem forall₂_outRel {xs : List (core.result.Result (alloc.vec.Vec U8) Real.HpkeError)}
    {ys : List (core.result.Result (Ref.hacspec_lib.Seq U8) Ref.hpke_errors.HpkeError)}
    {os : List (Option (List U8))}
    (hx : List.Forall₂ (fun x o => Agrees x o (fun v p => v.val = p)) xs os)
    (hy : List.Forall₂ (fun y o => Agrees y o (fun q p => q.b.val = p)) ys os) :
    List.Forall₂ OutRel xs ys := by
  induction hx generalizing ys with
  | nil => cases hy; exact .nil
  | cons hxo _ ih =>
    cases hy with
    | cons hyo hy' => exact .cons (outRel_of_agrees hxo hyo) (ih hy')

/-! ### One step -/

/-- One `Context::seal` refines one `ContextS_Seal`.

Premises:
* Provider: `inst` satisfies `LengthsStd`, and `SealIsShared` for the AEAD of `c`, `m` and
  the domain `D`.
* Contexts: `SimInv m a c t`.
* Inputs: both sides get the same `aad` and `pt`.
* Lengths: `D |aad| |pt|` and `|pt| + 16 ≤ Usize.max`.

Conclusion: both sides return, and their results satisfy `StepRel m a t`: the same ciphertext
and new contexts that satisfy `SimInv`, or an error on both sides and a real context that
still satisfies `SimInv` with `t`. -/
theorem context_seal_refines {C P E1 E2 : Type} (inst : Real.hpke_rs_crypto.HpkeCrypto C P E1 E2)
    (hL : LengthsStd inst) (m : Shared.Aead) (D : AeadDomain) (a : Ref.hpke_aead.AEAD)
    (c : Real.Context C P E1 E2)
    (t : Ref.hacspec_lib.Seq U8 × Ref.hacspec_lib.Seq U8 × U64 × Ref.hacspec_lib.Seq U8)
    (h : SimInv m a c t) (hseal : SealIsShared inst c.hpke.aead_id m D)
    (aad pt : Slice U8) (raad rpt : Ref.hacspec_lib.Seq U8)
    (h1 : raad.b.val = aad.val) (h2 : rpt.b.val = pt.val)
    (hD : D aad.val.length pt.val.length) (hpt : pt.val.length + 16 ≤ Usize.max) :
    rel (Real.Context.seal inst c aad pt) (Ref.ContextS_Seal a t raad rpt) (StepRel m a t) := by
  have heq := CtxRel.eq h.1
  have hlen : CtxLen m (realCtx c) := h.2.2.2.ctxLen
  apply rel_of_specs (real_context_seal_spec inst hL m D c h.2.2.1 hseal hlen aad pt hD hpt)
    (ref_context_s_seal_spec m a h.2.1 t (by rw [← heq]; exact hlen) raad rpt
      (by rw [h2]; exact hpt))
  intro r s hr hs
  rw [h1, h2, ← heq] at hs
  rw [ctxStep_seal_eq] at hr
  have hwf := ctxStep_wf (.seal aad.val pt.val) h.2.2.2
  rw [ctxStep_seal_eq] at hwf
  exact stepRel_of _ h hwf r s hr hs

/-- One `Context::open` refines one `ContextR_Open`.

Premises:
* Provider: `inst` satisfies `LengthsStd`, and `OpenIsShared` for the AEAD of `c`, `m` and
  the domain `D`.
* Contexts: `SimInv m a c t`.
* Inputs: both sides get the same `aad` and `ct`.
* Lengths: `D |aad| (|ct| - 16)`.

Conclusion: both sides return, and their results satisfy `StepRel m a t`: the same plaintext
and new contexts that satisfy `SimInv`, or an error on both sides and a real context that
still satisfies `SimInv` with `t`. -/
theorem context_open_refines {C P E1 E2 : Type} (inst : Real.hpke_rs_crypto.HpkeCrypto C P E1 E2)
    (hL : LengthsStd inst) (m : Shared.Aead) (D : AeadDomain) (a : Ref.hpke_aead.AEAD)
    (c : Real.Context C P E1 E2)
    (t : Ref.hacspec_lib.Seq U8 × Ref.hacspec_lib.Seq U8 × U64 × Ref.hacspec_lib.Seq U8)
    (h : SimInv m a c t) (hopen : OpenIsShared inst c.hpke.aead_id m D)
    (aad ct : Slice U8) (raad rct : Ref.hacspec_lib.Seq U8)
    (h1 : raad.b.val = aad.val) (h2 : rct.b.val = ct.val)
    (hD : D aad.val.length (ct.val.length - 16)) :
    rel (Real.Context.open inst c aad ct) (Ref.ContextR_Open a t raad rct) (StepRel m a t) := by
  have heq := CtxRel.eq h.1
  have hlen : CtxLen m (realCtx c) := h.2.2.2.ctxLen
  apply rel_of_specs (real_context_open_spec inst hL m D c h.2.2.1 hopen hlen aad ct hD)
    (ref_context_r_open_spec m a h.2.1 t (by rw [← heq]; exact hlen) raad rct)
  intro r s hr hs
  rw [h1, h2, ← heq] at hs
  rw [ctxStep_open_eq] at hr
  have hwf := ctxStep_wf (.open_ aad.val ct.val) h.2.2.2
  rw [ctxStep_open_eq] at hwf
  exact stepRel_of _ h hwf r s hr hs

/-! ### Runs: unary halves -/

/-- One real call agrees with one `ctxStep`. -/
theorem real_step_spec {C P E1 E2 : Type} (inst : Real.hpke_rs_crypto.HpkeCrypto C P E1 E2)
    (hL : LengthsStd inst) (m : Shared.Aead) (D : AeadDomain) (c : Real.Context C P E1 E2)
    (hma : realAead c.hpke.aead_id = .seal m) (hseal : SealIsShared inst c.hpke.aead_id m D)
    (hopen : OpenIsShared inst c.hpke.aead_id m D) (hlen : CtxLen m (realCtx c))
    (op : RealOp) (hop : OpOk D op.spec) :
    realStep inst c op ⦃ r =>
      Agrees r.1 (ctxStep m (realCtx c) op.spec).1 (fun v p => v.val = p) ∧
      realCtx r.2 = (ctxStep m (realCtx c) op.spec).2 ∧ r.2.hpke = c.hpke ⦄ := by
  rcases op with ⟨aad, pt⟩ | ⟨aad, ct⟩
  · exact real_context_seal_spec inst hL m D c hma hseal hlen aad pt hop.1 hop.2
  · exact real_context_open_spec inst hL m D c hma hopen hlen aad ct hop

/-- One reference call agrees with one `ctxStep`. -/
theorem ref_step_spec (m : Shared.Aead) (a : Ref.hpke_aead.AEAD) (ha : refAead a = .seal m)
    (t : Ref.hacspec_lib.Seq U8 × Ref.hacspec_lib.Seq U8 × U64 × Ref.hacspec_lib.Seq U8)
    (hlen : CtxLen m (refCtx t)) (op : RefOp) (hop : OpOk (fun _ _ => True) op.spec) :
    refStep a t op ⦃ s =>
      Agrees s.1 (ctxStep m (refCtx t) op.spec).1 (fun q p => q.b.val = p) ∧
      refCtx s.2 = (ctxStep m (refCtx t) op.spec).2 ⦄ := by
  rcases op with ⟨aad, pt⟩ | ⟨aad, ct⟩
  · simp only [refStep]
    apply spec_bind (ref_context_s_seal_spec m a ha t hlen aad pt hop.2); intro s hs
    simp only [RefOp.spec, ctxStep_seal_eq]
    generalize ctxSeal m (refCtx t) aad.b.val pt.b.val = o at hs ⊢
    rcases o with _ | ⟨v, x'⟩
    · obtain ⟨e, rfl⟩ := hs; simp [Agrees]
    · obtain ⟨⟨q1, q2⟩, rfl, hq1, hq2⟩ := hs; simp [Agrees, hq1, hq2]
  · simp only [refStep]
    apply spec_bind (ref_context_r_open_spec m a ha t hlen aad ct); intro s hs
    simp only [RefOp.spec, ctxStep_open_eq]
    generalize ctxOpen m (refCtx t) aad.b.val ct.b.val = o at hs ⊢
    rcases o with _ | ⟨v, x'⟩
    · obtain ⟨e, rfl⟩ := hs; simp [Agrees]
    · obtain ⟨⟨q1, q2⟩, rfl, hq1, hq2⟩ := hs; simp [Agrees, hq1, hq2]

/-- The real run agrees with `ctxRun`.

Premises:
* AEAD: `realAead c.hpke.aead_id = .seal m`.
* Provider: `inst` satisfies `LengthsStd`, `SealIsShared` and `OpenIsShared` for that AEAD,
  `m` and the domain `D`.
* Context: `CtxLen m (realCtx c)`.
* Lengths: every call satisfies `OpOk D`.

Conclusion: `realRun` returns one result per call. Each result agrees with the output of
`ctxRun`, the last context is the last spec context, and the `hpke` field is the one of `c`. -/
theorem real_run_spec {C P E1 E2 : Type} (inst : Real.hpke_rs_crypto.HpkeCrypto C P E1 E2)
    (hL : LengthsStd inst) (m : Shared.Aead) (D : AeadDomain) (c : Real.Context C P E1 E2)
    (hma : realAead c.hpke.aead_id = .seal m) (hseal : SealIsShared inst c.hpke.aead_id m D)
    (hopen : OpenIsShared inst c.hpke.aead_id m D) (hlen : CtxLen m (realCtx c))
    (ops : List RealOp) (hok : ∀ op ∈ ops, OpOk D op.spec) :
    realRun inst c ops ⦃ r =>
      List.Forall₂ (fun x o => Agrees x o (fun v p => v.val = p)) r.1
        (ctxRun m (realCtx c) (ops.map RealOp.spec)).1 ∧
      realCtx r.2 = (ctxRun m (realCtx c) (ops.map RealOp.spec)).2 ∧ r.2.hpke = c.hpke ⦄ := by
  induction ops generalizing c with
  | nil => simp [realRun, ctxRun]
  | cons op ops ih =>
    simp only [realRun]
    apply spec_bind (real_step_spec inst hL m D c hma hseal hopen hlen op (hok op (by simp)))
    rintro ⟨r1, c1⟩ ⟨hr1, hc1, hh1⟩
    apply spec_bind (ih c1 (by rw [hh1]; exact hma) (by rw [hh1]; exact hseal)
      (by rw [hh1]; exact hopen) (by rw [hc1]; exact ctxStep_ctxLen _ hlen)
      (fun o ho => hok o (by simp [ho])))
    rintro ⟨rs, c2⟩ ⟨hrs, hc2, hh2⟩
    simp only [spec_ok, List.map_cons, ctxRun]
    rw [← hc1]
    exact ⟨.cons hr1 hrs, hc2, hh2.trans hh1⟩

/-- The reference run agrees with `ctxRun`.

Premises:
* AEAD: `refAead a = .seal m`.
* Context: `CtxLen m (refCtx t)`.
* Lengths: every seal has `|pt| + 16 ≤ Usize.max`.

Conclusion: `refRun` returns one result per call. Each result agrees with the output of
`ctxRun`, and the last context is the last spec context. -/
theorem ref_run_spec (m : Shared.Aead) (a : Ref.hpke_aead.AEAD) (ha : refAead a = .seal m)
    (t : Ref.hacspec_lib.Seq U8 × Ref.hacspec_lib.Seq U8 × U64 × Ref.hacspec_lib.Seq U8)
    (hlen : CtxLen m (refCtx t)) (ops : List RefOp)
    (hok : ∀ op ∈ ops, OpOk (fun _ _ => True) op.spec) :
    refRun a t ops ⦃ s =>
      List.Forall₂ (fun y o => Agrees y o (fun q p => q.b.val = p)) s.1
        (ctxRun m (refCtx t) (ops.map RefOp.spec)).1 ∧
      refCtx s.2 = (ctxRun m (refCtx t) (ops.map RefOp.spec)).2 ⦄ := by
  induction ops generalizing t with
  | nil => simp [refRun, ctxRun]
  | cons op ops ih =>
    simp only [refRun]
    apply spec_bind (ref_step_spec m a ha t hlen op (hok op (by simp)))
    rintro ⟨r1, t1⟩ ⟨hr1, ht1⟩
    apply spec_bind (ih t1 (by rw [ht1]; exact ctxStep_ctxLen _ hlen)
      (fun o ho => hok o (by simp [ho])))
    rintro ⟨rs, t2⟩ ⟨hrs, ht2⟩
    simp only [spec_ok, List.map_cons, ctxRun]
    rw [← ht1]
    exact ⟨.cons hr1 hrs, ht2⟩

/-! ### Runs: the relational theorem -/

/-- A run of hpke-rs context calls refines the same run of hpke-spec context calls.

Premises:
* Provider: `inst` satisfies `LengthsStd`, and `SealIsShared` and `OpenIsShared` for the
  AEAD of `c`, `m` and the domain `D`.
* Contexts: `SimInv m a c t`.
* Inputs: `ops` and `rops` have the same bytes, call by call.
* Lengths: every call satisfies `OpOk D`.

Conclusion: both runs return, and their results satisfy `RunRel m a`: call by call the same
bytes or an error on both sides, and last contexts that satisfy `SimInv`. -/
theorem run_refines {C P E1 E2 : Type} (inst : Real.hpke_rs_crypto.HpkeCrypto C P E1 E2)
    (hL : LengthsStd inst) (m : Shared.Aead) (D : AeadDomain) (a : Ref.hpke_aead.AEAD)
    (c : Real.Context C P E1 E2)
    (t : Ref.hacspec_lib.Seq U8 × Ref.hacspec_lib.Seq U8 × U64 × Ref.hacspec_lib.Seq U8)
    (h : SimInv m a c t) (hseal : SealIsShared inst c.hpke.aead_id m D)
    (hopen : OpenIsShared inst c.hpke.aead_id m D)
    (ops : List RealOp) (rops : List RefOp) (hops : ops.map RealOp.spec = rops.map RefOp.spec)
    (hok : ∀ op ∈ ops, OpOk D op.spec) :
    rel (realRun inst c ops) (refRun a t rops) (RunRel m a) := by
  have heq := CtxRel.eq h.1
  have hrok : ∀ op ∈ rops, OpOk (fun _ _ => True) op.spec := by
    intro op hop
    have hm : op.spec ∈ ops.map RealOp.spec := by rw [hops]; exact List.mem_map.2 ⟨op, hop, rfl⟩
    obtain ⟨op', hop', he⟩ := List.mem_map.1 hm
    exact (he ▸ hok op' hop').true
  apply rel_of_specs (real_run_spec inst hL m D c h.2.2.1 hseal hopen h.2.2.2.ctxLen ops hok)
    (ref_run_spec m a h.2.1 t (by rw [← heq]; exact h.2.2.2.ctxLen) rops hrok)
  rintro ⟨rs, c'⟩ ⟨ss, t'⟩ ⟨hr1, hr2, hr3⟩ ⟨hs1, hs2⟩
  rw [← hops, ← heq] at hs1 hs2
  refine ⟨forall₂_outRel hr1 hs1, CtxRel.of_eq (hr2.trans hs2.symm), h.2.1,
    by rw [hr3]; exact h.2.2.1, ?_⟩
  rw [hr2]; exact ctxRun_wf _ h.2.2.2

/-! ### Setup followed by a run -/

/-- Sender setup in base mode followed by any run.

Premises:
* Suite: `self` is in base mode with DHKEM(X25519, HKDF-SHA256), HKDF-SHA256 and an AEAD
  with `realAead self.aead_id = .seal m`. The reference AEAD `a` satisfies
  `AeadRel a self.aead_id`.
* Provider: `inst` satisfies `ProviderSpec` for that AEAD, `m` and the domain `D`. Its
  generator yields the 32 bytes `rand` from `self.prng`.
* Inputs: both sides get the same `pkR` and `info`, and no PSK, no PSK id and no sender key
  (`none`). The reference randomness is `rand`.
* Lengths: `|pkR| = 32`, `200 + |info| ≤ Usize.max` and `|info| ≤ maxInfoLen`.

Conclusion: hpke-rs `setup_sender` and hpke-spec `SetupBaseS` both return. Both return an
error, or both return `Ok` with the same `enc` and contexts `c` and `t` from which every run
agrees (`RunsAgree`). -/
theorem setup_sender_run_refines {C P E1 E2 : Type}
    (inst : Real.hpke_rs_crypto.HpkeCrypto C P E1 E2)
    (self : Real.Hpke C P E1 E2) (hm : self.mode = .Base) (hkem : self.kem_id = .DhKem25519)
    (hkdf : self.kdf_id = .HkdfSha256) (m : Shared.Aead) (hma : realAead self.aead_id = .seal m)
    (D : AeadDomain) (hP : ProviderSpec inst self.aead_id m D)
    (rand : List U8) (hR : RngYields inst self.prng rand)
    (a : Ref.hpke_aead.AEAD) (ha : AeadRel a self.aead_id)
    (pkR : Real.HpkePublicKey) (info : Slice U8) (rpkR rinfo rrand : Ref.hacspec_lib.Seq U8)
    (h1 : rpkR.b.val = pkR.value.val) (h2 : rinfo.b.val = info.val) (h3 : rrand.b.val = rand)
    (hpkR : pkR.value.val.length = 32)
    (hinfo : 200 + info.val.length ≤ Usize.max) (hinfo' : info.val.length ≤ maxInfoLen) :
    rel (Real.Hpke.setup_sender inst self pkR info none none none)
      (Ref.SetupBaseS (.mode_base, .DHKEM_X25519_HKDF_SHA256, .HKDF_SHA256, a) rpkR rinfo rrand)
      (fun r s => ((∃ e, r.1 = .Err e) ∧ ∃ e, s = .Err e) ∨
        ∃ enc c renc t, r.1 = .Ok (enc, c) ∧ s = .Ok (renc, t) ∧ enc.val = renc.b.val ∧
          RunsAgree inst m a D c t) := by
  have hrpk : rpkR.b.val.length = 32 := by rw [h1, hpkR]
  have hrand : 19 + rrand.b.val.length ≤ Usize.max := by rw [h3, hR.1]; scalar_tac
  have ha' : refAead a = .seal m := by rw [← ha.realAead, hma]
  apply rel_of_specs
    (real_setup_sender_spec inst self hm hkem hkdf hP.toSetupSpec rand hR pkR info hpkR hinfo
      hinfo')
    (ref_setup_base_s_spec a rpkR rinfo rrand hrpk hrand (by rw [h2]; exact hinfo))
  intro r s hr hs
  have hk : (⟨rpkR.b.val, hrpk⟩ : Shared.B32) = ⟨pkR.value.val, hpkR⟩ := Subtype.ext h1
  rw [hk, h2, h3, ← ha.realAead] at hs
  rcases ho : setupBaseS (realAead self.aead_id) ⟨pkR.value.val, hpkR⟩ info.val rand with
    _ | ⟨venc, x⟩
  · rw [ho] at hr hs
    exact Or.inl ⟨hr, hs⟩
  · rw [ho] at hr hs
    obtain ⟨⟨enc, c⟩, hx, hx1, hx2, -, -, -, hxa⟩ := hr
    obtain ⟨⟨renc, t⟩, hy, hy1, hy2⟩ := hs
    have hwf := (setupBaseS_wf ho).1
    rw [hma] at hwf
    have hsim : SimInv m a c t :=
      ⟨CtxRel.of_eq (hx2.trans hy2.symm), ha', by rw [hxa]; exact hma, by rw [hx2]; exact hwf⟩
    refine Or.inr ⟨enc, c, renc, t, hx, hy, hx1.trans hy1.symm, ?_⟩
    intro ops rops hops hok
    exact run_refines inst hP.lengths m D a c t hsim (by rw [hxa]; exact hP.aeadSeal)
      (by rw [hxa]; exact hP.aeadOpen) ops rops hops hok

/-- Receiver setup in base mode followed by any run.

Premises:
* Suite: `self` is in base mode with DHKEM(X25519, HKDF-SHA256), HKDF-SHA256 and an AEAD
  with `realAead self.aead_id = .seal m`. The reference AEAD `a` satisfies
  `AeadRel a self.aead_id`.
* Provider: `inst` satisfies `ProviderSpec` for that AEAD, `m` and the domain `D`.
* Inputs: both sides get the same `enc`, `skR` and `info`, and no PSK, no PSK id and no
  sender key (`none`).
* Lengths: `|enc| = 32`, `|skR| = 32`, `200 + |info| ≤ Usize.max` and `|info| ≤ maxInfoLen`.

Conclusion: hpke-rs `setup_receiver` and hpke-spec `SetupBaseR` both return. Both return an
error, or both return `Ok` with contexts `c` and `t` from which every run agrees
(`RunsAgree`). -/
theorem setup_receiver_run_refines {C P E1 E2 : Type}
    (inst : Real.hpke_rs_crypto.HpkeCrypto C P E1 E2)
    (self : Real.Hpke C P E1 E2) (hm : self.mode = .Base) (hkem : self.kem_id = .DhKem25519)
    (hkdf : self.kdf_id = .HkdfSha256) (m : Shared.Aead) (hma : realAead self.aead_id = .seal m)
    (D : AeadDomain) (hP : ProviderSpec inst self.aead_id m D)
    (a : Ref.hpke_aead.AEAD) (ha : AeadRel a self.aead_id)
    (enc : Slice U8) (skR : Real.HpkePrivateKey) (info : Slice U8)
    (renc rskR rinfo : Ref.hacspec_lib.Seq U8)
    (h1 : renc.b.val = enc.val) (h2 : rskR.b.val = skR.value.val) (h3 : rinfo.b.val = info.val)
    (henc : enc.val.length = 32) (hsk : skR.value.val.length = 32)
    (hinfo : 200 + info.val.length ≤ Usize.max) (hinfo' : info.val.length ≤ maxInfoLen) :
    rel (Real.Hpke.setup_receiver inst self enc skR info none none none)
      (Ref.SetupBaseR (.mode_base, .DHKEM_X25519_HKDF_SHA256, .HKDF_SHA256, a) renc rskR rinfo)
      (fun r s => ((∃ e, r = .Err e) ∧ ∃ e, s = .Err e) ∨
        ∃ c t, r = .Ok c ∧ s = .Ok t ∧ RunsAgree inst m a D c t) := by
  have hrenc : renc.b.val.length = 32 := by rw [h1, henc]
  have hrsk : rskR.b.val.length = 32 := by rw [h2, hsk]
  have ha' : refAead a = .seal m := by rw [← ha.realAead, hma]
  apply rel_of_specs
    (real_setup_receiver_spec inst self hm hkem hkdf hP.toSetupSpec enc skR info henc hsk hinfo
      hinfo')
    (ref_setup_base_r_spec a renc rskR rinfo hrenc hrsk (by rw [h3]; exact hinfo))
  intro r s hr hs
  have he : (⟨renc.b.val, hrenc⟩ : Shared.B32) = ⟨enc.val, henc⟩ := Subtype.ext h1
  have hk : (⟨rskR.b.val, hrsk⟩ : Shared.B32) = ⟨skR.value.val, hsk⟩ := Subtype.ext h2
  rw [he, hk, h3, ← ha.realAead] at hs
  rcases ho : setupBaseR (realAead self.aead_id) ⟨enc.val, henc⟩ ⟨skR.value.val, hsk⟩ info.val
    with _ | x
  · rw [ho] at hr hs
    exact Or.inl ⟨hr, hs⟩
  · rw [ho] at hr hs
    obtain ⟨c, hx, hx1, -, -, -, hxa⟩ := hr
    obtain ⟨t, hy, hy1⟩ := hs
    have hwf := (setupBaseR_wf ho).1
    rw [hma] at hwf
    have hsim : SimInv m a c t :=
      ⟨CtxRel.of_eq (hx1.trans hy1.symm), ha', by rw [hxa]; exact hma, by rw [hx1]; exact hwf⟩
    refine Or.inr ⟨c, t, hx, hy, ?_⟩
    intro ops rops hops hok
    exact run_refines inst hP.lengths m D a c t hsim (by rw [hxa]; exact hP.aeadSeal)
      (by rw [hxa]; exact hP.aeadOpen) ops rops hops hok

end Sim
