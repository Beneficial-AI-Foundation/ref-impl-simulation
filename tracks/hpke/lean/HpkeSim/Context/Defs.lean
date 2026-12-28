/-
Copyright (c) 2026 Beneficial AI Foundation. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Beneficial AI Foundation
-/

module

public import HpkeSim.Rel
public import HpkeSim.SealOpen.Defs

/-!
# Multi-shot contexts: definitions

This module defines the simulation invariant `SimInv`, the step relation `StepRel` and the
calls of a run. It also defines the runs `realRun` and `refRun`, and the run relations `OutRel`,
`RunRel` and `RunsAgree`. It contains definitions only.
-/

@[expose] public section
open Aeneas Aeneas.Std Result WP

namespace Sim
open Sim.RefPure

/-- `SimInv m a c t` holds if three conditions hold. The real context `c` and the reference
context `t` satisfy `CtxRel c t`. The reference AEAD `a` and the AEAD of `c` both map to the
AEAD `m`. The spec context `realCtx c` is well formed for the suite with X25519 and `m`. -/
def SimInv {C P E1 E2 : Type} (m : Shared.Aead) (a : Ref.hpke_aead.AEAD)
    (c : Real.Context C P E1 E2)
    (t : Ref.hacspec_lib.Seq U8 × Ref.hacspec_lib.Seq U8 × U64 × Ref.hacspec_lib.Seq U8) : Prop :=
  CtxRel c t ∧ refAead a = .seal m ∧ realAead c.hpke.aead_id = .seal m ∧
    (realCtx c).Wf ⟨.x25519, .seal m⟩

/-- `StepRel m a t r s` holds if the real result `r` and the reference result `s` of one call
from the reference context `t` match. In the first case, both return `Ok` with the same bytes,
and the new contexts satisfy `SimInv m a`. In the second case, both return an error, and the
new real context and `t` satisfy `SimInv m a`. The reference returns no context on error. -/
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

/-- The calls `ops` on the real context `c`, one after the other. If no call panics or
diverges, it returns the result of each call and the last context. Such a real call returns a
new context, also when its result is an HPKE error. -/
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

/-- The calls `ops` on the reference context `t`, one after the other. If no call panics or
diverges, it returns the result of each call and the last context. -/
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

/-- `OutRel x y` holds if the real result `x` and the reference result `y` are both `Ok` with
the same bytes, or both errors. -/
def OutRel (x : core.result.Result (alloc.vec.Vec U8) Real.HpkeError)
    (y : core.result.Result (Ref.hacspec_lib.Seq U8) Ref.hpke_errors.HpkeError) : Prop :=
  (∃ v w, x = .Ok v ∧ y = .Ok w ∧ v.val = w.b.val) ∨ ((∃ e, x = .Err e) ∧ ∃ e, y = .Err e)

/-- `RunRel m a r s` holds if two conditions hold. The outputs of the real run `r` and the
reference run `s` satisfy `OutRel` call by call. Their last contexts satisfy `SimInv m a`. -/
def RunRel {C P E1 E2 : Type} (m : Shared.Aead) (a : Ref.hpke_aead.AEAD)
    (r : List (core.result.Result (alloc.vec.Vec U8) Real.HpkeError) × Real.Context C P E1 E2)
    (s : List (core.result.Result (Ref.hacspec_lib.Seq U8) Ref.hpke_errors.HpkeError) ×
      (Ref.hacspec_lib.Seq U8 × Ref.hacspec_lib.Seq U8 × U64 × Ref.hacspec_lib.Seq U8)) : Prop :=
  List.Forall₂ OutRel r.1 s.1 ∧ SimInv m a r.2 s.2

/-- `RunsAgree inst m a D c t` holds if every run from `c` and `t` agrees. Let `ops` and
`rops` be lists of calls with the same kinds and bytes, and let every call satisfy `OpOk D`.
Then `realRun inst c ops` and `refRun a t rops` both return, and their results satisfy
`RunRel m a`. -/
def RunsAgree {C P E1 E2 : Type} (inst : Real.hpke_rs_crypto.HpkeCrypto C P E1 E2)
    (m : Shared.Aead) (a : Ref.hpke_aead.AEAD) (D : AeadDomain) (c : Real.Context C P E1 E2)
    (t : Ref.hacspec_lib.Seq U8 × Ref.hacspec_lib.Seq U8 × U64 × Ref.hacspec_lib.Seq U8) : Prop :=
  ∀ (ops : List RealOp) (rops : List RefOp), ops.map RealOp.spec = rops.map RefOp.spec →
    (∀ op ∈ ops, OpOk D op.spec) → rel (realRun inst c ops) (refRun a t rops) (RunRel m a)

end Sim
