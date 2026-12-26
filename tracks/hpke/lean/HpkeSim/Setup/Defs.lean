/-
Copyright (c) 2026 Beneficial AI Foundation. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Beneficial AI Foundation
-/

module

public import HpkeSim.DhKem.Defs

/-!
# Setup: definitions

Definitions that the statements of the setup halves use: the output relations of the
sender setup and of the receiver setup. This module proves nothing, so a `lake comparator`
challenge can import it.
-/

@[expose] public section
open Aeneas Aeneas.Std Result WP

namespace Sim

/-- The output relation of the sender setup: both sides return `Ok` with the same `enc`
and contexts that satisfy `CtxRel`, or both sides return an error. -/
def SetupSRel {C P E1 E2 : Type}
    (r : core.result.Result (alloc.vec.Vec U8 × Real.Context C P E1 E2) Real.HpkeError)
    (s : core.result.Result (Ref.hacspec_lib.Seq U8 ×
      (Ref.hacspec_lib.Seq U8 × Ref.hacspec_lib.Seq U8 × U64 × Ref.hacspec_lib.Seq U8))
      Ref.hpke_errors.HpkeError) : Prop :=
  (∃ a b, r = .Ok a ∧ s = .Ok b ∧ a.1.val = b.1.b.val ∧ CtxRel a.2 b.2) ∨
  ((∃ e, r = .Err e) ∧ ∃ e, s = .Err e)

/-- The output relation of the receiver setup: both sides return `Ok` with contexts that
satisfy `CtxRel`, or both sides return an error. -/
def SetupRRel {C P E1 E2 : Type}
    (r : core.result.Result (Real.Context C P E1 E2) Real.HpkeError)
    (s : core.result.Result
      (Ref.hacspec_lib.Seq U8 × Ref.hacspec_lib.Seq U8 × U64 × Ref.hacspec_lib.Seq U8)
      Ref.hpke_errors.HpkeError) : Prop :=
  (∃ c t, r = .Ok c ∧ s = .Ok t ∧ CtxRel c t) ∨ ((∃ e, r = .Err e) ∧ ∃ e, s = .Err e)

end Sim
