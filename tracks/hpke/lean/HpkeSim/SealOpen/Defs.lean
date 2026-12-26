/-
Copyright (c) 2026 Beneficial AI Foundation. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Beneficial AI Foundation
-/

module

public import HpkeSim.Setup.Defs

/-!
# Seal and open: definitions

Definitions that the statements of the seal and open halves use: the output relations of
single-shot seal and open. This module proves nothing, so a `lake comparator` challenge
can import it.
-/

@[expose] public section
open Aeneas Aeneas.Std Result WP

namespace Sim

/-- The output relation of single-shot seal: both sides return `Ok` with the same `enc` and
the same ciphertext, or both sides return an error. -/
def SealRel (r : core.result.Result (alloc.vec.Vec U8 × alloc.vec.Vec U8) Real.HpkeError)
    (s : core.result.Result Ref.HPKECiphertext Ref.hpke_errors.HpkeError) : Prop :=
  (∃ a b, r = .Ok a ∧ s = .Ok b ∧ a.1.val = b.1.b.val ∧ a.2.val = b.2.b.val) ∨
  ((∃ e, r = .Err e) ∧ ∃ e, s = .Err e)

/-- The output relation of single-shot open: both sides return `Ok` with the same
plaintext, or both sides return an error. -/
def OpenRel (r : core.result.Result (alloc.vec.Vec U8) Real.HpkeError)
    (s : core.result.Result (Ref.hacspec_lib.Seq U8) Ref.hpke_errors.HpkeError) : Prop :=
  (∃ a b, r = .Ok a ∧ s = .Ok b ∧ a.val = b.b.val) ∨ ((∃ e, r = .Err e) ∧ ∃ e, s = .Err e)

end Sim
