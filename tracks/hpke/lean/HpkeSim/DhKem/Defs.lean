/-
Copyright (c) 2026 Beneficial AI Foundation. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Beneficial AI Foundation
-/

module

public import HpkeSim.KeySchedule.SpecDefs
public import HpkeSim.Provider

/-!
# DHKEM: definitions

Definitions that the statements of the DHKEM halves use: the agreement of a program result
with a spec value, and the output relations of encapsulation and decapsulation. This
module proves nothing, so a `lake comparator` challenge can import it.
-/

@[expose] public section
open Aeneas Aeneas.Std Result WP

namespace Sim

/-- The program result `r` agrees with the spec value `o`. If `o` is `some v`, then `r` is
`Ok a` and `same a v`. If `o` is `none`, then `r` is an error. -/
def Agrees {α β E : Type} (r : core.result.Result α E) (o : Option β) (same : α → β → Prop) :
    Prop :=
  match o with
  | some v => ∃ a, r = .Ok a ∧ same a v
  | none => ∃ e, r = .Err e

/-- The output relation of encapsulation: both sides return `Ok` with the same shared
secret and the same `enc`, or both sides return an error. -/
def EncapRel (r : core.result.Result (alloc.vec.Vec U8 × alloc.vec.Vec U8)
      Real.hpke_rs_crypto.error.Error)
    (s : core.result.Result (Ref.hacspec_lib.Seq U8 × Ref.hacspec_lib.Seq U8)
      Ref.hpke_errors.HpkeError) : Prop :=
  (∃ a b, r = .Ok a ∧ s = .Ok b ∧ a.1.val = b.1.b.val ∧ a.2.val = b.2.b.val) ∨
  ((∃ e, r = .Err e) ∧ ∃ e, s = .Err e)

/-- The output relation of decapsulation: both sides return `Ok` with the same shared
secret, or both sides return an error. -/
def DecapRel (r : core.result.Result (alloc.vec.Vec U8) Real.hpke_rs_crypto.error.Error)
    (s : core.result.Result (Ref.hacspec_lib.Seq U8) Ref.hpke_errors.HpkeError) : Prop :=
  (∃ a b, r = .Ok a ∧ s = .Ok b ∧ a.val = b.b.val) ∨ ((∃ e, r = .Err e) ∧ ∃ e, s = .Err e)

end Sim
