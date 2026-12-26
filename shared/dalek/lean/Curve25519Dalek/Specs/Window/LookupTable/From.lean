/-
Copyright 2026 The Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alessandro D'Angelo
-/
import Curve25519Dalek.Funs
import Curve25519Dalek.Math.Basic
import Curve25519Dalek.Math.Edwards.Representation
import Curve25519Dalek.Math.Edwards.Curve
import Curve25519Dalek.Specs.Edwards.EdwardsPoint.AsProjectiveNiels
import Curve25519Dalek.Specs.Backend.Serial.CurveModels.CompletedPoint.Add
import Curve25519Dalek.Specs.Backend.Serial.CurveModels.CompletedPoint.AsExtended
import Curve25519Dalek.Specs.Window.Basic

/-!
# `LookupTable<ProjectiveNielsPoint>::from`

`from P` builds the table `[P, 2P, ..., 8P]` of projective Niels points. It sets entry `0` to
`P` and, for `j = 0, ..., 6`, sets entry `j + 1` to `P + points[j]`.

Source: "curve25519-dalek/src/window.rs"

Port note (ref-impl-simulation, Aeneas d119a474): the points are in `DalekSim.Edwards.Point dEd`.
`next_spec` and the `Inhabited` instance of `ProjectiveNielsPoint` come from `Window/Basic.lean`,
which `Select.lean` also imports. The local `Inhabited` instance of `ProjectiveNielsPoint` moves
there, and the instances for `Array U64 5` and `FieldElement51` are dropped. Array
lengths come from `Array.property`, because an array is no longer a pair. `bind_tc_ok` becomes
`Std.bind_ok`. The empty-range case closes with `spec_ok`, because `simp` does not reduce the
`let` of the pair on this pin.

On Aeneas ab0f217, `agrind` no longer closes the final goal of `from_spec`, so the proof
gives it from the postcondition of `from_loop`.
-/

open Aeneas Aeneas.Std Result Aeneas.Std.WP
open Edwards curve25519_dalek.backend.serial.curve_models curve25519_dalek.edwards
namespace curve25519_dalek
namespace window.LookupTableProjectiveNielsPoint.Insts.CoreConvertFromSharedAEdwardsPoint

/-- For `j < 8`, `Array.update arr j v` sets entry `j` to `v` and keeps every other entry. -/
@[step]
private lemma Array_PNP_8_update_spec (arr : Array ProjectiveNielsPoint 8#usize) (j : Usize)
    (v : ProjectiveNielsPoint) (hj : j.val < 8) :
    Array.update arr j v ⦃ arr' =>
      (∀ (k : ℕ), k ≠ j.val → arr'[k]! = arr[k]!) ∧
      arr'[j.val]! = v ⦄ := by
  have hbound : j.val < arr.length := by scalar_tac
  apply spec_mono (Array.update_spec arr j v hbound)
  intro arr' harr'
  subst harr'
  constructor
  · intro k hk
    simp only [Array.getElem!_Nat_eq, Array.set_val_eq]
    simp [hk]
  · simp only [Array.getElem!_Nat_eq, Array.set_val_eq]
    rw [List.getElem!_eq_getElem?_getD, List.getElem?_set_self (by simpa using hbound)]; rfl

/-- Loop of `from`: for a valid `P`, `iter.start ≤ 7` and `iter.end = 7`, if every entry
`k ≤ iter.start` of `points` is valid and represents `(k + 1) • P`, then every entry of the
result is valid and entry `k` represents `(k + 1) • P`. -/
@[step]
theorem from_loop_spec
    (P : EdwardsPoint) (hP : P.IsValid)
    (iter : core.ops.range.Range Usize)
    (points : Array ProjectiveNielsPoint 8#usize)
    (h_start : iter.start.val ≤ 7) (h_end : iter.«end».val = 7)
    (h_prefix_valid : ∀ (k : Fin 8), k.val < iter.start.val + 1 → points.val[k].IsValid)
    (h_prefix_point : ∀ (k : Fin 8), k.val < iter.start.val + 1 →
        points.val[k].toPoint = (k.val + 1) • P.toPoint) :
    from_loop iter P points ⦃ (result : Array ProjectiveNielsPoint 8#usize) =>
      (∀ (k : Fin 8), result.val[k].IsValid) ∧
      (∀ (k : Fin 8), result.val[k].toPoint = (k.val + 1) • P.toPoint) ⦄ := by
  unfold from_loop
  obtain ⟨o, iter1, h_next, h_none_branch, h_some_branch⟩ :=
    scalar.Scalar.Insts.SubtleConditionallySelectable.next_spec iter
  rw [h_next, Std.bind_ok]
  match o with
  | none =>
    -- Base case: iter.start.val ≥ iter.end.val = 7, combined with h_start ≤ 7 gives = 7
    have hge : ¬ iter.start.val < iter.end.val := by
      intro hlt
      exact absurd (h_some_branch hlt).1 (by simp)
    have hstart7 : iter.start.val = 7 := by omega
    refine (spec_ok points).mpr ⟨?_, ?_⟩
    · intro k
      apply h_prefix_valid k
      have := k.isLt; omega
    · intro k
      apply h_prefix_point k
      have := k.isLt; omega
  | some j =>
    have hlt : iter.start.val < iter.end.val := by
      by_contra hge
      exact absurd (h_none_branch hge).1 (by simp)
    obtain ⟨hj_eq_some, hiter1_start, hiter1_end⟩ := h_some_branch hlt
    have hj_val : j.val = iter.start.val := by
      have h : some j = some iter.start := hj_eq_some
      exact congrArg UScalar.val (Option.some.inj h)
    have hj_lt7 : j.val < 7 := by omega
    have hj_lt8 : j.val < 8 := by omega
    simp only [step_simps]
    let* ⟨ pnp, pnp_post ⟩ ← Array.index_usize_spec
    -- Bridge once: Aeneas' `Array.index_usize_spec` exposes `[k]!`, our invariant uses
    -- `[⟨k, hk⟩]`.
    have hlen : j.val < (↑points : List ProjectiveNielsPoint).length := by
      have := Array.property points; simp_all
    have hpnp_bridge : (↑points : List ProjectiveNielsPoint)[j.val]! =
        (↑points : List ProjectiveNielsPoint)[(⟨j.val, hj_lt8⟩ : Fin 8)] := by
      rw [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem hlen, Option.getD_some]
      agrind only [= Fin.getElem_fin]
    have hjFin : (⟨j.val, hj_lt8⟩ : Fin 8).val < iter.start.val + 1 := by
      change j.val < _; omega
    -- pnp.IsValid and pnp.toPoint = (j+1)•P from the prefix invariant.
    have hpnp_valid : pnp.IsValid := by
      rw [pnp_post]
      exact h_prefix_valid ⟨j.val, hj_lt8⟩ hjFin
    have hpnp_point : pnp.toPoint = (j.val + 1) • P.toPoint := by
      rw [pnp_post]
      exact h_prefix_point ⟨j.val, hj_lt8⟩ hjFin
    let* ⟨ cp, cp_post1, cp_post2 ⟩ ←
      Shared0EdwardsPoint.Insts.CoreOpsArithAddSharedAProjectiveNielsPointCompletedPoint.add_spec
    let* ⟨ ep, ep_post1, ep_post2, ep_post3, ep_post4, ep_post5, ep_post6, ep_post7, ep_post8,
      ep_post9, ep_post10 ⟩ ← CompletedPoint.as_extended_spec
    let* ⟨ pnp1, pnp1_post1, pnp1_post2, pnp1_post3, pnp1_post4, pnp1_post5, pnp1_post6,
      pnp1_post7 ⟩ ← EdwardsPoint.as_projective_niels_spec
    let* ⟨ i, i_post ⟩ ← Usize.add_spec
    let* ⟨ a, a_post1, a_post2 ⟩ ← Array_PNP_8_update_spec
    -- Normalize Aeneas Array `[·]!` to List `[·]!` so the Fin-indexed invariant bridges cleanly.
    simp only [Array.getElem!_Nat_eq] at a_post1 a_post2
    -- General bridge: Fin-index on a PNP array of length 8 equals List getElem!.
    have ha_bridge : ∀ (arr : Array ProjectiveNielsPoint 8#usize) (k : Fin 8),
        (↑arr : List ProjectiveNielsPoint)[k] = (↑arr : List ProjectiveNielsPoint)[k.val]! := by
      intro arr k
      have hkl : k.val < (↑arr : List ProjectiveNielsPoint).length := by
        have := Array.property arr; simp_all
      rw [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem hkl, Option.getD_some]
      agrind only [= Fin.getElem_fin]
    have hiter1_start_val : iter1.start.val = j.val + 1 := by rw [hiter1_start, hj_val]
    -- Preconditions for the recursive call.
    have h_start' : iter1.start.val ≤ 7 := by rw [hiter1_start_val]; omega
    have h_end' : iter1.«end».val = 7 := by rw [hiter1_end]; exact h_end
    have h_prefix_valid' : ∀ (k : Fin 8), k.val < iter1.start.val + 1 →
        (↑a : List ProjectiveNielsPoint)[k].IsValid := by
      intro k hk
      rw [hiter1_start_val] at hk
      rw [ha_bridge a k]
      by_cases hkeq : k.val = i.val
      · rw [hkeq, a_post2]
        exact pnp1_post6
      · rw [a_post1 k.val hkeq, ← ha_bridge points k]
        apply h_prefix_valid k
        omega
    have h_prefix_point' : ∀ (k : Fin 8), k.val < iter1.start.val + 1 →
        (↑a : List ProjectiveNielsPoint)[k].toPoint = (k.val + 1) • P.toPoint := by
      intro k hk
      rw [hiter1_start_val] at hk
      rw [ha_bridge a k]
      by_cases hkeq : k.val = i.val
      · -- k = i = j+1: pnp1.toPoint = ep.toPoint = cp.toPoint
        --             = P.toPoint + pnp.toPoint = P.toPoint + (j+1)•P = (j+2)•P = (k+1)•P
        rw [hkeq, a_post2, ← pnp1_post7, ep_post10, cp_post2, hpnp_point, i_post]
        rw [show (↑j + 1 + 1 : ℕ) • P.toPoint = (↑j + 1) • P.toPoint + P.toPoint
            from succ_nsmul _ _]
        rw [add_comm]
      · rw [a_post1 k.val hkeq, ← ha_bridge points k]
        apply h_prefix_point k
        omega
    apply spec_mono (from_loop_spec P hP iter1 a h_start' h_end' h_prefix_valid' h_prefix_point')
    intro result hresult
    exact hresult
  termination_by iter.«end».val - iter.start.val
  decreasing_by
    rw [hiter1_start, hiter1_end]
    grind

/-- For a valid `P`, `from P` returns the valid table `[P, 2P, ..., 8P]`. -/
@[step]
theorem from_spec (P : EdwardsPoint) (hP : P.IsValid) :
    «from» P ⦃ (result : window.LookupTable ProjectiveNielsPoint) =>
      (∀ (k : Fin 8), result.val[k].IsValid) ∧
      (∀ (k : Fin 8), result.val[k].toPoint = (k.val + 1) • P.toPoint) ⦄ := by
  unfold «from»
  simp only [step_simps]
  let* ⟨ pnp, pnp_post1, pnp_post2, pnp_post3, pnp_post4, pnp_post5, pnp_post6, pnp_post7 ⟩ ←
    EdwardsPoint.as_projective_niels_spec
  let* ⟨ points1, points1_post1, points1_post2 ⟩ ← from_loop_spec
  · -- h_prefix_valid: for k.val < 1 (i.e. k = ⟨0, _⟩), (Array.repeat 8 pnp).val[k] = pnp.
    intro k hk
    have hk0 : k.val = 0 := by simp at hk; omega
    have hkeq : k = ⟨0, by decide⟩ := Fin.ext hk0
    subst hkeq
    simp only [Array.repeat_val]
    exact pnp_post6
  · -- h_prefix_point: same access, plus pnp.toPoint = P.toPoint = 1 • P.toPoint.
    intro k hk
    have hk0 : k.val = 0 := by simp at hk; omega
    have hkeq : k = ⟨0, by decide⟩ := Fin.ext hk0
    subst hkeq
    simp only [Array.repeat_val]
    rw [pnp_post7]
    simp
  exact ⟨points1_post1, points1_post2⟩

end window.LookupTableProjectiveNielsPoint.Insts.CoreConvertFromSharedAEdwardsPoint
end curve25519_dalek
