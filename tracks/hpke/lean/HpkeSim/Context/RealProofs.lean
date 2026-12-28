/-
Copyright (c) 2026 Beneficial AI Foundation. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Beneficial AI Foundation
-/

module

public import HpkeSim.SealOpen.Proofs
public import HpkeSim.Context.SpecLemmas

/-!
# Multi-shot contexts: real half

hpke-rs `Context::compute_nonce`, `Context::increment_seq`, `Context::seal` and
`Context::open` for any sequence number, against `computeNonce`, `ctxStep` and `CtxLen` of
`Sim.RefPure`. The lemmas on `increment_seq`, `seal` and `open` assume a provider with
`LengthsStd`. The lemma on `increment_seq` also assumes an AEAD other than `HpkeExport`.

1. `compute_nonce` returns `computeNonce` of the spec context, for a nonce of at least 8 bytes.
2. `increment_seq` adds 1 below `2^64 - 1`. At `2^64 - 1` it returns `MessageLimitReached`
   and keeps the context.
3. `seal` and `open` agree with one `ctxStep`: the same output, the new spec context, and the
   same `hpke` field. On every error the spec context stays as it was.

The last section derives `real_compute_nonce_zero`, `real_increment_seq_zero`,
`real_context_seal_zero` and `real_context_open_zero` from these lemmas.
-/

@[expose] public section
open Aeneas Aeneas.Std Result WP
set_option linter.unusedSimpArgs false

namespace Sim
open Sim.RefPure

/-- Let `c` be a context with a nonce of at least 8 bytes. Then `compute_nonce` returns
`computeNonce (realCtx c)`, that is `base_nonce ⊕ I2OSP(seq, Nn)`. -/
theorem real_compute_nonce {C P E1 E2 : Type} (inst : Real.hpke_rs_crypto.HpkeCrypto C P E1 E2)
    (c : Real.Context C P E1 E2) (hn : 8 ≤ c.nonce.val.length) :
    Real.Context.compute_nonce inst c ⦃ v => v.val = computeNonce (realCtx c) ⦄ := by
  unfold Real.Context.compute_nonce
  apply spec_bind (core.num.U64.to_be_bytes.step_spec _); intro sq hsq
  rw [be64_eq_i2osp] at hsq
  simp only [lift, bind_ok]
  step*
  have hsl : sq.to_slice.val = i2osp c.sequence_number.val 8 := by simp [Array.to_slice, hsq]
  have hlen : (↑sq.to_slice.len : Nat) = 8 := by simp [Slice.len, hsl]
  have hcl : (↑c.nonce.len : Nat) = c.nonce.val.length := by simp
  apply spec_bind (extend_u8 enc_seq sq.to_slice (by scalar_tac)); intro e he
  have hz : e.val = i2osp c.sequence_number.val c.nonce.val.length := by
    rw [he, enc_seq_post, hsl, i2_post, hlen, hcl]
    exact replicate_append_i2osp8 _ _ (by scalar_tac) hn
  simp only [util.xor_bytes, deref_val, hz, i2osp_length, ↓reduceIte]
  apply spec_mono (vecOfList_spec _ (by simp)); intro v hv
  rw [hv, computeNonce, xorBytes_comm]; rfl

/-- `increment_seq` for any sequence number.

Premises:
* Provider: `inst` satisfies `LengthsStd`.
* Context: `c` has an AEAD other than `HpkeExport`.

Conclusion: if `seq < 2^64 - 1`, then `increment_seq` returns `Ok ()` and the context with
sequence number `seq + 1`. Otherwise it returns `MessageLimitReached` and the context `c`. -/
theorem real_increment_seq {C P E1 E2 : Type} (inst : Real.hpke_rs_crypto.HpkeCrypto C P E1 E2)
    (hL : LengthsStd inst) (c : Real.Context C P E1 E2) (ha : c.hpke.aead_id ≠ .HpkeExport) :
    Real.Context.increment_seq inst c ⦃ r =>
      if c.sequence_number.val < 2 ^ 64 - 1 then
        r.1 = .Ok () ∧ ∃ s : U64, s.val = c.sequence_number.val + 1 ∧
          r.2 = {c with sequence_number := s}
      else r.1 = .Err .MessageLimitReached ∧ r.2 = c ⦄ := by
  unfold Real.Context.increment_seq
  have hn : inst.aead_nonce_length c.hpke.aead_id = ok 12#usize := by
    rw [hL.2.1]; cases h : c.hpke.aead_id <;> simp_all [stdNn]
  rw [hn]
  simp only [lift, bind_ok]
  step
  apply spec_bind (U128.ShiftLeft_spec 1#u128 i2 (by rw [i2_post]; decide)); rintro i3 ⟨hi3, -⟩
  step*
  have h := U64.checked_add_bv_spec c.sequence_number 1#u64
  have hb : c.sequence_number.val ≤ 2 ^ 64 - 1 := by scalar_tac
  cases hc : U64.checked_add c.sequence_number 1#u64 with
  | none =>
    rw [hc] at h
    have hm : ¬ c.sequence_number.val < 2 ^ 64 - 1 := by revert h; scalar_tac
    simp [core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, hm]
    omega
  | some z =>
    rw [hc] at h
    obtain ⟨h1, h2, -⟩ := h
    have hm : c.sequence_number.val < 2 ^ 64 - 1 := by revert h1; scalar_tac
    simp only [core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch, bind_ok,
      hm, ↓reduceIte, spec_ok]
    exact ⟨trivial, z, by simpa using h2, rfl⟩

/-- If `realAead a = .seal m`, then `stdNk a` is the `Nk` of the suite with the AEAD `m`. -/
theorem stdNk_of_realAead (a : Real.hpke_rs_crypto.types.AeadAlgorithm) (m : Shared.Aead)
    (h : realAead a = .seal m) : (stdNk a).val = Suite.Nk ⟨.x25519, .seal m⟩ := by
  cases a <;> simp only [realAead, AeadId.seal.injEq, reduceCtorEq] at h <;> subst h <;> rfl

/-- `Context::seal` for any sequence number agrees with one `ctxStep` of the spec.

Premises:
* AEAD: `realAead c.hpke.aead_id = .seal m`.
* Provider: `inst` satisfies `LengthsStd` and `SealIsShared` for that AEAD, `m` and the
  domain `D`.
* Context: `CtxLen m (realCtx c)`.
* Lengths: `D |aad| |pt|` and `|pt| + 16 ≤ Usize.max`.

Conclusion: `Context::seal` returns `Ok` with the same bytes when the step returns
`some`, and an error when it returns `none`. The spec context of the new context is the
context of the step, and the new context has the `hpke` field of `c`. -/
theorem real_context_seal_spec {C P E1 E2 : Type} (inst : Real.hpke_rs_crypto.HpkeCrypto C P E1 E2)
    (hL : LengthsStd inst) (m : Shared.Aead) (D : AeadDomain) (c : Real.Context C P E1 E2)
    (hma : realAead c.hpke.aead_id = .seal m) (hseal : SealIsShared inst c.hpke.aead_id m D)
    (hlen : CtxLen m (realCtx c)) (aad pt : Slice U8) (hD : D aad.val.length pt.val.length)
    (hpt : pt.val.length + 16 ≤ Usize.max) :
    Real.Context.seal inst c aad pt ⦃ r =>
      Agrees r.1 (ctxStep m (realCtx c) (.seal aad.val pt.val)).1 (fun v p => v.val = p) ∧
      realCtx r.2 = (ctxStep m (realCtx c) (.seal aad.val pt.val)).2 ∧ r.2.hpke = c.hpke ⦄ := by
  obtain ⟨hk, hn, hs⟩ := hlen
  rw [Suite.maxSeq_seal] at hs
  have hk' : c.key.val.length = (stdNk c.hpke.aead_id).val := by
    rw [stdNk_of_realAead _ _ hma]; exact hk
  unfold Real.Context.seal
  obtain ⟨heq, hne⟩ := real_aead_ne_export _ m hma
  rw [heq]
  simp only [bind_ok, Bool.false_eq_true, ↓reduceIte]
  apply spec_bind (real_compute_nonce inst c (by simp only [realCtx] at hn; omega)); intro v hv
  obtain ⟨r, hr, hm⟩ := hseal (alloc.vec.Vec.deref c.key) (alloc.vec.Vec.deref v) aad pt
    (by rw [deref_val]; exact hk') (by rw [deref_val, hv, computeNonce_length]; exact hn) hD hpt
  rw [hr]
  simp only [deref_val, hv] at hm
  change (match Shared.aeadSeal m (realCtx c).key (computeNonce (realCtx c)) aad.val pt.val with
    | some c => ∃ v, r = .Ok v ∧ v.val = c.val
    | none => ∃ e, r = .Err e) at hm
  cases hc : Shared.aeadSeal m (realCtx c).key (computeNonce (realCtx c)) aad.val pt.val with
  | none =>
    rw [hc] at hm; obtain ⟨e, rfl⟩ := hm
    obtain ⟨h, hh⟩ := real_from_error e
    simp [core.result.Result.Insts.CoreOpsTry.branch, Agrees, ctxStep, ctxSeal, hc,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, hh]
  | some x =>
    rw [hc] at hm; obtain ⟨w, rfl, hw⟩ := hm
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
    apply spec_bind (real_increment_seq inst hL c hne); rintro ⟨r1, c1⟩ hr1
    by_cases hlt : c.sequence_number.val < 2 ^ 64 - 1
    · simp only [hlt, ↓reduceIte] at hr1
      obtain ⟨rfl, s, hs1, rfl⟩ := hr1
      have hlt' : (realCtx c).seq < Suite.maxSeq ⟨.x25519, .seal m⟩ := by
        rw [Suite.maxSeq_seal]; exact hlt
      simp [core.result.Result.Insts.CoreOpsTry.branch, Agrees, ctxStep, ctxSeal, hc, hw, hlt']
      simp [realCtx, hs1]
    · simp only [hlt, ↓reduceIte] at hr1
      obtain ⟨rfl, hc1⟩ := hr1
      subst c1
      have hlt' : ¬ (realCtx c).seq < Suite.maxSeq ⟨.x25519, .seal m⟩ := by
        rw [Suite.maxSeq_seal]; exact hlt
      simp [core.result.Result.Insts.CoreOpsTry.branch, Agrees, ctxStep, ctxSeal, hc, hlt',
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]

/-- `Context::open` for any sequence number agrees with one `ctxStep` of the spec.

Premises:
* AEAD: `realAead c.hpke.aead_id = .seal m`.
* Provider: `inst` satisfies `LengthsStd` and `OpenIsShared` for that AEAD, `m` and the
  domain `D`.
* Context: `CtxLen m (realCtx c)`.
* Lengths: `D |aad| (|ct| - 16)`.

Conclusion: `Context::open` returns `Ok` with the same bytes when the step returns
`some`, and an error when it returns `none`. The spec context of the new context is the
context of the step, and the new context has the `hpke` field of `c`. -/
theorem real_context_open_spec {C P E1 E2 : Type} (inst : Real.hpke_rs_crypto.HpkeCrypto C P E1 E2)
    (hL : LengthsStd inst) (m : Shared.Aead) (D : AeadDomain) (c : Real.Context C P E1 E2)
    (hma : realAead c.hpke.aead_id = .seal m) (hopen : OpenIsShared inst c.hpke.aead_id m D)
    (hlen : CtxLen m (realCtx c)) (aad ct : Slice U8) (hD : D aad.val.length (ct.val.length - 16)) :
    Real.Context.open inst c aad ct ⦃ r =>
      Agrees r.1 (ctxStep m (realCtx c) (.open_ aad.val ct.val)).1 (fun v p => v.val = p) ∧
      realCtx r.2 = (ctxStep m (realCtx c) (.open_ aad.val ct.val)).2 ∧ r.2.hpke = c.hpke ⦄ := by
  obtain ⟨hk, hn, hs⟩ := hlen
  rw [Suite.maxSeq_seal] at hs
  have hk' : c.key.val.length = (stdNk c.hpke.aead_id).val := by
    rw [stdNk_of_realAead _ _ hma]; exact hk
  unfold Real.Context.open
  obtain ⟨heq, hne⟩ := real_aead_ne_export _ m hma
  rw [heq]
  simp only [bind_ok, Bool.false_eq_true, ↓reduceIte]
  apply spec_bind (real_compute_nonce inst c (by simp only [realCtx] at hn; omega)); intro v hv
  obtain ⟨r, hr, hm⟩ := hopen (alloc.vec.Vec.deref c.key) (alloc.vec.Vec.deref v) aad ct
    (by rw [deref_val]; exact hk') (by rw [deref_val, hv, computeNonce_length]; exact hn) hD
  rw [hr]
  simp only [deref_val, hv] at hm
  change (match Shared.aeadOpen m (realCtx c).key (computeNonce (realCtx c)) aad.val ct.val with
    | some c => ∃ v, r = .Ok v ∧ v.val = c.val
    | none => ∃ e, r = .Err e) at hm
  cases hc : Shared.aeadOpen m (realCtx c).key (computeNonce (realCtx c)) aad.val ct.val with
  | none =>
    rw [hc] at hm; obtain ⟨e, rfl⟩ := hm
    obtain ⟨h, hh⟩ := real_from_error e
    simp [core.result.Result.Insts.CoreOpsTry.branch, Agrees, ctxStep, ctxOpen, hc,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, hh]
  | some x =>
    rw [hc] at hm; obtain ⟨w, rfl, hw⟩ := hm
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
    apply spec_bind (real_increment_seq inst hL c hne); rintro ⟨r1, c1⟩ hr1
    by_cases hlt : c.sequence_number.val < 2 ^ 64 - 1
    · simp only [hlt, ↓reduceIte] at hr1
      obtain ⟨rfl, s, hs1, rfl⟩ := hr1
      have hlt' : (realCtx c).seq < Suite.maxSeq ⟨.x25519, .seal m⟩ := by
        rw [Suite.maxSeq_seal]; exact hlt
      simp [core.result.Result.Insts.CoreOpsTry.branch, Agrees, ctxStep, ctxOpen, hc, hw, hlt']
      simp [realCtx, hs1]
    · simp only [hlt, ↓reduceIte] at hr1
      obtain ⟨rfl, hc1⟩ := hr1
      subst c1
      have hlt' : ¬ (realCtx c).seq < Suite.maxSeq ⟨.x25519, .seal m⟩ := by
        rw [Suite.maxSeq_seal]; exact hlt
      simp [core.result.Result.Insts.CoreOpsTry.branch, Agrees, ctxStep, ctxOpen, hc, hlt',
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]

/-! ### The lemmas for sequence number 0 as corollaries

The four examples restate `real_compute_nonce_zero`, `real_increment_seq_zero`,
`real_context_seal_zero` and `real_context_open_zero`, in this order, and prove them from the
lemmas above.
-/

example {C P E1 E2 : Type} (inst : Real.hpke_rs_crypto.HpkeCrypto C P E1 E2)
    (c : Real.Context C P E1 E2) (hs : c.sequence_number.val = 0)
    (hn : 8 ≤ c.nonce.val.length) :
    Real.Context.compute_nonce inst c ⦃ v => v.val = c.nonce.val ⦄ :=
  spec_mono (real_compute_nonce inst c hn) fun v hv => by
    rw [hv, computeNonce_zero _ hs]; rfl

example {C P E1 E2 : Type} (inst : Real.hpke_rs_crypto.HpkeCrypto C P E1 E2)
    (hL : LengthsStd inst) (c : Real.Context C P E1 E2) (hs : c.sequence_number.val = 0)
    (ha : c.hpke.aead_id ≠ .HpkeExport) :
    Real.Context.increment_seq inst c ⦃ r => r.1 = .Ok () ⦄ :=
  spec_mono (real_increment_seq inst hL c ha) fun r hr => by
    rw [hs] at hr; simp at hr; exact hr.1

example {C P E1 E2 : Type} (inst : Real.hpke_rs_crypto.HpkeCrypto C P E1 E2)
    (hL : LengthsStd inst) (m : Shared.Aead) (D : AeadDomain) (c : Real.Context C P E1 E2)
    (hma : realAead c.hpke.aead_id = .seal m) (hseal : SealIsShared inst c.hpke.aead_id m D)
    (hs : c.sequence_number.val = 0) (hk : c.key.val.length = (stdNk c.hpke.aead_id).val)
    (hn : c.nonce.val.length = 12) (aad pt : Slice U8) (hD : D aad.val.length pt.val.length)
    (hpt : pt.val.length + 16 ≤ Usize.max) :
    Real.Context.seal inst c aad pt ⦃ r =>
      Agrees r.1 (Shared.aeadSeal m c.key.val c.nonce.val aad.val pt.val)
        (fun v x => v.val = x.val) ⦄ := by
  have hlen : CtxLen m (realCtx c) := by
    refine ⟨?_, hn, ?_⟩
    · rw [← stdNk_of_realAead _ _ hma]; exact hk
    · simp [realCtx, hs]
  apply spec_mono (real_context_seal_spec inst hL m D c hma hseal hlen aad pt hD hpt)
  rintro r ⟨h, -⟩
  have hz := ctxSeal_zero m (realCtx c) hs aad.val pt.val
  simp only [ctxStep, hz] at h
  cases ho : Shared.aeadSeal m c.key.val c.nonce.val aad.val pt.val <;>
    simp_all [realCtx, Agrees]

example {C P E1 E2 : Type} (inst : Real.hpke_rs_crypto.HpkeCrypto C P E1 E2)
    (hL : LengthsStd inst) (m : Shared.Aead) (D : AeadDomain) (c : Real.Context C P E1 E2)
    (hma : realAead c.hpke.aead_id = .seal m) (hopen : OpenIsShared inst c.hpke.aead_id m D)
    (hs : c.sequence_number.val = 0) (hk : c.key.val.length = (stdNk c.hpke.aead_id).val)
    (hn : c.nonce.val.length = 12) (aad ct : Slice U8) (hD : D aad.val.length (ct.val.length - 16)) :
    Real.Context.open inst c aad ct ⦃ r =>
      Agrees r.1 (Shared.aeadOpen m c.key.val c.nonce.val aad.val ct.val)
        (fun v x => v.val = x.val) ⦄ := by
  have hlen : CtxLen m (realCtx c) := by
    refine ⟨?_, hn, ?_⟩
    · rw [← stdNk_of_realAead _ _ hma]; exact hk
    · simp [realCtx, hs]
  apply spec_mono (real_context_open_spec inst hL m D c hma hopen hlen aad ct hD)
  rintro r ⟨h, -⟩
  have hz := ctxOpen_zero m (realCtx c) hs aad.val ct.val
  simp only [ctxStep, hz] at h
  cases ho : Shared.aeadOpen m c.key.val c.nonce.val aad.val ct.val <;>
    simp_all [realCtx, Agrees]

end Sim
