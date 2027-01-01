/-
Copyright (c) 2026 Beneficial AI Foundation. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Beneficial AI Foundation
-/

module

public import HpkeSim.SealOpen.Lemmas
public import HpkeSim.Context.SpecLemmas

/-!
# Multi-shot contexts: reference proofs

The reference half of one step on an encryption context. The theorems state that hpke-spec
`ContextS_Seal` and `ContextR_Open` agree with `Sim.RefPure.ctxSeal` and `Sim.RefPure.ctxOpen`
for any sequence number, together with the new context.

1. Closed forms of the shim functions that `ComputeNonce` calls: `U64_to_be_bytes`,
   `Seq::update_slice` and the `BitXor` loop of `Seq<u8>`.
2. `ComputeNonce` and `IncrementSeq` (the success case and the limit case).
3. `ContextS_Seal` and `ContextR_Open` against `ctxSeal` and `ctxOpen`, under `CtxLen`. The
   seal also needs `|pt| + 16 ≤ Usize.max`.
4. The export-only AEAD: both calls return an error. They need an empty base nonce, which
   `Ctx.Wf` of the export-only suite gives.
-/

@[expose] public section
open Aeneas Aeneas.Std Result WP
set_option linter.unusedSimpArgs false

namespace Sim
open Sim.RefPure

/-! ### Shim functions -/

/-- A `U64` cast to `U8` is the byte of its value, that is the value mod 256. -/
theorem cast_u8_eq_byte (y : U64) : UScalar.cast .U8 y = byte y.val := by
  simp only [UScalar.cast, byte, UScalar.mk.injEq]
  apply BitVec.eq_of_toNat_eq
  simp

/-- The reference `U64_to_be_bytes x` succeeds and returns the 8 big-endian bytes of `x`,
`I2OSP(x, 8)`. -/
theorem ref_u64_to_be_bytes (x : U64) :
    Ref.hacspec_lib.U64_to_be_bytes x ⦃ s => s.b.val = i2osp x.val 8 ⦄ := by
  unfold Ref.hacspec_lib.U64_to_be_bytes
  simp only [lift, bind_ok]
  step* <;> simp_all [alloc.vec.Vec.new, cast_u8_eq_byte, i2osp, Nat.shiftRight_eq_div_pow,
    Nat.div_div_eq_div_mul] <;> scalar_tac

/-- Let `so + len ≤ len(self)` and `si + len ≤ len(v)`. Then the reference
`self.update_slice(so, v, si, len)` succeeds. It returns `self` with the `len` elements from
index `so` on replaced by the `len` elements of `v` from index `si` on. -/
theorem ref_update_slice {T : Type} (inst : core.marker.Copy T) (self v : Ref.hacspec_lib.Seq T)
    (so si len : Usize) (h1 : so.val + len.val ≤ self.b.val.length)
    (h2 : si.val + len.val ≤ v.b.val.length) :
    Ref.hacspec_lib.Seq.update_slice inst self so v si len ⦃ s =>
      s.b.val = self.b.val.take so.val ++ (v.b.val.drop si.val).take len.val ++
        self.b.val.drop (so.val + len.val) ⦄ := by
  unfold Ref.hacspec_lib.Seq.update_slice
  step*
  · simp_all [List.slice]
  · have hn : min (List.take (↑si + ↑len - ↑si) (List.drop (↑si) v.b.val)).length
        (self.b.val.length - so.val) = len.val := by simp; omega
    simp_all [alloc.vec.Vec.setSlice!, alloc.vec.Vec.val, List.setSlice!, List.slice]

/-- One step of the XOR loop on lists. Let `i < len(o)` and `i < len(r)`. Take the XOR of the
first `i` bytes of `o` and `r`, followed by the bytes of `o` from index `i`. Setting index `i`
of this list to `o[i] ⊕ r[i]` gives the XOR of the first `i + 1` bytes, followed by the bytes
of `o` from index `i + 1`. -/
theorem xorBytes_prefix_set (o r : List U8) (i : Nat) (hi : i < o.length) (hr : i < r.length) :
    (xorBytes (o.take i) (r.take i) ++ o.drop i).set i (o[i] ^^^ r[i]) =
      xorBytes (o.take (i + 1)) (r.take (i + 1)) ++ o.drop (i + 1) := by
  have hl : (xorBytes (o.take i) (r.take i)).length = i := by
    simp [xorBytes]; omega
  rw [List.drop_eq_getElem_cons hi, List.set_append_right _ _ (by omega), hl, Nat.sub_self,
    List.set_cons_zero]
  simp only [xorBytes]
  rw [List.take_succ_eq_append_getElem hi, List.take_succ_eq_append_getElem hr,
    List.zipWith_append (by simp; omega)]
  simp

/-- XOR with the right side cut to the length of the left side gives the same bytes. -/
theorem xorBytes_take_right_length (o r : List U8) :
    xorBytes o (r.take o.length) = xorBytes o r := by
  induction o generalizing r with
  | nil => rfl
  | cons a o ih => cases r <;> simp_all [xorBytes]

/-- Let `len(o) ≤ len(rhs)` and `i ≤ len(o)`, and let `out` hold the XOR of the first `i`
bytes of `o` and `rhs`, followed by the rest of `o`. Then the `BitXor` loop of `Seq<u8>` on
`rhs`, started at index `i` on `out`, succeeds and returns `xor(o, rhs)`. -/
theorem ref_bitxor_loop (rhs : Ref.hacspec_lib.Seq U8) (o : List U8)
    (hor : o.length ≤ rhs.b.val.length) (out : Ref.hacspec_lib.Seq U8) (i : Usize)
    (hout : out.b.val = xorBytes (o.take i.val) (rhs.b.val.take i.val) ++ o.drop i.val)
    (hi : i.val ≤ o.length) :
    Ref.hacspec_lib.SeqU8.Insts.CoreOpsBitBitXorSeqU8SeqU8.bitxor_loop rhs out i ⦃ v =>
      v.val = xorBytes o rhs.b.val ⦄ := by
  unfold Ref.hacspec_lib.SeqU8.Insts.CoreOpsBitBitXorSeqU8SeqU8.bitxor_loop
  apply loop.spec_decr_nat (fun p => o.length - p.2.val)
    (fun p => p.1.b.val = xorBytes (o.take p.2.val) (rhs.b.val.take p.2.val) ++ o.drop p.2.val ∧
      p.2.val ≤ o.length)
  · rintro ⟨out1, i1⟩ ⟨h1, h2⟩
    simp only at h1 h2 ⊢
    have hl : out1.b.val.length = o.length := by
      rw [h1]; simp [xorBytes]; omega
    unfold Ref.hacspec_lib.SeqU8.Insts.CoreOpsBitBitXorSeqU8SeqU8.bitxor_loop.body
    by_cases hlt : i1.val < o.length
    · have hlt' : i1 < alloc.vec.Vec.len out1.b := by scalar_tac
      simp only [hlt', ↓reduceIte]
      step*
      have hr : i1.val < rhs.b.val.length := by omega
      have hg : out1.b.val[i1.val]'(by omega) = o[i1.val] := by
        rw [List.getElem_of_eq h1, List.getElem_append_right (by simp [xorBytes])]
        simp only [xorBytes, List.getElem_drop, List.length_zipWith, List.length_take]
        congr 1; omega
      have hi4 : i4 = o[i1.val] ^^^ rhs.b.val[i1.val] := by
        rw [← hg, ← i2_post, ← i3_post]
        rcases i4 with ⟨b⟩; simp only at i4_post1; subst i4_post1; rfl
      refine ⟨?_, by omega, by omega⟩
      rw [index_mut_back_post, i5_post, ← xorBytes_prefix_set o rhs.b.val i1 hlt hr, ← h1, hi4]
      simp
    · have hlt' : ¬ i1 < alloc.vec.Vec.len out1.b := by scalar_tac
      simp only [hlt', ↓reduceIte, spec_ok]
      have hi1 : i1.val = o.length := by omega
      rw [h1, hi1]
      simp [xorBytes_take_right_length]
  · exact ⟨hout, hi⟩

/-- If `len(a) ≤ len(b)`, the reference `a ^ b` on `Seq<u8>` succeeds and returns
`xor(a, b)`. -/
theorem ref_bitxor (a b : Ref.hacspec_lib.Seq U8) (h : a.b.val.length ≤ b.b.val.length) :
    Ref.hacspec_lib.SeqU8.Insts.CoreOpsBitBitXorSeqU8SeqU8.bitxor a b ⦃ s =>
      s.b.val = xorBytes a.b.val b.b.val ⦄ := by
  unfold Ref.hacspec_lib.SeqU8.Insts.CoreOpsBitBitXorSeqU8SeqU8.bitxor
  apply spec_bind (ref_bitxor_loop b a.b.val h a 0#usize (by simp [xorBytes]) (by simp))
  intro v hv; simp [hv]

/-- The reference `Seq::new(n)` of bytes succeeds and returns `n` zero bytes. -/
theorem ref_seq_new (n : Usize) :
    Ref.hacspec_lib.Seq.new core.clone.CloneU8 core.default.DefaultU8 n ⦃ s =>
      s.b.val = List.replicate n.val 0#u8 ⦄ := by
  unfold Ref.hacspec_lib.Seq.new
  simp only [bind_ok]
  apply spec_bind (alloc.vec.from_elem_spec _ _ _ (cloneU8_ok _))
  intro v hv
  simp [hv.1]; right; rfl

/-! ### Nonce and counter -/

/-- For a reference AEAD `a` with `refAead a = .seal m`, the reference `Nn a` is 12. -/
theorem ref_nn_seal (m : Shared.Aead) (a : Ref.hpke_aead.AEAD) (ha : refAead a = .seal m) :
    Ref.hpke_aead.Nn a = ok 12#usize := by
  cases a <;> simp_all [refAead, Ref.hpke_aead.Nn]

/-- Let `a` be a reference AEAD with `refAead a = .seal m`, and `bn` a 12-byte base nonce.
Then the reference `ComputeNonce a bn sq` succeeds and returns `bn ⊕ I2OSP(sq, 12)`. -/
theorem ref_compute_nonce (m : Shared.Aead) (a : Ref.hpke_aead.AEAD) (ha : refAead a = .seal m)
    (bn : Ref.hacspec_lib.Seq U8) (sq : U64) (hbn : bn.b.val.length = 12) :
    Ref.ComputeNonce a bn sq ⦃ s => s.b.val = xorBytes bn.b.val (i2osp sq.val 12) ⦄ := by
  unfold Ref.ComputeNonce
  simp only [Ref.hacspec_lib.U64, bind_ok, ref_nn_seal m a ha]
  apply spec_bind (ref_u64_to_be_bytes sq); intro sb hsb
  apply spec_bind (ref_seq_new 12#usize); intro z hz
  simp only [show (12#usize >= 8#usize) = True by decide, ↓reduceIte]
  simp only [Std.bind_assoc]
  apply spec_bind (Usize.sub_spec (by scalar_tac)); intro i1 hi1
  replace hi1 : i1.val = 4 := by simp at hi1; omega
  apply spec_bind (ref_update_slice core.marker.CopyU8 z sb i1 0#usize 8#usize
    (by simp [hz, hi1]) (by simp [hsb])); intro z1 hz1
  apply spec_bind (ref_seq_clone bn); intro bn1 hbn1
  apply spec_mono (ref_bitxor bn1 z1 (by simp [hz1, hz, hbn1, hbn, hsb, hi1])); intro s hs
  rw [hs, hbn1, hz1, hz, hsb, hi1,
    ← replicate_append_i2osp8 sq.val 12 (by scalar_tac) (by omega)]
  have h8 := i2osp_length sq.val 8
  simp [List.take_of_length_le (le_of_eq h8)]

/-- For the export-only AEAD and an empty base nonce, the reference `ComputeNonce` succeeds and
returns the empty nonce. -/
theorem ref_compute_nonce_export (bn : Ref.hacspec_lib.Seq U8) (sq : U64) (hbn : bn.b.val = []) :
    Ref.ComputeNonce .Export_only bn sq ⦃ s => s.b.val = [] ⦄ := by
  unfold Ref.ComputeNonce
  simp only [Ref.hacspec_lib.U64, bind_ok, Ref.hpke_aead.Nn]
  apply spec_bind (ref_u64_to_be_bytes sq); intro sb hsb
  apply spec_bind (ref_seq_new 0#usize); intro z hz
  simp only [show (0#usize >= 8#usize) = False by decide, ↓reduceIte, bind_ok]
  apply spec_bind (ref_seq_clone bn); intro bn1 hbn1
  apply spec_mono (ref_bitxor bn1 z (by simp [hbn1, hbn])); intro s hs
  simp [hs, hbn1, hbn, xorBytes]

/-- Let `a` be a reference AEAD with `refAead a = .seal m` and `sq < 2^64 - 1`. Then the
reference `IncrementSeq a sq` returns `Ok (sq + 1)`. -/
theorem ref_increment_seq_ok (m : Shared.Aead) (a : Ref.hpke_aead.AEAD) (ha : refAead a = .seal m)
    (sq : U64) (h : sq.val < 2 ^ 64 - 1) :
    Ref.IncrementSeq a sq ⦃ r => ∃ s', r = .Ok s' ∧ s'.val = sq.val + 1 ⦄ := by
  unfold Ref.IncrementSeq
  simp only [lift, bind_ok, ref_nn_seal m a ha]
  step*

/-- Let `a` be a reference AEAD with `refAead a = .seal m` and `sq = 2^64 - 1`. Then the
reference `IncrementSeq a sq` returns an error. -/
theorem ref_increment_seq_limit (m : Shared.Aead) (a : Ref.hpke_aead.AEAD)
    (ha : refAead a = .seal m) (sq : U64) (h : sq.val = 2 ^ 64 - 1) :
    Ref.IncrementSeq a sq ⦃ r => ∃ e, r = .Err e ⦄ := by
  unfold Ref.IncrementSeq
  simp only [lift, bind_ok, ref_nn_seal m a ha]
  step*

/-- For a 12-byte base nonce `bn`, the spec nonce of the reference context
`(key, bn, sq, ex)` is `bn ⊕ I2OSP(sq, 12)`. -/
theorem computeNonce_refCtx (key bn ex : Ref.hacspec_lib.Seq U8) (sq : U64)
    (hn : bn.b.val.length = 12) :
    computeNonce (refCtx (key, bn, sq, ex)) = xorBytes bn.b.val (i2osp sq.val 12) := by
  simp [computeNonce, refCtx, hn]

/-! ### One step -/

/-- The reference `ContextS_Seal` agrees with `ctxSeal`.

Premises:
* AEAD: `a` is a reference AEAD with `refAead a = .seal m`.
* Context: `refCtx t` satisfies `CtxLen m`: the key has `Nk` bytes, the base nonce has 12
  bytes and `seq ≤ maxSeq`.
* Lengths: `|pt| + 16 ≤ Usize.max`.

Conclusion: `ContextS_Seal a t aad pt` agrees with `ctxSeal m (refCtx t) aad pt`. If `ctxSeal` is
`some`, it returns `Ok (ct, t')` with the same ciphertext bytes, and `refCtx t'` equals the new
spec context. If `ctxSeal` is `none`, it returns an error. -/
theorem ref_context_s_seal_spec (m : Shared.Aead) (a : Ref.hpke_aead.AEAD)
    (ha : refAead a = .seal m)
    (t : Ref.hacspec_lib.Seq U8 × Ref.hacspec_lib.Seq U8 × U64 × Ref.hacspec_lib.Seq U8)
    (hlen : CtxLen m (refCtx t)) (aad pt : Ref.hacspec_lib.Seq U8)
    (hpt : pt.b.val.length + 16 ≤ Usize.max) :
    Ref.ContextS_Seal a t aad pt ⦃ s =>
      Agrees s (ctxSeal m (refCtx t) aad.b.val pt.b.val)
        (fun q v => q.1.b.val = v.1 ∧ refCtx q.2 = v.2) ⦄ := by
  obtain ⟨key, bn, sq, ex⟩ := t
  obtain ⟨hk, hn, hs⟩ := hlen
  simp only [refCtx] at hk hn hs
  unfold Ref.ContextS_Seal
  apply spec_bind (ref_compute_nonce m a ha bn sq hn); intro nonce hnonce
  apply spec_bind (ref_aead_seal m a ha key nonce aad pt hk (by simp [hnonce, xorBytes, hn]) hpt)
  intro r hr
  simp only [ctxSeal, computeNonce_refCtx key bn ex sq hn, ← hnonce]
  simp only [refCtx] at hr ⊢
  cases hc : Shared.aeadSeal m key.b.val nonce.b.val aad.b.val pt.b.val with
  | none =>
    rw [hc] at hr; obtain ⟨e, rfl⟩ := hr
    simp [core.result.Result.Insts.CoreOpsTry.branch, Agrees,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
  | some c =>
    rw [hc] at hr; obtain ⟨v, rfl, hv⟩ := hr
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, Option.bind_eq_bind,
      Option.bind_some, Suite.maxSeq_seal]
    by_cases hlt : sq.val < 18446744073709551615
    · apply spec_bind (ref_increment_seq_ok m a ha sq (by simpa using hlt))
      rintro r1 ⟨s', rfl, hs'⟩
      simp [Agrees, hlt, hv, hs']
    · apply spec_bind (ref_increment_seq_limit m a ha sq (by scalar_tac)); rintro r1 ⟨e, rfl⟩
      simp [Agrees, hlt, core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]

/-- The reference `ContextR_Open` agrees with `ctxOpen`.

Premises:
* AEAD: `a` is a reference AEAD with `refAead a = .seal m`.
* Context: `refCtx t` satisfies `CtxLen m`.

Conclusion: `ContextR_Open a t aad ct` agrees with `ctxOpen m (refCtx t) aad ct`. If `ctxOpen` is
`some`, it returns `Ok (pt, t')` with the same plaintext bytes, and `refCtx t'` equals the new
spec context. If `ctxOpen` is `none`, it returns an error. -/
theorem ref_context_r_open_spec (m : Shared.Aead) (a : Ref.hpke_aead.AEAD)
    (ha : refAead a = .seal m)
    (t : Ref.hacspec_lib.Seq U8 × Ref.hacspec_lib.Seq U8 × U64 × Ref.hacspec_lib.Seq U8)
    (hlen : CtxLen m (refCtx t)) (aad ct : Ref.hacspec_lib.Seq U8) :
    Ref.ContextR_Open a t aad ct ⦃ s =>
      Agrees s (ctxOpen m (refCtx t) aad.b.val ct.b.val)
        (fun q v => q.1.b.val = v.1 ∧ refCtx q.2 = v.2) ⦄ := by
  obtain ⟨key, bn, sq, ex⟩ := t
  obtain ⟨hk, hn, hs⟩ := hlen
  simp only [refCtx] at hk hn hs
  unfold Ref.ContextR_Open
  apply spec_bind (ref_compute_nonce m a ha bn sq hn); intro nonce hnonce
  apply spec_bind (ref_aead_open m a ha key nonce aad ct hk (by simp [hnonce, xorBytes, hn]))
  intro r hr
  simp only [ctxOpen, computeNonce_refCtx key bn ex sq hn, ← hnonce]
  simp only [refCtx] at hr ⊢
  cases hc : Shared.aeadOpen m key.b.val nonce.b.val aad.b.val ct.b.val with
  | none =>
    rw [hc] at hr; obtain ⟨e, rfl⟩ := hr
    simp [core.result.Result.Insts.CoreOpsTry.branch, Agrees,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
  | some p =>
    rw [hc] at hr; obtain ⟨v, rfl, hv⟩ := hr
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, Option.bind_eq_bind,
      Option.bind_some, Suite.maxSeq_seal]
    by_cases hlt : sq.val < 18446744073709551615
    · apply spec_bind (ref_increment_seq_ok m a ha sq (by simpa using hlt))
      rintro r1 ⟨s', rfl, hs'⟩
      simp [Agrees, hlt, hv, hs']
    · apply spec_bind (ref_increment_seq_limit m a ha sq (by scalar_tac)); rintro r1 ⟨e, rfl⟩
      simp [Agrees, hlt, core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]

/-! ### Export-only AEAD -/

/-- If `refCtx t` satisfies `Ctx.Wf` for an export-only suite, then the reference
`ContextS_Seal` for the export-only AEAD returns an error. -/
theorem ref_context_s_seal_export_only (k : KemId)
    (t : Ref.hacspec_lib.Seq U8 × Ref.hacspec_lib.Seq U8 × U64 × Ref.hacspec_lib.Seq U8)
    (hwf : (refCtx t).Wf ⟨k, .exportOnly⟩) (aad pt : Ref.hacspec_lib.Seq U8) :
    Ref.ContextS_Seal .Export_only t aad pt ⦃ s => ∃ e, s = .Err e ⦄ := by
  obtain ⟨key, bn, sq, ex⟩ := t
  have hn : bn.b.val = [] := by
    have := hwf.2.1; simp only [refCtx, Suite.Nn] at this
    exact List.eq_nil_of_length_eq_zero this
  unfold Ref.ContextS_Seal
  apply spec_bind (ref_compute_nonce_export bn sq hn); intro nonce _
  simp [core.result.Result.Insts.CoreOpsTry.branch, Ref.hpke_aead.AeadSeal,
    Ref.hpke_aead.alg_for_aead,
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]

/-- If `refCtx t` satisfies `Ctx.Wf` for an export-only suite, then the reference
`ContextR_Open` for the export-only AEAD returns an error. -/
theorem ref_context_r_open_export_only (k : KemId)
    (t : Ref.hacspec_lib.Seq U8 × Ref.hacspec_lib.Seq U8 × U64 × Ref.hacspec_lib.Seq U8)
    (hwf : (refCtx t).Wf ⟨k, .exportOnly⟩) (aad ct : Ref.hacspec_lib.Seq U8) :
    Ref.ContextR_Open .Export_only t aad ct ⦃ s => ∃ e, s = .Err e ⦄ := by
  obtain ⟨key, bn, sq, ex⟩ := t
  have hn : bn.b.val = [] := by
    have := hwf.2.1; simp only [refCtx, Suite.Nn] at this
    exact List.eq_nil_of_length_eq_zero this
  unfold Ref.ContextR_Open
  apply spec_bind (ref_compute_nonce_export bn sq hn); intro nonce _
  simp [core.result.Result.Insts.CoreOpsTry.branch, Ref.hpke_aead.AeadOpen,
    Ref.hpke_aead.alg_for_aead,
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]

end Sim
