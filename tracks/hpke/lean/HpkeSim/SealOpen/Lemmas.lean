/-
Copyright (c) 2026 Beneficial AI Foundation. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Beneficial AI Foundation
-/

module

public import HpkeSim.Setup.Proofs
public import HpkeSim.SealOpen.Defs

/-!
# Seal and open: lemmas

Lemmas that the single-shot proofs and the context proofs share: lemmas on `Sim.RefPure` seal,
open and setup, and closed forms of the AEAD calls of hpke-spec and of the context calls of
hpke-rs at sequence number 0.
-/

@[expose] public section
open Aeneas Aeneas.Std Result WP
set_option linter.unusedSimpArgs false

namespace Sim
open Sim.RefPure

/-! ### Lemmas on `Sim.RefPure` seal, open and setup -/

/-- For every AEAD `m`, the maximum sequence number of the suite with X25519 and the AEAD `m`
is positive. -/
theorem maxSeq_pos (m : Shared.Aead) : 0 < Suite.maxSeq ⟨.x25519, .seal m⟩ := by
  simp [Suite.maxSeq, Suite.Nn]

/-- Let `x` be a context with sequence number 0. Then `ctxSeal m x aad pt` is the AEAD seal
`Shared.aeadSeal m` under the key and the base nonce of `x`, paired with `x` at sequence
number 1. It is `none` when the AEAD seal is `none`. -/
theorem ctxSeal_zero (m : Shared.Aead) (x : Ctx) (h : x.seq = 0) (aad pt : List U8) :
    ctxSeal m x aad pt =
      (Shared.aeadSeal m x.key x.baseNonce aad pt).map fun c => (c.val, {x with seq := 1}) := by
  simp only [ctxSeal, computeNonce_zero x h, h, maxSeq_pos]
  cases Shared.aeadSeal m x.key x.baseNonce aad pt <;> simp [maxSeq_pos]

/-- Let `x` be a context with sequence number 0. Then `ctxOpen m x aad ct` is the AEAD open
`Shared.aeadOpen m` under the key and the base nonce of `x`, paired with `x` at sequence
number 1. It is `none` when the AEAD open is `none`. -/
theorem ctxOpen_zero (m : Shared.Aead) (x : Ctx) (h : x.seq = 0) (aad ct : List U8) :
    ctxOpen m x aad ct =
      (Shared.aeadOpen m x.key x.baseNonce aad ct).map fun p => (p.val, {x with seq := 1}) := by
  simp only [ctxOpen, computeNonce_zero x h, h, maxSeq_pos]
  cases Shared.aeadOpen m x.key x.baseNonce aad ct <;> simp [maxSeq_pos]

/-- `sealBase m pkR info aad pt ikmE` is the sender setup `setupBaseS (.seal m) pkR info ikmE`
followed by one AEAD seal. This seal is `Shared.aeadSeal m` of `aad` and `pt` under the key
and the base nonce of the new context. The result pairs `enc` with the ciphertext. It is
`none` when the setup or the AEAD seal is `none`. -/
theorem sealBase_eq (m : Shared.Aead) (pkR : Shared.B32) (info aad pt ikmE : List U8) :
    sealBase m pkR info aad pt ikmE = (setupBaseS (.seal m) pkR info ikmE).bind fun p =>
      (Shared.aeadSeal m p.2.key p.2.baseNonce aad pt).map fun c => (p.1, c.val) := by
  simp only [sealBase, setupBaseS]
  cases encap pkR ikmE with
  | none => rfl
  | some p =>
    simp only [Option.bind_eq_bind, Option.bind_some, Option.pure_def,
      ctxSeal_zero _ _ (keyScheduleBase_wf _ _ _).2]
    cases Shared.aeadSeal m _ _ aad pt <;> rfl

/-- `openBase m enc skR info aad ct` is the receiver setup `setupBaseR (.seal m) enc skR info`
followed by one AEAD open. This open is `Shared.aeadOpen m` of `aad` and `ct` under the key
and the base nonce of the new context. It is `none` when the setup or the AEAD open is `none`. -/
theorem openBase_eq (m : Shared.Aead) (enc skR : Shared.B32) (info aad ct : List U8) :
    openBase m enc skR info aad ct = (setupBaseR (.seal m) enc skR info).bind fun x =>
      (Shared.aeadOpen m x.key x.baseNonce aad ct).map fun p => p.val := by
  simp only [openBase, setupBaseR]
  cases decap enc skR with
  | none => rfl
  | some ss =>
    simp only [Option.bind_eq_bind, Option.bind_some, Option.pure_def,
      ctxOpen_zero _ _ (keyScheduleBase_wf _ _ _).2]
    cases Shared.aeadOpen m _ _ aad ct <;> rfl

/-- `sealBase m pkR info aad pt ikmE` is the sender setup `setupBaseS (.seal m) pkR info ikmE`
followed by one context seal `ctxSeal m` on the new context. The result pairs `enc` with the
ciphertext, and the context after the seal is dropped. -/
theorem sealBase_ctx (m : Shared.Aead) (pkR : Shared.B32) (info aad pt ikmE : List U8) :
    sealBase m pkR info aad pt ikmE = (setupBaseS (.seal m) pkR info ikmE).bind fun p =>
      (ctxSeal m p.2 aad pt).map fun q => (p.1, q.1) := by
  simp only [sealBase, setupBaseS]
  cases encap pkR ikmE with
  | none => rfl
  | some p =>
    simp only [Option.bind_eq_bind, Option.bind_some, Option.pure_def]
    cases ctxSeal m _ aad pt <;> rfl

/-- `openBase m enc skR info aad ct` is the receiver setup `setupBaseR (.seal m) enc skR info`
followed by one context open `ctxOpen m` on the new context. The context after the open is
dropped. -/
theorem openBase_ctx (m : Shared.Aead) (enc skR : Shared.B32) (info aad ct : List U8) :
    openBase m enc skR info aad ct = (setupBaseR (.seal m) enc skR info).bind fun x =>
      (ctxOpen m x aad ct).map fun q => q.1 := by
  simp only [openBase, setupBaseR]
  cases decap enc skR with
  | none => rfl
  | some ss =>
    simp only [Option.bind_eq_bind, Option.bind_some, Option.pure_def]
    cases ctxOpen m _ aad ct <;> rfl

/-- If `setupBaseS a pkR info ikmE = some (enc, x)`, then the context `x` satisfies `Ctx.Wf` for
the suite with X25519 and the AEAD `a`, and its sequence number is 0. -/
theorem setupBaseS_wf {a : AeadId} {pkR : Shared.B32} {info ikmE : List U8} {enc : Shared.B32}
    {x : Ctx} (h : setupBaseS a pkR info ikmE = some (enc, x)) : x.Wf ⟨.x25519, a⟩ ∧ x.seq = 0 := by
  simp only [setupBaseS] at h
  cases ho : encap pkR ikmE with
  | none => simp [ho] at h
  | some p =>
    simp only [ho, Option.bind_eq_bind, Option.bind_some, Option.pure_def,
      Option.some.injEq, Prod.mk.injEq] at h
    rw [← h.2]; exact keyScheduleBase_wf _ _ _

/-- If `setupBaseR a enc skR info = some x`, then the context `x` satisfies `Ctx.Wf` for the
suite with X25519 and the AEAD `a`, and its sequence number is 0. -/
theorem setupBaseR_wf {a : AeadId} {enc skR : Shared.B32} {info : List U8} {x : Ctx}
    (h : setupBaseR a enc skR info = some x) : x.Wf ⟨.x25519, a⟩ ∧ x.seq = 0 := by
  simp only [setupBaseR] at h
  cases ho : decap enc skR with
  | none => simp [ho] at h
  | some p =>
    simp only [ho, Option.bind_eq_bind, Option.bind_some, Option.pure_def,
      Option.some.injEq] at h
    rw [← h]; exact keyScheduleBase_wf _ _ _

/-- `Shared.aeadOpen` returns `none` on a ciphertext shorter than 16 bytes, the tag length. -/
theorem aeadOpen_short (m : Shared.Aead) (key nonce aad ct : List U8) (h : ct.length < 16) :
    Shared.aeadOpen m key nonce aad ct = none := by
  cases ho : Shared.aeadOpen m key nonce aad ct with
  | none => rfl
  | some p => have := p.property; omega

/-! ### Reference-side closed forms -/

/-- Let `a` be a reference AEAD with `refAead a = .seal m`. Then `alg_for_aead a` returns
`Ok alg` for a cryptolib algorithm `alg` with `aeadOf alg = m` and the key length `Nk` of the
suite, and `Nt a` returns 16. -/
theorem ref_alg_for_aead (m : Shared.Aead) (a : Ref.hpke_aead.AEAD) (ha : refAead a = .seal m) :
    ∃ alg, Ref.hpke_aead.alg_for_aead a = ok (.Ok alg) ∧ Ref.aeadOf alg = m ∧
      Ref.aeadNk alg = Suite.Nk ⟨.x25519, .seal m⟩ ∧ Ref.hpke_aead.Nt a = ok 16#usize := by
  cases a <;> simp only [refAead, reduceCtorEq, AeadId.seal.injEq] at ha <;> subst ha <;>
    exact ⟨_, rfl, rfl, rfl, rfl⟩

/-- The reference `AeadSeal` agrees with `Shared.aeadSeal`.

Premises:
* AEAD: `a` is a reference AEAD with `refAead a = .seal m`.
* Lengths: `key` has `Nk` bytes, `nonce` has 12 bytes and `|pt| + 16 ≤ Usize.max`.

Conclusion: the reference `AeadSeal a key nonce aad pt` agrees with
`Shared.aeadSeal m key nonce aad pt`. If the model is `some`, it returns `Ok` with the same
bytes. If the model is `none`, it returns an error. -/
theorem ref_aead_seal (m : Shared.Aead) (a : Ref.hpke_aead.AEAD) (ha : refAead a = .seal m)
    (key nonce aad pt : Ref.hacspec_lib.Seq U8)
    (hk : key.b.val.length = Suite.Nk ⟨.x25519, .seal m⟩) (hn : nonce.b.val.length = 12)
    (hpt : pt.b.val.length + 16 ≤ Usize.max) :
    Ref.hpke_aead.AeadSeal a key nonce aad pt ⦃ r =>
      Agrees r (Shared.aeadSeal m key.b.val nonce.b.val aad.b.val pt.b.val)
        (fun s c => s.b.val = c.val) ⦄ := by
  obtain ⟨alg, hal, hm, hnk, -⟩ := ref_alg_for_aead m a ha
  simp only [Ref.hpke_aead.AeadSeal, hal, bind_ok, core.result.Result.Insts.CoreOpsTry.branch,
    hacspec_cryptolib.aead_encrypt, hnk, hk, hn, hm, and_self, ↓reduceIte]
  cases hc : Shared.aeadSeal m key.b.val nonce.b.val aad.b.val pt.b.val with
  | none => simp [Agrees]
  | some c =>
    have hc' : c.val.length ≤ Usize.max := by rw [c.property]; exact hpt
    simp [Agrees, Ref.seqOfList, hc']

/-- The reference `AeadOpen` agrees with `Shared.aeadOpen`.

Premises:
* AEAD: `a` is a reference AEAD with `refAead a = .seal m`.
* Lengths: `key` has `Nk` bytes and `nonce` has 12 bytes.

Conclusion: the reference `AeadOpen a key nonce aad ct` agrees with
`Shared.aeadOpen m key nonce aad ct`. If the model is `some`, it returns `Ok` with the same
bytes. If the model is `none`, it returns an error. -/
theorem ref_aead_open (m : Shared.Aead) (a : Ref.hpke_aead.AEAD) (ha : refAead a = .seal m)
    (key nonce aad ct : Ref.hacspec_lib.Seq U8)
    (hk : key.b.val.length = Suite.Nk ⟨.x25519, .seal m⟩) (hn : nonce.b.val.length = 12) :
    Ref.hpke_aead.AeadOpen a key nonce aad ct ⦃ r =>
      Agrees r (Shared.aeadOpen m key.b.val nonce.b.val aad.b.val ct.b.val)
        (fun s p => s.b.val = p.val) ⦄ := by
  obtain ⟨alg, hal, hm, hnk, hnt⟩ := ref_alg_for_aead m a ha
  simp only [Ref.hpke_aead.AeadOpen, hal, hnt, bind_ok,
    core.result.Result.Insts.CoreOpsTry.branch, Ref.hacspec_lib.Seq.len]
  by_cases hs : ct.b.val.length < 16
  · have : alloc.vec.Vec.len ct.b < 16#usize := by scalar_tac
    simp [this, aeadOpen_short _ _ _ _ _ hs, Agrees]
  · have : ¬ alloc.vec.Vec.len ct.b < 16#usize := by scalar_tac
    simp only [this, ↓reduceIte, hacspec_cryptolib.aead_decrypt, hs, hnk, hk, hn, hm, and_self]
    cases hc : Shared.aeadOpen m key.b.val nonce.b.val aad.b.val ct.b.val with
    | none => simp [Agrees]
    | some p =>
      have hp : p.val.length ≤ Usize.max := by have := p.property; scalar_tac
      simp [Agrees, Ref.seqOfList, hp]

/-! ### Real-side closed forms -/

/-- Bytewise XOR of `|l|` zero bytes with `l` gives `l`. -/
theorem xor_zero (l : List U8) : List.zipWith (· ^^^ ·) (List.replicate l.length 0#u8) l = l := by
  induction l with
  | nil => rfl
  | cons b l ih =>
    simp only [List.length_cons, List.replicate_succ, List.zipWith_cons_cons, ih, List.cons.injEq,
      and_true]
    cases b; simp only [HXor.hXor, UScalar.xor, UScalar.mk.injEq]; exact BitVec.zero_xor

/-- The big-endian encoding of the 64-bit zero, `I2OSP(0, 8)`, is eight zero bytes. -/
theorem u64_zero_be_bytes :
    (0#u64).bv.toBEBytes.map (@UScalar.mk UScalarTy.U8) = List.replicate 8 0#u8 := by
  simp [BitVec.toBEBytes, BitVec.toLEBytes]; rfl

/-- Let `c` be a context with sequence number 0 and a nonce of at least 8 bytes. Then
`compute_nonce` returns the base nonce `c.nonce`. -/
theorem real_compute_nonce_zero {C P E1 E2 : Type} (inst : Real.hpke_rs_crypto.HpkeCrypto C P E1 E2)
    (c : Real.Context C P E1 E2) (hs : c.sequence_number.val = 0)
    (hn : 8 ≤ c.nonce.val.length) :
    Real.Context.compute_nonce inst c ⦃ v => v.val = c.nonce.val ⦄ := by
  unfold Real.Context.compute_nonce
  have hseq : c.sequence_number = 0#u64 := by scalar_tac
  rw [hseq]
  apply spec_bind (core.num.U64.to_be_bytes.step_spec _); intro sq hsq
  rw [u64_zero_be_bytes] at hsq
  simp only [lift, bind_ok]
  step*
  have hsl : sq.to_slice.val = List.replicate 8 0#u8 := by simp [Array.to_slice, hsq]
  have hlen : (↑sq.to_slice.len : Nat) = 8 := by simp [Slice.len, hsl]
  have hcl : (↑c.nonce.len : Nat) = c.nonce.val.length := by simp
  apply spec_bind (extend_u8 enc_seq sq.to_slice (by scalar_tac)); intro e he
  have hz : e.val = List.replicate c.nonce.val.length 0#u8 := by
    rw [he, enc_seq_post, hsl, i2_post, hlen, hcl, ← List.replicate_add]; congr 1; omega
  simp only [util.xor_bytes, deref_val, hz, List.length_replicate, ↓reduceIte, xor_zero]
  apply spec_mono (vecOfList_spec _ (by scalar_tac)); intro v hv; exact hv

/-- `increment_seq` at sequence number 0.

Premises:
* Provider: `inst` satisfies `LengthsStd`.
* Context: `c` has sequence number 0 and an AEAD other than `HpkeExport`.

Conclusion: `increment_seq` returns `Ok ()`. -/
theorem real_increment_seq_zero {C P E1 E2 : Type} (inst : Real.hpke_rs_crypto.HpkeCrypto C P E1 E2)
    (hL : LengthsStd inst) (c : Real.Context C P E1 E2) (hs : c.sequence_number.val = 0)
    (ha : c.hpke.aead_id ≠ .HpkeExport) :
    Real.Context.increment_seq inst c ⦃ r => r.1 = .Ok () ⦄ := by
  unfold Real.Context.increment_seq
  have hseq : c.sequence_number = 0#u64 := by scalar_tac
  have hn : inst.aead_nonce_length c.hpke.aead_id = ok 12#usize := by
    rw [hL.2.1]; cases h : c.hpke.aead_id <;> simp_all [stdNn]
  rw [hseq, hn]
  simp only [lift, bind_ok]
  step
  apply spec_bind (U128.ShiftLeft_spec 1#u128 i2 (by rw [i2_post]; decide)); rintro i3 ⟨hi3, -⟩
  step*
  have h := U64.checked_add_bv_spec 0#u64 1#u64
  cases hc : U64.checked_add 0#u64 1#u64 with
  | none => rw [hc] at h; exfalso; revert h; scalar_tac
  | some z => simp [core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch]

/-- If `realAead a = .seal m`, then `a` is not the export-only AEAD `HpkeExport`, and the real
equality test of `a` against `HpkeExport` returns `false`. -/
theorem real_aead_ne_export (a : Real.hpke_rs_crypto.types.AeadAlgorithm) (m : Shared.Aead)
    (hma : realAead a = .seal m) :
    Real.hpke_rs_crypto.types.AeadAlgorithm.Insts.CoreCmpPartialEqAeadAlgorithm.eq a .HpkeExport =
      ok false ∧ a ≠ .HpkeExport := by
  cases a <;> simp_all [realAead] <;> rfl

/-- `Context::seal` at sequence number 0 agrees with `Shared.aeadSeal`.

Premises:
* AEAD: `a` is the AEAD of `c`, with `realAead a = .seal m`.
* Provider: `inst` satisfies `LengthsStd` and `SealIsShared` for `a`, `m` and the domain `D`.
* Context: `c` has sequence number 0, a key of `stdNk a` bytes and a nonce of 12 bytes.
* Lengths: `D |aad| |pt|` and `|pt| + 16 ≤ Usize.max`.

Conclusion: `Context::seal` agrees with `Shared.aeadSeal m` under the key and the base nonce
of `c`. If the model is `some`, it returns `Ok` with the same bytes. If the model is `none`, it
returns an error. -/
theorem real_context_seal_zero {C P E1 E2 : Type} (inst : Real.hpke_rs_crypto.HpkeCrypto C P E1 E2)
    (hL : LengthsStd inst) (m : Shared.Aead) (D : AeadDomain) (c : Real.Context C P E1 E2)
    (hma : realAead c.hpke.aead_id = .seal m) (hseal : SealIsShared inst c.hpke.aead_id m D)
    (hs : c.sequence_number.val = 0) (hk : c.key.val.length = (stdNk c.hpke.aead_id).val)
    (hn : c.nonce.val.length = 12) (aad pt : Slice U8) (hD : D aad.val.length pt.val.length)
    (hpt : pt.val.length + 16 ≤ Usize.max) :
    Real.Context.seal inst c aad pt ⦃ r =>
      Agrees r.1 (Shared.aeadSeal m c.key.val c.nonce.val aad.val pt.val)
        (fun v x => v.val = x.val) ⦄ := by
  unfold Real.Context.seal
  obtain ⟨heq, hne⟩ := real_aead_ne_export _ m hma
  rw [heq]
  simp only [bind_ok, Bool.false_eq_true, ↓reduceIte]
  apply spec_bind (real_compute_nonce_zero inst c hs (by omega)); intro v hv
  obtain ⟨r, hr, hm⟩ := hseal (alloc.vec.Vec.deref c.key) (alloc.vec.Vec.deref v) aad pt
    (by rw [deref_val]; exact hk) (by rw [deref_val, hv, hn]) hD hpt
  rw [hr]
  simp only [deref_val, hv] at hm
  cases hc : Shared.aeadSeal m c.key.val c.nonce.val aad.val pt.val with
  | none =>
    rw [hc] at hm; obtain ⟨e, rfl⟩ := hm
    obtain ⟨h, hh⟩ := real_from_error e
    simp [core.result.Result.Insts.CoreOpsTry.branch, Agrees,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, hh]
  | some x =>
    rw [hc] at hm; obtain ⟨w, rfl, hw⟩ := hm
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
    apply spec_bind (real_increment_seq_zero inst hL c hs hne); rintro ⟨r1, c1⟩ hr1
    dsimp only at hr1; subst hr1
    simp [core.result.Result.Insts.CoreOpsTry.branch, Agrees, hw]

/-- `Context::open` at sequence number 0 agrees with `Shared.aeadOpen`.

Premises:
* AEAD: `a` is the AEAD of `c`, with `realAead a = .seal m`.
* Provider: `inst` satisfies `LengthsStd` and `OpenIsShared` for `a`, `m` and the domain `D`.
* Context: `c` has sequence number 0, a key of `stdNk a` bytes and a nonce of 12 bytes.
* Lengths: `D |aad| (|ct| - 16)`.

Conclusion: `Context::open` agrees with `Shared.aeadOpen m` under the key and the base nonce
of `c`. If the model is `some`, it returns `Ok` with the same bytes. If the model is `none`, it
returns an error. -/
theorem real_context_open_zero {C P E1 E2 : Type} (inst : Real.hpke_rs_crypto.HpkeCrypto C P E1 E2)
    (hL : LengthsStd inst) (m : Shared.Aead) (D : AeadDomain) (c : Real.Context C P E1 E2)
    (hma : realAead c.hpke.aead_id = .seal m) (hopen : OpenIsShared inst c.hpke.aead_id m D)
    (hs : c.sequence_number.val = 0) (hk : c.key.val.length = (stdNk c.hpke.aead_id).val)
    (hn : c.nonce.val.length = 12) (aad ct : Slice U8) (hD : D aad.val.length (ct.val.length - 16)) :
    Real.Context.open inst c aad ct ⦃ r =>
      Agrees r.1 (Shared.aeadOpen m c.key.val c.nonce.val aad.val ct.val)
        (fun v x => v.val = x.val) ⦄ := by
  unfold Real.Context.open
  obtain ⟨heq, hne⟩ := real_aead_ne_export _ m hma
  rw [heq]
  simp only [bind_ok, Bool.false_eq_true, ↓reduceIte]
  apply spec_bind (real_compute_nonce_zero inst c hs (by omega)); intro v hv
  obtain ⟨r, hr, hm⟩ := hopen (alloc.vec.Vec.deref c.key) (alloc.vec.Vec.deref v) aad ct
    (by rw [deref_val]; exact hk) (by rw [deref_val, hv, hn]) hD
  rw [hr]
  simp only [deref_val, hv] at hm
  cases hc : Shared.aeadOpen m c.key.val c.nonce.val aad.val ct.val with
  | none =>
    rw [hc] at hm; obtain ⟨e, rfl⟩ := hm
    obtain ⟨h, hh⟩ := real_from_error e
    simp [core.result.Result.Insts.CoreOpsTry.branch, Agrees,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, hh]
  | some x =>
    rw [hc] at hm; obtain ⟨w, rfl, hw⟩ := hm
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
    apply spec_bind (real_increment_seq_zero inst hL c hs hne); rintro ⟨r1, c1⟩ hr1
    dsimp only at hr1; subst hr1
    simp [core.result.Result.Insts.CoreOpsTry.branch, Agrees, hw]

end Sim
