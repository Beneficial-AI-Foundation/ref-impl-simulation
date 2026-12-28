/-
Copyright (c) 2026 Beneficial AI Foundation. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Beneficial AI Foundation
-/

module

public import HpkeSim.Setup.Proofs
public import HpkeSim.SealOpen.Defs

/-!
# Seal and open: proofs

Single-shot seal and open in base mode of hpke-rs and hpke-spec against `Sim.RefPure.sealBase`
and `Sim.RefPure.openBase`, with one unary theorem per side. Each unary theorem joins the setup
theorem of the same side and one AEAD call at sequence number 0. The relational theorems
`seal_base_refines` and `open_base_refines` follow through `rel_of_specs`. For the export-only
AEAD, each side returns an error.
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

/-! ### Reference half -/

/-- The reference `HpkeSeal` in base mode agrees with `sealBase`.

Premises:
* AEAD: `a` is a reference AEAD with `refAead a = .seal m`.
* Inputs: the optional arguments are `none`. The randomness `rrand` is the input keying
  material of `DeriveKeyPair`.
* Lengths: `|pkR| = 32`, `19 + |rrand| ≤ Usize.max`, `200 + |info| ≤ Usize.max` and
  `|pt| + 16 ≤ Usize.max`.

Conclusion: the reference `HpkeSeal` in base mode for DHKEM(X25519, HKDF-SHA256), HKDF-SHA256
and `a` agrees with `sealBase m pkR info aad pt rrand`. If `sealBase` is `some (enc, ct)`, it
returns `Ok (enc, ct)` with the same bytes. If `sealBase` is `none`, it returns an error. -/
theorem ref_seal_base_spec (m : Shared.Aead) (a : Ref.hpke_aead.AEAD) (ha : refAead a = .seal m)
    (rpkR rinfo raad rpt rrand : Ref.hacspec_lib.Seq U8)
    (hpk : rpkR.b.val.length = 32) (hrand : 19 + rrand.b.val.length ≤ Usize.max)
    (hinfo : 200 + rinfo.b.val.length ≤ Usize.max) (hpt : rpt.b.val.length + 16 ≤ Usize.max) :
    Ref.HpkeSeal (.mode_base, .DHKEM_X25519_HKDF_SHA256, .HKDF_SHA256, a) rpkR rinfo raad rpt
        none none none rrand ⦃ s =>
      Agrees s (sealBase m ⟨rpkR.b.val, hpk⟩ rinfo.b.val raad.b.val rpt.b.val rrand.b.val)
        (fun q v => q.1.b.val = v.1.val ∧ q.2.b.val = v.2) ⦄ := by
  unfold Ref.HpkeSeal
  apply spec_bind (ref_setup_base_s_spec a rpkR rinfo rrand hpk hrand hinfo); intro r hr
  rw [sealBase_eq, ← ha]
  rcases ho : setupBaseS (refAead a) ⟨rpkR.b.val, hpk⟩ rinfo.b.val rrand.b.val with _ | ⟨enc, x⟩
  · rw [ho] at hr; obtain ⟨e, rfl⟩ := hr
    simp [core.result.Result.Insts.CoreOpsTry.branch, Agrees,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
  · rw [ho] at hr; obtain ⟨⟨qenc, key, nonce, sq, ex⟩, rfl, h1, h2⟩ := hr
    have hwf := setupBaseS_wf ho
    rw [ha] at hwf
    simp only [refCtx] at h2; subst h2
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
    apply spec_bind (ref_aead_seal m a ha key nonce raad rpt hwf.1.1
      (by rw [hwf.1.2.1]; rfl) hpt)
    intro r1 hr1
    cases hc : Shared.aeadSeal m key.b.val nonce.b.val raad.b.val rpt.b.val with
    | none =>
      rw [hc] at hr1; obtain ⟨e, rfl⟩ := hr1
      simp [core.result.Result.Insts.CoreOpsTry.branch, Agrees, hc,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
    | some c =>
      rw [hc] at hr1; obtain ⟨v, rfl, hv⟩ := hr1
      simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, spec_ok, Agrees, hc,
        Option.bind_some, Option.map_some]
      exact ⟨_, rfl, h1, hv⟩

/-- The reference `HpkeOpen` in base mode agrees with `openBase`.

Premises:
* AEAD: `a` is a reference AEAD with `refAead a = .seal m`.
* Inputs: the optional arguments are `none`.
* Lengths: `|enc| = 32`, `|skR| = 32` and `200 + |info| ≤ Usize.max`.

Conclusion: the reference `HpkeOpen` in base mode for DHKEM(X25519, HKDF-SHA256), HKDF-SHA256
and `a` agrees with `openBase m enc skR info aad ct`. If `openBase` is `some`, it returns `Ok`
with the same plaintext bytes. If `openBase` is `none`, it returns an error. -/
theorem ref_open_base_spec (m : Shared.Aead) (a : Ref.hpke_aead.AEAD) (ha : refAead a = .seal m)
    (renc rct rskR rinfo raad : Ref.hacspec_lib.Seq U8)
    (henc : renc.b.val.length = 32) (hsk : rskR.b.val.length = 32)
    (hinfo : 200 + rinfo.b.val.length ≤ Usize.max) :
    Ref.HpkeOpen (.mode_base, .DHKEM_X25519_HKDF_SHA256, .HKDF_SHA256, a) (renc, rct) rskR rinfo
        raad none none none ⦃ s =>
      Agrees s (openBase m ⟨renc.b.val, henc⟩ ⟨rskR.b.val, hsk⟩ rinfo.b.val raad.b.val rct.b.val)
        (fun q v => q.b.val = v) ⦄ := by
  unfold Ref.HpkeOpen
  apply spec_bind (ref_setup_base_r_spec a renc rskR rinfo henc hsk hinfo); intro r hr
  rw [openBase_eq, ← ha]
  rcases ho : setupBaseR (refAead a) ⟨renc.b.val, henc⟩ ⟨rskR.b.val, hsk⟩ rinfo.b.val with _ | x
  · rw [ho] at hr; obtain ⟨e, rfl⟩ := hr
    simp [core.result.Result.Insts.CoreOpsTry.branch, Agrees,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
  · rw [ho] at hr; obtain ⟨⟨key, nonce, sq, ex⟩, rfl, h2⟩ := hr
    have hwf := setupBaseR_wf ho
    rw [ha] at hwf
    simp only [refCtx] at h2; subst h2
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
    apply spec_bind (ref_aead_open m a ha key nonce raad rct hwf.1.1 (by rw [hwf.1.2.1]; rfl))
    intro r1 hr1
    cases hc : Shared.aeadOpen m key.b.val nonce.b.val raad.b.val rct.b.val with
    | none =>
      rw [hc] at hr1; obtain ⟨e, rfl⟩ := hr1
      simp [core.result.Result.Insts.CoreOpsTry.branch, Agrees, hc,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
    | some p =>
      rw [hc] at hr1; obtain ⟨v, rfl, hv⟩ := hr1
      simp [core.result.Result.Insts.CoreOpsTry.branch, Agrees, hc, hv]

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

/-! ### Real half -/

/-- hpke-rs `seal` in base mode agrees with `sealBase`.

Premises:
* Suite: `self` is in base mode with DHKEM(X25519, HKDF-SHA256), HKDF-SHA256 and an AEAD with
  `realAead self.aead_id = .seal m`.
* Provider: `inst` satisfies `SetupSpec`, and `SealIsShared` for that AEAD, `m` and the domain
  `D`. Its generator yields the 32 bytes `rand` from `self.prng`.
* Inputs: the optional arguments are `none`.
* Lengths: `|pkR| = 32`, `200 + |info| ≤ Usize.max`, `|info| ≤ maxInfoLen`,
  `|pt| + 16 ≤ Usize.max` and `D |aad| |pt|`.

Conclusion: hpke-rs `seal` agrees with `sealBase m pkR info aad pt rand`: it returns
`Ok (enc, ct)` with the same bytes when `sealBase` is `some (enc, ct)`, and an error when it
is `none`. -/
theorem real_seal_base_spec {C P E1 E2 : Type} (inst : Real.hpke_rs_crypto.HpkeCrypto C P E1 E2)
    (self : Real.Hpke C P E1 E2) (hm : self.mode = .Base) (hkem : self.kem_id = .DhKem25519)
    (hkdf : self.kdf_id = .HkdfSha256) (m : Shared.Aead) (hma : realAead self.aead_id = .seal m)
    (D : AeadDomain) (hS : SetupSpec inst) (hseal : SealIsShared inst self.aead_id m D)
    (rand : List U8) (hR : RngYields inst self.prng rand)
    (pkR : Real.HpkePublicKey) (info aad pt : Slice U8) (hpkR : pkR.value.val.length = 32)
    (hinfo : 200 + info.val.length ≤ Usize.max) (hinfo' : info.val.length ≤ maxInfoLen)
    (hpt : pt.val.length + 16 ≤ Usize.max) (hD : D aad.val.length pt.val.length) :
    Real.Hpke.seal inst self pkR info aad pt none none none ⦃ r =>
      Agrees r.1 (sealBase m ⟨pkR.value.val, hpkR⟩ info.val aad.val pt.val rand)
        (fun a v => a.1.val = v.1.val ∧ a.2.val = v.2) ⦄ := by
  unfold Real.Hpke.seal
  apply spec_bind (real_setup_sender_spec inst self hm hkem hkdf hS rand hR pkR info
    hpkR hinfo hinfo')
  rintro ⟨r, self1⟩ hr
  rw [sealBase_eq, ← hma]
  rcases ho : setupBaseS (realAead self.aead_id) ⟨pkR.value.val, hpkR⟩ info.val rand with
    _ | ⟨enc, x⟩
  · rw [ho] at hr; obtain ⟨e, rfl⟩ := hr
    simp [core.result.Result.Insts.CoreOpsTry.branch, Agrees,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
  · rw [ho] at hr; obtain ⟨⟨venc, c⟩, rfl, h1, h2, -, -, -, h3⟩ := hr
    obtain ⟨⟨hk, hn, -, -⟩, hs⟩ := setupBaseS_wf ho
    subst h2
    change spec (Std.bind (ok (core.ops.control_flow.ControlFlow.Continue (venc, c))) _) _
    simp only [bind_ok]
    apply spec_bind (real_context_seal_zero inst hS.lengths m D c (by rw [h3]; exact hma)
      (by rw [h3]; exact hseal) hs (by rw [h3, stdNk_val _ .x25519]; exact hk)
      (by simp only [realCtx] at hn; rw [hn, hma]; rfl) aad pt hD hpt)
    rintro ⟨r1, c1⟩ hr1
    dsimp only at hr1
    cases hc : Shared.aeadSeal m c.key.val c.nonce.val aad.val pt.val with
    | none =>
      rw [hc] at hr1; obtain ⟨e, rfl⟩ := hr1
      simp [core.result.Result.Insts.CoreOpsTry.branch, Agrees, realCtx, hc,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
    | some w =>
      rw [hc] at hr1; obtain ⟨v, rfl, hv⟩ := hr1
      simp only [Agrees, realCtx, hc, Option.bind_some, Option.map_some]
      change spec (Std.bind (ok (core.ops.control_flow.ControlFlow.Continue v)) _) _
      simp only [bind_ok, spec_ok]
      exact ⟨_, rfl, h1, hv⟩

/-- hpke-rs `open` in base mode agrees with `openBase`.

Premises:
* Suite: `self` is in base mode with DHKEM(X25519, HKDF-SHA256), HKDF-SHA256 and an AEAD with
  `realAead self.aead_id = .seal m`.
* Provider: `inst` satisfies `SetupSpec`, and `OpenIsShared` for that AEAD, `m` and the domain
  `D`.
* Inputs: the optional arguments are `none`.
* Lengths: `|enc| = 32`, `|skR| = 32`, `200 + |info| ≤ Usize.max`, `|info| ≤ maxInfoLen` and
  `D |aad| (|ct| - 16)`.

Conclusion: hpke-rs `open` agrees with `openBase m enc skR info aad ct`: it returns `Ok` with
the same plaintext bytes when `openBase` is `some`, and an error when it is `none`. -/
theorem real_open_base_spec {C P E1 E2 : Type} (inst : Real.hpke_rs_crypto.HpkeCrypto C P E1 E2)
    (self : Real.Hpke C P E1 E2) (hm : self.mode = .Base) (hkem : self.kem_id = .DhKem25519)
    (hkdf : self.kdf_id = .HkdfSha256) (m : Shared.Aead) (hma : realAead self.aead_id = .seal m)
    (D : AeadDomain) (hS : SetupSpec inst) (hopen : OpenIsShared inst self.aead_id m D)
    (enc : Slice U8) (skR : Real.HpkePrivateKey) (info aad ct : Slice U8)
    (henc : enc.val.length = 32) (hsk : skR.value.val.length = 32)
    (hinfo : 200 + info.val.length ≤ Usize.max) (hinfo' : info.val.length ≤ maxInfoLen)
    (hD : D aad.val.length (ct.val.length - 16)) :
    Real.Hpke.open inst self enc skR info aad ct none none none ⦃ r =>
      Agrees r (openBase m ⟨enc.val, henc⟩ ⟨skR.value.val, hsk⟩ info.val aad.val ct.val)
        (fun a v => a.val = v) ⦄ := by
  unfold Real.Hpke.open
  apply spec_bind (real_setup_receiver_spec inst self hm hkem hkdf hS enc skR info
    henc hsk hinfo hinfo')
  intro r hr
  rw [openBase_eq, ← hma]
  rcases ho : setupBaseR (realAead self.aead_id) ⟨enc.val, henc⟩ ⟨skR.value.val, hsk⟩ info.val with
    _ | x
  · rw [ho] at hr; obtain ⟨e, rfl⟩ := hr
    simp [core.result.Result.Insts.CoreOpsTry.branch, Agrees,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
  · rw [ho] at hr; obtain ⟨c, rfl, h2, -, -, -, h3⟩ := hr
    obtain ⟨⟨hk, hn, -, -⟩, hs⟩ := setupBaseR_wf ho
    subst h2
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
    apply spec_bind (real_context_open_zero inst hS.lengths m D c (by rw [h3]; exact hma)
      (by rw [h3]; exact hopen) hs (by rw [h3, stdNk_val _ .x25519]; exact hk)
      (by simp only [realCtx] at hn; rw [hn, hma]; rfl) aad ct hD)
    rintro ⟨r1, c1⟩ hr1
    dsimp only at hr1
    cases hc : Shared.aeadOpen m c.key.val c.nonce.val aad.val ct.val with
    | none =>
      rw [hc] at hr1; obtain ⟨e, rfl⟩ := hr1
      simp [Agrees, realCtx, hc]
    | some w =>
      rw [hc] at hr1; obtain ⟨v, rfl, hv⟩ := hr1
      simp [Agrees, realCtx, hc, hv]

/-! ### Export-only AEAD -/

/-- The reference `HpkeSeal` returns an error for the export-only AEAD.

Premises:
* Inputs: the call gets no PSK, no PSK id and no sender key (`none`).
* Lengths: `|pkR| = 32`, `19 + |rrand| ≤ Usize.max` and `200 + |info| ≤ Usize.max`.

Conclusion: the reference `HpkeSeal` in base mode for DHKEM(X25519, HKDF-SHA256), HKDF-SHA256
and the export-only AEAD returns an error. -/
theorem ref_seal_export_only (rpkR rinfo raad rpt rrand : Ref.hacspec_lib.Seq U8)
    (hpk : rpkR.b.val.length = 32) (hrand : 19 + rrand.b.val.length ≤ Usize.max)
    (hinfo : 200 + rinfo.b.val.length ≤ Usize.max) :
    Ref.HpkeSeal (.mode_base, .DHKEM_X25519_HKDF_SHA256, .HKDF_SHA256, .Export_only) rpkR rinfo
        raad rpt none none none rrand ⦃ s => ∃ e, s = .Err e ⦄ := by
  unfold Ref.HpkeSeal
  apply spec_bind (ref_setup_base_s_spec .Export_only rpkR rinfo rrand hpk hrand hinfo)
  intro r hr
  cases ho : setupBaseS (refAead .Export_only) ⟨rpkR.b.val, hpk⟩ rinfo.b.val rrand.b.val with
  | none =>
    rw [ho] at hr; obtain ⟨e, rfl⟩ := hr
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
  | some v =>
    rw [ho] at hr; obtain ⟨⟨qenc, key, nonce, sq, ex⟩, rfl, -⟩ := hr
    simp [core.result.Result.Insts.CoreOpsTry.branch, Ref.hpke_aead.AeadSeal,
      Ref.hpke_aead.alg_for_aead,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]

/-- The reference `HpkeOpen` returns an error for the export-only AEAD.

Premises:
* Inputs: the call gets no PSK, no PSK id and no sender key (`none`).
* Lengths: `|enc| = 32`, `|skR| = 32` and `200 + |info| ≤ Usize.max`.

Conclusion: the reference `HpkeOpen` in base mode for DHKEM(X25519, HKDF-SHA256), HKDF-SHA256
and the export-only AEAD returns an error. -/
theorem ref_open_export_only (renc rct rskR rinfo raad : Ref.hacspec_lib.Seq U8)
    (henc : renc.b.val.length = 32) (hsk : rskR.b.val.length = 32)
    (hinfo : 200 + rinfo.b.val.length ≤ Usize.max) :
    Ref.HpkeOpen (.mode_base, .DHKEM_X25519_HKDF_SHA256, .HKDF_SHA256, .Export_only) (renc, rct)
        rskR rinfo raad none none none ⦃ s => ∃ e, s = .Err e ⦄ := by
  unfold Ref.HpkeOpen
  apply spec_bind (ref_setup_base_r_spec .Export_only renc rskR rinfo henc hsk hinfo)
  intro r hr
  cases ho : setupBaseR (refAead .Export_only) ⟨renc.b.val, henc⟩ ⟨rskR.b.val, hsk⟩ rinfo.b.val with
  | none =>
    rw [ho] at hr; obtain ⟨e, rfl⟩ := hr
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
  | some v =>
    rw [ho] at hr; obtain ⟨⟨key, nonce, sq, ex⟩, rfl, -⟩ := hr
    simp [core.result.Result.Insts.CoreOpsTry.branch, Ref.hpke_aead.AeadOpen,
      Ref.hpke_aead.alg_for_aead,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]

/-- If the AEAD of the context `c` is `HpkeExport`, then `Context::seal` returns
`Err InvalidConfig` and the context `c` unchanged. -/
theorem real_context_seal_export {C P E1 E2 : Type} (inst : Real.hpke_rs_crypto.HpkeCrypto C P E1 E2)
    (c : Real.Context C P E1 E2) (hx : c.hpke.aead_id = .HpkeExport) (aad pt : Slice U8) :
    Real.Context.seal inst c aad pt = ok (.Err .InvalidConfig, c) := by
  unfold Real.Context.seal
  rw [hx, show Real.hpke_rs_crypto.types.AeadAlgorithm.Insts.CoreCmpPartialEqAeadAlgorithm.eq
    .HpkeExport .HpkeExport = ok true from rfl, bind_ok]
  rfl

/-- If the AEAD of the context `c` is `HpkeExport`, then `Context::open` returns
`Err InvalidConfig` and the context `c` unchanged. -/
theorem real_context_open_export {C P E1 E2 : Type} (inst : Real.hpke_rs_crypto.HpkeCrypto C P E1 E2)
    (c : Real.Context C P E1 E2) (hx : c.hpke.aead_id = .HpkeExport) (aad ct : Slice U8) :
    Real.Context.open inst c aad ct = ok (.Err .InvalidConfig, c) := by
  unfold Real.Context.open
  rw [hx, show Real.hpke_rs_crypto.types.AeadAlgorithm.Insts.CoreCmpPartialEqAeadAlgorithm.eq
    .HpkeExport .HpkeExport = ok true from rfl, bind_ok]
  rfl

/-- hpke-rs `seal` returns an error for the export-only AEAD.

Premises:
* Suite: `self` is in base mode with DHKEM(X25519, HKDF-SHA256), HKDF-SHA256 and the
  export-only AEAD.
* Provider: `inst` satisfies `SetupSpec`. Its generator yields the 32 bytes `rand` from
  `self.prng`.
* Inputs: the call gets no PSK, no PSK id and no sender key (`none`).
* Lengths: `|pkR| = 32`, `200 + |info| ≤ Usize.max` and `|info| ≤ maxInfoLen`.

Conclusion: hpke-rs `seal` returns an error. -/
theorem real_seal_export_only {C P E1 E2 : Type} (inst : Real.hpke_rs_crypto.HpkeCrypto C P E1 E2)
    (self : Real.Hpke C P E1 E2) (hm : self.mode = .Base) (hkem : self.kem_id = .DhKem25519)
    (hkdf : self.kdf_id = .HkdfSha256) (hx : self.aead_id = .HpkeExport) (hS : SetupSpec inst)
    (rand : List U8) (hR : RngYields inst self.prng rand)
    (pkR : Real.HpkePublicKey) (info aad pt : Slice U8) (hpkR : pkR.value.val.length = 32)
    (hinfo : 200 + info.val.length ≤ Usize.max) (hinfo' : info.val.length ≤ maxInfoLen) :
    Real.Hpke.seal inst self pkR info aad pt none none none ⦃ r => ∃ e, r.1 = .Err e ⦄ := by
  unfold Real.Hpke.seal
  apply spec_bind (real_setup_sender_spec inst self hm hkem hkdf hS rand hR pkR info
    hpkR hinfo hinfo')
  rintro ⟨r, self1⟩ hr
  cases ho : setupBaseS (realAead self.aead_id) ⟨pkR.value.val, hpkR⟩ info.val rand with
  | none =>
    rw [ho] at hr; obtain ⟨e, rfl⟩ := hr
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
  | some v =>
    rw [ho] at hr; obtain ⟨⟨venc, c⟩, rfl, -, -, -, -, -, h3⟩ := hr
    change spec (Std.bind (ok (core.ops.control_flow.ControlFlow.Continue (venc, c))) _) _
    simp [real_context_seal_export inst c (h3.trans hx), core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]

/-- hpke-rs `open` returns an error for the export-only AEAD.

Premises:
* Suite: `self` is in base mode with DHKEM(X25519, HKDF-SHA256), HKDF-SHA256 and the
  export-only AEAD.
* Provider: `inst` satisfies `SetupSpec`.
* Inputs: the call gets no PSK, no PSK id and no sender key (`none`).
* Lengths: `|enc| = 32`, `|skR| = 32`, `200 + |info| ≤ Usize.max` and `|info| ≤ maxInfoLen`.

Conclusion: hpke-rs `open` returns an error. -/
theorem real_open_export_only {C P E1 E2 : Type} (inst : Real.hpke_rs_crypto.HpkeCrypto C P E1 E2)
    (self : Real.Hpke C P E1 E2) (hm : self.mode = .Base) (hkem : self.kem_id = .DhKem25519)
    (hkdf : self.kdf_id = .HkdfSha256) (hx : self.aead_id = .HpkeExport) (hS : SetupSpec inst)
    (enc : Slice U8) (skR : Real.HpkePrivateKey) (info aad ct : Slice U8)
    (henc : enc.val.length = 32) (hsk : skR.value.val.length = 32)
    (hinfo : 200 + info.val.length ≤ Usize.max) (hinfo' : info.val.length ≤ maxInfoLen) :
    Real.Hpke.open inst self enc skR info aad ct none none none ⦃ r => ∃ e, r = .Err e ⦄ := by
  unfold Real.Hpke.open
  apply spec_bind (real_setup_receiver_spec inst self hm hkem hkdf hS enc skR info
    henc hsk hinfo hinfo')
  intro r hr
  cases ho : setupBaseR (realAead self.aead_id) ⟨enc.val, henc⟩ ⟨skR.value.val, hsk⟩ info.val with
  | none =>
    rw [ho] at hr; obtain ⟨e, rfl⟩ := hr
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
  | some v =>
    rw [ho] at hr; obtain ⟨c, rfl, -, -, -, -, h3⟩ := hr
    simp [real_context_open_export inst c (h3.trans hx), core.result.Result.Insts.CoreOpsTry.branch]

/-! ### The relational seal and open theorems, as corollaries -/

/-- Single-shot seal in base mode: hpke-rs `seal` refines hpke-spec `HpkeSeal`.

Premises:
* Suite: `self` is in base mode with DHKEM(X25519, HKDF-SHA256), HKDF-SHA256 and an AEAD with
  `realAead self.aead_id = .seal m`. The reference AEAD `a` satisfies `AeadRel a self.aead_id`.
* Provider: `inst` satisfies `SetupSpec`, and `SealIsShared` for that AEAD, `m` and the domain
  `D`. Its generator yields the 32 bytes `rand` from `self.prng`.
* Inputs: both sides get the same `pkR`, `info`, `aad` and `pt`, and no PSK, no PSK id and
  no sender key (`none`). The reference randomness is `rand`.
* Lengths: `|pkR| = 32`, `200 + |info| ≤ Usize.max`, `|info| ≤ maxInfoLen`,
  `|pt| + 16 ≤ Usize.max` and `D |aad| |pt|`.

Conclusion: hpke-rs `seal` and hpke-spec `HpkeSeal` both return, and their results satisfy
`SealRel`. Either both give the same `enc` and the same ciphertext, or both give an error. -/
theorem seal_base_refines {C P E1 E2 : Type} (inst : Real.hpke_rs_crypto.HpkeCrypto C P E1 E2)
    (self : Real.Hpke C P E1 E2) (hm : self.mode = .Base) (hkem : self.kem_id = .DhKem25519)
    (hkdf : self.kdf_id = .HkdfSha256) (m : Shared.Aead) (hma : realAead self.aead_id = .seal m)
    (D : AeadDomain) (hS : SetupSpec inst) (hseal : SealIsShared inst self.aead_id m D)
    (rand : List U8) (hR : RngYields inst self.prng rand)
    (a : Ref.hpke_aead.AEAD) (ha : AeadRel a self.aead_id)
    (pkR : Real.HpkePublicKey) (info aad pt : Slice U8)
    (rpkR rinfo raad rpt rrand : Ref.hacspec_lib.Seq U8)
    (h1 : rpkR.b.val = pkR.value.val) (h2 : rinfo.b.val = info.val) (h3 : raad.b.val = aad.val)
    (h4 : rpt.b.val = pt.val) (h5 : rrand.b.val = rand)
    (hpkR : pkR.value.val.length = 32)
    (hinfo : 200 + info.val.length ≤ Usize.max) (hinfo' : info.val.length ≤ maxInfoLen)
    (hpt : pt.val.length + 16 ≤ Usize.max) (hD : D aad.val.length pt.val.length) :
    rel (Real.Hpke.seal inst self pkR info aad pt none none none)
      (Ref.HpkeSeal (.mode_base, .DHKEM_X25519_HKDF_SHA256, .HKDF_SHA256, a) rpkR rinfo raad rpt
        none none none rrand)
      (fun r s => SealRel r.1 s) := by
  have hrpk : rpkR.b.val.length = 32 := by rw [h1, hpkR]
  have hrand : 19 + rrand.b.val.length ≤ Usize.max := by rw [h5, hR.1]; scalar_tac
  apply rel_of_specs
    (real_seal_base_spec inst self hm hkem hkdf m hma D hS hseal rand hR pkR info aad pt hpkR hinfo
      hinfo' hpt hD)
    (ref_seal_base_spec m a (by rw [← ha.realAead, hma]) rpkR rinfo raad rpt rrand hrpk hrand
      (by rw [h2]; exact hinfo) (by rw [h4]; exact hpt))
  intro r s hr hs
  have hk : (⟨rpkR.b.val, hrpk⟩ : Shared.B32) = ⟨pkR.value.val, hpkR⟩ := Subtype.ext h1
  rw [hk, h2, h3, h4, h5] at hs
  unfold SealRel
  cases ho : sealBase m ⟨pkR.value.val, hpkR⟩ info.val aad.val pt.val rand with
  | none =>
    rw [ho] at hr hs
    obtain ⟨e, he⟩ := hr; obtain ⟨e', he'⟩ := hs
    exact Or.inr ⟨⟨e, he⟩, ⟨e', he'⟩⟩
  | some v =>
    rw [ho] at hr hs
    obtain ⟨x, hx, hx1, hx2⟩ := hr; obtain ⟨y, hy, hy1, hy2⟩ := hs
    exact Or.inl ⟨x, y, hx, hy, hx1.trans hy1.symm, hx2.trans hy2.symm⟩

/-- Single-shot open in base mode: hpke-rs `open` refines hpke-spec `HpkeOpen`.

Premises:
* Suite: `self` is in base mode with DHKEM(X25519, HKDF-SHA256), HKDF-SHA256 and an AEAD with
  `realAead self.aead_id = .seal m`. The reference AEAD `a` satisfies `AeadRel a self.aead_id`.
* Provider: `inst` satisfies `SetupSpec`, and `OpenIsShared` for that AEAD, `m` and the domain
  `D`.
* Inputs: both sides get the same `enc`, `ct`, `skR`, `info` and `aad`, and no PSK, no PSK id
  and no sender key (`none`).
* Lengths: `|enc| = 32`, `|skR| = 32`, `200 + |info| ≤ Usize.max`, `|info| ≤ maxInfoLen` and
  `D |aad| (|ct| - 16)`.

Conclusion: hpke-rs `open` and hpke-spec `HpkeOpen` both return, and their results satisfy
`OpenRel`: the same plaintext, or an error on both sides. -/
theorem open_base_refines {C P E1 E2 : Type} (inst : Real.hpke_rs_crypto.HpkeCrypto C P E1 E2)
    (self : Real.Hpke C P E1 E2) (hm : self.mode = .Base) (hkem : self.kem_id = .DhKem25519)
    (hkdf : self.kdf_id = .HkdfSha256) (m : Shared.Aead) (hma : realAead self.aead_id = .seal m)
    (D : AeadDomain) (hS : SetupSpec inst) (hopen : OpenIsShared inst self.aead_id m D)
    (a : Ref.hpke_aead.AEAD) (ha : AeadRel a self.aead_id)
    (enc : Slice U8) (skR : Real.HpkePrivateKey) (info aad ct : Slice U8)
    (renc rct rskR rinfo raad : Ref.hacspec_lib.Seq U8)
    (h1 : renc.b.val = enc.val) (h2 : rct.b.val = ct.val) (h3 : rskR.b.val = skR.value.val)
    (h4 : rinfo.b.val = info.val) (h5 : raad.b.val = aad.val)
    (henc : enc.val.length = 32) (hsk : skR.value.val.length = 32)
    (hinfo : 200 + info.val.length ≤ Usize.max) (hinfo' : info.val.length ≤ maxInfoLen)
    (hD : D aad.val.length (ct.val.length - 16)) :
    rel (Real.Hpke.open inst self enc skR info aad ct none none none)
      (Ref.HpkeOpen (.mode_base, .DHKEM_X25519_HKDF_SHA256, .HKDF_SHA256, a) (renc, rct) rskR
        rinfo raad none none none)
      OpenRel := by
  have hrenc : renc.b.val.length = 32 := by rw [h1, henc]
  have hrsk : rskR.b.val.length = 32 := by rw [h3, hsk]
  apply rel_of_specs
    (real_open_base_spec inst self hm hkem hkdf m hma D hS hopen enc skR info aad ct henc hsk hinfo
      hinfo' hD)
    (ref_open_base_spec m a (by rw [← ha.realAead, hma]) renc rct rskR rinfo raad hrenc hrsk
      (by rw [h4]; exact hinfo))
  intro r s hr hs
  have he : (⟨renc.b.val, hrenc⟩ : Shared.B32) = ⟨enc.val, henc⟩ := Subtype.ext h1
  have hk : (⟨rskR.b.val, hrsk⟩ : Shared.B32) = ⟨skR.value.val, hsk⟩ := Subtype.ext h3
  rw [he, hk, h2, h4, h5] at hs
  unfold OpenRel
  cases ho : openBase m ⟨enc.val, henc⟩ ⟨skR.value.val, hsk⟩ info.val aad.val ct.val with
  | none =>
    rw [ho] at hr hs
    obtain ⟨e, he⟩ := hr; obtain ⟨e', he'⟩ := hs
    exact Or.inr ⟨⟨e, he⟩, ⟨e', he'⟩⟩
  | some v =>
    rw [ho] at hr hs
    obtain ⟨x, hx, hx1⟩ := hr; obtain ⟨y, hy, hy1⟩ := hs
    exact Or.inl ⟨x, y, hx, hy, hx1.trans hy1.symm⟩

end Sim
