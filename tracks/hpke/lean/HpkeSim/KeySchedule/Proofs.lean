/-
Copyright (c) 2026 Beneficial AI Foundation. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Beneficial AI Foundation
-/

module

public import HpkeSim.KeySchedule.Lemmas
public import HpkeSim.RefPure
public import HpkeSim.KeySchedule.SpecDefs
import all Aeneas.Std.String

/-!
# Key schedule: proofs

The base-mode key schedule of each program against `Sim.RefPure.keyScheduleBase`, the pure
form of the hpke-spec `KeySchedule`: one unary theorem per side. The relational theorems of the
key schedule follow as corollaries through `rel_of_specs`.
-/

@[expose] public section
open Aeneas Aeneas.Std Result WP
set_option linter.unusedSimpArgs false

namespace Sim
open Sim.RefPure

/-! ### Identifiers and contexts as spec values -/

/-- If `KemRel k rk`, the real KEM `rk` has a spec KEM, and it is the spec KEM of the
reference KEM `k`: `realKem rk = some (refKem k)`. -/
theorem KemRel.realKem {k rk} (h : KemRel k rk) : Sim.realKem rk = some (refKem k) := by
  cases h <;> rfl

/-- If `AeadRel a ra`, the real AEAD `ra` and the reference AEAD `a` have the same spec AEAD:
`realAead ra = refAead a`. -/
theorem AeadRel.realAead {a ra} (h : AeadRel a ra) : Sim.realAead ra = refAead a := by
  cases h <;> rfl

/-- Every reference AEAD `a` has a real AEAD `ra` with `AeadRel a ra`. -/
theorem AeadRel.exists_real (a : Ref.hpke_aead.AEAD) : ∃ ra, AeadRel a ra := by
  cases a
  exacts [⟨_, .aes128⟩, ⟨_, .aes256⟩, ⟨_, .chacha⟩, ⟨_, .export⟩]

/-- If the real KEM `rk` has the spec KEM `kem`, then a reference KEM `k` exists with
`KemRel k rk` and `refKem k = kem`. -/
theorem KemRel.exists_ref {rk kem} (h : Sim.realKem rk = some kem) :
    ∃ k, KemRel k rk ∧ refKem k = kem := by
  cases rk <;> simp [Sim.realKem] at h <;> subst h
  exacts [⟨_, .p256, rfl⟩, ⟨_, .p384, rfl⟩, ⟨_, .p521, rfl⟩, ⟨_, .x25519, rfl⟩, ⟨_, .x448, rfl⟩]

/-- If a real context `c` and a reference context `t` have the same spec context,
`realCtx c = refCtx t`, then `CtxRel c t`. -/
theorem CtxRel.of_eq {C P E1 E2 : Type} {c : Real.Context C P E1 E2}
    {t : Ref.hacspec_lib.Seq U8 × Ref.hacspec_lib.Seq U8 × U64 × Ref.hacspec_lib.Seq U8}
    (h : realCtx c = refCtx t) : CtxRel c t := by
  simp only [realCtx, refCtx, Ctx.mk.injEq] at h
  exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2⟩

/-! ### Bytes -/

/-- The big-endian bytes `be16 y` of a `U16` value `y` are `I2OSP(y, 2)`. -/
theorem be16_eq_i2osp (y : U16) : be16 y = i2osp y.val 2 := by
  simp only [be16, BitVec.toBEBytes, i2osp]
  rw [BitVec.toLEBytes, BitVec.toLEBytes, BitVec.toLEBytes]
  simp [byte]
  show _ = BitVec.ofNat 8 (y.bv.toNat / 256)
  apply BitVec.eq_of_toNat_eq
  simp [Nat.shiftRight_eq_div_pow]

/-- If `x < 2^16`, the big-endian bytes of `x` cast to `U16` are `I2OSP(x, 2)`. -/
theorem be16_cast (x : Usize) (h : x.val < 2 ^ 16) :
    be16 (UScalar.cast .U16 x) = i2osp x.val 2 := by
  rw [be16_eq_i2osp]
  congr 1
  simp [UScalar.cast_val_eq]; omega

/-- `hpkeV1` is the ASCII encoding of `"HPKE-v1"`. -/
theorem hpkeV1_eq : hpkeV1 = ascii "HPKE-v1" := by rw [ascii_hpkeV1]; rfl
/-- The label `lPskIdHash` is the ASCII encoding of `"psk_id_hash"`. -/
theorem lPskIdHash_eq : lPskIdHash = ascii "psk_id_hash" := by rw [ascii_pskIdHash]; rfl
/-- The label `lInfoHash` is the ASCII encoding of `"info_hash"`. -/
theorem lInfoHash_eq : lInfoHash = ascii "info_hash" := by rw [ascii_infoHash]; rfl
/-- The label `lSecret` is the ASCII encoding of `"secret"`. -/
theorem lSecret_eq : lSecret = ascii "secret" := by rw [ascii_secret]; rfl
/-- The label `lKey` is the ASCII encoding of `"key"`. -/
theorem lKey_eq : lKey = ascii "key" := by rw [ascii_key]; rfl
/-- The label `lBaseNonce` is the ASCII encoding of `"base_nonce"`. -/
theorem lBaseNonce_eq : lBaseNonce = ascii "base_nonce" := by rw [ascii_baseNonce]; rfl
/-- The label `lExp` is the ASCII encoding of `"exp"`. -/
theorem lExp_eq : lExp = ascii "exp" := by rw [ascii_exp]; rfl

/-- Take any KEM `k` and AEAD `a`, with the KDF HKDF-SHA256. Then the reference suite id bytes
`suiteBytes k HKDF_SHA256 a` equal `Suite.id` of the spec suite of `k` and `a`:
`"HPKE" ‖ I2OSP(kem_id, 2) ‖ I2OSP(kdf_id, 2) ‖ I2OSP(aead_id, 2)`. -/
theorem suiteBytes_eq (k : Ref.hpke_kem.KEM) (a : Ref.hpke_aead.AEAD) :
    suiteBytes k .HKDF_SHA256 a = Suite.id ⟨refKem k, refAead a⟩ := by
  cases k <;> cases a <;>
    simp [suiteBytes, be16_eq_i2osp, Suite.id, refKem, refAead, KemId.code, AeadId.code,
      kdfCode, refKemU16, refKdfU16, refAeadU16, hpkeStr, ascii_hpke]

/-- For every real AEAD `ra` and spec KEM `kem`, `stdNk ra` equals `Nk` of the suite
`(kem, realAead ra)`. -/
theorem stdNk_val (ra) (kem : KemId) : (stdNk ra).val = Suite.Nk ⟨kem, Sim.realAead ra⟩ := by
  cases ra <;> simp [stdNk, Suite.Nk, Sim.realAead]

/-- For every real AEAD `ra` and spec KEM `kem`, `stdNn ra` equals `Nn` of the suite
`(kem, realAead ra)`. -/
theorem stdNn_val (ra) (kem : KemId) : (stdNn ra).val = Suite.Nn ⟨kem, Sim.realAead ra⟩ := by
  cases ra <;> simp [stdNn, Suite.Nn, Sim.realAead]

/-- The spec `LabeledExtract` is HKDF-SHA256 Extract on the labeled input:
```text
labeledExtract(sid, salt, label, ikm) = Extract(salt, "HPKE-v1" ‖ sid ‖ label ‖ ikm)
```
-/
theorem labeledExtract_eq (sid salt label ikm : List U8) :
    labeledExtract sid salt label ikm = (Shared.extract .sha256 salt (hpkeV1 ++ sid ++ label ++ ikm)).val := by
  rw [labeledExtract, hpkeV1_eq]

/-- Let `L ≤ 8160`. If HKDF-SHA256 Expand of `prk` with the info
`I2OSP(L, 2) ‖ "HPKE-v1" ‖ sid ‖ label ‖ info` and the length `L` returns `v`, then
`labeledExpand sid prk label info L` has the bytes of `v`. -/
theorem labeledExpand_of_expand {sid prk label info : List U8} {L : Nat} {hL : L ≤ 8160}
    {v : alloc.vec.Vec U8}
    (h : Shared.expand .sha256 prk (i2osp L 2 ++ hpkeV1 ++ sid ++ label ++ info) L = some v) :
    (labeledExpand sid prk label info L hL).val = v.val := by
  have := Shared.expand_eq_expandL .sha256 prk (i2osp L 2 ++ hpkeV1 ++ sid ++ label ++ info) L hL
  rw [h] at this
  simp only [Option.map_some, Option.some.injEq] at this
  rw [this, labeledExpand, hpkeV1_eq]

/-- Let `L ≤ 255 * 32` and let `x` be the closed form of a reference `LabeledExpand` result:
`Ok {b := v}` if HKDF-SHA256 Expand returns `v`, and `Err CryptoError` if it fails. Then
Expand returns some `v`, and `x = Ok {b := v}`. -/
theorem ref_expand_ok {prk info : List U8} {L : Nat}
    {x : core.result.Result (Ref.hacspec_lib.Seq U8) Ref.hpke_errors.HpkeError}
    (hx : x = match Shared.expand .sha256 prk info L with
      | some v => .Ok { b := v }
      | none => .Err .CryptoError) (hL : L ≤ 255 * 32) :
    ∃ v, Shared.expand .sha256 prk info L = some v ∧ x = .Ok { b := v } := by
  rcases h : Shared.expand .sha256 prk info L with _ | v
  · exact absurd h (Shared.expand_ne_none _ _ _ _ hL)
  · rw [h] at hx; exact ⟨v, rfl, hx⟩

/-- Let `L ≤ 255 * 32` and let `r` be a real `labeled_expand` result that is `Ok v` if
HKDF-SHA256 Expand returns `v`, and an error if it fails. Then Expand returns some `v`, and
`r = Ok v`. -/
theorem real_expand_ok {prk info : List U8} {L : Nat}
    {r : core.result.Result (alloc.vec.Vec U8) Real.hpke_rs_crypto.error.Error}
    (hr : match Shared.expand .sha256 prk info L with
      | some v => r = .Ok v
      | none => ∃ e, r = .Err e) (hL : L ≤ 255 * 32) :
    ∃ v, Shared.expand .sha256 prk info L = some v ∧ r = .Ok v := by
  rcases h : Shared.expand .sha256 prk info L with _ | v
  · exact absurd h (Shared.expand_ne_none _ _ _ _ hL)
  · rw [h] at hr; exact ⟨v, rfl, hr⟩

/-! ### Reference half -/

/-- The reference `KeySchedule` in base mode agrees with the spec `keyScheduleBase`.

Premises:
* Suite: the KDF `d` is HKDF-SHA256.
* Inputs: `rpsk` and `rpsk_id` are empty.
* Lengths: `200 + len(rinfo) ≤ Usize.max`.

Conclusion: the reference `KeySchedule` in base mode, for the KEM `k` and the AEAD `a`,
succeeds and returns `Ok t` with `refCtx t = keyScheduleBase (refKem k, refAead a) rss rinfo`.
-/
theorem ref_key_schedule_base_spec (k : Ref.hpke_kem.KEM) (d : Ref.hpke_kdf.KDF)
    (a : Ref.hpke_aead.AEAD) (hS : d = .HKDF_SHA256)
    (rss rinfo rpsk rpsk_id : Ref.hacspec_lib.Seq U8)
    (hrpsk : rpsk.b.val = []) (hrpsk_id : rpsk_id.b.val = [])
    (hinfo : 200 + rinfo.b.val.length ≤ Usize.max) :
    Ref.KeySchedule (.mode_base, k, d, a) rss rinfo rpsk rpsk_id ⦃ s =>
      ∃ t, s = .Ok t ∧ refCtx t = keyScheduleBase ⟨refKem k, refAead a⟩ rss.b.val rinfo.b.val ⦄ := by
  obtain ⟨ra, ha⟩ := AeadRel.exists_real a
  have hd : KdfIdRel d .HkdfSha256 := by subst hS; exact .sha256
  unfold Ref.KeySchedule
  apply spec_bind (ref_verify_base k d a rpsk rpsk_id hrpsk hrpsk_id); intro r hr; subst hr
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
  apply spec_bind (ref_suite_id .mode_base k d a); intro rs hrs
  apply spec_bind ref_empty_bytes; intro re hre
  apply spec_bind ref_psk_id_hash_label; intro l1 hl1
  apply spec_bind (ref_labeled_extract d hS rs re l1 rpsk_id
    (by simp [hrs, hl1, hrpsk_id, suiteBytes, hpkeStr, be16_length, lPskIdHash, hpkeV1]; scalar_tac))
  intro x1 hx1; subst hx1
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
  apply spec_bind ref_info_hash_label; intro l2 hl2
  apply spec_bind (ref_labeled_extract d hS rs re l2 rinfo
    (by simp [hrs, hl2, suiteBytes, hpkeStr, be16_length, lInfoHash, hpkeV1]; omega))
  intro x2 hx2; subst hx2
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
  apply spec_bind ref_mode_label_base; intro ml hml
  have hextR : ∀ (salt ikm : List U8), (Shared.extract (refHash d) salt ikm).val.length ≤ 64 := by
    intro salt ikm; rw [Shared.extract_length]; cases d <;> simp [refHash, Shared.hashLen]
  have hmax : (200 : Nat) ≤ Usize.max := by scalar_tac
  apply spec_bind (ref_concat_owned _ _ (by
    have := hextR re.b.val (hpkeV1 ++ rs.b.val ++ l1.b.val ++ rpsk_id.b.val)
    simp only [hml, List.length_singleton]; omega)); intro c1 hc1
  apply spec_bind (ref_concat_owned _ _ (by
    have := hextR re.b.val (hpkeV1 ++ rs.b.val ++ l1.b.val ++ rpsk_id.b.val)
    have := hextR re.b.val (hpkeV1 ++ rs.b.val ++ l2.b.val ++ rinfo.b.val)
    simp only [hc1, hml, List.length_append, List.length_singleton]; omega)); intro c2 hc2
  apply spec_bind ref_secret_label; intro l3 hl3
  apply spec_bind (ref_labeled_extract d hS rs rss l3 rpsk
    (by simp [hrs, hl3, hrpsk, suiteBytes, hpkeStr, be16_length, lSecret, hpkeV1]; omega))
  intro x3 hx3; subst hx3
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
  -- the `Sim.RefPure` values of the suite id, the context and the secret
  subst hS
  have hsid : rs.b.val = Suite.id ⟨refKem k, refAead a⟩ := by rw [hrs, suiteBytes_eq]
  have hctx : c2.b.val = [0#u8]
      ++ labeledExtract (Suite.id ⟨refKem k, refAead a⟩) [] (ascii "psk_id_hash") []
      ++ labeledExtract (Suite.id ⟨refKem k, refAead a⟩) [] (ascii "info_hash") rinfo.b.val := by
    rw [hc2, hc1, hml, hre, hl1, hl2, hrpsk_id, hsid, labeledExtract_eq, labeledExtract_eq,
      lPskIdHash_eq, lInfoHash_eq]
    rfl
  have hc2l : c2.b.val.length = 65 := by
    rw [hctx]; simp [labeledExtract_length]
  have hsec : (Shared.extract (refHash .HKDF_SHA256) rss.b.val
      (hpkeV1 ++ rs.b.val ++ l3.b.val ++ rpsk.b.val)).val =
      labeledExtract (Suite.id ⟨refKem k, refAead a⟩) rss.b.val (ascii "secret") [] := by
    rw [hsid, hl3, hrpsk, labeledExtract_eq, lSecret_eq]; rfl
  have hsl : rs.b.val.length = 10 := by simp [hrs, suiteBytes, hpkeStr, be16_length]
  -- key
  apply spec_bind ref_key_label; intro l4 hl4
  apply spec_bind (ref_Nk a _ ha); intro n4 hn4; subst hn4
  apply spec_bind (ref_labeled_expand _ rfl rs _ l4 c2 _ (stdNk_le _ _)
    (by simp [hsl, hl4, hc2l, lKey, hpkeV1]; omega))
  intro x4 hx4
  obtain ⟨v4, hv4, rfl⟩ := ref_expand_ok hx4 (by cases ra <;> simp [stdNk])
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
  -- base nonce
  apply spec_bind ref_base_nonce_label; intro l5 hl5
  apply spec_bind (ref_Nn a _ ha); intro n5 hn5; subst hn5
  apply spec_bind (ref_labeled_expand _ rfl rs _ l5 c2 _ (stdNn_le _ _)
    (by simp [hsl, hl5, hc2l, lBaseNonce, hpkeV1]; omega))
  intro x5 hx5
  obtain ⟨v5, hv5, rfl⟩ := ref_expand_ok hx5 (by cases ra <;> simp [stdNn])
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
  -- exporter secret
  apply spec_bind ref_exp_label; intro l6 hl6
  apply spec_bind (ref_Nh _ _ hd); intro n6 hn6; subst hn6
  apply spec_bind (ref_labeled_expand _ rfl rs _ l6 c2 _ (stdNh_le _ _)
    (by simp [hsl, hl6, hc2l, lExp, hpkeV1]; omega))
  intro x6 hx6
  obtain ⟨v6, hv6, rfl⟩ := ref_expand_ok (L := (stdNh .HkdfSha256).val) hx6 (by simp [stdNh])
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, spec_ok]
  refine ⟨_, rfl, ?_⟩
  simp only [hsec] at hv4 hv5 hv6
  simp only [hsid, hctx, hl4, hl5, hl6, lKey_eq, lBaseNonce_eq, lExp_eq] at hv4 hv5 hv6
  rw [be16_cast _ (by cases ra <;> simp [stdNk]), stdNk_val ra (refKem k), ha.realAead] at hv4
  rw [be16_cast _ (by cases ra <;> simp [stdNn]), stdNn_val ra (refKem k), ha.realAead] at hv5
  have e32 : (stdNh .HkdfSha256).val = 32 := by simp [stdNh]
  rw [be16_cast _ (by simp [stdNh]), e32] at hv6
  simp only [refCtx, keyScheduleBase, Ctx.mk.injEq]
  exact ⟨(labeledExpand_of_expand hv4).symm, (labeledExpand_of_expand hv5).symm, rfl,
    (labeledExpand_of_expand hv6).symm⟩

/-! ### Real half -/

/-- The real `Hpke.key_schedule` in base mode agrees with the spec `keyScheduleBase`, on the
HKDF domains `DX` and `DE`.

Premises:
* Mode and suite: `self` is in base mode with the KDF HKDF-SHA256 and a KEM whose spec KEM
  is `kem`.
* Provider: it computes HKDF-Extract with the shared model on the domain `DX` and
  HKDF-Expand on `DE`. It returns the RFC 9180 lengths (`LengthsStd`). It has a `prng` that
  succeeds.
* Domain: `DX` holds at the (salt length, input length) pairs `(1, 28)`,
  `(1, 26 + len(info))` and `(len(ss), 23)`. `DE` holds at every info length up to 200 with
  every output length up to 64.
* Inputs: `psk` and `psk_id` are empty.
* Lengths: `200 + len(info) ≤ Usize.max`.

Conclusion: the real `key_schedule` succeeds and returns `Ok c`, with
`realCtx c = keyScheduleBase (kem, realAead self.aead_id) ss info`. The context `realCtx c` is
well formed for that suite. The `hpke` field of `c` has the mode and the algorithms of
`self`. -/
theorem real_key_schedule_base_spec_on {C P E1 E2 : Type}
    (inst : Real.hpke_rs_crypto.HpkeCrypto C P E1 E2)
    (self : Real.Hpke C P E1 E2) (hm : self.mode = .Base) (hkdf : self.kdf_id = .HkdfSha256)
    (kem : KemId) (hkem : realKem self.kem_id = some kem)
    {DX DE : Nat → Nat → Prop}
    (hX : ExtractIsSharedOn inst self.kdf_id DX) (hE : ExpandIsSharedOn inst self.kdf_id DE)
    (hL : LengthsStd inst) (hP : ∃ p, inst.prng = ok p)
    (ss info psk psk_id : Slice U8) (hpsk : psk.val = []) (hpsk_id : psk_id.val = [])
    (hinfo : 200 + info.val.length ≤ Usize.max)
    (hD1 : DX 1 (hpkeV1.length + 10 + lPskIdHash.length))
    (hD2 : DX 1 (hpkeV1.length + 10 + lInfoHash.length + info.val.length))
    (hD3 : DX ss.val.length (hpkeV1.length + 10 + lSecret.length))
    (hDE : ∀ n L, n ≤ 200 → L ≤ 64 → DE n L) :
    Real.Hpke.key_schedule inst self ss info psk psk_id ⦃ r =>
      ∃ c, r = .Ok c ∧
        realCtx c = keyScheduleBase ⟨kem, realAead self.aead_id⟩ ss.val info.val ∧
        (realCtx c).Wf ⟨kem, realAead self.aead_id⟩ ∧
        c.hpke.mode = self.mode ∧ c.hpke.kem_id = self.kem_id ∧
        c.hpke.kdf_id = self.kdf_id ∧ c.hpke.aead_id = self.aead_id ⦄ := by
  obtain ⟨k, hk, rfl⟩ := KemRel.exists_ref hkem
  obtain ⟨a, ha⟩ : ∃ a, AeadRel a self.aead_id := by
    cases self.aead_id
    exacts [⟨_, .aes128⟩, ⟨_, .aes256⟩, ⟨_, .chacha⟩, ⟨_, .export⟩]
  have hd : KdfIdRel .HKDF_SHA256 self.kdf_id := by rw [hkdf]; exact .sha256
  have hh : kdfHash self.kdf_id = .sha256 := by rw [hkdf]; rfl
  have hNh : Shared.hashLen (kdfHash self.kdf_id) = 32 := by rw [hh]; rfl
  unfold Real.Hpke.key_schedule
  apply spec_bind (real_verify_base inst self hm psk psk_id hpsk hpsk_id); intro r hr; subst hr
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
  apply spec_bind (real_ciphersuite inst self k _ a hk hd ha); intro suite hsuite
  have hsl : suite.val.length = 10 := by simp [hsuite, suiteBytes, hpkeStr, be16_length]
  apply spec_bind (real_ksc inst self hX hm info psk_id (alloc.vec.Vec.deref suite)
    (by simp [hsl, hpsk_id]; omega)
    (by convert hD1 using 1; simp [hsl, hpsk_id])
    (by convert hD2 using 1; simp [hsl]))
  rintro r1 ⟨ksc, hr1, hksc⟩; subst hr1
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
  apply spec_bind (real_labeled_extract inst _ hX ss _ _ psk
    (by simp [hsl, str_secret, lSecret, hpsk, hpkeV1]; omega)
    (by convert hD3 using 1; simp [hsl, str_secret, hpsk])); intro r2 hr2; subst hr2
  simp only [core.result.Result.map_err, core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
  -- the `Sim.RefPure` values of the suite id, the context and the secret
  have hsid : (alloc.vec.Vec.deref suite).val = Suite.id ⟨refKem k, refAead a⟩ := by
    rw [deref_val, hsuite, suiteBytes_eq]
  have hctx : ksc.val = [0#u8]
      ++ labeledExtract (Suite.id ⟨refKem k, refAead a⟩) [] (ascii "psk_id_hash") []
      ++ labeledExtract (Suite.id ⟨refKem k, refAead a⟩) [] (ascii "info_hash") info.val := by
    rw [hksc, hh, Shared.extract_salt_zero, Shared.extract_salt_zero, ← hsid, hpsk_id,
      labeledExtract_eq, labeledExtract_eq, lPskIdHash_eq, lInfoHash_eq]
  have hkscl : ksc.val.length = 65 := by
    rw [hctx]; simp [labeledExtract_length]
  -- key
  rw [hL.1]; simp only [bind_ok]
  apply spec_bind (real_labeled_expand inst _ hE _ _ _ _ _
    (by rw [deref_val, Shared.extract_length]) (by cases self.aead_id <;> simp [stdNk])
    (by simp [hsl, str_key, lKey, hpkeV1]; omega)
    (hDE _ _ (by simp [hsl, str_key, lKey, hpkeV1]; omega) (by cases self.aead_id <;> simp [stdNk])))
  intro r4 hr4
  rw [hh] at hr4
  obtain ⟨v4, hv4, rfl⟩ := real_expand_ok hr4 (by cases self.aead_id <;> simp [stdNk])
  simp only [core.result.Result.map_err, core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
  -- base nonce
  rw [hL.2.1]; simp only [bind_ok]
  apply spec_bind (real_labeled_expand inst _ hE _ _ _ _ _
    (by rw [deref_val, Shared.extract_length]) (by cases self.aead_id <;> simp [stdNn])
    (by simp [hsl, str_base_nonce, lBaseNonce, hpkeV1]; omega)
    (hDE _ _ (by simp [hsl, str_base_nonce, lBaseNonce, hpkeV1]; omega) (by cases self.aead_id <;> simp [stdNn])))
  intro r6 hr6
  rw [hh] at hr6
  obtain ⟨v6, hv6, rfl⟩ := real_expand_ok hr6 (by cases self.aead_id <;> simp [stdNn])
  simp only [core.result.Result.map_err, core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
  -- exporter secret
  have e32 : (stdNh self.kdf_id).val = 32 := by rw [hkdf]; simp [stdNh]
  rw [hL.2.2]; simp only [bind_ok]
  apply spec_bind (real_labeled_expand inst _ hE _ _ _ _ _
    (by rw [deref_val, Shared.extract_length]) (by omega)
    (by simp [hsl, str_exp, lExp, hpkeV1]; omega)
    (hDE _ _ (by simp [hsl, str_exp, lExp, hpkeV1]; omega) (by omega)))
  intro r8 hr8
  rw [hh] at hr8
  obtain ⟨v8, hv8, rfl⟩ := real_expand_ok hr8 (by omega)
  simp only [core.result.Result.map_err, core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
  obtain ⟨p, hp⟩ := hP
  simp only [Real.Hpke.Insts.CoreCloneClone.clone, hp, bind_ok, spec_ok]
  refine ⟨_, rfl, ?_⟩
  have hsec' : (Shared.extract .sha256 ss.val (hpkeV1 ++ Suite.id ⟨refKem k, refAead a⟩
      ++ ascii "secret" ++ [])).val =
      labeledExtract (Suite.id ⟨refKem k, refAead a⟩) ss.val (ascii "secret") [] :=
    (labeledExtract_eq _ _ _ _).symm
  simp only [hsid, hctx, str_key, str_base_nonce, str_exp, str_secret, hpsk, lKey_eq,
    lBaseNonce_eq, lExp_eq, lSecret_eq, deref_val] at hv4 hv6 hv8
  simp only [hsec'] at hv4 hv6 hv8
  rw [be16_cast _ (by cases self.aead_id <;> simp [stdNk]), stdNk_val _ (refKem k), ha.realAead] at hv4
  rw [be16_cast _ (by cases self.aead_id <;> simp [stdNn]), stdNn_val _ (refKem k), ha.realAead] at hv6
  rw [be16_cast _ (by omega), e32] at hv8
  rw [ha.realAead]
  have hks : (⟨v4.val, v6.val, 0, v8.val⟩ : Ctx) =
      keyScheduleBase ⟨refKem k, refAead a⟩ ss.val info.val := by
    simp only [keyScheduleBase, Ctx.mk.injEq]
    exact ⟨(labeledExpand_of_expand hv4).symm, (labeledExpand_of_expand hv6).symm, trivial,
      (labeledExpand_of_expand hv8).symm⟩
  have hwf := (keyScheduleBase_wf ⟨refKem k, refAead a⟩ ss.val info.val).1
  rw [← hks] at hwf
  exact ⟨hks, hwf, rfl, rfl, rfl, rfl⟩

/-- The real `Hpke.key_schedule` in base mode agrees with the spec `keyScheduleBase`, on the
base-mode HKDF domains.

Premises:
* Mode and suite: `self` is in base mode with the KDF HKDF-SHA256 and a KEM whose spec KEM
  is `kem`.
* Provider: it computes HKDF-SHA256 Extract and Expand with the shared model on
  `baseExtractDom` and `baseExpandDom`. It returns the RFC 9180 lengths (`LengthsStd`). It
  has a `prng` that succeeds.
* Inputs: `psk` and `psk_id` are empty.
* Lengths: `len(ss) ≤ 64`, `len(info) ≤ maxInfoLen` (RFC 9180, Section 7.2.1) and
  `200 + len(info) ≤ Usize.max`.

Conclusion: the real `key_schedule` succeeds and returns `Ok c`, with
`realCtx c = keyScheduleBase (kem, realAead self.aead_id) ss info`. The context `realCtx c` is
well formed for that suite. The `hpke` field of `c` has the mode and the algorithms of
`self`. -/
theorem real_key_schedule_base_spec {C P E1 E2 : Type}
    (inst : Real.hpke_rs_crypto.HpkeCrypto C P E1 E2)
    (self : Real.Hpke C P E1 E2) (hm : self.mode = .Base) (hkdf : self.kdf_id = .HkdfSha256)
    (kem : KemId) (hkem : realKem self.kem_id = some kem)
    (hX : ExtractIsSharedOn inst .HkdfSha256 baseExtractDom)
    (hE : ExpandIsSharedOn inst .HkdfSha256 baseExpandDom)
    (hL : LengthsStd inst) (hP : ∃ p, inst.prng = ok p)
    (ss info psk psk_id : Slice U8) (hpsk : psk.val = []) (hpsk_id : psk_id.val = [])
    (hinfo : 200 + info.val.length ≤ Usize.max)
    (hss : ss.val.length ≤ 64) (hinfo' : info.val.length ≤ maxInfoLen) :
    Real.Hpke.key_schedule inst self ss info psk psk_id ⦃ r =>
      ∃ c, r = .Ok c ∧
        realCtx c = keyScheduleBase ⟨kem, realAead self.aead_id⟩ ss.val info.val ∧
        (realCtx c).Wf ⟨kem, realAead self.aead_id⟩ ∧
        c.hpke.mode = self.mode ∧ c.hpke.kem_id = self.kem_id ∧
        c.hpke.kdf_id = self.kdf_id ∧ c.hpke.aead_id = self.aead_id ⦄ := by
  rw [← hkdf] at hX hE
  refine real_key_schedule_base_spec_on inst self hm hkdf kem hkem hX hE hL hP ss info psk psk_id
    hpsk hpsk_id hinfo ?_ ?_ ?_ ?_
  · exact ⟨by omega, by simp [hpkeV1, lPskIdHash]⟩
  · exact ⟨by omega, by simp [hpkeV1, lInfoHash, maxInfoLen] at hinfo' ⊢; omega⟩
  · exact ⟨hss, by simp [hpkeV1, lSecret]⟩
  · intro n L hn hL; exact ⟨by omega, by omega⟩

/-! ### Refinement theorems -/

/-- In base mode, the real `Hpke.key_schedule` and the reference `KeySchedule` return related
contexts, on the HKDF domains `DX` and `DE`.

Premises:
* Mode: `self` is in base mode.
* Suite: `KemRel k self.kem_id`, `KdfIdRel d self.kdf_id` and `AeadRel a self.aead_id` hold,
  with `d` = HKDF-SHA256.
* Provider: it computes HKDF-Extract with the shared model on the domain `DX` and
  HKDF-Expand on `DE`. It returns the RFC 9180 lengths (`LengthsStd`). It has a `prng` that
  succeeds.
* Domain: `DX` holds at the (salt length, input length) pairs `(1, 28)`,
  `(1, 26 + len(info))` and `(len(ss), 23)`. `DE` holds at every info length up to 200 with
  every output length up to 64.
* Inputs: `rss` and `rinfo` have the bytes of `ss` and `info`. The PSK and PSK id are empty
  on both sides.
* Lengths: `200 + len(info) ≤ Usize.max`.

Conclusion: the real `key_schedule` and the reference `KeySchedule` both succeed, both return
`Ok`, and the two contexts satisfy `CtxRel`. -/
theorem key_schedule_base_refines_on {C P E1 E2 : Type}
    (inst : Real.hpke_rs_crypto.HpkeCrypto C P E1 E2)
    (self : Real.Hpke C P E1 E2) (hm : self.mode = .Base)
    {DX DE : Nat → Nat → Prop}
    (hX : ExtractIsSharedOn inst self.kdf_id DX) (hE : ExpandIsSharedOn inst self.kdf_id DE)
    (hL : LengthsStd inst) (hP : ∃ p, inst.prng = ok p)
    (k : Ref.hpke_kem.KEM) (d : Ref.hpke_kdf.KDF) (a : Ref.hpke_aead.AEAD) (hS : d = .HKDF_SHA256)
    (hk : KemRel k self.kem_id) (hd : KdfIdRel d self.kdf_id) (ha : AeadRel a self.aead_id)
    (ss info psk psk_id : Slice U8) (rss rinfo rpsk rpsk_id : Ref.hacspec_lib.Seq U8)
    (h1 : rss.b.val = ss.val) (h2 : rinfo.b.val = info.val)
    (hpsk : psk.val = []) (hpsk_id : psk_id.val = [])
    (hrpsk : rpsk.b.val = []) (hrpsk_id : rpsk_id.b.val = [])
    (hinfo : 200 + info.val.length ≤ Usize.max)
    (hD1 : DX 1 (hpkeV1.length + 10 + lPskIdHash.length))
    (hD2 : DX 1 (hpkeV1.length + 10 + lInfoHash.length + info.val.length))
    (hD3 : DX ss.val.length (hpkeV1.length + 10 + lSecret.length))
    (hDE : ∀ n L, n ≤ 200 → L ≤ 64 → DE n L) :
    rel (Real.Hpke.key_schedule inst self ss info psk psk_id)
        (Ref.KeySchedule (.mode_base, k, d, a) rss rinfo rpsk rpsk_id) KsRel := by
  have hkdf : self.kdf_id = .HkdfSha256 := kdf_sha256 hS hd
  subst hS
  apply rel_of_specs
    (real_key_schedule_base_spec_on inst self hm hkdf (refKem k) hk.realKem hX hE hL hP
      ss info psk psk_id hpsk hpsk_id hinfo hD1 hD2 hD3 hDE)
    (ref_key_schedule_base_spec k _ a rfl rss rinfo rpsk rpsk_id hrpsk hrpsk_id (by rw [h2]; exact hinfo))
  rintro r s ⟨c, rfl, hc, -⟩ ⟨t, rfl, ht⟩
  refine ⟨c, t, rfl, rfl, CtxRel.of_eq ?_⟩
  rw [hc, ht, ha.realAead, h1, h2]

/-- In base mode, the real `Hpke.key_schedule` and the reference `KeySchedule` return related
contexts, with HKDF shared on all inputs.

Premises:
* Mode: `self` is in base mode.
* Suite: `KemRel k self.kem_id`, `KdfIdRel d self.kdf_id` and `AeadRel a self.aead_id` hold,
  with `d` = HKDF-SHA256.
* Provider: it computes HKDF-Extract with the shared model on all inputs
  (`ExtractIsShared`) and HKDF-Expand on every PRK of the hash length (`ExpandIsShared`). It
  returns the RFC 9180 lengths (`LengthsStd`). It has a `prng` that succeeds.
* Inputs: `rss` and `rinfo` have the bytes of `ss` and `info`. The PSK and PSK id are empty
  on both sides.
* Lengths: `200 + len(info) ≤ Usize.max`.

Conclusion: the real `key_schedule` and the reference `KeySchedule` both succeed, both return
`Ok`, and the two contexts satisfy `CtxRel`. -/
theorem key_schedule_base_refines {C P E1 E2 : Type}
    (inst : Real.hpke_rs_crypto.HpkeCrypto C P E1 E2)
    (self : Real.Hpke C P E1 E2) (hm : self.mode = .Base)
    (hX : ExtractIsShared inst self.kdf_id) (hE : ExpandIsShared inst self.kdf_id)
    (hL : LengthsStd inst) (hP : ∃ p, inst.prng = ok p)
    (k : Ref.hpke_kem.KEM) (d : Ref.hpke_kdf.KDF) (a : Ref.hpke_aead.AEAD) (hS : d = .HKDF_SHA256)
    (hk : KemRel k self.kem_id) (hd : KdfIdRel d self.kdf_id) (ha : AeadRel a self.aead_id)
    (ss info psk psk_id : Slice U8) (rss rinfo rpsk rpsk_id : Ref.hacspec_lib.Seq U8)
    (h1 : rss.b.val = ss.val) (h2 : rinfo.b.val = info.val)
    (hpsk : psk.val = []) (hpsk_id : psk_id.val = [])
    (hrpsk : rpsk.b.val = []) (hrpsk_id : rpsk_id.b.val = [])
    (hinfo : 200 + info.val.length ≤ Usize.max) :
    rel (Real.Hpke.key_schedule inst self ss info psk psk_id)
        (Ref.KeySchedule (.mode_base, k, d, a) rss rinfo rpsk rpsk_id) KsRel :=
  key_schedule_base_refines_on inst self hm (hX.on fun _ _ => True) (hE.on fun _ _ => True)
    hL hP k d a hS hk hd ha ss info psk psk_id rss rinfo rpsk rpsk_id h1 h2 hpsk hpsk_id
    hrpsk hrpsk_id hinfo trivial trivial trivial (fun _ _ _ _ => trivial)

/-- In base mode, the real `Hpke.key_schedule` and the reference `KeySchedule` return related
contexts, on the base-mode HKDF domains.

Premises:
* Mode: `self` is in base mode.
* Suite: `KemRel k self.kem_id`, `KdfIdRel d self.kdf_id` and `AeadRel a self.aead_id` hold,
  with `d` = HKDF-SHA256.
* Provider: it computes HKDF-SHA256 Extract and Expand with the shared model on
  `baseExtractDom` and `baseExpandDom`. It returns the RFC 9180 lengths (`LengthsStd`). It
  has a `prng` that succeeds.
* Inputs: `rss` and `rinfo` have the bytes of `ss` and `info`. The PSK and PSK id are empty
  on both sides.
* Lengths: `len(ss) ≤ 64`, `len(info) ≤ 2^61 - 91` (RFC 9180, Section 7.2.1) and
  `200 + len(info) ≤ Usize.max`.

Conclusion: the real `key_schedule` and the reference `KeySchedule` both succeed, both return
`Ok`, and the two contexts satisfy `CtxRel`. -/
theorem key_schedule_base_refines_base {C P E1 E2 : Type}
    (inst : Real.hpke_rs_crypto.HpkeCrypto C P E1 E2)
    (self : Real.Hpke C P E1 E2) (hm : self.mode = .Base)
    (hX : ExtractIsSharedOn inst .HkdfSha256 baseExtractDom)
    (hE : ExpandIsSharedOn inst .HkdfSha256 baseExpandDom)
    (hL : LengthsStd inst) (hP : ∃ p, inst.prng = ok p)
    (k : Ref.hpke_kem.KEM) (d : Ref.hpke_kdf.KDF) (a : Ref.hpke_aead.AEAD) (hS : d = .HKDF_SHA256)
    (hk : KemRel k self.kem_id) (hd : KdfIdRel d self.kdf_id) (ha : AeadRel a self.aead_id)
    (ss info psk psk_id : Slice U8) (rss rinfo rpsk rpsk_id : Ref.hacspec_lib.Seq U8)
    (h1 : rss.b.val = ss.val) (h2 : rinfo.b.val = info.val)
    (hpsk : psk.val = []) (hpsk_id : psk_id.val = [])
    (hrpsk : rpsk.b.val = []) (hrpsk_id : rpsk_id.b.val = [])
    (hinfo : 200 + info.val.length ≤ Usize.max)
    (hss : ss.val.length ≤ 64) (hinfo' : info.val.length ≤ 2 ^ 61 - 91) :
    rel (Real.Hpke.key_schedule inst self ss info psk psk_id)
        (Ref.KeySchedule (.mode_base, k, d, a) rss rinfo rpsk rpsk_id) KsRel := by
  have hkdf : self.kdf_id = .HkdfSha256 := kdf_sha256 hS hd
  rw [← hkdf] at hX hE
  refine key_schedule_base_refines_on inst self hm hX hE hL hP k d a hS hk hd ha ss info psk
    psk_id rss rinfo rpsk rpsk_id h1 h2 hpsk hpsk_id hrpsk hrpsk_id hinfo ?_ ?_ ?_ ?_
  · exact ⟨by omega, by simp [hpkeV1, lPskIdHash]⟩
  · exact ⟨by omega, by simp [hpkeV1, lInfoHash]; omega⟩
  · exact ⟨hss, by simp [hpkeV1, lSecret]⟩
  · intro n L hn hL; exact ⟨by omega, by omega⟩

end Sim
