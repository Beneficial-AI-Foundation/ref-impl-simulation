/-
Pilot, part 2: the HPKE key schedule (RFC 9180 §5.1) in base mode.
Reference `Ref.KeySchedule` against real `Real.Hpke.key_schedule`.
-/
module
public import Sim.Kdf
public import Sim.Rel
import all Aeneas.Std.String
@[expose] public section
open Aeneas Aeneas.Std Result WP
set_option linter.unusedSimpArgs false

namespace Sim

/-! ### Reference-side closed forms -/

theorem ref_lit (n : Usize) (l : List U8) (hl : l.length = n.val) :
    (do
      let s ← lift (Array.to_slice (Array.make n l hl))
      let v ← Ref.hacspec_lib.byte_vec s
      Ref.hacspec_lib.Seq.from_vec core.clone.CloneU8 v) ⦃ s => s.b.val = l ⦄ := by
  unfold Ref.hacspec_lib.byte_vec Ref.hacspec_lib.Seq.from_vec
  simp only [lift, bind_ok]
  apply spec_bind (alloc.slice.Slice.to_vec_spec _ _ (by intro x _; exact cloneU8_ok x))
  intro v hv
  simp [alloc.vec.Vec.val, ← hv, Array.to_slice]

theorem ref_lit_bind {γ : Type} (n : Usize) (l : List U8) (hl : l.length = n.val)
    (k : Ref.hacspec_lib.Seq U8 → Result γ) (P : γ → Prop)
    (hk : ∀ s : Ref.hacspec_lib.Seq U8, s.b.val = l → k s ⦃ P ⦄) :
    (do
      let s ← lift (Array.to_slice (Array.make n l hl))
      let v ← Ref.hacspec_lib.byte_vec s
      let s1 ← Ref.hacspec_lib.Seq.from_vec core.clone.CloneU8 v
      k s1) ⦃ P ⦄ := by
  unfold Ref.hacspec_lib.byte_vec Ref.hacspec_lib.Seq.from_vec
  simp only [lift, bind_ok]
  apply spec_bind (alloc.slice.Slice.to_vec_spec _ _ (by intro x _; exact cloneU8_ok x))
  intro v hv
  apply hk
  simp [alloc.vec.Vec.val, ← hv, Array.to_slice]

theorem ref_concat_owned (a b : Ref.hacspec_lib.Seq U8)
    (h : a.b.val.length + b.b.val.length ≤ Usize.max) :
    Ref.hacspec_lib.Seq.concat_owned core.clone.CloneU8 a b ⦃ r => r.b.val = a.b.val ++ b.b.val ⦄ := by
  unfold Ref.hacspec_lib.Seq.concat_owned
  apply spec_bind (extend_u8 _ _ (by simpa using h))
  intro r hr
  simp [hr]

theorem ref_empty_bytes : Ref.empty_bytes ⦃ s => s.b.val = [] ⦄ := by
  unfold Ref.empty_bytes Ref.hacspec_lib.Seq.new
  simp only [bind_ok]
  apply spec_bind (alloc.vec.from_elem_spec _ _ _ (cloneU8_ok _))
  intro v hv
  simp [hv.1]


def refKemU16 : Ref.hpke_kem.KEM → U16
  | .DHKEM_P256_HKDF_SHA256 => 16#u16
  | .DHKEM_P384_HKDF_SHA384 => 17#u16
  | .DHKEM_P521_HKDF_SHA512 => 18#u16
  | .DHKEM_X25519_HKDF_SHA256 => 32#u16
  | .DHKEM_X448_HKDF_SHA512 => 33#u16

def refKdfU16 : Ref.hpke_kdf.KDF → U16
  | .HKDF_SHA256 => 1#u16
  | .HKDF_SHA384 => 2#u16
  | .HKDF_SHA512 => 3#u16

def refAeadU16 : Ref.hpke_aead.AEAD → U16
  | .AES_128_GCM => 1#u16
  | .AES_256_GCM => 2#u16
  | .ChaCha20Poly1305 => 3#u16
  | .Export_only => 65535#u16

def refNk : Ref.hpke_aead.AEAD → Nat
  | .AES_128_GCM => 16
  | .AES_256_GCM => 32
  | .ChaCha20Poly1305 => 32
  | .Export_only => 0

def refNn : Ref.hpke_aead.AEAD → Nat
  | .Export_only => 0
  | _ => 12

def hpkeStr : List U8 := [72#u8, 80#u8, 75#u8, 69#u8]

def suiteBytes (k : Ref.hpke_kem.KEM) (d : Ref.hpke_kdf.KDF) (a : Ref.hpke_aead.AEAD) : List U8 :=
  hpkeStr ++ be16 (refKemU16 k) ++ be16 (refKdfU16 d) ++ be16 (refAeadU16 a)

theorem be16_length (x : U16) : (be16 x).length = 2 := by simp [be16]

theorem ref_suite_id (m : Ref.Mode) (k : Ref.hpke_kem.KEM) (d : Ref.hpke_kdf.KDF) (a : Ref.hpke_aead.AEAD) :
    Ref.suite_id (m, k, d, a) ⦃ s => s.b.val = suiteBytes k d a ⦄ := by
  simp only [Ref.suite_id]
  apply ref_lit_bind; intro s1 hs1
  have hk : Ref.hpke_kem.kem_value k ⦃ v => v = refKemU16 k ⦄ := by
    cases k <;> simp [Ref.hpke_kem.kem_value, Ref.hacspec_lib.U16, refKemU16]
  have hd : Ref.hpke_kdf.kdf_value d ⦃ v => v = refKdfU16 d ⦄ := by
    cases d <;> simp [Ref.hpke_kdf.kdf_value, Ref.hacspec_lib.U16, refKdfU16]
  have ha : Ref.hpke_aead_value a ⦃ v => v = refAeadU16 a ⦄ := by
    cases a <;> simp [Ref.hpke_aead_value, Ref.hacspec_lib.U16, refAeadU16]
  apply spec_bind hk; intro i hi; subst hi
  apply spec_bind (ref_be16 _); intro s2 hs2
  apply spec_bind (ref_concat _ _ (by simp [hs1, hs2]; scalar_tac)); intro s3 hs3
  apply spec_bind hd; intro i1 hi1; subst hi1
  apply spec_bind (ref_be16 _); intro s4 hs4
  apply spec_bind (ref_concat _ _ (by simp [hs3, hs1, hs2, hs4]; scalar_tac)); intro s5 hs5
  apply spec_bind ha; intro i2 hi2; subst hi2
  apply spec_bind (ref_be16 _); intro s6 hs6
  apply spec_mono (ref_concat _ _ (by simp [hs5, hs3, hs1, hs2, hs4, hs6]; scalar_tac))
  intro r hr
  simp [hr, hs5, hs3, hs1, hs2, hs4, hs6, suiteBytes, be16, hpkeStr]

theorem ref_verify_base (k : Ref.hpke_kem.KEM) (d : Ref.hpke_kdf.KDF) (a : Ref.hpke_aead.AEAD)
    (psk psk_id : Ref.hacspec_lib.Seq U8) (h1 : psk.b.val = []) (h2 : psk_id.b.val = []) :
    Ref.VerifyPSKInputs (.mode_base, k, d, a) psk psk_id ⦃ r => r = .Ok () ⦄ := by
  unfold Ref.VerifyPSKInputs
  simp [Ref.hacspec_lib.Seq.len, alloc.vec.Vec.len, h1, h2, Ref.Mode.Insts.CoreCmpPartialEqMode.eq, Ref.Mode.read_discriminant]

/-! ### Configuration relation -/

inductive KemRel : Ref.hpke_kem.KEM → Real.hpke_rs_crypto.types.KemAlgorithm → Prop
  | p256 : KemRel .DHKEM_P256_HKDF_SHA256 .DhKemP256
  | p384 : KemRel .DHKEM_P384_HKDF_SHA384 .DhKemP384
  | p521 : KemRel .DHKEM_P521_HKDF_SHA512 .DhKemP521
  | x25519 : KemRel .DHKEM_X25519_HKDF_SHA256 .DhKem25519
  | x448 : KemRel .DHKEM_X448_HKDF_SHA512 .DhKem448

inductive KdfIdRel : Ref.hpke_kdf.KDF → Real.hpke_rs_crypto.types.KdfAlgorithm → Prop
  | sha256 : KdfIdRel .HKDF_SHA256 .HkdfSha256
  | sha384 : KdfIdRel .HKDF_SHA384 .HkdfSha384
  | sha512 : KdfIdRel .HKDF_SHA512 .HkdfSha512

inductive AeadRel : Ref.hpke_aead.AEAD → Real.hpke_rs_crypto.types.AeadAlgorithm → Prop
  | aes128 : AeadRel .AES_128_GCM .Aes128Gcm
  | aes256 : AeadRel .AES_256_GCM .Aes256Gcm
  | chacha : AeadRel .ChaCha20Poly1305 .ChaCha20Poly1305
  | export : AeadRel .Export_only .HpkeExport

theorem KdfIdRel.kdfRel {d rd} (h : KdfIdRel d rd) : KdfRel d rd := by
  cases h <;> rfl

theorem kem_disc {k rk} (h : KemRel k rk) : UScalar.cast .U16 (read_discriminant rk) = refKemU16 k := by
  cases h <;> rfl

theorem kdf_disc {d rd} (h : KdfIdRel d rd) : UScalar.cast .U16 (read_discriminant rd) = refKdfU16 d := by
  cases h <;> rfl

theorem aead_disc {a ra} (h : AeadRel a ra) : UScalar.cast .U16 (read_discriminant ra) = refAeadU16 a := by
  cases h <;> rfl

/-! ### Real-side closed forms -/

theorem real_ciphersuite {C P E1 E2 : Type} (inst : Real.hpke_rs_crypto.HpkeCrypto C P E1 E2)
    (self : Real.Hpke C P E1 E2) (k : Ref.hpke_kem.KEM) (d : Ref.hpke_kdf.KDF) (a : Ref.hpke_aead.AEAD)
    (hk : KemRel k self.kem_id) (hd : KdfIdRel d self.kdf_id) (ha : AeadRel a self.aead_id) :
    Real.Hpke.ciphersuite inst self ⦃ v => v.val = suiteBytes k d a ⦄ := by
  unfold Real.Hpke.ciphersuite
  have h1 := core.num.U16.to_be_bytes.step_spec (UScalar.cast .U16 (read_discriminant self.kem_id))
  have h2 := core.num.U16.to_be_bytes.step_spec (UScalar.cast .U16 (read_discriminant self.kdf_id))
  have h3 := core.num.U16.to_be_bytes.step_spec (UScalar.cast .U16 (read_discriminant self.aead_id))
  simp only [lift, spec_ok] at h1 h2 h3
  simp only [lift, bind_ok]
  apply spec_mono (real_concat _ (by simp [Array.to_slice, h1, h2, h3]; scalar_tac))
  intro v hv
  rw [hv]
  simp only [kem_disc hk, kdf_disc hd, aead_disc ha] at h1 h2 h3 ⊢
  simp [Array.to_slice, h1, h2, h3, suiteBytes, be16, hpkeStr]

theorem real_verify_base {C P E1 E2 : Type} (inst : Real.hpke_rs_crypto.HpkeCrypto C P E1 E2)
    (self : Real.Hpke C P E1 E2) (hm : self.mode = .Base) (psk psk_id : Slice U8)
    (h1 : psk.val = []) (h2 : psk_id.val = []) :
    Real.Hpke.verify_psk_inputs inst self psk psk_id ⦃ r => r = .Ok () ⦄ := by
  unfold Real.Hpke.verify_psk_inputs
  simp [core.slice.Slice.is_empty, h1, h2, hm, Real.Mode.Insts.CoreCmpPartialEqMode.eq,
    Real.Mode.read_discriminant]

/-! ### Labels. The real side holds `&str` literals as `toStr "..."`, whose bytes the kernel
cannot compute (`String.toByteArray`); we evaluate them with `native_decide`. -/

def lPskIdHash : List U8 := [112#u8, 115#u8, 107#u8, 95#u8, 105#u8, 100#u8, 95#u8, 104#u8, 97#u8, 115#u8, 104#u8]
def lInfoHash : List U8 := [105#u8, 110#u8, 102#u8, 111#u8, 95#u8, 104#u8, 97#u8, 115#u8, 104#u8]
def lSecret : List U8 := [115#u8, 101#u8, 99#u8, 114#u8, 101#u8, 116#u8]
def lKey : List U8 := [107#u8, 101#u8, 121#u8]
def lBaseNonce : List U8 := [98#u8, 97#u8, 115#u8, 101#u8, 95#u8, 110#u8, 111#u8, 110#u8, 99#u8, 101#u8]
def lExp : List U8 := [101#u8, 120#u8, 112#u8]

theorem str_psk_id_hash : (toStr "psk_id_hash").val = lPskIdHash := by simp [toStr]; native_decide
theorem str_info_hash : (toStr "info_hash").val = lInfoHash := by simp [toStr]; native_decide
theorem str_secret : (toStr "secret").val = lSecret := by simp [toStr]; native_decide
theorem str_key : (toStr "key").val = lKey := by simp [toStr]; native_decide
theorem str_base_nonce : (toStr "base_nonce").val = lBaseNonce := by simp [toStr]; native_decide
theorem str_exp : (toStr "exp").val = lExp := by simp [toStr]; native_decide

theorem ref_psk_id_hash_label : Ref.psk_id_hash_label ⦃ s => s.b.val = lPskIdHash ⦄ := ref_lit _ _ _
theorem ref_info_hash_label : Ref.info_hash_label ⦃ s => s.b.val = lInfoHash ⦄ := ref_lit _ _ _
theorem ref_secret_label : Ref.secret_label ⦃ s => s.b.val = lSecret ⦄ := ref_lit _ _ _
theorem ref_key_label : Ref.key_label ⦃ s => s.b.val = lKey ⦄ := ref_lit _ _ _
theorem ref_base_nonce_label : Ref.base_nonce_label ⦃ s => s.b.val = lBaseNonce ⦄ := ref_lit _ _ _
theorem ref_exp_label : Ref.exp_label ⦃ s => s.b.val = lExp ⦄ := ref_lit _ _ _

theorem ref_mode_label_base : Ref.hpke_mode_label .mode_base ⦃ s => s.b.val = [0#u8] ⦄ := by
  simp only [Ref.hpke_mode_label]; exact ref_lit _ _ _

/-- Key-schedule context as the real code builds it (mode byte, then the two labeled
extracts with salt `[0x00]`). -/
theorem real_ksc {C P E1 E2 : Type} (inst : Real.hpke_rs_crypto.HpkeCrypto C P E1 E2)
    (self : Real.Hpke C P E1 E2) {D : Nat → Nat → Prop} (hX : ExtractIsSharedOn inst self.kdf_id D)
    (hm : self.mode = .Base)
    (info psk_id suite : Slice U8)
    (h : 100 + suite.val.length + info.val.length + psk_id.val.length ≤ Usize.max)
    (hD1 : D 1 (hpkeV1.length + suite.val.length + lPskIdHash.length + psk_id.val.length))
    (hD2 : D 1 (hpkeV1.length + suite.val.length + lInfoHash.length + info.val.length)) :
    Real.Hpke.key_schedule_context inst self info psk_id suite ⦃ r =>
      ∃ v, r = .Ok v ∧ v.val = [0#u8] ++
        (Shared.extract (kdfHash self.kdf_id) [0#u8] (hpkeV1 ++ suite.val ++ lPskIdHash ++ psk_id.val)).val ++
        (Shared.extract (kdfHash self.kdf_id) [0#u8] (hpkeV1 ++ suite.val ++ lInfoHash ++ info.val)).val ⦄ := by
  unfold Real.Hpke.key_schedule_context
  simp only [lift, bind_ok]
  apply spec_bind (real_labeled_extract inst _ hX _ _ _ _
    (by simp [str_psk_id_hash, lPskIdHash, hpkeV1]; omega)
    (by convert hD1 using 2 <;> simp [Array.to_slice, str_psk_id_hash])); intro r1 hr1
  subst hr1
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
  apply spec_bind (real_labeled_extract inst _ hX _ _ _ _
    (by simp [str_info_hash, lInfoHash, hpkeV1]; omega)
    (by convert hD2 using 2 <;> simp [Array.to_slice, str_info_hash])); intro r2 hr2
  subst hr2
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, hm]
  apply spec_bind (real_concat _ (by
    have : Shared.hashLen (kdfHash self.kdf_id) ≤ 64 := by
      cases self.kdf_id <;> simp [kdfHash, Shared.hashLen]
    simp [Array.to_slice, Shared.extract_length]
    scalar_tac))
  intro v hv
  simp only [spec_ok]
  refine ⟨v, rfl, ?_⟩
  rw [hv]
  have h0 : UScalar.cast UScalarTy.U8 (read_discriminant Real.Mode.Base) = 0#u8 := by rfl
  simp [Array.to_slice, h0]
  rw [str_psk_id_hash, str_info_hash]

/-! ### Lengths -/

def stdNk : Real.hpke_rs_crypto.types.AeadAlgorithm → Usize
  | .Aes128Gcm => 16#usize
  | .Aes256Gcm => 32#usize
  | .ChaCha20Poly1305 => 32#usize
  | .HpkeExport => 0#usize

def stdNn : Real.hpke_rs_crypto.types.AeadAlgorithm → Usize
  | .HpkeExport => 0#usize
  | _ => 12#usize

def stdNh : Real.hpke_rs_crypto.types.KdfAlgorithm → Usize
  | .HkdfSha256 => 32#usize
  | .HkdfSha384 => 48#usize
  | .HkdfSha512 => 64#usize

/-- The provider uses the RFC 9180 lengths (the trait's default methods). -/
def LengthsStd {C P E1 E2 : Type} (inst : Real.hpke_rs_crypto.HpkeCrypto C P E1 E2) : Prop :=
  (∀ a, inst.aead_key_length a = ok (stdNk a)) ∧
  (∀ a, inst.aead_nonce_length a = ok (stdNn a)) ∧
  (∀ d, inst.kdf_digest_length d = ok (stdNh d))

theorem ref_Nk (a : Ref.hpke_aead.AEAD) (ra) (h : AeadRel a ra) :
    Ref.hpke_aead.Nk a ⦃ n => n = stdNk ra ⦄ := by
  cases h <;> simp [Ref.hpke_aead.Nk, stdNk]

theorem ref_Nn (a : Ref.hpke_aead.AEAD) (ra) (h : AeadRel a ra) :
    Ref.hpke_aead.Nn a ⦃ n => n = stdNn ra ⦄ := by
  cases h <;> simp [Ref.hpke_aead.Nn, stdNn]

theorem ref_Nh (d : Ref.hpke_kdf.KDF) (rd) (h : KdfIdRel d rd) :
    Ref.hpke_kdf.Nh d ⦃ n => n = stdNh rd ⦄ := by
  cases h <;> simp [Ref.hpke_kdf.Nh, stdNh]

theorem stdNk_le (d : Ref.hpke_kdf.KDF) (ra) : (stdNk ra).val ≤ 255 * nhRef d := by
  cases ra <;> cases d <;> simp [stdNk, nhRef]
theorem stdNn_le (d : Ref.hpke_kdf.KDF) (ra) : (stdNn ra).val ≤ 255 * nhRef d := by
  cases ra <;> cases d <;> simp [stdNn, nhRef]
theorem stdNh_le (d : Ref.hpke_kdf.KDF) (rd) (h : KdfIdRel d rd) : (stdNh rd).val ≤ 255 * nhRef d := by
  cases h <;> simp [stdNh, nhRef]

/-! ### The key schedule -/

/-- Output relation on the encryption context. The real context also carries a fresh
`Hpke` value (with a new PRNG); the reference context has none. -/
def CtxRel {C P E1 E2 : Type} (c : Real.Context C P E1 E2)
    (t : Ref.hacspec_lib.Seq U8 × Ref.hacspec_lib.Seq U8 × U64 × Ref.hacspec_lib.Seq U8) : Prop :=
  c.key.val = t.1.b.val ∧ c.nonce.val = t.2.1.b.val ∧
  c.sequence_number.val = t.2.2.1.val ∧ c.exporter_secret.val = t.2.2.2.b.val

/-- Output relation of the key schedule: both succeed, and the contexts agree. -/
def KsRel {C P E1 E2 : Type}
    (r : core.result.Result (Real.Context C P E1 E2) Real.HpkeError)
    (s : core.result.Result (Ref.hacspec_lib.Seq U8 × Ref.hacspec_lib.Seq U8 × U64 × Ref.hacspec_lib.Seq U8)
      Ref.hpke_errors.HpkeError) : Prop :=
  ∃ c t, r = .Ok c ∧ s = .Ok t ∧ CtxRel c t

@[simp] theorem monad_bind_ok {α β : Type} (x : α) (f : α → Result β) : (ok x >>= f) = f x := bind_ok x f

theorem kdf_sha256 {d rd} (hS : d = Ref.hpke_kdf.KDF.HKDF_SHA256) (h : KdfIdRel d rd) :
    rd = .HkdfSha256 := by
  subst hS; cases h; rfl

end Sim
