/-
Copyright (c) 2026 Beneficial AI Foundation. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Beneficial AI Foundation
-/

module

public import HpkeSim.KeyLen.Proofs
public import HpkeSim.Provider
public import HpkeSim.Witness.Defs

/-!
# Witness provider: proofs

The provider premises can hold together. `instR rand` is a provider that computes HKDF,
X25519 and the three AEADs with the shared models, has the RFC lengths, and has a PRNG that
yields `rand` when `|rand| ≤ Usize.max`. It meets `ProviderSpec` for every AEAD of the shared
model on every AEAD domain, `DhRejectsLen`, and `RngYields` for every 32-byte `rand`. It fails
on the other operations. With it, the key schedule theorems apply to the suite
DHKEM(X25519, HKDF-SHA256), HKDF-SHA256, AES-128-GCM, and the seal and open theorems apply
to the suite DHKEM(X25519, HKDF-SHA256), HKDF-SHA256, AES-256-GCM.
-/

@[expose] public section
open Aeneas Aeneas.Std Result

namespace Sim.Witness
open Real.hpke_rs_crypto

/-- `inst`, the witness provider with 32 zero bytes of randomness, meets `ExtractIsShared` for
HKDF-SHA256. -/
theorem hX : ExtractIsShared inst .HkdfSha256 := fun _ _ => rfl

/-- `inst` meets `ExpandIsShared` for HKDF-SHA256. -/
theorem hE : ExpandIsShared inst .HkdfSha256 := by
  intro prk info len _
  refine ⟨_, rfl, ?_⟩
  cases Shared.expand (kdfHash .HkdfSha256) prk.val info.val len.val <;> simp

/-- `inst` meets `LengthsStd`, the key, nonce and digest lengths of RFC 9180. -/
theorem hL : LengthsStd inst := ⟨fun _ => rfl, fun _ => rfl, fun _ => rfl⟩

/-- `instR rand` meets the provider premises of base mode for every AEAD `a` with the shared
model `m`, on every AEAD domain. -/
theorem providerSpec (rand : List U8) (a : types.AeadAlgorithm) (m : Shared.Aead)
    (ha : realAead a = .seal m) (D : AeadDomain) :
    ProviderSpec (instR rand) a m D where
  extract := fun _ _ _ => rfl
  expand := by
    intro prk info len _ _
    refine ⟨_, rfl, ?_⟩
    cases Shared.expand (kdfHash .HkdfSha256) prk.val info.val len.val <;> simp
  lengths := ⟨fun _ => rfl, fun _ => rfl, fun _ => rfl⟩
  prng := ⟨(), rfl⟩
  dh := by
    intro pk sk hp hs
    refine ⟨_, rfl, ?_⟩
    simp only [dhModel, hp, hs, ↓reduceDIte]
    split <;> simp [vec32, alloc.vec.Vec.from_val]
  pk := by
    intro sk hs
    exact ⟨vec32 (Shared.x25519 ⟨sk.val, hs⟩ Shared.x25519Base), by simp [instR, pkModel, hs],
      by simp [vec32, alloc.vec.Vec.from_val]⟩
  aeadSeal := by
    intro key nonce aad pt _ _ _ hpt
    refine ⟨_, rfl, ?_⟩
    simp only [sealModel, ha]
    rcases h : Shared.aeadSeal m key.val nonce.val aad.val pt.val with _ | c
    · simp
    · have : c.val.length ≤ Usize.max := by rw [c.property]; exact hpt
      simp [this, alloc.vec.Vec.from_val]
  aeadOpen := by
    intro key nonce aad ct _ _ _
    refine ⟨_, rfl, ?_⟩
    simp only [openModel, ha]
    rcases h : Shared.aeadOpen m key.val nonce.val aad.val ct.val with _ | p
    · simp
    · have : p.val.length ≤ Usize.max := by have := p.property; have := ct.property; omega
      simp [this, alloc.vec.Vec.from_val]

/-- `dh` of `instR rand` rejects X25519 keys that do not have 32 bytes. -/
theorem dhRejectsLen (rand : List U8) : DhRejectsLen (instR rand) := by
  intro pk sk h
  by_cases hp : pk.val.length = 32
  · have hs : ¬ sk.val.length = 32 := by omega
    exact ⟨.KemInvalidSecretKey, by simp [instR, dhModel, hp, hs]⟩
  · exact ⟨.KemInvalidPublicKey, by simp [instR, dhModel, hp]⟩

/-- The PRNG of `instR rand` yields `rand`, for any 32-byte `rand`. -/
theorem rngYields (rand : List U8) (h : rand.length = 32) : RngYields (instR rand) () rand := by
  refine ⟨h, fun s _ => ?_⟩
  have : rand.length ≤ Usize.max := by rw [h]; scalar_tac
  exact ⟨(), Slice.from rand this, by simp [instR, tryRng0, this], by simp⟩

/-- The slice `emptyS` has no bytes. -/
theorem eS : emptyS.val = [] := Sim.empty_to_slice_val
/-- The reference byte sequence `emptyR` has no bytes. -/
theorem eR : emptyR.b.val = [] := by
  simp [emptyR, alloc.vec.Vec.new, alloc.vec.Vec.val, alloc.vec.Vec.from]

/-- With the provider `inst`, the suite DHKEM(X25519, HKDF-SHA256), HKDF-SHA256, AES-128-GCM
of `self0`, and an empty shared secret, info, PSK and PSK id, hpke-rs `key_schedule` and
hpke-spec `KeySchedule` both return `Ok` with contexts that satisfy `CtxRel`. -/
theorem key_schedule_instance :
    rel (Real.Hpke.key_schedule inst self0 emptyS emptyS emptyS emptyS)
      (Ref.KeySchedule (.mode_base, .DHKEM_X25519_HKDF_SHA256, .HKDF_SHA256, .AES_128_GCM)
        emptyR emptyR emptyR emptyR) KsRel :=
  key_schedule_base_refines inst self0 rfl hX hE hL ⟨(), rfl⟩
    .DHKEM_X25519_HKDF_SHA256 .HKDF_SHA256 .AES_128_GCM rfl .x25519 .sha256 .aes128
    emptyS emptyS emptyS emptyS emptyR emptyR emptyR emptyR
    (by rw [eR, eS]) (by rw [eR, eS]) eS eS eR eR (by rw [eS]; scalar_tac)

/-- hpke-rs `key_schedule` with the provider `instR rand` returns `Ok`, for every `rand`.

Inputs: the provider `instR rand`, the suite of `self0`, and an empty shared secret, info, PSK
and PSK id.

Conclusion: hpke-rs `key_schedule` returns `Ok c`. For the suite
`s = DHKEM(X25519), AES-128-GCM`, the context `c` has these properties:
* It satisfies `realCtx c = keyScheduleBase s [] []`.
* It is well formed for `s`.
* It carries the mode `Base` and the KEM, KDF and AEAD of `self0`. -/
theorem real_key_schedule_instance (rand : List U8) :
    Real.Hpke.key_schedule (instR rand) self0 emptyS emptyS emptyS emptyS ⦃ r =>
      ∃ c, r = .Ok c ∧
        realCtx c = Sim.RefPure.keyScheduleBase ⟨.x25519, .seal .aes128gcm⟩ [] [] ∧
        (realCtx c).Wf ⟨.x25519, .seal .aes128gcm⟩ ∧
        c.hpke.mode = .Base ∧ c.hpke.kem_id = .DhKem25519 ∧
        c.hpke.kdf_id = .HkdfSha256 ∧ c.hpke.aead_id = .Aes128Gcm ⦄ := by
  have hP := providerSpec rand .Aes128Gcm .aes128gcm rfl (fun _ _ => True)
  have := real_key_schedule_base_spec (instR rand) self0 rfl rfl .x25519 rfl hP.extract hP.expand
    hP.lengths hP.prng emptyS emptyS emptyS emptyS eS eS (by rw [eS]; scalar_tac)
    (by rw [eS]; simp) (by rw [eS]; simp [Sim.RefPure.maxInfoLen])
  rw [eS] at this
  exact this

/-- The bytes of `key32`: the 32-byte base point. -/
theorem key32_val : key32.val = Shared.x25519Base.val := by
  simp [key32, vec32, alloc.vec.Vec.from_val]

/-- The bytes of `rzero32`: 32 zero bytes. -/
theorem rzero32_val : rzero32.b.val = List.replicate 32 0#u8 := by
  simp [rzero32, alloc.vec.Vec.from_val]

/-- With the provider `inst`, the suite of `self256` (AES-256-GCM), the 32-byte public key
`key32`, and an empty info, AAD and plaintext, hpke-rs `seal` and hpke-spec `HpkeSeal` both
return, and their results satisfy `SealRel`. The reference gets the 32 zero bytes of the
generator of `inst` as its randomness. This applies `seal_base_refines_any_key` with every
premise discharged. -/
theorem seal_instance :
    rel (Real.Hpke.seal inst self256 ⟨key32⟩ emptyS emptyS emptyS none none none)
      (Ref.HpkeSeal (.mode_base, .DHKEM_X25519_HKDF_SHA256, .HKDF_SHA256, .AES_256_GCM) rkey32
        emptyR emptyR emptyR none none none rzero32)
      (fun r s => SealRel r.1 s) :=
  have hP := providerSpec (List.replicate 32 0#u8) .Aes256Gcm .aes256gcm rfl (fun _ _ => True)
  seal_base_refines_any_key inst self256 rfl rfl rfl .aes256gcm rfl (fun _ _ => True)
    hP.toSetupSpec hP.aeadSeal (dhRejectsLen _) _ (rngYields _ (by simp)) .AES_256_GCM .aes256
    ⟨key32⟩ emptyS emptyS emptyS rkey32 emptyR emptyR emptyR rzero32
    rfl (by rw [eR, eS]) (by rw [eR, eS]) (by rw [eR, eS]) rzero32_val
    (by rw [eS]; scalar_tac) (by rw [eS]; simp [Sim.RefPure.maxInfoLen])
    (by rw [eS]; scalar_tac) trivial

/-- With the provider `inst`, the suite of `self256` (AES-256-GCM), the 32-byte `enc` and
private key `key32`, and an empty info, AAD and ciphertext, hpke-rs `open` and hpke-spec
`HpkeOpen` both return, and their results satisfy `OpenRel`. This applies
`open_base_refines_any_key` with every premise discharged. -/
theorem open_instance :
    rel (Real.Hpke.open inst self256 (alloc.vec.Vec.deref key32) ⟨key32⟩ emptyS emptyS emptyS
        none none none)
      (Ref.HpkeOpen (.mode_base, .DHKEM_X25519_HKDF_SHA256, .HKDF_SHA256, .AES_256_GCM)
        (rkey32, emptyR) rkey32 emptyR emptyR none none none)
      OpenRel :=
  have hP := providerSpec (List.replicate 32 0#u8) .Aes256Gcm .aes256gcm rfl (fun _ _ => True)
  open_base_refines_any_key inst self256 rfl rfl rfl .aes256gcm rfl (fun _ _ => True)
    hP.toSetupSpec hP.aeadOpen (dhRejectsLen _) .AES_256_GCM .aes256
    (alloc.vec.Vec.deref key32) ⟨key32⟩ emptyS emptyS emptyS rkey32 emptyR rkey32 emptyR emptyR
    (by rw [deref_val]; rfl) (by rw [eR, eS]) rfl (by rw [eR, eS]) (by rw [eR, eS])
    (by rw [eS]; scalar_tac) (by rw [eS]; simp [Sim.RefPure.maxInfoLen]) trivial

end Sim.Witness
