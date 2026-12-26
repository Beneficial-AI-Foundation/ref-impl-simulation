/-
Copyright (c) 2026 Beneficial AI Foundation. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Beneficial AI Foundation
-/

module

public import HpkeSim.KeySchedule.Proofs
public import HpkeSim.Provider
public import HpkeSim.Witness.Defs

/-!
# Witness provider: proofs

The provider premises can hold together. `instR rand` is a provider that computes HKDF,
X25519 and AES-128-GCM with the shared models, has the RFC lengths, and has a PRNG that
yields `rand` when `|rand| ≤ Usize.max`. It meets `ProviderSpec` for AES-128-GCM on every
AEAD domain, and `RngYields` for every 32-byte `rand`. It fails on the other operations.
With it, the key schedule theorems apply to the suite DHKEM(X25519, HKDF-SHA256),
HKDF-SHA256, AES-128-GCM.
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

/-- `instR rand` meets the provider premises of base mode for AES-128-GCM, on every AEAD
domain. -/
theorem providerSpec (rand : List U8) (D : AeadDomain) :
    ProviderSpec (instR rand) .Aes128Gcm .aes128gcm D where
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
    simp only [sealModel]
    rcases h : Shared.aeadSeal .aes128gcm key.val nonce.val aad.val pt.val with _ | c
    · simp
    · have : c.val.length ≤ Usize.max := by rw [c.property]; exact hpt
      simp [this, alloc.vec.Vec.from_val]
  aeadOpen := by
    intro key nonce aad ct _ _ _
    refine ⟨_, rfl, ?_⟩
    simp only [openModel]
    rcases h : Shared.aeadOpen .aes128gcm key.val nonce.val aad.val ct.val with _ | p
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
  have hP := providerSpec rand (fun _ _ => True)
  have := real_key_schedule_base_spec (instR rand) self0 rfl rfl .x25519 rfl hP.extract hP.expand
    hP.lengths hP.prng emptyS emptyS emptyS emptyS eS eS (by rw [eS]; scalar_tac)
    (by rw [eS]; simp) (by rw [eS]; simp [Sim.RefPure.maxInfoLen])
  rw [eS] at this
  exact this

end Sim.Witness
