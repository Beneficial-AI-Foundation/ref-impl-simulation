/-
The provider premises can hold together. `instR rand` is a provider that computes HKDF,
X25519 and AES-128-GCM with the shared models, has the RFC lengths, and has a PRNG that
yields `rand`. It meets `ProviderSpec` for AES-128-GCM on every AEAD domain, and
`RngYields` for every 32-byte `rand`. It fails on the other operations. With it, the key schedule
theorems apply to the suite DHKEM(X25519, HKDF-SHA256), HKDF-SHA256, AES-128-GCM.
-/
module
public import Sim.KeyScheduleSpec
public import Sim.Provider
@[expose] public section
open Aeneas Aeneas.Std Result

namespace Sim.Witness
open Real.hpke_rs_crypto

def errInst : core.error.Error Unit := ⟨⟨fun _ _ => fail .panic⟩, ⟨fun _ _ => fail .panic⟩⟩

/-- The generator: it writes `rand` into the buffer. -/
def tryRng0 (rand : List U8) : Real.rand_core.TryRng Unit Never :=
  { coreerrorErrorInst := ⟨⟨fun _ _ => fail .panic⟩, ⟨fun _ _ => fail .panic⟩⟩,
    try_next_u32 := fun _ => fail .panic, try_next_u64 := fun _ => fail .panic,
    try_fill_bytes := fun p _ =>
      if h : rand.length ≤ Usize.max then ok (.Ok (), p, Slice.from rand h) else fail .panic }

def tryRng : Real.rand_core.TryRng Unit Unit :=
  { coreerrorErrorInst := errInst, try_next_u32 := fun _ => fail .panic,
    try_next_u64 := fun _ => fail .panic, try_fill_bytes := fun _ _ => fail .panic }

/-- A 32-byte string as a vector. -/
def vec32 (z : Shared.B32) : alloc.vec.Vec U8 :=
  alloc.vec.Vec.from z.val (by rw [z.property]; scalar_tac)

/-- X25519 with the shared model. It rejects keys that do not have 32 bytes and the all-zero
output. -/
def dhModel (pk sk : Slice U8) : core.result.Result (alloc.vec.Vec U8) error.Error :=
  if hp : pk.val.length = 32 then
    if hs : sk.val.length = 32 then
      if Shared.allZero (Shared.x25519 ⟨sk.val, hs⟩ ⟨pk.val, hp⟩) then .Err .KemInvalidPublicKey
      else .Ok (vec32 (Shared.x25519 ⟨sk.val, hs⟩ ⟨pk.val, hp⟩))
    else .Err .KemInvalidSecretKey
  else .Err .KemInvalidPublicKey

/-- The public key of a 32-byte private key with the shared model. -/
def pkModel (sk : Slice U8) : core.result.Result (alloc.vec.Vec U8) error.Error :=
  if hs : sk.val.length = 32 then .Ok (vec32 (Shared.x25519 ⟨sk.val, hs⟩ Shared.x25519Base))
  else .Err .KemInvalidSecretKey

/-- AES-128-GCM seal with the shared model. The other algorithms fail. -/
def sealModel (a : types.AeadAlgorithm) (key nonce aad pt : Slice U8) :
    core.result.Result (alloc.vec.Vec U8) error.Error :=
  match a with
  | .Aes128Gcm =>
    match Shared.aeadSeal .aes128gcm key.val nonce.val aad.val pt.val with
    | some c => if h : c.val.length ≤ Usize.max then .Ok (alloc.vec.Vec.from c.val h)
                else .Err .AeadInvalidCiphertext
    | none => .Err .AeadInvalidNonce
  | _ => .Err .UnknownAeadAlgorithm

/-- AES-128-GCM open with the shared model. The other algorithms fail. -/
def openModel (a : types.AeadAlgorithm) (key nonce aad ct : Slice U8) :
    core.result.Result (alloc.vec.Vec U8) error.Error :=
  match a with
  | .Aes128Gcm =>
    match Shared.aeadOpen .aes128gcm key.val nonce.val aad.val ct.val with
    | some p => if h : p.val.length ≤ Usize.max then .Ok (alloc.vec.Vec.from p.val h)
                else .Err .AeadOpenError
    | none => .Err .AeadOpenError
  | _ => .Err .UnknownAeadAlgorithm

/-- A provider whose HKDF, X25519 and AES-128-GCM are the shared models, and whose PRNG
yields `rand`. -/
def instR (rand : List U8) : HpkeCrypto Unit Unit Unit Unit where
  corefmtDebugInst := ⟨fun _ _ => fail .panic⟩
  rand_coreCryptoRngInst :=
    ⟨⟨tryRng0 rand, fun _ => fail .panic, fun _ => fail .panic, fun _ _ => fail .panic⟩, ⟨tryRng⟩⟩
  HpkeTestRngInst :=
    ⟨⟨fun _ _ => fail .panic⟩, ⟨fun _ _ => fail .panic⟩, fun _ _ => fail .panic, fun _ _ => fail .panic⟩
  zeroizeZeroizeInst := ⟨fun _ => fail .panic⟩
  «name» := fail .panic
  supports_kdf := fun _ => fail .panic
  supports_kem := fun _ => fail .panic
  supports_aead := fun _ => fail .panic
  prng := ok ()
  kdf_digest_length := fun d => ok (stdNh d)
  kdf_extract := fun alg salt ikm => ok (.Ok (Shared.extract (kdfHash alg) salt.val ikm.val))
  kdf_expand := fun alg prk info len =>
    ok (match Shared.expand (kdfHash alg) prk.val info.val len.val with
        | some v => .Ok v
        | none => .Err .HpkeInvalidOutputLength)
  dh := fun alg pk sk => match alg with
    | .DhKem25519 => ok (dhModel pk sk)
    | _ => fail .panic
  secret_to_public := fun alg sk => match alg with
    | .DhKem25519 => ok (pkModel sk)
    | _ => fail .panic
  kem_key_gen := fun _ _ => fail .panic
  kem_key_gen_derand := fun _ _ => fail .panic
  kem_encaps := fun _ _ _ => fail .panic
  kem_decaps := fun _ _ _ => fail .panic
  dh_validate_sk := fun _ _ => fail .panic
  aead_seal := fun a key nonce aad pt => ok (sealModel a key nonce aad pt)
  aead_open := fun a key nonce aad ct => ok (openModel a key nonce aad ct)
  aead_key_length := fun a => ok (stdNk a)
  aead_nonce_length := fun a => ok (stdNn a)

/-- The provider with an all-zero PRNG output. -/
abbrev inst : HpkeCrypto Unit Unit Unit Unit := instR (List.replicate 32 0#u8)

theorem hX : ExtractIsShared inst .HkdfSha256 := fun _ _ => rfl

theorem hE : ExpandIsShared inst .HkdfSha256 := by
  intro prk info len _
  refine ⟨_, rfl, ?_⟩
  cases Shared.expand (kdfHash .HkdfSha256) prk.val info.val len.val <;> simp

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

/-- The PRNG of `instR rand` yields `rand`, for any 32-byte `rand`. -/
theorem rngYields (rand : List U8) (h : rand.length = 32) : RngYields (instR rand) () rand := by
  refine ⟨h, fun s _ => ?_⟩
  have : rand.length ≤ Usize.max := by rw [h]; scalar_tac
  exact ⟨(), Slice.from rand this, by simp [instR, tryRng0, this], by simp⟩

def self0 : Real.Hpke Unit Unit Unit Unit :=
  { mode := .Base, kem_id := .DhKem25519, kdf_id := .HkdfSha256, aead_id := .Aes128Gcm, prng := () }

def emptyS : Slice U8 := (Std.Array.empty U8).to_slice
def emptyR : Ref.hacspec_lib.Seq U8 := ⟨alloc.vec.Vec.new U8⟩
theorem eS : emptyS.val = [] := Sim.empty_to_slice_val
theorem eR : emptyR.b.val = [] := by
  simp [emptyR, alloc.vec.Vec.new, alloc.vec.Vec.val, alloc.vec.Vec.from]

/-- The key schedule theorem, applied to `inst` and empty inputs. -/
theorem key_schedule_instance :
    rel (Real.Hpke.key_schedule inst self0 emptyS emptyS emptyS emptyS)
      (Ref.KeySchedule (.mode_base, .DHKEM_X25519_HKDF_SHA256, .HKDF_SHA256, .AES_128_GCM)
        emptyR emptyR emptyR emptyR) KsRel :=
  key_schedule_base_refines inst self0 rfl hX hE hL ⟨(), rfl⟩
    .DHKEM_X25519_HKDF_SHA256 .HKDF_SHA256 .AES_128_GCM rfl .x25519 .sha256 .aes128
    emptyS emptyS emptyS emptyS emptyR emptyR emptyR emptyR
    (by rw [eR, eS]) (by rw [eR, eS]) eS eS eR eR (by rw [eS]; scalar_tac)

/-- The real half of the key schedule, applied to `instR rand` and empty inputs, with the
premises taken from `providerSpec`. -/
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
