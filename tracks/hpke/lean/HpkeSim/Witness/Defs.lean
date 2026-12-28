/-
Copyright (c) 2026 Beneficial AI Foundation. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Beneficial AI Foundation
-/

module

public import HpkeSim.KeySchedule.SpecDefs
public import HpkeSim.Provider

/-!
# Witness provider: definitions

The witness provider `instR`, built on the shared models, and the suites and inputs of its
instance theorems. This module proves nothing, so a `lake comparator` challenge can import it.
-/

@[expose] public section
open Aeneas Aeneas.Std Result

namespace Sim.Witness
open Real.hpke_rs_crypto

def errInst : core.error.Error Unit := ⟨⟨fun _ _ => fail .panic⟩, ⟨fun _ _ => fail .panic⟩⟩

/-- A generator whose `try_fill_bytes` returns `Ok` with `rand` as the filled buffer, whatever
the input buffer, and keeps the state. It panics if `|rand| > Usize.max`. Its other methods
panic. -/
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

/-- X25519 with the shared model. It returns an error for a key that does not have 32 bytes
and for the all-zero output. -/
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

/-- AEAD seal with the shared model, for AES-128-GCM, AES-256-GCM and ChaCha20-Poly1305. It
returns an error when the model returns `none` or the ciphertext is longer than `Usize.max`.
The export-only AEAD returns the error `UnknownAeadAlgorithm`. -/
def sealModel (a : types.AeadAlgorithm) (key nonce aad pt : Slice U8) :
    core.result.Result (alloc.vec.Vec U8) error.Error :=
  match realAead a with
  | .seal m =>
    match Shared.aeadSeal m key.val nonce.val aad.val pt.val with
    | some c => if h : c.val.length ≤ Usize.max then .Ok (alloc.vec.Vec.from c.val h)
                else .Err .AeadInvalidCiphertext
    | none => .Err .AeadInvalidNonce
  | .exportOnly => .Err .UnknownAeadAlgorithm

/-- AEAD open with the shared model, for AES-128-GCM, AES-256-GCM and ChaCha20-Poly1305. It
returns an error when the model returns `none` or the plaintext is longer than `Usize.max`.
The export-only AEAD returns the error `UnknownAeadAlgorithm`. -/
def openModel (a : types.AeadAlgorithm) (key nonce aad ct : Slice U8) :
    core.result.Result (alloc.vec.Vec U8) error.Error :=
  match realAead a with
  | .seal m =>
    match Shared.aeadOpen m key.val nonce.val aad.val ct.val with
    | some p => if h : p.val.length ≤ Usize.max then .Ok (alloc.vec.Vec.from p.val h)
                else .Err .AeadOpenError
    | none => .Err .AeadOpenError
  | .exportOnly => .Err .UnknownAeadAlgorithm

/-- A provider built on the shared models.

* Its HKDF, X25519 and the three AEADs are the shared models.
* Its key, nonce and digest lengths are the RFC 9180 values.
* Its `prng` returns `ok`.
* Its generator yields `rand` when `|rand| ≤ Usize.max`.

Its other methods, and `dh` and `secret_to_public` for the other KEMs, panic. -/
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

/-- The provider `instR` with 32 zero bytes of randomness. -/
abbrev inst : HpkeCrypto Unit Unit Unit Unit := instR (List.replicate 32 0#u8)

def self0 : Real.Hpke Unit Unit Unit Unit :=
  { mode := .Base, kem_id := .DhKem25519, kdf_id := .HkdfSha256, aead_id := .Aes128Gcm, prng := () }

def emptyS : Slice U8 := (Std.Array.empty U8).to_slice

def emptyR : Ref.hacspec_lib.Seq U8 := ⟨alloc.vec.Vec.new U8⟩

/-- The suite DHKEM(X25519, HKDF-SHA256), HKDF-SHA256, AES-256-GCM in base mode. -/
def self256 : Real.Hpke Unit Unit Unit Unit :=
  { mode := .Base, kem_id := .DhKem25519, kdf_id := .HkdfSha256, aead_id := .Aes256Gcm, prng := () }

/-- A 32-byte X25519 key: the base point. -/
def key32 : alloc.vec.Vec U8 := vec32 Shared.x25519Base

/-- The same 32 bytes as a reference byte sequence. -/
def rkey32 : Ref.hacspec_lib.Seq U8 := ⟨key32⟩

/-- 32 zero bytes as a reference byte sequence, the randomness of `inst`. -/
def rzero32 : Ref.hacspec_lib.Seq U8 :=
  ⟨alloc.vec.Vec.from (List.replicate 32 0#u8) (by simp; scalar_tac)⟩

end Sim.Witness
