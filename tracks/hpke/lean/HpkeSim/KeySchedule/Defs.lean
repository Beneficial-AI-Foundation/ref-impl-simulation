/-
Copyright (c) 2026 Beneficial AI Foundation. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Beneficial AI Foundation
-/

module

public import HpkeSim.Kdf.Defs

/-!
# Key schedule: definitions

Definitions that the statements of the key schedule theorems use: the configuration
relations, the length premise `LengthsStd` and the output relations `CtxRel` and `KsRel`.
This module proves nothing, so a `lake comparator` challenge can import it.
-/

@[expose] public section
open Aeneas Aeneas.Std Result WP

namespace Sim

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

/-- `LengthsStd inst` holds if the provider `inst` returns the RFC 9180 lengths for every
algorithm: `aead_key_length` returns `Nk = stdNk`, `aead_nonce_length` returns `Nn = stdNn`,
and `kdf_digest_length` returns `Nh = stdNh`. For the export-only AEAD, RFC 9180 gives no `Nk`
and `Nn`, and both lengths are 0. The default methods of the `HpkeCrypto` trait in hpke-rs
return these lengths. -/
def LengthsStd {C P E1 E2 : Type} (inst : Real.hpke_rs_crypto.HpkeCrypto C P E1 E2) : Prop :=
  (∀ a, inst.aead_key_length a = ok (stdNk a)) ∧
  (∀ a, inst.aead_nonce_length a = ok (stdNn a)) ∧
  (∀ d, inst.kdf_digest_length d = ok (stdNh d))

/-- `CtxRel c t` holds if the real context `c` and the reference context
`t = (key, base_nonce, seq, exporter_secret)` have the same key, base nonce, sequence number and
exporter secret. The relation ignores the `hpke` field of `c`, which holds the PRNG. -/
def CtxRel {C P E1 E2 : Type} (c : Real.Context C P E1 E2)
    (t : Ref.hacspec_lib.Seq U8 × Ref.hacspec_lib.Seq U8 × U64 × Ref.hacspec_lib.Seq U8) : Prop :=
  c.key.val = t.1.b.val ∧ c.nonce.val = t.2.1.b.val ∧
  c.sequence_number.val = t.2.2.1.val ∧ c.exporter_secret.val = t.2.2.2.b.val

/-- `KsRel r s` holds if the real result `r` is `Ok c`, the reference result `s` is `Ok t`,
and `CtxRel c t` holds. -/
def KsRel {C P E1 E2 : Type}
    (r : core.result.Result (Real.Context C P E1 E2) Real.HpkeError)
    (s : core.result.Result (Ref.hacspec_lib.Seq U8 × Ref.hacspec_lib.Seq U8 × U64 × Ref.hacspec_lib.Seq U8)
      Ref.hpke_errors.HpkeError) : Prop :=
  ∃ c t, r = .Ok c ∧ s = .Ok t ∧ CtxRel c t

def lPskIdHash : List U8 := [112#u8, 115#u8, 107#u8, 95#u8, 105#u8, 100#u8, 95#u8, 104#u8, 97#u8, 115#u8, 104#u8]

def lInfoHash : List U8 := [105#u8, 110#u8, 102#u8, 111#u8, 95#u8, 104#u8, 97#u8, 115#u8, 104#u8]

def lSecret : List U8 := [115#u8, 101#u8, 99#u8, 114#u8, 101#u8, 116#u8]

def lKey : List U8 := [107#u8, 101#u8, 121#u8]

def lBaseNonce : List U8 := [98#u8, 97#u8, 115#u8, 101#u8, 95#u8, 110#u8, 111#u8, 110#u8, 99#u8, 101#u8]

def lExp : List U8 := [101#u8, 120#u8, 112#u8]

end Sim
