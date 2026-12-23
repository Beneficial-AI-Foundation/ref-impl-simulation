/-
Definitions that the statements of the key schedule theorems use: the configuration
relations, the length premise `LengthsStd` and the output relations `CtxRel` and `KsRel`.
This module proves nothing, so a `lake comparator` challenge can import it.
-/
module
public import Sim.Kdf.Defs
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

/-- The provider uses the RFC 9180 lengths (the trait's default methods). -/
def LengthsStd {C P E1 E2 : Type} (inst : Real.hpke_rs_crypto.HpkeCrypto C P E1 E2) : Prop :=
  (∀ a, inst.aead_key_length a = ok (stdNk a)) ∧
  (∀ a, inst.aead_nonce_length a = ok (stdNn a)) ∧
  (∀ d, inst.kdf_digest_length d = ok (stdNh d))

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

def lPskIdHash : List U8 := [112#u8, 115#u8, 107#u8, 95#u8, 105#u8, 100#u8, 95#u8, 104#u8, 97#u8, 115#u8, 104#u8]

def lInfoHash : List U8 := [105#u8, 110#u8, 102#u8, 111#u8, 95#u8, 104#u8, 97#u8, 115#u8, 104#u8]

def lSecret : List U8 := [115#u8, 101#u8, 99#u8, 114#u8, 101#u8, 116#u8]

def lKey : List U8 := [107#u8, 101#u8, 121#u8]

def lBaseNonce : List U8 := [98#u8, 97#u8, 115#u8, 101#u8, 95#u8, 110#u8, 111#u8, 110#u8, 99#u8, 101#u8]

def lExp : List U8 := [101#u8, 120#u8, 112#u8]

end Sim
