/-
Copyright (c) 2026 Beneficial AI Foundation. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Beneficial AI Foundation
-/

module

public import HpkeSim.KeySchedule.Defs
public import HpkeSim.RefPure

/-!
# Key schedule: spec definitions

Definitions that the statements of the key schedule halves use: the spec identifiers of
both configurations and the spec contexts `realCtx` and `refCtx`. This module proves
nothing, so a `lake comparator` challenge can import it.
-/

@[expose] public section
open Aeneas Aeneas.Std Result WP

namespace Sim
open Sim.RefPure

/-- The spec KEM of a real KEM identifier. `none` for the KEMs that RFC 9180 does not
list. -/
def realKem : Real.hpke_rs_crypto.types.KemAlgorithm → Option KemId
  | .DhKemP256 => some .p256
  | .DhKemP384 => some .p384
  | .DhKemP521 => some .p521
  | .DhKem25519 => some .x25519
  | .DhKem448 => some .x448
  | _ => none

/-- The spec AEAD of a real AEAD identifier. -/
def realAead : Real.hpke_rs_crypto.types.AeadAlgorithm → AeadId
  | .Aes128Gcm => .seal .aes128gcm
  | .Aes256Gcm => .seal .aes256gcm
  | .ChaCha20Poly1305 => .seal .chacha20poly1305
  | .HpkeExport => .exportOnly

/-- The spec KEM of a reference KEM identifier. -/
def refKem : Ref.hpke_kem.KEM → KemId
  | .DHKEM_P256_HKDF_SHA256 => .p256
  | .DHKEM_P384_HKDF_SHA384 => .p384
  | .DHKEM_P521_HKDF_SHA512 => .p521
  | .DHKEM_X25519_HKDF_SHA256 => .x25519
  | .DHKEM_X448_HKDF_SHA512 => .x448

/-- The spec AEAD of a reference AEAD identifier. -/
def refAead : Ref.hpke_aead.AEAD → AeadId
  | .AES_128_GCM => .seal .aes128gcm
  | .AES_256_GCM => .seal .aes256gcm
  | .ChaCha20Poly1305 => .seal .chacha20poly1305
  | .Export_only => .exportOnly

/-- The spec context of a real context: key, base nonce, sequence number, exporter
secret. -/
def realCtx {C P E1 E2 : Type} (c : Real.Context C P E1 E2) : Ctx :=
  ⟨c.key.val, c.nonce.val, c.sequence_number.val, c.exporter_secret.val⟩

/-- The spec context of a reference context `(key, base_nonce, seq, exporter_secret)`. -/
def refCtx (t : Ref.hacspec_lib.Seq U8 × Ref.hacspec_lib.Seq U8 × U64 × Ref.hacspec_lib.Seq U8) :
    Ctx :=
  ⟨t.1.b.val, t.2.1.b.val, t.2.2.1.val, t.2.2.2.b.val⟩

end Sim
