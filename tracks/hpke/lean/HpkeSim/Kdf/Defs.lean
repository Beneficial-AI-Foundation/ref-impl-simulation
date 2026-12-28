/-
Copyright (c) 2026 Beneficial AI Foundation. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Beneficial AI Foundation
-/

module

public import Ref
public import Real

/-!
# Labeled KDF: definitions

This module defines what the statements of the labeled KDF theorems use. These are the KDF
relation, the HKDF premises on the provider, their base-mode domains and the output relation
`OkRel`. This module has no proofs, so a `lake comparator` challenge can import it.
-/

@[expose] public section
open Aeneas Aeneas.Std Result WP

namespace Sim

def refHash : Ref.hpke_kdf.KDF → Shared.Hash
  | .HKDF_SHA256 => .sha256
  | .HKDF_SHA384 => .sha384
  | .HKDF_SHA512 => .sha512

def kdfHash : Real.hpke_rs_crypto.types.KdfAlgorithm → Shared.Hash
  | .HkdfSha256 => .sha256
  | .HkdfSha384 => .sha384
  | .HkdfSha512 => .sha512

/-- The two KDF identifiers name the same algorithm. -/
def KdfRel (a : Ref.hpke_kdf.KDF) (b : Real.hpke_rs_crypto.types.KdfAlgorithm) : Prop :=
  refHash a = kdfHash b

/-- For every salt and input keying material, `kdf_extract` of the provider for the KDF `alg`
returns `Ok` with `Shared.extract` of the hash of `alg`. -/
def ExtractIsShared {C P E1 E2 : Type} (inst : Real.hpke_rs_crypto.HpkeCrypto C P E1 E2)
    (alg : Real.hpke_rs_crypto.types.KdfAlgorithm) : Prop :=
  ∀ salt ikm, inst.kdf_extract alg salt ikm =
    ok (.Ok (Shared.extract (kdfHash alg) salt.val ikm.val))

/-- `ExtractIsShared` restricted to the domain `D`: the equation holds for every salt and input
keying material with `D (len(salt), len(ikm))`. -/
def ExtractIsSharedOn {C P E1 E2 : Type} (inst : Real.hpke_rs_crypto.HpkeCrypto C P E1 E2)
    (alg : Real.hpke_rs_crypto.types.KdfAlgorithm) (D : Nat → Nat → Prop) : Prop :=
  ∀ salt ikm, D salt.val.length ikm.val.length → inst.kdf_extract alg salt ikm =
    ok (.Ok (Shared.extract (kdfHash alg) salt.val ikm.val))

/-- The length domain of HKDF-Extract with a salt of at most 64 bytes and an input of at most
`2^61 - 65` bytes. The bound on the input keeps the HMAC-SHA256 message, the 64-byte key block
followed by the input, at most `2^61 - 1` bytes long. It contains the inputs of base mode. -/
def baseExtractDom (s i : Nat) : Prop := s ≤ 64 ∧ i ≤ 2 ^ 61 - 65

def nhRef : Ref.hpke_kdf.KDF → Nat
  | .HKDF_SHA256 => 32
  | .HKDF_SHA384 => 48
  | .HKDF_SHA512 => 64

/-- Take any PRK of the hash length `Nh` of the KDF `alg`, any info and any output length. If
the model `Shared.expand` has a value, `kdf_expand` of the provider for `alg` returns `Ok` with
this value. If the model has no value, `kdf_expand` returns an error. RFC 5869 requires a PRK
of at least `Nh` bytes, and RFC 9180 passes exactly `Nh` bytes. -/
def ExpandIsShared {C P E1 E2 : Type} (inst : Real.hpke_rs_crypto.HpkeCrypto C P E1 E2)
    (alg : Real.hpke_rs_crypto.types.KdfAlgorithm) : Prop :=
  ∀ prk info len, prk.val.length = Shared.hashLen (kdfHash alg) →
    ∃ r, inst.kdf_expand alg prk info len = ok r ∧
      match Shared.expand (kdfHash alg) prk.val info.val len.val with
      | some v => r = .Ok v
      | none => ∃ e, r = .Err e

/-- `ExpandIsShared` restricted to the domain `D`: the statement holds for every PRK of length
`Nh`, info and output length `L` with `D (len(info), L)`. -/
def ExpandIsSharedOn {C P E1 E2 : Type} (inst : Real.hpke_rs_crypto.HpkeCrypto C P E1 E2)
    (alg : Real.hpke_rs_crypto.types.KdfAlgorithm) (D : Nat → Nat → Prop) : Prop :=
  ∀ prk info len, prk.val.length = Shared.hashLen (kdfHash alg) → D info.val.length len.val →
    ∃ r, inst.kdf_expand alg prk info len = ok r ∧
      match Shared.expand (kdfHash alg) prk.val info.val len.val with
      | some v => r = .Ok v
      | none => ∃ e, r = .Err e

/-- The length domain of HKDF-Expand with an info of `n ≤ 2^61 - 98` bytes and an output of
`L ≤ 255 * 32` bytes. It contains the inputs of base mode.

The bound on `n` keeps the HMAC-SHA256 message at most `2^61 - 1` bytes long. That message is
the 64-byte key block, the previous 32-byte block, the info and the counter byte. -/
def baseExpandDom (n L : Nat) : Prop := n ≤ 2 ^ 61 - 98 ∧ L ≤ 255 * 32

/-- `OkRel r s` holds if `r` and `s` are both `Ok` with the same bytes. -/
def OkRel (r : core.result.Result (alloc.vec.Vec U8) Real.hpke_rs_crypto.error.Error)
    (s : core.result.Result (Ref.hacspec_lib.Seq U8) Ref.hpke_errors.HpkeError) : Prop :=
  ∃ v q, r = .Ok v ∧ s = .Ok q ∧ v.val = q.b.val

def hpkeV1 : List U8 := [72#u8, 80#u8, 75#u8, 69#u8, 45#u8, 118#u8, 49#u8]

end Sim
