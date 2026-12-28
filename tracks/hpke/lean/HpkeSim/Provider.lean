/-
Copyright (c) 2026 Beneficial AI Foundation. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Beneficial AI Foundation
-/

module

public import HpkeSim.KeySchedule.Defs
public import Shared.X25519
public import Shared.Aead

/-!
# Premises on the crypto provider

The premises on the crypto provider of hpke-rs for base-mode seal and open. The X25519 and
AEAD premises say that one method of the provider computes one shared model on a stated
domain. The AEAD methods return an error exactly when the model has no value. `dh` returns an
error exactly when the X25519 output is all zero. `secret_to_public` always returns `Ok`.
`RngYields` fixes the bytes of the generator. `SetupSpec` and `ProviderSpec` group the X25519
and AEAD premises with the HKDF premises, `LengthsStd` and the premise that `prng` succeeds.
`ExportSpec` adds the HKDF-Expand premise on the wider length domain of secret export.
-/

@[expose] public section
open Aeneas Aeneas.Std Result

namespace Sim
open Real.hpke_rs_crypto

/-- `dh` of DHKEM(X25519) computes `Shared.x25519` on 32-byte keys. It returns an error
for the all-zero output, and only then. -/
def DhIsShared {C P E1 E2 : Type} (inst : HpkeCrypto C P E1 E2) : Prop :=
  ∀ (pk sk : Slice U8) (hp : pk.val.length = 32) (hs : sk.val.length = 32),
    ∃ r, inst.dh .DhKem25519 pk sk = ok r ∧
      (if Shared.allZero (Shared.x25519 ⟨sk.val, hs⟩ ⟨pk.val, hp⟩) then ∃ e, r = .Err e
       else ∃ v, r = .Ok v ∧ v.val = (Shared.x25519 ⟨sk.val, hs⟩ ⟨pk.val, hp⟩).val)

/-- `dh` of DHKEM(X25519) returns an error when the public key `pk` or the private key `sk`
does not have 32 bytes. RFC 9180 has no X25519 key of another length: `Npk = Nsk = 32`, and
`DeserializePublicKey` fails on an encoding of the wrong length. -/
def DhRejectsLen {C P E1 E2 : Type} (inst : HpkeCrypto C P E1 E2) : Prop :=
  ∀ (pk sk : Slice U8), (pk.val.length ≠ 32 ∨ sk.val.length ≠ 32) →
    ∃ e, inst.dh .DhKem25519 pk sk = ok (.Err e)

/-- For every 32-byte private key `sk`, `secret_to_public` of DHKEM(X25519) returns `Ok` with
`Shared.x25519 sk x25519Base`, the scalar multiple of the base point. -/
def PkIsShared {C P E1 E2 : Type} (inst : HpkeCrypto C P E1 E2) : Prop :=
  ∀ (sk : Slice U8) (hs : sk.val.length = 32),
    ∃ v, inst.secret_to_public .DhKem25519 sk = ok (.Ok v) ∧
      v.val = (Shared.x25519 ⟨sk.val, hs⟩ Shared.x25519Base).val

/-- An AEAD domain `D`: a predicate `D aadLen ptLen` on the AAD length and the plaintext
length. `SealIsShared` and `OpenIsShared` require the provider to compute the shared AEAD
model only on inputs whose lengths satisfy `D`. -/
abbrev AeadDomain := Nat → Nat → Prop

/-- `SealIsShared inst a m D` holds if `aead_seal` of `inst` computes `Shared.aeadSeal m` for
the algorithm `a` on the domain `D`. The condition applies to every `key`, `nonce`, `aad` and
`pt` with these properties:
* `key` has `stdNk a` bytes and `nonce` has 12 bytes.
* `D |aad| |pt|` and `|pt| + 16 ≤ Usize.max`.

For such inputs, `aead_seal a key nonce aad pt` returns. If `Shared.aeadSeal m key nonce aad pt`
is `some c`, the result is `Ok` with the bytes of `c`. If it is `none`, the result is an
error. -/
def SealIsShared {C P E1 E2 : Type} (inst : HpkeCrypto C P E1 E2) (a : types.AeadAlgorithm)
    (m : Shared.Aead) (D : AeadDomain) : Prop :=
  ∀ key nonce aad pt : Slice U8, key.val.length = (stdNk a).val → nonce.val.length = 12 →
    D aad.val.length pt.val.length → pt.val.length + 16 ≤ Usize.max →
    ∃ r, inst.aead_seal a key nonce aad pt = ok r ∧
      match Shared.aeadSeal m key.val nonce.val aad.val pt.val with
      | some c => ∃ v, r = .Ok v ∧ v.val = c.val
      | none => ∃ e, r = .Err e

/-- `OpenIsShared inst a m D` holds if `aead_open` of `inst` computes `Shared.aeadOpen m` for
the algorithm `a` on the domain `D`. The condition applies to every `key`, `nonce`, `aad` and
`ct` with these properties:
* `key` has `stdNk a` bytes and `nonce` has 12 bytes.
* `D |aad| (|ct| - 16)`, where `|ct| - 16` is the plaintext length, truncated at 0.

For such inputs, `aead_open a key nonce aad ct` returns. If `Shared.aeadOpen m key nonce aad ct`
is `some p`, the result is `Ok` with the bytes of `p`. If it is `none`, the result is an
error. -/
def OpenIsShared {C P E1 E2 : Type} (inst : HpkeCrypto C P E1 E2) (a : types.AeadAlgorithm)
    (m : Shared.Aead) (D : AeadDomain) : Prop :=
  ∀ key nonce aad ct : Slice U8, key.val.length = (stdNk a).val → nonce.val.length = 12 →
    D aad.val.length (ct.val.length - 16) →
    ∃ r, inst.aead_open a key nonce aad ct = ok r ∧
      match Shared.aeadOpen m key.val nonce.val aad.val ct.val with
      | some p => ∃ v, r = .Ok v ∧ v.val = p.val
      | none => ∃ e, r = .Err e

/-- `rand` has 32 bytes, and from the state `p`, `try_fill_bytes` on any 32-byte zero buffer
returns `Ok` with the buffer `rand` and some new state. The length of `rand` matches the Rust
`try_fill_bytes`, which keeps the length of the buffer. -/
def RngYields {C P E1 E2 : Type} (inst : HpkeCrypto C P E1 E2) (p : P) (rand : List U8) : Prop :=
  rand.length = 32 ∧ ∀ s : Slice U8, s.val = List.replicate 32 0#u8 →
    ∃ p' s', inst.rand_coreCryptoRngInst.RngInst.TryRngSelfNeverInst.try_fill_bytes p s =
      ok (.Ok (), p', s') ∧ s'.val = rand

/-- The premises on the provider `inst` for base-mode setup:
* `extract`, `expand`: HKDF-SHA256 Extract and Expand compute the shared models on
  `baseExtractDom` and `baseExpandDom`.
* `lengths`: `LengthsStd inst`, the RFC 9180 key, nonce and digest lengths.
* `prng`: `inst.prng` returns `ok`.
* `dh`, `pk`: `DhIsShared inst` and `PkIsShared inst`, X25519 with the shared model. -/
structure SetupSpec {C P E1 E2 : Type} (inst : HpkeCrypto C P E1 E2) : Prop where
  extract : ExtractIsSharedOn inst .HkdfSha256 baseExtractDom
  expand : ExpandIsSharedOn inst .HkdfSha256 baseExpandDom
  lengths : LengthsStd inst
  prng : ∃ p, inst.prng = ok p
  dh : DhIsShared inst
  pk : PkIsShared inst

/-- The length domain of HKDF-Expand for secret export: an info of `n ≤ 2^61 - 98` bytes and
an output of `L ≤ 65535` bytes. It contains `baseExpandDom`, where `L ≤ 255 · 32 = 8160`.

hpke-rs rejects `L > 65535` itself and passes every smaller `L` to the provider. For
`L > 8160`, `Shared.expand` has no value. So `ExpandIsSharedOn` on this domain requires an
error from the provider for `8160 < L ≤ 65535`. -/
def exportExpandDom (n L : Nat) : Prop := n ≤ 2 ^ 61 - 98 ∧ L ≤ 65535

/-- The premises of base-mode secret export: `SetupSpec`, and HKDF-SHA256 Expand computes the
shared model on the wider domain `exportExpandDom`. -/
structure ExportSpec {C P E1 E2 : Type} (inst : HpkeCrypto C P E1 E2) : Prop
    extends SetupSpec inst where
  expandExport : ExpandIsSharedOn inst .HkdfSha256 exportExpandDom

/-- The premises of base-mode seal and open: `SetupSpec`, and the AEAD `a` computes the
shared AEAD `m` on the domain `D`. -/
structure ProviderSpec {C P E1 E2 : Type} (inst : HpkeCrypto C P E1 E2) (a : types.AeadAlgorithm)
    (m : Shared.Aead) (D : AeadDomain) : Prop extends SetupSpec inst where
  aeadSeal : SealIsShared inst a m D
  aeadOpen : OpenIsShared inst a m D

end Sim
