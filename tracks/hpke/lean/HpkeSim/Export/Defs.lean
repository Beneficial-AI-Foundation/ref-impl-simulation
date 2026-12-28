/-
Copyright (c) 2026 Beneficial AI Foundation. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Beneficial AI Foundation
-/

module

public import HpkeSim.SealOpen.Defs

/-!
# Secret export: definitions

This module defines the spec functions `sendExportBase` and `receiveExportBase` of the
single-shot export API (RFC 9180 §6.2) in base mode. It also defines the output relations
`ExportRel` and `SendExportRel` of secret export. The module contains no proofs, so a
`lake comparator` challenge can import it.
-/

@[expose] public section
open Aeneas Aeneas.Std Result WP

namespace Sim
open Sim.RefPure

/-- `SendExport<MODE_BASE>(pkR, info, exporter_context, L)` for DHKEM(X25519, HKDF-SHA256)
and the AEAD `a`, with the randomness of `Encap` as the explicit input `ikmE`. It returns
`(enc, exported secret)`, or `none` on failure. -/
def sendExportBase (a : AeadId) (pkR : Shared.B32) (info expCtx : List U8) (L : Nat)
    (ikmE : List U8) : Option (Shared.B32 × List U8) := do
  let (enc, x) ← setupBaseS a pkR info ikmE
  let e ← ctxExport ⟨.x25519, a⟩ x expCtx L
  pure (enc, e)

/-- `ReceiveExport<MODE_BASE>(enc, skR, info, exporter_context, L)` for
DHKEM(X25519, HKDF-SHA256) and the AEAD `a`. It returns `none` on failure. -/
def receiveExportBase (a : AeadId) (enc skR : Shared.B32) (info expCtx : List U8) (L : Nat) :
    Option (List U8) := do
  let x ← setupBaseR a enc skR info
  ctxExport ⟨.x25519, a⟩ x expCtx L

/-- `ExportRel r s` holds if hpke-rs and hpke-spec both return `Ok` with the same bytes, or
both return an error. -/
def ExportRel (r : core.result.Result (alloc.vec.Vec U8) Real.HpkeError)
    (s : core.result.Result (Ref.hacspec_lib.Seq U8) Ref.hpke_errors.HpkeError) : Prop :=
  (∃ a b, r = .Ok a ∧ s = .Ok b ∧ a.val = b.b.val) ∨ ((∃ e, r = .Err e) ∧ ∃ e, s = .Err e)

/-- `SendExportRel r s` holds if hpke-rs and hpke-spec both return `Ok` with the same `enc`
and the same exported secret, or both return an error. -/
def SendExportRel (r : core.result.Result (alloc.vec.Vec U8 × alloc.vec.Vec U8) Real.HpkeError)
    (s : core.result.Result Ref.HPKECiphertext Ref.hpke_errors.HpkeError) : Prop :=
  (∃ a b, r = .Ok a ∧ s = .Ok b ∧ a.1.val = b.1.b.val ∧ a.2.val = b.2.b.val) ∨
  ((∃ e, r = .Err e) ∧ ∃ e, s = .Err e)

end Sim
