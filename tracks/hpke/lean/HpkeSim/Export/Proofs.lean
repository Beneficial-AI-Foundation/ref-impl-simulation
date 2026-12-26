/-
Copyright (c) 2026 Beneficial AI Foundation. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Beneficial AI Foundation
-/

module

public import HpkeSim.SealOpen.Proofs
public import HpkeSim.Witness.Proofs

/-!
# Secret export, base mode (RFC 9180 §5.3)

`Context.Export(exporter_context, L)` of hpke-rs (`Real.Context.export`) and of hpke-spec
(`Ref.Context_Export`), each against `ctxExport` of `Sim.RefPure`, and the relational theorem
that joins them. Then the same for the single-shot export API: `send_export` against
`SendExport`, and `receiver_export` against `ReceiveExport`.

The theorems hold for every AEAD identifier, export-only included, because export does not
use the AEAD. They hold for every output length `L`:
* `L ≤ 8160`: both sides return the `L` bytes of `LabeledExpand`.
* `8160 < L ≤ 65535`: hpke-spec rejects `L` itself. hpke-rs passes `L` to the provider, and the
  premise `ExportSpec` says that the provider returns an error.
* `L > 65535`: both sides reject `L` themselves.

Spec definitions that this file adds: `sendExportBase` and `receiveExportBase`, the
single-shot export API of RFC 9180 §6.2 in base mode. Output relations: `ExportRel` and
`SendExportRel`.
-/

@[expose] public section
open Aeneas Aeneas.Std Result WP

namespace Sim
open Sim.RefPure

/-! ## Spec -/

/-- `SendExport<MODE_BASE>(pkR, info, exporter_context, L)` (RFC 9180 §6.2) for
DHKEM(X25519, HKDF-SHA256) and the AEAD `a`, with the randomness of `Encap` as the explicit
input `ikmE`. Returns `(enc, exported secret)`. -/
def sendExportBase (a : AeadId) (pkR : Shared.B32) (info expCtx : List U8) (L : Nat)
    (ikmE : List U8) : Option (Shared.B32 × List U8) := do
  let (enc, x) ← setupBaseS a pkR info ikmE
  let e ← ctxExport ⟨.x25519, a⟩ x expCtx L
  pure (enc, e)

/-- `ReceiveExport<MODE_BASE>(enc, skR, info, exporter_context, L)` (RFC 9180 §6.2) for
DHKEM(X25519, HKDF-SHA256) and the AEAD `a`. -/
def receiveExportBase (a : AeadId) (enc skR : Shared.B32) (info expCtx : List U8) (L : Nat) :
    Option (List U8) := do
  let x ← setupBaseR a enc skR info
  ctxExport ⟨.x25519, a⟩ x expCtx L

/-- Above `255 · Nh = 8160` bytes, `ctxExport` has no value. -/
theorem ctxExport_none (s : Suite) (x : Ctx) (expCtx : List U8) (L : Nat) (h : 8160 < L) :
    ctxExport s x expCtx L = none := by
  simp [ctxExport, Nat.not_le.mpr h]

/-- The output relation of export: both sides return `Ok` with the same bytes, or both sides
return an error. -/
def ExportRel (r : core.result.Result (alloc.vec.Vec U8) Real.HpkeError)
    (s : core.result.Result (Ref.hacspec_lib.Seq U8) Ref.hpke_errors.HpkeError) : Prop :=
  (∃ a b, r = .Ok a ∧ s = .Ok b ∧ a.val = b.b.val) ∨ ((∃ e, r = .Err e) ∧ ∃ e, s = .Err e)

/-- The output relation of single-shot sender export: both sides return `Ok` with the same
`enc` and the same exported secret, or both sides return an error. -/
def SendExportRel (r : core.result.Result (alloc.vec.Vec U8 × alloc.vec.Vec U8) Real.HpkeError)
    (s : core.result.Result Ref.HPKECiphertext Ref.hpke_errors.HpkeError) : Prop :=
  (∃ a b, r = .Ok a ∧ s = .Ok b ∧ a.1.val = b.1.b.val ∧ a.2.val = b.2.b.val) ∨
  ((∃ e, r = .Err e) ∧ ∃ e, s = .Err e)

/-! ## Bytes and helpers -/

def lSec : List U8 := [115#u8, 101#u8, 99#u8]

/-- The bytes of the string literal `"sec"` are `lSec`. -/
theorem str_sec : (toStr "sec").val = lSec := by decide +kernel

/-- `lSec` is the ASCII encoding of `"sec"`. -/
theorem lSec_eq : lSec = ascii "sec" := by rw [ascii_sec]; rfl

/-- `Ref.sec_label` succeeds and returns `lSec`, the bytes of `"sec"`. -/
theorem ref_sec_label : Ref.sec_label ⦃ s => s.b.val = lSec ⦄ := ref_lit _ _ _

/-- The suite id bytes have 10 bytes. -/
theorem suiteBytes_length (k : Ref.hpke_kem.KEM) (d : Ref.hpke_kdf.KDF) (a : Ref.hpke_aead.AEAD) :
    (suiteBytes k d a).length = 10 := by
  simp [suiteBytes, be16_length, hpkeStr]

/-- Every real AEAD identifier has a reference AEAD identifier related by `AeadRel`. -/
theorem AeadRel.exists_ref (ra : Real.hpke_rs_crypto.types.AeadAlgorithm) : ∃ a, AeadRel a ra := by
  cases ra <;> first
    | exact ⟨_, .aes128⟩ | exact ⟨_, .aes256⟩ | exact ⟨_, .chacha⟩ | exact ⟨_, .export⟩

/-- HKDF-SHA256 Expand has no value above `255 · 32 = 8160` bytes. -/
theorem expand_sha256_none (prk info : List U8) (L : Nat) (h : 8160 < L) :
    Shared.expand .sha256 prk info L = none := by
  simp [Shared.expand, show ¬ L ≤ 255 * Shared.hashLen .sha256 by simp only [Shared.hashLen]; omega]

/-- Let `x` be the closed form of a real `labeled_expand` result for HKDF-SHA256 with
`L > 8160`: `Ok v` if Expand returns `v`, and an error if it fails. Then `x` is an error. -/
theorem real_expand_err {prk info : List U8} {L : Nat}
    {r : core.result.Result (alloc.vec.Vec U8) Real.hpke_rs_crypto.error.Error}
    (hr : match Shared.expand .sha256 prk info L with
      | some v => r = .Ok v
      | none => ∃ e, r = .Err e) (hL : 8160 < L) : ∃ e, r = .Err e := by
  rw [expand_sha256_none _ _ _ hL] at hr; exact hr

/-! ## Reference half -/

/-- If `L > 255 · Nh`, the reference `LabeledExpand` returns an error. -/
theorem ref_labeled_expand_long (alg : Ref.hpke_kdf.KDF) (hS : alg = .HKDF_SHA256)
    (suite prk label info : Ref.hacspec_lib.Seq U8) (L : Usize) (hL : 255 * nhRef alg < L.val) :
    Ref.hpke_kdf.LabeledExpand alg suite prk label info L ⦃ r => ∃ e, r = .Err e ⦄ := by
  subst hS
  unfold Ref.hpke_kdf.LabeledExpand
  have hn : Ref.hpke_kdf.Nh .HKDF_SHA256 ⦃ n => n.val = 32 ⦄ := by
    simp [Ref.hpke_kdf.Nh]
  apply spec_bind hn; intro n hn'
  have hm : (255#usize * n) ⦃ m => m.val = 255 * 32 ⦄ := by
    step*
  apply spec_bind hm; intro m hm'
  simp only [nhRef] at hL
  have hgt : L > m := by simp only [gt_iff_lt]; scalar_tac
  simp [hgt]

/-- The reference `Context_Export` agrees with `ctxExport`.

Premises:
* Suite: base mode, DHKEM(X25519, HKDF-SHA256), HKDF-SHA256 and any AEAD `a`, export-only
  included.
* Lengths: `22 + |exporter_context| ≤ Usize.max`.

Conclusion: `Context_Export` on the context `t` agrees with
`ctxExport (X25519, a) (refCtx t) exporter_context L`. It returns `Ok` with the bytes of the
spec value when that is `some`, and an error when it is `none`, that is when `L > 8160`. -/
theorem ref_context_export_spec (a : Ref.hpke_aead.AEAD)
    (t : Ref.hacspec_lib.Seq U8 × Ref.hacspec_lib.Seq U8 × U64 × Ref.hacspec_lib.Seq U8)
    (expCtx : Ref.hacspec_lib.Seq U8) (L : Usize)
    (hctx : 22 + expCtx.b.val.length ≤ Usize.max) :
    Ref.Context_Export (.mode_base, .DHKEM_X25519_HKDF_SHA256, .HKDF_SHA256, a) t expCtx L ⦃ s =>
      Agrees s (ctxExport ⟨.x25519, refAead a⟩ (refCtx t) expCtx.b.val L.val)
        (fun q v => q.b.val = v) ⦄ := by
  obtain ⟨key, nonce, sq, ex⟩ := t
  unfold Ref.Context_Export
  apply spec_bind (ref_suite_id .mode_base .DHKEM_X25519_HKDF_SHA256 .HKDF_SHA256 a); intro s hs
  apply spec_bind ref_sec_label; intro l hl
  have hsl : s.b.val.length = 10 := by rw [hs, suiteBytes_length]
  by_cases hL : L.val ≤ 8160
  · apply spec_mono (ref_labeled_expand .HKDF_SHA256 rfl s ex l expCtx L (by simpa [nhRef] using hL)
      (by simp [hsl, hl, lSec, hpkeV1]; omega))
    intro r hr
    simp only [refHash] at hr
    obtain ⟨v, hv, rfl⟩ := ref_expand_ok hr (by simpa using hL)
    have hv' : Shared.expand .sha256 ex.b.val
        (i2osp L.val 2 ++ hpkeV1 ++ Suite.id ⟨.x25519, refAead a⟩ ++ ascii "sec" ++ expCtx.b.val)
        L.val = some v := by
      rw [← be16_cast L (by omega), ← lSec_eq, ← hl,
        show Suite.id ⟨.x25519, refAead a⟩ = s.b.val by rw [hs, suiteBytes_eq]; rfl]
      exact hv
    simp only [Agrees, ctxExport, hL, ↓reduceDIte, refCtx]
    exact ⟨_, rfl, (labeledExpand_of_expand hv').symm⟩
  · apply spec_mono (ref_labeled_expand_long .HKDF_SHA256 rfl s ex l expCtx L
      (by simp only [nhRef]; omega))
    rintro r ⟨e, rfl⟩
    simp [Agrees, ctxExport, hL]

/-! ## Real half -/

/-- If `len > 65535`, the real `labeled_expand` returns an error. -/
theorem real_labeled_expand_long {C P E1 E2 : Type} (inst : Real.hpke_rs_crypto.HpkeCrypto C P E1 E2)
    (alg : Real.hpke_rs_crypto.types.KdfAlgorithm)
    (prk suite : Slice U8) (label : Str) (info : Slice U8) (len : Usize) (hlen : 65535 < len.val) :
    Real.kdf.labeled_expand inst alg prk suite label info len ⦃ r => ∃ e, r = .Err e ⦄ := by
  unfold Real.kdf.labeled_expand
  simp only [core.convert.IntoFrom.into, bind_ok]
  have hgt : len > core.convert.num.FromUsizeU16.from core.num.U16.MAX := by
    have := core.convert.num.FromUsizeU16.from_val_eq core.num.U16.MAX
    have h2 : (core.num.U16.MAX).val = 65535 := by simp [core.num.U16.MAX, U16.rMax]
    simp only [gt_iff_lt]; scalar_tac
  simp [hgt]

/-- The error closure of `Context.export` succeeds on every crypto error. -/
theorem real_export_call_once {C P E1 E2 : Type} (inst : Real.hpke_rs_crypto.HpkeCrypto C P E1 E2)
    (c : Real.Context.export.closure C P E1 E2) (e : Real.hpke_rs_crypto.error.Error) :
    Real.Context.export.closure.Insts.CoreOpsFunctionFnOnceTupleErrorHpkeError.call_once inst c e
      ⦃ _ => True ⦄ := by
  unfold Real.Context.export.closure.Insts.CoreOpsFunctionFnOnceTupleErrorHpkeError.call_once
  apply spec_bind (Pₘ := fun _ => True)
  · unfold core.fmt.rt.Argument.new_display
    exact (spec_ok (α := core.fmt.rt.Argument) ()).mpr trivial
  intro _ _
  apply spec_bind (Pₘ := fun _ => True)
  · unfold core.fmt.Arguments.new
    exact (spec_ok (α := core.fmt.Arguments) ()).mpr trivial
  intro _ _
  simp [alloc.fmt.format, core.hint.must_use]

/-- The error closure of `Context.export` maps every crypto error to an error. -/
theorem real_export_map_err {C P E1 E2 : Type} (inst : Real.hpke_rs_crypto.HpkeCrypto C P E1 E2)
    (e : Real.hpke_rs_crypto.error.Error) :
    core.result.Result.map_err
      (Real.Context.export.closure.Insts.CoreOpsFunctionFnOnceTupleErrorHpkeError inst)
      (.Err e : core.result.Result (alloc.vec.Vec U8) Real.hpke_rs_crypto.error.Error) () ⦃ r =>
      ∃ h, r = .Err h ⦄ := by
  simp only [core.result.Result.map_err]
  apply spec_bind (real_export_call_once inst () e)
  intro h _
  simp

/-- hpke-rs `Context.export` agrees with `ctxExport`.

Premises:
* Suite: the context uses DHKEM(X25519, HKDF-SHA256), HKDF-SHA256 and any AEAD, export-only
  included.
* Provider: HKDF-SHA256 Expand computes the shared model on `exportExpandDom`.
* Context: the exporter secret has 32 bytes, the `Nh` of HKDF-SHA256.
* Lengths: `|exporter_context| ≤ 2^61 - 120` (RFC 9180, Table 4) and
  `22 + |exporter_context| ≤ Usize.max`.

Conclusion: `Context.export c exporter_context L` agrees with
`ctxExport (X25519, realAead c.hpke.aead_id) (realCtx c) exporter_context L`. It returns `Ok`
with the bytes of the spec value when that is `some`, and an error when it is `none`, that is
when `L > 8160`. -/
theorem real_context_export_spec {C P E1 E2 : Type}
    (inst : Real.hpke_rs_crypto.HpkeCrypto C P E1 E2) (c : Real.Context C P E1 E2)
    (hkem : c.hpke.kem_id = .DhKem25519) (hkdf : c.hpke.kdf_id = .HkdfSha256)
    (hE : ExpandIsSharedOn inst .HkdfSha256 exportExpandDom)
    (hexp : c.exporter_secret.val.length = 32)
    (expCtx : Slice U8) (L : Usize)
    (hctx : expCtx.val.length ≤ 2 ^ 61 - 120) (hctx' : 22 + expCtx.val.length ≤ Usize.max) :
    Real.Context.export inst c expCtx L ⦃ r =>
      Agrees r (ctxExport ⟨.x25519, realAead c.hpke.aead_id⟩ (realCtx c) expCtx.val L.val)
        (fun v p => v.val = p) ⦄ := by
  obtain ⟨a, ha⟩ := AeadRel.exists_ref c.hpke.aead_id
  unfold Real.Context.export
  apply spec_bind (real_ciphersuite inst c.hpke .DHKEM_X25519_HKDF_SHA256 .HKDF_SHA256 a
    (by rw [hkem]; exact .x25519) (by rw [hkdf]; exact .sha256) ha); intro v hv
  have hvl : (alloc.vec.Vec.deref v).val.length = 10 := by rw [deref_val, hv, suiteBytes_length]
  have hvl' : v.val.length = 10 := by rw [hv, suiteBytes_length]
  have hsid : (alloc.vec.Vec.deref v).val = Suite.id ⟨.x25519, realAead c.hpke.aead_id⟩ := by
    rw [deref_val, hv, suiteBytes_eq, ha.realAead]; rfl
  have hprk : (alloc.vec.Vec.deref c.exporter_secret).val.length =
      Shared.hashLen (kdfHash .HkdfSha256) := by
    rw [deref_val, hexp]; rfl
  rw [hkdf]
  by_cases hL : L.val ≤ 65535
  · apply spec_bind (real_labeled_expand inst .HkdfSha256 hE _ _ _ _ L hprk hL
      (by simp [hvl', str_sec, lSec, hpkeV1]; omega)
      ⟨by simp [hvl', str_sec, lSec, hpkeV1]; omega, hL⟩)
    intro r hr
    simp only [kdfHash] at hr
    by_cases hL' : L.val ≤ 8160
    · obtain ⟨w, hw, rfl⟩ := real_expand_ok hr (by simpa using hL')
      have hw' : Shared.expand .sha256 (realCtx c).exporter
          (i2osp L.val 2 ++ hpkeV1 ++ Suite.id ⟨.x25519, realAead c.hpke.aead_id⟩ ++
            ascii "sec" ++ expCtx.val) L.val = some w := by
        rw [← be16_cast L (by omega), ← lSec_eq, ← str_sec, ← hsid]
        simpa [realCtx] using hw
      simp only [core.result.Result.map_err, spec_ok, Agrees, ctxExport, hL', ↓reduceDIte]
      exact ⟨_, rfl, (labeledExpand_of_expand hw').symm⟩
    · obtain ⟨e, rfl⟩ := real_expand_err hr (by omega)
      apply spec_mono (real_export_map_err inst e)
      rintro _ ⟨h, rfl⟩
      simp [Agrees, ctxExport, hL']
  · apply spec_bind (real_labeled_expand_long inst .HkdfSha256 _ _ _ _ L (by omega))
    rintro r ⟨e, rfl⟩
    apply spec_mono (real_export_map_err inst e)
    rintro _ ⟨h, rfl⟩
    simp [Agrees, ctxExport, show ¬ L.val ≤ 8160 by omega]

/-! ## Relational theorem for `Context.export` -/

/-- `Context.Export` in hpke-rs and in hpke-spec.

Premises:
* Suite: the real context uses DHKEM(X25519, HKDF-SHA256), HKDF-SHA256 and the AEAD
  `c.hpke.aead_id`, export-only included. The reference configuration is base mode,
  DHKEM(X25519, HKDF-SHA256), HKDF-SHA256 and `a`, with `AeadRel a c.hpke.aead_id`.
* Provider: HKDF-SHA256 Expand computes the shared model on `exportExpandDom`.
* Contexts: `CtxRel c t`, and the exporter secret has 32 bytes.
* Inputs: the exporter contexts have the same bytes. Both sides get the same `L`.
* Lengths: `|exporter_context| ≤ 2^61 - 120` and `22 + |exporter_context| ≤ Usize.max`.

Conclusion: `Context.export` and `Context_Export` both return, and their results satisfy
`ExportRel`: the same bytes, or an error on both sides. This holds for every `L`. -/
theorem context_export_refines {C P E1 E2 : Type}
    (inst : Real.hpke_rs_crypto.HpkeCrypto C P E1 E2) (c : Real.Context C P E1 E2)
    (hkem : c.hpke.kem_id = .DhKem25519) (hkdf : c.hpke.kdf_id = .HkdfSha256)
    (hE : ExpandIsSharedOn inst .HkdfSha256 exportExpandDom)
    (a : Ref.hpke_aead.AEAD) (ha : AeadRel a c.hpke.aead_id)
    (t : Ref.hacspec_lib.Seq U8 × Ref.hacspec_lib.Seq U8 × U64 × Ref.hacspec_lib.Seq U8)
    (hct : CtxRel c t) (hexp : c.exporter_secret.val.length = 32)
    (expCtx : Slice U8) (rexpCtx : Ref.hacspec_lib.Seq U8) (L : Usize)
    (h1 : rexpCtx.b.val = expCtx.val)
    (hctx : expCtx.val.length ≤ 2 ^ 61 - 120) (hctx' : 22 + expCtx.val.length ≤ Usize.max) :
    rel (Real.Context.export inst c expCtx L)
      (Ref.Context_Export (.mode_base, .DHKEM_X25519_HKDF_SHA256, .HKDF_SHA256, a) t rexpCtx L)
      ExportRel := by
  apply rel_of_specs
    (real_context_export_spec inst c hkem hkdf hE hexp expCtx L hctx hctx')
    (ref_context_export_spec a t rexpCtx L (by rw [h1]; exact hctx'))
  intro r s hr hs
  have hx : ctxExport ⟨.x25519, refAead a⟩ (refCtx t) rexpCtx.b.val L.val =
      ctxExport ⟨.x25519, realAead c.hpke.aead_id⟩ (realCtx c) expCtx.val L.val := by
    rw [h1, ha.realAead]
    simp only [ctxExport, refCtx, realCtx, hct.2.2.2]
  rw [hx] at hs
  unfold ExportRel
  cases ho : ctxExport ⟨.x25519, realAead c.hpke.aead_id⟩ (realCtx c) expCtx.val L.val with
  | none =>
    rw [ho] at hr hs
    exact Or.inr ⟨hr, hs⟩
  | some v =>
    rw [ho] at hr hs
    obtain ⟨x, hx, hx1⟩ := hr; obtain ⟨y, hy, hy1⟩ := hs
    exact Or.inl ⟨x, y, hx, hy, hx1.trans hy1.symm⟩

/-! ## Single-shot export API, reference half -/

/-- The reference `SendExport` in base mode agrees with `sendExportBase`.

Premises:
* Suite: base mode, DHKEM(X25519, HKDF-SHA256), HKDF-SHA256 and any AEAD `a`, export-only
  included.
* Inputs: the optional arguments are `none`. The randomness `rrand` is the input keying
  material of `DeriveKeyPair`.
* Lengths: `|pkR| = 32`, `19 + |rrand| ≤ Usize.max`, `200 + |info| ≤ Usize.max` and
  `22 + |exporter_context| ≤ Usize.max`.

Conclusion: `SendExport` agrees with `sendExportBase (refAead a) pkR info exporter_context L
rrand`: it returns `Ok (enc, secret)` with the same bytes when that is `some`, and an error
when it is `none`. -/
theorem ref_send_export_spec (a : Ref.hpke_aead.AEAD)
    (rpkR rinfo rexpCtx rrand : Ref.hacspec_lib.Seq U8) (L : Usize)
    (hpk : rpkR.b.val.length = 32) (hrand : 19 + rrand.b.val.length ≤ Usize.max)
    (hinfo : 200 + rinfo.b.val.length ≤ Usize.max)
    (hctx : 22 + rexpCtx.b.val.length ≤ Usize.max) :
    Ref.SendExport (.mode_base, .DHKEM_X25519_HKDF_SHA256, .HKDF_SHA256, a) rpkR rinfo rexpCtx L
        none none none rrand ⦃ s =>
      Agrees s (sendExportBase (refAead a) ⟨rpkR.b.val, hpk⟩ rinfo.b.val rexpCtx.b.val L.val
        rrand.b.val) (fun q v => q.1.b.val = v.1.val ∧ q.2.b.val = v.2) ⦄ := by
  unfold Ref.SendExport
  apply spec_bind (ref_setup_base_s_spec a rpkR rinfo rrand hpk hrand hinfo); intro r hr
  simp only [sendExportBase]
  rcases ho : setupBaseS (refAead a) ⟨rpkR.b.val, hpk⟩ rinfo.b.val rrand.b.val with _ | ⟨enc, x⟩
  · rw [ho] at hr; obtain ⟨e, rfl⟩ := hr
    simp [core.result.Result.Insts.CoreOpsTry.branch, Agrees,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
  · rw [ho] at hr; obtain ⟨⟨qenc, t⟩, rfl, h1, h2⟩ := hr
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
    apply spec_bind (ref_context_export_spec a t rexpCtx L hctx); intro r1 hr1
    rw [h2] at hr1
    cases hc : ctxExport ⟨.x25519, refAead a⟩ x rexpCtx.b.val L.val with
    | none =>
      rw [hc] at hr1; obtain ⟨e, rfl⟩ := hr1
      simp [Agrees, hc,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
    | some w =>
      rw [hc] at hr1; obtain ⟨v, rfl, hv⟩ := hr1
      simp only [bind_ok, spec_ok, Agrees, hc, Option.bind_eq_bind, Option.bind_some,
        Option.pure_def]
      exact ⟨_, rfl, h1, hv⟩

/-- The reference `ReceiveExport` in base mode agrees with `receiveExportBase`.

Premises:
* Suite: base mode, DHKEM(X25519, HKDF-SHA256), HKDF-SHA256 and any AEAD `a`, export-only
  included.
* Inputs: the optional arguments are `none`. The ciphertext part of `(renc, rct)` is not used.
* Lengths: `|enc| = 32`, `|skR| = 32`, `200 + |info| ≤ Usize.max` and
  `22 + |exporter_context| ≤ Usize.max`.

Conclusion: `ReceiveExport` agrees with
`receiveExportBase (refAead a) enc skR info exporter_context L`: it returns `Ok` with the same
bytes when that is `some`, and an error when it is `none`. -/
theorem ref_receive_export_spec (a : Ref.hpke_aead.AEAD)
    (renc rct rskR rinfo rexpCtx : Ref.hacspec_lib.Seq U8) (L : Usize)
    (henc : renc.b.val.length = 32) (hsk : rskR.b.val.length = 32)
    (hinfo : 200 + rinfo.b.val.length ≤ Usize.max)
    (hctx : 22 + rexpCtx.b.val.length ≤ Usize.max) :
    Ref.ReceiveExport (.mode_base, .DHKEM_X25519_HKDF_SHA256, .HKDF_SHA256, a) (renc, rct) rskR
        rinfo rexpCtx L none none none ⦃ s =>
      Agrees s (receiveExportBase (refAead a) ⟨renc.b.val, henc⟩ ⟨rskR.b.val, hsk⟩ rinfo.b.val
        rexpCtx.b.val L.val) (fun q v => q.b.val = v) ⦄ := by
  unfold Ref.ReceiveExport
  apply spec_bind (ref_setup_base_r_spec a renc rskR rinfo henc hsk hinfo); intro r hr
  simp only [receiveExportBase]
  rcases ho : setupBaseR (refAead a) ⟨renc.b.val, henc⟩ ⟨rskR.b.val, hsk⟩ rinfo.b.val with _ | x
  · rw [ho] at hr; obtain ⟨e, rfl⟩ := hr
    simp [core.result.Result.Insts.CoreOpsTry.branch, Agrees,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
  · rw [ho] at hr; obtain ⟨t, rfl, h2⟩ := hr
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, Option.bind_eq_bind,
      Option.bind_some]
    have := ref_context_export_spec a t rexpCtx L hctx
    rwa [h2] at this

/-! ## Single-shot export API, real half -/

/-- hpke-rs `send_export` in base mode agrees with `sendExportBase`.

Premises:
* Suite: `self` is in base mode with DHKEM(X25519, HKDF-SHA256), HKDF-SHA256 and any AEAD,
  export-only included.
* Provider: `inst` satisfies `ExportSpec`. Its generator yields the 32 bytes `rand` from
  `self.prng`.
* Inputs: the optional arguments are `none`.
* Lengths: `|pkR| = 32`, `200 + |info| ≤ Usize.max`, `|info| ≤ maxInfoLen`,
  `|exporter_context| ≤ 2^61 - 120` and `22 + |exporter_context| ≤ Usize.max`.

Conclusion: `send_export` agrees with
`sendExportBase (realAead self.aead_id) pkR info exporter_context L rand`: it returns
`Ok (enc, secret)` with the same bytes when that is `some`, and an error when it is `none`. -/
theorem real_send_export_spec {C P E1 E2 : Type} (inst : Real.hpke_rs_crypto.HpkeCrypto C P E1 E2)
    (self : Real.Hpke C P E1 E2) (hm : self.mode = .Base) (hkem : self.kem_id = .DhKem25519)
    (hkdf : self.kdf_id = .HkdfSha256) (hS : ExportSpec inst)
    (rand : List U8) (hR : RngYields inst self.prng rand)
    (pkR : Real.HpkePublicKey) (info expCtx : Slice U8) (L : Usize)
    (hpkR : pkR.value.val.length = 32)
    (hinfo : 200 + info.val.length ≤ Usize.max) (hinfo' : info.val.length ≤ maxInfoLen)
    (hctx : expCtx.val.length ≤ 2 ^ 61 - 120) (hctx' : 22 + expCtx.val.length ≤ Usize.max) :
    Real.Hpke.send_export inst self pkR info none none none expCtx L ⦃ r =>
      Agrees r.1 (sendExportBase (realAead self.aead_id) ⟨pkR.value.val, hpkR⟩ info.val expCtx.val
        L.val rand) (fun a v => a.1.val = v.1.val ∧ a.2.val = v.2) ⦄ := by
  unfold Real.Hpke.send_export
  apply spec_bind (real_setup_sender_spec inst self hm hkem hkdf hS.toSetupSpec rand hR pkR info
    hpkR hinfo hinfo')
  rintro ⟨r, self1⟩ hr
  simp only [sendExportBase]
  rcases ho : setupBaseS (realAead self.aead_id) ⟨pkR.value.val, hpkR⟩ info.val rand with
    _ | ⟨enc, x⟩
  · rw [ho] at hr; obtain ⟨e, rfl⟩ := hr
    simp [core.result.Result.Insts.CoreOpsTry.branch, Agrees,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
  · rw [ho] at hr; obtain ⟨⟨venc, c⟩, rfl, h1, h2, -, h3, h4, h5⟩ := hr
    obtain ⟨⟨-, -, -, hex⟩, -⟩ := setupBaseS_wf ho
    subst h2
    change spec (Std.bind (ok (core.ops.control_flow.ControlFlow.Continue (venc, c))) _) _
    simp only [bind_ok]
    apply spec_bind (real_context_export_spec inst c (by rw [h3, hkem]) (by rw [h4, hkdf])
      hS.expandExport hex expCtx L hctx hctx')
    intro r1 hr1
    rw [h5] at hr1
    cases hc : ctxExport ⟨.x25519, realAead self.aead_id⟩ (realCtx c) expCtx.val L.val with
    | none =>
      rw [hc] at hr1; obtain ⟨e, rfl⟩ := hr1
      simp [core.result.Result.Insts.CoreOpsTry.branch, Agrees, hc,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
    | some w =>
      rw [hc] at hr1; obtain ⟨v, rfl, hv⟩ := hr1
      simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, spec_ok, Agrees, hc,
        Option.bind_eq_bind, Option.bind_some, Option.pure_def]
      exact ⟨_, rfl, h1, hv⟩

/-- hpke-rs `receiver_export` in base mode agrees with `receiveExportBase`.

Premises:
* Suite: `self` is in base mode with DHKEM(X25519, HKDF-SHA256), HKDF-SHA256 and any AEAD,
  export-only included.
* Provider: `inst` satisfies `ExportSpec`.
* Inputs: the optional arguments are `none`.
* Lengths: `|enc| = 32`, `|skR| = 32`, `200 + |info| ≤ Usize.max`, `|info| ≤ maxInfoLen`,
  `|exporter_context| ≤ 2^61 - 120` and `22 + |exporter_context| ≤ Usize.max`.

Conclusion: `receiver_export` agrees with
`receiveExportBase (realAead self.aead_id) enc skR info exporter_context L`: it returns `Ok`
with the same bytes when that is `some`, and an error when it is `none`. -/
theorem real_receiver_export_spec {C P E1 E2 : Type}
    (inst : Real.hpke_rs_crypto.HpkeCrypto C P E1 E2)
    (self : Real.Hpke C P E1 E2) (hm : self.mode = .Base) (hkem : self.kem_id = .DhKem25519)
    (hkdf : self.kdf_id = .HkdfSha256) (hS : ExportSpec inst)
    (enc : Slice U8) (skR : Real.HpkePrivateKey) (info expCtx : Slice U8) (L : Usize)
    (henc : enc.val.length = 32) (hsk : skR.value.val.length = 32)
    (hinfo : 200 + info.val.length ≤ Usize.max) (hinfo' : info.val.length ≤ maxInfoLen)
    (hctx : expCtx.val.length ≤ 2 ^ 61 - 120) (hctx' : 22 + expCtx.val.length ≤ Usize.max) :
    Real.Hpke.receiver_export inst self enc skR info none none none expCtx L ⦃ r =>
      Agrees r (receiveExportBase (realAead self.aead_id) ⟨enc.val, henc⟩ ⟨skR.value.val, hsk⟩
        info.val expCtx.val L.val) (fun v p => v.val = p) ⦄ := by
  unfold Real.Hpke.receiver_export
  apply spec_bind (real_setup_receiver_spec inst self hm hkem hkdf hS.toSetupSpec enc skR info
    henc hsk hinfo hinfo')
  intro r hr
  simp only [receiveExportBase]
  rcases ho : setupBaseR (realAead self.aead_id) ⟨enc.val, henc⟩ ⟨skR.value.val, hsk⟩ info.val with
    _ | x
  · rw [ho] at hr; obtain ⟨e, rfl⟩ := hr
    simp [core.result.Result.Insts.CoreOpsTry.branch, Agrees,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
  · rw [ho] at hr; obtain ⟨c, rfl, h1, -, h3, h4, h5⟩ := hr
    obtain ⟨⟨-, -, -, hex⟩, -⟩ := setupBaseR_wf ho
    subst h1
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, Option.bind_eq_bind,
      Option.bind_some]
    have := real_context_export_spec inst c (by rw [h3, hkem]) (by rw [h4, hkdf])
      hS.expandExport hex expCtx L hctx hctx'
    rwa [h5] at this

/-! ## Single-shot export API, relational theorems -/

/-- Single-shot sender export in base mode.

Premises:
* Suite: `self` uses base mode, DHKEM(X25519, HKDF-SHA256), HKDF-SHA256 and any AEAD,
  export-only included. The reference AEAD `a` satisfies `AeadRel a self.aead_id`.
* Provider: `inst` satisfies `ExportSpec`. Its generator yields the 32 bytes `rand` from
  `self.prng`.
* Inputs: both sides get the same `pkR`, `info` and `exporter_context`, the same `L`, and no
  PSK, no PSK id and no sender key (`none`). The reference randomness is `rand`.
* Lengths: `|pkR| = 32`, `200 + |info| ≤ Usize.max`, `|info| ≤ maxInfoLen`,
  `|exporter_context| ≤ 2^61 - 120` and `22 + |exporter_context| ≤ Usize.max`.

Conclusion: hpke-rs `send_export` and hpke-spec `SendExport` both return, and their results
satisfy `SendExportRel`: the same `enc` and the same exported secret, or an error on both
sides. This holds for every `L`. -/
theorem send_export_refines {C P E1 E2 : Type} (inst : Real.hpke_rs_crypto.HpkeCrypto C P E1 E2)
    (self : Real.Hpke C P E1 E2) (hm : self.mode = .Base) (hkem : self.kem_id = .DhKem25519)
    (hkdf : self.kdf_id = .HkdfSha256) (hS : ExportSpec inst)
    (rand : List U8) (hR : RngYields inst self.prng rand)
    (a : Ref.hpke_aead.AEAD) (ha : AeadRel a self.aead_id)
    (pkR : Real.HpkePublicKey) (info expCtx : Slice U8) (L : Usize)
    (rpkR rinfo rexpCtx rrand : Ref.hacspec_lib.Seq U8)
    (h1 : rpkR.b.val = pkR.value.val) (h2 : rinfo.b.val = info.val)
    (h3 : rexpCtx.b.val = expCtx.val) (h4 : rrand.b.val = rand)
    (hpkR : pkR.value.val.length = 32)
    (hinfo : 200 + info.val.length ≤ Usize.max) (hinfo' : info.val.length ≤ maxInfoLen)
    (hctx : expCtx.val.length ≤ 2 ^ 61 - 120) (hctx' : 22 + expCtx.val.length ≤ Usize.max) :
    rel (Real.Hpke.send_export inst self pkR info none none none expCtx L)
      (Ref.SendExport (.mode_base, .DHKEM_X25519_HKDF_SHA256, .HKDF_SHA256, a) rpkR rinfo rexpCtx L
        none none none rrand)
      (fun r s => SendExportRel r.1 s) := by
  have hrpk : rpkR.b.val.length = 32 := by rw [h1, hpkR]
  have hrand : 19 + rrand.b.val.length ≤ Usize.max := by rw [h4, hR.1]; scalar_tac
  apply rel_of_specs
    (real_send_export_spec inst self hm hkem hkdf hS rand hR pkR info expCtx L hpkR hinfo hinfo'
      hctx hctx')
    (ref_send_export_spec a rpkR rinfo rexpCtx rrand L hrpk hrand (by rw [h2]; exact hinfo)
      (by rw [h3]; exact hctx'))
  intro r s hr hs
  have hk : (⟨rpkR.b.val, hrpk⟩ : Shared.B32) = ⟨pkR.value.val, hpkR⟩ := Subtype.ext h1
  rw [hk, h2, h3, h4, ← ha.realAead] at hs
  unfold SendExportRel
  cases ho : sendExportBase (realAead self.aead_id) ⟨pkR.value.val, hpkR⟩ info.val expCtx.val
      L.val rand with
  | none =>
    rw [ho] at hr hs
    exact Or.inr ⟨hr, hs⟩
  | some v =>
    rw [ho] at hr hs
    obtain ⟨x, hx, hx1, hx2⟩ := hr; obtain ⟨y, hy, hy1, hy2⟩ := hs
    exact Or.inl ⟨x, y, hx, hy, hx1.trans hy1.symm, hx2.trans hy2.symm⟩

/-- Single-shot receiver export in base mode.

Premises:
* Suite: `self` uses base mode, DHKEM(X25519, HKDF-SHA256), HKDF-SHA256 and any AEAD,
  export-only included. The reference AEAD `a` satisfies `AeadRel a self.aead_id`.
* Provider: `inst` satisfies `ExportSpec`.
* Inputs: both sides get the same `enc`, `skR`, `info` and `exporter_context`, the same `L`,
  and no PSK, no PSK id and no sender key (`none`). The reference ciphertext part `rct` is
  not used.
* Lengths: `|enc| = 32`, `|skR| = 32`, `200 + |info| ≤ Usize.max`, `|info| ≤ maxInfoLen`,
  `|exporter_context| ≤ 2^61 - 120` and `22 + |exporter_context| ≤ Usize.max`.

Conclusion: hpke-rs `receiver_export` and hpke-spec `ReceiveExport` both return, and their
results satisfy `ExportRel`: the same exported secret, or an error on both sides. This holds
for every `L`. -/
theorem receiver_export_refines {C P E1 E2 : Type}
    (inst : Real.hpke_rs_crypto.HpkeCrypto C P E1 E2)
    (self : Real.Hpke C P E1 E2) (hm : self.mode = .Base) (hkem : self.kem_id = .DhKem25519)
    (hkdf : self.kdf_id = .HkdfSha256) (hS : ExportSpec inst)
    (a : Ref.hpke_aead.AEAD) (ha : AeadRel a self.aead_id)
    (enc : Slice U8) (skR : Real.HpkePrivateKey) (info expCtx : Slice U8) (L : Usize)
    (renc rct rskR rinfo rexpCtx : Ref.hacspec_lib.Seq U8)
    (h1 : renc.b.val = enc.val) (h2 : rskR.b.val = skR.value.val) (h3 : rinfo.b.val = info.val)
    (h4 : rexpCtx.b.val = expCtx.val)
    (henc : enc.val.length = 32) (hsk : skR.value.val.length = 32)
    (hinfo : 200 + info.val.length ≤ Usize.max) (hinfo' : info.val.length ≤ maxInfoLen)
    (hctx : expCtx.val.length ≤ 2 ^ 61 - 120) (hctx' : 22 + expCtx.val.length ≤ Usize.max) :
    rel (Real.Hpke.receiver_export inst self enc skR info none none none expCtx L)
      (Ref.ReceiveExport (.mode_base, .DHKEM_X25519_HKDF_SHA256, .HKDF_SHA256, a) (renc, rct) rskR
        rinfo rexpCtx L none none none)
      ExportRel := by
  have hrenc : renc.b.val.length = 32 := by rw [h1, henc]
  have hrsk : rskR.b.val.length = 32 := by rw [h2, hsk]
  apply rel_of_specs
    (real_receiver_export_spec inst self hm hkem hkdf hS enc skR info expCtx L henc hsk hinfo
      hinfo' hctx hctx')
    (ref_receive_export_spec a renc rct rskR rinfo rexpCtx L hrenc hrsk (by rw [h3]; exact hinfo)
      (by rw [h4]; exact hctx'))
  intro r s hr hs
  have he : (⟨renc.b.val, hrenc⟩ : Shared.B32) = ⟨enc.val, henc⟩ := Subtype.ext h1
  have hk : (⟨rskR.b.val, hrsk⟩ : Shared.B32) = ⟨skR.value.val, hsk⟩ := Subtype.ext h2
  rw [he, hk, h3, h4, ← ha.realAead] at hs
  unfold ExportRel
  cases ho : receiveExportBase (realAead self.aead_id) ⟨enc.val, henc⟩ ⟨skR.value.val, hsk⟩
      info.val expCtx.val L.val with
  | none =>
    rw [ho] at hr hs
    exact Or.inr ⟨hr, hs⟩
  | some v =>
    rw [ho] at hr hs
    obtain ⟨x, hx, hx1⟩ := hr; obtain ⟨y, hy, hy1⟩ := hs
    exact Or.inl ⟨x, y, hx, hy, hx1.trans hy1.symm⟩

end Sim

/-! ## The witness provider meets `ExportSpec` -/

namespace Sim.Witness
open Real.hpke_rs_crypto

/-- `instR rand` meets `ExportSpec`: it computes `Shared.expand` for every length, so it meets
the Expand premise on `exportExpandDom` too. -/
theorem exportSpec (rand : List U8) : ExportSpec (instR rand) where
  toSetupSpec := (providerSpec rand .Aes128Gcm .aes128gcm rfl (fun _ _ => True)).toSetupSpec
  expandExport := by
    intro prk info len _ _
    refine ⟨_, rfl, ?_⟩
    cases Shared.expand (kdfHash .HkdfSha256) prk.val info.val len.val <;> simp

end Sim.Witness
