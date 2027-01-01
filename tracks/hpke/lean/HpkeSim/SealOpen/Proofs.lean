/-
Copyright (c) 2026 Beneficial AI Foundation. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Beneficial AI Foundation
-/

module

public import HpkeSim.SealOpen.Lemmas
public import HpkeSim.Context.RefProofs
public import HpkeSim.Context.Proofs

/-!
# Seal and open: proofs

Single-shot seal and open in base mode of hpke-rs and hpke-spec against `Sim.RefPure.sealBase`
and `Sim.RefPure.openBase`, with one unary theorem per side. Each unary theorem joins the setup
theorem of the same side and the context theorem of the same side for one seal or one open on
the new context. No proof uses a fact about sequence number 0. The relational theorems
`seal_base_refines` and `open_base_refines` have the same shape: the relational setup theorem
`setup_sender_sim` or `setup_receiver_sim` gives contexts with `SimInv`, and then
`context_seal_refines` or `context_open_refines` gives one relational step. For the export-only
AEAD, each side returns an error.
-/

@[expose] public section
open Aeneas Aeneas.Std Result WP
set_option linter.unusedSimpArgs false

namespace Sim
open Sim.RefPure

/-! ### Reference half -/

/-- The reference `HpkeSeal` in base mode agrees with `sealBase`.

Premises:
* AEAD: `a` is a reference AEAD with `refAead a = .seal m`.
* Inputs: the optional arguments are `none`. The randomness `rrand` is the input keying
  material of `DeriveKeyPair`.
* Lengths: `|pkR| = 32`, `19 + |rrand| ≤ Usize.max`, `200 + |info| ≤ Usize.max` and
  `|pt| + 16 ≤ Usize.max`.

Conclusion: the reference `HpkeSeal` in base mode for DHKEM(X25519, HKDF-SHA256), HKDF-SHA256
and `a` agrees with `sealBase m pkR info aad pt rrand`. If `sealBase` is `some (enc, ct)`, it
returns `Ok (enc, ct)` with the same bytes. If `sealBase` is `none`, it returns an error. -/
theorem ref_seal_base_spec (m : Shared.Aead) (a : Ref.hpke_aead.AEAD) (ha : refAead a = .seal m)
    (rpkR rinfo raad rpt rrand : Ref.hacspec_lib.Seq U8)
    (hpk : rpkR.b.val.length = 32) (hrand : 19 + rrand.b.val.length ≤ Usize.max)
    (hinfo : 200 + rinfo.b.val.length ≤ Usize.max) (hpt : rpt.b.val.length + 16 ≤ Usize.max) :
    Ref.HpkeSeal (.mode_base, .DHKEM_X25519_HKDF_SHA256, .HKDF_SHA256, a) rpkR rinfo raad rpt
        none none none rrand ⦃ s =>
      Agrees s (sealBase m ⟨rpkR.b.val, hpk⟩ rinfo.b.val raad.b.val rpt.b.val rrand.b.val)
        (fun q v => q.1.b.val = v.1.val ∧ q.2.b.val = v.2) ⦄ := by
  unfold Ref.HpkeSeal
  apply spec_bind (ref_setup_base_s_spec a rpkR rinfo rrand hpk hrand hinfo); intro r hr
  rw [sealBase_ctx, ← ha]
  rcases ho : setupBaseS (refAead a) ⟨rpkR.b.val, hpk⟩ rinfo.b.val rrand.b.val with _ | ⟨enc, x⟩
  · rw [ho] at hr; obtain ⟨e, rfl⟩ := hr
    simp [core.result.Result.Insts.CoreOpsTry.branch, Agrees,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
  · rw [ho] at hr; obtain ⟨⟨qenc, t⟩, rfl, h1, h2⟩ := hr
    have hwf := (setupBaseS_wf ho).1
    rw [ha] at hwf
    subst h2
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
    apply spec_bind (ref_context_s_seal_spec m a ha t hwf.ctxLen raad rpt hpt)
    intro r1 hr1
    cases hc : ctxSeal m (refCtx t) raad.b.val rpt.b.val with
    | none =>
      rw [hc] at hr1; obtain ⟨e, rfl⟩ := hr1
      simp [core.result.Result.Insts.CoreOpsTry.branch, Agrees, hc,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
    | some c =>
      rw [hc] at hr1; obtain ⟨⟨vct, vctx⟩, rfl, hv⟩ := hr1
      simp only at h1 hv
      simp [core.result.Result.Insts.CoreOpsTry.branch, Agrees, hc]
      exact ⟨_, rfl, h1, hv.1⟩

/-- The reference `HpkeOpen` in base mode agrees with `openBase`.

Premises:
* AEAD: `a` is a reference AEAD with `refAead a = .seal m`.
* Inputs: the optional arguments are `none`.
* Lengths: `|enc| = 32`, `|skR| = 32` and `200 + |info| ≤ Usize.max`.

Conclusion: the reference `HpkeOpen` in base mode for DHKEM(X25519, HKDF-SHA256), HKDF-SHA256
and `a` agrees with `openBase m enc skR info aad ct`. If `openBase` is `some`, it returns `Ok`
with the same plaintext bytes. If `openBase` is `none`, it returns an error. -/
theorem ref_open_base_spec (m : Shared.Aead) (a : Ref.hpke_aead.AEAD) (ha : refAead a = .seal m)
    (renc rct rskR rinfo raad : Ref.hacspec_lib.Seq U8)
    (henc : renc.b.val.length = 32) (hsk : rskR.b.val.length = 32)
    (hinfo : 200 + rinfo.b.val.length ≤ Usize.max) :
    Ref.HpkeOpen (.mode_base, .DHKEM_X25519_HKDF_SHA256, .HKDF_SHA256, a) (renc, rct) rskR rinfo
        raad none none none ⦃ s =>
      Agrees s (openBase m ⟨renc.b.val, henc⟩ ⟨rskR.b.val, hsk⟩ rinfo.b.val raad.b.val rct.b.val)
        (fun q v => q.b.val = v) ⦄ := by
  unfold Ref.HpkeOpen
  apply spec_bind (ref_setup_base_r_spec a renc rskR rinfo henc hsk hinfo); intro r hr
  rw [openBase_ctx, ← ha]
  rcases ho : setupBaseR (refAead a) ⟨renc.b.val, henc⟩ ⟨rskR.b.val, hsk⟩ rinfo.b.val with _ | x
  · rw [ho] at hr; obtain ⟨e, rfl⟩ := hr
    simp [core.result.Result.Insts.CoreOpsTry.branch, Agrees,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
  · rw [ho] at hr; obtain ⟨t, rfl, h2⟩ := hr
    have hwf := (setupBaseR_wf ho).1
    rw [ha] at hwf
    subst h2
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
    apply spec_bind (ref_context_r_open_spec m a ha t hwf.ctxLen raad rct)
    intro r1 hr1
    cases hc : ctxOpen m (refCtx t) raad.b.val rct.b.val with
    | none =>
      rw [hc] at hr1; obtain ⟨e, rfl⟩ := hr1
      simp [core.result.Result.Insts.CoreOpsTry.branch, Agrees, hc,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
    | some p =>
      rw [hc] at hr1; obtain ⟨⟨vpt, vctx⟩, rfl, hv⟩ := hr1
      simp [core.result.Result.Insts.CoreOpsTry.branch, Agrees, hc, hv.1]

/-! ### Real half -/

/-- hpke-rs `seal` in base mode agrees with `sealBase`.

Premises:
* Suite: `self` is in base mode with DHKEM(X25519, HKDF-SHA256), HKDF-SHA256 and an AEAD with
  `realAead self.aead_id = .seal m`.
* Provider: `inst` satisfies `SetupSpec`, and `SealIsShared` for that AEAD, `m` and the domain
  `D`. Its generator yields the 32 bytes `rand` from `self.prng`.
* Inputs: the optional arguments are `none`.
* Lengths: `|pkR| = 32`, `200 + |info| ≤ Usize.max`, `|info| ≤ maxInfoLen`,
  `|pt| + 16 ≤ Usize.max` and `D |aad| |pt|`.

Conclusion: hpke-rs `seal` agrees with `sealBase m pkR info aad pt rand`: it returns
`Ok (enc, ct)` with the same bytes when `sealBase` is `some (enc, ct)`, and an error when it
is `none`. -/
theorem real_seal_base_spec {C P E1 E2 : Type} (inst : Real.hpke_rs_crypto.HpkeCrypto C P E1 E2)
    (self : Real.Hpke C P E1 E2) (hm : self.mode = .Base) (hkem : self.kem_id = .DhKem25519)
    (hkdf : self.kdf_id = .HkdfSha256) (m : Shared.Aead) (hma : realAead self.aead_id = .seal m)
    (D : AeadDomain) (hS : SetupSpec inst) (hseal : SealIsShared inst self.aead_id m D)
    (rand : List U8) (hR : RngYields inst self.prng rand)
    (pkR : Real.HpkePublicKey) (info aad pt : Slice U8) (hpkR : pkR.value.val.length = 32)
    (hinfo : 200 + info.val.length ≤ Usize.max) (hinfo' : info.val.length ≤ maxInfoLen)
    (hpt : pt.val.length + 16 ≤ Usize.max) (hD : D aad.val.length pt.val.length) :
    Real.Hpke.seal inst self pkR info aad pt none none none ⦃ r =>
      Agrees r.1 (sealBase m ⟨pkR.value.val, hpkR⟩ info.val aad.val pt.val rand)
        (fun a v => a.1.val = v.1.val ∧ a.2.val = v.2) ⦄ := by
  unfold Real.Hpke.seal
  apply spec_bind (real_setup_sender_spec inst self hm hkem hkdf hS rand hR pkR info
    hpkR hinfo hinfo')
  rintro ⟨r, self1⟩ hr
  rw [sealBase_ctx, ← hma]
  rcases ho : setupBaseS (realAead self.aead_id) ⟨pkR.value.val, hpkR⟩ info.val rand with
    _ | ⟨enc, x⟩
  · rw [ho] at hr; obtain ⟨e, rfl⟩ := hr
    simp [core.result.Result.Insts.CoreOpsTry.branch, Agrees,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
  · rw [ho] at hr; obtain ⟨⟨venc, c⟩, rfl, h1, h2, -, -, -, h3⟩ := hr
    have hwf := (setupBaseS_wf ho).1
    rw [hma] at hwf
    subst h2
    change spec (Std.bind (ok (core.ops.control_flow.ControlFlow.Continue (venc, c))) _) _
    simp only [bind_ok]
    apply spec_bind (real_context_seal_spec inst hS.lengths m D c (by rw [h3]; exact hma)
      (by rw [h3]; exact hseal) hwf.ctxLen aad pt hD hpt)
    rintro ⟨r1, c1⟩ ⟨hr1, -⟩
    dsimp only at hr1
    cases hc : ctxSeal m (realCtx c) aad.val pt.val with
    | none =>
      simp only [ctxStep, hc] at hr1; obtain ⟨e, rfl⟩ := hr1
      simp [core.result.Result.Insts.CoreOpsTry.branch, Agrees, hc,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
    | some w =>
      simp only [ctxStep, hc] at hr1; obtain ⟨v, rfl, hv⟩ := hr1
      simp only [Agrees, hc, Option.bind_some, Option.map_some]
      change spec (Std.bind (ok (core.ops.control_flow.ControlFlow.Continue v)) _) _
      simp only [bind_ok, spec_ok]
      exact ⟨_, rfl, h1, hv⟩

/-- hpke-rs `open` in base mode agrees with `openBase`.

Premises:
* Suite: `self` is in base mode with DHKEM(X25519, HKDF-SHA256), HKDF-SHA256 and an AEAD with
  `realAead self.aead_id = .seal m`.
* Provider: `inst` satisfies `SetupSpec`, and `OpenIsShared` for that AEAD, `m` and the domain
  `D`.
* Inputs: the optional arguments are `none`.
* Lengths: `|enc| = 32`, `|skR| = 32`, `200 + |info| ≤ Usize.max`, `|info| ≤ maxInfoLen` and
  `D |aad| (|ct| - 16)`.

Conclusion: hpke-rs `open` agrees with `openBase m enc skR info aad ct`: it returns `Ok` with
the same plaintext bytes when `openBase` is `some`, and an error when it is `none`. -/
theorem real_open_base_spec {C P E1 E2 : Type} (inst : Real.hpke_rs_crypto.HpkeCrypto C P E1 E2)
    (self : Real.Hpke C P E1 E2) (hm : self.mode = .Base) (hkem : self.kem_id = .DhKem25519)
    (hkdf : self.kdf_id = .HkdfSha256) (m : Shared.Aead) (hma : realAead self.aead_id = .seal m)
    (D : AeadDomain) (hS : SetupSpec inst) (hopen : OpenIsShared inst self.aead_id m D)
    (enc : Slice U8) (skR : Real.HpkePrivateKey) (info aad ct : Slice U8)
    (henc : enc.val.length = 32) (hsk : skR.value.val.length = 32)
    (hinfo : 200 + info.val.length ≤ Usize.max) (hinfo' : info.val.length ≤ maxInfoLen)
    (hD : D aad.val.length (ct.val.length - 16)) :
    Real.Hpke.open inst self enc skR info aad ct none none none ⦃ r =>
      Agrees r (openBase m ⟨enc.val, henc⟩ ⟨skR.value.val, hsk⟩ info.val aad.val ct.val)
        (fun a v => a.val = v) ⦄ := by
  unfold Real.Hpke.open
  apply spec_bind (real_setup_receiver_spec inst self hm hkem hkdf hS enc skR info
    henc hsk hinfo hinfo')
  intro r hr
  rw [openBase_ctx, ← hma]
  rcases ho : setupBaseR (realAead self.aead_id) ⟨enc.val, henc⟩ ⟨skR.value.val, hsk⟩ info.val with
    _ | x
  · rw [ho] at hr; obtain ⟨e, rfl⟩ := hr
    simp [core.result.Result.Insts.CoreOpsTry.branch, Agrees,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
  · rw [ho] at hr; obtain ⟨c, rfl, h2, -, -, -, h3⟩ := hr
    have hwf := (setupBaseR_wf ho).1
    rw [hma] at hwf
    subst h2
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
    apply spec_bind (real_context_open_spec inst hS.lengths m D c (by rw [h3]; exact hma)
      (by rw [h3]; exact hopen) hwf.ctxLen aad ct hD)
    rintro ⟨r1, c1⟩ ⟨hr1, -⟩
    dsimp only at hr1
    cases hc : ctxOpen m (realCtx c) aad.val ct.val with
    | none =>
      simp only [ctxStep, hc] at hr1; obtain ⟨e, rfl⟩ := hr1
      simp [Agrees, hc]
    | some w =>
      simp only [ctxStep, hc] at hr1; obtain ⟨v, rfl, hv⟩ := hr1
      simp [Agrees, hc, hv]

/-! ### Export-only AEAD -/

/-- The reference `HpkeSeal` returns an error for the export-only AEAD.

Premises:
* Inputs: the call gets no PSK, no PSK id and no sender key (`none`).
* Lengths: `|pkR| = 32`, `19 + |rrand| ≤ Usize.max` and `200 + |info| ≤ Usize.max`.

Conclusion: the reference `HpkeSeal` in base mode for DHKEM(X25519, HKDF-SHA256), HKDF-SHA256
and the export-only AEAD returns an error. -/
theorem ref_seal_export_only (rpkR rinfo raad rpt rrand : Ref.hacspec_lib.Seq U8)
    (hpk : rpkR.b.val.length = 32) (hrand : 19 + rrand.b.val.length ≤ Usize.max)
    (hinfo : 200 + rinfo.b.val.length ≤ Usize.max) :
    Ref.HpkeSeal (.mode_base, .DHKEM_X25519_HKDF_SHA256, .HKDF_SHA256, .Export_only) rpkR rinfo
        raad rpt none none none rrand ⦃ s => ∃ e, s = .Err e ⦄ := by
  unfold Ref.HpkeSeal
  apply spec_bind (ref_setup_base_s_spec .Export_only rpkR rinfo rrand hpk hrand hinfo)
  intro r hr
  cases ho : setupBaseS (refAead .Export_only) ⟨rpkR.b.val, hpk⟩ rinfo.b.val rrand.b.val with
  | none =>
    rw [ho] at hr; obtain ⟨e, rfl⟩ := hr
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
  | some v =>
    rw [ho] at hr; obtain ⟨⟨qenc, t⟩, rfl, -, h2⟩ := hr
    have hwf := (setupBaseS_wf ho).1
    rw [← h2] at hwf
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
    apply spec_bind (ref_context_s_seal_export_only .x25519 t hwf raad rpt)
    rintro r1 ⟨e, rfl⟩
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]

/-- The reference `HpkeOpen` returns an error for the export-only AEAD.

Premises:
* Inputs: the call gets no PSK, no PSK id and no sender key (`none`).
* Lengths: `|enc| = 32`, `|skR| = 32` and `200 + |info| ≤ Usize.max`.

Conclusion: the reference `HpkeOpen` in base mode for DHKEM(X25519, HKDF-SHA256), HKDF-SHA256
and the export-only AEAD returns an error. -/
theorem ref_open_export_only (renc rct rskR rinfo raad : Ref.hacspec_lib.Seq U8)
    (henc : renc.b.val.length = 32) (hsk : rskR.b.val.length = 32)
    (hinfo : 200 + rinfo.b.val.length ≤ Usize.max) :
    Ref.HpkeOpen (.mode_base, .DHKEM_X25519_HKDF_SHA256, .HKDF_SHA256, .Export_only) (renc, rct)
        rskR rinfo raad none none none ⦃ s => ∃ e, s = .Err e ⦄ := by
  unfold Ref.HpkeOpen
  apply spec_bind (ref_setup_base_r_spec .Export_only renc rskR rinfo henc hsk hinfo)
  intro r hr
  cases ho : setupBaseR (refAead .Export_only) ⟨renc.b.val, henc⟩ ⟨rskR.b.val, hsk⟩ rinfo.b.val with
  | none =>
    rw [ho] at hr; obtain ⟨e, rfl⟩ := hr
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
  | some v =>
    rw [ho] at hr; obtain ⟨t, rfl, h2⟩ := hr
    have hwf := (setupBaseR_wf ho).1
    rw [← h2] at hwf
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
    apply spec_bind (ref_context_r_open_export_only .x25519 t hwf raad rct)
    rintro r1 ⟨e, rfl⟩
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]

/-- If the AEAD of the context `c` is `HpkeExport`, then `Context::seal` returns
`Err InvalidConfig` and the context `c` unchanged. -/
theorem real_context_seal_export {C P E1 E2 : Type} (inst : Real.hpke_rs_crypto.HpkeCrypto C P E1 E2)
    (c : Real.Context C P E1 E2) (hx : c.hpke.aead_id = .HpkeExport) (aad pt : Slice U8) :
    Real.Context.seal inst c aad pt = ok (.Err .InvalidConfig, c) := by
  unfold Real.Context.seal
  rw [hx, show Real.hpke_rs_crypto.types.AeadAlgorithm.Insts.CoreCmpPartialEqAeadAlgorithm.eq
    .HpkeExport .HpkeExport = ok true from rfl, bind_ok]
  rfl

/-- If the AEAD of the context `c` is `HpkeExport`, then `Context::open` returns
`Err InvalidConfig` and the context `c` unchanged. -/
theorem real_context_open_export {C P E1 E2 : Type} (inst : Real.hpke_rs_crypto.HpkeCrypto C P E1 E2)
    (c : Real.Context C P E1 E2) (hx : c.hpke.aead_id = .HpkeExport) (aad ct : Slice U8) :
    Real.Context.open inst c aad ct = ok (.Err .InvalidConfig, c) := by
  unfold Real.Context.open
  rw [hx, show Real.hpke_rs_crypto.types.AeadAlgorithm.Insts.CoreCmpPartialEqAeadAlgorithm.eq
    .HpkeExport .HpkeExport = ok true from rfl, bind_ok]
  rfl

/-- hpke-rs `seal` returns an error for the export-only AEAD.

Premises:
* Suite: `self` is in base mode with DHKEM(X25519, HKDF-SHA256), HKDF-SHA256 and the
  export-only AEAD.
* Provider: `inst` satisfies `SetupSpec`. Its generator yields the 32 bytes `rand` from
  `self.prng`.
* Inputs: the call gets no PSK, no PSK id and no sender key (`none`).
* Lengths: `|pkR| = 32`, `200 + |info| ≤ Usize.max` and `|info| ≤ maxInfoLen`.

Conclusion: hpke-rs `seal` returns an error. -/
theorem real_seal_export_only {C P E1 E2 : Type} (inst : Real.hpke_rs_crypto.HpkeCrypto C P E1 E2)
    (self : Real.Hpke C P E1 E2) (hm : self.mode = .Base) (hkem : self.kem_id = .DhKem25519)
    (hkdf : self.kdf_id = .HkdfSha256) (hx : self.aead_id = .HpkeExport) (hS : SetupSpec inst)
    (rand : List U8) (hR : RngYields inst self.prng rand)
    (pkR : Real.HpkePublicKey) (info aad pt : Slice U8) (hpkR : pkR.value.val.length = 32)
    (hinfo : 200 + info.val.length ≤ Usize.max) (hinfo' : info.val.length ≤ maxInfoLen) :
    Real.Hpke.seal inst self pkR info aad pt none none none ⦃ r => ∃ e, r.1 = .Err e ⦄ := by
  unfold Real.Hpke.seal
  apply spec_bind (real_setup_sender_spec inst self hm hkem hkdf hS rand hR pkR info
    hpkR hinfo hinfo')
  rintro ⟨r, self1⟩ hr
  cases ho : setupBaseS (realAead self.aead_id) ⟨pkR.value.val, hpkR⟩ info.val rand with
  | none =>
    rw [ho] at hr; obtain ⟨e, rfl⟩ := hr
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
  | some v =>
    rw [ho] at hr; obtain ⟨⟨venc, c⟩, rfl, -, -, -, -, -, h3⟩ := hr
    change spec (Std.bind (ok (core.ops.control_flow.ControlFlow.Continue (venc, c))) _) _
    simp [real_context_seal_export inst c (h3.trans hx), core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]

/-- hpke-rs `open` returns an error for the export-only AEAD.

Premises:
* Suite: `self` is in base mode with DHKEM(X25519, HKDF-SHA256), HKDF-SHA256 and the
  export-only AEAD.
* Provider: `inst` satisfies `SetupSpec`.
* Inputs: the call gets no PSK, no PSK id and no sender key (`none`).
* Lengths: `|enc| = 32`, `|skR| = 32`, `200 + |info| ≤ Usize.max` and `|info| ≤ maxInfoLen`.

Conclusion: hpke-rs `open` returns an error. -/
theorem real_open_export_only {C P E1 E2 : Type} (inst : Real.hpke_rs_crypto.HpkeCrypto C P E1 E2)
    (self : Real.Hpke C P E1 E2) (hm : self.mode = .Base) (hkem : self.kem_id = .DhKem25519)
    (hkdf : self.kdf_id = .HkdfSha256) (hx : self.aead_id = .HpkeExport) (hS : SetupSpec inst)
    (enc : Slice U8) (skR : Real.HpkePrivateKey) (info aad ct : Slice U8)
    (henc : enc.val.length = 32) (hsk : skR.value.val.length = 32)
    (hinfo : 200 + info.val.length ≤ Usize.max) (hinfo' : info.val.length ≤ maxInfoLen) :
    Real.Hpke.open inst self enc skR info aad ct none none none ⦃ r => ∃ e, r = .Err e ⦄ := by
  unfold Real.Hpke.open
  apply spec_bind (real_setup_receiver_spec inst self hm hkem hkdf hS enc skR info
    henc hsk hinfo hinfo')
  intro r hr
  cases ho : setupBaseR (realAead self.aead_id) ⟨enc.val, henc⟩ ⟨skR.value.val, hsk⟩ info.val with
  | none =>
    rw [ho] at hr; obtain ⟨e, rfl⟩ := hr
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
  | some v =>
    rw [ho] at hr; obtain ⟨c, rfl, -, -, -, -, h3⟩ := hr
    simp [real_context_open_export inst c (h3.trans hx), core.result.Result.Insts.CoreOpsTry.branch]

/-! ### The relational seal and open theorems: setup, then one step -/

/-- Single-shot seal in base mode: hpke-rs `seal` refines hpke-spec `HpkeSeal`.

Premises:
* Suite: `self` is in base mode with DHKEM(X25519, HKDF-SHA256), HKDF-SHA256 and an AEAD with
  `realAead self.aead_id = .seal m`. The reference AEAD `a` satisfies `AeadRel a self.aead_id`.
* Provider: `inst` satisfies `SetupSpec`, and `SealIsShared` for that AEAD, `m` and the domain
  `D`. Its generator yields the 32 bytes `rand` from `self.prng`.
* Inputs: both sides get the same `pkR`, `info`, `aad` and `pt`, and no PSK, no PSK id and
  no sender key (`none`). The reference randomness is `rand`.
* Lengths: `|pkR| = 32`, `200 + |info| ≤ Usize.max`, `|info| ≤ maxInfoLen`,
  `|pt| + 16 ≤ Usize.max` and `D |aad| |pt|`.

Conclusion: hpke-rs `seal` and hpke-spec `HpkeSeal` both return, and their results satisfy
`SealRel`. Either both give the same `enc` and the same ciphertext, or both give an error. -/
theorem seal_base_refines {C P E1 E2 : Type} (inst : Real.hpke_rs_crypto.HpkeCrypto C P E1 E2)
    (self : Real.Hpke C P E1 E2) (hm : self.mode = .Base) (hkem : self.kem_id = .DhKem25519)
    (hkdf : self.kdf_id = .HkdfSha256) (m : Shared.Aead) (hma : realAead self.aead_id = .seal m)
    (D : AeadDomain) (hS : SetupSpec inst) (hseal : SealIsShared inst self.aead_id m D)
    (rand : List U8) (hR : RngYields inst self.prng rand)
    (a : Ref.hpke_aead.AEAD) (ha : AeadRel a self.aead_id)
    (pkR : Real.HpkePublicKey) (info aad pt : Slice U8)
    (rpkR rinfo raad rpt rrand : Ref.hacspec_lib.Seq U8)
    (h1 : rpkR.b.val = pkR.value.val) (h2 : rinfo.b.val = info.val) (h3 : raad.b.val = aad.val)
    (h4 : rpt.b.val = pt.val) (h5 : rrand.b.val = rand)
    (hpkR : pkR.value.val.length = 32)
    (hinfo : 200 + info.val.length ≤ Usize.max) (hinfo' : info.val.length ≤ maxInfoLen)
    (hpt : pt.val.length + 16 ≤ Usize.max) (hD : D aad.val.length pt.val.length) :
    rel (Real.Hpke.seal inst self pkR info aad pt none none none)
      (Ref.HpkeSeal (.mode_base, .DHKEM_X25519_HKDF_SHA256, .HKDF_SHA256, a) rpkR rinfo raad rpt
        none none none rrand)
      (fun r s => SealRel r.1 s) := by
  unfold Real.Hpke.seal Ref.HpkeSeal
  apply rel_bind (setup_sender_sim inst self hm hkem hkdf m hma hS rand hR a ha pkR info rpkR
    rinfo rrand h1 h2 h5 hpkR hinfo hinfo')
  rintro ⟨r, self1⟩ s (⟨⟨e, he⟩, ⟨e', rfl⟩⟩ | ⟨enc, c, renc, t, hx, rfl, henc, hsim, hxa⟩)
  · dsimp only at he; subst he
    simp [rel, SealRel, core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
  · dsimp only at hx; subst hx
    change rel (Std.bind (ok (core.ops.control_flow.ControlFlow.Continue (enc, c))) _) _ _
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
    apply rel_bind (context_seal_refines inst hS.lengths m D a c t hsim
      (by rw [hxa]; exact hseal) aad pt raad rpt h3 h4 hD hpt)
    rintro ⟨r1, c1⟩ s1 (⟨v, ⟨q1, q2⟩, hv, rfl, hvq, -⟩ | ⟨⟨e, he⟩, ⟨e', rfl⟩, -⟩)
    · dsimp only at hv; subst hv
      simp [rel, SealRel, core.result.Result.Insts.CoreOpsTry.branch, henc, hvq]
      exact ⟨_, rfl, rfl, rfl⟩
    · dsimp only at he; subst he
      simp [rel, SealRel, core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]

/-- Single-shot open in base mode: hpke-rs `open` refines hpke-spec `HpkeOpen`.

Premises:
* Suite: `self` is in base mode with DHKEM(X25519, HKDF-SHA256), HKDF-SHA256 and an AEAD with
  `realAead self.aead_id = .seal m`. The reference AEAD `a` satisfies `AeadRel a self.aead_id`.
* Provider: `inst` satisfies `SetupSpec`, and `OpenIsShared` for that AEAD, `m` and the domain
  `D`.
* Inputs: both sides get the same `enc`, `ct`, `skR`, `info` and `aad`, and no PSK, no PSK id
  and no sender key (`none`).
* Lengths: `|enc| = 32`, `|skR| = 32`, `200 + |info| ≤ Usize.max`, `|info| ≤ maxInfoLen` and
  `D |aad| (|ct| - 16)`.

Conclusion: hpke-rs `open` and hpke-spec `HpkeOpen` both return, and their results satisfy
`OpenRel`: the same plaintext, or an error on both sides. -/
theorem open_base_refines {C P E1 E2 : Type} (inst : Real.hpke_rs_crypto.HpkeCrypto C P E1 E2)
    (self : Real.Hpke C P E1 E2) (hm : self.mode = .Base) (hkem : self.kem_id = .DhKem25519)
    (hkdf : self.kdf_id = .HkdfSha256) (m : Shared.Aead) (hma : realAead self.aead_id = .seal m)
    (D : AeadDomain) (hS : SetupSpec inst) (hopen : OpenIsShared inst self.aead_id m D)
    (a : Ref.hpke_aead.AEAD) (ha : AeadRel a self.aead_id)
    (enc : Slice U8) (skR : Real.HpkePrivateKey) (info aad ct : Slice U8)
    (renc rct rskR rinfo raad : Ref.hacspec_lib.Seq U8)
    (h1 : renc.b.val = enc.val) (h2 : rct.b.val = ct.val) (h3 : rskR.b.val = skR.value.val)
    (h4 : rinfo.b.val = info.val) (h5 : raad.b.val = aad.val)
    (henc : enc.val.length = 32) (hsk : skR.value.val.length = 32)
    (hinfo : 200 + info.val.length ≤ Usize.max) (hinfo' : info.val.length ≤ maxInfoLen)
    (hD : D aad.val.length (ct.val.length - 16)) :
    rel (Real.Hpke.open inst self enc skR info aad ct none none none)
      (Ref.HpkeOpen (.mode_base, .DHKEM_X25519_HKDF_SHA256, .HKDF_SHA256, a) (renc, rct) rskR
        rinfo raad none none none)
      OpenRel := by
  unfold Real.Hpke.open Ref.HpkeOpen
  apply rel_bind (setup_receiver_sim inst self hm hkem hkdf m hma hS a ha enc skR info renc rskR
    rinfo h1 h3 h4 henc hsk hinfo hinfo')
  rintro r s (⟨⟨e, rfl⟩, ⟨e', rfl⟩⟩ | ⟨c, t, rfl, rfl, hsim, hxa⟩)
  · simp [rel, OpenRel, core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
  · simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
    apply rel_bind (context_open_refines inst hS.lengths m D a c t hsim
      (by rw [hxa]; exact hopen) aad ct raad rct h5 h2 hD)
    rintro ⟨r1, c1⟩ s1 (⟨v, ⟨q1, q2⟩, hv, rfl, hvq, -⟩ | ⟨⟨e, he⟩, ⟨e', rfl⟩, -⟩)
    · dsimp only at hv; subst hv
      simp [rel, OpenRel, core.result.Result.Insts.CoreOpsTry.branch, hvq]
    · dsimp only at he; subst he
      simp [rel, OpenRel, core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]

end Sim
