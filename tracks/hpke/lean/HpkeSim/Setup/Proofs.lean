/-
Copyright (c) 2026 Beneficial AI Foundation. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Beneficial AI Foundation
-/

module

public import HpkeSim.DhKem.Proofs
public import HpkeSim.Setup.Defs

/-!
# Setup: proofs

The base-mode sender and receiver setup of hpke-rs and hpke-spec against
`Sim.RefPure.setupBaseS` and `Sim.RefPure.setupBaseR`, with one unary theorem per side. Each
unary theorem joins the DHKEM theorem and the key schedule theorem of the same side. The
relational theorems `setup_sender_refines` and `setup_receiver_refines` follow through
`rel_of_specs`.
-/

@[expose] public section
open Aeneas Aeneas.Std Result WP
set_option linter.unusedSimpArgs false

namespace Sim
open Sim.RefPure

/-! ### Reference-side closed forms -/

/-- The reference `default_psk` succeeds and returns the empty byte sequence. This is the `psk`
of the base mode in RFC 9180. -/
theorem ref_default_psk : Ref.default_psk ⦃ s => s.b.val = [] ⦄ := by
  unfold Ref.default_psk Ref.hacspec_lib.Seq.new
  simp only [bind_ok]
  apply spec_bind (alloc.vec.from_elem_spec _ _ _ (cloneU8_ok _))
  intro v hv
  simp [hv.1]

/-- The reference `default_psk_id` succeeds and returns the empty byte sequence. This is the
`psk_id` of the base mode in RFC 9180. -/
theorem ref_default_psk_id : Ref.default_psk_id ⦃ s => s.b.val = [] ⦄ := by
  unfold Ref.default_psk_id Ref.hacspec_lib.Seq.new
  simp only [bind_ok]
  apply spec_bind (alloc.vec.from_elem_spec _ _ _ (cloneU8_ok _))
  intro v hv
  simp [hv.1]

/-! ### Reference half -/

/-- The reference sender setup `SetupBaseS` agrees with `setupBaseS`.

Premises:
* Lengths: `pkR` has 32 bytes, `19 + |rrand| ≤ Usize.max` and `200 + |info| ≤ Usize.max`.

Conclusion: the reference `SetupBaseS` in base mode for DHKEM(X25519, HKDF-SHA256),
HKDF-SHA256 and the AEAD `a` agrees with `setupBaseS (refAead a) pkR info rrand`.
* When that is `some (enc, x)`, it returns `Ok (enc', ctx)` with the bytes of `enc` and
  `refCtx ctx = x`.
* When it is `none`, it returns an error.

The randomness `rrand` is the input keying material of `DeriveKeyPair`. -/
theorem ref_setup_base_s_spec (a : Ref.hpke_aead.AEAD) (rpkR rinfo rrand : Ref.hacspec_lib.Seq U8)
    (hpk : rpkR.b.val.length = 32) (hrand : 19 + rrand.b.val.length ≤ Usize.max)
    (hinfo : 200 + rinfo.b.val.length ≤ Usize.max) :
    Ref.SetupBaseS (.mode_base, .DHKEM_X25519_HKDF_SHA256, .HKDF_SHA256, a) rpkR rinfo rrand
      ⦃ s => Agrees s (setupBaseS (refAead a) ⟨rpkR.b.val, hpk⟩ rinfo.b.val rrand.b.val)
        (fun q v => q.1.b.val = v.1.val ∧ refCtx q.2 = v.2) ⦄ := by
  unfold Ref.SetupBaseS
  rw [show Ref.kem ((.mode_base, .DHKEM_X25519_HKDF_SHA256, .HKDF_SHA256, a) : Ref.HPKEConfig) =
    ok .DHKEM_X25519_HKDF_SHA256 from rfl, bind_ok]
  apply spec_bind (ref_encap_spec rpkR rrand hpk hrand); intro r hr
  simp only [setupBaseS]
  rcases ho : encap ⟨rpkR.b.val, hpk⟩ rrand.b.val with _ | ⟨ss, enc⟩
  · rw [ho] at hr; obtain ⟨e, rfl⟩ := hr
    simp [core.result.Result.Insts.CoreOpsTry.branch, Agrees,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
  · rw [ho] at hr; obtain ⟨⟨qss, qenc⟩, rfl, h1, h2⟩ := hr
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
    apply spec_bind ref_default_psk; intro p hp
    apply spec_bind ref_default_psk_id; intro pi hpi
    apply spec_bind (ref_key_schedule_base_spec .DHKEM_X25519_HKDF_SHA256 .HKDF_SHA256 a rfl
      qss rinfo p pi hp hpi hinfo)
    rintro r2 ⟨t, rfl, ht⟩
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, spec_ok, Agrees,
      Option.bind_eq_bind, Option.bind_some, Option.pure_def, Option.some.injEq,
      exists_eq_left']
    refine ⟨_, rfl, h2, ?_⟩
    rw [ht, h1]; rfl

/-- The reference receiver setup `SetupBaseR` agrees with `setupBaseR`.

Premises:
* Lengths: `enc` and `skR` have 32 bytes and `200 + |info| ≤ Usize.max`.

Conclusion: the reference `SetupBaseR` in base mode for DHKEM(X25519, HKDF-SHA256),
HKDF-SHA256 and the AEAD `a` agrees with `setupBaseR (refAead a) enc skR info`.
* When that is `some x`, it returns `Ok ctx` with `refCtx ctx = x`.
* When it is `none`, it returns an error. -/
theorem ref_setup_base_r_spec (a : Ref.hpke_aead.AEAD) (renc rskR rinfo : Ref.hacspec_lib.Seq U8)
    (henc : renc.b.val.length = 32) (hsk : rskR.b.val.length = 32)
    (hinfo : 200 + rinfo.b.val.length ≤ Usize.max) :
    Ref.SetupBaseR (.mode_base, .DHKEM_X25519_HKDF_SHA256, .HKDF_SHA256, a) renc rskR rinfo
      ⦃ s => Agrees s (setupBaseR (refAead a) ⟨renc.b.val, henc⟩ ⟨rskR.b.val, hsk⟩ rinfo.b.val)
        (fun t v => refCtx t = v) ⦄ := by
  unfold Ref.SetupBaseR
  rw [show Ref.kem ((.mode_base, .DHKEM_X25519_HKDF_SHA256, .HKDF_SHA256, a) : Ref.HPKEConfig) =
    ok .DHKEM_X25519_HKDF_SHA256 from rfl, bind_ok]
  apply spec_bind (ref_decap_spec renc rskR henc hsk); intro r hr
  simp only [setupBaseR]
  rcases ho : decap ⟨renc.b.val, henc⟩ ⟨rskR.b.val, hsk⟩ with _ | ss
  · rw [ho] at hr; obtain ⟨e, rfl⟩ := hr
    simp [core.result.Result.Insts.CoreOpsTry.branch, Agrees,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
  · rw [ho] at hr; obtain ⟨q, rfl, h1⟩ := hr
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
    apply spec_bind ref_default_psk; intro p hp
    apply spec_bind ref_default_psk_id; intro pi hpi
    apply spec_bind (ref_key_schedule_base_spec .DHKEM_X25519_HKDF_SHA256 .HKDF_SHA256 a rfl
      q rinfo p pi hp hpi hinfo)
    rintro r2 ⟨t, rfl, ht⟩
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, spec_ok, Agrees,
      Option.bind_eq_bind, Option.bind_some, Option.pure_def, Option.some.injEq,
      exists_eq_left']
    exact ⟨_, rfl, by rw [ht, h1]; rfl⟩

/-! ### Real-side closed forms -/

/-- The conversion of a crypto error into an `HpkeError` always succeeds. -/
theorem real_from_error (e : Real.hpke_rs_crypto.error.Error) :
    ∃ h, Real.HpkeError.Insts.CoreConvertFromError.from e = ok h := by
  cases e <;> simp [Real.HpkeError.Insts.CoreConvertFromError.from,
    alloc.string.ToString.Blanket.to_string]

/-- If `inst.prng` returns `ok`, then `Hpke::clone` returns a value with the mode and the KEM,
KDF and AEAD identifiers of `self`. -/
theorem real_clone {C P E1 E2 : Type} (inst : Real.hpke_rs_crypto.HpkeCrypto C P E1 E2)
    (hP : ∃ p, inst.prng = ok p) (self : Real.Hpke C P E1 E2) :
    Real.Hpke.Insts.CoreCloneClone.clone inst self ⦃ h =>
      h.mode = self.mode ∧ h.kem_id = self.kem_id ∧ h.kdf_id = self.kdf_id ∧
      h.aead_id = self.aead_id ⦄ := by
  obtain ⟨p, hp⟩ := hP
  unfold Real.Hpke.Insts.CoreCloneClone.clone
  rw [hp]
  simp

/-- The real `unwrap_or_default` on `none` succeeds and returns the empty byte slice. -/
theorem real_unwrap_none :
    core.option.Option.unwrap_or_default (Real.Shared0Slice.Insts.CoreDefaultDefault U8) none
      ⦃ s => s.val = [] ⦄ := by
  simp [core.option.Option.unwrap_or_default, Real.Shared0Slice.Insts.CoreDefaultDefault,
    Shared0Slice.Insts.CoreDefaultDefault.default, Slice.new]
  rfl

/-! ### Real half -/

/-- The hpke-rs sender setup `setup_sender` agrees with `setupBaseS`.

Premises:
* Suite: `self` is in base mode with DHKEM(X25519, HKDF-SHA256), HKDF-SHA256 and any AEAD.
* Provider: `inst` satisfies `SetupSpec`. Its generator yields the 32 bytes `rand` from
  `self.prng`.
* Lengths: `pkR` has 32 bytes, `200 + |info| ≤ Usize.max` and `|info| ≤ maxInfoLen`.

Conclusion: hpke-rs `setup_sender` with the optional arguments `none` agrees with
`setupBaseS (realAead self.aead_id) pkR info rand`.
* When that is `some (enc, x)`, it returns `Ok (enc', ctx)` with the bytes of `enc` and
  `realCtx ctx = x`.
* When it is `none`, it returns an error.

The context `ctx` keeps the mode and the KEM, KDF and AEAD of `self`. -/
theorem real_setup_sender_spec {C P E1 E2 : Type} (inst : Real.hpke_rs_crypto.HpkeCrypto C P E1 E2)
    (self : Real.Hpke C P E1 E2) (hm : self.mode = .Base) (hkem : self.kem_id = .DhKem25519)
    (hkdf : self.kdf_id = .HkdfSha256) (hS : SetupSpec inst)
    (rand : List U8) (hR : RngYields inst self.prng rand)
    (pkR : Real.HpkePublicKey) (info : Slice U8) (hpkR : pkR.value.val.length = 32)
    (hinfo : 200 + info.val.length ≤ Usize.max) (hinfo' : info.val.length ≤ maxInfoLen) :
    Real.Hpke.setup_sender inst self pkR info none none none ⦃ r =>
      Agrees r.1 (setupBaseS (realAead self.aead_id) ⟨pkR.value.val, hpkR⟩ info.val rand)
        (fun a v => a.1.val = v.1.val ∧ realCtx a.2 = v.2 ∧ a.2.hpke.mode = self.mode ∧
          a.2.hpke.kem_id = self.kem_id ∧ a.2.hpke.kdf_id = self.kdf_id ∧
          a.2.hpke.aead_id = self.aead_id) ⦄ := by
  unfold Real.Hpke.setup_sender
  rw [hm]
  simp only [alloc.vec.Vec.as_slice, bind_ok]
  have hpk' : (alloc.vec.Vec.deref pkR.value).val.length = 32 := by rw [deref_val]; exact hpkR
  apply spec_bind (real_encap_spec inst self hkem hS.extract hS.expand hS.dh hS.pk rand hR _ hpk')
  rintro ⟨r, self1⟩ ⟨hr, h1m, h1k, h1d, h1a⟩
  have hb : (⟨(alloc.vec.Vec.deref pkR.value).val, hpk'⟩ : Shared.B32) = ⟨pkR.value.val, hpkR⟩ :=
    Subtype.ext (deref_val _)
  simp only [hb] at hr
  simp only [setupBaseS]
  rcases ho : encap ⟨pkR.value.val, hpkR⟩ rand with _ | ⟨ss, enc⟩
  · rw [ho] at hr; obtain ⟨e, rfl⟩ := hr
    obtain ⟨h, hh⟩ := real_from_error e
    simp [core.result.Result.Insts.CoreOpsTry.branch, Agrees,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, hh]
  · rw [ho] at hr; obtain ⟨⟨zz, venc⟩, rfl, h1, h2⟩ := hr
    dsimp only at h1m h1k h1d h1a h1 h2
    change spec (Std.bind (ok (core.ops.control_flow.ControlFlow.Continue (zz, venc))) _) _
    simp only [bind_ok]
    apply spec_bind (real_clone inst hS.prng self1); rintro h ⟨hhm, hhk, hhd, hha⟩
    apply spec_bind real_unwrap_none; intro p hp
    apply spec_bind real_unwrap_none; intro pi hpi
    have hzz : (alloc.vec.Vec.deref zz).val.length ≤ 64 := by
      rw [deref_val, h1, ss.property]; omega
    apply spec_bind (real_key_schedule_base_spec inst h (by rw [hhm, h1m, hm])
      (by rw [hhd, h1d, hkdf]) .x25519 (by rw [hhk, h1k, hkem]; rfl) hS.extract hS.expand
      hS.lengths hS.prng _ info p pi hp hpi hinfo hzz hinfo')
    rintro r2 ⟨c, rfl, hc, -, hcm, hck, hcd, hca⟩
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, spec_ok, Agrees,
      Option.bind_eq_bind, Option.bind_some, Option.pure_def, Option.some.injEq,
      exists_eq_left']
    refine ⟨_, rfl, h2, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hc, deref_val, h1, hha, h1a]
    · rw [hcm, hhm, h1m, hm]
    · rw [hck, hhk, h1k]
    · rw [hcd, hhd, h1d]
    · rw [hca, hha, h1a]

/-- The hpke-rs receiver setup `setup_receiver` agrees with `setupBaseR`.

Premises:
* Suite: `self` is in base mode with DHKEM(X25519, HKDF-SHA256), HKDF-SHA256 and any AEAD.
* Provider: `inst` satisfies `SetupSpec`.
* Lengths: `enc` and `skR` have 32 bytes, `200 + |info| ≤ Usize.max` and
  `|info| ≤ maxInfoLen`.

Conclusion: hpke-rs `setup_receiver` with the optional arguments `none` agrees with
`setupBaseR (realAead self.aead_id) enc skR info`.
* When that is `some x`, it returns `Ok ctx` with `realCtx ctx = x`.
* When it is `none`, it returns an error.

The context `ctx` keeps the mode and the KEM, KDF and AEAD of `self`. -/
theorem real_setup_receiver_spec {C P E1 E2 : Type}
    (inst : Real.hpke_rs_crypto.HpkeCrypto C P E1 E2)
    (self : Real.Hpke C P E1 E2) (hm : self.mode = .Base) (hkem : self.kem_id = .DhKem25519)
    (hkdf : self.kdf_id = .HkdfSha256) (hS : SetupSpec inst)
    (enc : Slice U8) (skR : Real.HpkePrivateKey) (info : Slice U8)
    (henc : enc.val.length = 32) (hsk : skR.value.val.length = 32)
    (hinfo : 200 + info.val.length ≤ Usize.max) (hinfo' : info.val.length ≤ maxInfoLen) :
    Real.Hpke.setup_receiver inst self enc skR info none none none ⦃ r =>
      Agrees r (setupBaseR (realAead self.aead_id) ⟨enc.val, henc⟩ ⟨skR.value.val, hsk⟩ info.val)
        (fun c v => realCtx c = v ∧ c.hpke.mode = self.mode ∧ c.hpke.kem_id = self.kem_id ∧
          c.hpke.kdf_id = self.kdf_id ∧ c.hpke.aead_id = self.aead_id) ⦄ := by
  unfold Real.Hpke.setup_receiver
  rw [hm]
  simp only [bind_ok]
  have hsk' : (alloc.vec.Vec.deref skR.value).val.length = 32 := by rw [deref_val]; exact hsk
  rw [hkem]
  apply spec_bind (real_decap_spec inst hS.extract hS.expand hS.dh hS.pk enc _ henc hsk')
  intro r hr
  have hb : (⟨(alloc.vec.Vec.deref skR.value).val, hsk'⟩ : Shared.B32) = ⟨skR.value.val, hsk⟩ :=
    Subtype.ext (deref_val _)
  simp only [hb] at hr
  simp only [setupBaseR]
  rcases ho : decap ⟨enc.val, henc⟩ ⟨skR.value.val, hsk⟩ with _ | ss
  · rw [ho] at hr; obtain ⟨e, rfl⟩ := hr
    obtain ⟨h, hh⟩ := real_from_error e
    simp [core.result.Result.Insts.CoreOpsTry.branch, Agrees,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, hh]
  · rw [ho] at hr; obtain ⟨zz, rfl, h1⟩ := hr
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
    apply spec_bind (real_clone inst hS.prng self); rintro h ⟨hhm, hhk, hhd, hha⟩
    apply spec_bind real_unwrap_none; intro p hp
    apply spec_bind real_unwrap_none; intro pi hpi
    have hzz : (alloc.vec.Vec.deref zz).val.length ≤ 64 := by
      rw [deref_val, h1, ss.property]; omega
    apply spec_mono (real_key_schedule_base_spec inst h (by rw [hhm, hm])
      (by rw [hhd, hkdf]) .x25519 (by rw [hhk, hkem]; rfl) hS.extract hS.expand
      hS.lengths hS.prng _ info p pi hp hpi hinfo hzz hinfo')
    rintro r2 ⟨c, rfl, hc, -, hcm, hck, hcd, hca⟩
    simp only [Agrees, Option.bind_eq_bind, Option.bind_some, Option.pure_def]
    refine ⟨_, rfl, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hc, deref_val, h1, hha]
    · rw [hcm, hhm, hm]
    · rw [hck, hhk, hkem]
    · rw [hcd, hhd]
    · rw [hca, hha]


/-! ### The relational setup theorems, as corollaries -/

/-- Sender setup in base mode: hpke-rs `setup_sender` refines hpke-spec `SetupBaseS`.

Premises:
* Suite: `self` is in base mode with DHKEM(X25519, HKDF-SHA256), HKDF-SHA256 and any AEAD.
  The reference AEAD `a` satisfies `AeadRel a self.aead_id`.
* Provider: `inst` satisfies `SetupSpec`. Its generator yields the 32 bytes `rand` from
  `self.prng`.
* Inputs: both sides get the same `pkR` and `info`, and no PSK, no PSK id and no sender key
  (`none`). The reference randomness is `rand`.
* Lengths: `|pkR| = 32`, `200 + |info| ≤ Usize.max` and `|info| ≤ maxInfoLen`.

Conclusion: hpke-rs `setup_sender` and hpke-spec `SetupBaseS` both return, and their results
satisfy `SetupSRel`. Either both give the same `enc` and contexts that satisfy `CtxRel`, or
both give an error. -/
theorem setup_sender_refines {C P E1 E2 : Type} (inst : Real.hpke_rs_crypto.HpkeCrypto C P E1 E2)
    (self : Real.Hpke C P E1 E2) (hm : self.mode = .Base) (hkem : self.kem_id = .DhKem25519)
    (hkdf : self.kdf_id = .HkdfSha256) (hS : SetupSpec inst)
    (rand : List U8) (hR : RngYields inst self.prng rand)
    (a : Ref.hpke_aead.AEAD) (ha : AeadRel a self.aead_id)
    (pkR : Real.HpkePublicKey) (info : Slice U8) (rpkR rinfo rrand : Ref.hacspec_lib.Seq U8)
    (h1 : rpkR.b.val = pkR.value.val) (h2 : rinfo.b.val = info.val) (h3 : rrand.b.val = rand)
    (hpkR : pkR.value.val.length = 32)
    (hinfo : 200 + info.val.length ≤ Usize.max) (hinfo' : info.val.length ≤ maxInfoLen) :
    rel (Real.Hpke.setup_sender inst self pkR info none none none)
      (Ref.SetupBaseS (.mode_base, .DHKEM_X25519_HKDF_SHA256, .HKDF_SHA256, a) rpkR rinfo rrand)
      (fun r s => SetupSRel r.1 s) := by
  have hrpk : rpkR.b.val.length = 32 := by rw [h1, hpkR]
  have hrand : 19 + rrand.b.val.length ≤ Usize.max := by rw [h3, hR.1]; scalar_tac
  apply rel_of_specs
    (real_setup_sender_spec inst self hm hkem hkdf hS rand hR pkR info hpkR hinfo hinfo')
    (ref_setup_base_s_spec a rpkR rinfo rrand hrpk hrand (by rw [h2]; exact hinfo))
  intro r s hr hs
  have hk : (⟨rpkR.b.val, hrpk⟩ : Shared.B32) = ⟨pkR.value.val, hpkR⟩ := Subtype.ext h1
  rw [hk, h2, h3, ← ha.realAead] at hs
  unfold SetupSRel
  cases ho : setupBaseS (realAead self.aead_id) ⟨pkR.value.val, hpkR⟩ info.val rand with
  | none =>
    rw [ho] at hr hs
    obtain ⟨e, he⟩ := hr; obtain ⟨e', he'⟩ := hs
    exact Or.inr ⟨⟨e, he⟩, ⟨e', he'⟩⟩
  | some v =>
    rw [ho] at hr hs
    obtain ⟨x, hx, hx1, hx2, -⟩ := hr; obtain ⟨y, hy, hy1, hy2⟩ := hs
    exact Or.inl ⟨x, y, hx, hy, hx1.trans hy1.symm, CtxRel.of_eq (hx2.trans hy2.symm)⟩

/-- Receiver setup in base mode: hpke-rs `setup_receiver` refines hpke-spec `SetupBaseR`.

Premises:
* Suite: `self` is in base mode with DHKEM(X25519, HKDF-SHA256), HKDF-SHA256 and any AEAD.
  The reference AEAD `a` satisfies `AeadRel a self.aead_id`.
* Provider: `inst` satisfies `SetupSpec`.
* Inputs: both sides get the same `enc`, `skR` and `info`, and no PSK, no PSK id and no
  sender key (`none`).
* Lengths: `|enc| = 32`, `|skR| = 32`, `200 + |info| ≤ Usize.max` and `|info| ≤ maxInfoLen`.

Conclusion: hpke-rs `setup_receiver` and hpke-spec `SetupBaseR` both return, and their results
satisfy `SetupRRel`: contexts that satisfy `CtxRel`, or an error on both sides. -/
theorem setup_receiver_refines {C P E1 E2 : Type}
    (inst : Real.hpke_rs_crypto.HpkeCrypto C P E1 E2)
    (self : Real.Hpke C P E1 E2) (hm : self.mode = .Base) (hkem : self.kem_id = .DhKem25519)
    (hkdf : self.kdf_id = .HkdfSha256) (hS : SetupSpec inst)
    (a : Ref.hpke_aead.AEAD) (ha : AeadRel a self.aead_id)
    (enc : Slice U8) (skR : Real.HpkePrivateKey) (info : Slice U8)
    (renc rskR rinfo : Ref.hacspec_lib.Seq U8)
    (h1 : renc.b.val = enc.val) (h2 : rskR.b.val = skR.value.val) (h3 : rinfo.b.val = info.val)
    (henc : enc.val.length = 32) (hsk : skR.value.val.length = 32)
    (hinfo : 200 + info.val.length ≤ Usize.max) (hinfo' : info.val.length ≤ maxInfoLen) :
    rel (Real.Hpke.setup_receiver inst self enc skR info none none none)
      (Ref.SetupBaseR (.mode_base, .DHKEM_X25519_HKDF_SHA256, .HKDF_SHA256, a) renc rskR rinfo)
      SetupRRel := by
  have hrenc : renc.b.val.length = 32 := by rw [h1, henc]
  have hrsk : rskR.b.val.length = 32 := by rw [h2, hsk]
  apply rel_of_specs
    (real_setup_receiver_spec inst self hm hkem hkdf hS enc skR info henc hsk hinfo hinfo')
    (ref_setup_base_r_spec a renc rskR rinfo hrenc hrsk (by rw [h3]; exact hinfo))
  intro r s hr hs
  have he : (⟨renc.b.val, hrenc⟩ : Shared.B32) = ⟨enc.val, henc⟩ := Subtype.ext h1
  have hk : (⟨rskR.b.val, hrsk⟩ : Shared.B32) = ⟨skR.value.val, hsk⟩ := Subtype.ext h2
  rw [he, hk, h3, ← ha.realAead] at hs
  unfold SetupRRel
  cases ho : setupBaseR (realAead self.aead_id) ⟨enc.val, henc⟩ ⟨skR.value.val, hsk⟩ info.val with
  | none =>
    rw [ho] at hr hs
    obtain ⟨e, he⟩ := hr; obtain ⟨e', he'⟩ := hs
    exact Or.inr ⟨⟨e, he⟩, ⟨e', he'⟩⟩
  | some v =>
    rw [ho] at hr hs
    obtain ⟨x, hx, hx1, -⟩ := hr; obtain ⟨y, hy, hy1⟩ := hs
    exact Or.inl ⟨x, y, hx, hy, CtxRel.of_eq (hx1.trans hy1.symm)⟩

end Sim
