/-
Copyright (c) 2026 Beneficial AI Foundation. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Beneficial AI Foundation
-/

module

public import HpkeSim.SealOpen.Proofs

/-!
# Keys of the wrong length

Single-shot seal and open in base mode when `pkR`, `enc` or `skR` does not have 32 bytes.
RFC 9180 has no X25519 key of another length: `DeserializePublicKey` fails on an `enc` of
the wrong length, and `Npk = Nsk = 32`. For such an `enc`, hpke-spec returns
`DeserializeError`. For such a `pkR` or `skR`, its `DH` returns `ValidationError` before the
X25519 call with that key. On the real side, hpke-rs passes the keys to the provider. It returns
an error if `dh` rejects them (`DhRejectsLen`). The one-sided lemmas below state these errors. On
the reference side they cover the KEM, setup, seal and open. On the real side they cover the
KEM, seal and open.

The theorems `seal_base_refines_any_key` and `open_base_refines_any_key` join these error
cases with `seal_base_refines` and `open_base_refines`. They have no premise on the key
lengths.
-/

@[expose] public section
open Aeneas Aeneas.Std Result WP
set_option linter.unusedSimpArgs false

namespace Sim
open Sim.RefPure

/-! ### Reference side -/

/-- The reference `DH` of DHKEM(X25519, HKDF-SHA256) returns an error when `sk` or `pk` does
not have 32 bytes. -/
theorem ref_dh_bad (sk pk : Ref.hacspec_lib.Seq U8)
    (h : sk.b.val.length ≠ 32 ∨ pk.b.val.length ≠ 32) :
    Ref.hpke_kem.DH .DHKEM_X25519_HKDF_SHA256 sk pk ⦃ r => ∃ e, r = .Err e ⦄ := by
  unfold Ref.hpke_kem.DH
  apply spec_bind (ref_seq_len sk _ rfl); intro i hi
  simp only [Ref.hpke_kem.Nsk, bind_ok]
  by_cases hs : sk.b.val.length = 32
  · have hne : (i != 32#usize) = false := by
      simp only [bne_eq_false_iff_eq]; scalar_tac
    have hp : pk.b.val.length ≠ 32 := by omega
    simp only [hne, Bool.false_eq_true, ite_false, Ref.hpke_kem.is_x_curve, bind_ok, ite_true]
    apply spec_bind (ref_seq_len pk _ rfl); intro i2 hi2
    have hne2 : ¬ i2.val = 32 := by omega
    simp [Ref.hpke_kem.Npk, hne2]
  · have hne : (i != 32#usize) = true := by
      simp only [bne_iff_ne, ne_eq]; intro hc; apply hs; scalar_tac
    simp [hne]

/-- If `rpkR` does not have 32 bytes and `19 + len(rrand) ≤ Usize.max`, then the reference
`Encap` of DHKEM(X25519, HKDF-SHA256) returns an error. -/
theorem ref_encap_bad (rpkR rrand : Ref.hacspec_lib.Seq U8) (hpk : rpkR.b.val.length ≠ 32)
    (hrand : 19 + rrand.b.val.length ≤ Usize.max) :
    Ref.hpke_kem.Encap .DHKEM_X25519_HKDF_SHA256 rpkR rrand ⦃ s => ∃ e, s = .Err e ⦄ := by
  unfold Ref.hpke_kem.Encap Ref.hpke_kem.GenerateKeyPair
  apply spec_bind (ref_derive_key_pair rrand hrand); rintro r ⟨⟨skE, pkE⟩, rfl, h1, h2⟩
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
  apply spec_bind (ref_dh_bad skE rpkR (Or.inr hpk)); rintro r1 ⟨e, rfl⟩
  simp [core.result.Result.Insts.CoreOpsTry.branch,
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]

/-- The reference `Decap` of DHKEM(X25519, HKDF-SHA256) returns an error when `renc` or `rskR`
does not have 32 bytes. -/
theorem ref_decap_bad (renc rskR : Ref.hacspec_lib.Seq U8)
    (h : renc.b.val.length ≠ 32 ∨ rskR.b.val.length ≠ 32) :
    Ref.hpke_kem.Decap .DHKEM_X25519_HKDF_SHA256 renc rskR ⦃ s => ∃ e, s = .Err e ⦄ := by
  unfold Ref.hpke_kem.Decap
  simp only [Ref.hpke_kem.DeserializePublicKey, Ref.hpke_kem.x_curve_from_bytes, Std.bind_assoc]
  apply spec_bind (ref_seq_len renc _ rfl); intro i hi
  by_cases he : renc.b.val.length = 32
  · have hi' : i = 32#usize := by scalar_tac
    have hs : rskR.b.val.length ≠ 32 := by omega
    simp only [hi', Ref.hpke_kem.Npk, bind_ok, ite_true, Std.bind_assoc]
    apply spec_bind (ref_seq_clone renc); intro pkE hpkE
    simp only [bind_ok, core.result.Result.Insts.CoreOpsTry.branch]
    apply spec_bind (ref_dh_bad rskR pkE (Or.inl hs)); rintro r1 ⟨e, rfl⟩
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
  · have hi' : ¬ i = 32#usize := by intro hc; apply he; scalar_tac
    simp [hi', Ref.hpke_kem.Npk, core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]

/-- If `rpkR` does not have 32 bytes and `19 + len(rrand) ≤ Usize.max`, then the reference
`SetupBaseS` with DHKEM(X25519, HKDF-SHA256) and HKDF-SHA256 returns an error. -/
theorem ref_setup_base_s_bad (a : Ref.hpke_aead.AEAD) (rpkR rinfo rrand : Ref.hacspec_lib.Seq U8)
    (hpk : rpkR.b.val.length ≠ 32) (hrand : 19 + rrand.b.val.length ≤ Usize.max) :
    Ref.SetupBaseS (.mode_base, .DHKEM_X25519_HKDF_SHA256, .HKDF_SHA256, a) rpkR rinfo rrand
      ⦃ s => ∃ e, s = .Err e ⦄ := by
  unfold Ref.SetupBaseS
  rw [show Ref.kem ((.mode_base, .DHKEM_X25519_HKDF_SHA256, .HKDF_SHA256, a) : Ref.HPKEConfig) =
    ok .DHKEM_X25519_HKDF_SHA256 from rfl, bind_ok]
  apply spec_bind (ref_encap_bad rpkR rrand hpk hrand); rintro r ⟨e, rfl⟩
  simp [core.result.Result.Insts.CoreOpsTry.branch,
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]

/-- The reference `SetupBaseR` with DHKEM(X25519, HKDF-SHA256) and HKDF-SHA256 returns an
error when `renc` or `rskR` does not have 32 bytes. -/
theorem ref_setup_base_r_bad (a : Ref.hpke_aead.AEAD) (renc rskR rinfo : Ref.hacspec_lib.Seq U8)
    (h : renc.b.val.length ≠ 32 ∨ rskR.b.val.length ≠ 32) :
    Ref.SetupBaseR (.mode_base, .DHKEM_X25519_HKDF_SHA256, .HKDF_SHA256, a) renc rskR rinfo
      ⦃ s => ∃ e, s = .Err e ⦄ := by
  unfold Ref.SetupBaseR
  rw [show Ref.kem ((.mode_base, .DHKEM_X25519_HKDF_SHA256, .HKDF_SHA256, a) : Ref.HPKEConfig) =
    ok .DHKEM_X25519_HKDF_SHA256 from rfl, bind_ok]
  apply spec_bind (ref_decap_bad renc rskR h); rintro r ⟨e, rfl⟩
  simp [core.result.Result.Insts.CoreOpsTry.branch,
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]

/-- If `rpkR` does not have 32 bytes and `19 + len(rrand) ≤ Usize.max`, then the reference
`HpkeSeal` in base mode with DHKEM(X25519, HKDF-SHA256) and HKDF-SHA256 returns an error. -/
theorem ref_seal_bad (a : Ref.hpke_aead.AEAD) (rpkR rinfo raad rpt rrand : Ref.hacspec_lib.Seq U8)
    (hpk : rpkR.b.val.length ≠ 32) (hrand : 19 + rrand.b.val.length ≤ Usize.max) :
    Ref.HpkeSeal (.mode_base, .DHKEM_X25519_HKDF_SHA256, .HKDF_SHA256, a) rpkR rinfo raad rpt
        none none none rrand ⦃ s => ∃ e, s = .Err e ⦄ := by
  unfold Ref.HpkeSeal
  apply spec_bind (ref_setup_base_s_bad a rpkR rinfo rrand hpk hrand); rintro r ⟨e, rfl⟩
  simp [core.result.Result.Insts.CoreOpsTry.branch,
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]

/-- The reference `HpkeOpen` in base mode with DHKEM(X25519, HKDF-SHA256) and HKDF-SHA256
returns an error when `renc` or `rskR` does not have 32 bytes. -/
theorem ref_open_bad (a : Ref.hpke_aead.AEAD) (renc rct rskR rinfo raad : Ref.hacspec_lib.Seq U8)
    (h : renc.b.val.length ≠ 32 ∨ rskR.b.val.length ≠ 32) :
    Ref.HpkeOpen (.mode_base, .DHKEM_X25519_HKDF_SHA256, .HKDF_SHA256, a) (renc, rct) rskR rinfo
        raad none none none ⦃ s => ∃ e, s = .Err e ⦄ := by
  unfold Ref.HpkeOpen
  apply spec_bind (ref_setup_base_r_bad a renc rskR rinfo h); rintro r ⟨e, rfl⟩
  simp [core.result.Result.Insts.CoreOpsTry.branch,
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]

/-! ### Real side -/

/-- The real `dh_kem::encaps` for `DhKem25519` returns an error on a `pkR` of the wrong length.

Premises:
* Provider: HKDF-SHA256 Extract and Expand compute the shared models on `baseExtractDom` and
  `baseExpandDom`. `PkIsShared inst` and `DhRejectsLen inst` hold.
* Inputs: `sid = kemSuiteId`, `|ikm| = 32` and `|pkR| ≠ 32`. -/
theorem real_dh_kem_encaps_bad {C P E1 E2 : Type} (inst : Real.hpke_rs_crypto.HpkeCrypto C P E1 E2)
    (hX : ExtractIsSharedOn inst .HkdfSha256 baseExtractDom)
    (hE : ExpandIsSharedOn inst .HkdfSha256 baseExpandDom)
    (hpk : PkIsShared inst) (hdl : DhRejectsLen inst)
    (pkR sid ikm : Slice U8) (hpkR : pkR.val.length ≠ 32) (hsid : sid.val = kemSuiteId)
    (hikm : ikm.val.length = 32) :
    Real.dh_kem.encaps inst .DhKem25519 pkR sid ikm ⦃ r => ∃ e, r = .Err e ⦄ := by
  unfold Real.dh_kem.encaps
  have hlen : Slice.len ikm = 32#usize := by scalar_tac
  simp only [Real.hpke_rs_crypto.types.KemAlgorithm.private_key_len, bind_ok, hlen, massert,
    ite_true]
  apply spec_bind (real_derive_key_pair inst hX hE hpk sid ikm hsid hikm)
  rintro r ⟨pkE, skE, rfl, h1, h2⟩
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
  obtain ⟨e, he⟩ := hdl pkR (alloc.vec.Vec.deref skE) (Or.inl hpkR)
  change spec (Std.bind (inst.dh .DhKem25519 pkR (alloc.vec.Vec.deref skE)) _) _
  rw [he, bind_ok]
  simp [core.result.Result.Insts.CoreOpsTry.branch,
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]

/-- If `DhRejectsLen inst` holds and `enc` or `skR` does not have 32 bytes, then the real
`dh_kem::decaps` for `DhKem25519` returns an error. -/
theorem real_dh_kem_decaps_bad {C P E1 E2 : Type} (inst : Real.hpke_rs_crypto.HpkeCrypto C P E1 E2)
    (hdl : DhRejectsLen inst) (enc skR sid : Slice U8)
    (h : enc.val.length ≠ 32 ∨ skR.val.length ≠ 32) :
    Real.dh_kem.decaps inst .DhKem25519 enc skR sid ⦃ r => ∃ e, r = .Err e ⦄ := by
  unfold Real.dh_kem.decaps
  simp only [Real.dh_kem.deserialize]
  apply spec_bind (real_to_vec _); intro pkE hpkE
  obtain ⟨e, he⟩ := hdl (alloc.vec.Vec.deref pkE) skR (by rw [deref_val, hpkE]; exact h)
  rw [he, bind_ok]
  simp [core.result.Result.Insts.CoreOpsTry.branch,
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]

/-- The real `kem::encaps` returns an error on a `pkR` of the wrong length.

Premises:
* KEM: `hpke.kem_id = DhKem25519`.
* Provider: HKDF-SHA256 Extract and Expand compute the shared models on `baseExtractDom` and
  `baseExpandDom`. `PkIsShared inst` and `DhRejectsLen inst` hold.
* Randomness: `RngYields inst hpke.prng rand`.
* Inputs: `|pkR| ≠ 32`. -/
theorem real_encap_bad {C P E1 E2 : Type} (inst : Real.hpke_rs_crypto.HpkeCrypto C P E1 E2)
    (hpke : Real.Hpke C P E1 E2) (hkem : hpke.kem_id = .DhKem25519)
    (hX : ExtractIsSharedOn inst .HkdfSha256 baseExtractDom)
    (hE : ExpandIsSharedOn inst .HkdfSha256 baseExpandDom)
    (hpk : PkIsShared inst) (hdl : DhRejectsLen inst)
    (rand : List U8) (hR : RngYields inst hpke.prng rand)
    (pkR : Slice U8) (hpkR : pkR.val.length ≠ 32) :
    Real.kem.encaps inst hpke pkR ⦃ r => ∃ e, r.1 = .Err e ⦄ := by
  unfold Real.kem.encaps
  rw [hkem]
  simp only [Real.hpke_rs_crypto.types.KemAlgorithm.private_key_len, bind_ok]
  apply spec_bind (real_random inst hpke rand hR)
  rintro ⟨r, hpke1⟩ ⟨v, hr, hv, -⟩
  simp only at hr
  subst hr
  change spec (Std.bind (ok (core.result.Result.Ok v)) _) _
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
  apply spec_bind real_kem_ciphersuite; intro suite hsuite
  apply spec_bind (real_dh_kem_encaps_bad inst hX hE hpk hdl pkR _ _ hpkR
    (by rw [deref_val, hsuite]) (by rw [deref_val, hv]; exact hR.1))
  rintro r2 ⟨e, rfl⟩
  simp

/-- If `DhRejectsLen inst` holds and `enc` or `skR` does not have 32 bytes, then the real
`kem::decaps` for `DhKem25519` returns an error. -/
theorem real_decap_bad {C P E1 E2 : Type} (inst : Real.hpke_rs_crypto.HpkeCrypto C P E1 E2)
    (hdl : DhRejectsLen inst) (enc skR : Slice U8)
    (h : enc.val.length ≠ 32 ∨ skR.val.length ≠ 32) :
    Real.kem.decaps inst .DhKem25519 enc skR ⦃ r => ∃ e, r = .Err e ⦄ := by
  unfold Real.kem.decaps
  apply spec_bind real_kem_ciphersuite; intro suite hsuite
  exact real_dh_kem_decaps_bad inst hdl enc skR _ h

/-- hpke-rs `seal` returns an error on a `pkR` of the wrong length.

Premises:
* Mode and KEM: `self` is in base mode with the KEM `DhKem25519`.
* Provider: `SetupSpec inst` and `DhRejectsLen inst` hold.
* Randomness: `RngYields inst self.prng rand`.
* Inputs: `|pkR| ≠ 32`. -/
theorem real_seal_bad {C P E1 E2 : Type} (inst : Real.hpke_rs_crypto.HpkeCrypto C P E1 E2)
    (self : Real.Hpke C P E1 E2) (hm : self.mode = .Base) (hkem : self.kem_id = .DhKem25519)
    (hS : SetupSpec inst) (hdl : DhRejectsLen inst)
    (rand : List U8) (hR : RngYields inst self.prng rand)
    (pkR : Real.HpkePublicKey) (info aad pt : Slice U8) (hpkR : pkR.value.val.length ≠ 32) :
    Real.Hpke.seal inst self pkR info aad pt none none none ⦃ r => ∃ e, r.1 = .Err e ⦄ := by
  unfold Real.Hpke.seal Real.Hpke.setup_sender
  rw [hm]
  simp only [alloc.vec.Vec.as_slice, bind_ok, Std.bind_assoc]
  apply spec_bind (real_encap_bad inst self hkem hS.extract hS.expand hS.pk hdl rand hR _
    (by rw [deref_val]; exact hpkR))
  rintro ⟨r, self1⟩ ⟨e, he⟩
  simp only at he; subst he
  obtain ⟨h, hh⟩ := real_from_error e
  simp [core.result.Result.Insts.CoreOpsTry.branch,
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, hh]

/-- Let `self` be in base mode with the KEM `DhKem25519`, and let `DhRejectsLen inst` hold. If
`enc` or `skR` does not have 32 bytes, then hpke-rs `open` returns an error. -/
theorem real_open_bad {C P E1 E2 : Type} (inst : Real.hpke_rs_crypto.HpkeCrypto C P E1 E2)
    (self : Real.Hpke C P E1 E2) (hm : self.mode = .Base) (hkem : self.kem_id = .DhKem25519)
    (hdl : DhRejectsLen inst)
    (enc : Slice U8) (skR : Real.HpkePrivateKey) (info aad ct : Slice U8)
    (h : enc.val.length ≠ 32 ∨ skR.value.val.length ≠ 32) :
    Real.Hpke.open inst self enc skR info aad ct none none none ⦃ r => ∃ e, r = .Err e ⦄ := by
  unfold Real.Hpke.open Real.Hpke.setup_receiver
  rw [hm, hkem]
  simp only [bind_ok, Std.bind_assoc]
  apply spec_bind (real_decap_bad inst hdl enc _ (by rw [deref_val]; exact h))
  rintro r ⟨e, rfl⟩
  obtain ⟨h, hh⟩ := real_from_error e
  simp [core.result.Result.Insts.CoreOpsTry.branch,
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, hh]

/-! ### Seal and open for keys of every length -/

/-- Single-shot seal in base mode, for a public key `pkR` of every length.

Premises:
* Suite: `self` is in base mode with DHKEM(X25519, HKDF-SHA256), HKDF-SHA256 and an AEAD with
  `realAead self.aead_id = .seal m`. The reference AEAD `a` satisfies `AeadRel a self.aead_id`.
* Provider: `inst` satisfies `SetupSpec`, `DhRejectsLen`, and `SealIsShared` for that AEAD, `m`
  and the domain `D`. Its generator yields the 32 bytes `rand` from `self.prng`.
* Inputs: both sides get the same `pkR`, `info`, `aad` and `pt`, and no PSK, no PSK id and
  no sender key (`none`). The reference randomness is `rand`.
* Lengths: `200 + |info| ≤ Usize.max`, `|info| ≤ maxInfoLen`, `|pt| + 16 ≤ Usize.max` and
  `D |aad| |pt|`.

Conclusion: hpke-rs `seal` and hpke-spec `HpkeSeal` both return, and their results satisfy
`SealRel`. -/
theorem seal_base_refines_any_key {C P E1 E2 : Type}
    (inst : Real.hpke_rs_crypto.HpkeCrypto C P E1 E2)
    (self : Real.Hpke C P E1 E2) (hm : self.mode = .Base) (hkem : self.kem_id = .DhKem25519)
    (hkdf : self.kdf_id = .HkdfSha256) (m : Shared.Aead) (hma : realAead self.aead_id = .seal m)
    (D : AeadDomain) (hS : SetupSpec inst) (hseal : SealIsShared inst self.aead_id m D) (hdl : DhRejectsLen inst)
    (rand : List U8) (hR : RngYields inst self.prng rand)
    (a : Ref.hpke_aead.AEAD) (ha : AeadRel a self.aead_id)
    (pkR : Real.HpkePublicKey) (info aad pt : Slice U8)
    (rpkR rinfo raad rpt rrand : Ref.hacspec_lib.Seq U8)
    (h1 : rpkR.b.val = pkR.value.val) (h2 : rinfo.b.val = info.val) (h3 : raad.b.val = aad.val)
    (h4 : rpt.b.val = pt.val) (h5 : rrand.b.val = rand)
    (hinfo : 200 + info.val.length ≤ Usize.max) (hinfo' : info.val.length ≤ maxInfoLen)
    (hpt : pt.val.length + 16 ≤ Usize.max) (hD : D aad.val.length pt.val.length) :
    rel (Real.Hpke.seal inst self pkR info aad pt none none none)
      (Ref.HpkeSeal (.mode_base, .DHKEM_X25519_HKDF_SHA256, .HKDF_SHA256, a) rpkR rinfo raad rpt
        none none none rrand)
      (fun r s => SealRel r.1 s) := by
  by_cases hpkR : pkR.value.val.length = 32
  · exact seal_base_refines inst self hm hkem hkdf m hma D hS hseal rand hR a ha pkR info aad pt
      rpkR rinfo raad rpt rrand h1 h2 h3 h4 h5 hpkR hinfo hinfo' hpt hD
  · have hrand : 19 + rrand.b.val.length ≤ Usize.max := by rw [h5, hR.1]; scalar_tac
    apply rel_of_specs (real_seal_bad inst self hm hkem hS hdl rand hR pkR info aad
      pt hpkR) (ref_seal_bad a rpkR rinfo raad rpt rrand (by rw [h1]; exact hpkR) hrand)
    intro r s hr hs
    exact Or.inr ⟨hr, hs⟩

/-- Single-shot open in base mode, for an `enc` and a private key `skR` of every length.

Premises:
* Suite: `self` is in base mode with DHKEM(X25519, HKDF-SHA256), HKDF-SHA256 and an AEAD with
  `realAead self.aead_id = .seal m`. The reference AEAD `a` satisfies `AeadRel a self.aead_id`.
* Provider: `inst` satisfies `SetupSpec`, `DhRejectsLen`, and `OpenIsShared` for that AEAD, `m`
  and the domain `D`.
* Inputs: both sides get the same `enc`, `ct`, `skR`, `info` and `aad`, and no PSK, no PSK id
  and no sender key (`none`).
* Lengths: `200 + |info| ≤ Usize.max`, `|info| ≤ maxInfoLen` and `D |aad| (|ct| - 16)`.

Conclusion: hpke-rs `open` and hpke-spec `HpkeOpen` both return, and their results satisfy
`OpenRel`. -/
theorem open_base_refines_any_key {C P E1 E2 : Type}
    (inst : Real.hpke_rs_crypto.HpkeCrypto C P E1 E2)
    (self : Real.Hpke C P E1 E2) (hm : self.mode = .Base) (hkem : self.kem_id = .DhKem25519)
    (hkdf : self.kdf_id = .HkdfSha256) (m : Shared.Aead) (hma : realAead self.aead_id = .seal m)
    (D : AeadDomain) (hS : SetupSpec inst) (hopen : OpenIsShared inst self.aead_id m D) (hdl : DhRejectsLen inst)
    (a : Ref.hpke_aead.AEAD) (ha : AeadRel a self.aead_id)
    (enc : Slice U8) (skR : Real.HpkePrivateKey) (info aad ct : Slice U8)
    (renc rct rskR rinfo raad : Ref.hacspec_lib.Seq U8)
    (h1 : renc.b.val = enc.val) (h2 : rct.b.val = ct.val) (h3 : rskR.b.val = skR.value.val)
    (h4 : rinfo.b.val = info.val) (h5 : raad.b.val = aad.val)
    (hinfo : 200 + info.val.length ≤ Usize.max) (hinfo' : info.val.length ≤ maxInfoLen)
    (hD : D aad.val.length (ct.val.length - 16)) :
    rel (Real.Hpke.open inst self enc skR info aad ct none none none)
      (Ref.HpkeOpen (.mode_base, .DHKEM_X25519_HKDF_SHA256, .HKDF_SHA256, a) (renc, rct) rskR
        rinfo raad none none none)
      OpenRel := by
  by_cases hk : enc.val.length = 32 ∧ skR.value.val.length = 32
  · exact open_base_refines inst self hm hkem hkdf m hma D hS hopen a ha enc skR info aad ct
      renc rct rskR rinfo raad h1 h2 h3 h4 h5 hk.1 hk.2 hinfo hinfo' hD
  · have hb : enc.val.length ≠ 32 ∨ skR.value.val.length ≠ 32 := by omega
    apply rel_of_specs (real_open_bad inst self hm hkem hdl enc skR info aad ct hb)
      (ref_open_bad a renc rct rskR rinfo raad (by rw [h1, h3]; exact hb))
    intro r s hr hs
    exact Or.inr ⟨hr, hs⟩

end Sim
