/-
Copyright (c) 2026 Beneficial AI Foundation. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Beneficial AI Foundation
-/

module

public import HpkeSim.Rel
public import HpkeSim.Kdf.Defs
public import HpkeSim.KeySchedule.Defs
public import HpkeSim.KeySchedule.SpecDefs
public import HpkeSim.Witness.Defs
public import HpkeSim.DhKem.Defs
public import HpkeSim.Setup.Defs
public import HpkeSim.SealOpen.Defs

/-!
# Comparator challenge

Challenge for `lake comparator`. It states the track C theorems with `sorry` proofs: the
relational theorems, the reference and real halves of the key schedule, DHKEM, setup, and
seal and open, the export-only lemmas, and the witness theorems. It imports only modules that
prove none of these theorems.
`lake comparator` checks that `ComparatorSolution.lean` proves the same statements about the
same definitions, with only the axioms that `comparator.json` permits. Each statement here
must match its copy in `HpkeSim/`.
-/

@[expose] public section
open Aeneas Aeneas.Std Result WP

namespace Sim
open Sim.RefPure

theorem labeled_extract_refines {C P E1 E2 : Type}
    (inst : Real.hpke_rs_crypto.HpkeCrypto C P E1 E2)
    (alg : Ref.hpke_kdf.KDF) (hS : alg = .HKDF_SHA256)
    (ralg : Real.hpke_rs_crypto.types.KdfAlgorithm) (hA : KdfRel alg ralg)
    (hX : ExtractIsShared inst ralg)
    (salt suite : Slice U8) (label : Str) (ikm : Slice U8)
    (rsalt rsuite rlabel rikm : Ref.hacspec_lib.Seq U8)
    (h1 : rsalt.b.val = salt.val) (h2 : rsuite.b.val = suite.val)
    (h3 : rlabel.b.val = label.val) (h4 : rikm.b.val = ikm.val)
    (h : 7 + suite.val.length + label.val.length + ikm.val.length ≤ Usize.max) :
    Real.kdf.labeled_extract inst ralg salt suite label ikm ⦃ r =>
      Ref.hpke_kdf.LabeledExtract alg rsuite rsalt rlabel rikm ⦃ s => OkRel r s ⦄ ⦄ := sorry

theorem labeled_extract_refines_zero_salt {C P E1 E2 : Type}
    (inst : Real.hpke_rs_crypto.HpkeCrypto C P E1 E2)
    (alg : Ref.hpke_kdf.KDF) (hS : alg = .HKDF_SHA256)
    (ralg : Real.hpke_rs_crypto.types.KdfAlgorithm) (hA : KdfRel alg ralg)
    (hX : ExtractIsShared inst ralg)
    (salt suite : Slice U8) (label : Str) (ikm : Slice U8)
    (rsalt rsuite rlabel rikm : Ref.hacspec_lib.Seq U8)
    (h1 : salt.val = [0#u8]) (h1' : rsalt.b.val = []) (h2 : rsuite.b.val = suite.val)
    (h3 : rlabel.b.val = label.val) (h4 : rikm.b.val = ikm.val)
    (h : 7 + suite.val.length + label.val.length + ikm.val.length ≤ Usize.max) :
    Real.kdf.labeled_extract inst ralg salt suite label ikm ⦃ r =>
      Ref.hpke_kdf.LabeledExtract alg rsuite rsalt rlabel rikm ⦃ s => OkRel r s ⦄ ⦄ := sorry

theorem labeled_expand_refines {C P E1 E2 : Type}
    (inst : Real.hpke_rs_crypto.HpkeCrypto C P E1 E2)
    (alg : Ref.hpke_kdf.KDF) (hS : alg = .HKDF_SHA256)
    (ralg : Real.hpke_rs_crypto.types.KdfAlgorithm) (hA : KdfRel alg ralg)
    (hE : ExpandIsShared inst ralg)
    (prk suite : Slice U8) (label : Str) (info : Slice U8) (len : Usize)
    (rprk rsuite rlabel rinfo : Ref.hacspec_lib.Seq U8)
    (h1 : rprk.b.val = prk.val) (h2 : rsuite.b.val = suite.val)
    (h3 : rlabel.b.val = label.val) (h4 : rinfo.b.val = info.val)
    (hprk : prk.val.length = Shared.hashLen (kdfHash ralg))
    (hL : len.val ≤ 255 * nhRef alg)
    (h : 9 + suite.val.length + label.val.length + info.val.length ≤ Usize.max) :
    Real.kdf.labeled_expand inst ralg prk suite label info len ⦃ r =>
      Ref.hpke_kdf.LabeledExpand alg rsuite rprk rlabel rinfo len ⦃ s => OkRel r s ⦄ ⦄ := sorry

theorem ref_key_schedule_base_spec (k : Ref.hpke_kem.KEM) (d : Ref.hpke_kdf.KDF)
    (a : Ref.hpke_aead.AEAD) (hS : d = .HKDF_SHA256)
    (rss rinfo rpsk rpsk_id : Ref.hacspec_lib.Seq U8)
    (hrpsk : rpsk.b.val = []) (hrpsk_id : rpsk_id.b.val = [])
    (hinfo : 200 + rinfo.b.val.length ≤ Usize.max) :
    Ref.KeySchedule (.mode_base, k, d, a) rss rinfo rpsk rpsk_id ⦃ s =>
      ∃ t, s = .Ok t ∧ refCtx t = keyScheduleBase ⟨refKem k, refAead a⟩ rss.b.val rinfo.b.val ⦄ := sorry

theorem real_key_schedule_base_spec_on {C P E1 E2 : Type}
    (inst : Real.hpke_rs_crypto.HpkeCrypto C P E1 E2)
    (self : Real.Hpke C P E1 E2) (hm : self.mode = .Base) (hkdf : self.kdf_id = .HkdfSha256)
    (kem : KemId) (hkem : realKem self.kem_id = some kem)
    {DX DE : Nat → Nat → Prop}
    (hX : ExtractIsSharedOn inst self.kdf_id DX) (hE : ExpandIsSharedOn inst self.kdf_id DE)
    (hL : LengthsStd inst) (hP : ∃ p, inst.prng = ok p)
    (ss info psk psk_id : Slice U8) (hpsk : psk.val = []) (hpsk_id : psk_id.val = [])
    (hinfo : 200 + info.val.length ≤ Usize.max)
    (hD1 : DX 1 (hpkeV1.length + 10 + lPskIdHash.length))
    (hD2 : DX 1 (hpkeV1.length + 10 + lInfoHash.length + info.val.length))
    (hD3 : DX ss.val.length (hpkeV1.length + 10 + lSecret.length))
    (hDE : ∀ n L, n ≤ 200 → L ≤ 64 → DE n L) :
    Real.Hpke.key_schedule inst self ss info psk psk_id ⦃ r =>
      ∃ c, r = .Ok c ∧
        realCtx c = keyScheduleBase ⟨kem, realAead self.aead_id⟩ ss.val info.val ∧
        (realCtx c).Wf ⟨kem, realAead self.aead_id⟩ ∧
        c.hpke.mode = self.mode ∧ c.hpke.kem_id = self.kem_id ∧
        c.hpke.kdf_id = self.kdf_id ∧ c.hpke.aead_id = self.aead_id ⦄ := sorry

theorem real_key_schedule_base_spec {C P E1 E2 : Type}
    (inst : Real.hpke_rs_crypto.HpkeCrypto C P E1 E2)
    (self : Real.Hpke C P E1 E2) (hm : self.mode = .Base) (hkdf : self.kdf_id = .HkdfSha256)
    (kem : KemId) (hkem : realKem self.kem_id = some kem)
    (hX : ExtractIsSharedOn inst .HkdfSha256 baseExtractDom)
    (hE : ExpandIsSharedOn inst .HkdfSha256 baseExpandDom)
    (hL : LengthsStd inst) (hP : ∃ p, inst.prng = ok p)
    (ss info psk psk_id : Slice U8) (hpsk : psk.val = []) (hpsk_id : psk_id.val = [])
    (hinfo : 200 + info.val.length ≤ Usize.max)
    (hss : ss.val.length ≤ 64) (hinfo' : info.val.length ≤ maxInfoLen) :
    Real.Hpke.key_schedule inst self ss info psk psk_id ⦃ r =>
      ∃ c, r = .Ok c ∧
        realCtx c = keyScheduleBase ⟨kem, realAead self.aead_id⟩ ss.val info.val ∧
        (realCtx c).Wf ⟨kem, realAead self.aead_id⟩ ∧
        c.hpke.mode = self.mode ∧ c.hpke.kem_id = self.kem_id ∧
        c.hpke.kdf_id = self.kdf_id ∧ c.hpke.aead_id = self.aead_id ⦄ := sorry

theorem key_schedule_base_refines_on {C P E1 E2 : Type}
    (inst : Real.hpke_rs_crypto.HpkeCrypto C P E1 E2)
    (self : Real.Hpke C P E1 E2) (hm : self.mode = .Base)
    {DX DE : Nat → Nat → Prop}
    (hX : ExtractIsSharedOn inst self.kdf_id DX) (hE : ExpandIsSharedOn inst self.kdf_id DE)
    (hL : LengthsStd inst) (hP : ∃ p, inst.prng = ok p)
    (k : Ref.hpke_kem.KEM) (d : Ref.hpke_kdf.KDF) (a : Ref.hpke_aead.AEAD) (hS : d = .HKDF_SHA256)
    (hk : KemRel k self.kem_id) (hd : KdfIdRel d self.kdf_id) (ha : AeadRel a self.aead_id)
    (ss info psk psk_id : Slice U8) (rss rinfo rpsk rpsk_id : Ref.hacspec_lib.Seq U8)
    (h1 : rss.b.val = ss.val) (h2 : rinfo.b.val = info.val)
    (hpsk : psk.val = []) (hpsk_id : psk_id.val = [])
    (hrpsk : rpsk.b.val = []) (hrpsk_id : rpsk_id.b.val = [])
    (hinfo : 200 + info.val.length ≤ Usize.max)
    (hD1 : DX 1 (hpkeV1.length + 10 + lPskIdHash.length))
    (hD2 : DX 1 (hpkeV1.length + 10 + lInfoHash.length + info.val.length))
    (hD3 : DX ss.val.length (hpkeV1.length + 10 + lSecret.length))
    (hDE : ∀ n L, n ≤ 200 → L ≤ 64 → DE n L) :
    rel (Real.Hpke.key_schedule inst self ss info psk psk_id)
        (Ref.KeySchedule (.mode_base, k, d, a) rss rinfo rpsk rpsk_id) KsRel := sorry

theorem key_schedule_base_refines {C P E1 E2 : Type}
    (inst : Real.hpke_rs_crypto.HpkeCrypto C P E1 E2)
    (self : Real.Hpke C P E1 E2) (hm : self.mode = .Base)
    (hX : ExtractIsShared inst self.kdf_id) (hE : ExpandIsShared inst self.kdf_id)
    (hL : LengthsStd inst) (hP : ∃ p, inst.prng = ok p)
    (k : Ref.hpke_kem.KEM) (d : Ref.hpke_kdf.KDF) (a : Ref.hpke_aead.AEAD) (hS : d = .HKDF_SHA256)
    (hk : KemRel k self.kem_id) (hd : KdfIdRel d self.kdf_id) (ha : AeadRel a self.aead_id)
    (ss info psk psk_id : Slice U8) (rss rinfo rpsk rpsk_id : Ref.hacspec_lib.Seq U8)
    (h1 : rss.b.val = ss.val) (h2 : rinfo.b.val = info.val)
    (hpsk : psk.val = []) (hpsk_id : psk_id.val = [])
    (hrpsk : rpsk.b.val = []) (hrpsk_id : rpsk_id.b.val = [])
    (hinfo : 200 + info.val.length ≤ Usize.max) :
    rel (Real.Hpke.key_schedule inst self ss info psk psk_id)
        (Ref.KeySchedule (.mode_base, k, d, a) rss rinfo rpsk rpsk_id) KsRel := sorry

theorem key_schedule_base_refines_base {C P E1 E2 : Type}
    (inst : Real.hpke_rs_crypto.HpkeCrypto C P E1 E2)
    (self : Real.Hpke C P E1 E2) (hm : self.mode = .Base)
    (hX : ExtractIsSharedOn inst .HkdfSha256 baseExtractDom)
    (hE : ExpandIsSharedOn inst .HkdfSha256 baseExpandDom)
    (hL : LengthsStd inst) (hP : ∃ p, inst.prng = ok p)
    (k : Ref.hpke_kem.KEM) (d : Ref.hpke_kdf.KDF) (a : Ref.hpke_aead.AEAD) (hS : d = .HKDF_SHA256)
    (hk : KemRel k self.kem_id) (hd : KdfIdRel d self.kdf_id) (ha : AeadRel a self.aead_id)
    (ss info psk psk_id : Slice U8) (rss rinfo rpsk rpsk_id : Ref.hacspec_lib.Seq U8)
    (h1 : rss.b.val = ss.val) (h2 : rinfo.b.val = info.val)
    (hpsk : psk.val = []) (hpsk_id : psk_id.val = [])
    (hrpsk : rpsk.b.val = []) (hrpsk_id : rpsk_id.b.val = [])
    (hinfo : 200 + info.val.length ≤ Usize.max)
    (hss : ss.val.length ≤ 64) (hinfo' : info.val.length ≤ 2 ^ 61 - 91) :
    rel (Real.Hpke.key_schedule inst self ss info psk psk_id)
        (Ref.KeySchedule (.mode_base, k, d, a) rss rinfo rpsk rpsk_id) KsRel := sorry

theorem ref_encap_spec (rpkR rrand : Ref.hacspec_lib.Seq U8) (hpk : rpkR.b.val.length = 32)
    (hrand : 19 + rrand.b.val.length ≤ Usize.max) :
    Ref.hpke_kem.Encap .DHKEM_X25519_HKDF_SHA256 rpkR rrand ⦃ s =>
      Agrees s (encap ⟨rpkR.b.val, hpk⟩ rrand.b.val)
        (fun q v => q.1.b.val = v.1.val ∧ q.2.b.val = v.2.val) ⦄ := sorry

theorem ref_decap_spec (renc rskR : Ref.hacspec_lib.Seq U8) (henc : renc.b.val.length = 32)
    (hsk : rskR.b.val.length = 32) :
    Ref.hpke_kem.Decap .DHKEM_X25519_HKDF_SHA256 renc rskR ⦃ s =>
      Agrees s (decap ⟨renc.b.val, henc⟩ ⟨rskR.b.val, hsk⟩) (fun q v => q.b.val = v.val) ⦄ := sorry

theorem real_encap_spec {C P E1 E2 : Type} (inst : Real.hpke_rs_crypto.HpkeCrypto C P E1 E2)
    (hpke : Real.Hpke C P E1 E2) (hkem : hpke.kem_id = .DhKem25519)
    (hX : ExtractIsSharedOn inst .HkdfSha256 baseExtractDom)
    (hE : ExpandIsSharedOn inst .HkdfSha256 baseExpandDom)
    (hdh : DhIsShared inst) (hpk : PkIsShared inst)
    (rand : List U8) (hR : RngYields inst hpke.prng rand)
    (pkR : Slice U8) (hpkR : pkR.val.length = 32) :
    Real.kem.encaps inst hpke pkR ⦃ r =>
      Agrees r.1 (encap ⟨pkR.val, hpkR⟩ rand)
        (fun a v => a.1.val = v.1.val ∧ a.2.val = v.2.val) ∧
      r.2.mode = hpke.mode ∧ r.2.kem_id = hpke.kem_id ∧ r.2.kdf_id = hpke.kdf_id ∧
      r.2.aead_id = hpke.aead_id ⦄ := sorry

theorem real_decap_spec {C P E1 E2 : Type} (inst : Real.hpke_rs_crypto.HpkeCrypto C P E1 E2)
    (hX : ExtractIsSharedOn inst .HkdfSha256 baseExtractDom)
    (hE : ExpandIsSharedOn inst .HkdfSha256 baseExpandDom)
    (hdh : DhIsShared inst) (hpk : PkIsShared inst)
    (enc skR : Slice U8) (henc : enc.val.length = 32) (hsk : skR.val.length = 32) :
    Real.kem.decaps inst .DhKem25519 enc skR ⦃ r =>
      Agrees r (decap ⟨enc.val, henc⟩ ⟨skR.val, hsk⟩) (fun a v => a.val = v.val) ⦄ := sorry

theorem encap_refines {C P E1 E2 : Type} (inst : Real.hpke_rs_crypto.HpkeCrypto C P E1 E2)
    (hpke : Real.Hpke C P E1 E2) (hkem : hpke.kem_id = .DhKem25519)
    (hX : ExtractIsSharedOn inst .HkdfSha256 baseExtractDom)
    (hE : ExpandIsSharedOn inst .HkdfSha256 baseExpandDom)
    (hdh : DhIsShared inst) (hpk : PkIsShared inst)
    (rand : List U8) (hR : RngYields inst hpke.prng rand)
    (pkR : Slice U8) (rpkR rrand : Ref.hacspec_lib.Seq U8)
    (h1 : rpkR.b.val = pkR.val) (h2 : rrand.b.val = rand) (hpkR : pkR.val.length = 32) :
    rel (Real.kem.encaps inst hpke pkR)
      (Ref.hpke_kem.Encap .DHKEM_X25519_HKDF_SHA256 rpkR rrand) (fun r s => EncapRel r.1 s) :=
  sorry

theorem decap_refines {C P E1 E2 : Type} (inst : Real.hpke_rs_crypto.HpkeCrypto C P E1 E2)
    (hX : ExtractIsSharedOn inst .HkdfSha256 baseExtractDom)
    (hE : ExpandIsSharedOn inst .HkdfSha256 baseExpandDom)
    (hdh : DhIsShared inst) (hpk : PkIsShared inst)
    (enc skR : Slice U8) (renc rskR : Ref.hacspec_lib.Seq U8)
    (h1 : renc.b.val = enc.val) (h2 : rskR.b.val = skR.val)
    (henc : enc.val.length = 32) (hsk : skR.val.length = 32) :
    rel (Real.kem.decaps inst .DhKem25519 enc skR)
      (Ref.hpke_kem.Decap .DHKEM_X25519_HKDF_SHA256 renc rskR) DecapRel := sorry

theorem ref_setup_base_s_spec (a : Ref.hpke_aead.AEAD) (rpkR rinfo rrand : Ref.hacspec_lib.Seq U8)
    (hpk : rpkR.b.val.length = 32) (hrand : 19 + rrand.b.val.length ≤ Usize.max)
    (hinfo : 200 + rinfo.b.val.length ≤ Usize.max) :
    Ref.SetupBaseS (.mode_base, .DHKEM_X25519_HKDF_SHA256, .HKDF_SHA256, a) rpkR rinfo rrand
      ⦃ s => Agrees s (setupBaseS (refAead a) ⟨rpkR.b.val, hpk⟩ rinfo.b.val rrand.b.val)
        (fun q v => q.1.b.val = v.1.val ∧ refCtx q.2 = v.2) ⦄ := sorry

theorem ref_setup_base_r_spec (a : Ref.hpke_aead.AEAD) (renc rskR rinfo : Ref.hacspec_lib.Seq U8)
    (henc : renc.b.val.length = 32) (hsk : rskR.b.val.length = 32)
    (hinfo : 200 + rinfo.b.val.length ≤ Usize.max) :
    Ref.SetupBaseR (.mode_base, .DHKEM_X25519_HKDF_SHA256, .HKDF_SHA256, a) renc rskR rinfo
      ⦃ s => Agrees s (setupBaseR (refAead a) ⟨renc.b.val, henc⟩ ⟨rskR.b.val, hsk⟩ rinfo.b.val)
        (fun t v => refCtx t = v) ⦄ := sorry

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
          a.2.hpke.aead_id = self.aead_id) ⦄ := sorry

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
          c.hpke.kdf_id = self.kdf_id ∧ c.hpke.aead_id = self.aead_id) ⦄ := sorry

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
      (fun r s => SetupSRel r.1 s) := sorry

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
      SetupRRel := sorry

theorem ref_seal_base_spec (m : Shared.Aead) (a : Ref.hpke_aead.AEAD) (ha : refAead a = .seal m)
    (rpkR rinfo raad rpt rrand : Ref.hacspec_lib.Seq U8)
    (hpk : rpkR.b.val.length = 32) (hrand : 19 + rrand.b.val.length ≤ Usize.max)
    (hinfo : 200 + rinfo.b.val.length ≤ Usize.max) (hpt : rpt.b.val.length + 16 ≤ Usize.max) :
    Ref.HpkeSeal (.mode_base, .DHKEM_X25519_HKDF_SHA256, .HKDF_SHA256, a) rpkR rinfo raad rpt
        none none none rrand ⦃ s =>
      Agrees s (sealBase m ⟨rpkR.b.val, hpk⟩ rinfo.b.val raad.b.val rpt.b.val rrand.b.val)
        (fun q v => q.1.b.val = v.1.val ∧ q.2.b.val = v.2) ⦄ := sorry

theorem ref_open_base_spec (m : Shared.Aead) (a : Ref.hpke_aead.AEAD) (ha : refAead a = .seal m)
    (renc rct rskR rinfo raad : Ref.hacspec_lib.Seq U8)
    (henc : renc.b.val.length = 32) (hsk : rskR.b.val.length = 32)
    (hinfo : 200 + rinfo.b.val.length ≤ Usize.max) :
    Ref.HpkeOpen (.mode_base, .DHKEM_X25519_HKDF_SHA256, .HKDF_SHA256, a) (renc, rct) rskR rinfo
        raad none none none ⦃ s =>
      Agrees s (openBase m ⟨renc.b.val, henc⟩ ⟨rskR.b.val, hsk⟩ rinfo.b.val raad.b.val rct.b.val)
        (fun q v => q.b.val = v) ⦄ := sorry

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
        (fun a v => a.1.val = v.1.val ∧ a.2.val = v.2) ⦄ := sorry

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
        (fun a v => a.val = v) ⦄ := sorry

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
      (fun r s => SealRel r.1 s) := sorry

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
      OpenRel := sorry

theorem ref_seal_export_only (rpkR rinfo raad rpt rrand : Ref.hacspec_lib.Seq U8)
    (hpk : rpkR.b.val.length = 32) (hrand : 19 + rrand.b.val.length ≤ Usize.max)
    (hinfo : 200 + rinfo.b.val.length ≤ Usize.max) :
    Ref.HpkeSeal (.mode_base, .DHKEM_X25519_HKDF_SHA256, .HKDF_SHA256, .Export_only) rpkR rinfo
        raad rpt none none none rrand ⦃ s => ∃ e, s = .Err e ⦄ := sorry

theorem ref_open_export_only (renc rct rskR rinfo raad : Ref.hacspec_lib.Seq U8)
    (henc : renc.b.val.length = 32) (hsk : rskR.b.val.length = 32)
    (hinfo : 200 + rinfo.b.val.length ≤ Usize.max) :
    Ref.HpkeOpen (.mode_base, .DHKEM_X25519_HKDF_SHA256, .HKDF_SHA256, .Export_only) (renc, rct)
        rskR rinfo raad none none none ⦃ s => ∃ e, s = .Err e ⦄ := sorry

theorem real_seal_export_only {C P E1 E2 : Type} (inst : Real.hpke_rs_crypto.HpkeCrypto C P E1 E2)
    (self : Real.Hpke C P E1 E2) (hm : self.mode = .Base) (hkem : self.kem_id = .DhKem25519)
    (hkdf : self.kdf_id = .HkdfSha256) (hx : self.aead_id = .HpkeExport) (hS : SetupSpec inst)
    (rand : List U8) (hR : RngYields inst self.prng rand)
    (pkR : Real.HpkePublicKey) (info aad pt : Slice U8) (hpkR : pkR.value.val.length = 32)
    (hinfo : 200 + info.val.length ≤ Usize.max) (hinfo' : info.val.length ≤ maxInfoLen) :
    Real.Hpke.seal inst self pkR info aad pt none none none ⦃ r => ∃ e, r.1 = .Err e ⦄ := sorry

theorem real_open_export_only {C P E1 E2 : Type} (inst : Real.hpke_rs_crypto.HpkeCrypto C P E1 E2)
    (self : Real.Hpke C P E1 E2) (hm : self.mode = .Base) (hkem : self.kem_id = .DhKem25519)
    (hkdf : self.kdf_id = .HkdfSha256) (hx : self.aead_id = .HpkeExport) (hS : SetupSpec inst)
    (enc : Slice U8) (skR : Real.HpkePrivateKey) (info aad ct : Slice U8)
    (henc : enc.val.length = 32) (hsk : skR.value.val.length = 32)
    (hinfo : 200 + info.val.length ≤ Usize.max) (hinfo' : info.val.length ≤ maxInfoLen) :
    Real.Hpke.open inst self enc skR info aad ct none none none ⦃ r => ∃ e, r = .Err e ⦄ := sorry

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
      (fun r s => SealRel r.1 s) := sorry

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
      OpenRel := sorry

end Sim

namespace Sim.Witness
open Real.hpke_rs_crypto

theorem providerSpec (rand : List U8) (a : types.AeadAlgorithm) (m : Shared.Aead)
    (ha : realAead a = .seal m) (D : AeadDomain) :
    ProviderSpec (instR rand) a m D := sorry

theorem rngYields (rand : List U8) (h : rand.length = 32) : RngYields (instR rand) () rand := sorry

theorem dhRejectsLen (rand : List U8) : DhRejectsLen (instR rand) := sorry

theorem key_schedule_instance :
    rel (Real.Hpke.key_schedule inst self0 emptyS emptyS emptyS emptyS)
      (Ref.KeySchedule (.mode_base, .DHKEM_X25519_HKDF_SHA256, .HKDF_SHA256, .AES_128_GCM)
        emptyR emptyR emptyR emptyR) KsRel := sorry

theorem real_key_schedule_instance (rand : List U8) :
    Real.Hpke.key_schedule (instR rand) self0 emptyS emptyS emptyS emptyS ⦃ r =>
      ∃ c, r = .Ok c ∧
        realCtx c = Sim.RefPure.keyScheduleBase ⟨.x25519, .seal .aes128gcm⟩ [] [] ∧
        (realCtx c).Wf ⟨.x25519, .seal .aes128gcm⟩ ∧
        c.hpke.mode = .Base ∧ c.hpke.kem_id = .DhKem25519 ∧
        c.hpke.kdf_id = .HkdfSha256 ∧ c.hpke.aead_id = .Aes128Gcm ⦄ := sorry

theorem seal_instance :
    rel (Real.Hpke.seal inst self256 ⟨key32⟩ emptyS emptyS emptyS none none none)
      (Ref.HpkeSeal (.mode_base, .DHKEM_X25519_HKDF_SHA256, .HKDF_SHA256, .AES_256_GCM) rkey32
        emptyR emptyR emptyR none none none rzero32)
      (fun r s => SealRel r.1 s) := sorry

theorem open_instance :
    rel (Real.Hpke.open inst self256 (alloc.vec.Vec.deref key32) ⟨key32⟩ emptyS emptyS emptyS
        none none none)
      (Ref.HpkeOpen (.mode_base, .DHKEM_X25519_HKDF_SHA256, .HKDF_SHA256, .AES_256_GCM)
        (rkey32, emptyR) rkey32 emptyR emptyR none none none)
      OpenRel := sorry

end Sim.Witness
