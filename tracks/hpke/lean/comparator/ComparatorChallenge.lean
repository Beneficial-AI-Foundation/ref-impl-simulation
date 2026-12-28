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
public import HpkeSim.Context.Defs
public import HpkeSim.Export.Defs

/-!
# Comparator challenge

Challenge for `lake comparator`. It states the track C theorems with `sorry` proofs:
* the relational theorems of labeled HKDF, the key schedule, DHKEM, setup, and single-shot
  seal and open.
* the relational theorems of seal and open for keys of every length.
* the relational theorems of multi-shot context steps and runs, setup followed by a run, and
  secret export.
* the reference and real halves of the key schedule, DHKEM, setup, and single-shot seal and
  open.
* the reference and real halves of multi-shot context steps and runs, and of secret export.
* the export-only lemmas of single-shot seal and open, and of the reference context calls.
* three lemmas about the pure spec of a context: `computeNonce_inj`, `ctxStep_at_limit` and
  `ctxRun_limit`.
* the witness theorems.

The challenge imports only modules that prove none of these theorems. `lake comparator`
checks that the comparator solution proves the same statements about the same definitions.
The proofs can use only the axioms that `comparator.json` permits. Each statement must match
the theorem of the same name in the `HpkeSim` library.

The theorems assume premises on the crypto provider `inst`, such as `ExtractIsShared` and
`SealIsShared`. The witness theorems show that the provider `instR rand` meets `ExportSpec`,
`DhRejectsLen`, and `ProviderSpec` for every AEAD other than export-only. For a 32-byte
`rand`, it also meets `RngYields`. The theorems `key_schedule_instance`, `seal_instance`
and `open_instance` state `rel` for fixed inputs.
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

theorem ref_context_s_seal_spec (m : Shared.Aead) (a : Ref.hpke_aead.AEAD)
    (ha : refAead a = .seal m)
    (t : Ref.hacspec_lib.Seq U8 × Ref.hacspec_lib.Seq U8 × U64 × Ref.hacspec_lib.Seq U8)
    (hlen : CtxLen m (refCtx t)) (aad pt : Ref.hacspec_lib.Seq U8)
    (hpt : pt.b.val.length + 16 ≤ Usize.max) :
    Ref.ContextS_Seal a t aad pt ⦃ s =>
      Agrees s (ctxSeal m (refCtx t) aad.b.val pt.b.val)
        (fun q v => q.1.b.val = v.1 ∧ refCtx q.2 = v.2) ⦄ := sorry

theorem ref_context_r_open_spec (m : Shared.Aead) (a : Ref.hpke_aead.AEAD)
    (ha : refAead a = .seal m)
    (t : Ref.hacspec_lib.Seq U8 × Ref.hacspec_lib.Seq U8 × U64 × Ref.hacspec_lib.Seq U8)
    (hlen : CtxLen m (refCtx t)) (aad ct : Ref.hacspec_lib.Seq U8) :
    Ref.ContextR_Open a t aad ct ⦃ s =>
      Agrees s (ctxOpen m (refCtx t) aad.b.val ct.b.val)
        (fun q v => q.1.b.val = v.1 ∧ refCtx q.2 = v.2) ⦄ := sorry

theorem ref_context_s_seal_export_only (k : KemId)
    (t : Ref.hacspec_lib.Seq U8 × Ref.hacspec_lib.Seq U8 × U64 × Ref.hacspec_lib.Seq U8)
    (hwf : (refCtx t).Wf ⟨k, .exportOnly⟩) (aad pt : Ref.hacspec_lib.Seq U8) :
    Ref.ContextS_Seal .Export_only t aad pt ⦃ s => ∃ e, s = .Err e ⦄ := sorry

theorem ref_context_r_open_export_only (k : KemId)
    (t : Ref.hacspec_lib.Seq U8 × Ref.hacspec_lib.Seq U8 × U64 × Ref.hacspec_lib.Seq U8)
    (hwf : (refCtx t).Wf ⟨k, .exportOnly⟩) (aad ct : Ref.hacspec_lib.Seq U8) :
    Ref.ContextR_Open .Export_only t aad ct ⦃ s => ∃ e, s = .Err e ⦄ := sorry

theorem real_context_seal_spec {C P E1 E2 : Type} (inst : Real.hpke_rs_crypto.HpkeCrypto C P E1 E2)
    (hL : LengthsStd inst) (m : Shared.Aead) (D : AeadDomain) (c : Real.Context C P E1 E2)
    (hma : realAead c.hpke.aead_id = .seal m) (hseal : SealIsShared inst c.hpke.aead_id m D)
    (hlen : CtxLen m (realCtx c)) (aad pt : Slice U8) (hD : D aad.val.length pt.val.length)
    (hpt : pt.val.length + 16 ≤ Usize.max) :
    Real.Context.seal inst c aad pt ⦃ r =>
      Agrees r.1 (ctxStep m (realCtx c) (.seal aad.val pt.val)).1 (fun v p => v.val = p) ∧
      realCtx r.2 = (ctxStep m (realCtx c) (.seal aad.val pt.val)).2 ∧ r.2.hpke = c.hpke ⦄ := sorry

theorem real_context_open_spec {C P E1 E2 : Type} (inst : Real.hpke_rs_crypto.HpkeCrypto C P E1 E2)
    (hL : LengthsStd inst) (m : Shared.Aead) (D : AeadDomain) (c : Real.Context C P E1 E2)
    (hma : realAead c.hpke.aead_id = .seal m) (hopen : OpenIsShared inst c.hpke.aead_id m D)
    (hlen : CtxLen m (realCtx c)) (aad ct : Slice U8) (hD : D aad.val.length (ct.val.length - 16)) :
    Real.Context.open inst c aad ct ⦃ r =>
      Agrees r.1 (ctxStep m (realCtx c) (.open_ aad.val ct.val)).1 (fun v p => v.val = p) ∧
      realCtx r.2 = (ctxStep m (realCtx c) (.open_ aad.val ct.val)).2 ∧ r.2.hpke = c.hpke ⦄ := sorry

theorem context_seal_refines {C P E1 E2 : Type} (inst : Real.hpke_rs_crypto.HpkeCrypto C P E1 E2)
    (hL : LengthsStd inst) (m : Shared.Aead) (D : AeadDomain) (a : Ref.hpke_aead.AEAD)
    (c : Real.Context C P E1 E2)
    (t : Ref.hacspec_lib.Seq U8 × Ref.hacspec_lib.Seq U8 × U64 × Ref.hacspec_lib.Seq U8)
    (h : SimInv m a c t) (hseal : SealIsShared inst c.hpke.aead_id m D)
    (aad pt : Slice U8) (raad rpt : Ref.hacspec_lib.Seq U8)
    (h1 : raad.b.val = aad.val) (h2 : rpt.b.val = pt.val)
    (hD : D aad.val.length pt.val.length) (hpt : pt.val.length + 16 ≤ Usize.max) :
    rel (Real.Context.seal inst c aad pt) (Ref.ContextS_Seal a t raad rpt) (StepRel m a t) := sorry

theorem context_open_refines {C P E1 E2 : Type} (inst : Real.hpke_rs_crypto.HpkeCrypto C P E1 E2)
    (hL : LengthsStd inst) (m : Shared.Aead) (D : AeadDomain) (a : Ref.hpke_aead.AEAD)
    (c : Real.Context C P E1 E2)
    (t : Ref.hacspec_lib.Seq U8 × Ref.hacspec_lib.Seq U8 × U64 × Ref.hacspec_lib.Seq U8)
    (h : SimInv m a c t) (hopen : OpenIsShared inst c.hpke.aead_id m D)
    (aad ct : Slice U8) (raad rct : Ref.hacspec_lib.Seq U8)
    (h1 : raad.b.val = aad.val) (h2 : rct.b.val = ct.val)
    (hD : D aad.val.length (ct.val.length - 16)) :
    rel (Real.Context.open inst c aad ct) (Ref.ContextR_Open a t raad rct) (StepRel m a t) := sorry

theorem real_run_spec {C P E1 E2 : Type} (inst : Real.hpke_rs_crypto.HpkeCrypto C P E1 E2)
    (hL : LengthsStd inst) (m : Shared.Aead) (D : AeadDomain) (c : Real.Context C P E1 E2)
    (hma : realAead c.hpke.aead_id = .seal m) (hseal : SealIsShared inst c.hpke.aead_id m D)
    (hopen : OpenIsShared inst c.hpke.aead_id m D) (hlen : CtxLen m (realCtx c))
    (ops : List RealOp) (hok : ∀ op ∈ ops, OpOk D op.spec) :
    realRun inst c ops ⦃ r =>
      List.Forall₂ (fun x o => Agrees x o (fun v p => v.val = p)) r.1
        (ctxRun m (realCtx c) (ops.map RealOp.spec)).1 ∧
      realCtx r.2 = (ctxRun m (realCtx c) (ops.map RealOp.spec)).2 ∧ r.2.hpke = c.hpke ⦄ := sorry

theorem ref_run_spec (m : Shared.Aead) (a : Ref.hpke_aead.AEAD) (ha : refAead a = .seal m)
    (t : Ref.hacspec_lib.Seq U8 × Ref.hacspec_lib.Seq U8 × U64 × Ref.hacspec_lib.Seq U8)
    (hlen : CtxLen m (refCtx t)) (ops : List RefOp)
    (hok : ∀ op ∈ ops, OpOk (fun _ _ => True) op.spec) :
    refRun a t ops ⦃ s =>
      List.Forall₂ (fun y o => Agrees y o (fun q p => q.b.val = p)) s.1
        (ctxRun m (refCtx t) (ops.map RefOp.spec)).1 ∧
      refCtx s.2 = (ctxRun m (refCtx t) (ops.map RefOp.spec)).2 ⦄ := sorry

theorem run_refines {C P E1 E2 : Type} (inst : Real.hpke_rs_crypto.HpkeCrypto C P E1 E2)
    (hL : LengthsStd inst) (m : Shared.Aead) (D : AeadDomain) (a : Ref.hpke_aead.AEAD)
    (c : Real.Context C P E1 E2)
    (t : Ref.hacspec_lib.Seq U8 × Ref.hacspec_lib.Seq U8 × U64 × Ref.hacspec_lib.Seq U8)
    (h : SimInv m a c t) (hseal : SealIsShared inst c.hpke.aead_id m D)
    (hopen : OpenIsShared inst c.hpke.aead_id m D)
    (ops : List RealOp) (rops : List RefOp) (hops : ops.map RealOp.spec = rops.map RefOp.spec)
    (hok : ∀ op ∈ ops, OpOk D op.spec) :
    rel (realRun inst c ops) (refRun a t rops) (RunRel m a) := sorry

theorem setup_sender_run_refines {C P E1 E2 : Type}
    (inst : Real.hpke_rs_crypto.HpkeCrypto C P E1 E2)
    (self : Real.Hpke C P E1 E2) (hm : self.mode = .Base) (hkem : self.kem_id = .DhKem25519)
    (hkdf : self.kdf_id = .HkdfSha256) (m : Shared.Aead) (hma : realAead self.aead_id = .seal m)
    (D : AeadDomain) (hP : ProviderSpec inst self.aead_id m D)
    (rand : List U8) (hR : RngYields inst self.prng rand)
    (a : Ref.hpke_aead.AEAD) (ha : AeadRel a self.aead_id)
    (pkR : Real.HpkePublicKey) (info : Slice U8) (rpkR rinfo rrand : Ref.hacspec_lib.Seq U8)
    (h1 : rpkR.b.val = pkR.value.val) (h2 : rinfo.b.val = info.val) (h3 : rrand.b.val = rand)
    (hpkR : pkR.value.val.length = 32)
    (hinfo : 200 + info.val.length ≤ Usize.max) (hinfo' : info.val.length ≤ maxInfoLen) :
    rel (Real.Hpke.setup_sender inst self pkR info none none none)
      (Ref.SetupBaseS (.mode_base, .DHKEM_X25519_HKDF_SHA256, .HKDF_SHA256, a) rpkR rinfo rrand)
      (fun r s => ((∃ e, r.1 = .Err e) ∧ ∃ e, s = .Err e) ∨
        ∃ enc c renc t, r.1 = .Ok (enc, c) ∧ s = .Ok (renc, t) ∧ enc.val = renc.b.val ∧
          RunsAgree inst m a D c t) := sorry

theorem setup_receiver_run_refines {C P E1 E2 : Type}
    (inst : Real.hpke_rs_crypto.HpkeCrypto C P E1 E2)
    (self : Real.Hpke C P E1 E2) (hm : self.mode = .Base) (hkem : self.kem_id = .DhKem25519)
    (hkdf : self.kdf_id = .HkdfSha256) (m : Shared.Aead) (hma : realAead self.aead_id = .seal m)
    (D : AeadDomain) (hP : ProviderSpec inst self.aead_id m D)
    (a : Ref.hpke_aead.AEAD) (ha : AeadRel a self.aead_id)
    (enc : Slice U8) (skR : Real.HpkePrivateKey) (info : Slice U8)
    (renc rskR rinfo : Ref.hacspec_lib.Seq U8)
    (h1 : renc.b.val = enc.val) (h2 : rskR.b.val = skR.value.val) (h3 : rinfo.b.val = info.val)
    (henc : enc.val.length = 32) (hsk : skR.value.val.length = 32)
    (hinfo : 200 + info.val.length ≤ Usize.max) (hinfo' : info.val.length ≤ maxInfoLen) :
    rel (Real.Hpke.setup_receiver inst self enc skR info none none none)
      (Ref.SetupBaseR (.mode_base, .DHKEM_X25519_HKDF_SHA256, .HKDF_SHA256, a) renc rskR rinfo)
      (fun r s => ((∃ e, r = .Err e) ∧ ∃ e, s = .Err e) ∨
        ∃ c t, r = .Ok c ∧ s = .Ok t ∧ RunsAgree inst m a D c t) := sorry

theorem ref_context_export_spec (a : Ref.hpke_aead.AEAD)
    (t : Ref.hacspec_lib.Seq U8 × Ref.hacspec_lib.Seq U8 × U64 × Ref.hacspec_lib.Seq U8)
    (expCtx : Ref.hacspec_lib.Seq U8) (L : Usize)
    (hctx : 22 + expCtx.b.val.length ≤ Usize.max) :
    Ref.Context_Export (.mode_base, .DHKEM_X25519_HKDF_SHA256, .HKDF_SHA256, a) t expCtx L ⦃ s =>
      Agrees s (ctxExport ⟨.x25519, refAead a⟩ (refCtx t) expCtx.b.val L.val)
        (fun q v => q.b.val = v) ⦄ := sorry

theorem real_context_export_spec {C P E1 E2 : Type}
    (inst : Real.hpke_rs_crypto.HpkeCrypto C P E1 E2) (c : Real.Context C P E1 E2)
    (hkem : c.hpke.kem_id = .DhKem25519) (hkdf : c.hpke.kdf_id = .HkdfSha256)
    (hE : ExpandIsSharedOn inst .HkdfSha256 exportExpandDom)
    (hexp : c.exporter_secret.val.length = 32)
    (expCtx : Slice U8) (L : Usize)
    (hctx : expCtx.val.length ≤ 2 ^ 61 - 120) (hctx' : 22 + expCtx.val.length ≤ Usize.max) :
    Real.Context.export inst c expCtx L ⦃ r =>
      Agrees r (ctxExport ⟨.x25519, realAead c.hpke.aead_id⟩ (realCtx c) expCtx.val L.val)
        (fun v p => v.val = p) ⦄ := sorry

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
      ExportRel := sorry

theorem ref_send_export_spec (a : Ref.hpke_aead.AEAD)
    (rpkR rinfo rexpCtx rrand : Ref.hacspec_lib.Seq U8) (L : Usize)
    (hpk : rpkR.b.val.length = 32) (hrand : 19 + rrand.b.val.length ≤ Usize.max)
    (hinfo : 200 + rinfo.b.val.length ≤ Usize.max)
    (hctx : 22 + rexpCtx.b.val.length ≤ Usize.max) :
    Ref.SendExport (.mode_base, .DHKEM_X25519_HKDF_SHA256, .HKDF_SHA256, a) rpkR rinfo rexpCtx L
        none none none rrand ⦃ s =>
      Agrees s (sendExportBase (refAead a) ⟨rpkR.b.val, hpk⟩ rinfo.b.val rexpCtx.b.val L.val
        rrand.b.val) (fun q v => q.1.b.val = v.1.val ∧ q.2.b.val = v.2) ⦄ := sorry

theorem ref_receive_export_spec (a : Ref.hpke_aead.AEAD)
    (renc rct rskR rinfo rexpCtx : Ref.hacspec_lib.Seq U8) (L : Usize)
    (henc : renc.b.val.length = 32) (hsk : rskR.b.val.length = 32)
    (hinfo : 200 + rinfo.b.val.length ≤ Usize.max)
    (hctx : 22 + rexpCtx.b.val.length ≤ Usize.max) :
    Ref.ReceiveExport (.mode_base, .DHKEM_X25519_HKDF_SHA256, .HKDF_SHA256, a) (renc, rct) rskR
        rinfo rexpCtx L none none none ⦃ s =>
      Agrees s (receiveExportBase (refAead a) ⟨renc.b.val, henc⟩ ⟨rskR.b.val, hsk⟩ rinfo.b.val
        rexpCtx.b.val L.val) (fun q v => q.b.val = v) ⦄ := sorry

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
        L.val rand) (fun a v => a.1.val = v.1.val ∧ a.2.val = v.2) ⦄ := sorry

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
        info.val expCtx.val L.val) (fun v p => v.val = p) ⦄ := sorry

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
      (fun r s => SendExportRel r.1 s) := sorry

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
      ExportRel := sorry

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

theorem exportSpec (rand : List U8) : ExportSpec (instR rand) := sorry

end Sim.Witness

namespace Sim.RefPure
open Shared

theorem computeNonce_inj (x y : Ctx) (hb : x.baseNonce = y.baseNonce)
    (hlen : 8 ≤ x.baseNonce.length) (hx : x.seq < 2 ^ 64) (hy : y.seq < 2 ^ 64)
    (h : computeNonce x = computeNonce y) : x.seq = y.seq := sorry

theorem ctxStep_at_limit {m : Aead} {x : Ctx} (op : Op) (h : x.seq = 2 ^ 64 - 1) :
    ctxStep m x op = (none, x) := sorry

theorem ctxRun_limit {m : Aead} {x : Ctx} (ops : List Op)
    (h : Suite.maxSeq ⟨.x25519, .seal m⟩ ≤ x.seq) :
    ctxRun m x ops = (ops.map fun _ => none, x) := sorry

end Sim.RefPure
