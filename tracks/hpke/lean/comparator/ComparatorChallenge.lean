/-
Challenge for `lake comparator`: the trusted statements of the published track C
theorems, proved with `sorry`: the relational theorems, the two halves of the key schedule
and the witness theorems. The module imports no module that proves one of them.
`lake comparator` checks that the solution proves the same statements, about the same
definitions, with the permitted axioms of `comparator.json` only. If you change one of
these statements in `Sim/`, change it here too.
-/
module
public import Sim.Rel
public import Sim.KdfDefs
public import Sim.KeyScheduleDefs
public import Sim.KeyScheduleSpecDefs
public import Sim.WitnessDefs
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

end Sim

namespace Sim.Witness
open Real.hpke_rs_crypto

theorem providerSpec (rand : List U8) (D : AeadDomain) :
    ProviderSpec (instR rand) .Aes128Gcm .aes128gcm D := sorry

theorem rngYields (rand : List U8) (h : rand.length = 32) : RngYields (instR rand) () rand := sorry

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

end Sim.Witness
