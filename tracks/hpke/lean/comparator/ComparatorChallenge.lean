/-
Challenge for `lake comparator`: the trusted statements of the five published track C
theorems, proved with `sorry`. The module imports no module that proves one of them.
`lake comparator` checks that the solution proves the same statements, about the same
definitions, with the permitted axioms of `comparator.json` only. If you change one of
these statements in `Sim/`, change it here too.
-/
module
public import Sim.Rel
public import Sim.KdfDefs
public import Sim.KeyScheduleDefs
@[expose] public section
open Aeneas Aeneas.Std Result WP

namespace Sim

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
