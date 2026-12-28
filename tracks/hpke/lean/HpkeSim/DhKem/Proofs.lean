/-
Copyright (c) 2026 Beneficial AI Foundation. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Beneficial AI Foundation
-/

module

public import HpkeSim.KeySchedule.Proofs
public import HpkeSim.DhKem.Defs
import all Aeneas.Std.String

/-!
# DHKEM: proofs

DHKEM(X25519, HKDF-SHA256) of hpke-spec and of hpke-rs against the models
`Sim.RefPure.encap` and `Sim.RefPure.decap`. `ref_encap_spec`, `ref_decap_spec`,
`real_encap_spec` and `real_decap_spec` relate each program to the model. `encap_refines` and
`decap_refines` combine them with `rel_of_specs`.
-/

@[expose] public section
open Aeneas Aeneas.Std Result WP
set_option linter.unusedSimpArgs false

namespace Sim
open Sim.RefPure

/-! ### Labels -/

def lDkpPrk : List U8 := [100#u8, 107#u8, 112#u8, 95#u8, 112#u8, 114#u8, 107#u8]
def lSk : List U8 := [115#u8, 107#u8]
def lEaePrk : List U8 := [101#u8, 97#u8, 101#u8, 95#u8, 112#u8, 114#u8, 107#u8]
def lSharedSecret : List U8 :=
  [115#u8, 104#u8, 97#u8, 114#u8, 101#u8, 100#u8, 95#u8, 115#u8, 101#u8, 99#u8, 114#u8, 101#u8, 116#u8]

/-- The byte list `lDkpPrk` is the ASCII encoding of the RFC 9180 label "dkp_prk". -/
theorem lDkpPrk_eq : lDkpPrk = ascii "dkp_prk" := by rw [ascii_dkpPrk]; rfl
/-- The byte list `lSk` is the ASCII encoding of the RFC 9180 label "sk". -/
theorem lSk_eq : lSk = ascii "sk" := by rw [ascii_sk]; rfl
/-- The byte list `lEaePrk` is the ASCII encoding of the RFC 9180 label "eae_prk". -/
theorem lEaePrk_eq : lEaePrk = ascii "eae_prk" := by rw [ascii_eaePrk]; rfl
/-- The byte list `lSharedSecret` is the ASCII encoding of the RFC 9180 label
"shared_secret". -/
theorem lSharedSecret_eq : lSharedSecret = ascii "shared_secret" := by rw [ascii_sharedSecret]; rfl

/-- The bytes of the Aeneas string literal `toStr "dkp_prk"` are `lDkpPrk`. -/
theorem str_dkp_prk : (toStr "dkp_prk").val = lDkpPrk := by decide +kernel
/-- The bytes of the Aeneas string literal `toStr "sk"` are `lSk`. -/
theorem str_sk : (toStr "sk").val = lSk := by decide +kernel
/-- The bytes of the Aeneas string literal `toStr "eae_prk"` are `lEaePrk`. -/
theorem str_eae_prk : (toStr "eae_prk").val = lEaePrk := by decide +kernel
/-- The bytes of the Aeneas string literal `toStr "shared_secret"` are `lSharedSecret`. -/
theorem str_shared_secret : (toStr "shared_secret").val = lSharedSecret := by decide +kernel

/-- The reference `dkp_prk_label` succeeds and returns a sequence with the bytes `lDkpPrk`. -/
theorem ref_dkp_prk_label : Ref.hpke_kem.dkp_prk_label ⦃ s => s.b.val = lDkpPrk ⦄ := ref_lit _ _ _
/-- The reference `sk_label` succeeds and returns a sequence with the bytes `lSk`. -/
theorem ref_sk_label : Ref.hpke_kem.sk_label ⦃ s => s.b.val = lSk ⦄ := ref_lit _ _ _
/-- The reference `eae_prk_label` succeeds and returns a sequence with the bytes `lEaePrk`. -/
theorem ref_eae_prk_label : Ref.hpke_kem.eae_prk_label ⦃ s => s.b.val = lEaePrk ⦄ := ref_lit _ _ _
/-- The reference `shared_secret_label` succeeds and returns a sequence with the bytes
`lSharedSecret`. -/
theorem ref_shared_secret_label :
    Ref.hpke_kem.shared_secret_label ⦃ s => s.b.val = lSharedSecret ⦄ := ref_lit _ _ _

/-! ### Reference-side closed forms -/

/-- The reference `empty` of the KEM succeeds and returns the empty byte sequence. -/
theorem ref_kem_empty : Ref.hpke_kem.empty ⦃ s => s.b.val = [] ⦄ := by
  unfold Ref.hpke_kem.empty Ref.hacspec_lib.Seq.new
  simp only [bind_ok]
  apply spec_bind (alloc.vec.from_elem_spec _ _ _ (cloneU8_ok _))
  intro v hv
  simp [hv.1]

/-- For a byte sequence `s`, the reference `Seq::clone` succeeds and returns a sequence with the
bytes of `s`. -/
theorem ref_seq_clone (s : Ref.hacspec_lib.Seq U8) :
    Ref.hacspec_lib.Seq.Insts.CoreCloneClone.clone core.clone.CloneU8 s ⦃ r => r.b.val = s.b.val ⦄ := by
  unfold Ref.hacspec_lib.Seq.Insts.CoreCloneClone.clone
  apply spec_bind (vec_clone_u8 _); intro v hv; subst hv; simp

/-- For DHKEM(X25519, HKDF-SHA256), the reference `suite_id` succeeds and returns
`kemSuiteId = "KEM" ‖ I2OSP(0x0020, 2)`. -/
theorem ref_kem_suite_id :
    Ref.hpke_kem.suite_id .DHKEM_X25519_HKDF_SHA256 ⦃ s => s.b.val = kemSuiteId ⦄ := by
  simp only [Ref.hpke_kem.suite_id]
  apply ref_lit_bind; intro s1 hs1
  simp only [Ref.hpke_kem.kem_value, Ref.hacspec_lib.U16, bind_ok]
  apply spec_bind (ref_be16 _); intro s2 hs2
  apply spec_mono (ref_concat _ _ (by simp [hs1, hs2]; scalar_tac))
  intro r hr
  rw [← be16] at hs2
  have h32 : be16 32#u16 = [0#u8, 32#u8] := by rw [be16_eq_i2osp]; decide
  rw [hr, hs1, hs2, h32, kemSuiteId_eq]; rfl

/-- Let `iter` be a range with `iter.end = len(x)` and `iter.start ≤ iter.end`. Start the
reference `all_zero` loop on `iter` with the flag `zero`. Then it succeeds. It returns `true`
exactly when `zero` is `true` and every byte of `x` from the index `iter.start` on is zero. -/
theorem ref_all_zero_loop (x : Ref.hacspec_lib.Seq U8) (iter : core.ops.range.Range Usize)
    (zero : Bool) (hend : iter.end.val = x.b.val.length) (hs : iter.start.val ≤ iter.end.val) :
    Ref.hpke_kem.all_zero_loop iter x zero ⦃ b =>
      b = (zero && (x.b.val.drop iter.start.val).all (· == 0#u8)) ⦄ := by
  unfold Ref.hpke_kem.all_zero_loop
  apply loop.spec_decr_nat (fun p => p.1.end.val - p.1.start.val)
    (fun p => p.1.end = iter.end ∧ p.1.start.val ≤ p.1.end.val ∧
      (p.2 && (x.b.val.drop p.1.start.val).all (· == 0#u8)) =
        (zero && (x.b.val.drop iter.start.val).all (· == 0#u8)))
  · rintro ⟨it, z⟩ ⟨he, hle, hinv⟩
    simp only at he hle hinv ⊢
    unfold Ref.hpke_kem.all_zero_loop.body
    by_cases hlt : it.start.val < it.end.val
    · apply spec_bind (core.iter.range.IteratorRange.next_Usize_some_spec it hlt)
      rintro ⟨o, it'⟩ ⟨ho, hs', he'⟩
      subst ho
      simp only [Ref.hacspec_lib.Seq.Insts.CoreOpsIndexIndexUsizeT.index,
        Ref.hacspec_lib.U8, Ref.U8.Insts.Hacspec_libEqual.equal]
      have hi : it.start.val < x.b.length := by
        have := hend; rw [← he] at this; simp only [alloc.vec.Vec.length]; omega
      apply spec_bind (alloc.vec.Vec.index_usize_spec x.b it.start hi); intro b hb
      simp only [bind_ok]
      have hdrop : x.b.val.drop it.start.val = b :: x.b.val.drop it'.start.val := by
        rw [hs', hb]
        exact List.drop_eq_getElem_cons _
      rw [hdrop] at hinv
      have he'' : it'.end.val = it.end.val := by rw [he']
      by_cases hb0 : b = 0#u8 <;> simp only [hb0, decide_true, decide_false, bind_ok, ite_true,
        ite_false, Bool.false_eq_true, spec_ok] <;> refine ⟨⟨by rw [he', he], by omega, ?_⟩, by omega⟩
      · rw [← hinv]; simp [hb0]
      · rw [← hinv]; simp [hb0]
    · apply spec_bind (core.iter.range.IteratorRange.next_Usize_none_spec it (by omega))
      rintro ⟨o, it'⟩ ⟨ho, hit⟩
      subst ho hit
      change spec (ok (ControlFlow.done z)) _
      rw [spec_ok]
      rw [← hinv]
      have : x.b.val.drop it'.start.val = [] := by
        rw [List.drop_eq_nil_iff]; rw [he, hend] at hle; rw [he] at hlt; omega
      simp [this]
  · exact ⟨rfl, hs, rfl⟩

/-- For a 32-byte list `l`, the test that every byte of `l` is zero equals `Shared.allZero l`. -/
theorem all_beq_zero (l : Shared.B32) :
    l.val.all (· == 0#u8) = Shared.allZero l := by
  obtain ⟨l, hl⟩ := l
  simp only [Shared.allZero]
  by_cases h : l = List.replicate 32 0#u8
  · subst h; simp
  · simp only [h, decide_false]
    rw [Bool.eq_false_iff]
    intro ha
    apply h
    rw [List.eq_replicate_iff]
    simp only [List.all_eq_true, beq_iff_eq] at ha
    exact ⟨hl, ha⟩

/-- For a 32-byte sequence `x`, the reference `all_zero x` succeeds and returns
`Shared.allZero x`. This is `true` exactly when every byte of `x` is zero. -/
theorem ref_all_zero (x : Ref.hacspec_lib.Seq U8) (hx : x.b.val.length = 32) :
    Ref.hpke_kem.all_zero x ⦃ b => b = Shared.allZero ⟨x.b.val, hx⟩ ⦄ := by
  unfold Ref.hpke_kem.all_zero
  simp only [Ref.hacspec_lib.Seq.len, bind_ok]
  apply spec_mono (ref_all_zero_loop x _ true (by simp [alloc.vec.Vec.len, alloc.vec.Vec.length])
    (by simp))
  intro b hb
  rw [hb, ← all_beq_zero]
  simp

/-- If the byte sequence `s` has `n` bytes, then the reference `Seq::len s` succeeds and
returns `n`. -/
theorem ref_seq_len (s : Ref.hacspec_lib.Seq U8) (n : Nat) (h : s.b.val.length = n) :
    Ref.hacspec_lib.Seq.len core.clone.CloneU8 s ⦃ i => i.val = n ⦄ := by
  simp [Ref.hacspec_lib.Seq.len, alloc.vec.Vec.len, h]

/-- For a 32-byte `sk` and a 32-byte `pk`, the reference `DH` of DHKEM(X25519, HKDF-SHA256)
succeeds. If `dh sk pk` has a value, it returns `Ok` with the bytes of `dh sk pk`. If
`dh sk pk` is `none`, it returns an error. This happens on the all-zero X25519 output. -/
theorem ref_dh (sk pk : Ref.hacspec_lib.Seq U8) (hs : sk.b.val.length = 32)
    (hp : pk.b.val.length = 32) :
    Ref.hpke_kem.DH .DHKEM_X25519_HKDF_SHA256 sk pk ⦃ r =>
      Agrees r (dh ⟨sk.b.val, hs⟩ ⟨pk.b.val, hp⟩) (fun q v => q.b.val = v.val) ⦄ := by
  unfold Ref.hpke_kem.DH
  apply spec_bind (ref_seq_len sk 32 hs); intro i hi
  simp only [Ref.hpke_kem.Nsk, bind_ok]
  have hne : (i != 32#usize) = false := by
    simp only [bne_eq_false_iff_eq]; scalar_tac
  simp only [hne, Bool.false_eq_true, ite_false, Ref.hpke_kem.is_x_curve, bind_ok, ite_true]
  apply spec_bind (ref_seq_len pk 32 hp); intro i2 hi2
  have hne2 : (i2 != 32#usize) = false := by
    simp only [bne_eq_false_iff_eq]; scalar_tac
  simp only [Ref.hpke_kem.Npk, bind_ok, hne2, Bool.false_eq_true, ite_false,
    Ref.hpke_kem.kem_to_named_group, hacspec_cryptolib.ecdh, hs, hp, and_self, _root_.dite_true]
  simp only [Std.bind_assoc]
  apply spec_bind (ref_all_zero _ (by
    simp only [Ref.seqOfB32, alloc.vec.Vec.from_val]; exact (Shared.x25519 _ _).property))
  intro b hb
  subst hb
  simp only [dh]
  generalize Shared.x25519 ⟨sk.b.val, hs⟩ ⟨pk.b.val, hp⟩ = z
  have hzz : ∀ h, (⟨(Ref.seqOfB32 z).b.val, h⟩ : Shared.B32) = z := fun h =>
    Subtype.ext (by simp [Ref.seqOfB32, alloc.vec.Vec.from_val])
  simp only [hzz]
  rcases hz0 : Shared.allZero z
  · simp [Ref.hpke_kem.shared_secret_from_dh, Agrees, Ref.seqOfB32, alloc.vec.Vec.from_val]
  · simp [Agrees]

/-- For a 32-byte `sk`, the reference `pk` of DHKEM(X25519, HKDF-SHA256) succeeds and returns
`Ok` with the bytes of `pk sk`. -/
theorem ref_pk (sk : Ref.hacspec_lib.Seq U8) (hs : sk.b.val.length = 32) :
    Ref.hpke_kem.pk .DHKEM_X25519_HKDF_SHA256 sk ⦃ r =>
      ∃ q, r = .Ok q ∧ q.b.val = (pk ⟨sk.b.val, hs⟩).val ⦄ := by
  simp [Ref.hpke_kem.pk, Ref.hpke_kem.kem_to_named_group, hacspec_cryptolib.secret_to_public, hs,
    Ref.seqOfB32, alloc.vec.Vec.from_val, pk]

/-- The KEM suite identifier `kemSuiteId = "KEM" ‖ I2OSP(0x0020, 2)` has 5 bytes. -/
theorem kemSuiteId_length : kemSuiteId.length = 5 := by rw [kemSuiteId_eq]; rfl

/-- The reference `ExtractAndExpand` of DHKEM(X25519, HKDF-SHA256) computes
`extractAndExpand`.

Premises:
* `sid = kemSuiteId`.
* `z` has 32 bytes.
* `40 + len(ctx) ≤ Usize.max`.

Conclusion: The reference `ExtractAndExpand` of DHKEM(X25519, HKDF-SHA256) succeeds and returns
`Ok` with the bytes of `extractAndExpand z ctx`. -/
theorem ref_extract_and_expand (sid z ctx : Ref.hacspec_lib.Seq U8) (hsid : sid.b.val = kemSuiteId)
    (hz : z.b.val.length = 32) (hctx : 40 + ctx.b.val.length ≤ Usize.max) :
    Ref.hpke_kem.ExtractAndExpand .DHKEM_X25519_HKDF_SHA256 sid z ctx ⦃ r =>
      ∃ q, r = .Ok q ∧ q.b.val = (extractAndExpand ⟨z.b.val, hz⟩ ctx.b.val).val ⦄ := by
  unfold Ref.hpke_kem.ExtractAndExpand
  simp only [Ref.hpke_kem.kdf_for_kem, bind_ok]
  apply spec_bind ref_kem_empty; intro e he
  apply spec_bind ref_eae_prk_label; intro l1 hl1
  apply spec_bind (ref_labeled_extract _ rfl sid e l1 z
    (by simp [hsid, hl1, hz, kemSuiteId_length, hpkeV1, lEaePrk]; scalar_tac))
  intro x1 hx1; subst hx1
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
  apply spec_bind ref_shared_secret_label; intro l2 hl2
  simp only [Ref.hpke_kem.Nsecret, bind_ok]
  apply spec_mono (ref_labeled_expand _ rfl sid _ l2 ctx 32#usize (by simp [nhRef])
    (by simp [hsid, hl2, kemSuiteId_length, hpkeV1, lSharedSecret]; omega))
  intro x2 hx2
  obtain ⟨v, hv, rfl⟩ := ref_expand_ok (L := 32) hx2 (by decide)
  refine ⟨_, rfl, ?_⟩
  rw [be16_cast _ (by simp)] at hv
  simp only [refHash, he, hsid, hl1, hl2, lSharedSecret_eq] at hv
  rw [← labeledExpand_of_expand (hL := by decide) hv]
  simp only [extractAndExpand, labeledExtract_eq, lEaePrk_eq]
  rfl

/-- The reference `Seq::new(0)` of bytes succeeds and returns the empty sequence. -/
theorem ref_seq_new0 :
    Ref.hacspec_lib.Seq.new core.clone.CloneU8 core.default.DefaultU8 0#usize ⦃ s => s.b.val = [] ⦄ :=
  ref_kem_empty

/-- For `ikm` with `19 + len(ikm) ≤ Usize.max`, the reference `DeriveKeyPair` of
DHKEM(X25519, HKDF-SHA256) succeeds and returns `Ok (sk, pk)` with the bytes of
`deriveKeyPair ikm = (sk, pk)`. -/
theorem ref_derive_key_pair (ikm : Ref.hacspec_lib.Seq U8) (h : 19 + ikm.b.val.length ≤ Usize.max) :
    Ref.hpke_kem.DeriveKeyPair .DHKEM_X25519_HKDF_SHA256 ikm ⦃ r =>
      ∃ p, r = .Ok p ∧ p.1.b.val = (deriveKeyPair ikm.b.val).1.val ∧
        p.2.b.val = (deriveKeyPair ikm.b.val).2.val ⦄ := by
  unfold Ref.hpke_kem.DeriveKeyPair
  apply spec_bind ref_kem_suite_id; intro sid hsid
  simp only [Ref.hpke_kem.kdf_for_kem, bind_ok]
  apply spec_bind ref_kem_empty; intro e he
  apply spec_bind ref_dkp_prk_label; intro l1 hl1
  apply spec_bind (ref_labeled_extract _ rfl sid e l1 ikm
    (by simp [hsid, hl1, kemSuiteId_length, hpkeV1, lDkpPrk]; omega))
  intro x1 hx1; subst hx1
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, Ref.hpke_kem.kem_to_named_group]
  apply spec_bind ref_seq_new0; intro sk0 _
  simp only [Ref.hpke_kem.KEM.Insts.CoreCmpPartialEqKEM.eq, decide_true, bind_ok, ite_true]
  apply spec_bind ref_sk_label; intro l2 hl2
  apply spec_bind (ref_labeled_expand _ rfl sid _ l2 e 32#usize (by simp [nhRef])
    (by simp [hsid, hl2, he, kemSuiteId_length, hpkeV1, lSk]; scalar_tac))
  intro x2 hx2
  obtain ⟨v, hv, rfl⟩ := ref_expand_ok (L := 32) hx2 (by decide)
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
  have hsk : v.val = (deriveKeyPair ikm.b.val).1.val := by
    rw [be16_cast _ (by simp)] at hv
    simp only [refHash, he, hsid, hl1, hl2, lSk_eq] at hv
    rw [← labeledExpand_of_expand (hL := by decide) hv]
    simp only [deriveKeyPair, labeledExtract_eq, lDkpPrk_eq]
    rfl
  have hvl : v.val.length = 32 := by rw [hsk]; exact (deriveKeyPair ikm.b.val).1.property
  apply spec_bind (ref_seq_len ⟨v⟩ 32 hvl); intro i hi
  have hi0 : ¬ (i = 0#usize) := by intro h0; rw [h0] at hi; simp at hi
  simp only [hi0, ite_false, hacspec_cryptolib.secret_to_public, hvl, _root_.dite_true, bind_ok,
    Ref.hacspec_lib.Seq.from_seq]
  simp only [Std.bind_assoc]
  apply spec_bind (ref_seq_clone _); intro q hq
  simp only [bind_ok]
  change spec (ok (core.result.Result.Ok (({ b := v } : Ref.hacspec_lib.Seq U8), q))) _
  rw [spec_ok]
  refine ⟨_, rfl, hsk, ?_⟩
  rw [hq]
  simp only [Ref.seqOfB32, alloc.vec.Vec.from_val, deriveKeyPair, pk]
  congr 2
  exact Subtype.ext hsk

/-! ### Reference side: Encap and Decap -/

/-- The reference `Encap` of DHKEM(X25519, HKDF-SHA256) computes `encap`.

Premises:
* `rpkR` has 32 bytes.
* `19 + len(rrand) ≤ Usize.max`.

Conclusion: The reference `Encap` of DHKEM(X25519, HKDF-SHA256), with `rrand` as the input keying
material of `DeriveKeyPair`, succeeds. It returns `Ok (shared_secret, enc)` with the bytes of
`encap rpkR rrand` when `encap` has a value, and an error when it is `none`.

The bound on `rrand` keeps the concatenation in `LabeledExtract` within `Usize.max` bytes. -/
theorem ref_encap_spec (rpkR rrand : Ref.hacspec_lib.Seq U8) (hpk : rpkR.b.val.length = 32)
    (hrand : 19 + rrand.b.val.length ≤ Usize.max) :
    Ref.hpke_kem.Encap .DHKEM_X25519_HKDF_SHA256 rpkR rrand ⦃ s =>
      Agrees s (encap ⟨rpkR.b.val, hpk⟩ rrand.b.val)
        (fun q v => q.1.b.val = v.1.val ∧ q.2.b.val = v.2.val) ⦄ := by
  unfold Ref.hpke_kem.Encap Ref.hpke_kem.GenerateKeyPair
  apply spec_bind (ref_derive_key_pair rrand hrand); rintro r ⟨⟨skE, pkE⟩, rfl, h1, h2⟩
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
  have hskl : skE.b.val.length = 32 := by rw [h1]; exact (deriveKeyPair _).1.property
  apply spec_bind (ref_dh skE rpkR hskl hpk); intro r1 hr1
  have hdk : (⟨skE.b.val, hskl⟩ : Shared.B32) = (deriveKeyPair rrand.b.val).1 := Subtype.ext h1
  rw [hdk] at hr1
  simp only [encap]
  rcases hz : dh (deriveKeyPair rrand.b.val).1 ⟨rpkR.b.val, hpk⟩ with _ | z
  · rw [hz] at hr1; obtain ⟨e, rfl⟩ := hr1
    simp [core.result.Result.Insts.CoreOpsTry.branch, Agrees,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
  · rw [hz] at hr1; obtain ⟨q, rfl, hq⟩ := hr1
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok,
      Ref.hpke_kem.SerializePublicKey]
    apply spec_bind (ref_seq_clone pkE); intro enc henc
    apply spec_bind (ref_seq_clone rpkR); intro pkRm hpkRm
    have hpkl : pkE.b.val.length = 32 := by rw [h2]; exact (deriveKeyPair _).2.property
    apply spec_bind (ref_concat _ _ (by rw [henc, hpkRm, hpkl, hpk]; scalar_tac)); intro ctx hctx
    apply spec_bind ref_kem_suite_id; intro sid hsid
    have hql : q.b.val.length = 32 := by rw [hq]; exact z.property
    apply spec_bind (ref_extract_and_expand sid q ctx hsid hql
      (by rw [hctx, List.length_append, henc, hpkRm, hpkl, hpk]; scalar_tac))
    rintro r2 ⟨w, rfl, hw⟩
    simp only [bind_ok, spec_ok, Agrees, Option.some.injEq, exists_eq_left']
    refine ⟨_, rfl, ?_, ?_⟩
    · rw [hw, hctx, henc, hpkRm, h2, show (⟨q.b.val, hql⟩ : Shared.B32) = z from Subtype.ext hq]
    · rw [henc, h2]

/-- For a 32-byte `renc` and a 32-byte `rskR`, the reference `Decap` of
DHKEM(X25519, HKDF-SHA256) succeeds. It returns `Ok` with the bytes of `decap renc rskR` when
`decap` has a value, and an error when it is `none`. -/
theorem ref_decap_spec (renc rskR : Ref.hacspec_lib.Seq U8) (henc : renc.b.val.length = 32)
    (hsk : rskR.b.val.length = 32) :
    Ref.hpke_kem.Decap .DHKEM_X25519_HKDF_SHA256 renc rskR ⦃ s =>
      Agrees s (decap ⟨renc.b.val, henc⟩ ⟨rskR.b.val, hsk⟩) (fun q v => q.b.val = v.val) ⦄ := by
  unfold Ref.hpke_kem.Decap
  simp only [Ref.hpke_kem.DeserializePublicKey, Ref.hpke_kem.x_curve_from_bytes, Std.bind_assoc]
  apply spec_bind (ref_seq_len renc 32 henc); intro i hi
  have hi' : i = 32#usize := by scalar_tac
  simp only [hi', Ref.hpke_kem.Npk, bind_ok, ite_true, Std.bind_assoc]
  apply spec_bind (ref_seq_clone renc); intro pkE hpkE
  simp only [bind_ok, core.result.Result.Insts.CoreOpsTry.branch]
  have hpkl : pkE.b.val.length = 32 := by rw [hpkE, henc]
  apply spec_bind (ref_dh rskR pkE hsk hpkl); intro r1 hr1
  have hpe : (⟨pkE.b.val, hpkl⟩ : Shared.B32) = ⟨renc.b.val, henc⟩ := Subtype.ext hpkE
  rw [hpe] at hr1
  simp only [decap]
  rcases hz : dh ⟨rskR.b.val, hsk⟩ ⟨renc.b.val, henc⟩ with _ | z
  · rw [hz] at hr1; obtain ⟨e, rfl⟩ := hr1
    simp [core.result.Result.Insts.CoreOpsTry.branch, Agrees,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
  · rw [hz] at hr1; obtain ⟨q, rfl, hq⟩ := hr1
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
    apply spec_bind (ref_pk rskR hsk); rintro r2 ⟨pkR, rfl, hpkR⟩
    simp only [bind_ok, Ref.hpke_kem.SerializePublicKey]
    apply spec_bind (ref_seq_clone pkR); intro pkRm hpkRm
    have hpkRl : pkR.b.val.length = 32 := by rw [hpkR]; exact (pk _).property
    apply spec_bind (ref_concat _ _ (by rw [hpkRm, hpkRl, henc]; scalar_tac)); intro ctx hctx
    apply spec_bind ref_kem_suite_id; intro sid hsid
    have hql : q.b.val.length = 32 := by rw [hq]; exact z.property
    apply spec_mono (ref_extract_and_expand sid q ctx hsid hql
      (by rw [hctx, List.length_append, hpkRm, hpkRl, henc]; scalar_tac))
    rintro r3 ⟨w, rfl, hw⟩
    simp only [Agrees, Option.bind_eq_bind, Option.bind_some, Option.pure_def]
    refine ⟨_, rfl, ?_⟩
    rw [hw, hctx, hpkRm, hpkR, show (⟨q.b.val, hql⟩ : Shared.B32) = z from Subtype.ext hq]

/-! ### Real-side closed forms -/

/-- For `DhKem25519`, the real `kem::ciphersuite` succeeds and returns
`kemSuiteId = "KEM" ‖ I2OSP(0x0020, 2)`. -/
theorem real_kem_ciphersuite :
    Real.kem.ciphersuite .DhKem25519 ⦃ v => v.val = kemSuiteId ⦄ := by
  unfold Real.kem.ciphersuite
  have h1 := core.num.U16.to_be_bytes.step_spec
    (UScalar.cast .U16 (read_discriminant Real.hpke_rs_crypto.types.KemAlgorithm.DhKem25519))
  simp only [lift, spec_ok] at h1
  simp only [lift, bind_ok]
  apply spec_mono (real_concat _ (by simp [Array.to_slice, h1]; scalar_tac))
  intro v hv
  rw [hv]
  have h32 : UScalar.cast .U16 (read_discriminant Real.hpke_rs_crypto.types.KemAlgorithm.DhKem25519)
      = 32#u16 := rfl
  have hb : be16 32#u16 = [0#u8, 32#u8] := by rw [be16_eq_i2osp]; decide
  simp only [h32] at h1 ⊢
  simp [Array.to_slice, h1, kemSuiteId_eq]
  simpa [be16] using hb

/-- The real conversion of the KEM `DhKem25519` into a KDF returns `HkdfSha256`. -/
theorem kdf_of_x25519 :
    core.convert.IntoFrom.into
      Real.hpke_rs_crypto.types.KdfAlgorithm.Insts.CoreConvertFromKemAlgorithm .DhKem25519 =
    ok .HkdfSha256 := rfl

/-- The real `extract_and_expand` of hpke-rs for `DhKem25519` computes `extractAndExpand`.

Premises:
* Provider: The provider computes HKDF-SHA256 Extract and Expand with the shared model on
  `baseExtractDom` and `baseExpandDom` (`ExtractIsSharedOn`, `ExpandIsSharedOn`).
* Inputs: `sid = kemSuiteId`, `z` has 32 bytes and `len(ctx) ≤ 64`.

Conclusion: The real `extract_and_expand` for `DhKem25519` succeeds and returns `Ok` with the
bytes of `extractAndExpand z ctx`. -/
theorem real_extract_and_expand {C P E1 E2 : Type}
    (inst : Real.hpke_rs_crypto.HpkeCrypto C P E1 E2)
    (hX : ExtractIsSharedOn inst .HkdfSha256 baseExtractDom)
    (hE : ExpandIsSharedOn inst .HkdfSha256 baseExpandDom)
    (z : alloc.vec.Vec U8) (ctx sid : Slice U8) (hsid : sid.val = kemSuiteId)
    (hz : z.val.length = 32) (hctx : ctx.val.length ≤ 64) :
    Real.dh_kem.extract_and_expand inst .DhKem25519 z ctx sid ⦃ r =>
      ∃ v, r = .Ok v ∧ v.val = (extractAndExpand ⟨z.val, hz⟩ ctx.val).val ⦄ := by
  unfold Real.dh_kem.extract_and_expand
  simp only [kdf_of_x25519, lift, bind_ok]
  apply spec_bind (real_labeled_extract inst _ hX _ sid _ (alloc.vec.Vec.deref z)
    (by simp [hsid, str_eae_prk, hz, kemSuiteId_length, hpkeV1, lEaePrk]; scalar_tac)
    (by simp [hsid, str_eae_prk, hz, kemSuiteId_length, hpkeV1, lEaePrk, baseExtractDom]))
  intro r1 hr1; subst hr1
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok,
    Real.hpke_rs_crypto.types.KemAlgorithm.shared_secret_len]
  apply spec_mono (real_labeled_expand inst _ hE _ sid _ ctx 32#usize
    (by simp [Shared.extract_length, kdfHash]) (by simp)
    (by simp [hsid, str_shared_secret, kemSuiteId_length, hpkeV1, lSharedSecret]; scalar_tac)
    (by simp [hsid, str_shared_secret, kemSuiteId_length, hpkeV1, lSharedSecret, baseExpandDom];
        omega))
  intro r hr
  obtain ⟨v, hv, rfl⟩ := real_expand_ok (L := 32) hr (by decide)
  refine ⟨v, rfl, ?_⟩
  rw [be16_cast _ (by simp)] at hv
  simp only [kdfHash, hsid, str_eae_prk, str_shared_secret, lSharedSecret_eq, deref_val,
    empty_to_slice_val] at hv
  rw [← labeledExpand_of_expand (hL := by decide) hv]
  simp only [extractAndExpand, labeledExtract_eq, lEaePrk_eq]
  rfl

/-- The real `derive_key_pair` of hpke-rs for `DhKem25519` computes `deriveKeyPair`.

Premises:
* Provider: The provider computes HKDF-SHA256 Extract and Expand with the shared model on
  `baseExtractDom` and `baseExpandDom` (`ExtractIsSharedOn`, `ExpandIsSharedOn`), and
  `secret_to_public` with `Shared.x25519` (`PkIsShared`).
* Inputs: `sid = kemSuiteId` and `ikm` has 32 bytes.

Conclusion: The real `derive_key_pair` for `DhKem25519` succeeds and returns `Ok (pk, sk)`,
public key first, with the bytes of `deriveKeyPair ikm = (sk, pk)`. -/
theorem real_derive_key_pair {C P E1 E2 : Type}
    (inst : Real.hpke_rs_crypto.HpkeCrypto C P E1 E2)
    (hX : ExtractIsSharedOn inst .HkdfSha256 baseExtractDom)
    (hE : ExpandIsSharedOn inst .HkdfSha256 baseExpandDom) (hpk : PkIsShared inst)
    (sid ikm : Slice U8) (hsid : sid.val = kemSuiteId) (hikm : ikm.val.length = 32) :
    Real.dh_kem.derive_key_pair inst .DhKem25519 sid ikm ⦃ r =>
      ∃ pk sk, r = .Ok (pk, sk) ∧ sk.val = (deriveKeyPair ikm.val).1.val ∧
        pk.val = (deriveKeyPair ikm.val).2.val ⦄ := by
  unfold Real.dh_kem.derive_key_pair
  simp only [kdf_of_x25519, lift, bind_ok]
  apply spec_bind (real_labeled_extract inst _ hX _ sid _ ikm
    (by simp [hsid, str_dkp_prk, hikm, kemSuiteId_length, hpkeV1, lDkpPrk]; scalar_tac)
    (by simp [hsid, str_dkp_prk, hikm, kemSuiteId_length, hpkeV1, lDkpPrk, baseExtractDom]))
  intro r1 hr1; subst hr1
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok,
    Real.hpke_rs_crypto.types.KemAlgorithm.private_key_len]
  apply spec_bind (real_labeled_expand inst _ hE _ sid _ _ 32#usize
    (by simp [Shared.extract_length, kdfHash]) (by simp)
    (by simp [hsid, str_sk, kemSuiteId_length, hpkeV1, lSk]; scalar_tac)
    (by simp [hsid, str_sk, kemSuiteId_length, hpkeV1, lSk, baseExpandDom]))
  intro r hr
  obtain ⟨v, hv, rfl⟩ := real_expand_ok (L := 32) hr (by decide)
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
  have hsk : v.val = (deriveKeyPair ikm.val).1.val := by
    rw [be16_cast _ (by simp)] at hv
    simp only [kdfHash, hsid, str_dkp_prk, str_sk, lSk_eq, deref_val, empty_to_slice_val] at hv
    rw [← labeledExpand_of_expand (hL := by decide) hv]
    simp only [deriveKeyPair, labeledExtract_eq, lDkpPrk_eq]
    rfl
  have hvl : (alloc.vec.Vec.deref v).val.length = 32 := by
    rw [deref_val, hsk]; exact (deriveKeyPair _).1.property
  obtain ⟨w, hw, hwv⟩ := hpk _ hvl
  rw [hw]
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, spec_ok]
  refine ⟨w, v, rfl, hsk, ?_⟩
  rw [hwv]
  simp only [deriveKeyPair, pk]
  congr 2
  apply Subtype.ext
  show (alloc.vec.Vec.deref v).val = _
  rw [deref_val, hsk]; rfl

/-- For a byte slice `s`, the real `to_vec` succeeds and returns a vector with the bytes of `s`. -/
theorem real_to_vec (s : Slice U8) :
    alloc.slice.Slice.to_vec core.clone.CloneU8 s ⦃ v => v.val = s.val ⦄ := by
  apply spec_mono (alloc.slice.Slice.to_vec_spec _ _ (fun x _ => cloneU8_ok x))
  intro v hv; rw [hv]; rfl

/-- If the generator of `hpke` yields the 32 bytes `rand` (`RngYields`), then
`Hpke.random hpke 32` succeeds and returns `Ok` with the bytes `rand`. The returned `Hpke` value
has the mode and the algorithms of `hpke`. -/
theorem real_random {C P E1 E2 : Type} (inst : Real.hpke_rs_crypto.HpkeCrypto C P E1 E2)
    (hpke : Real.Hpke C P E1 E2) (rand : List U8) (hR : RngYields inst hpke.prng rand) :
    Real.Hpke.random inst hpke 32#usize ⦃ r =>
      ∃ v, r.1 = .Ok v ∧ v.val = rand ∧ r.2.mode = hpke.mode ∧ r.2.kem_id = hpke.kem_id ∧
        r.2.kdf_id = hpke.kdf_id ∧ r.2.aead_id = hpke.aead_id ⦄ := by
  unfold Real.Hpke.random
  apply spec_bind (alloc.vec.from_elem_spec _ _ _ (cloneU8_ok _)); rintro out ⟨hout, -⟩
  simp only [lift, bind_ok, alloc.vec.Vec.deref_mut]
  obtain ⟨p', s', hfill, hs'⟩ := hR.2 out.slice
    (by rw [show out.slice.val = out.val from rfl, hout]; rfl)
  change spec (Std.bind (inst.rand_coreCryptoRngInst.RngInst.TryRngSelfNeverInst.try_fill_bytes
    hpke.prng out.slice) _) _
  rw [hfill]
  simp [core.result.Result.map_err, core.result.Result.Insts.CoreOpsTry.branch]
  exact hs'

/-- The real `dh_kem::encaps` of hpke-rs for `DhKem25519` computes `encap`.

Premises:
* Provider: The provider computes HKDF-SHA256 Extract and Expand with the shared model on
  `baseExtractDom` and `baseExpandDom` (`ExtractIsSharedOn`, `ExpandIsSharedOn`), and `dh`
  and `secret_to_public` with `Shared.x25519` (`DhIsShared`, `PkIsShared`).
* Inputs: `pkR` and `ikm` have 32 bytes and `sid = kemSuiteId`.

Conclusion: The real `dh_kem::encaps` for `DhKem25519`, with `ikm` as the input keying material
of `derive_key_pair`, succeeds. It returns `Ok (shared_secret, enc)` with the bytes of
`encap pkR ikm` when `encap` has a value, and an error when it is `none`. -/
theorem real_dh_kem_encaps {C P E1 E2 : Type} (inst : Real.hpke_rs_crypto.HpkeCrypto C P E1 E2)
    (hX : ExtractIsSharedOn inst .HkdfSha256 baseExtractDom)
    (hE : ExpandIsSharedOn inst .HkdfSha256 baseExpandDom)
    (hdh : DhIsShared inst) (hpk : PkIsShared inst)
    (pkR sid ikm : Slice U8) (hpkR : pkR.val.length = 32) (hsid : sid.val = kemSuiteId)
    (hikm : ikm.val.length = 32) :
    Real.dh_kem.encaps inst .DhKem25519 pkR sid ikm ⦃ r =>
      Agrees r (encap ⟨pkR.val, hpkR⟩ ikm.val)
        (fun a v => a.1.val = v.1.val ∧ a.2.val = v.2.val) ⦄ := by
  unfold Real.dh_kem.encaps
  have hlen : Slice.len ikm = 32#usize := by scalar_tac
  simp only [Real.hpke_rs_crypto.types.KemAlgorithm.private_key_len, bind_ok, hlen, massert,
    ite_true]
  apply spec_bind (real_derive_key_pair inst hX hE hpk sid ikm hsid hikm)
  rintro r ⟨pkE, skE, rfl, h1, h2⟩
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
  have hskl : (alloc.vec.Vec.deref skE).val.length = 32 := by
    rw [deref_val, h1]; exact (deriveKeyPair _).1.property
  obtain ⟨r1, hr1, hm⟩ := hdh pkR (alloc.vec.Vec.deref skE) hpkR hskl
  change spec (Std.bind (inst.dh .DhKem25519 pkR (alloc.vec.Vec.deref skE)) _) _
  rw [hr1, bind_ok]
  have hdk : (⟨(alloc.vec.Vec.deref skE).val, hskl⟩ : Shared.B32) = (deriveKeyPair ikm.val).1 :=
    Subtype.ext (by show (alloc.vec.Vec.deref skE).val = _; rw [deref_val, h1])
  rw [hdk] at hm
  simp only [encap, dh]
  split at hm
  · rename_i hz
    obtain ⟨e, rfl⟩ := hm
    simp [hz, core.result.Result.Insts.CoreOpsTry.branch, Agrees,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
  · rename_i hz
    obtain ⟨z, rfl, hzv⟩ := hm
    simp only [hz, Bool.false_eq_true, ite_false, core.result.Result.Insts.CoreOpsTry.branch,
      bind_ok, Real.dh_kem.serialize]
    apply spec_bind (real_to_vec _); intro enc henc
    apply spec_bind (real_to_vec _); intro pkRm hpkRm
    have hpkl : pkE.val.length = 32 := by rw [h2]; exact (deriveKeyPair _).2.property
    simp only [lift, bind_ok]
    apply spec_bind (real_concat _ (by simp [Array.to_slice, henc, hpkRm, hpkl, hpkR]; scalar_tac))
    intro ctx hctx
    have hzl : z.val.length = 32 := by rw [hzv]; exact (Shared.x25519 _ _).property
    apply spec_bind (real_extract_and_expand inst hX hE z (alloc.vec.Vec.deref ctx) sid hsid hzl
      (by simp [hctx, Array.to_slice, henc, hpkRm, hpkl, hpkR]))
    rintro r2 ⟨w, rfl, hw⟩
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, spec_ok, Agrees,
      Option.bind_eq_bind, Option.bind_some, Option.pure_def, Option.some.injEq,
      exists_eq_left']
    refine ⟨_, rfl, ?_, ?_⟩
    · rw [hw, show (⟨z.val, hzl⟩ : Shared.B32) = Shared.x25519 (deriveKeyPair ikm.val).1 ⟨pkR.val, hpkR⟩
        from Subtype.ext hzv]
      simp [hctx, Array.to_slice, henc, hpkRm, h2]
    · rw [henc, deref_val, h2]

/-- The real `dh_kem::decaps` of hpke-rs for `DhKem25519` computes `decap`.

Premises:
* Provider: The provider computes HKDF-SHA256 Extract and Expand with the shared model on
  `baseExtractDom` and `baseExpandDom` (`ExtractIsSharedOn`, `ExpandIsSharedOn`), and `dh`
  and `secret_to_public` with `Shared.x25519` (`DhIsShared`, `PkIsShared`).
* Inputs: `enc` and `skR` have 32 bytes and `sid = kemSuiteId`.

Conclusion: The real `dh_kem::decaps` for `DhKem25519` succeeds. It returns `Ok` with the bytes
of `decap enc skR` when `decap` has a value, and an error when it is `none`. -/
theorem real_dh_kem_decaps {C P E1 E2 : Type} (inst : Real.hpke_rs_crypto.HpkeCrypto C P E1 E2)
    (hX : ExtractIsSharedOn inst .HkdfSha256 baseExtractDom)
    (hE : ExpandIsSharedOn inst .HkdfSha256 baseExpandDom)
    (hdh : DhIsShared inst) (hpk : PkIsShared inst)
    (enc skR sid : Slice U8) (henc : enc.val.length = 32) (hsk : skR.val.length = 32)
    (hsid : sid.val = kemSuiteId) :
    Real.dh_kem.decaps inst .DhKem25519 enc skR sid ⦃ r =>
      Agrees r (decap ⟨enc.val, henc⟩ ⟨skR.val, hsk⟩) (fun a v => a.val = v.val) ⦄ := by
  unfold Real.dh_kem.decaps
  simp only [Real.dh_kem.deserialize]
  apply spec_bind (real_to_vec _); intro pkE hpkE
  have hpkl : (alloc.vec.Vec.deref pkE).val.length = 32 := by rw [deref_val, hpkE, henc]
  obtain ⟨r1, hr1, hm⟩ := hdh (alloc.vec.Vec.deref pkE) skR hpkl hsk
  rw [hr1, bind_ok]
  have hpe : (⟨(alloc.vec.Vec.deref pkE).val, hpkl⟩ : Shared.B32) = ⟨enc.val, henc⟩ :=
    Subtype.ext (by show (alloc.vec.Vec.deref pkE).val = _; rw [deref_val, hpkE])
  rw [hpe] at hm
  simp only [decap, dh]
  split at hm
  · rename_i hz
    obtain ⟨e, rfl⟩ := hm
    simp [hz, core.result.Result.Insts.CoreOpsTry.branch, Agrees,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
  · rename_i hz
    obtain ⟨z, rfl, hzv⟩ := hm
    simp only [hz, Bool.false_eq_true, ite_false, core.result.Result.Insts.CoreOpsTry.branch,
      bind_ok]
    obtain ⟨w, hw, hwv⟩ := hpk skR hsk
    rw [hw]
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, Real.dh_kem.serialize]
    apply spec_bind (real_to_vec _); intro pkRm hpkRm
    have hpkRl : w.val.length = 32 := by rw [hwv]; exact (Shared.x25519 _ _).property
    simp only [lift, bind_ok]
    apply spec_bind (real_concat _ (by simp [Array.to_slice, hpkRm, hpkRl, henc]; scalar_tac))
    intro ctx hctx
    have hzl : z.val.length = 32 := by rw [hzv]; exact (Shared.x25519 _ _).property
    apply spec_mono (real_extract_and_expand inst hX hE z (alloc.vec.Vec.deref ctx) sid hsid hzl
      (by simp [hctx, Array.to_slice, hpkRm, hpkRl, henc]))
    rintro r2 ⟨v, rfl, hv⟩
    simp only [Agrees, Option.bind_eq_bind, Option.bind_some, Option.pure_def]
    refine ⟨_, rfl, ?_⟩
    rw [hv, show (⟨z.val, hzl⟩ : Shared.B32) = Shared.x25519 ⟨skR.val, hsk⟩ ⟨enc.val, henc⟩
      from Subtype.ext hzv]
    simp [hctx, Array.to_slice, hpkRm, hwv, pk]

/-! ### Real side: encaps and decaps -/

/-- The real `kem::encaps` of hpke-rs for `DhKem25519` computes `encap`.

Premises:
* Hpke: `hpke` uses the KEM `DhKem25519`. Its generator yields the 32 bytes `rand`
  (`RngYields`).
* Provider: The provider computes HKDF-SHA256 Extract and Expand with the shared model on
  `baseExtractDom` and `baseExpandDom` (`ExtractIsSharedOn`, `ExpandIsSharedOn`), and `dh`
  and `secret_to_public` with `Shared.x25519` (`DhIsShared`, `PkIsShared`).
* Inputs: `pkR` has 32 bytes.

Conclusion: The real `kem::encaps` succeeds. Its result is `Ok (shared_secret, enc)` with the
bytes of `encap pkR rand` when `encap` has a value, and an error when it is `none`. The returned
`Hpke` value has the mode and the algorithms of `hpke`. -/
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
      r.2.aead_id = hpke.aead_id ⦄ := by
  unfold Real.kem.encaps
  rw [hkem]
  simp only [Real.hpke_rs_crypto.types.KemAlgorithm.private_key_len, bind_ok]
  apply spec_bind (real_random inst hpke rand hR)
  rintro ⟨r, hpke1⟩ ⟨v, hr, hv, hm, hk, hd, ha⟩
  simp only at hr hm hk hd ha
  subst hr
  change spec (Std.bind (ok (core.result.Result.Ok v)) _) _
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
  apply spec_bind real_kem_ciphersuite; intro suite hsuite
  apply spec_bind (real_dh_kem_encaps inst hX hE hdh hpk pkR _ _ hpkR (by rw [deref_val, hsuite])
    (by rw [deref_val, hv]; exact hR.1))
  intro r2 hr2
  rw [deref_val, hv] at hr2
  simp only [spec_ok]
  exact ⟨hr2, hm, hk.trans hkem, hd, ha⟩

/-- The real `kem::decaps` of hpke-rs for `DhKem25519` computes `decap`.

Premises:
* Provider: The provider computes HKDF-SHA256 Extract and Expand with the shared model on
  `baseExtractDom` and `baseExpandDom` (`ExtractIsSharedOn`, `ExpandIsSharedOn`), and `dh`
  and `secret_to_public` with `Shared.x25519` (`DhIsShared`, `PkIsShared`).
* Inputs: `enc` and `skR` have 32 bytes.

Conclusion: The real `kem::decaps` for `DhKem25519` succeeds. It returns `Ok` with the bytes of
`decap enc skR` when `decap` has a value, and an error when it is `none`. -/
theorem real_decap_spec {C P E1 E2 : Type} (inst : Real.hpke_rs_crypto.HpkeCrypto C P E1 E2)
    (hX : ExtractIsSharedOn inst .HkdfSha256 baseExtractDom)
    (hE : ExpandIsSharedOn inst .HkdfSha256 baseExpandDom)
    (hdh : DhIsShared inst) (hpk : PkIsShared inst)
    (enc skR : Slice U8) (henc : enc.val.length = 32) (hsk : skR.val.length = 32) :
    Real.kem.decaps inst .DhKem25519 enc skR ⦃ r =>
      Agrees r (decap ⟨enc.val, henc⟩ ⟨skR.val, hsk⟩) (fun a v => a.val = v.val) ⦄ := by
  unfold Real.kem.decaps
  apply spec_bind real_kem_ciphersuite; intro suite hsuite
  exact real_dh_kem_decaps inst hX hE hdh hpk enc skR _ henc hsk (by rw [deref_val, hsuite])

/-! ### The relational DHKEM theorems, as corollaries -/

/-- The real `kem::encaps` refines the reference `Encap` of DHKEM(X25519, HKDF-SHA256).

Premises:
* Hpke: `hpke` uses the KEM `DhKem25519`. Its generator yields the 32 bytes `rand`
  (`RngYields`).
* Provider: The provider computes HKDF-SHA256 Extract and Expand with the shared model on
  `baseExtractDom` and `baseExpandDom` (`ExtractIsSharedOn`, `ExpandIsSharedOn`), and `dh`
  and `secret_to_public` with `Shared.x25519` (`DhIsShared`, `PkIsShared`).
* Inputs: `pkR` has 32 bytes, `rpkR` has the bytes of `pkR` and `rrand` has the bytes `rand`.

Conclusion: hpke-rs `kem::encaps hpke pkR` and hpke-spec `Encap(rpkR)` of
DHKEM(X25519, HKDF-SHA256), with the randomness `rrand`, both succeed. Either both return `Ok`
with the same shared secret and the same `enc`, or both return an error. -/
theorem encap_refines {C P E1 E2 : Type} (inst : Real.hpke_rs_crypto.HpkeCrypto C P E1 E2)
    (hpke : Real.Hpke C P E1 E2) (hkem : hpke.kem_id = .DhKem25519)
    (hX : ExtractIsSharedOn inst .HkdfSha256 baseExtractDom)
    (hE : ExpandIsSharedOn inst .HkdfSha256 baseExpandDom)
    (hdh : DhIsShared inst) (hpk : PkIsShared inst)
    (rand : List U8) (hR : RngYields inst hpke.prng rand)
    (pkR : Slice U8) (rpkR rrand : Ref.hacspec_lib.Seq U8)
    (h1 : rpkR.b.val = pkR.val) (h2 : rrand.b.val = rand) (hpkR : pkR.val.length = 32) :
    rel (Real.kem.encaps inst hpke pkR)
      (Ref.hpke_kem.Encap .DHKEM_X25519_HKDF_SHA256 rpkR rrand) (fun r s => EncapRel r.1 s) := by
  have hrpk : rpkR.b.val.length = 32 := by rw [h1, hpkR]
  have hrand : 19 + rrand.b.val.length ≤ Usize.max := by rw [h2, hR.1]; scalar_tac
  apply rel_of_specs (real_encap_spec inst hpke hkem hX hE hdh hpk rand hR pkR hpkR)
    (ref_encap_spec rpkR rrand hrpk hrand)
  rintro r s ⟨hr, -⟩ hs
  have hk : (⟨rpkR.b.val, hrpk⟩ : Shared.B32) = ⟨pkR.val, hpkR⟩ := Subtype.ext h1
  rw [hk, h2] at hs
  unfold EncapRel
  cases ho : encap ⟨pkR.val, hpkR⟩ rand with
  | none =>
    rw [ho] at hr hs
    obtain ⟨e, he⟩ := hr; obtain ⟨e', he'⟩ := hs
    exact Or.inr ⟨⟨e, he⟩, ⟨e', he'⟩⟩
  | some v =>
    rw [ho] at hr hs
    obtain ⟨a, ha, ha1, ha2⟩ := hr; obtain ⟨b, hb, hb1, hb2⟩ := hs
    exact Or.inl ⟨a, b, ha, hb, ha1.trans hb1.symm, ha2.trans hb2.symm⟩

/-- The real `kem::decaps` refines the reference `Decap` of DHKEM(X25519, HKDF-SHA256).

Premises:
* Provider: The provider computes HKDF-SHA256 Extract and Expand with the shared model on
  `baseExtractDom` and `baseExpandDom` (`ExtractIsSharedOn`, `ExpandIsSharedOn`), and `dh`
  and `secret_to_public` with `Shared.x25519` (`DhIsShared`, `PkIsShared`).
* Inputs: `enc` and `skR` have 32 bytes, and `renc` and `rskR` have the same bytes.

Conclusion: hpke-rs `kem::decaps` for `DhKem25519` and hpke-spec `Decap(renc, rskR)` of
DHKEM(X25519, HKDF-SHA256) both succeed. Either both return `Ok` with the same shared secret,
or both return an error. -/
theorem decap_refines {C P E1 E2 : Type} (inst : Real.hpke_rs_crypto.HpkeCrypto C P E1 E2)
    (hX : ExtractIsSharedOn inst .HkdfSha256 baseExtractDom)
    (hE : ExpandIsSharedOn inst .HkdfSha256 baseExpandDom)
    (hdh : DhIsShared inst) (hpk : PkIsShared inst)
    (enc skR : Slice U8) (renc rskR : Ref.hacspec_lib.Seq U8)
    (h1 : renc.b.val = enc.val) (h2 : rskR.b.val = skR.val)
    (henc : enc.val.length = 32) (hsk : skR.val.length = 32) :
    rel (Real.kem.decaps inst .DhKem25519 enc skR)
      (Ref.hpke_kem.Decap .DHKEM_X25519_HKDF_SHA256 renc rskR) DecapRel := by
  have hrenc : renc.b.val.length = 32 := by rw [h1, henc]
  have hrsk : rskR.b.val.length = 32 := by rw [h2, hsk]
  apply rel_of_specs (real_decap_spec inst hX hE hdh hpk enc skR henc hsk)
    (ref_decap_spec renc rskR hrenc hrsk)
  intro r s hr hs
  have he : (⟨renc.b.val, hrenc⟩ : Shared.B32) = ⟨enc.val, henc⟩ := Subtype.ext h1
  have hk : (⟨rskR.b.val, hrsk⟩ : Shared.B32) = ⟨skR.val, hsk⟩ := Subtype.ext h2
  rw [he, hk] at hs
  unfold DecapRel
  cases ho : decap ⟨enc.val, henc⟩ ⟨skR.val, hsk⟩ with
  | none =>
    rw [ho] at hr hs
    obtain ⟨e, he⟩ := hr; obtain ⟨e', he'⟩ := hs
    exact Or.inr ⟨⟨e, he⟩, ⟨e', he'⟩⟩
  | some v =>
    rw [ho] at hr hs
    obtain ⟨a, ha, ha1⟩ := hr; obtain ⟨b, hb, hb1⟩ := hs
    exact Or.inl ⟨a, b, ha, hb, ha1.trans hb1.symm⟩

end Sim
