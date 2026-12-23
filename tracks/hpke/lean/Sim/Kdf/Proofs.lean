/-
Copyright (c) 2026 Beneficial AI Foundation. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Beneficial AI Foundation
-/

module

public import Ref
public import Real
public import Sim.Kdf.Defs

/-!
# Labeled KDF: proofs

`LabeledExtract` and `LabeledExpand` of RFC 9180 §4 for HKDF-SHA256. Each side has a closed
form over the shared HKDF model: hpke-spec (`Ref.hpke_kdf`) and hpke-rs (`Real.kdf`), the
latter under the HKDF premises on its provider. The relational theorems
`labeled_extract_refines`, `labeled_extract_refines_zero_salt` and `labeled_expand_refines`
join the two closed forms. The file also has byte lemmas that the later layers use.
-/

@[expose] public section
open Aeneas Aeneas.Std Result WP

namespace Sim

/-- Cloning a byte `x` with `CloneU8.clone` returns `ok x`. -/
theorem cloneU8_ok (x : U8) : core.clone.CloneU8.clone x = ok x := by
  simp

/-- Cloning a byte list `l` with `List.clone` and `CloneU8.clone` succeeds and returns `l`. -/
theorem list_clone_u8 (l : List U8) :
    List.clone core.clone.CloneU8.clone l ⦃ l' => l'.val = l ⦄ := by
  apply spec_mono (List.clone_spec (by intro x _; exact cloneU8_ok x))
  intro r h; exact h.1

/-- Let `v` be a byte vector and `s` a byte slice with `len(v) + len(s) ≤ Usize.max`. Then
`Vec.extend_from_slice v s` succeeds and returns `v || s`. -/
theorem extend_u8 (v : alloc.vec.Vec U8) (s : Slice U8) (h : v.length + s.length ≤ Usize.max) :
    alloc.vec.Vec.extend_from_slice core.clone.CloneU8 v s ⦃ r => r.val = v.val ++ s.val ⦄ := by
  unfold alloc.vec.Vec.extend_from_slice
  rw [dite_eq_left h]
  apply spec_bind (list_clone_u8 _)
  intro l hl
  simp [hl]

end Sim

namespace Sim
/-- Cloning a byte vector `v` with `CloneVec.clone` succeeds and returns `v`. -/
theorem vec_clone_u8 (v : alloc.vec.Vec U8) :
    alloc.vec.CloneVec.clone core.clone.CloneU8 v ⦃ r => r = v ⦄ := by
  unfold alloc.vec.CloneVec.clone
  apply spec_bind (Slice.clone_spec (by intro x _; exact cloneU8_ok x))
  intro s hs
  simp only [spec_ok]
  cases v; simp at hs; simp [hs]

/-- Dereferencing a byte vector `v` with `Vec.deref` gives a slice with the bytes of `v`. -/
@[simp] theorem deref_val (v : alloc.vec.Vec U8) : (alloc.vec.Vec.deref v).val = v.val := by
  simp [alloc.vec.Vec.deref, alloc.vec.Vec.val]

/-- If `len(a) + len(b) ≤ Usize.max`, the reference `Seq.concat a b` on bytes succeeds and
returns `a || b`. -/
theorem ref_concat (a b : Ref.hacspec_lib.Seq U8)
    (h : a.b.val.length + b.b.val.length ≤ Usize.max) :
    Ref.hacspec_lib.Seq.concat core.clone.CloneU8 a b ⦃ r => r.b.val = a.b.val ++ b.b.val ⦄ := by
  unfold Ref.hacspec_lib.Seq.concat
  apply spec_bind (vec_clone_u8 _)
  intro o ho; subst ho
  apply spec_bind (extend_u8 _ _ (by simpa using h))
  intro r hr
  simp [hr]

/-- The reference `hpke_version_label` succeeds and returns `hpkeV1`, the bytes of
`"HPKE-v1"`. -/
theorem ref_version_label :
    Ref.hpke_kdf.hpke_version_label ⦃ s => s.b.val = hpkeV1 ⦄ := by
  unfold Ref.hpke_kdf.hpke_version_label Ref.hacspec_lib.byte_vec Ref.hacspec_lib.Seq.from_vec
  simp only [lift, bind_ok]
  apply spec_bind (alloc.slice.Slice.to_vec_spec _ _ (by intro x _; exact cloneU8_ok x))
  intro v hv
  simp [alloc.vec.Vec.val, ← hv, hpkeV1, Array.to_slice]

/-- In the `Result` monad, `List.mapM` of `pure` over a list `l` returns `pure l`. -/
theorem mapM_pure' {α : Type} (l : List α) : List.mapM (m := Result) (fun x => pure x) l = pure l := by
  induction l with
  | nil => rfl
  | cons x xs ih => simp [List.mapM_cons, ih]

/-- In the `Result` monad, `List.mapM` of `ok` over a list `l` returns `ok l`. -/
theorem mapM_ok {α : Type} (l : List α) : List.mapM (m := Result) (fun x => ok x) l = ok l :=
  mapM_pure' l

/-- The model of `Borrow::borrow` on a shared reference returns `ok x` for every `x`. -/
theorem borrow_eq {T : Type} : (Shared0T.Insts.CoreBorrowBorrow.borrow : T → Result T) = fun x => ok x := by
  funext x; rfl

/-- `List.intercalate` with the empty separator is `List.flatten`. -/
theorem intercalate_nil_sep {α : Type} (l : List (List α)) : List.intercalate [] l = l.flatten := by
  induction l with
  | nil => rfl
  | cons x xs ih => cases xs <;> simp_all [List.intercalate_cons_cons]

/-- The empty byte array, as a slice, has no bytes. -/
@[simp] theorem empty_to_slice_val : (Std.Array.empty U8).to_slice.val = [] := by
  simp [Array.to_slice, Std.Array.empty]

/-- If `len(l) ≤ Usize.max`, `Real.vecOfList l` succeeds and returns a vector with the
elements of `l`. -/
theorem vecOfList_spec (l : List U8) (h : l.length ≤ Usize.max) :
    Real.vecOfList l ⦃ v => v.val = l ⦄ := by
  simp [Real.vecOfList, h]

/-- Let `values` be a slice of byte slices whose concatenation has at most `Usize.max` bytes.
Then the real `util::concat values` succeeds and returns that concatenation. -/
theorem real_concat (values : Slice (Slice U8))
    (h : (values.val.map (·.val)).flatten.length ≤ Usize.max) :
    Real.util.concat values ⦃ v => v.val = (values.val.map (·.val)).flatten ⦄ := by
  unfold Real.util.concat
  simp [core.array.Array.index, alloc.slice.Slice.join,
    Slice.Insts.AllocSliceJoinShared0SliceVec.join,
    borrow_eq, mapM_ok, core.ops.index.IndexSlice, core.slice.index.SliceIndexRangeFullSlice,
    core.slice.index.Slice.index]
  apply spec_bind (list_clone_u8 _)
  intro l hl
  rw [hl]
  simp only [empty_to_slice_val, intercalate_nil_sep]
  exact vecOfList_spec _ h

/-! ## Closed forms of LabeledExtract and LabeledExpand -/

/-- If the provider satisfies `ExtractIsShared` for `alg`, it satisfies `ExtractIsSharedOn`
for `alg` on every domain `D`. -/
theorem ExtractIsShared.on {C P E1 E2 : Type} {inst : Real.hpke_rs_crypto.HpkeCrypto C P E1 E2}
    {alg} (h : ExtractIsShared inst alg) (D : Nat → Nat → Prop) : ExtractIsSharedOn inst alg D :=
  fun salt ikm _ => h salt ikm

/-- Let `alg` be HKDF-SHA256 and `7 + len(suite) + len(label) + len(ikm) ≤ Usize.max`. Then
the reference `LabeledExtract` returns `Ok` with
`Extract(salt, "HPKE-v1" || suite || label || ikm)` of the shared model. -/
theorem ref_labeled_extract (alg : Ref.hpke_kdf.KDF) (hS : alg = .HKDF_SHA256)
    (suite salt label ikm : Ref.hacspec_lib.Seq U8)
    (h : hpkeV1.length + suite.b.val.length + label.b.val.length + ikm.b.val.length ≤ Usize.max) :
    Ref.hpke_kdf.LabeledExtract alg suite salt label ikm ⦃ r =>
      r = .Ok { b := Shared.extract (refHash alg) salt.b.val
                    (hpkeV1 ++ suite.b.val ++ label.b.val ++ ikm.b.val) } ⦄ := by
  subst hS
  unfold Ref.hpke_kdf.LabeledExtract
  have hh : Ref.hpke_kdf.hash_for_kdf .HKDF_SHA256 ⦃ ha => ha = .SHA256 ⦄ := by
    simp [Ref.hpke_kdf.hash_for_kdf]
  apply spec_bind hh; intro ha hha
  apply spec_bind ref_version_label; intro s1 hs1
  apply spec_bind (ref_concat _ _ (by simp [hs1]; simp [hpkeV1] at h ⊢; omega)); intro s2 hs2
  apply spec_bind (ref_concat _ _ (by simp [hs2, hs1]; simp [hpkeV1] at h ⊢; omega)); intro s3 hs3
  apply spec_bind (ref_concat _ _ (by simp [hs3, hs2, hs1]; simp [hpkeV1] at h ⊢; omega)); intro s4 hs4
  simp [hacspec_cryptolib.hkdf_extract, hha, hs4, hs3, hs2, hs1, refHash]

/-- The bytes of a `Str`, as a `Slice U8`. `Str` is a `def` equal to `Slice U8`, but `simp`
and `rw` reject a `Str` term where a `Slice U8` is expected, because the two types are not
equal at reducible transparency. This function makes the cast explicit. -/
def strBytes (s : Str) : Slice U8 := s

/-- `strBytes s` has the bytes of the string `s`. -/
@[simp] theorem strBytes_val (s : Str) : (strBytes s).val = s.val := rfl

/-- `as_bytes` returns the bytes of a `Str`. -/
theorem as_bytes_bind {β : Type} (s : Str) (f : Slice U8 → Result β) :
    Std.bind (core.str.Str.as_bytes s) f = f (strBytes s) := bind_ok (α := Slice U8) s f

/-- Real `labeled_extract` of hpke-rs.

Premises:
* Provider: The provider satisfies `ExtractIsSharedOn` for `alg` on the domain `D`.
* Lengths: `D` holds at the salt length and `len("HPKE-v1" || suite || label || ikm)`. That
  length is at most `Usize.max`.

Conclusion: The real `labeled_extract` returns `Ok` with
`Extract(salt, "HPKE-v1" || suite || label || ikm)` of the shared model. -/
theorem real_labeled_extract {C P E1 E2 : Type} (inst : Real.hpke_rs_crypto.HpkeCrypto C P E1 E2)
    (alg : Real.hpke_rs_crypto.types.KdfAlgorithm) {D : Nat → Nat → Prop}
    (hX : ExtractIsSharedOn inst alg D)
    (salt suite : Slice U8) (label : Str) (ikm : Slice U8)
    (h : hpkeV1.length + suite.val.length + label.val.length + ikm.val.length ≤ Usize.max)
    (hD : D salt.val.length (hpkeV1.length + suite.val.length + label.val.length + ikm.val.length)) :
    Real.kdf.labeled_extract inst alg salt suite label ikm ⦃ r =>
      r = .Ok (Shared.extract (kdfHash alg) salt.val
                (hpkeV1 ++ suite.val ++ label.val ++ ikm.val)) ⦄ := by
  unfold Real.kdf.labeled_extract
  simp only [lift, as_bytes_bind, bind_ok]
  apply spec_bind (real_concat _ (by simp [Array.to_slice, Real.kdf.HPKE_VERSION]; simp [hpkeV1] at h; omega)); intro v hv
  rw [hX _ _ (by convert hD using 2; simp [hv, Array.to_slice, Real.kdf.HPKE_VERSION, hpkeV1]; omega)]
  simp [hv, Array.to_slice, Real.kdf.HPKE_VERSION, hpkeV1]

/-- The reference `U16_to_be_bytes x` succeeds and returns the two big-endian bytes of `x`,
that is `I2OSP(x, 2)`. -/
theorem ref_be16 (x : U16) :
    Ref.hacspec_lib.U16_to_be_bytes x ⦃ s => s.b.val = x.bv.toBEBytes.map (@UScalar.mk UScalarTy.U8) ⦄ := by
  unfold Ref.hacspec_lib.U16_to_be_bytes
  step*
  simp only [b1_post, b_post, i1_post, i2_post, BitVec.toBEBytes]
  rw [BitVec.toLEBytes, BitVec.toLEBytes, BitVec.toLEBytes]
  simp [alloc.vec.Vec.new, alloc.vec.Vec.val, alloc.vec.Vec.from]
  constructor <;> simp [UScalar.cast, i_post1]

def be16 (x : U16) : List U8 := x.bv.toBEBytes.map (@UScalar.mk UScalarTy.U8)

/-- If the provider satisfies `ExpandIsShared` for `alg`, it satisfies `ExpandIsSharedOn`
for `alg` on every domain `D`. -/
theorem ExpandIsShared.on {C P E1 E2 : Type} {inst : Real.hpke_rs_crypto.HpkeCrypto C P E1 E2}
    {alg} (h : ExpandIsShared inst alg) (D : Nat → Nat → Prop) : ExpandIsSharedOn inst alg D :=
  fun prk info len hp _ => h prk info len hp

/-- Let `alg` be HKDF-SHA256, `L ≤ 255 · Nh` and
`9 + len(suite) + len(label) + len(info) ≤ Usize.max`. Then the reference `LabeledExpand`
returns `Ok` with `Expand(prk, I2OSP(L, 2) || "HPKE-v1" || suite || label || info, L)` of the
shared model when it has a value, and `Err CryptoError` when it has none. -/
theorem ref_labeled_expand (alg : Ref.hpke_kdf.KDF) (hS : alg = .HKDF_SHA256)
    (suite prk label info : Ref.hacspec_lib.Seq U8)
    (L : Usize) (hL : L.val ≤ 255 * nhRef alg)
    (h : 2 + hpkeV1.length + suite.b.val.length + label.b.val.length + info.b.val.length ≤ Usize.max) :
    Ref.hpke_kdf.LabeledExpand alg suite prk label info L ⦃ r =>
      r = match Shared.expand (refHash alg) prk.b.val
                (be16 (UScalar.cast .U16 L) ++ hpkeV1 ++ suite.b.val ++ label.b.val ++ info.b.val) L.val with
          | some v => .Ok { b := v }
          | none => .Err .CryptoError ⦄ := by
  subst hS
  unfold Ref.hpke_kdf.LabeledExpand
  have hn : Ref.hpke_kdf.Nh .HKDF_SHA256 ⦃ n => n.val = nhRef .HKDF_SHA256 ⦄ := by
    simp [Ref.hpke_kdf.Nh, nhRef]
  have hh : Ref.hpke_kdf.hash_for_kdf .HKDF_SHA256 ⦃ ha => ha = .SHA256 ⦄ := by
    simp [Ref.hpke_kdf.hash_for_kdf]
  apply spec_bind hn; intro n hn'
  have hm : (255#usize * n) ⦃ m => m.val = 255 * nhRef .HKDF_SHA256 ⦄ := by
    simp only [nhRef] at hn' ⊢
    step*
  apply spec_bind hm; intro m hm'
  have hnot : ¬ (L > m) := by
    simp only [gt_iff_lt, not_lt]; scalar_tac
  simp only [hnot, ite_false]
  apply spec_bind hh; intro ha hha
  simp only [lift, bind_ok, Ref.hacspec_lib.U16]
  apply spec_bind (ref_be16 _); intro s0 hs0
  have hb : (be16 (UScalar.cast .U16 L)).length = 2 := by simp [be16]
  rw [← be16] at hs0
  apply spec_bind ref_version_label; intro v hv
  apply spec_bind (ref_concat _ _ (by simp [hs0, hb, hv]; simp [hpkeV1] at h ⊢; omega)); intro s1 hs1
  apply spec_bind (ref_concat _ _ (by simp [hs0, hb, hv, hs1]; simp [hpkeV1] at h ⊢; omega)); intro s2 hs2
  apply spec_bind (ref_concat _ _ (by simp [hs0, hb, hv, hs1, hs2]; simp [hpkeV1] at h ⊢; omega)); intro s3 hs3
  apply spec_bind (ref_concat _ _ (by simp [hs0, hb, hv, hs1, hs2, hs3]; simp [hpkeV1] at h ⊢; omega)); intro s4 hs4
  simp only [hacspec_cryptolib.hkdf_expand, hha, hs4, hs3, hs2, hs1, hv, hs0, bind_ok, List.append_assoc,
    refHash]
  cases Shared.expand .sha256 prk.b.val _ L.val <;> simp

/-- Real `labeled_expand` of hpke-rs.

Premises:
* Provider: The provider satisfies `ExpandIsSharedOn` for `alg` on the domain `D`.
* Inputs: `prk` has the hash length and `L ≤ 65535`.
* Lengths: `n = len(I2OSP(L, 2) || "HPKE-v1" || suite || label || info)` satisfies
  `n ≤ Usize.max` and `D n L`.

Conclusion: The real `labeled_expand` returns `Ok` with
`Expand(prk, I2OSP(L, 2) || "HPKE-v1" || suite || label || info, L)` of the shared model when
it has a value, and an error when it has none. -/
theorem real_labeled_expand {C P E1 E2 : Type} (inst : Real.hpke_rs_crypto.HpkeCrypto C P E1 E2)
    (alg : Real.hpke_rs_crypto.types.KdfAlgorithm) {D : Nat → Nat → Prop}
    (hE : ExpandIsSharedOn inst alg D)
    (prk suite : Slice U8) (label : Str) (info : Slice U8) (len : Usize)
    (hprk : prk.val.length = Shared.hashLen (kdfHash alg))
    (hlen : len.val ≤ 65535)
    (h : 2 + hpkeV1.length + suite.val.length + label.val.length + info.val.length ≤ Usize.max)
    (hD : D (2 + hpkeV1.length + suite.val.length + label.val.length + info.val.length) len.val) :
    Real.kdf.labeled_expand inst alg prk suite label info len ⦃ r =>
      match Shared.expand (kdfHash alg) prk.val
                (be16 (UScalar.cast .U16 len) ++ hpkeV1 ++ suite.val ++ label.val ++ info.val) len.val with
      | some v => r = .Ok v
      | none => ∃ e, r = .Err e ⦄ := by
  unfold Real.kdf.labeled_expand
  simp only [core.convert.IntoFrom.into, bind_ok]
  have hnot : ¬ (len > core.convert.num.FromUsizeU16.from core.num.U16.MAX) := by
    have := core.convert.num.FromUsizeU16.from_val_eq core.num.U16.MAX
    have h2 : (core.num.U16.MAX).val = 65535 := by simp [core.num.U16.MAX, U16.rMax]
    simp only [gt_iff_lt, not_lt]; scalar_tac
  simp only [hnot, ite_false]
  have ha := core.num.U16.to_be_bytes.step_spec (UScalar.cast .U16 len)
  simp only [lift, spec_ok] at ha
  simp only [lift, as_bytes_bind, bind_ok]
  apply spec_bind (real_concat _ (by simp [Array.to_slice, Real.kdf.HPKE_VERSION, ha]; simp [hpkeV1] at h; omega))
  intro v hv
  have hv' : v.deref.val = be16 (UScalar.cast .U16 len) ++ hpkeV1 ++ suite.val ++ label.val ++ info.val := by
    simp only [deref_val, hv]
    simp [Array.to_slice, Real.kdf.HPKE_VERSION, ha, be16, hpkeV1]
  obtain ⟨r, hr, hm⟩ := hE prk v.deref len hprk (by
    convert hD using 2; rw [hv']; simp [be16, hpkeV1]; omega)
  rw [hr, spec_ok]
  rw [hv'] at hm
  exact hm

/-! ## Simulation theorems: real refines reference -/

/-- `LabeledExtract` in hpke-rs and in hpke-spec.

Premises:
* Suite: `alg` is HKDF-SHA256 on both sides.
* Provider: The provider satisfies `ExtractIsShared`.
* Inputs: The salts, suite ids, labels and input keying materials have the same bytes on both
  sides.
* Lengths: `7 + len(suite) + len(label) + len(ikm) ≤ Usize.max`.

Conclusion: The real `labeled_extract` and the reference `LabeledExtract` both return `Ok` with
the same bytes. -/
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
      Ref.hpke_kdf.LabeledExtract alg rsuite rsalt rlabel rikm ⦃ s => OkRel r s ⦄ ⦄ := by
  apply spec_mono (real_labeled_extract inst ralg (hX.on fun _ _ => True) salt suite label ikm (by simpa [hpkeV1] using h) trivial)
  intro r hr
  apply spec_mono (ref_labeled_extract alg hS rsuite rsalt rlabel rikm (by simp [hpkeV1, h2, h3, h4]; omega))
  intro s hs
  refine ⟨_, _, hr, hs, ?_⟩
  simp only [KdfRel] at hA
  simp only [h1, h2, h3, h4, hA]

/-- `LabeledExtract` in hpke-rs with the salt `[0x00]` and in hpke-spec with the empty salt.

Premises:
* Suite: `alg` is HKDF-SHA256 and `ralg` is the same KDF on the real side.
* Provider: The provider satisfies `ExtractIsShared` for `ralg`.
* Inputs: The real salt is `[0x00]` and the reference salt is empty. The suite ids, labels and
  input keying materials have the same bytes.
* Lengths: `7 + len(suite) + len(label) + len(ikm) ≤ Usize.max`.

Conclusion: The real `labeled_extract` and the reference `LabeledExtract` both succeed and return
`Ok` with the same bytes.

RFC 9180 passes the empty salt. The two salts give the same output because HMAC zero-pads short
keys. -/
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
      Ref.hpke_kdf.LabeledExtract alg rsuite rsalt rlabel rikm ⦃ s => OkRel r s ⦄ ⦄ := by
  apply spec_mono (real_labeled_extract inst ralg (hX.on fun _ _ => True) salt suite label ikm (by simpa [hpkeV1] using h) trivial)
  intro r hr
  apply spec_mono (ref_labeled_extract alg hS rsuite rsalt rlabel rikm (by simp [hpkeV1, h2, h3, h4]; omega))
  intro s hs
  refine ⟨_, _, hr, hs, ?_⟩
  simp only [KdfRel] at hA
  simp only [h1, h1', h2, h3, h4, hA, Shared.extract_salt_zero]

/-- `LabeledExpand` in hpke-rs and in hpke-spec.

Premises:
* Suite: `alg` is HKDF-SHA256 on both sides.
* Provider: The provider satisfies `ExpandIsShared`.
* Inputs: The PRKs, suite ids, labels and infos have the same bytes on both sides. `prk` has the
  hash length.
* Lengths: `L ≤ 255 · Nh` and `9 + len(suite) + len(label) + len(info) ≤ Usize.max`.

Conclusion: The real `labeled_expand` and the reference `LabeledExpand` both return `Ok` with
the same bytes. -/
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
      Ref.hpke_kdf.LabeledExpand alg rsuite rprk rlabel rinfo len ⦃ s => OkRel r s ⦄ ⦄ := by
  have hL' : len.val ≤ 65535 := by
    have : nhRef alg ≤ 64 := by cases alg <;> simp [nhRef]
    omega
  apply spec_mono (real_labeled_expand inst ralg (hE.on fun _ _ => True) prk suite label info len hprk hL'
    (by simpa [hpkeV1] using h) trivial)
  intro r hr
  apply spec_mono (ref_labeled_expand alg hS rsuite rprk rlabel rinfo len hL
    (by simp [hpkeV1, h2, h3, h4]; omega))
  intro s hs
  simp only [KdfRel] at hA
  subst hS
  simp only [h1, h2, h3, h4, hA] at hs
  have hk : kdfHash ralg = .sha256 := by rw [← hA]; rfl
  rw [hk] at hr hs
  obtain ⟨v, hv⟩ := Option.ne_none_iff_exists'.mp
    (Shared.expand_ne_none .sha256 prk.val
      (be16 (UScalar.cast .U16 len) ++ hpkeV1 ++ suite.val ++ label.val ++ info.val) len.val
      (by simpa [nhRef, Shared.hashLen] using hL))
  rw [hv] at hr hs
  exact ⟨v, { b := v }, hr, hs, rfl⟩
end Sim
