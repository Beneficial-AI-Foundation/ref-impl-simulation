/-
Copyright (c) 2026 Beneficial AI Foundation. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Beneficial AI Foundation
-/

module

public import HpkeSim.Setup.Proofs
public import HpkeSim.SealOpen.Defs

/-!
# Seal and open: lemmas

Lemmas that the single-shot proofs and the context proofs share: lemmas on `Sim.RefPure` seal,
open and setup, closed forms of the AEAD calls of hpke-spec, and a lemma on the AEAD id of
hpke-rs.
-/

@[expose] public section
open Aeneas Aeneas.Std Result WP
set_option linter.unusedSimpArgs false

namespace Sim
open Sim.RefPure

/-! ### Lemmas on `Sim.RefPure` seal, open and setup -/

/-- `sealBase m pkR info aad pt ikmE` is the sender setup `setupBaseS (.seal m) pkR info ikmE`
followed by one context seal `ctxSeal m` on the new context. The result pairs `enc` with the
ciphertext, and the context after the seal is dropped. -/
theorem sealBase_ctx (m : Shared.Aead) (pkR : Shared.B32) (info aad pt ikmE : List U8) :
    sealBase m pkR info aad pt ikmE = (setupBaseS (.seal m) pkR info ikmE).bind fun p =>
      (ctxSeal m p.2 aad pt).map fun q => (p.1, q.1) := by
  simp only [sealBase, setupBaseS]
  cases encap pkR ikmE with
  | none => rfl
  | some p =>
    simp only [Option.bind_eq_bind, Option.bind_some, Option.pure_def]
    cases ctxSeal m _ aad pt <;> rfl

/-- `openBase m enc skR info aad ct` is the receiver setup `setupBaseR (.seal m) enc skR info`
followed by one context open `ctxOpen m` on the new context. The context after the open is
dropped. -/
theorem openBase_ctx (m : Shared.Aead) (enc skR : Shared.B32) (info aad ct : List U8) :
    openBase m enc skR info aad ct = (setupBaseR (.seal m) enc skR info).bind fun x =>
      (ctxOpen m x aad ct).map fun q => q.1 := by
  simp only [openBase, setupBaseR]
  cases decap enc skR with
  | none => rfl
  | some ss =>
    simp only [Option.bind_eq_bind, Option.bind_some, Option.pure_def]
    cases ctxOpen m _ aad ct <;> rfl

/-- If `setupBaseS a pkR info ikmE = some (enc, x)`, then the context `x` satisfies `Ctx.Wf` for
the suite with X25519 and the AEAD `a`, and its sequence number is 0. -/
theorem setupBaseS_wf {a : AeadId} {pkR : Shared.B32} {info ikmE : List U8} {enc : Shared.B32}
    {x : Ctx} (h : setupBaseS a pkR info ikmE = some (enc, x)) : x.Wf ⟨.x25519, a⟩ ∧ x.seq = 0 := by
  simp only [setupBaseS] at h
  cases ho : encap pkR ikmE with
  | none => simp [ho] at h
  | some p =>
    simp only [ho, Option.bind_eq_bind, Option.bind_some, Option.pure_def,
      Option.some.injEq, Prod.mk.injEq] at h
    rw [← h.2]; exact keyScheduleBase_wf _ _ _

/-- If `setupBaseR a enc skR info = some x`, then the context `x` satisfies `Ctx.Wf` for the
suite with X25519 and the AEAD `a`, and its sequence number is 0. -/
theorem setupBaseR_wf {a : AeadId} {enc skR : Shared.B32} {info : List U8} {x : Ctx}
    (h : setupBaseR a enc skR info = some x) : x.Wf ⟨.x25519, a⟩ ∧ x.seq = 0 := by
  simp only [setupBaseR] at h
  cases ho : decap enc skR with
  | none => simp [ho] at h
  | some p =>
    simp only [ho, Option.bind_eq_bind, Option.bind_some, Option.pure_def,
      Option.some.injEq] at h
    rw [← h]; exact keyScheduleBase_wf _ _ _

/-- `Shared.aeadOpen` returns `none` on a ciphertext shorter than 16 bytes, the tag length. -/
theorem aeadOpen_short (m : Shared.Aead) (key nonce aad ct : List U8) (h : ct.length < 16) :
    Shared.aeadOpen m key nonce aad ct = none := by
  cases ho : Shared.aeadOpen m key nonce aad ct with
  | none => rfl
  | some p => have := p.property; omega

/-! ### Reference-side closed forms -/

/-- Let `a` be a reference AEAD with `refAead a = .seal m`. Then `alg_for_aead a` returns
`Ok alg` for a cryptolib algorithm `alg` with `aeadOf alg = m` and the key length `Nk` of the
suite, and `Nt a` returns 16. -/
theorem ref_alg_for_aead (m : Shared.Aead) (a : Ref.hpke_aead.AEAD) (ha : refAead a = .seal m) :
    ∃ alg, Ref.hpke_aead.alg_for_aead a = ok (.Ok alg) ∧ Ref.aeadOf alg = m ∧
      Ref.aeadNk alg = Suite.Nk ⟨.x25519, .seal m⟩ ∧ Ref.hpke_aead.Nt a = ok 16#usize := by
  cases a <;> simp only [refAead, reduceCtorEq, AeadId.seal.injEq] at ha <;> subst ha <;>
    exact ⟨_, rfl, rfl, rfl, rfl⟩

/-- The reference `AeadSeal` agrees with `Shared.aeadSeal`.

Premises:
* AEAD: `a` is a reference AEAD with `refAead a = .seal m`.
* Lengths: `key` has `Nk` bytes, `nonce` has 12 bytes and `|pt| + 16 ≤ Usize.max`.

Conclusion: the reference `AeadSeal a key nonce aad pt` agrees with
`Shared.aeadSeal m key nonce aad pt`. If the model is `some`, it returns `Ok` with the same
bytes. If the model is `none`, it returns an error. -/
theorem ref_aead_seal (m : Shared.Aead) (a : Ref.hpke_aead.AEAD) (ha : refAead a = .seal m)
    (key nonce aad pt : Ref.hacspec_lib.Seq U8)
    (hk : key.b.val.length = Suite.Nk ⟨.x25519, .seal m⟩) (hn : nonce.b.val.length = 12)
    (hpt : pt.b.val.length + 16 ≤ Usize.max) :
    Ref.hpke_aead.AeadSeal a key nonce aad pt ⦃ r =>
      Agrees r (Shared.aeadSeal m key.b.val nonce.b.val aad.b.val pt.b.val)
        (fun s c => s.b.val = c.val) ⦄ := by
  obtain ⟨alg, hal, hm, hnk, -⟩ := ref_alg_for_aead m a ha
  simp only [Ref.hpke_aead.AeadSeal, hal, bind_ok, core.result.Result.Insts.CoreOpsTry.branch,
    hacspec_cryptolib.aead_encrypt, hnk, hk, hn, hm, and_self, ↓reduceIte]
  cases hc : Shared.aeadSeal m key.b.val nonce.b.val aad.b.val pt.b.val with
  | none => simp [Agrees]
  | some c =>
    have hc' : c.val.length ≤ Usize.max := by rw [c.property]; exact hpt
    simp [Agrees, Ref.seqOfList, hc']

/-- The reference `AeadOpen` agrees with `Shared.aeadOpen`.

Premises:
* AEAD: `a` is a reference AEAD with `refAead a = .seal m`.
* Lengths: `key` has `Nk` bytes and `nonce` has 12 bytes.

Conclusion: the reference `AeadOpen a key nonce aad ct` agrees with
`Shared.aeadOpen m key nonce aad ct`. If the model is `some`, it returns `Ok` with the same
bytes. If the model is `none`, it returns an error. -/
theorem ref_aead_open (m : Shared.Aead) (a : Ref.hpke_aead.AEAD) (ha : refAead a = .seal m)
    (key nonce aad ct : Ref.hacspec_lib.Seq U8)
    (hk : key.b.val.length = Suite.Nk ⟨.x25519, .seal m⟩) (hn : nonce.b.val.length = 12) :
    Ref.hpke_aead.AeadOpen a key nonce aad ct ⦃ r =>
      Agrees r (Shared.aeadOpen m key.b.val nonce.b.val aad.b.val ct.b.val)
        (fun s p => s.b.val = p.val) ⦄ := by
  obtain ⟨alg, hal, hm, hnk, hnt⟩ := ref_alg_for_aead m a ha
  simp only [Ref.hpke_aead.AeadOpen, hal, hnt, bind_ok,
    core.result.Result.Insts.CoreOpsTry.branch, Ref.hacspec_lib.Seq.len]
  by_cases hs : ct.b.val.length < 16
  · have : alloc.vec.Vec.len ct.b < 16#usize := by scalar_tac
    simp [this, aeadOpen_short _ _ _ _ _ hs, Agrees]
  · have : ¬ alloc.vec.Vec.len ct.b < 16#usize := by scalar_tac
    simp only [this, ↓reduceIte, hacspec_cryptolib.aead_decrypt, hs, hnk, hk, hn, hm, and_self]
    cases hc : Shared.aeadOpen m key.b.val nonce.b.val aad.b.val ct.b.val with
    | none => simp [Agrees]
    | some p =>
      have hp : p.val.length ≤ Usize.max := by have := p.property; scalar_tac
      simp [Agrees, Ref.seqOfList, hp]

/-! ### Real-side lemma -/

/-- If `realAead a = .seal m`, then `a` is not the export-only AEAD `HpkeExport`, and the real
equality test of `a` against `HpkeExport` returns `false`. -/
theorem real_aead_ne_export (a : Real.hpke_rs_crypto.types.AeadAlgorithm) (m : Shared.Aead)
    (hma : realAead a = .seal m) :
    Real.hpke_rs_crypto.types.AeadAlgorithm.Insts.CoreCmpPartialEqAeadAlgorithm.eq a .HpkeExport =
      ok false ∧ a ≠ .HpkeExport := by
  cases a <;> simp_all [realAead] <;> rfl

end Sim
