/-
Copyright (c) 2026 Beneficial AI Foundation. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Beneficial AI Foundation
-/

module

public import HpkeSim.RefPure

/-!
# Multi-shot contexts: lemmas about the pure spec

Lemmas about `ctxStep`, `ctxRun` and `computeNonce` of `Sim.RefPure`, for any sequence
number.

1. Bytes: `I2OSP` of the big-endian bytes of a `U64`, `I2OSP` with zero padding, and XOR.
2. One step: a step either fails and keeps the context, or succeeds and increments the
   sequence number. Each step and each run keep `Ctx.Wf` and `CtxLen`.
3. The counter limit: at `seq = 2^64 - 1`, every step fails and keeps the context.
4. Nonces: for a base nonce of at least 8 bytes, `computeNonce` is injective in `seq` on
   sequence numbers below `2^64`.
-/

@[expose] public section
open Aeneas Aeneas.Std

open Shared

namespace Sim.RefPure

/-! ## Bytes -/

/-- The byte 0 is `0#u8`. -/
theorem byte_zero : byte 0 = 0#u8 := rfl

/-- The little-endian bytes of a bit vector of `8 * k` bits are `I2OSP(b, k)` in reverse
order. -/
theorem toLEBytes_eq_i2osp (k : Nat) : ∀ {w : Nat} (b : BitVec w), w = 8 * k →
    b.toLEBytes.map (@UScalar.mk UScalarTy.U8) = (i2osp b.toNat k).reverse := by
  induction k with
  | zero =>
    intro w b hw
    subst hw
    simp [BitVec.toLEBytes, i2osp]
  | succ k ih =>
    intro w b hw
    unfold BitVec.toLEBytes
    have hpos : w > 0 := by omega
    simp only [gt_iff_lt, hpos, ↓reduceIte, List.map_cons, i2osp, List.reverse_append,
      List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append]
    have hlt : b.toNat < 2 ^ w := b.isLt
    rw [ih _ (by omega)]
    congr 1
    · simp only [byte, UScalar.mk.injEq]
      apply BitVec.eq_of_toNat_eq
      simp
    · congr 2
      simp only [BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
      apply Nat.mod_eq_of_lt
      have : 2 ^ w = 2 ^ (w - 8) * 2 ^ 8 := by rw [← Nat.pow_add]; congr 1; omega
      rw [Nat.div_lt_iff_lt_mul (by positivity)]
      omega

/-- The big-endian bytes of a `U64` value `y` are `I2OSP(y, 8)`. -/
theorem be64_eq_i2osp (y : U64) :
    y.bv.toBEBytes.map (@UScalar.mk UScalarTy.U8) = i2osp y.val 8 := by
  rw [BitVec.toBEBytes, List.map_reverse, toLEBytes_eq_i2osp 8 y.bv rfl, List.reverse_reverse]
  rfl

/-- `I2OSP(n, j + d)` is `d` zero bytes followed by `I2OSP(n, j)` when `n < 256^j`. -/
theorem i2osp_add (n j d : Nat) (h : n < 256 ^ j) :
    i2osp n (j + d) = List.replicate d (byte 0) ++ i2osp n j := by
  induction j generalizing n with
  | zero =>
    have : n = 0 := by simpa using h
    subst this
    simp [i2osp_zero, i2osp]
  | succ j ih =>
    have h' : n / 256 < 256 ^ j := by
      rw [Nat.div_lt_iff_lt_mul (by decide)]; rw [Nat.pow_succ] at h; exact h
    rw [show j + 1 + d = (j + d) + 1 by omega, i2osp, ih _ h', i2osp, List.append_assoc]

/-- If `n < 256^j` and `j ≤ k`, then `k - j` zero bytes followed by `I2OSP(n, j)` is
`I2OSP(n, k)`. -/
theorem replicate_append_i2osp (n j k : Nat) (h : n < 256 ^ j) (hjk : j ≤ k) :
    List.replicate (k - j) (byte 0) ++ i2osp n j = i2osp n k := by
  rw [← i2osp_add n j (k - j) h]; congr 1; omega

/-- For `s < 2^64` and `k ≥ 8`, `k - 8` zero bytes followed by `I2OSP(s, 8)` is
`I2OSP(s, k)`. -/
theorem replicate_append_i2osp8 (s k : Nat) (h : s < 2 ^ 64) (hk : 8 ≤ k) :
    List.replicate (k - 8) 0#u8 ++ i2osp s 8 = i2osp s k :=
  replicate_append_i2osp s 8 k (by simpa using h) hk

/-- `I2OSP` determines its input modulo `256^k`. -/
theorem i2osp_mod_eq (n n' k : Nat) (h : i2osp n k = i2osp n' k) :
    n % 256 ^ k = n' % 256 ^ k := by
  induction k generalizing n n' with
  | zero => simp only [Nat.pow_zero, Nat.mod_one]
  | succ k ih =>
    simp only [i2osp] at h
    obtain ⟨h1, h2⟩ := List.append_inj h (by simp)
    have hb : n % 256 = n' % 256 := by
      simp only [List.cons.injEq, and_true, byte, UScalar.mk.injEq] at h2
      have := congrArg BitVec.toNat h2
      simpa using this
    have hq := ih _ _ h1
    rw [Nat.pow_succ, Nat.mul_comm, Nat.mod_mul, Nat.mod_mul, hb, hq]

/-- `I2OSP(·, k)` is injective below `256^k`. -/
theorem i2osp_inj (n n' k : Nat) (hn : n < 256 ^ k) (hn' : n' < 256 ^ k)
    (h : i2osp n k = i2osp n' k) : n = n' := by
  have := i2osp_mod_eq n n' k h
  rwa [Nat.mod_eq_of_lt hn, Nat.mod_eq_of_lt hn'] at this

/-- The XOR of two bytes commutes. -/
theorem u8_xor_comm (a b : U8) : a ^^^ b = b ^^^ a := by
  cases a; cases b; simp only [HXor.hXor, UScalar.xor, UScalar.mk.injEq]; exact BitVec.xor_comm _ _

/-- XOR with the same byte cancels. -/
theorem u8_xor_cancel_left (a b : U8) : a ^^^ (a ^^^ b) = b := by
  cases a; cases b; simp only [HXor.hXor, UScalar.xor, UScalar.mk.injEq]
  rename_i a b
  show a ^^^ (a ^^^ b) = b
  rw [← BitVec.xor_assoc, BitVec.xor_self, BitVec.zero_xor]

/-- `xorBytes` commutes. -/
theorem xorBytes_comm (a b : List U8) : xorBytes a b = xorBytes b a := by
  simp only [xorBytes]
  exact List.zipWith_comm_of_comm u8_xor_comm

/-- `xorBytes a b` has the length of the shorter input. -/
@[simp] theorem xorBytes_length (a b : List U8) :
    (xorBytes a b).length = min a.length b.length := by
  simp [xorBytes]

/-- If `b` and `c` have the length of `a`, then `xorBytes a b = xorBytes a c` gives `b = c`. -/
theorem xorBytes_left_cancel (a b c : List U8) (hb : b.length = a.length)
    (hc : c.length = a.length) (h : xorBytes a b = xorBytes a c) : b = c := by
  induction a generalizing b c with
  | nil => simp_all
  | cons x a ih =>
    cases b with
    | nil => simp at hb
    | cons y b =>
      cases c with
      | nil => simp at hc
      | cons z c =>
        simp only [xorBytes, List.zipWith_cons_cons, List.cons.injEq] at h
        simp only [List.length_cons, Nat.add_right_cancel_iff] at hb hc
        obtain ⟨h1, h2⟩ := h
        have hyz : y = z := by
          rw [← u8_xor_cancel_left x y, ← u8_xor_cancel_left x z, h1]
        rw [hyz, ih b c hb hc h2]

/-! ## Nonces -/

/-- The nonce has the length of the base nonce. -/
@[simp] theorem computeNonce_length (x : Ctx) : (computeNonce x).length = x.baseNonce.length := by
  simp [computeNonce]

/-- Let `x` and `y` have the same base nonce of at least 8 bytes, and sequence numbers below
`2^64`. If their nonces are equal, then their sequence numbers are equal. -/
theorem computeNonce_inj (x y : Ctx) (hb : x.baseNonce = y.baseNonce)
    (hlen : 8 ≤ x.baseNonce.length) (hx : x.seq < 2 ^ 64) (hy : y.seq < 2 ^ 64)
    (h : computeNonce x = computeNonce y) : x.seq = y.seq := by
  simp only [computeNonce, ← hb] at h
  have h' := xorBytes_left_cancel _ _ _ (by simp) (by simp) h
  have hpow : 2 ^ 64 ≤ 256 ^ x.baseNonce.length := by
    calc 2 ^ 64 = 256 ^ 8 := by norm_num
      _ ≤ 256 ^ x.baseNonce.length := Nat.pow_le_pow_right (by decide) hlen
  exact i2osp_inj _ _ _ (by omega) (by omega) h'

/-! ## The counter bound -/

/-- For every sealing AEAD, `maxSeq` is `2^64 - 1`. -/
theorem Suite.maxSeq_seal (k : KemId) (m : Aead) : Suite.maxSeq ⟨k, .seal m⟩ = 2 ^ 64 - 1 := by
  simp [Suite.maxSeq, Suite.Nn]

/-- A context that is well formed for a sealing suite meets `CtxLen`. -/
theorem Ctx.Wf.ctxLen {k : KemId} {m : Aead} {x : Ctx} (h : x.Wf ⟨k, .seal m⟩) : CtxLen m x :=
  ⟨h.1, h.2.1, h.2.2.1⟩

/-! ## One step -/

/-- If `ctxSeal m x aad pt = some (c, x')`, then `x.seq < maxSeq` for the suite with X25519 and
`m`, and `x'` is `x` with the sequence number `x.seq + 1`. -/
theorem ctxSeal_eq_some {m : Aead} {x : Ctx} {aad pt c : List U8} {x' : Ctx}
    (h : ctxSeal m x aad pt = some (c, x')) :
    x.seq < Suite.maxSeq ⟨.x25519, .seal m⟩ ∧ x' = {x with seq := x.seq + 1} := by
  unfold ctxSeal at h
  cases hs : aeadSeal m x.key (computeNonce x) aad pt <;> simp only [hs] at h
  · simp at h
  · split at h
    · simp only [Option.pure_def, Option.bind_eq_bind, Option.bind_some, Option.some.injEq,
        Prod.mk.injEq] at h
      exact ⟨by assumption, h.2.symm⟩
    · simp at h

/-- If `ctxOpen m x aad ct = some (p, x')`, then `x.seq < maxSeq` for the suite with X25519 and
`m`, and `x'` is `x` with the sequence number `x.seq + 1`. -/
theorem ctxOpen_eq_some {m : Aead} {x : Ctx} {aad ct p : List U8} {x' : Ctx}
    (h : ctxOpen m x aad ct = some (p, x')) :
    x.seq < Suite.maxSeq ⟨.x25519, .seal m⟩ ∧ x' = {x with seq := x.seq + 1} := by
  unfold ctxOpen at h
  cases hs : aeadOpen m x.key (computeNonce x) aad ct <;> simp only [hs] at h
  · simp at h
  · split at h
    · simp only [Option.pure_def, Option.bind_eq_bind, Option.bind_some, Option.some.injEq,
        Prod.mk.injEq] at h
      exact ⟨by assumption, h.2.symm⟩
    · simp at h

/-- A step either fails and keeps the context, or succeeds below the limit and increments
the sequence number. -/
theorem ctxStep_cases (m : Aead) (x : Ctx) (op : Op) :
    ctxStep m x op = (none, x) ∨
    ∃ v, ctxStep m x op = (some v, {x with seq := x.seq + 1}) ∧
      x.seq < Suite.maxSeq ⟨.x25519, .seal m⟩ := by
  rcases op with ⟨aad, pt⟩ | ⟨aad, ct⟩
  · simp only [ctxStep]
    cases h : ctxSeal m x aad pt with
    | none => simp
    | some r =>
      obtain ⟨c, x'⟩ := r
      obtain ⟨hlt, rfl⟩ := ctxSeal_eq_some h
      exact .inr ⟨c, rfl, hlt⟩
  · simp only [ctxStep]
    cases h : ctxOpen m x aad ct with
    | none => simp
    | some r =>
      obtain ⟨p, x'⟩ := r
      obtain ⟨hlt, rfl⟩ := ctxOpen_eq_some h
      exact .inr ⟨p, rfl, hlt⟩

/-- A failed step keeps the context. -/
theorem ctxStep_none {m : Aead} {x : Ctx} {op : Op} (h : (ctxStep m x op).1 = none) :
    (ctxStep m x op).2 = x := by
  rcases ctxStep_cases m x op with h' | ⟨v, h', _⟩
  · rw [h']
  · rw [h'] at h; simp at h

/-- A successful step starts below `maxSeq`, increments the sequence number and keeps the
other fields. -/
theorem ctxStep_some {m : Aead} {x : Ctx} {op : Op} {v : List U8}
    (h : (ctxStep m x op).1 = some v) :
    (ctxStep m x op).2 = {x with seq := x.seq + 1} ∧ x.seq < Suite.maxSeq ⟨.x25519, .seal m⟩ := by
  rcases ctxStep_cases m x op with h' | ⟨w, h', hlt⟩ <;> rw [h'] at h ⊢
  · simp at h
  · exact ⟨rfl, hlt⟩

/-- A step changes only the sequence number. -/
theorem ctxStep_eq_seq (m : Aead) (x : Ctx) (op : Op) :
    (ctxStep m x op).2 = {x with seq := (ctxStep m x op).2.seq} := by
  rcases ctxStep_cases m x op with h | ⟨v, h, _⟩ <;> rw [h]

/-- Each step keeps `Ctx.Wf` for a sealing suite. -/
theorem ctxStep_wf {k : KemId} {m : Aead} {x : Ctx} (op : Op) (h : x.Wf ⟨k, .seal m⟩) :
    (ctxStep m x op).2.Wf ⟨k, .seal m⟩ := by
  rcases ctxStep_cases m x op with h' | ⟨v, h', hlt⟩ <;> rw [h']
  · exact h
  · obtain ⟨h1, h2, _, h4⟩ := h
    refine ⟨h1, h2, ?_, h4⟩
    simp only [Suite.maxSeq_seal] at hlt ⊢
    omega

/-- Each step keeps `CtxLen`. -/
theorem ctxStep_ctxLen {m : Aead} {x : Ctx} (op : Op) (h : CtxLen m x) :
    CtxLen m (ctxStep m x op).2 := by
  rcases ctxStep_cases m x op with h' | ⟨v, h', hlt⟩ <;> rw [h']
  · exact h
  · exact ⟨h.1, h.2.1, by simp only at hlt ⊢; omega⟩

/-! ## The counter limit -/

/-- At or above `maxSeq`, a step fails and keeps the context. -/
theorem ctxStep_limit {m : Aead} {x : Ctx} (op : Op)
    (h : Suite.maxSeq ⟨.x25519, .seal m⟩ ≤ x.seq) : ctxStep m x op = (none, x) := by
  rcases ctxStep_cases m x op with h' | ⟨v, h', hlt⟩
  · exact h'
  · omega

/-- At `seq = 2^64 - 1`, a step fails and keeps the context. -/
theorem ctxStep_at_limit {m : Aead} {x : Ctx} (op : Op) (h : x.seq = 2 ^ 64 - 1) :
    ctxStep m x op = (none, x) :=
  ctxStep_limit op (by rw [Suite.maxSeq_seal, h])

/-! ## Runs -/

/-- A run has one output for each operation. -/
@[simp] theorem ctxRun_length (m : Aead) (x : Ctx) (ops : List Op) :
    (ctxRun m x ops).1.length = ops.length := by
  induction ops generalizing x with
  | nil => rfl
  | cons op ops ih => simp [ctxRun, ih]

/-- A run changes only the sequence number. -/
theorem ctxRun_eq_seq (m : Aead) (x : Ctx) (ops : List Op) :
    (ctxRun m x ops).2 = {x with seq := (ctxRun m x ops).2.seq} := by
  induction ops generalizing x with
  | nil => rfl
  | cons op ops ih =>
    simp only [ctxRun]
    rw [ih, ctxStep_eq_seq m x op]

/-- A run keeps `Ctx.Wf` for a sealing suite. -/
theorem ctxRun_wf {k : KemId} {m : Aead} {x : Ctx} (ops : List Op) (h : x.Wf ⟨k, .seal m⟩) :
    (ctxRun m x ops).2.Wf ⟨k, .seal m⟩ := by
  induction ops generalizing x with
  | nil => exact h
  | cons op ops ih => exact ih (ctxStep_wf op h)

/-- A run keeps `CtxLen`. -/
theorem ctxRun_ctxLen {m : Aead} {x : Ctx} (ops : List Op) (h : CtxLen m x) :
    CtxLen m (ctxRun m x ops).2 := by
  induction ops generalizing x with
  | nil => exact h
  | cons op ops ih => exact ih (ctxStep_ctxLen op h)

/-- At or above `maxSeq`, every call of a run fails and the context stays as it was. -/
theorem ctxRun_limit {m : Aead} {x : Ctx} (ops : List Op)
    (h : Suite.maxSeq ⟨.x25519, .seal m⟩ ≤ x.seq) :
    ctxRun m x ops = (ops.map fun _ => none, x) := by
  induction ops with
  | nil => rfl
  | cons op ops ih => simp [ctxRun, ctxStep_limit op h, ih]

end Sim.RefPure
