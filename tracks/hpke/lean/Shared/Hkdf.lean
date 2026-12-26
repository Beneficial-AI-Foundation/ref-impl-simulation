/-
Copyright (c) 2026 Beneficial AI Foundation. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Beneficial AI Foundation
-/

module

public import Aeneas

/-!
# Shared HKDF model

Shared model of HKDF (RFC 5869) over HMAC (RFC 2104) for SHA-256, SHA-384 and SHA-512.
The reference and the real code use this one model. `Ref/FunsExternal.lean` defines the
hacspec functions `hkdf_extract` and `hkdf_expand` from it. The premises in `HpkeSim/Kdf/Defs.lean`
say that the HKDF of the hpke-rs provider computes it.

Opaque: `hmacBlock`, HMAC on a normalised key, and `longKey`, the normalised key of a key
longer than the block length `B`. The model does not define HMAC from the hash.
Defined: the key padding of RFC 2104 step 1 (`normKey`), HKDF-Extract (`extract`) and
HKDF-Expand (`expand`, `expandL`).

Limits: the model has no input-length limit of SHA-2. HMAC accepts messages of every length.

References: RFC 2104 §2, RFC 5869 §2.2 and §2.3.
-/

@[expose] public section
open Aeneas Aeneas.Std

namespace Shared

inductive Hash | sha256 | sha384 | sha512
deriving DecidableEq, Inhabited

/-- Block length B of the hash, in bytes (RFC 2104). -/
def blockLen : Hash → Nat
  | .sha256 => 64
  | .sha384 => 128
  | .sha512 => 128

instance : Inhabited (alloc.vec.Vec U8) := ⟨alloc.vec.Vec.new U8⟩

/-- The normalised HMAC key for a key `K` longer than `B` bytes. RFC 2104 step 1 defines it as
`H(K)` padded with zero bytes to `B` bytes. The type does not record its length. -/
opaque longKey : Hash → List U8 → List U8

/-- The HMAC key `K'` of RFC 2104 step 1. A key `K` of at most `B` bytes is padded on the right
with zero bytes to `B` bytes. A longer key gives `longKey h K`. -/
def normKey (h : Hash) (k : List U8) : List U8 :=
  if k.length ≤ blockLen h then k ++ List.replicate (blockLen h - k.length) 0#u8
  else longKey h k

/-- The output length `HashLen` of the hash, in bytes (RFC 5869). -/
def hashLen : Hash → Nat
  | .sha256 => 32
  | .sha384 => 48
  | .sha512 => 64

instance (h : Hash) : Inhabited {l : List U8 // l.length = hashLen h} :=
  ⟨⟨List.replicate (hashLen h) 0#u8, by simp⟩⟩

/-- `HMAC(K', text)` for a normalised key `K'` (see `normKey`). It returns a tag of `HashLen`
bytes. -/
opaque hmacBlock : (h : Hash) → List U8 → List U8 → {l : List U8 // l.length = hashLen h}

/-- For every hash `h`, `HashLen` is at most `Usize.max`. -/
theorem hashLen_le (h : Hash) : hashLen h ≤ Usize.max := by
  have : (64 : Nat) ≤ Usize.max := by scalar_tac
  cases h <;> simp [hashLen] <;> omega

/-- HKDF-Extract(salt, ikm) = HMAC(salt, ikm). -/
def extract (h : Hash) (salt ikm : List U8) : alloc.vec.Vec U8 :=
  alloc.vec.Vec.from (hmacBlock h (normKey h salt) ikm).val
    (by rw [(hmacBlock h (normKey h salt) ikm).property]; exact hashLen_le h)

/-- `extract h salt ikm` has `HashLen` bytes. -/
theorem extract_length (h : Hash) (salt ikm : List U8) : (extract h salt ikm).val.length = hashLen h := by
  simp [extract, (hmacBlock h (normKey h salt) ikm).property]

/-- The `n` blocks `T(i) ‖ … ‖ T(i+n-1)` of HKDF-Expand (RFC 5869 §2.3), where `prev` is
`T(i-1)` and
```text
T(j) = HMAC(key, T(j-1) ‖ info ‖ j)
```
with `j` as one octet, taken mod 256. `key` is used as the normalised HMAC key `K'`. -/
def expandBlocks (h : Hash) (key info : List U8) : Nat → Nat → List U8 → List U8
  | 0, _, _ => []
  | n + 1, i, prev =>
    let t := (hmacBlock h key (prev ++ info ++ [@UScalar.mk UScalarTy.U8 (BitVec.ofNat 8 i)])).val
    t ++ expandBlocks h key info n (i + 1) t

/-- Let `L ≤ 255 · HashLen`. Then for every list `l`, `l.take L` has at most `Usize.max`
elements. -/
theorem expand_bound (h : Hash) (L : Nat) (hL : L ≤ 255 * hashLen h) (l : List U8) :
    (l.take L).length ≤ Usize.max := by
  have : (255 * 64 : Nat) ≤ Usize.max := by scalar_tac
  have : hashLen h ≤ 64 := by cases h <;> simp [hashLen]
  have := List.length_take_le L l
  omega

/-- HKDF-Expand(PRK, info, L) of RFC 5869 §2.3, with `HashLen = hashLen h`. If
`L > 255 · HashLen`, it returns `none`. Otherwise it returns the first `L` bytes of
`T(1) ‖ … ‖ T(N)`, where `N = ⌈L / HashLen⌉` and `T(0)` is empty. -/
def expand (h : Hash) (prk info : List U8) (L : Nat) : Option (alloc.vec.Vec U8) :=
  if hL : L ≤ 255 * hashLen h then
    some (alloc.vec.Vec.from
      ((expandBlocks h (normKey h prk) info ((L + hashLen h - 1) / hashLen h) 1 []).take L)
      (expand_bound h L hL _))
  else none

/-- If `L ≤ 255 · HashLen`, the bound of RFC 5869 §2.3, then `expand` does not return
`none`. -/
theorem expand_ne_none (h : Hash) (prk info : List U8) (L : Nat) (hL : L ≤ 255 * hashLen h) :
    expand h prk info L ≠ none := by
  simp [expand, hL]

/-- The salt `[0x00]` and the empty salt give the same HMAC key, hence the same PRK. -/
theorem extract_salt_zero (h : Hash) (ikm : List U8) :
    extract h [0#u8] ikm = extract h [] ikm := by
  cases h <;> simp [extract, normKey, blockLen, List.replicate_succ]

/-- `expandBlocks` with `n` blocks returns `n · HashLen` bytes, for every start index and
every `prev`. -/
theorem expandBlocks_length (h : Hash) (key info : List U8) (n i : Nat) (prev : List U8) :
    (expandBlocks h key info n i prev).length = n * hashLen h := by
  induction n generalizing i prev with
  | zero => simp [expandBlocks]
  | succ n ih =>
    simp only [expandBlocks, List.length_append, ih, (hmacBlock _ _ _).property]
    rw [Nat.succ_mul, Nat.add_comm]

/-- The `⌈L / HashLen⌉` blocks of HKDF-Expand give at least `L` bytes. -/
theorem le_expandBlocks_length (h : Hash) (key info : List U8) (L : Nat) (prev : List U8) :
    L ≤ (expandBlocks h key info ((L + hashLen h - 1) / hashLen h) 1 prev).length := by
  rw [expandBlocks_length]
  cases h <;> simp only [hashLen] <;> omega

/-- HKDF-Expand(PRK, info, L) of RFC 5869 §2.3 for `L ≤ 255 · HashLen`, with the bound as an
argument. It returns the first `L` bytes of `T(1) ‖ … ‖ T(N)` with `N = ⌈L / HashLen⌉`. The
type records that the output has `L` bytes. -/
def expandL (h : Hash) (prk info : List U8) (L : Nat) (_hL : L ≤ 255 * hashLen h) :
    {l : List U8 // l.length = L} :=
  ⟨(expandBlocks h (normKey h prk) info ((L + hashLen h - 1) / hashLen h) 1 []).take L, by
    rw [List.length_take]; exact Nat.min_eq_left (le_expandBlocks_length h _ _ L [])⟩

/-- If `L ≤ 255 · HashLen`, then `expand` returns `some` of the bytes of `expandL`. -/
theorem expand_eq_expandL (h : Hash) (prk info : List U8) (L : Nat) (hL : L ≤ 255 * hashLen h) :
    (expand h prk info L).map (·.val) = some (expandL h prk info L hL).val := by
  simp [expand, expandL, hL, alloc.vec.Vec.from_val]

end Shared
