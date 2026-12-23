/-
Copyright (c) 2026 Beneficial AI Foundation. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Beneficial AI Foundation
-/

module

public import Aeneas

/-!
# Shared X25519 model

Shared model of X25519 (RFC 7748 §5) for DHKEM(X25519, HKDF-SHA256) of RFC 9180 §7.1.
The reference and the real code use this one model.

Opaque: the function `x25519` on 32-byte strings. Track C does not prove X25519 itself.
The model states no curve arithmetic, no scalar clamping and no Diffie-Hellman property.
Defined: the type `B32` of 32-byte strings, the base point `x25519Base` and the all-zero
check `allZero`.

References: RFC 7748 §4.1 and §5, RFC 9180 §7.1.4.
-/

@[expose] public section
open Aeneas Aeneas.Std

namespace Shared

/-- A 32-byte string: an X25519 scalar, u-coordinate, or shared secret. -/
abbrev B32 := {l : List U8 // l.length = 32}

/-- The u-coordinate 9 of the X25519 base point, little-endian (RFC 7748 §4.1). -/
def x25519Base : B32 := ⟨9#u8 :: List.replicate 31 0#u8, by simp⟩

instance : Inhabited B32 := ⟨x25519Base⟩

/-- The function `X25519(k, u)` of RFC 7748 §5 on a 32-byte scalar `k` and a 32-byte
u-coordinate `u`. It returns a 32-byte u-coordinate. -/
opaque x25519 : B32 → B32 → B32

/-- `allZero l` is `true` if and only if `l` is 32 zero bytes. RFC 9180 §7.1.4 requires a
recipient to abort when the X25519 output is all zero. -/
def allZero (l : B32) : Bool := decide (l.val = List.replicate 32 0#u8)

end Shared
