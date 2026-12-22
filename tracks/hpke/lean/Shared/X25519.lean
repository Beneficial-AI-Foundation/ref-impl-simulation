/-
Shared model of X25519 (RFC 7748), for DHKEM(X25519, HKDF-SHA256) of RFC 9180.
The scalar multiplication is opaque: track C does not prove X25519 itself.
-/
module
public import Aeneas
@[expose] public section
open Aeneas Aeneas.Std

namespace Shared

/-- A 32-byte string: an X25519 scalar, u-coordinate, or shared secret. -/
abbrev B32 := {l : List U8 // l.length = 32}

/-- The u-coordinate 9 of the X25519 base point, little-endian (RFC 7748 §4.1). -/
def x25519Base : B32 := ⟨9#u8 :: List.replicate 31 0#u8, by simp⟩

/-- Needed by `opaque x25519`. -/
instance : Inhabited B32 := ⟨x25519Base⟩

/-- X25519(scalar, u-coordinate) (RFC 7748 §5). Opaque. -/
opaque x25519 : B32 → B32 → B32

/-- The all-zero output that RFC 9180 §7.1.4 tells a recipient to reject. -/
def allZero (l : B32) : Bool := decide (l.val = List.replicate 32 0#u8)

end Shared
