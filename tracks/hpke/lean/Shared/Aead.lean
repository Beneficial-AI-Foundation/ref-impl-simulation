/-
Shared model of the AEAD algorithms of RFC 9180 §7.3. Seal and open are opaque.
The length facts of a 16-byte tag are in the types.
-/
module
public import Aeneas
@[expose] public section
open Aeneas Aeneas.Std

namespace Shared

/-- The AEAD algorithms of track C. -/
inductive Aead | aes128gcm | aes256gcm | chacha20poly1305
deriving DecidableEq, Inhabited

/-- AEAD Seal(key, nonce, aad, pt) (RFC 5116 §2.1). The ciphertext carries a 16-byte tag. -/
opaque aeadSeal : Aead → (key nonce aad pt : List U8) →
  Option {c : List U8 // c.length = pt.length + 16}

/-- AEAD Open(key, nonce, aad, ct) (RFC 5116 §2.2). `none` is the authentication failure. -/
opaque aeadOpen : Aead → (key nonce aad ct : List U8) →
  Option {p : List U8 // p.length + 16 = ct.length}

end Shared
