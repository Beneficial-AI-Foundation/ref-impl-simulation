/-
Copyright (c) 2026 Beneficial AI Foundation. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Beneficial AI Foundation
-/

module

public import Aeneas

/-!
# Shared AEAD model

Shared model of the AEAD algorithms of RFC 9180 §7.3: AES-128-GCM, AES-256-GCM and
ChaCha20-Poly1305. The reference and the real code use this one model.

Opaque: `aeadSeal` and `aeadOpen`. Their types record the 16-byte tag. A ciphertext is
16 bytes longer than its plaintext. Seal can return `none`. The model accepts keys and nonces
of every length. It states no correctness property: nothing says that open inverts seal.

References: RFC 5116 §2, RFC 9180 §4 and §7.3.
-/

@[expose] public section
open Aeneas Aeneas.Std

namespace Shared

/-- The AEAD algorithms of RFC 9180 §7.3 that the model covers: AES-128-GCM, AES-256-GCM and
ChaCha20-Poly1305. -/
inductive Aead | aes128gcm | aes256gcm | chacha20poly1305
deriving DecidableEq, Inhabited

/-- The AEAD function `Seal(key, nonce, aad, pt)` of RFC 9180 §4. It is the authenticated
encryption of RFC 5116 §2.1. A result `some c` has `|c| = |pt| + 16`, tag included. The
result `none` is an encryption failure. -/
opaque aeadSeal : Aead → (key nonce aad pt : List U8) →
  Option {c : List U8 // c.length = pt.length + 16}

/-- The AEAD function `Open(key, nonce, aad, ct)` of RFC 9180 §4. It is the authenticated
decryption of RFC 5116 §2.2. A result `some p` has `|p| + 16 = |ct|`. The result `none` is
the failure `FAIL` of RFC 5116. -/
opaque aeadOpen : Aead → (key nonce aad ct : List U8) →
  Option {p : List U8 // p.length + 16 = ct.length}

end Shared
