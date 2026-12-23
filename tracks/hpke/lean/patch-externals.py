#!/usr/bin/env python3
"""Turn FunsExternal_Template.lean into FunsExternal.lean.
Replaces selected `axiom` blocks with definitions (shared HKDF model, std models) or with
`opaque` declarations. All other axioms stay as generated."""
import re, sys, pathlib

ROOT = pathlib.Path(__file__).parent

REF = {
"hacspec_cryptolib.hkdf_extract": '''def hacspec_cryptolib.hkdf_extract
  (ha : hacspec_cryptolib.HashAlgorithm) (k salt : hacspec_lib.Seq Std.U8) :
  Result (core.result.Result (hacspec_lib.Seq Std.U8) Std.U8) :=
  match ha with
  | .SHA256 => ok (.Ok { b := Shared.extract .sha256 salt.b.val k.b.val })
  | _ => ok (.Err Ref.UNSUPPORTED_ALGORITHM)''',
"hacspec_cryptolib.hkdf_expand": '''def hacspec_cryptolib.hkdf_expand
  (ha : hacspec_cryptolib.HashAlgorithm) (k info : hacspec_lib.Seq Std.U8) (len : Std.Usize) :
  Result (core.result.Result (hacspec_lib.Seq Std.U8) Std.U8) :=
  match ha with
  | .SHA256 =>
    ok (match Shared.expand .sha256 k.b.val info.b.val len.val with
        | some v => .Ok { b := v }
        | none => .Err Ref.HKDF_ERROR)
  | _ => ok (.Err Ref.UNSUPPORTED_ALGORITHM)''',
}
REF.update({
"hacspec_cryptolib.ecdh": '''-- Model: X25519 is the shared model. Keys of another length panic (`from_seq` indexes
-- out of range). The other groups stay opaque in `Ref.ecdhOther`.
noncomputable def hacspec_cryptolib.ecdh
  (g : hacspec_cryptolib.NamedGroup) (x y : hacspec_lib.Seq Std.U8) :
  Result (core.result.Result (hacspec_lib.Seq Std.U8) Std.U8) :=
  match g with
  | .X25519 =>
    if h : x.b.val.length = 32 ∧ y.b.val.length = 32 then
      ok (.Ok (Ref.seqOfB32 (Shared.x25519 ⟨x.b.val, h.1⟩ ⟨y.b.val, h.2⟩)))
    else fail .panic
  | g => Ref.ecdhOther g x y''',
"hacspec_cryptolib.secret_to_public": '''-- Model: X25519 is the shared model with the base point 9. The other groups stay opaque.
noncomputable def hacspec_cryptolib.secret_to_public
  (g : hacspec_cryptolib.NamedGroup) (x : hacspec_lib.Seq Std.U8) :
  Result (core.result.Result (hacspec_lib.Seq Std.U8) Std.U8) :=
  match g with
  | .X25519 =>
    if h : x.b.val.length = 32 then
      ok (.Ok (Ref.seqOfB32 (Shared.x25519 ⟨x.b.val, h⟩ Shared.x25519Base)))
    else fail .panic
  | g => Ref.secretToPublicOther g x''',
"hacspec_cryptolib.aead_encrypt": '''-- Model: the shared AEAD, for all three algorithms (hacspec itself has no AES-256-GCM).
-- The arguments are `k`, `iv`, `msg`, `aad`. Keys and nonces of another length panic.
def hacspec_cryptolib.aead_encrypt
  (a : hacspec_cryptolib.AeadAlgorithm) (k iv msg aad : hacspec_lib.Seq Std.U8) :
  Result (core.result.Result (hacspec_lib.Seq Std.U8) Std.U8) :=
  if k.b.val.length = Ref.aeadNk a ∧ iv.b.val.length = 12 then
    match Shared.aeadSeal (Ref.aeadOf a) k.b.val iv.b.val aad.b.val msg.b.val with
    | some c => do let v ← Ref.seqOfList c.val; ok (.Ok v)
    | none => ok (.Err Ref.CRYPTO_ERROR)
  else fail .panic''',
"hacspec_cryptolib.aead_decrypt": '''-- Model: the shared AEAD. The arguments are `k`, `iv`, `ct`, `aad`. A failure of the
-- model is `MAC_FAILED`. Keys and nonces of another length panic. A ciphertext shorter
-- than the 16-byte tag panics, as `ciphertext.len() - 16` does in hacspec.
def hacspec_cryptolib.aead_decrypt
  (a : hacspec_cryptolib.AeadAlgorithm) (k iv ct aad : hacspec_lib.Seq Std.U8) :
  Result (core.result.Result (hacspec_lib.Seq Std.U8) Std.U8) :=
  if ct.b.val.length < 16 then fail .panic else
  if k.b.val.length = Ref.aeadNk a ∧ iv.b.val.length = 12 then
    match Shared.aeadOpen (Ref.aeadOf a) k.b.val iv.b.val aad.b.val ct.b.val with
    | some p => do let v ← Ref.seqOfList p.val; ok (.Ok v)
    | none => ok (.Err Ref.MAC_FAILED)
  else fail .panic''',
})

REF_PRE = '''
/-- Error codes of `hacspec_cryptolib` (`hpke-spec/hacspec_cryptolib/src/cryptolib.rs`). -/
def Ref.HKDF_ERROR : Std.U8 := 2#u8
def Ref.UNSUPPORTED_ALGORITHM : Std.U8 := 6#u8
def Ref.CRYPTO_ERROR : Std.U8 := 1#u8
def Ref.MAC_FAILED : Std.U8 := 5#u8

/-- A list as a `Seq`. It panics if the length exceeds `Usize.max`. -/
def Ref.seqOfList (l : List Std.U8) : Result (hacspec_lib.Seq Std.U8) :=
  if h : l.length ≤ Usize.max then ok { b := alloc.vec.Vec.from l h } else fail .panic
/-- A 32-byte value as a `Seq`. -/
def Ref.seqOfB32 (l : Shared.B32) : hacspec_lib.Seq Std.U8 :=
  { b := alloc.vec.Vec.from l.val (by rw [l.property]; scalar_tac) }

/-- The reference AEAD enum mapped to the shared model. -/
def Ref.aeadOf : hacspec_cryptolib.AeadAlgorithm → Shared.Aead
  | .Aes128Gcm => .aes128gcm
  | .Aes256Gcm => .aes256gcm
  | .Chacha20Poly1305 => .chacha20poly1305
/-- The key length of each AEAD (RFC 9180, 7.3). -/
def Ref.aeadNk : hacspec_cryptolib.AeadAlgorithm → Nat
  | .Aes128Gcm => 16
  | .Aes256Gcm => 32
  | .Chacha20Poly1305 => 32

/-- ECDH and public-key derivation for the groups other than X25519. These stay opaque:
base mode with DHKEM(X25519, HKDF-SHA256) does not reach them. `opaque`, not `axiom`: an
uninterpreted function of an inhabited type needs no axiom. -/
opaque Ref.ecdhOther : hacspec_cryptolib.NamedGroup → hacspec_lib.Seq Std.U8 →
  hacspec_lib.Seq Std.U8 → Result (core.result.Result (hacspec_lib.Seq Std.U8) Std.U8)
opaque Ref.secretToPublicOther : hacspec_cryptolib.NamedGroup → hacspec_lib.Seq Std.U8 →
  Result (core.result.Result (hacspec_lib.Seq Std.U8) Std.U8)

/-- The reference hash enum mapped to the shared model. As in the original
`hacspec_cryptolib`, the HKDF functions support SHA-256 only and return
`UNSUPPORTED_ALGORITHM` for SHA-384 and SHA-512. -/
def Ref.hashOf : hacspec_cryptolib.HashAlgorithm → Shared.Hash
  | .SHA256 => .sha256
  | .SHA384 => .sha384
  | .SHA512 => .sha512
'''

REF.update({
"hacspec_cryptolib.valid_private_key": '''-- Model: opaque. Only `DeriveKeyPair` for the NIST curves calls it, not X25519.
opaque hacspec_cryptolib.valid_private_key
  : hacspec_cryptolib.NamedGroup → hacspec_lib.Seq Std.U8 → Result Bool''',
"hacspec_cryptolib.parse_public_key": '''-- Model: opaque. Only `DeserializePublicKey` for the NIST curves calls it, not X25519.
opaque hacspec_cryptolib.parse_public_key
  : hacspec_cryptolib.NamedGroup → hacspec_lib.Seq Std.U8 →
    Result (core.result.Result (hacspec_lib.Seq Std.U8) Std.U8)''',
})

REAL = {
"Shared0T.Insts.CoreBorrowBorrow.borrow": '''def Shared0T.Insts.CoreBorrowBorrow.borrow {T : Type} (x : T) : Result T := ok x''',
"core.hint.must_use": '''def core.hint.must_use {T : Type} (x : T) : Result T := ok x''',
"alloc.fmt.format": '''def alloc.fmt.format (_ : core.fmt.Arguments) : Result String := ok Real.fmtString''',
"core.str.Str.as_bytes": '''def core.str.Str.as_bytes (s : Str) : Result (Slice Std.U8) := ok s''',
"alloc.slice.Slice.join": '''def alloc.slice.Slice.join
  {T : Type} {Separator : Type} {Clause0_Output : Type}
  (inst : alloc.slice.Join (Slice T) Separator Clause0_Output)
  (v : Slice T) (sep : Separator) : Result Clause0_Output :=
  inst.join v sep''',
"Slice.Insts.AllocSliceJoinShared0SliceVec.join": '''def Slice.Insts.AllocSliceJoinShared0SliceVec.join
  {T : Type} {V : Type} (cl : core.clone.Clone T)
  (bor : core.borrow.Borrow V (Slice T)) (vs : Slice V) (sep : Slice T) :
  Result (alloc.vec.Vec T) := do
  let parts ← List.mapM bor.borrow vs.val
  let flat := List.intercalate sep.val (parts.map (·.val))
  let flat' ← List.clone cl.clone flat
  Real.vecOfList flat'.val''',
"core.option.Option.unwrap_or_default": '''def core.option.Option.unwrap_or_default
  {T : Type} (defaultDefaultInst : core.default.Default T) :
  Option T → Result T
  | some x => ok x
  | none => defaultDefaultInst.default''',
"Shared0Slice.Insts.CoreDefaultDefault.default": '''def Shared0Slice.Insts.CoreDefaultDefault.default
  (T : Type) : Result (Slice T) := ok (Slice.new T)''',
"alloc.vec.Vec.as_slice": '''def alloc.vec.Vec.as_slice
  {T : Type} (A : Type) (v : alloc.vec.Vec T) : Result (Slice T) := ok (alloc.vec.Vec.deref v)''',
"alloc.string.ToString.Blanket.to_string": '''-- Model: total for every `Display` instance, one unspecified string, as for `format!`.
-- In Rust, `to_string` panics only if `Display::fmt` fails. On the seal and open path the
-- only instance is `Str`, whose `fmt` does not fail.
def alloc.string.ToString.Blanket.to_string
  {T : Type} (corefmtDisplayInst : core.fmt.Display T) (_ : T) : Result String :=
  ok Real.fmtString''',
"util.xor_bytes": '''-- Model: `assert_eq!(a.len(), b.len())`, then the byte-wise xor.
def util.xor_bytes (a b : Slice Std.U8) : Result (alloc.vec.Vec Std.U8) :=
  if a.val.length = b.val.length then Real.vecOfList (List.zipWith (· ^^^ ·) a.val b.val)
  else fail .panic''',
}

def patch(tmpl, out, table, pre="", extra_imports=()):
    s = (ROOT / tmpl).read_text()
    for name, d in table.items():
        pat = re.compile(r'axiom ' + re.escape(name) + r'\b[\s\S]*?(?=\n\n|\Z)')
        s, n = pat.subn(lambda m: d, s, count=1)
        if n != 1:
            sys.exit(f"{tmpl}: axiom {name} not found")
    for imp in extra_imports:
        s = s.replace("public import Aeneas\n", f"public import Aeneas\npublic import {imp}\n", 1)
    if pre:
        s = re.sub(r'(\nopen (Ref|Real)\n)', lambda m: m.group(1) + pre, s, count=1)
    (ROOT / out).write_text(s)

patch("Ref/FunsExternal_Template.lean", "Ref/FunsExternal.lean", REF, REF_PRE, ["Shared.Hkdf", "Shared.X25519", "Shared.Aead"])
REAL_PRE = '''
/-- Aeneas models `core::fmt::Arguments` as `Unit`, so `format!` output carries no information.
We model it as total, returning one unspecified string. -/
opaque Real.fmtString : String
/-- A list as a `Vec`. It panics if the length exceeds `Usize.max`. -/
def Real.vecOfList {T : Type} (l : List T) : Result (alloc.vec.Vec T) :=
  if h : l.length ≤ Usize.max then ok (alloc.vec.Vec.from l h) else fail .panic
'''
patch("Real/FunsExternal_Template.lean", "Real/FunsExternal.lean", REAL, REAL_PRE)
import shutil
shutil.copy(ROOT / "Real/TypesExternal_Template.lean", ROOT / "Real/TypesExternal.lean")
