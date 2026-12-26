#!/usr/bin/env python3
"""Generate Ref/FunsExternal.lean and Real/FunsExternal.lean from the Aeneas templates
Ref/FunsExternal_Template.lean and Real/FunsExternal_Template.lean.

In each template, the script replaces selected `axiom` blocks with definitions or with
`opaque` declarations, and inserts helper definitions after the `open Ref` or `open Real`
line. On the Ref side, the definitions use the shared HKDF, X25519 and AEAD models in
`Shared/`, and the script adds their imports. On the Real side, they model std functions and
the hpke-rs function `util::xor_bytes`.
All other axioms stay as Aeneas generates them. If a named axiom is not in its template,
the script exits with an error. It also copies Real/TypesExternal_Template.lean to
Real/TypesExternal.lean. In both Real files, it moves the externals of `REAL_PREFIXED` into
the namespace `Real`."""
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
"hacspec_cryptolib.ecdh": '''-- Model: for X25519, the shared model `Shared.x25519`. If `x` or `y` does not have 32 bytes,
-- the call panics, as `from_seq` does in a debug build of hacspec. The other groups are
-- opaque in `Ref.ecdhOther`.
noncomputable def hacspec_cryptolib.ecdh
  (g : hacspec_cryptolib.NamedGroup) (x y : hacspec_lib.Seq Std.U8) :
  Result (core.result.Result (hacspec_lib.Seq Std.U8) Std.U8) :=
  match g with
  | .X25519 =>
    if h : x.b.val.length = 32 ∧ y.b.val.length = 32 then
      ok (.Ok (Ref.seqOfB32 (Shared.x25519 ⟨x.b.val, h.1⟩ ⟨y.b.val, h.2⟩)))
    else fail .panic
  | g => Ref.ecdhOther g x y''',
"hacspec_cryptolib.secret_to_public": '''-- Model: for X25519, the shared model `Shared.x25519` applied to the base point 9. If `x`
-- does not have 32 bytes, the call panics, as `from_seq` does in a debug build of hacspec.
-- The other groups are opaque in `Ref.secretToPublicOther`.
noncomputable def hacspec_cryptolib.secret_to_public
  (g : hacspec_cryptolib.NamedGroup) (x : hacspec_lib.Seq Std.U8) :
  Result (core.result.Result (hacspec_lib.Seq Std.U8) Std.U8) :=
  match g with
  | .X25519 =>
    if h : x.b.val.length = 32 then
      ok (.Ok (Ref.seqOfB32 (Shared.x25519 ⟨x.b.val, h⟩ Shared.x25519Base)))
    else fail .panic
  | g => Ref.secretToPublicOther g x''',
"hacspec_cryptolib.aead_encrypt": '''-- Model: the shared AEAD `Shared.aeadSeal`, for all three algorithms. For AES-256-GCM,
-- hacspec returns `UNSUPPORTED_ALGORITHM`, but the model computes the shared AEAD.
-- The arguments are `k`, `iv`, `msg`, `aad`. If the model returns `none`, the result is
-- `CRYPTO_ERROR`. A key of a length other than `Ref.aeadNk a` or a nonce of a length other
-- than 12 panics.
def hacspec_cryptolib.aead_encrypt
  (a : hacspec_cryptolib.AeadAlgorithm) (k iv msg aad : hacspec_lib.Seq Std.U8) :
  Result (core.result.Result (hacspec_lib.Seq Std.U8) Std.U8) :=
  if k.b.val.length = Ref.aeadNk a ∧ iv.b.val.length = 12 then
    match Shared.aeadSeal (Ref.aeadOf a) k.b.val iv.b.val aad.b.val msg.b.val with
    | some c => do let v ← Ref.seqOfList c.val; ok (.Ok v)
    | none => ok (.Err Ref.CRYPTO_ERROR)
  else fail .panic''',
"hacspec_cryptolib.aead_decrypt": '''-- Model: the shared AEAD `Shared.aeadOpen`, for all three algorithms. The arguments are
-- `k`, `iv`, `ct`, `aad`. If the model returns `none`, the result is `MAC_FAILED`. A key of
-- a length other than `Ref.aeadNk a` or a nonce of a length other than 12 panics. A
-- ciphertext shorter than the 16-byte tag panics, as `ciphertext.len() - 16` does in
-- hacspec for AES-128-GCM and ChaCha20-Poly1305.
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
/-- The error code `HKDF_ERROR` of `hacspec_cryptolib`. The four error codes here have the
values in `hpke-spec/hacspec_cryptolib/src/cryptolib.rs`. -/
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
/-- The key length `Nk` in bytes of each AEAD, from RFC 9180 §7.3. -/
def Ref.aeadNk : hacspec_cryptolib.AeadAlgorithm → Nat
  | .Aes128Gcm => 16
  | .Aes256Gcm => 32
  | .Chacha20Poly1305 => 32

/-- ECDH for the groups other than X25519, as an uninterpreted function.
`Ref.secretToPublicOther` is the same for public-key derivation. Base mode with
DHKEM(X25519, HKDF-SHA256) does not call them. They are `opaque`, not `axiom`, because an
uninterpreted function into an inhabited type needs no axiom. -/
opaque Ref.ecdhOther : hacspec_cryptolib.NamedGroup → hacspec_lib.Seq Std.U8 →
  hacspec_lib.Seq Std.U8 → Result (core.result.Result (hacspec_lib.Seq Std.U8) Std.U8)
opaque Ref.secretToPublicOther : hacspec_cryptolib.NamedGroup → hacspec_lib.Seq Std.U8 →
  Result (core.result.Result (hacspec_lib.Seq Std.U8) Std.U8)

/-- The hash enum of `hacspec_cryptolib` mapped to `Shared.Hash`. The HKDF models below
support SHA-256 only. As in `hacspec_cryptolib`, they return `UNSUPPORTED_ALGORITHM` for
SHA-384 and SHA-512. -/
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
"alloc.string.ToString.Blanket.to_string": '''-- Model: for every `Display` instance, the call returns the unspecified string
-- `Real.fmtString`, as `format!` does. In Rust, `to_string` panics only if `Display::fmt`
-- fails. On the seal and open path the only instance is `Str`, whose `fmt` does not fail.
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
/-- One unspecified string: the value of every `format!` and `to_string` call. Aeneas models
`core::fmt::Arguments` as `Unit`, so the output of `format!` cannot depend on its arguments. -/
opaque Real.fmtString : String
/-- A list as a `Vec`. It panics if the length exceeds `Usize.max`. -/
def Real.vecOfList {T : Type} (l : List T) : Result (alloc.vec.Vec T) :=
  if h : l.length ≤ Usize.max then ok (alloc.vec.Vec.from l h) else fail .panic
'''
# The externals of the `subtle` and `zeroize` crates. The shared dalek library declares the
# same names, so the site, which imports both, needs them in the namespace `Real`. The code of
# `Real/Funs.lean` and `Real/Types.lean` is in that namespace and finds them there.
REAL_PREFIXED = ["subtle.Choice", "Bool.Insts.CoreConvertFromChoice.from",
                 "Slice.Insts.SubtleConstantTimeEq.ct_eq", "U8.Insts.SubtleConstantTimeEq.ct_eq",
                 "zeroize.Zeroize.Blanket.zeroize"]

def prefix_real(path):
    s = (ROOT / path).read_text()
    for name in REAL_PREFIXED:
        s = re.sub(r'^axiom ' + re.escape(name) + r'\b', 'axiom Real.' + name, s, flags=re.M)
    (ROOT / path).write_text(s)

patch("Real/FunsExternal_Template.lean", "Real/FunsExternal.lean", REAL, REAL_PRE)
import shutil
shutil.copy(ROOT / "Real/TypesExternal_Template.lean", ROOT / "Real/TypesExternal.lean")
for f in ["Real/FunsExternal.lean", "Real/TypesExternal.lean"]:
    prefix_real(f)
missing = [n for n in REAL_PREFIXED
           if not any(re.search(r'^axiom Real\.' + re.escape(n) + r'\b',
                                (ROOT / f).read_text(), re.M)
                      for f in ["Real/FunsExternal.lean", "Real/TypesExternal.lean"])]
if missing:
    sys.exit(f"externals not found: {missing}")
