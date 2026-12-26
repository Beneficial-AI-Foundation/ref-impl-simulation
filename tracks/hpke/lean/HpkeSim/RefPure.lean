/-
Copyright (c) 2026 Beneficial AI Foundation. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Beneficial AI Foundation
-/

module

public import Shared.Hkdf
public import Shared.X25519
public import Shared.Aead

/-!
# Pure form of the hpke-spec reference

The pure form of the hpke-spec reference in base mode, for the suite
DHKEM(X25519, HKDF-SHA256), HKDF-SHA256 and one AEAD of `Shared.Aead`.

These are plain Lean functions over the shared models (`Shared.extract`, `Shared.expandL`,
`Shared.x25519`, `Shared.aeadSeal`, `Shared.aeadOpen`). They are a proof intermediate, not a
reading of RFC 9180. The only reading of RFC 9180 in this project is hpke-spec.

For each layer, one theorem proves that the Aeneas translation of hpke-spec computes the
function here, and a second theorem proves that the translation of hpke-rs computes it. The
relational theorem follows from the two. Its statement uses from this file only `maxInfoLen` and, through `realAead`, the type `AeadId`, for the
single-shot layers and export. The context step and run theorems also use `Ctx.Wf`, `Suite`
and `AeadId` through `SimInv`, and `Op` through `RealOp.spec` and `OpOk`.
The single-shot reference theorems `ref_seal_base_spec` and `ref_open_base_spec` use
`ctxSeal`, `ctxOpen` and `computeNonce` at sequence number 0. The context theorems
`ref_context_s_seal_spec` and `ref_context_r_open_spec` (`Context/RefProofs.lean`) tie them
to hpke-spec at every sequence number.

Design choices:
1. `dh` rejects the all-zero X25519 output on the sender and on the recipient side.
2. `keyScheduleBase` is total: in base mode every Expand length is at most 8160.
3. The sequence number is a natural number with the bound `maxSeq`. hpke-spec and hpke-rs
   keep it in a `u64`, so `maxSeq` is at most `2^64 - 1`.
4. `Suite` carries every KEM identifier and the export-only AEAD. The DHKEM functions are
   for X25519 only.
5. The functions take keys of type `B32`, so malformed keys are outside this file.
6. The export-only AEAD has `Nk = Nn = 0`.
-/

@[expose] public section
open Aeneas Aeneas.Std

open Shared

namespace Sim.RefPure

/-! ## Bytes -/

/-- The byte `n mod 256`. -/
def byte (n : Nat) : U8 := ⟨BitVec.ofNat 8 n⟩

/-- The bytes of a string, one per character: the code point mod 256. For an ASCII string
such as `"HPKE-v1"`, these are its ASCII bytes. -/
def ascii (s : String) : List U8 := s.toList.map (fun c => byte c.toNat)

/-- `I2OSP(n, k)`: the `k`-byte big-endian encoding of `n mod 256^k` (RFC 9180 §3, RFC 8017
§4.1). For `n ≥ 256^k`, RFC 8017 outputs an error, and this function encodes
`n mod 256^k`. -/
def i2osp (n : Nat) : Nat → List U8
  | 0 => []
  | k + 1 => i2osp (n / 256) k ++ [byte n]

/-- `I2OSP(n, k)` has `k` bytes. -/
@[simp] theorem i2osp_length (n k : Nat) : (i2osp n k).length = k := by
  induction k generalizing n with
  | zero => rfl
  | succ k ih => simp [i2osp, ih]

/-- `I2OSP(0, k)` is `k` zero bytes. -/
theorem i2osp_zero (k : Nat) : i2osp 0 k = List.replicate k (byte 0) := by
  induction k with
  | zero => rfl
  | succ k ih => simp [i2osp, ih, List.replicate_succ']

/-- `xor(a, b)` of RFC 9180 §3: the bytewise XOR of `a` and `b`. RFC 9180 defines it only for
inputs of equal length. For unequal lengths, the result has the length of the shorter input. -/
def xorBytes (a b : List U8) : List U8 := List.zipWith (· ^^^ ·) a b

/-! ## Labels -/

/-- `ascii s` has one byte per character of `s`. -/
@[simp] theorem ascii_length (s : String) : (ascii s).length = s.length := by
  simp [ascii, String.length]

/-- The bytes of `"HPKE-v1"` (RFC 9180 §4). -/
theorem ascii_hpkeV1 : ascii "HPKE-v1" = [72#u8, 80#u8, 75#u8, 69#u8, 45#u8, 118#u8, 49#u8] := by
  decide

/-- The bytes of `"HPKE"` (RFC 9180 §5.1). -/
theorem ascii_hpke : ascii "HPKE" = [72#u8, 80#u8, 75#u8, 69#u8] := by
  decide

/-- The bytes of `"KEM"` (RFC 9180 §4.1). -/
theorem ascii_kem : ascii "KEM" = [75#u8, 69#u8, 77#u8] := by
  decide

/-- The bytes of `"dkp_prk"` (RFC 9180 §7.1.3). -/
theorem ascii_dkpPrk : ascii "dkp_prk" = [100#u8, 107#u8, 112#u8, 95#u8, 112#u8, 114#u8, 107#u8] := by
  decide

/-- The bytes of `"sk"` (RFC 9180 §7.1.3). -/
theorem ascii_sk : ascii "sk" = [115#u8, 107#u8] := by
  decide

/-- The bytes of `"eae_prk"` (RFC 9180 §4.1). -/
theorem ascii_eaePrk : ascii "eae_prk" = [101#u8, 97#u8, 101#u8, 95#u8, 112#u8, 114#u8, 107#u8] := by
  decide

/-- The bytes of `"shared_secret"` (RFC 9180 §4.1). -/
theorem ascii_sharedSecret : ascii "shared_secret" = [115#u8, 104#u8, 97#u8, 114#u8, 101#u8, 100#u8, 95#u8, 115#u8, 101#u8, 99#u8, 114#u8, 101#u8, 116#u8] := by
  decide

/-- The bytes of `"psk_id_hash"` (RFC 9180 §5.1). -/
theorem ascii_pskIdHash : ascii "psk_id_hash" = [112#u8, 115#u8, 107#u8, 95#u8, 105#u8, 100#u8, 95#u8, 104#u8, 97#u8, 115#u8, 104#u8] := by
  decide

/-- The bytes of `"info_hash"` (RFC 9180 §5.1). -/
theorem ascii_infoHash : ascii "info_hash" = [105#u8, 110#u8, 102#u8, 111#u8, 95#u8, 104#u8, 97#u8, 115#u8, 104#u8] := by
  decide

/-- The bytes of `"secret"` (RFC 9180 §5.1). -/
theorem ascii_secret : ascii "secret" = [115#u8, 101#u8, 99#u8, 114#u8, 101#u8, 116#u8] := by
  decide

/-- The bytes of `"key"` (RFC 9180 §5.1). -/
theorem ascii_key : ascii "key" = [107#u8, 101#u8, 121#u8] := by
  decide

/-- The bytes of `"base_nonce"` (RFC 9180 §5.1). -/
theorem ascii_baseNonce : ascii "base_nonce" = [98#u8, 97#u8, 115#u8, 101#u8, 95#u8, 110#u8, 111#u8, 110#u8, 99#u8, 101#u8] := by
  decide

/-- The bytes of `"exp"` (RFC 9180 §5.1). -/
theorem ascii_exp : ascii "exp" = [101#u8, 120#u8, 112#u8] := by
  decide

/-- The bytes of `"sec"` (RFC 9180 §5.3). -/
theorem ascii_sec : ascii "sec" = [115#u8, 101#u8, 99#u8] := by
  decide

/-! ## Suite and code points -/

/-- The AEAD identifier: one AEAD of the shared model, or export-only (RFC 9180 §7.3). -/
inductive AeadId | seal (m : Aead) | exportOnly
deriving DecidableEq

/-- The KEM identifiers of RFC 9180 §7.1. Only X25519 has DHKEM functions here. The others
appear only in the suite bytes. -/
inductive KemId | p256 | p384 | p521 | x25519 | x448
deriving DecidableEq

/-- A cipher suite: the KEM `kem` and the AEAD `aead`. The KDF is always HKDF-SHA256, so the
suite has no KDF field. -/
structure Suite where
  kem : KemId
  aead : AeadId
deriving DecidableEq

/-- `Nk`, the AEAD key length in bytes (RFC 9180 §7.3, Table 5). RFC 9180 gives no `Nk` for
the export-only AEAD. Here it is 0, as in hpke-rs. -/
def Suite.Nk (s : Suite) : Nat :=
  match s.aead with
  | .seal .aes128gcm => 16
  | .seal .aes256gcm => 32
  | .seal .chacha20poly1305 => 32
  | .exportOnly => 0

/-- `Nn`, the AEAD nonce length in bytes (RFC 9180 §7.3, Table 5). RFC 9180 gives no `Nn` for
the export-only AEAD. Here it is 0, as in hpke-rs. -/
def Suite.Nn (s : Suite) : Nat :=
  match s.aead with
  | .seal _ => 12
  | .exportOnly => 0

/-- The largest sequence number: `(1 << (8 * Nn)) - 1` (RFC 9180 §5.2), but at most
`2^64 - 1`. hpke-spec (`IncrementSeq`) and hpke-rs keep the counter in a `u64`. RFC 9180 §5.2
allows a shorter counter if it raises an error on overflow. -/
def Suite.maxSeq (s : Suite) : Nat := min (2 ^ (8 * s.Nn) - 1) (2 ^ 64 - 1)

/-- The KEM identifier (RFC 9180 §7.1, Table 2). -/
def KemId.code : KemId → Nat
  | .p256 => 0x0010
  | .p384 => 0x0011
  | .p521 => 0x0012
  | .x25519 => 0x0020
  | .x448 => 0x0021

/-- The AEAD identifier (RFC 9180 §7.3, Table 5). -/
def AeadId.code : AeadId → Nat
  | .seal .aes128gcm => 0x0001
  | .seal .aes256gcm => 0x0002
  | .seal .chacha20poly1305 => 0x0003
  | .exportOnly => 0xFFFF

/-- The KDF identifier of HKDF-SHA256 (RFC 9180 §7.2, Table 3). -/
def kdfCode : Nat := 0x0001

/-- `suite_id = concat("HPKE", I2OSP(kem_id, 2), I2OSP(kdf_id, 2), I2OSP(aead_id, 2))`
(RFC 9180 §5.1). -/
def Suite.id (s : Suite) : List U8 :=
  ascii "HPKE" ++ i2osp s.kem.code 2 ++ i2osp kdfCode 2 ++ i2osp s.aead.code 2

/-- `suite_id = concat("KEM", I2OSP(kem_id, 2))` of DHKEM(X25519, HKDF-SHA256)
(RFC 9180 §4.1). -/
def kemSuiteId : List U8 := ascii "KEM" ++ i2osp KemId.x25519.code 2

/-- The largest `info` length for HKDF-SHA256 (RFC 9180 §7.2.1): `2^61 - 91`. It is the
SHA-256 input limit `2^61 - 1` bytes, minus the 64-byte HMAC block, minus the 26 bytes of
`"HPKE-v1" || suite_id || "info_hash"` in the `info_hash` extraction. -/
def maxInfoLen : Nat := 2 ^ 61 - 91

/-- The KEM suite id of DHKEM(X25519, HKDF-SHA256) is `"KEM" || I2OSP(0x0020, 2)`, the five
bytes `0x4B 0x45 0x4D 0x00 0x20`. -/
theorem kemSuiteId_eq : kemSuiteId = [75#u8, 69#u8, 77#u8, 0#u8, 32#u8] := by
  decide

/-- The suite id of X25519, HKDF-SHA256, ChaCha20-Poly1305 (RFC 9180, test vector A.2). -/
example : Suite.id ⟨.x25519, .seal .chacha20poly1305⟩ =
    [72#u8, 80#u8, 75#u8, 69#u8, 0#u8, 32#u8, 0#u8, 1#u8, 0#u8, 3#u8] := by
  decide

/-! ## Labeled HKDF over SHA-256 (RFC 9180 §4) -/

/-- `LabeledExtract(salt, label, ikm)` of RFC 9180 §4, with the suite id `sid` as an explicit
argument: `Extract(salt, "HPKE-v1" || sid || label || ikm)`, with HKDF-Extract over
SHA-256. -/
def labeledExtract (sid salt label ikm : List U8) : List U8 :=
  (extract .sha256 salt (ascii "HPKE-v1" ++ sid ++ label ++ ikm)).val

/-- `LabeledExpand(prk, label, info, L)` of RFC 9180 §4, with the suite id `sid` as an
explicit argument. For `L ≤ 8160 = 255 · Nh`, it is the `L`-byte string
`Expand(prk, I2OSP(L, 2) || "HPKE-v1" || sid || label || info, L)`, with HKDF-Expand over
SHA-256. -/
def labeledExpand (sid prk label info : List U8) (L : Nat) (hL : L ≤ 8160) :
    {l : List U8 // l.length = L} :=
  expandL .sha256 prk (i2osp L 2 ++ ascii "HPKE-v1" ++ sid ++ label ++ info) L hL

/-- `LabeledExtract(salt, label, ikm)` with the suite id `sid` has 32 bytes, the `Nh` of
HKDF-SHA256. -/
theorem labeledExtract_length (sid salt label ikm : List U8) :
    (labeledExtract sid salt label ikm).length = 32 := by
  simp [labeledExtract, extract_length, hashLen]

/-! ## DHKEM(X25519, HKDF-SHA256) (RFC 9180 §4.1 and §7.1) -/

/-- `DH(skX, pkY)` for X25519 (RFC 9180 §4.1, §7.1). It returns `none` when the X25519 output
is all zero, as RFC 9180 §7.1.4 requires, and that output otherwise. -/
def dh (sk pk : B32) : Option B32 :=
  let z := x25519 sk pk
  if allZero z then none else some z

/-- `pk(skX)`: the public key of a private key (RFC 9180 §4). -/
def pk (sk : B32) : B32 := x25519 sk x25519Base

/-- `DeriveKeyPair(ikm)` for X25519 (RFC 9180 §7.1.3). Returns `(sk, pk)`. -/
def deriveKeyPair (ikm : List U8) : B32 × B32 :=
  let prk := labeledExtract kemSuiteId [] (ascii "dkp_prk") ikm
  let sk : B32 := labeledExpand kemSuiteId prk (ascii "sk") [] 32 (by decide)
  (sk, pk sk)

/-- `ExtractAndExpand(dh, kem_context)` (RFC 9180 §4.1). -/
def extractAndExpand (z : B32) (kemCtx : List U8) : B32 :=
  let prk := labeledExtract kemSuiteId [] (ascii "eae_prk") z.val
  labeledExpand kemSuiteId prk (ascii "shared_secret") kemCtx 32 (by decide)

/-- `Encap(pkR)` of RFC 9180 §4.1, with `GenerateKeyPair()` replaced by
`DeriveKeyPair(ikmE)` for an explicit input `ikmE`. It returns `(shared_secret, enc)`, or
`none` when `DH(skE, pkR)` returns `none`. -/
def encap (pkR : B32) (ikmE : List U8) : Option (B32 × B32) := do
  let (skE, pkE) := deriveKeyPair ikmE
  let z ← dh skE pkR
  pure (extractAndExpand z (pkE.val ++ pkR.val), pkE)

/-- `Decap(enc, skR)` (RFC 9180 §4.1). Returns `shared_secret`. -/
def decap (enc skR : B32) : Option B32 := do
  let z ← dh skR enc
  pure (extractAndExpand z (enc.val ++ (pk skR).val))

/-! ## Key schedule and context, base mode (RFC 9180 §5.1 to §5.2) -/

/-- An encryption context of RFC 9180 §5.1: the AEAD key `key`, the base nonce `baseNonce`,
the sequence number `seq` and the exporter secret `exporter`. -/
structure Ctx where
  key : List U8
  baseNonce : List U8
  seq : Nat
  exporter : List U8

/-- A context `x` is well formed for suite `s` when `key` has `Nk` bytes, `baseNonce` has
`Nn` bytes, `seq ≤ maxSeq` and `exporter` has 32 bytes, the `Nh` of HKDF-SHA256. -/
def Ctx.Wf (s : Suite) (x : Ctx) : Prop :=
  x.key.length = s.Nk ∧ x.baseNonce.length = s.Nn ∧ x.seq ≤ s.maxSeq ∧ x.exporter.length = 32

/-- For every suite `s`, `Nk ≤ 8160`, the largest output length of `LabeledExpand`. -/
theorem Suite.Nk_le (s : Suite) : s.Nk ≤ 8160 := by
  rcases s with ⟨_, _ | _⟩ <;> try rename_i m; cases m
  all_goals simp [Suite.Nk]

/-- For every suite `s`, `Nn ≤ 8160`, the largest output length of `LabeledExpand`. -/
theorem Suite.Nn_le (s : Suite) : s.Nn ≤ 8160 := by
  rcases s with ⟨_, _ | _⟩ <;> simp [Suite.Nn]

/-- `KeySchedule<ROLE>(mode_base, shared_secret, info, default_psk, default_psk_id)` of
RFC 9180 §5.1 for suite `s`, with `psk = psk_id = ""` and `Nh = 32` for HKDF-SHA256. The
result has sequence number 0. The function does not check the length of `info`. -/
def keyScheduleBase (s : Suite) (ss info : List U8) : Ctx :=
  let ksCtx := [0#u8] ++ labeledExtract s.id [] (ascii "psk_id_hash") []
                      ++ labeledExtract s.id [] (ascii "info_hash") info
  let secret := labeledExtract s.id ss (ascii "secret") []
  ⟨(labeledExpand s.id secret (ascii "key") ksCtx s.Nk s.Nk_le).val,
   (labeledExpand s.id secret (ascii "base_nonce") ksCtx s.Nn s.Nn_le).val, 0,
   (labeledExpand s.id secret (ascii "exp") ksCtx 32 (by decide)).val⟩

/-! ## Setup, base mode (RFC 9180 §5.1.1) -/

/-- `SetupBaseS(pkR, info)` (RFC 9180 §5.1.1) for DHKEM(X25519, HKDF-SHA256) and the AEAD
`a`, with the randomness of `Encap` as the explicit input `ikmE`. Returns `(enc, ctx)`. -/
def setupBaseS (a : AeadId) (pkR : B32) (info ikmE : List U8) : Option (B32 × Ctx) := do
  let (ss, enc) ← encap pkR ikmE
  pure (enc, keyScheduleBase ⟨.x25519, a⟩ ss.val info)

/-- `SetupBaseR(enc, skR, info)` (RFC 9180 §5.1.1) for DHKEM(X25519, HKDF-SHA256) and the
AEAD `a`. -/
def setupBaseR (a : AeadId) (enc skR : B32) (info : List U8) : Option Ctx := do
  let ss ← decap enc skR
  pure (keyScheduleBase ⟨.x25519, a⟩ ss.val info)

/-- `ComputeNonce(seq)` (RFC 9180 §5.2). `Nn` is the length of the base nonce. -/
def computeNonce (x : Ctx) : List U8 := xorBytes x.baseNonce (i2osp x.seq x.baseNonce.length)

/-- `ContextS.Seal(aad, pt)` of RFC 9180 §5.2 for the AEAD `m`: seal `pt` under `key` and
`ComputeNonce(seq)`, then `IncrementSeq`. It returns `none` when the AEAD seal fails or when
`seq ≥ maxSeq`. -/
def ctxSeal (m : Aead) (x : Ctx) (aad pt : List U8) : Option (List U8 × Ctx) := do
  let c ← aeadSeal m x.key (computeNonce x) aad pt
  if x.seq < Suite.maxSeq ⟨.x25519, .seal m⟩ then pure (c.val, {x with seq := x.seq + 1})
  else none

/-- `ContextR.Open(aad, ct)` of RFC 9180 §5.2 for the AEAD `m`: open `ct` under `key` and
`ComputeNonce(seq)`, then `IncrementSeq`. It returns `none` when the AEAD open fails or when
`seq ≥ maxSeq`. -/
def ctxOpen (m : Aead) (x : Ctx) (aad ct : List U8) : Option (List U8 × Ctx) := do
  let p ← aeadOpen m x.key (computeNonce x) aad ct
  if x.seq < Suite.maxSeq ⟨.x25519, .seal m⟩ then pure (p.val, {x with seq := x.seq + 1})
  else none

/-- What one seal or open step for the AEAD `m` needs of a context `x`: the key has `Nk`
bytes, the base nonce has 12 bytes and `seq ≤ maxSeq`. Unlike `Ctx.Wf`, it says nothing about
the exporter secret. -/
def CtxLen (m : Aead) (x : Ctx) : Prop :=
  x.key.length = Suite.Nk ⟨.x25519, .seal m⟩ ∧ x.baseNonce.length = 12 ∧
  x.seq ≤ Suite.maxSeq ⟨.x25519, .seal m⟩

/-- One call on a context: `seal aad pt` is `ContextS.Seal(aad, pt)`, and `open_ aad ct` is
`ContextR.Open(aad, ct)` (RFC 9180 §5.2). -/
inductive Op
  | seal (aad pt : List U8)
  | open_ (aad ct : List U8)

/-- One call `op` on the context `x` for the AEAD `m`. It returns the output and the new
context. On `none` the context stays as it was, as in hpke-rs and as RFC 9180 §5.2 asks of a
failed `Open`. -/
def ctxStep (m : Aead) (x : Ctx) : Op → Option (List U8) × Ctx
  | .seal aad pt =>
    match ctxSeal m x aad pt with
    | some (c, x') => (some c, x')
    | none => (none, x)
  | .open_ aad ct =>
    match ctxOpen m x aad ct with
    | some (p, x') => (some p, x')
    | none => (none, x)

/-- The calls `ops` on the context `x` for the AEAD `m`, one after the other. It returns the
output of each call and the last context. A failed call does not stop the run. -/
def ctxRun (m : Aead) (x : Ctx) : List Op → List (Option (List U8)) × Ctx
  | [] => ([], x)
  | op :: ops =>
    let r := ctxStep m x op
    let rs := ctxRun m r.2 ops
    (r.1 :: rs.1, rs.2)

/-- `Context.Export(exporter_context, L)` of RFC 9180 §5.3 for suite `s`:
`LabeledExpand(exporter_secret, "sec", exporter_context, L)`. It returns `none` when
`L > 255 · Nh = 8160`, where HKDF-Expand fails. -/
def ctxExport (s : Suite) (x : Ctx) (expCtx : List U8) (L : Nat) : Option (List U8) :=
  if hL : L ≤ 8160 then some (labeledExpand s.id x.exporter (ascii "sec") expCtx L hL).val
  else none

/-! ## Single-shot API, base mode (RFC 9180 §6.1) -/

/-- `Seal<MODE_BASE>(pkR, info, aad, pt)` (RFC 9180 §6.1), with the randomness of `Encap` as
the explicit input `ikmE`. Returns `(enc, ct)`. -/
def sealBase (m : Aead) (pkR : B32) (info aad pt ikmE : List U8) : Option (B32 × List U8) := do
  let (ss, enc) ← encap pkR ikmE
  let (ct, _) ← ctxSeal m (keyScheduleBase ⟨.x25519, .seal m⟩ ss.val info) aad pt
  pure (enc, ct)

/-- `Open<MODE_BASE>(enc, skR, info, aad, ct)` (RFC 9180 §6.1). -/
def openBase (m : Aead) (enc skR : B32) (info aad ct : List U8) : Option (List U8) := do
  let ss ← decap enc skR
  let (pt, _) ← ctxOpen m (keyScheduleBase ⟨.x25519, .seal m⟩ ss.val info) aad ct
  pure pt

/-! ## Lemmas -/

/-- The base-mode key schedule gives a well-formed context at sequence number 0. -/
theorem keyScheduleBase_wf (s : Suite) (ss info : List U8) :
    (keyScheduleBase s ss info).Wf s ∧ (keyScheduleBase s ss info).seq = 0 := by
  simp [keyScheduleBase, Ctx.Wf, (labeledExpand _ _ _ _ _ _).property]

/-- For every byte `b`, `b ⊕ 0 = b`. -/
theorem byte_zero_xor (b : U8) : b ^^^ byte 0 = b := by
  cases b; simp only [byte, HXor.hXor, UScalar.xor, UScalar.mk.injEq]; exact BitVec.xor_zero

/-- At sequence number 0 the nonce is the base nonce. -/
theorem computeNonce_zero (x : Ctx) (h : x.seq = 0) : computeNonce x = x.baseNonce := by
  simp only [computeNonce, h, i2osp_zero, xorBytes]
  generalize x.baseNonce = l
  induction l with
  | nil => rfl
  | cons b l ih => simp [List.replicate_succ, byte_zero_xor, ih]

end Sim.RefPure
