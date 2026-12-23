/-
The pure form of the hpke-spec reference in base mode, for the suite
DHKEM(X25519, HKDF-SHA256), HKDF-SHA256 and one AEAD of `Shared.Aead`.

These are plain Lean functions over the shared models (`Shared.extract`, `Shared.expandL`,
`Shared.x25519`, `Shared.aeadSeal`, `Shared.aeadOpen`). They are a proof intermediate, not a
reading of RFC 9180. The only reading of RFC 9180 in this project is hpke-spec.

For each layer, one theorem proves that the Aeneas translation of hpke-spec computes the
function here, and a second theorem proves that the translation of hpke-rs computes it.
The relational theorem follows from the two. If a function here differs from hpke-spec,
the reference theorem fails. So the relational theorems do not trust this file.

`keyScheduleBase`, `encap`, `decap`, `setupBaseS`, `setupBaseR`, `sealBase`, `openBase`
and the functions that they call have a reference theorem (`ref_key_schedule_base_spec`,
`ref_encap_spec`, `ref_decap_spec`, `ref_setup_base_s_spec`, `ref_setup_base_r_spec`,
`ref_seal_base_spec`, `ref_open_base_spec`). These theorems use `ctxSeal`, `ctxOpen` and
`computeNonce` at sequence number 0 only. At other sequence numbers nothing ties them to
hpke-spec. The RFC sections in the docstrings help to find the matching hpke-spec
function.

Design rules:
1. `dh` rejects the all-zero X25519 output on the sender and on the recipient side.
2. `keyScheduleBase` is total: in base mode every Expand length is at most 8160.
3. The sequence number is a natural number with the bound `maxSeq`. hpke-spec and hpke-rs
   keep it in a `u64`, so `maxSeq` is also at most `2^64 - 1`.
4. `Suite` carries every KEM identifier and the export-only AEAD. The DHKEM functions are
   for X25519 only.
5. Malformed keys are outside this file: the functions take `B32`.
6. The export-only AEAD has `Nk = Nn = 0`.
-/
module
public import Shared.Hkdf
public import Shared.X25519
public import Shared.Aead
@[expose] public section
open Aeneas Aeneas.Std

open Shared

namespace Sim.RefPure

/-! ## Bytes -/

/-- The byte `n mod 256`. -/
def byte (n : Nat) : U8 := ⟨BitVec.ofNat 8 n⟩

/-- The ASCII bytes of a string literal, such as `"HPKE-v1"`. -/
def ascii (s : String) : List U8 := s.toList.map (fun c => byte c.toNat)

/-- `I2OSP(n, k)`: the `k`-byte big-endian encoding of `n mod 256^k` (RFC 9180 §3, RFC 8017
§4.1). Callers keep `n < 256^k`. -/
def i2osp (n : Nat) : Nat → List U8
  | 0 => []
  | k + 1 => i2osp (n / 256) k ++ [byte n]

@[simp] theorem i2osp_length (n k : Nat) : (i2osp n k).length = k := by
  induction k generalizing n with
  | zero => rfl
  | succ k ih => simp [i2osp, ih]

theorem i2osp_zero (k : Nat) : i2osp 0 k = List.replicate k (byte 0) := by
  induction k with
  | zero => rfl
  | succ k ih => simp [i2osp, ih, List.replicate_succ']

/-- `xor(a, b)`: the bytewise XOR of two strings of the same length (RFC 9180 §5.2). -/
def xorBytes (a b : List U8) : List U8 := List.zipWith (· ^^^ ·) a b

/-! ## Labels -/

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

/-! ## Suite and code points -/

/-- The AEAD identifier: one AEAD of the shared model, or export-only (RFC 9180 §7.3). -/
inductive AeadId | seal (m : Aead) | exportOnly
deriving DecidableEq

/-- The KEM identifiers of RFC 9180 §7.1. Only X25519 has DHKEM functions here. The others
appear only in the suite bytes. -/
inductive KemId | p256 | p384 | p521 | x25519 | x448
deriving DecidableEq

/-- A cipher suite. The KDF is always HKDF-SHA256. -/
structure Suite where
  kem : KemId
  aead : AeadId
deriving DecidableEq

/-- `Nk`, the AEAD key length (RFC 9180 §7.3). 0 for export-only (rule 6). -/
def Suite.Nk (s : Suite) : Nat :=
  match s.aead with
  | .seal .aes128gcm => 16
  | .seal .aes256gcm => 32
  | .seal .chacha20poly1305 => 32
  | .exportOnly => 0

/-- `Nn`, the AEAD nonce length (RFC 9180 §7.3). 0 for export-only (rule 6). -/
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

/-- The largest `info` length that keeps the `info_hash` extraction under the HMAC-SHA256
input limit: `2^61 - 65 - 26` (RFC 9180 §7.2.1). -/
def maxInfoLen : Nat := 2 ^ 61 - 91

/-- The KEM suite id of DHKEM(X25519, HKDF-SHA256) is `"KEM" ‖ 0x00 0x20`. -/
theorem kemSuiteId_eq : kemSuiteId = [75#u8, 69#u8, 77#u8, 0#u8, 32#u8] := by
  decide

/-- The suite id of X25519, HKDF-SHA256, ChaCha20-Poly1305 (RFC 9180, test vector A.2). -/
example : Suite.id ⟨.x25519, .seal .chacha20poly1305⟩ =
    [72#u8, 80#u8, 75#u8, 69#u8, 0#u8, 32#u8, 0#u8, 1#u8, 0#u8, 3#u8] := by
  decide

/-! ## Labeled HKDF over SHA-256 (RFC 9180 §4) -/

/-- `LabeledExtract(salt, label, ikm)` (RFC 9180 §4). -/
def labeledExtract (sid salt label ikm : List U8) : List U8 :=
  (extract .sha256 salt (ascii "HPKE-v1" ++ sid ++ label ++ ikm)).val

/-- `LabeledExpand(prk, label, info, L)` (RFC 9180 §4). The bound `L ≤ 255 * Nh` is in the
type. -/
def labeledExpand (sid prk label info : List U8) (L : Nat) (hL : L ≤ 8160) :
    {l : List U8 // l.length = L} :=
  expandL .sha256 prk (i2osp L 2 ++ ascii "HPKE-v1" ++ sid ++ label ++ info) L hL

theorem labeledExtract_length (sid salt label ikm : List U8) :
    (labeledExtract sid salt label ikm).length = 32 := by
  simp [labeledExtract, extract_length, hashLen]

/-! ## DHKEM(X25519, HKDF-SHA256) (RFC 9180 §4.1 and §7.1) -/

/-- `DH(skX, pkY)` (RFC 9180 §4.1, §7.1). It fails on the all-zero output (§7.1.4, rule 1). -/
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

/-- `Encap(pkR)` (RFC 9180 §4.1), with the randomness of `GenerateKeyPair` as the explicit
input `ikmE`. Returns `(shared_secret, enc)`. -/
def encap (pkR : B32) (ikmE : List U8) : Option (B32 × B32) := do
  let (skE, pkE) := deriveKeyPair ikmE
  let z ← dh skE pkR
  pure (extractAndExpand z (pkE.val ++ pkR.val), pkE)

/-- `Decap(enc, skR)` (RFC 9180 §4.1). Returns `shared_secret`. -/
def decap (enc skR : B32) : Option B32 := do
  let z ← dh skR enc
  pure (extractAndExpand z (enc.val ++ (pk skR).val))

/-! ## Key schedule and context, base mode (RFC 9180 §5.1 to §5.2) -/

/-- An encryption context (RFC 9180 §5.1). -/
structure Ctx where
  key : List U8
  baseNonce : List U8
  seq : Nat
  exporter : List U8

/-- The lengths and the sequence bound of a context of suite `s`. -/
def Ctx.Wf (s : Suite) (x : Ctx) : Prop :=
  x.key.length = s.Nk ∧ x.baseNonce.length = s.Nn ∧ x.seq ≤ s.maxSeq ∧ x.exporter.length = 32

theorem Suite.Nk_le (s : Suite) : s.Nk ≤ 8160 := by
  rcases s with ⟨_, _ | _⟩ <;> try rename_i m; cases m
  all_goals simp [Suite.Nk]

theorem Suite.Nn_le (s : Suite) : s.Nn ≤ 8160 := by
  rcases s with ⟨_, _ | _⟩ <;> simp [Suite.Nn]

/-- `KeySchedule<ROLE>(mode_base, shared_secret, info, default_psk, default_psk_id)`
(RFC 9180 §5.1), with `psk = psk_id = ""`. `Nh = 32` for HKDF-SHA256. -/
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

/-- `ContextS.Seal(aad, pt)` (RFC 9180 §5.2): AEAD seal, then `IncrementSeq`. -/
def ctxSeal (m : Aead) (x : Ctx) (aad pt : List U8) : Option (List U8 × Ctx) := do
  let c ← aeadSeal m x.key (computeNonce x) aad pt
  if x.seq < Suite.maxSeq ⟨.x25519, .seal m⟩ then pure (c.val, {x with seq := x.seq + 1})
  else none

/-- `ContextR.Open(aad, ct)` (RFC 9180 §5.2): AEAD open, then `IncrementSeq`. -/
def ctxOpen (m : Aead) (x : Ctx) (aad ct : List U8) : Option (List U8 × Ctx) := do
  let p ← aeadOpen m x.key (computeNonce x) aad ct
  if x.seq < Suite.maxSeq ⟨.x25519, .seal m⟩ then pure (p.val, {x with seq := x.seq + 1})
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
