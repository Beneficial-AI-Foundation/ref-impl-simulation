import VersoManual
import RefImplSite.Card
import RefImplSite.Extract

/-! Chapter: the steps of RFC 9180 on the proved path of track C, each next to the code of
hpke-spec and hpke-rs and the Lean theorems that relate them. Track C builds on another Lean
version than the site, so this page reads all Lean code as text from the files of track C. -/

open Verso.Genre Manual
open Verso.Genre.Manual.InlineLean
open RefImplSite

set_option doc.verso true
set_option verso.docstring.allowMissing true
set_option refImplSite.cards "hpke"

#doc (Manual) "RFC 9180 and the Lean proofs" =>
%%%
tag := "rfc9180"
file := "rfc9180"
htmlSplit := .never
%%%

This page walks through the steps of [RFC 9180](https://www.rfc-editor.org/rfc/rfc9180) that
single-shot `seal` and `open` in base mode run, for the suite DHKEM(X25519, HKDF-SHA256),
HKDF-SHA256 and one AEAD. The last cards list what the theorems do not cover. Each card has
five columns:

1. RFC 9180: unchanged quotes from the RFC. A script checks each quote against the RFC
   text.
2. Reference, Rust: the functions of the hpke-spec fork at commit `50f1ca61`, and where the
   step calls the crypto library, the signature of the function in the shim
   `shim/hacspec_cryptolib`. Charon treats these functions as opaque.
3. Reference, Lean: the Aeneas translation of hpke-spec behind the shim (`Ref.Funs`), and the
   hand-written Lean model of the crypto library function (`Ref.FunsExternal`).
4. hpke-rs, Rust: the functions of hpke-rs at commit `e1a4b12d`, and the method of the trait
   `HpkeCrypto` (crate hpke-rs-crypto, same commit) that they call.
5. hpke-rs, Lean: the Aeneas translations of the hpke-rs functions (`Real.Funs`). A method of
   `HpkeCrypto` is a field of a structure in Lean and has no definition to show.

Columns 2 to 5 hold only code copied from the sources when the site builds, and notes of one
line. Below the columns, each card shows the Lean theorems that relate the two programs, or
says that there are none. The section
{ref "rfc9180-definitions"}[Definitions used by the results] shows the definitions that the
main statements use.

Click the head of a column to fold or expand it. The buttons below do this for all cards.

The badges name the claim:

* {badge "proved"}[proved against the reference] A Lean theorem relates the Aeneas
  translations of hpke-rs and of hpke-spec, under the hypotheses in its statement. Some
  hypotheses are premises on the provider. Where the card says so, the step is proved only
  as part of a larger theorem. That hpke-spec matches the RFC rests on review and on the RFC
  test vectors, not on a proof.
* {badge "tested"}[tested] Tests run the code on the RFC test vectors. No theorem.
* {badge "open"}[open] The code exists on one side or on both sides, but no theorem covers
  it.

Every proved card is for base mode with DHKEM(X25519, HKDF-SHA256) and HKDF-SHA256, unless
the card says otherwise. The theorems take a provider as a parameter and hold for every
provider that meets their premises. They are about return values, not about side effects
such as the erasure of secrets.

:::table +header
* * Step of RFC 9180
  * Section
  * Status
* * {ref "rfc9180-extract"}[LabeledExtract]
  * 4
  * {badge "proved"}[proved]
* * {ref "rfc9180-expand"}[LabeledExpand]
  * 4
  * {badge "proved"}[proved]
* * {ref "rfc9180-dh"}[DH and the all-zero check]
  * 4.1, 7.1.4
  * {badge "proved"}[proved, inside the KEM theorems]
* * {ref "rfc9180-encap"}[Encap, DeriveKeyPair and ExtractAndExpand]
  * 4.1, 7.1.3
  * {badge "proved"}[proved, 32-byte keys]
* * {ref "rfc9180-decap"}[Decap]
  * 4.1
  * {badge "proved"}[proved, 32-byte keys]
* * {ref "rfc9180-suite"}[The suite identifier]
  * 5.1
  * {badge "proved"}[proved, inside the key schedule]
* * {ref "rfc9180-verify"}[VerifyPSKInputs]
  * 5.1
  * {badge "proved"}[proved, base mode with empty PSK inputs]
* * {ref "rfc9180-ks"}[The key schedule]
  * 5.1, 7.2.1
  * {badge "proved"}[proved]
* * {ref "rfc9180-setup"}[SetupBaseS and SetupBaseR]
  * 5.1.1
  * {badge "proved"}[proved]
* * {ref "rfc9180-context"}[Context Seal and Open]
  * 5.2
  * {badge "proved"}[proved at sequence number 0, inside seal and open]
* * {ref "rfc9180-single-shot"}[Single-shot Seal and Open]
  * 6.1
  * {badge "proved"}[proved]
* * {ref "rfc9180-vectors"}[Test vectors]
  * A
  * {badge "tested"}[tested]
* * {ref "rfc9180-not-covered"}[PSK and Auth modes, the context API, secret export, other KEMs and KDFs]
  * 5.1.2, 5.1.3, 5.1.4, 5.2, 5.3, 6.2, 7.1, 7.2
  * {badge "open"}[open]
:::

{colBar}

# LabeledExtract
%%%
tag := "rfc9180-extract"
number := false
%%%

:::::::card
::::::cols
:::::col "rfc" (sections := "4")
> "Extract(salt, ikm): Extract a pseudorandom key of fixed length Nh bytes from input keying material ikm and an optional byte string salt."

```
def LabeledExtract(salt, label, ikm):
  labeled_ikm = concat("HPKE-v1", suite_id, label, ikm)
  return Extract(salt, labeled_ikm)
```
:::::
:::::col "ref-rust"
{rustOfLean "tracks/hpke/lean/Ref/Funs.lean" "def hpke_kdf.LabeledExtract"}

{rustItem "tracks/hpke/shim/hacspec_cryptolib/src/cryptolib.rs" "pub fn hkdf_extract("}
:::::
:::::col "ref-lean"
{leanDecl "tracks/hpke/lean/Ref/Funs.lean" "def hpke_kdf.LabeledExtract"}

{leanDecl "tracks/hpke/lean/Ref/FunsExternal.lean" "def hacspec_cryptolib.hkdf_extract"}
:::::
:::::col "real-rust"
{rustOfLean "tracks/hpke/lean/Real/Funs.lean" "def kdf.labeled_extract"}

{rustItem "tracks/hpke/real-work/traits/src/lib.rs" "fn kdf_extract("}
:::::
:::::col "real-lean"
{leanDecl "tracks/hpke/lean/Real/Funs.lean" "def kdf.labeled_extract"}
:::::
::::::
::::results
{badge "proved"}[proved against the reference]

The theorems hold for HKDF-SHA256 on the reference side and in any mode. The provider
premise `ExtractIsShared` covers all input lengths. The second theorem relates the salt
`[0x00]` of hpke-rs to the empty salt of the reference: both give the same pseudorandom key,
because HMAC pads a short key with zeros.

{leanStmt "tracks/hpke/lean/Sim/Kdf/Proofs.lean" "theorem labeled_extract_refines"}

{leanStmt "tracks/hpke/lean/Sim/Kdf/Proofs.lean" "theorem labeled_extract_refines_zero_salt"}
::::
:::::::

# LabeledExpand
%%%
tag := "rfc9180-expand"
number := false
%%%

:::::::card
::::::cols
:::::col "rfc" (sections := "4")
> "Expand(prk, info, L): Expand a pseudorandom key prk using optional string info into L bytes of output keying material."

```
def LabeledExpand(prk, label, info, L):
  labeled_info = concat(I2OSP(L, 2), "HPKE-v1", suite_id,
                        label, info)
  return Expand(prk, labeled_info, L)
```
:::::
:::::col "ref-rust"
{rustOfLean "tracks/hpke/lean/Ref/Funs.lean" "def hpke_kdf.LabeledExpand"}

{rustItem "tracks/hpke/shim/hacspec_cryptolib/src/cryptolib.rs" "pub fn hkdf_expand("}
:::::
:::::col "ref-lean"
{leanDecl "tracks/hpke/lean/Ref/Funs.lean" "def hpke_kdf.LabeledExpand"}

{leanDecl "tracks/hpke/lean/Ref/FunsExternal.lean" "def hacspec_cryptolib.hkdf_expand"}
:::::
:::::col "real-rust"
{rustOfLean "tracks/hpke/lean/Real/Funs.lean" "def kdf.labeled_expand"}

{rustItem "tracks/hpke/real-work/traits/src/lib.rs" "fn kdf_expand("}
:::::
:::::col "real-lean"
{leanDecl "tracks/hpke/lean/Real/Funs.lean" "def kdf.labeled_expand"}
:::::
::::::
::::results
{badge "proved"}[proved against the reference]

The theorem needs `L ≤ 255 * Nh`. The reference rejects a larger `L`. hpke-rs rejects only
`L > 65535` and leaves the rest to the provider.

{leanStmt "tracks/hpke/lean/Sim/Kdf/Proofs.lean" "theorem labeled_expand_refines"}
::::
:::::::

# DH and the all-zero check
%%%
tag := "rfc9180-dh"
number := false
%%%

:::::::card
::::::cols
:::::col "rfc" (sections := "4.1, 7.1.4")
> "DH(skX, pkY): Perform a non-interactive Diffie-Hellman exchange using the private key skX and public key pkY to produce a Diffie-Hellman shared secret of length Ndh. This function can raise a ValidationError as described in Section 7.1.4."

> "For X25519 and X448, public keys and Diffie-Hellman outputs MUST be validated as described in \[RFC7748\]. In particular, recipients MUST check whether the Diffie-Hellman shared secret is the all-zero value and abort if so."
:::::
:::::col "ref-rust"
{rustOfLean "tracks/hpke/lean/Ref/Funs.lean" "def hpke_kem.DH"}

{rustOfLean "tracks/hpke/lean/Ref/Funs.lean" "def hpke_kem.all_zero"}

{rustItem "tracks/hpke/shim/hacspec_cryptolib/src/cryptolib.rs" "pub fn ecdh("}
:::::
:::::col "ref-lean"
{leanDecl "tracks/hpke/lean/Ref/Funs.lean" "def hpke_kem.DH"}

{leanDecl "tracks/hpke/lean/Ref/FunsExternal.lean" "noncomputable def hacspec_cryptolib.ecdh"}
:::::
:::::col "real-rust"
{rustItem "tracks/hpke/real-work/traits/src/lib.rs" "fn dh("}
:::::
:::::col "real-lean"
:::box "col-none"
hpke-rs calls the method dh of the provider. It has no translation: the premise DhIsShared states its result.
:::
:::::
::::::
::::results
{badge "proved"}[proved against the reference, inside the KEM theorems]

No theorem relates the two DH steps alone. The reference checks the all-zero output itself,
and the lemma below shows that its loop computes `Shared.allZero`. hpke-rs leaves the check
to the provider, and the premise `DhIsShared` states that the provider returns an error for
the all-zero output, and only then. The KEM theorems of the next two cards use both facts.
The reference checks the output in `DH`, so on the sender side as well as on the recipient
side.

{leanStmt "tracks/hpke/lean/Sim/DhKem/Proofs.lean" "theorem ref_all_zero"}

{leanDecl "tracks/hpke/lean/Sim/Provider.lean" "def DhIsShared"}
::::
:::::::

# Encap, DeriveKeyPair and ExtractAndExpand
%%%
tag := "rfc9180-encap"
number := false
%%%

:::::::card
::::::cols
:::::col "rfc" (sections := "4, 4.1, 7.1.3")
```
def ExtractAndExpand(dh, kem_context):
  eae_prk = LabeledExtract("", "eae_prk", dh)
  shared_secret = LabeledExpand(eae_prk, "shared_secret",
                                kem_context, Nsecret)
  return shared_secret

def Encap(pkR):
  skE, pkE = GenerateKeyPair()
  dh = DH(skE, pkR)
  enc = SerializePublicKey(pkE)

  pkRm = SerializePublicKey(pkR)
  kem_context = concat(enc, pkRm)

  shared_secret = ExtractAndExpand(dh, kem_context)
  return shared_secret, enc
```

> "Note that GenerateKeyPair can be implemented as DeriveKeyPair(random(Nsk))."

```
def DeriveKeyPair(ikm):
  dkp_prk = LabeledExtract("", "dkp_prk", ikm)
  sk = LabeledExpand(dkp_prk, "sk", "", Nsk)
  return (sk, pk(sk))
```
:::::
:::::col "ref-rust"
{rustOfLean "tracks/hpke/lean/Ref/Funs.lean" "def hpke_kem.Encap"}

{rustOfLean "tracks/hpke/lean/Ref/Funs.lean" "def hpke_kem.DeriveKeyPair"}

{rustOfLean "tracks/hpke/lean/Ref/Funs.lean" "def hpke_kem.ExtractAndExpand"}
:::::
:::::col "ref-lean"
{leanDecl "tracks/hpke/lean/Ref/Funs.lean" "def hpke_kem.Encap"}

{leanDecl "tracks/hpke/lean/Ref/Funs.lean" "def hpke_kem.DeriveKeyPair"}

{leanDecl "tracks/hpke/lean/Ref/Funs.lean" "def hpke_kem.ExtractAndExpand"}
:::::
:::::col "real-rust"
{rustOfLean "tracks/hpke/lean/Real/Funs.lean" "def kem.encaps"}

{rustOfLean "tracks/hpke/lean/Real/Funs.lean" "def dh_kem.encaps"}

{rustOfLean "tracks/hpke/lean/Real/Funs.lean" "def dh_kem.derive_key_pair"}

{rustOfLean "tracks/hpke/lean/Real/Funs.lean" "def dh_kem.extract_and_expand"}
:::::
:::::col "real-lean"
{leanDecl "tracks/hpke/lean/Real/Funs.lean" "def kem.encaps"}

{leanDecl "tracks/hpke/lean/Real/Funs.lean" "def dh_kem.encaps"}

{leanDecl "tracks/hpke/lean/Real/Funs.lean" "def dh_kem.extract_and_expand"}
:::::
::::::
::::results
{badge "proved"}[proved against the reference, 32-byte keys]

The reference takes the randomness of `GenerateKeyPair` as an argument. hpke-rs draws 32
bytes from the generator of the provider. The premise `RngYields` makes these bytes the
argument of the reference. The theorem needs a 32-byte `pkR`. Both sides return an error
exactly when the X25519 output is all zero.

{leanStmt "tracks/hpke/lean/Sim/DhKem/Proofs.lean" "theorem encap_refines"}
::::
:::::::

# Decap
%%%
tag := "rfc9180-decap"
number := false
%%%

:::::::card
::::::cols
:::::col "rfc" (sections := "4.1")
```
def Decap(enc, skR):
  pkE = DeserializePublicKey(enc)
  dh = DH(skR, pkE)

  pkRm = SerializePublicKey(pk(skR))
  kem_context = concat(enc, pkRm)

  shared_secret = ExtractAndExpand(dh, kem_context)
  return shared_secret
```
:::::
:::::col "ref-rust"
{rustOfLean "tracks/hpke/lean/Ref/Funs.lean" "def hpke_kem.Decap"}
:::::
:::::col "ref-lean"
{leanDecl "tracks/hpke/lean/Ref/Funs.lean" "def hpke_kem.Decap"}
:::::
:::::col "real-rust"
{rustOfLean "tracks/hpke/lean/Real/Funs.lean" "def kem.decaps"}

{rustOfLean "tracks/hpke/lean/Real/Funs.lean" "def dh_kem.decaps"}
:::::
:::::col "real-lean"
{leanDecl "tracks/hpke/lean/Real/Funs.lean" "def kem.decaps"}

{leanDecl "tracks/hpke/lean/Real/Funs.lean" "def dh_kem.decaps"}
:::::
::::::
::::results
{badge "proved"}[proved against the reference, 32-byte keys]

The theorem needs a 32-byte `enc` and `skR`. Both sides return an error exactly when the
X25519 output is all zero.

{leanStmt "tracks/hpke/lean/Sim/DhKem/Proofs.lean" "theorem decap_refines"}
::::
:::::::

# The suite identifier
%%%
tag := "rfc9180-suite"
number := false
%%%

:::::::card
::::::cols
:::::col "rfc" (sections := "5.1")
> "The HPKE algorithm identifiers, i.e., the KEM kem\_id, KDF kdf\_id, and AEAD aead\_id 2-byte code points, as defined in Tables 2, 3, and 5, respectively, are assumed implicit from the implementation and not passed as parameters."

```
suite_id = concat(
  "HPKE",
  I2OSP(kem_id, 2),
  I2OSP(kdf_id, 2),
  I2OSP(aead_id, 2)
)
```
:::::
:::::col "ref-rust"
{rustOfLean "tracks/hpke/lean/Ref/Funs.lean" "def suite_id"}
:::::
:::::col "ref-lean"
{leanDecl "tracks/hpke/lean/Ref/Funs.lean" "def suite_id"}
:::::
:::::col "real-rust"
{rustOfLean "tracks/hpke/lean/Real/Funs.lean" "def Hpke.ciphersuite"}
:::::
:::::col "real-lean"
{leanDecl "tracks/hpke/lean/Real/Funs.lean" "def Hpke.ciphersuite"}
:::::
::::::
::::results
{badge "proved"}[proved against the reference, inside the key schedule]

No theorem relates the two functions alone. The proof of the key schedule computes each
side in closed form with these two lemmas.

{leanStmt "tracks/hpke/lean/Sim/KeySchedule/Lemmas.lean" "theorem ref_suite_id"}

{leanStmt "tracks/hpke/lean/Sim/KeySchedule/Lemmas.lean" "theorem real_ciphersuite"}
::::
:::::::

# VerifyPSKInputs
%%%
tag := "rfc9180-verify"
number := false
%%%

:::::::card
::::::cols
:::::col "rfc" (sections := "5.1")
> "The psk and psk\_id fields MUST appear together or not at all."

```
def VerifyPSKInputs(mode, psk, psk_id):
  got_psk = (psk != default_psk)
  got_psk_id = (psk_id != default_psk_id)
  if got_psk != got_psk_id:
    raise Exception("Inconsistent PSK inputs")

  if got_psk and (mode in [mode_base, mode_auth]):
    raise Exception("PSK input provided when not needed")
  if (not got_psk) and (mode in [mode_psk, mode_auth_psk]):
    raise Exception("Missing required PSK input")
```
:::::
:::::col "ref-rust"
{rustOfLean "tracks/hpke/lean/Ref/Funs.lean" "def VerifyPSKInputs"}
:::::
:::::col "ref-lean"
{leanDecl "tracks/hpke/lean/Ref/Funs.lean" "def VerifyPSKInputs"}
:::::
:::::col "real-rust"
{rustOfLean "tracks/hpke/lean/Real/Funs.lean" "def Hpke.verify_psk_inputs"}
:::::
:::::col "real-lean"
{leanDecl "tracks/hpke/lean/Real/Funs.lean" "def Hpke.verify_psk_inputs"}
:::::
::::::
::::results
{badge "proved"}[proved against the reference, base mode with empty PSK inputs]

The two lemmas state that both checks return `Ok ()` in base mode with an empty PSK and an
empty PSK identifier. No lemma covers other inputs. In the PSK modes, hpke-rs rejects a
nonempty PSK of fewer than 32 bytes, and the reference accepts it.

{leanStmt "tracks/hpke/lean/Sim/KeySchedule/Lemmas.lean" "theorem ref_verify_base"}

{leanStmt "tracks/hpke/lean/Sim/KeySchedule/Lemmas.lean" "theorem real_verify_base"}
::::
:::::::

# The key schedule
%%%
tag := "rfc9180-ks"
number := false
%%%

:::::::card
::::::cols
:::::col "rfc" (sections := "5.1, 7.2.1")
> "The variants of HPKE defined in this document share a common key schedule that translates the protocol inputs into an encryption context."

```
def KeySchedule<ROLE>(mode, shared_secret, info, psk, psk_id):
  VerifyPSKInputs(mode, psk, psk_id)

  psk_id_hash = LabeledExtract("", "psk_id_hash", psk_id)
  info_hash = LabeledExtract("", "info_hash", info)
  key_schedule_context = concat(mode, psk_id_hash, info_hash)

  secret = LabeledExtract(shared_secret, "secret", psk)

  key = LabeledExpand(secret, "key", key_schedule_context, Nk)
  base_nonce = LabeledExpand(secret, "base_nonce",
                             key_schedule_context, Nn)
  exporter_secret = LabeledExpand(secret, "exp",
                                  key_schedule_context, Nh)

  return Context<ROLE>(key, base_nonce, 0, exporter_secret)
```

```
| info             | 2^{61} - 91  | 2^{125} - 155 | 2^{125} - 155 |
```
:::::
:::::col "ref-rust"
{rustOfLean "tracks/hpke/lean/Ref/Funs.lean" "def KeySchedule"}
:::::
:::::col "ref-lean"
{leanDecl "tracks/hpke/lean/Ref/Funs.lean" "def KeySchedule"}
:::::
:::::col "real-rust"
{rustOfLean "tracks/hpke/lean/Real/Funs.lean" "def Hpke.key_schedule"}

{rustOfLean "tracks/hpke/lean/Real/Funs.lean" "def Hpke.key_schedule_context"}
:::::
:::::col "real-lean"
{leanDecl "tracks/hpke/lean/Real/Funs.lean" "def Hpke.key_schedule"}

{leanDecl "tracks/hpke/lean/Real/Funs.lean" "def Hpke.key_schedule_context"}
:::::
::::::
::::results
{badge "proved"}[proved against the reference]

The theorems need base mode, HKDF-SHA256 and an empty PSK and PSK identifier on both sides.
They hold for every KEM identifier of RFC 9180, because the key schedule takes the shared
secret as an input. The first theorem takes the HKDF premises on the base-mode length
domains, with `|ss| ≤ 64` and `|info| ≤ 2^61 - 91`, the bound of RFC 9180, section 7.2.1.
The second takes them on all inputs, which no real provider meets. Both are instances of
`key_schedule_base_refines_on`, which takes them on any domains `DX` and `DE` that contain
the three extract inputs of the key schedule, and for Expand every labeled info of at most
200 bytes with every output of at most 64 bytes. `KsRel` has no error case: each Expand requests at most 255 times the hash
length.

{leanStmt "tracks/hpke/lean/Sim/KeySchedule/Proofs.lean" "theorem key_schedule_base_refines_base"}

{leanStmt "tracks/hpke/lean/Sim/KeySchedule/Proofs.lean" "theorem key_schedule_base_refines"}
::::
:::::::

# SetupBaseS and SetupBaseR
%%%
tag := "rfc9180-setup"
number := false
%%%

:::::::card
::::::cols
:::::col "rfc" (sections := "5.1.1")
```
def SetupBaseS(pkR, info):
  shared_secret, enc = Encap(pkR)
  return enc, KeyScheduleS(mode_base, shared_secret, info,
                           default_psk, default_psk_id)

def SetupBaseR(enc, skR, info):
  shared_secret = Decap(enc, skR)
  return KeyScheduleR(mode_base, shared_secret, info,
                      default_psk, default_psk_id)
```
:::::
:::::col "ref-rust"
{rustOfLean "tracks/hpke/lean/Ref/Funs.lean" "def SetupBaseS"}

{rustOfLean "tracks/hpke/lean/Ref/Funs.lean" "def SetupBaseR"}
:::::
:::::col "ref-lean"
{leanDecl "tracks/hpke/lean/Ref/Funs.lean" "def SetupBaseS"}

{leanDecl "tracks/hpke/lean/Ref/Funs.lean" "def SetupBaseR"}
:::::
:::::col "real-rust"
{rustOfLean "tracks/hpke/lean/Real/Funs.lean" "def Hpke.setup_sender"}

{rustOfLean "tracks/hpke/lean/Real/Funs.lean" "def Hpke.setup_receiver"}
:::::
:::::col "real-lean"
{leanDecl "tracks/hpke/lean/Real/Funs.lean" "def Hpke.setup_sender"}

{leanDecl "tracks/hpke/lean/Real/Funs.lean" "def Hpke.setup_receiver"}
:::::
::::::
::::results
{badge "proved"}[proved against the reference]

hpke-rs implements all four modes in `setup_sender` and `setup_receiver`. The theorems call
them in base mode with no PSK, no PSK identifier and no sender key. The provider meets
`SetupSpec`. The keys have 32 bytes. Both sides return an error exactly when the X25519
output is all zero.

{leanStmt "tracks/hpke/lean/Sim/Setup/Proofs.lean" "theorem setup_sender_refines"}

{leanStmt "tracks/hpke/lean/Sim/Setup/Proofs.lean" "theorem setup_receiver_refines"}
::::
:::::::

# Context Seal and Open
%%%
tag := "rfc9180-context"
number := false
%%%

:::::::card
::::::cols
:::::col "rfc" (sections := "5.2")
```
def ContextS.Seal(aad, pt):
  ct = Seal(self.key, self.ComputeNonce(self.seq), aad, pt)
  self.IncrementSeq()
  return ct
```

```
def ContextR.Open(aad, ct):
  pt = Open(self.key, self.ComputeNonce(self.seq), aad, ct)
  if pt == OpenError:
    raise OpenError
  self.IncrementSeq()
  return pt
```

```
def Context<ROLE>.ComputeNonce(seq):
  seq_bytes = I2OSP(seq, Nn)
  return xor(self.base_nonce, seq_bytes)

def Context<ROLE>.IncrementSeq():
  if self.seq >= (1 << (8*Nn)) - 1:
    raise MessageLimitReachedError
  self.seq += 1
```
:::::
:::::col "ref-rust"
{rustOfLean "tracks/hpke/lean/Ref/Funs.lean" "def hpke_aead.AeadSeal"}

{rustOfLean "tracks/hpke/lean/Ref/Funs.lean" "def hpke_aead.AeadOpen"}

{rustItem "tracks/hpke/shim/hacspec_cryptolib/src/cryptolib.rs" "pub fn aead_encrypt("}

{rustItem "tracks/hpke/shim/hacspec_cryptolib/src/cryptolib.rs" "pub fn aead_decrypt("}
:::::
:::::col "ref-lean"
{leanDecl "tracks/hpke/lean/Ref/Funs.lean" "def hpke_aead.AeadSeal"}

{leanDecl "tracks/hpke/lean/Ref/Funs.lean" "def hpke_aead.AeadOpen"}

{leanDecl "tracks/hpke/lean/Ref/FunsExternal.lean" "def hacspec_cryptolib.aead_encrypt"}

{leanDecl "tracks/hpke/lean/Ref/FunsExternal.lean" "def hacspec_cryptolib.aead_decrypt"}
:::::
:::::col "real-rust"
{rustOfLean "tracks/hpke/lean/Real/Funs.lean" "def Context.seal"}

{rustOfLean "tracks/hpke/lean/Real/Funs.lean" "def Context.open"}

{rustOfLean "tracks/hpke/lean/Real/Funs.lean" "def Context.compute_nonce"}

{rustOfLean "tracks/hpke/lean/Real/Funs.lean" "def Context.increment_seq"}

{rustItem "tracks/hpke/real-work/traits/src/lib.rs" "fn aead_seal("}

{rustItem "tracks/hpke/real-work/traits/src/lib.rs" "fn aead_open("}
:::::
:::::col "real-lean"
{leanDecl "tracks/hpke/lean/Real/Funs.lean" "def Context.seal"}

{leanDecl "tracks/hpke/lean/Real/Funs.lean" "def Context.open"}

{leanDecl "tracks/hpke/lean/Real/Funs.lean" "def Context.compute_nonce"}

{leanDecl "tracks/hpke/lean/Real/Funs.lean" "def Context.increment_seq"}
:::::
::::::
::::results
{badge "proved"}[proved against the reference, at sequence number 0, inside seal and open]

In single-shot mode, the reference calls `AeadSeal` and `AeadOpen` directly with the key and
the base nonce of the setup. It computes no nonce and increments no counter. hpke-rs calls
the context methods. The two lemmas below show that at sequence number 0 the nonce of
hpke-rs is the base nonce and the increment succeeds. The premises `SealIsShared` and
`OpenIsShared` state that the AEAD of the provider computes the shared AEAD model on the
domain `D`. No theorem covers other sequence numbers or the counter limit.

{leanStmt "tracks/hpke/lean/Sim/SealOpen/Proofs.lean" "theorem real_compute_nonce_zero"}

{leanStmt "tracks/hpke/lean/Sim/SealOpen/Proofs.lean" "theorem real_increment_seq_zero"}
::::
:::::::

# Single-shot Seal and Open
%%%
tag := "rfc9180-single-shot"
number := false
%%%

:::::::card
::::::cols
:::::col "rfc" (sections := "6.1")
> "In many cases, applications encrypt only a single message to a recipient's public key."

```
def Seal<MODE>(pkR, info, aad, pt, ...):
  enc, ctx = Setup<MODE>S(pkR, info, ...)
  ct = ctx.Seal(aad, pt)
  return enc, ct

def Open<MODE>(enc, skR, info, aad, ct, ...):
  ctx = Setup<MODE>R(enc, skR, info, ...)
  return ctx.Open(aad, ct)
```
:::::
:::::col "ref-rust"
{rustOfLean "tracks/hpke/lean/Ref/Funs.lean" "def HpkeSeal"}

{rustOfLean "tracks/hpke/lean/Ref/Funs.lean" "def HpkeOpen"}
:::::
:::::col "ref-lean"
{leanDecl "tracks/hpke/lean/Ref/Funs.lean" "def HpkeSeal"}

{leanDecl "tracks/hpke/lean/Ref/Funs.lean" "def HpkeOpen"}
:::::
:::::col "real-rust"
{rustOfLean "tracks/hpke/lean/Real/Funs.lean" "def Hpke.seal"}

{rustOfLean "tracks/hpke/lean/Real/Funs.lean" "def Hpke.open"}
:::::
:::::col "real-lean"
{leanDecl "tracks/hpke/lean/Real/Funs.lean" "def Hpke.seal"}

{leanDecl "tracks/hpke/lean/Real/Funs.lean" "def Hpke.open"}
:::::
::::::
::::results
{badge "proved"}[proved against the reference]

These are the main theorems of track C. The AEAD is AES-128-GCM, AES-256-GCM or
ChaCha20-Poly1305. The provider meets `ProviderSpec` on the AEAD domain `D`, and for seal its
generator yields the randomness of the reference. Both sides return an error exactly when
the X25519 output is all zero or the shared AEAD has no value. For the export-only AEAD,
four one-sided lemmas show that both sides return an error.

{leanStmt "tracks/hpke/lean/Sim/SealOpen/Proofs.lean" "theorem seal_base_refines"}

{leanStmt "tracks/hpke/lean/Sim/SealOpen/Proofs.lean" "theorem open_base_refines"}
::::
:::::::

# Test vectors
%%%
tag := "rfc9180-vectors"
number := false
%%%

:::::::card
::::::cols
:::::col "rfc" (sections := "A")
> "Each section below contains test vectors for a single HPKE ciphersuite and contains the following values:"
:::::
:::::col "ref-rust"
{rustItem "tracks/hpke/hpke-spec/hpke/tests/kat.rs" "fn test_kat("}
:::::
:::::col "ref-lean"
:::box "col-none"
No Lean test: the Lean models of the crypto library call opaque functions and do not compute.
:::
:::::
:::::col "real-rust"
{rustItem "tracks/hpke/real-work/tests/test_hpke_kat.rs" "fn kats_rust_crypto("}
:::::
:::::col "real-lean"
:::box "col-none"
No Lean test: the provider is a parameter of the Lean translation.
:::
:::::
::::::
::::results
{badge "tested"}[tested]

With the Cargo feature `kat`, the shim gives the 8 crypto functions of the reference real
bodies from x25519-dalek and RustCrypto crates. Then the test of hpke-spec runs 24 RFC 9180
vectors on x86-64 and passes: the four modes, X25519 and P-256, HKDF-SHA256, and
AES-128-GCM, ChaCha20-Poly1305 or export-only. The tests run the Rust code, not the Lean
translation. hpke-rs runs the vectors with its own providers.
::::
:::::::

# Not covered
%%%
tag := "rfc9180-not-covered"
number := false
%%%

:::::::card
::::::cols
:::::col "rfc" (sections := "5.1.2, 5.1.3, 5.2, 5.3, 6.2, 7.2")
> "The primary difference from the base case is that the psk and psk\_id values are used as ikm inputs to the KDF (instead of using the empty string)."

> "In order to avoid nonce reuse, however, this encryption must be stateful."

> "HPKE provides an interface for exporting secrets from the encryption context using a variable-length pseudorandom function (PRF), similar to the TLS 1.3 exporter interface (see \[RFC8446\], Section 7.5)."

```
| 0x0002 | HKDF-SHA384 | 48  | [RFC5869] |
```
:::::
:::::col "ref-rust"
{rustOfLean "tracks/hpke/lean/Ref/Funs.lean" "def SetupPSKS"}
:::::
:::::col "ref-lean"
:::box "col-none"
The reference context functions and the export functions are not extracted.
:::
:::::
:::::col "real-rust"
{rustOfLean "tracks/hpke/lean/Real/Funs.lean" "def kem.auth_encaps"}
:::::
:::::col "real-lean"
:::box "col-none"
Context::export, the PSK and Auth paths and the other KEMs are in Real.Funs, but no theorem uses them.
:::
:::::
::::::
::::results
{badge "open"}[open]

No theorem covers these parts:

1. The PSK, Auth and AuthPSK modes, `AuthEncap` and `AuthDecap`.
2. Repeated `seal` and `open` on one context, sequence numbers other than 0 and the counter
   limit. They need a forward simulation: a relation between the two contexts that holds at
   the start and that every call keeps. `KsRel` gives the start.
3. Secret export, single-shot and from a context.
4. The KDFs HKDF-SHA384 and HKDF-SHA512. The reference returns an error for them, because
   its crypto library supports only SHA-256 for HKDF.
5. The KEMs other than DHKEM(X25519, HKDF-SHA256), and X25519 keys of another length than
   32 bytes.
::::
:::::::

# Definitions used by the results
%%%
tag := "rfc9180-definitions"
number := false
%%%

The relational triple and the output relations:

{leanDecl "tracks/hpke/lean/Sim/Rel.lean" "def rel"}

{leanDecl "tracks/hpke/lean/Sim/Kdf/Defs.lean" "def OkRel"}

{leanDecl "tracks/hpke/lean/Sim/DhKem/Defs.lean" "def EncapRel"}

{leanDecl "tracks/hpke/lean/Sim/DhKem/Defs.lean" "def DecapRel"}

{leanDecl "tracks/hpke/lean/Sim/KeySchedule/Defs.lean" "def CtxRel"}

{leanDecl "tracks/hpke/lean/Sim/KeySchedule/Defs.lean" "def KsRel"}

{leanDecl "tracks/hpke/lean/Sim/Setup/Defs.lean" "def SetupSRel"}

{leanDecl "tracks/hpke/lean/Sim/Setup/Defs.lean" "def SetupRRel"}

{leanDecl "tracks/hpke/lean/Sim/SealOpen/Defs.lean" "def SealRel"}

{leanDecl "tracks/hpke/lean/Sim/SealOpen/Defs.lean" "def OpenRel"}

The relations between the identifiers of the two sides:

{leanDecl "tracks/hpke/lean/Sim/Kdf/Defs.lean" "def KdfRel"}

{leanDecl "tracks/hpke/lean/Sim/KeySchedule/Defs.lean" "inductive KemRel"}

{leanDecl "tracks/hpke/lean/Sim/KeySchedule/Defs.lean" "inductive KdfIdRel"}

{leanDecl "tracks/hpke/lean/Sim/KeySchedule/Defs.lean" "inductive AeadRel"}

{leanDecl "tracks/hpke/lean/Sim/KeySchedule/SpecDefs.lean" "def realAead"}

{leanDecl "tracks/hpke/lean/Sim/KeySchedule/SpecDefs.lean" "def refAead"}

The premises on the provider:

{leanDecl "tracks/hpke/lean/Sim/Kdf/Defs.lean" "def ExtractIsShared"}

{leanDecl "tracks/hpke/lean/Sim/Kdf/Defs.lean" "def ExtractIsSharedOn"}

{leanDecl "tracks/hpke/lean/Sim/Kdf/Defs.lean" "def baseExtractDom"}

{leanDecl "tracks/hpke/lean/Sim/Kdf/Defs.lean" "def ExpandIsShared"}

{leanDecl "tracks/hpke/lean/Sim/Kdf/Defs.lean" "def ExpandIsSharedOn"}

{leanDecl "tracks/hpke/lean/Sim/Kdf/Defs.lean" "def baseExpandDom"}

{leanDecl "tracks/hpke/lean/Sim/KeySchedule/Defs.lean" "def LengthsStd"}

{leanDecl "tracks/hpke/lean/Sim/Provider.lean" "def PkIsShared"}

{leanDecl "tracks/hpke/lean/Sim/Provider.lean" "abbrev AeadDomain"}

{leanDecl "tracks/hpke/lean/Sim/Provider.lean" "def SealIsShared"}

{leanDecl "tracks/hpke/lean/Sim/Provider.lean" "def OpenIsShared"}

{leanDecl "tracks/hpke/lean/Sim/Provider.lean" "def RngYields"}

{leanDecl "tracks/hpke/lean/Sim/Provider.lean" "structure SetupSpec"}

{leanDecl "tracks/hpke/lean/Sim/Provider.lean" "structure ProviderSpec"}

The constants:

{leanDecl "tracks/hpke/lean/Sim/RefPure.lean" "def maxInfoLen"}

{leanDecl "tracks/hpke/lean/Sim/Kdf/Defs.lean" "def nhRef"}

{leanDecl "tracks/hpke/lean/Sim/Kdf/Defs.lean" "def kdfHash"}

{leanDecl "tracks/hpke/lean/Sim/Kdf/Defs.lean" "def refHash"}

# Source of the RFC text
%%%
tag := "rfc9180-source"
number := false
%%%

The quotes come from RFC 9180, _Hybrid Public Key Encryption_, by R. Barnes, K. Bhargavan,
B. Lipp and C. Wood, February 2022, an IRTF-stream RFC. Copyright (c) 2022 IETF Trust and the
persons identified as the document authors. The quotes and the pseudocode are unchanged, and
each card links to the sections and appendices from which its quotes come. Read the
[full text](https://www.rfc-editor.org/rfc/rfc9180) on rfc-editor.org.
