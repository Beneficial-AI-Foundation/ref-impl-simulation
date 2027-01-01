import VersoManual
import RefImplSite.Card
import RefImplSite.Extract
import HpkeSim

/-! Subchapter: RFC 9180 walkthrough of single-shot seal and open (track C). The steps of
RFC 9180 on this path, each next to the code of hpke-spec and hpke-rs and the Lean theorems
that relate them. The page imports track C. -/

open Verso.Genre Manual
open Verso.Genre.Manual.InlineLean
open RefImplSite

set_option doc.verso true
set_option verso.docstring.allowMissing true
set_option refImplSite.cards "hpke"

#doc (Manual) "RFC 9180 walkthrough: single-shot seal and open" =>
%%%
tag := "rfc9180"
file := "rfc9180"
htmlSplit := .never
%%%

This page walks through the steps of [RFC 9180](https://www.rfc-editor.org/rfc/rfc9180) that
single-shot `seal` and `open` in base mode run, for the suite DHKEM(X25519, HKDF-SHA256),
HKDF-SHA256 and one AEAD. The cards are in three groups: the steps that both `seal` and
`open` run, the steps of `seal` only, and the steps of `open` only. The last cards list
what the theorems do not cover. The page
{ref "hpke-multishot"}[RFC 9180 walkthrough: contexts and export] covers context `seal` and
`open` at every sequence number (RFC 9180 §5.2) and secret export (§5.3, §6.2). The table
below lists the cards of both pages, grouped by the path that runs them. The rows with the path "context" link to
the second page. Each card has five columns:

1. RFC 9180: unchanged quotes from the RFC. A script checks each quote against the RFC
   text.
2. Reference, Rust: the functions of the hpke-spec fork at commit `6d07f6c5`, and where the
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
says that there are none. The cards use the terms that section 2 of the chapter
{ref "hpke"}[HPKE] defines, for example `SetupSpec`, `SealIsShared`, the AEAD domain `D` and
`rel`. The section {ref "rfc9180-definitions"}[Definitions used by the results] shows their
Lean source.

Click the head of a column to fold or expand it. The buttons below do this for all cards.

The badges name the claim:

* {badge "proved"}[proved against the reference] A Lean theorem relates the Aeneas
  translations of hpke-rs and of hpke-spec, under the hypotheses in its statement. Some
  hypotheses are premises on the provider. Where the card says so, the step is proved only
  as part of a larger theorem. That hpke-spec matches the RFC rests on review and on the RFC
  test vectors, not on a proof.
* {badge "tested"}[tested] Tests run the code on the RFC test vectors. No theorem.
* {badge "open"}[open] The code exists on one side or on both sides, but no relational
  theorem covers it. One-sided lemmas can exist, and the card names them.

Every proved card is for base mode with DHKEM(X25519, HKDF-SHA256) and HKDF-SHA256, unless
the card says otherwise. The theorems take a provider as a parameter and hold for every
provider that meets their premises. They are about return values, not about side effects
such as the erasure of secrets.

:::table +header
* * Step of RFC 9180
  * Section
  * Path
  * Status
* * {ref "rfc9180-extract"}[LabeledExtract]
  * 4
  * seal and open
  * {badge "proved"}[proved]
* * {ref "rfc9180-expand"}[LabeledExpand]
  * 4
  * seal and open
  * {badge "proved"}[proved]
* * {ref "rfc9180-dh"}[DH and the all-zero check]
  * 4.1, 7.1.4
  * seal and open
  * {badge "proved"}[proved, inside the KEM theorems]
* * {ref "rfc9180-eae"}[ExtractAndExpand]
  * 4.1
  * seal and open
  * {badge "proved"}[proved, inside the KEM theorems]
* * {ref "rfc9180-suite"}[The suite identifier]
  * 5.1
  * seal and open
  * {badge "proved"}[proved, inside the key schedule]
* * {ref "rfc9180-verify"}[VerifyPSKInputs]
  * 5.1
  * seal and open
  * {badge "proved"}[proved, base mode with empty PSK inputs]
* * {ref "rfc9180-ks"}[The key schedule]
  * 5.1, 7.2.1
  * seal and open
  * {badge "proved"}[proved]
* * {ref "rfc9180-nonce"}[ComputeNonce and IncrementSeq in single-shot mode]
  * 5.2
  * seal and open
  * {badge "proved"}[proved, inside the step theorems]
* * {ref "rfc9180-encap"}[Encap and DeriveKeyPair]
  * 4, 4.1, 7.1.3
  * seal
  * {badge "proved"}[proved, 32-byte keys]
* * {ref "rfc9180-setup-s"}[SetupBaseS]
  * 5.1.1
  * seal
  * {badge "proved"}[proved]
* * {ref "rfc9180-context-seal"}[ContextS.Seal]
  * 5.2
  * seal
  * {badge "proved"}[proved for every sequence number]
* * {ref "rfc9180-seal"}[Single-shot Seal]
  * 6.1
  * seal
  * {badge "proved"}[proved]
* * {ref "rfc9180-decap"}[Decap]
  * 4.1
  * open
  * {badge "proved"}[proved, 32-byte keys]
* * {ref "rfc9180-setup-r"}[SetupBaseR]
  * 5.1.1
  * open
  * {badge "proved"}[proved]
* * {ref "rfc9180-context-open"}[ContextR.Open]
  * 5.2
  * open
  * {badge "proved"}[proved for every sequence number]
* * {ref "rfc9180-open"}[Single-shot Open]
  * 6.1
  * open
  * {badge "proved"}[proved]
* * {ref "ms-nonce"}[ComputeNonce at every sequence number]
  * 5.2
  * context
  * {badge "proved"}[proved, inside the step theorems]
* * {ref "ms-increment"}[IncrementSeq and the counter limit]
  * 5.2
  * context
  * {badge "proved"}[proved, inside the step theorems]
* * {ref "ms-seal"}[ContextS.Seal at every sequence number]
  * 5.2
  * context
  * {badge "proved"}[proved for every sequence number]
* * {ref "ms-open"}[ContextR.Open at every sequence number]
  * 5.2
  * context
  * {badge "proved"}[proved for every sequence number]
* * {ref "ms-runs"}[Runs of seal and open]
  * 5.2
  * context
  * {badge "proved"}[proved for a Lean model of a caller]
* * {ref "ms-setup-run"}[Setup followed by a run]
  * 5.1.1, 5.2
  * context
  * {badge "proved"}[proved]
* * {ref "ms-export-only"}[Seal and open with the export-only AEAD]
  * 5.2, 5.3
  * context
  * {badge "open"}[open: one-sided lemmas only]
* * {ref "ms-export"}[Context.Export]
  * 5.3
  * context
  * {badge "proved"}[proved]
* * {ref "ms-send-export"}[SendExport]
  * 6.2
  * context
  * {badge "proved"}[proved]
* * {ref "ms-receive-export"}[ReceiveExport]
  * 6.2
  * context
  * {badge "proved"}[proved]
* * {ref "rfc9180-vectors"}[Test vectors]
  * A
  *
  * {badge "tested"}[tested]
* * {ref "rfc9180-not-covered"}[PSK and Auth modes, other KEMs and KDFs]
  * 5.1.2, 5.1.3, 5.1.4, 7.1, 7.2
  *
  * {badge "open"}[open]
:::

{colBar}

# The shared steps
%%%
tag := "rfc9180-shared"
number := false
%%%

Both `seal` and `open` run these steps.

## LabeledExtract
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
{rustOf "Ref.hpke_kdf.LabeledExtract"}

{rustItem "tracks/hpke/shim/hacspec_cryptolib/src/cryptolib.rs" "pub fn hkdf_extract("}
:::::
:::::col "ref-lean"
{definition "Ref.hpke_kdf.LabeledExtract"}

{definition "hacspec_cryptolib.hkdf_extract"}
:::::
:::::col "real-rust"
{rustOf "Real.kdf.labeled_extract"}

{rustItem "tracks/hpke/real-work/traits/src/lib.rs" "fn kdf_extract("}
:::::
:::::col "real-lean"
{definition "Real.kdf.labeled_extract"}
:::::
::::::
::::results
{badge "proved"}[proved against the reference]

The theorems hold for HKDF-SHA256 on the reference side and in any mode. The provider
premise `ExtractIsShared` covers all input lengths. The second theorem relates the salt
`[0x00]` of hpke-rs to the empty salt of the reference: both give the same pseudorandom key,
because HMAC pads a short key with zeros.

{statement "Sim.labeled_extract_refines"}

{statement "Sim.labeled_extract_refines_zero_salt"}
::::
:::::::

## LabeledExpand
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
{rustOf "Ref.hpke_kdf.LabeledExpand"}

{rustItem "tracks/hpke/shim/hacspec_cryptolib/src/cryptolib.rs" "pub fn hkdf_expand("}
:::::
:::::col "ref-lean"
{definition "Ref.hpke_kdf.LabeledExpand"}

{definition "hacspec_cryptolib.hkdf_expand"}
:::::
:::::col "real-rust"
{rustOf "Real.kdf.labeled_expand"}

{rustItem "tracks/hpke/real-work/traits/src/lib.rs" "fn kdf_expand("}
:::::
:::::col "real-lean"
{definition "Real.kdf.labeled_expand"}
:::::
::::::
::::results
{badge "proved"}[proved against the reference]

The theorem needs `L ≤ 255 * Nh`. The reference rejects a larger `L`. hpke-rs rejects only
`L > 65535` and leaves the rest to the provider.

{statement "Sim.labeled_expand_refines"}
::::
:::::::

## DH and the all-zero check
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
{rustOf "Ref.hpke_kem.DH"}

{rustOf "Ref.hpke_kem.all_zero"}

{rustItem "tracks/hpke/shim/hacspec_cryptolib/src/cryptolib.rs" "pub fn ecdh("}
:::::
:::::col "ref-lean"
{definition "Ref.hpke_kem.DH"}

{definition "hacspec_cryptolib.ecdh"}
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
the all-zero output, and only then. The KEM theorems of the cards
{ref "rfc9180-encap"}[Encap and DeriveKeyPair] and {ref "rfc9180-decap"}[Decap] use both facts.
The reference checks the output in `DH`, so on the sender side as well as on the recipient
side.

{statement "Sim.ref_all_zero"}

{definition "Sim.DhIsShared"}
::::
:::::::

## ExtractAndExpand
%%%
tag := "rfc9180-eae"
number := false
%%%

:::::::card
::::::cols
:::::col "rfc" (sections := "4.1")
```
def ExtractAndExpand(dh, kem_context):
  eae_prk = LabeledExtract("", "eae_prk", dh)
  shared_secret = LabeledExpand(eae_prk, "shared_secret",
                                kem_context, Nsecret)
  return shared_secret
```
:::::
:::::col "ref-rust"
{rustOf "Ref.hpke_kem.ExtractAndExpand"}
:::::
:::::col "ref-lean"
{definition "Ref.hpke_kem.ExtractAndExpand"}
:::::
:::::col "real-rust"
{rustOf "Real.dh_kem.extract_and_expand"}
:::::
:::::col "real-lean"
{definition "Real.dh_kem.extract_and_expand"}
:::::
::::::
::::results
{badge "proved"}[proved against the reference, inside the KEM theorems]

`Encap` and `Decap` both call it. No relational theorem is about it alone. The two lemmas
below show that each side computes the pure model `extractAndExpand`. `encap_refines` and
`decap_refines` use them.

{statement "Sim.ref_extract_and_expand"}

{statement "Sim.real_extract_and_expand"}
::::
:::::::

## The suite identifier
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
{rustOf "Ref.suite_id"}
:::::
:::::col "ref-lean"
{definition "Ref.suite_id"}
:::::
:::::col "real-rust"
{rustOf "Real.Hpke.ciphersuite"}
:::::
:::::col "real-lean"
{definition "Real.Hpke.ciphersuite"}
:::::
::::::
::::results
{badge "proved"}[proved against the reference, inside the key schedule]

No theorem relates the two functions alone. The proof of the key schedule computes each
side in closed form with these two lemmas.

{statement "Sim.ref_suite_id"}

{statement "Sim.real_ciphersuite"}
::::
:::::::

## VerifyPSKInputs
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
{rustOf "Ref.VerifyPSKInputs"}
:::::
:::::col "ref-lean"
{definition "Ref.VerifyPSKInputs"}
:::::
:::::col "real-rust"
{rustOf "Real.Hpke.verify_psk_inputs"}
:::::
:::::col "real-lean"
{definition "Real.Hpke.verify_psk_inputs"}
:::::
::::::
::::results
{badge "proved"}[proved against the reference, base mode with empty PSK inputs]

The two lemmas state that both checks return `Ok ()` in base mode with an empty PSK and an
empty PSK identifier. No lemma covers other inputs. In the PSK modes, hpke-rs rejects a
nonempty PSK of fewer than 32 bytes, and the reference accepts it.

{statement "Sim.ref_verify_base"}

{statement "Sim.real_verify_base"}
::::
:::::::

## The key schedule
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
{rustOf "Ref.KeySchedule"}
:::::
:::::col "ref-lean"
{definition "Ref.KeySchedule"}
:::::
:::::col "real-rust"
{rustOf "Real.Hpke.key_schedule"}

{rustOf "Real.Hpke.key_schedule_context"}
:::::
:::::col "real-lean"
{definition "Real.Hpke.key_schedule"}

{definition "Real.Hpke.key_schedule_context"}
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

{statement "Sim.key_schedule_base_refines_base"}

{statement "Sim.key_schedule_base_refines"}
::::
:::::::

## ComputeNonce and IncrementSeq in single-shot mode
%%%
tag := "rfc9180-nonce"
number := false
%%%

:::::::card
::::::cols
:::::col "rfc" (sections := "5.2")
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
{rustOf "Ref.ComputeNonce"}

{rustOf "Ref.IncrementSeq"}
:::::
:::::col "ref-lean"
{leanText "Ref.ComputeNonce"}

{leanText "Ref.IncrementSeq"}
:::::
:::::col "real-rust"
{rustOf "Real.Context.compute_nonce"}

{rustOf "Real.Context.increment_seq"}
:::::
:::::col "real-lean"
{definition "Real.Context.compute_nonce"}

{definition "Real.Context.increment_seq"}
:::::
::::::
::::results
{badge "proved"}[proved, inside the step theorems]

In single-shot mode, these steps are part of the context seal or open on the new context, at
sequence number 0. The cards {ref "ms-nonce"}[ComputeNonce] and
{ref "ms-increment"}[IncrementSeq] of the second walkthrough give the lemmas for every sequence
number, and the cards {ref "rfc9180-context-seal"}[ContextS.Seal] and
{ref "rfc9180-context-open"}[ContextR.Open] say when each side runs them. Theorem 2 of the
chapter {ref "hpke"}[HPKE] uses the lemmas. No relational theorem is about these steps alone.
::::
:::::::

# The seal path
%%%
tag := "rfc9180-seal-path"
number := false
%%%

Only `seal` runs these steps.

## Encap and DeriveKeyPair
%%%
tag := "rfc9180-encap"
number := false
%%%

:::::::card
::::::cols
:::::col "rfc" (sections := "4, 4.1, 7.1.3")
```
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
{rustOf "Ref.hpke_kem.Encap"}

{rustOf "Ref.hpke_kem.DeriveKeyPair"}
:::::
:::::col "ref-lean"
{definition "Ref.hpke_kem.Encap"}

{definition "Ref.hpke_kem.DeriveKeyPair"}
:::::
:::::col "real-rust"
{rustOf "Real.kem.encaps"}

{rustOf "Real.dh_kem.encaps"}

{rustOf "Real.dh_kem.derive_key_pair"}
:::::
:::::col "real-lean"
{definition "Real.kem.encaps"}

{definition "Real.dh_kem.encaps"}
:::::
::::::
::::results
{badge "proved"}[proved against the reference, 32-byte keys]

The reference takes the randomness of `GenerateKeyPair` as an argument. hpke-rs draws 32
bytes from the generator of the provider. The premise `RngYields` makes these bytes the
argument of the reference. The theorem needs a 32-byte `pkR`. Both sides return an error
exactly when the X25519 output is all zero.

{statement "Sim.encap_refines"}
::::
:::::::

## SetupBaseS
%%%
tag := "rfc9180-setup-s"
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
```
:::::
:::::col "ref-rust"
{rustOf "Ref.SetupBaseS"}
:::::
:::::col "ref-lean"
{definition "Ref.SetupBaseS"}
:::::
:::::col "real-rust"
{rustOf "Real.Hpke.setup_sender"}
:::::
:::::col "real-lean"
{definition "Real.Hpke.setup_sender"}
:::::
::::::
::::results
{badge "proved"}[proved against the reference]

hpke-rs implements all four modes in `setup_sender`. The theorem calls it in base mode with no PSK,
no PSK identifier and no sender key. The provider meets `SetupSpec`. The keys have 32 bytes.
Both sides return an error exactly when the X25519 output is all zero.

{statement "Sim.setup_sender_refines"}
::::
:::::::

## ContextS.Seal
%%%
tag := "rfc9180-context-seal"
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
:::::
:::::col "ref-rust"
{rustOf "Ref.ContextS_Seal"}

{rustOf "Ref.hpke_aead.AeadSeal"}

{rustItem "tracks/hpke/shim/hacspec_cryptolib/src/cryptolib.rs" "pub fn aead_encrypt("}
:::::
:::::col "ref-lean"
{leanText "Ref.ContextS_Seal"}

{definition "Ref.hpke_aead.AeadSeal"}

{definition "hacspec_cryptolib.aead_encrypt"}
:::::
:::::col "real-rust"
{rustOf "Real.Context.seal"}

{rustItem "tracks/hpke/real-work/traits/src/lib.rs" "fn aead_seal("}
:::::
:::::col "real-lean"
{definition "Real.Context.seal"}
:::::
::::::
::::results
{badge "proved"}[proved against the reference, for every sequence number]

Theorem 2 of the chapter {ref "hpke"}[HPKE], seal case. Single-shot seal calls `ContextS_Seal`
in the reference and `Context::seal` in hpke-rs on the new context, and then drops the context.
For an AEAD with a model, each computes the nonce, calls the AEAD and, if the AEAD succeeds,
increments the counter ({ref "rfc9180-nonce"}[ComputeNonce and IncrementSeq]). The premise
`SealIsShared` states that the AEAD of the provider computes the shared AEAD model on the
domain `D`. The card {ref "ms-seal"}[ContextS.Seal] of the second walkthrough covers every
sequence number.

{statement "Sim.context_seal_refines"}
::::
:::::::

## Single-shot Seal
%%%
tag := "rfc9180-seal"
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
```
:::::
:::::col "ref-rust"
{rustOf "Ref.HpkeSeal"}
:::::
:::::col "ref-lean"
{definition "Ref.HpkeSeal"}
:::::
:::::col "real-rust"
{rustOf "Real.Hpke.seal"}
:::::
:::::col "real-lean"
{definition "Real.Hpke.seal"}
:::::
::::::
::::results
{badge "proved"}[proved against the reference]

This is a main theorem of track C. The AEAD is AES-128-GCM, AES-256-GCM or
ChaCha20-Poly1305. The provider meets `SetupSpec` and `SealIsShared` on the AEAD domain `D`, and its generator yields the randomness of the reference. Both sides
return an error exactly when the X25519 output is all zero or the shared AEAD has no value.
For the export-only AEAD, two one-sided lemmas show that both sides return an error.

Theorem 5 of the chapter {ref "hpke"}[HPKE]. The proof follows RFC 9180 section 6.1: a setup,
then one context call. Lemma 3 of the chapter (`setup_sender_sim`) relates the two setups and
gives contexts that satisfy `SimInv`. Then Theorem 2 (`context_seal_refines`, card
{ref "rfc9180-context-seal"}[ContextS.Seal]) relates the two context calls.

{statement "Sim.seal_base_refines"}
::::
:::::::

# The open path
%%%
tag := "rfc9180-open-path"
number := false
%%%

Only `open` runs these steps.

## Decap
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
{rustOf "Ref.hpke_kem.Decap"}
:::::
:::::col "ref-lean"
{definition "Ref.hpke_kem.Decap"}
:::::
:::::col "real-rust"
{rustOf "Real.kem.decaps"}

{rustOf "Real.dh_kem.decaps"}
:::::
:::::col "real-lean"
{definition "Real.kem.decaps"}

{definition "Real.dh_kem.decaps"}
:::::
::::::
::::results
{badge "proved"}[proved against the reference, 32-byte keys]

The theorem needs a 32-byte `enc` and `skR`. Both sides return an error exactly when the
X25519 output is all zero.

{statement "Sim.decap_refines"}
::::
:::::::

## SetupBaseR
%%%
tag := "rfc9180-setup-r"
number := false
%%%

:::::::card
::::::cols
:::::col "rfc" (sections := "5.1.1")
```
def SetupBaseR(enc, skR, info):
  shared_secret = Decap(enc, skR)
  return KeyScheduleR(mode_base, shared_secret, info,
                      default_psk, default_psk_id)
```
:::::
:::::col "ref-rust"
{rustOf "Ref.SetupBaseR"}
:::::
:::::col "ref-lean"
{definition "Ref.SetupBaseR"}
:::::
:::::col "real-rust"
{rustOf "Real.Hpke.setup_receiver"}
:::::
:::::col "real-lean"
{definition "Real.Hpke.setup_receiver"}
:::::
::::::
::::results
{badge "proved"}[proved against the reference]

hpke-rs implements all four modes in `setup_receiver`. The theorem calls it in base mode with no PSK,
no PSK identifier and no sender key. The provider meets `SetupSpec`. The keys have 32 bytes.
Both sides return an error exactly when the X25519 output is all zero.

{statement "Sim.setup_receiver_refines"}
::::
:::::::

## ContextR.Open
%%%
tag := "rfc9180-context-open"
number := false
%%%

:::::::card
::::::cols
:::::col "rfc" (sections := "5.2")
```
def ContextR.Open(aad, ct):
  pt = Open(self.key, self.ComputeNonce(self.seq), aad, ct)
  if pt == OpenError:
    raise OpenError
  self.IncrementSeq()
  return pt
```
:::::
:::::col "ref-rust"
{rustOf "Ref.ContextR_Open"}

{rustOf "Ref.hpke_aead.AeadOpen"}

{rustItem "tracks/hpke/shim/hacspec_cryptolib/src/cryptolib.rs" "pub fn aead_decrypt("}
:::::
:::::col "ref-lean"
{leanText "Ref.ContextR_Open"}

{definition "Ref.hpke_aead.AeadOpen"}

{definition "hacspec_cryptolib.aead_decrypt"}
:::::
:::::col "real-rust"
{rustOf "Real.Context.open"}

{rustItem "tracks/hpke/real-work/traits/src/lib.rs" "fn aead_open("}
:::::
:::::col "real-lean"
{definition "Real.Context.open"}
:::::
::::::
::::results
{badge "proved"}[proved against the reference, for every sequence number]

Theorem 2 of the chapter {ref "hpke"}[HPKE], open case. Single-shot open calls `ContextR_Open`
in the reference and `Context::open` in hpke-rs on the new context, and then drops the context.
For an AEAD with a model, each computes the nonce, calls the AEAD and, if the AEAD succeeds,
increments the counter ({ref "rfc9180-nonce"}[ComputeNonce and IncrementSeq]). The premise
`OpenIsShared` states that the AEAD of the provider computes the shared AEAD model on the
domain `D`. The card {ref "ms-open"}[ContextR.Open] of the second walkthrough covers every
sequence number.

{statement "Sim.context_open_refines"}
::::
:::::::

## Single-shot Open
%%%
tag := "rfc9180-open"
number := false
%%%

:::::::card
::::::cols
:::::col "rfc" (sections := "6.1")
```
def Open<MODE>(enc, skR, info, aad, ct, ...):
  ctx = Setup<MODE>R(enc, skR, info, ...)
  return ctx.Open(aad, ct)
```
:::::
:::::col "ref-rust"
{rustOf "Ref.HpkeOpen"}
:::::
:::::col "ref-lean"
{definition "Ref.HpkeOpen"}
:::::
:::::col "real-rust"
{rustOf "Real.Hpke.open"}
:::::
:::::col "real-lean"
{definition "Real.Hpke.open"}
:::::
::::::
::::results
{badge "proved"}[proved against the reference]

This is a main theorem of track C. The AEAD is AES-128-GCM, AES-256-GCM or
ChaCha20-Poly1305. The provider meets `SetupSpec` and `OpenIsShared` on the AEAD domain `D`. Both sides
return an error exactly when the X25519 output is all zero or the shared AEAD has no value.
For the export-only AEAD, two one-sided lemmas show that both sides return an error.

Theorem 6 of the chapter {ref "hpke"}[HPKE]. The proof follows RFC 9180 section 6.1: a setup,
then one context call. Lemma 3 of the chapter (`setup_receiver_sim`) relates the two setups and
gives contexts that satisfy `SimInv`. Then Theorem 2 (`context_open_refines`, card
{ref "rfc9180-context-open"}[ContextR.Open]) relates the two context calls.

{statement "Sim.open_base_refines"}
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
:::::col "rfc" (sections := "5.1.2, 5.1.3, 7.2")
> "The primary difference from the base case is that the psk and psk\_id values are used as ikm inputs to the KDF (instead of using the empty string)."

```
| 0x0002 | HKDF-SHA384 | 48  | [RFC5869] |
```
:::::
:::::col "ref-rust"
{rustOf "Ref.SetupPSKS"}
:::::
:::::col "ref-lean"
:::box "col-none"
No theorem uses the reference PSK and Auth paths.
:::
:::::
:::::col "real-rust"
{rustOf "Real.kem.auth_encaps"}
:::::
:::::col "real-lean"
:::box "col-none"
The PSK and Auth paths and the other KEMs are in Real.Funs, but no theorem uses them.
:::
:::::
::::::
::::results
{badge "open"}[open]

No theorem covers these parts:

1. The PSK, Auth and AuthPSK modes, `AuthEncap` and `AuthDecap`.
2. The KDFs HKDF-SHA384 and HKDF-SHA512. The reference returns an error for them, because
   its crypto library supports only SHA-256 for HKDF.
3. The KEMs other than DHKEM(X25519, HKDF-SHA256), and the KEM and setup refinement
   theorems for X25519 keys of another length than 32 bytes. For such keys,
   `seal_base_refines_any_key` and `open_base_refines_any_key` cover seal and open under
   the premise `DhRejectsLen`. One-sided lemmas show that the KEM of each side returns an
   error, the real side under `DhRejectsLen`.
::::
:::::::

# Definitions used by the results
%%%
tag := "rfc9180-definitions"
number := false
%%%

The relational triple and the output relations:

{definition "Sim.rel"}

{definition "Sim.OkRel"}

{definition "Sim.EncapRel"}

{definition "Sim.DecapRel"}

{definition "Sim.CtxRel"}

{definition "Sim.KsRel"}

{definition "Sim.SetupSRel"}

{definition "Sim.SetupRRel"}

{definition "Sim.SealRel"}

{definition "Sim.OpenRel"}

The relations between the identifiers of the two sides:

{definition "Sim.KdfRel"}

{definition "Sim.KemRel"}

{definition "Sim.KdfIdRel"}

{definition "Sim.AeadRel"}

{definition "Sim.realAead"}

{definition "Sim.refAead"}

The premises on the provider:

{definition "Sim.ExtractIsShared"}

{definition "Sim.ExtractIsSharedOn"}

{definition "Sim.baseExtractDom"}

{definition "Sim.ExpandIsShared"}

{definition "Sim.ExpandIsSharedOn"}

{definition "Sim.baseExpandDom"}

{definition "Sim.LengthsStd"}

{definition "Sim.PkIsShared"}

{definition "Sim.AeadDomain"}

{definition "Sim.SealIsShared"}

{definition "Sim.OpenIsShared"}

{definition "Sim.RngYields"}

{definition "Sim.SetupSpec"}

{definition "Sim.ProviderSpec"}

The constants:

{definition "Sim.RefPure.maxInfoLen"}

{definition "Sim.nhRef"}

{definition "Sim.kdfHash"}

{definition "Sim.refHash"}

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
