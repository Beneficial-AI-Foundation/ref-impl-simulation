import VersoManual
import RefImplSite.Card
import RefImplSite.Extract
import HpkeSim.KeySchedule

/-! Chapter: the parts of RFC 9180 that track C touches, each next to the Lean declarations of
track C. -/

open Verso.Genre Manual
open Verso.Genre.Manual.InlineLean
open RefImplSite

set_option doc.verso true
set_option linter.hashCommand false
set_option verso.docstring.allowMissing true
set_option refImplSite.cards "hpke"

#doc (Manual) "RFC 9180 and the Lean proofs" =>
%%%
tag := "rfc9180"
file := "rfc9180"
htmlSplit := .never
%%%

This page walks through the parts of [RFC 9180](https://www.rfc-editor.org/rfc/rfc9180) that
track C touches: the labeled KDF functions, the key schedule in base mode and the DHKEM. Each
card has five columns:

1. RFC 9180: unchanged quotes from the RFC. A script checks each quote against the RFC
   text.
2. Reference, Rust: a link to the hpke-spec source (a function, or its tests in the last
   card), and, in the two KDF cards, the shim function that Aeneas reads in place of the
   crypto library. hpke-spec has no license, so the site does not show its code.
3. Reference, Lean: the Aeneas translation of hpke-spec behind the shim, and, in the two KDF
   cards, the hand-written Lean model of the crypto library function.
4. hpke-rs, Rust: the functions of hpke-rs at commit `e1a4b12d`, and, where it applies, the method of the
   trait `HpkeCrypto` (crate hpke-rs-crypto, same commit) that they call, or the test that runs the
   RFC test vectors for the suites that the RustCrypto provider supports.
5. hpke-rs, Lean: the Aeneas translations of the hpke-rs functions of column 4. The test of
   the last card has no translation, so that column holds a note instead. A method of
   `HpkeCrypto` is a field of a structure in Lean and has no definition to show. The default
   bodies of the three length methods are axioms in the Lean translation.

Columns 2 to 5 hold only code copied from the sources when the site builds, and notes of
one line: links to hpke-spec, and notes in place of code that a column does not have. Each piece of code names its crate or module, its file
and its lines, with a link to the file. Below the columns, each card shows the theorems that
relate the reference and hpke-rs, or says that there are none.

Click the head of a column to fold or expand it. The buttons below do this for all cards.
The Lean code is plain text.

The badges name the claim:

* {badge "proved"}[proved against the reference] A Lean theorem relates the Aeneas
  translations of hpke-rs and of the reference. Where the card says so, two lemmas, one
  for each translation, give the two results in the same closed form. The card shows the hypotheses. Some of
  them are premises on the provider. That the reference matches the RFC rests on review,
  not on a proof or on tests.
* {badge "open"}[open] The code exists on one side or on both sides, but no theorem covers
  it.

Each theorem states its own hypotheses. The theorems that take a provider quantify over all
providers. The theorems on HKDF need HKDF-SHA256 on the reference side and the premises on
the provider of the chapter {ref "hpke"}[HPKE] for that KDF. Only the key schedule theorem and
the two lemmas of the VerifyPSKInputs card need base mode. The theorems are about return
values, not about side effects such as the erasure of
secrets.

:::table +header
* * Part of RFC 9180
  * Section
  * Status
* * {ref "rfc9180-extract"}[LabeledExtract]
  * 4
  * {badge "proved"}[proved]
* * {ref "rfc9180-expand"}[LabeledExpand]
  * 4
  * {badge "proved"}[proved]
* * {ref "rfc9180-suite"}[The suite identifier]
  * 5.1
  * {badge "proved"}[proved, inside the key schedule]
* * {ref "rfc9180-verify"}[VerifyPSKInputs]
  * 5.1, 5.1.2
  * {badge "proved"}[proved, base mode with empty PSK inputs]
* * {ref "rfc9180-ks"}[The key schedule]
  * 5.1, 7.2
  * {badge "proved"}[proved, base mode, HKDF-SHA256, empty PSK inputs]
* * {ref "rfc9180-dhkem"}[The DHKEM]
  * 4.1
  * {badge "open"}[open]
* * {ref "rfc9180-not-covered"}[Context, secret export, other modes, test vectors]
  * 5.1.2, 5.1.3, 5.1.4, 5.2, 5.3, A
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
:::box "col-none"
[LabeledExtract in hpke-spec](https://github.com/cryspen/hpke-spec/blob/85429a9ab519ca6eb5b286294203cefe75399223/kdf/src/kdf.rs#L100-L118), not shown: hpke-spec has no license.
:::

{rustItem "tracks/hpke/shim/hacspec_cryptolib/src/cryptolib.rs" "pub fn hkdf_extract("}
:::::
:::::col "ref-lean"
{leanText "Ref.hpke_kdf.LabeledExtract"}

{leanText "hacspec_cryptolib.hkdf_extract"}
:::::
:::::col "real-rust"
{rustOf "Real.kdf.labeled_extract"}

{rustItem "tracks/hpke/real-work/traits/src/lib.rs" "fn kdf_extract("}
:::::
:::::col "real-lean"
{leanText "Real.kdf.labeled_extract"}
:::::
::::::
::::results
{badge "proved"}[proved against the reference]

{statement "Sim.labeled_extract_refines"}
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
:::box "col-none"
[LabeledExpand in hpke-spec](https://github.com/cryspen/hpke-spec/blob/85429a9ab519ca6eb5b286294203cefe75399223/kdf/src/kdf.rs#L128-L156), not shown: hpke-spec has no license.
:::

{rustItem "tracks/hpke/shim/hacspec_cryptolib/src/cryptolib.rs" "pub fn hkdf_expand("}
:::::
:::::col "ref-lean"
{leanText "Ref.hpke_kdf.LabeledExpand"}

{leanText "hacspec_cryptolib.hkdf_expand"}
:::::
:::::col "real-rust"
{rustOf "Real.kdf.labeled_expand"}

{rustItem "tracks/hpke/real-work/traits/src/lib.rs" "fn kdf_expand("}
:::::
:::::col "real-lean"
{leanText "Real.kdf.labeled_expand"}
:::::
::::::
::::results
{badge "proved"}[proved against the reference]

The theorem needs `L ≤ 255 * Nh`, where `L` is the output length that both calls receive
and `Nh` is the hash length in bytes of the reference KDF. The reference rejects a larger `L`. hpke-rs rejects only
`L > 65535` and leaves the rest to the provider.

{statement "Sim.labeled_expand_refines"}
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
:::box "col-none"
[suite\_id in hpke-spec](https://github.com/cryspen/hpke-spec/blob/85429a9ab519ca6eb5b286294203cefe75399223/hpke/src/hpke.rs#L164-L170), not shown: hpke-spec has no license.
:::
:::::
:::::col "ref-lean"
{leanText "Ref.suite_id"}
:::::
:::::col "real-rust"
{rustOf "Real.Hpke.ciphersuite"}
:::::
:::::col "real-lean"
{leanText "Real.Hpke.ciphersuite"}
:::::
::::::
::::results
{badge "proved"}[proved against the reference, inside the key schedule]

No theorem relates the two functions alone. The proof of `Sim.key_schedule_base_refines`
computes each side in closed form with these two lemmas.

{statement "Sim.ref_suite_id"}

{statement "Sim.real_ciphersuite"}
::::
:::::::

# VerifyPSKInputs
%%%
tag := "rfc9180-verify"
number := false
%%%

:::::::card
::::::cols
:::::col "rfc" (sections := "5.1, 5.1.2")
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

> "The PSK MUST have at least 32 bytes of entropy and SHOULD be of length Nh bytes or longer."
:::::
:::::col "ref-rust"
:::box "col-none"
[VerifyPSKInputs in hpke-spec](https://github.com/cryspen/hpke-spec/blob/85429a9ab519ca6eb5b286294203cefe75399223/hpke/src/hpke.rs#L216-L234), not shown: hpke-spec has no license.
:::
:::::
:::::col "ref-lean"
{leanText "Ref.VerifyPSKInputs"}
:::::
:::::col "real-rust"
{rustOf "Real.Hpke.verify_psk_inputs"}
:::::
:::::col "real-lean"
{leanText "Real.Hpke.verify_psk_inputs"}
:::::
::::::
::::results
{badge "proved"}[proved against the reference, base mode with empty PSK inputs]

The two lemmas state that both checks return `Ok ()` in base mode with an empty PSK and an
empty PSK identifier. No lemma covers the other inputs. In the PSK and AuthPSK modes, with a
nonempty PSK identifier, hpke-rs rejects a nonempty PSK of fewer than 32 bytes, and the
reference accepts it. RFC 9180 puts no length check in the pseudocode of `VerifyPSKInputs`,
and the reference follows that pseudocode. RFC 9180, section 9.5, requires at least 32 bytes
of entropy in the PSK, so a PSK that meets this requirement has at least 32 bytes.

{statement "Sim.ref_verify_base"}

{statement "Sim.real_verify_base"}
::::
:::::::

# The key schedule
%%%
tag := "rfc9180-ks"
number := false
%%%

:::::::card
::::::cols
:::::col "rfc" (sections := "5.1, 7.2")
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
| 0x0001 | HKDF-SHA256 | 32  | [RFC5869] |
```
:::::
:::::col "ref-rust"
:::box "col-none"
[KeySchedule in hpke-spec](https://github.com/cryspen/hpke-spec/blob/85429a9ab519ca6eb5b286294203cefe75399223/hpke/src/hpke.rs#L317-L373), not shown: hpke-spec has no license.
:::
:::::
:::::col "ref-lean"
{leanText "Ref.KeySchedule"}
:::::
:::::col "real-rust"
{rustOf "Real.Hpke.key_schedule"}

{rustOf "Real.Hpke.key_schedule_context"}

{rustItem "tracks/hpke/real-work/traits/src/lib.rs" "fn kdf_digest_length("}
:::::
:::::col "real-lean"
{leanText "Real.Hpke.key_schedule"}

{leanText "Real.Hpke.key_schedule_context"}
:::::
::::::
::::results
{badge "proved"}[proved against the reference, base mode, HKDF-SHA256, empty PSK inputs]

hpke-rs computes `psk_id_hash` and `info_hash` with the salt `[0x00]`, where the RFC and the
reference use the empty salt. The second theorem shows that the two salts give the same
bytes. The first theorem uses the same fact.

{statement "Sim.key_schedule_base_refines"}

{statement "Sim.labeled_extract_refines_zero_salt"}
::::
:::::::

# The DHKEM
%%%
tag := "rfc9180-dhkem"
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

def Encap(pkR):
  skE, pkE = GenerateKeyPair()
  dh = DH(skE, pkR)
  enc = SerializePublicKey(pkE)

  pkRm = SerializePublicKey(pkR)
  kem_context = concat(enc, pkRm)

  shared_secret = ExtractAndExpand(dh, kem_context)
  return shared_secret, enc
```

```
suite_id = concat("KEM", I2OSP(kem_id, 2))
```

> "For X25519 and X448, the size Ndh is equal to 32 and 56, respectively (see \[RFC7748\], Section 5)."
:::::
:::::col "ref-rust"
:::box "col-none"
[ExtractAndExpand](https://github.com/cryspen/hpke-spec/blob/85429a9ab519ca6eb5b286294203cefe75399223/kem/src/kem.rs#L318-L334) and [Encap](https://github.com/cryspen/hpke-spec/blob/85429a9ab519ca6eb5b286294203cefe75399223/kem/src/kem.rs#L484-L494) in hpke-spec, not shown: hpke-spec has no license.
:::
:::::
:::::col "ref-lean"
:::box "col-none"
Not in Lean: the extraction of the reference starts from KeySchedule.
:::
:::::
:::::col "real-rust"
{rustOf "Real.dh_kem.extract_and_expand"}

{rustOf "Real.dh_kem.encaps"}
:::::
:::::col "real-lean"
{leanText "Real.dh_kem.extract_and_expand"}

{leanText "Real.dh_kem.encaps"}
:::::
::::::
::::results
{badge "open"}[open]

No theorem. The reference DHKEM is not in Lean. `ExtractAndExpand` calls `LabeledExtract`
and `LabeledExpand` with the KDF of the KEM. For DHKEM(X25519, HKDF-SHA256) this KDF is
HKDF-SHA256, the KDF that the theorems of the first two cards need. The Diffie-Hellman
function is a method of the provider, and no premise relates it to a model of X25519. The
ephemeral randomness is an argument of the reference `Encap`, and hpke-rs draws it from the
random generator of the provider.
::::
:::::::

# Not covered
%%%
tag := "rfc9180-not-covered"
number := false
%%%

:::::::card
::::::cols
:::::col "rfc" (sections := "5.1.2, 5.1.3, 5.1.4, 5.2, 5.3, A")
> "The primary difference from the base case is that the psk and psk\_id values are used as ikm inputs to the KDF (instead of using the empty string)."

> "In order to avoid nonce reuse, however, this encryption must be stateful."

> "HPKE provides an interface for exporting secrets from the encryption context using a variable-length pseudorandom function (PRF), similar to the TLS 1.3 exporter interface (see \[RFC8446\], Section 7.5)."

> "Each section below contains test vectors for a single HPKE ciphersuite and contains the following values:"
:::::
:::::col "ref-rust"
:::box "col-none"
[The tests of hpke-spec](https://github.com/cryspen/hpke-spec/tree/85429a9ab519ca6eb5b286294203cefe75399223/hpke/tests) do not compile against the shim.
:::
:::::
:::::col "ref-lean"
:::box "col-none"
KeySchedule, which returns the context as a tuple, is in Lean for all modes. The context operations and the setup functions are not.
:::
:::::
:::::col "real-rust"
{rustItem "tracks/hpke/real-work/tests/test_hpke_kat.rs" "fn kats_rust_crypto("}
:::::
:::::col "real-lean"
:::box "col-none"
Context::seal, Context::open and Context::export are in Real.Funs, but no theorem uses them.
:::
:::::
::::::
::::results
{badge "open"}[open]

No theorem. The context needs a forward simulation, and the PSK, Auth and AuthPSK modes need their
own setup functions. In this repository, only hpke-rs runs the RFC test vectors. The tests
of hpke-spec run the vectors of the suites that its original crypto library supports:
DHKEM(X25519) or DHKEM(P-256), HKDF-SHA256, and ChaCha20-Poly1305 or AES-128-GCM, with
AES-128-GCM only on x86-64. They do not compile against the shim.
::::
:::::::

# Definitions used by the results
%%%
tag := "rfc9180-definitions"
number := false
%%%

{definition "Sim.rel"}

{definition "Sim.OkRel"}

{definition "Sim.KsRel"}

{definition "Sim.CtxRel"}

{definition "Sim.KdfRel"}

{definition "Sim.KemRel"}

{definition "Sim.KdfIdRel"}

{definition "Sim.AeadRel"}

{definition "Sim.ExtractIsShared"}

{definition "Sim.ExpandIsShared"}

{definition "Sim.LengthsStd"}

{definition "Sim.nhRef"}

{definition "Sim.kdfHash"}

{definition "Shared.hashLen"}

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
