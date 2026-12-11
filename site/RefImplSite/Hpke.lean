import VersoManual
import RefImplSite.Card
import HpkeSim.KeySchedule
import HpkeSim.Witness
import RefImplSite.Heading
import RefImplSite.Rfc9180

/-! Chapter: HPKE (track C). Its sections are `heading` blocks, so that they stay on one page. The
RFC 9180 page is its only subchapter. -/

open Verso.Genre Manual
open Verso.Genre.Manual.InlineLean
open RefImplSite

set_option doc.verso true
set_option linter.hashCommand false
set_option verso.docstring.allowMissing true

#doc (Manual) "HPKE" =>
%%%
tag := "hpke"
file := "hpke"
%%%

:::box "site-lead"
*Summary.* Track C relates the key schedule of hpke-rs at commit `e1a4b12d` to the key schedule of
hpke-spec, a hacspec reference for RFC 9180. The main theorem,
{name Sim.key_schedule_base_refines}`key_schedule_base_refines`, states the following. Let
the mode be base mode, let the KDF (key derivation function) be HKDF-SHA256, and let the
PSK (pre-shared key) and the PSK identifier be empty on both sides. Let the two programs
receive equal shared secrets, equal `info` bytes of bounded length, and corresponding
identifiers of the KEM (key encapsulation mechanism), the KDF and the AEAD (authenticated
encryption with associated data). Let the provider of hpke-rs satisfy the four premises of
section 3. Then both programs return a context without a panic, an overflow or divergence,
and the two contexts have equal key, base nonce, sequence number and exporter secret.

The theorem is a statement about the Lean translations of the two programs. Its reading as
a statement about the Rust programs and RFC 9180 rests on the parts listed in section 7.
:::

This chapter applies the [refinement method](./) to the key schedule of HPKE
([RFC 9180](https://www.rfc-editor.org/rfc/rfc9180)). The reference $`S` is the
[hacspec specification of HPKE](https://github.com/celabshq/hpke-spec/tree/7ec8ab0989229b93ddcf20357aa8545e57c3c82e)
(hpke-spec). The implementation $`I` is
[hpke-rs at commit `e1a4b12d`](https://github.com/cryspen/hpke-rs/tree/e1a4b12d3e630c713a89e97a2a91e4a597f3fc82).
The result is a unit theorem. It covers the key schedule, not the public `seal` and `open`
API. The subchapter {ref "rfc9180"}[RFC 9180 and the Lean proofs] puts the parts of the RFC
that the track touches next to the code and the theorems.

:::heading "1. The two programs"
:::

The reference is {name Ref.KeySchedule}`KeySchedule` from hpke-spec, a hacspec
specification of 2022, at commit `7ec8ab0`. Compared with commit `85429a9` of 2022, that
commit adds the Apache-2.0 license and corrects one word in a comment. The repository holds a copy of hpke-spec in
`tracks/hpke/ref-shim/`, built by a script from a clone and a patch. The patch changes the
manifests and the toolchain files and adds a lockfile. The Rust sources are unchanged. Aeneas cannot read the hacspec
library, because of the supertraits of its sequence trait. A plain-Rust shim of 119 lines
with the same names replaces that library. A second shim of 60 lines gives the signatures of
the 8 functions of the crypto library, and Charon treats them as opaque. The spec source
files are unchanged. The extraction of the reference starts from `KeySchedule`. So the
reference functions above it, for example the KEM and the setup functions, are not in Lean.

The implementation is hpke-rs at commit `e1a4b12d`. This commit is 21 commits after the release 0.6.1, and its manifest still gives version 0.6.1. Between the tag `v0.6.1` and this commit, `Hpke::key_schedule` and `src/kdf.rs` did not change. Other files changed, among them `dh_kem::derive_key_pair` and the random-generator traits. hpke-rs is generic over the trait `HpkeCrypto`, which
supplies cryptographic primitives such as HKDF, Diffie-Hellman and the AEAD. In this chapter, a _provider_ is an instance of
`HpkeCrypto`. Aeneas turns the trait into a structure. Each Lean function that translates a
function generic over `HpkeCrypto` takes a provider as an argument. One source line changed
for the extraction: `label: &'static str` became `label: &str`. The extraction starts from
all public items of hpke-rs, with no Cargo feature enabled. The RustCrypto provider does not
extract, so the Lean code has no translation of a Rust provider. The only provider in Lean
is a hand-written witness (section 3).

:::heading "2. The theorems"
:::

*Relational triple.* For Lean programs `m₁` and `m₂` and a relation `R`,
{name Sim.rel}`rel m₁ m₂ R` holds if `m₁` returns `ok a`, `m₂` returns `ok b`, and `R a b`
holds. A panic, an overflow or divergence on either side makes it false. In the notation of
the [refinement method](./), the hypotheses of a theorem are $`R_{in}` and the relation of
its conclusion is $`R_{out}`.

*Output relations.* {name Sim.KsRel}`KsRel r s` holds if both results are `Ok` and the two
contexts have equal key, base nonce, sequence number and exporter secret. The real context
also holds a copy of the `Hpke` value with a new random generator. `KsRel` does not compare
it. {name Sim.OkRel}`OkRel r s` holds if both results are `Ok` with equal bytes.

*Theorem (key schedule).* {name Sim.key_schedule_base_refines}`key_schedule_base_refines`
has these hypotheses:

1. the mode of the `Hpke` value is base mode,
2. the provider satisfies the premises `ExtractIsShared` and `ExpandIsShared` for the KDF of
   the `Hpke` value, `LengthsStd`, and the premise that its random generator constructor
   returns `ok` (section 3),
3. the reference KDF is HKDF-SHA256,
4. the KEM, KDF and AEAD identifiers of the two sides correspond
   ({name Sim.KemRel}`KemRel`, {name Sim.KdfIdRel}`KdfIdRel`, {name Sim.AeadRel}`AeadRel`),
5. the shared secrets are equal bytes, and the `info` arguments are equal bytes,
6. the PSK and the PSK identifier are empty on both sides,
7. `200 + |info| ≤ Usize.max`.

Its conclusion is `rel (Real.Hpke.key_schedule …) (Ref.KeySchedule …) KsRel`.

*Theorems (labeled KDF).* {name Sim.labeled_extract_refines}`labeled_extract_refines` and
{name Sim.labeled_expand_refines}`labeled_expand_refines` relate `kdf::labeled_extract` and
`kdf::labeled_expand` of hpke-rs to `LabeledExtract` and `LabeledExpand` of the reference.
Their conclusion has the output relation `OkRel`. They have no hypothesis on the mode. Their
hypotheses are:

1. the reference KDF is HKDF-SHA256, and the two KDF identifiers correspond
   ({name Sim.KdfRel}`KdfRel`),
2. the provider satisfies `ExtractIsShared` (extraction) or `ExpandIsShared` (expansion) for
   that KDF,
3. the byte arguments of the two sides are equal,
4. `7 + |suite_id| + |label| + |ikm| ≤ Usize.max` (extraction) or
   `9 + |suite_id| + |label| + |info| ≤ Usize.max` (expansion),
5. for expansion only: both calls receive the same output length `L`, the key has the hash
   length, and `L ≤ 255 · Nh`, where `Nh` is the hash length in bytes of the reference KDF.

In hpke-rs the label has the Rust type `&str`. Aeneas models it as a byte slice (`Str`), and
hypothesis 3 compares its bytes with the reference label. A Rust caller can pass only valid
UTF-8. The labels of RFC 9180 are ASCII.
{name Sim.labeled_extract_refines_zero_salt}`labeled_extract_refines_zero_salt` is the
variant of `labeled_extract_refines` with the salt `[0x00]` on the real side and the empty
salt on the reference side.

:::fold "key_schedule_base_refines in Lean"
{docstring Sim.key_schedule_base_refines}
:::

:::fold "labeled_extract_refines in Lean"
{docstring Sim.labeled_extract_refines}
:::

:::fold "labeled_extract_refines_zero_salt in Lean"
{docstring Sim.labeled_extract_refines_zero_salt}
:::

:::fold "labeled_expand_refines in Lean"
{docstring Sim.labeled_expand_refines}
:::

:::heading "3. The premises on the provider"
:::

The theorems that take a provider quantify over all providers. The premises below are their
hypotheses on the provider. The key schedule theorem assumes all four. `labeled_extract_refines` and `labeled_extract_refines_zero_salt` assume only premise
1, and `labeled_expand_refines` assumes only premise 2. Here `alg` is a KDF identifier of
hpke-rs. A Lean value `ok r` is a return without a panic, an overflow or divergence, and
`.Ok v` and `.Err e` are the two cases of the Rust type `Result`.

1. {name Sim.ExtractIsShared}`ExtractIsShared inst alg`: for every salt and every input,
   `kdf_extract alg salt ikm` returns `ok (.Ok v)`, where `v` is the HKDF-Extract of the
   shared model (section 4).
2. {name Sim.ExpandIsShared}`ExpandIsShared inst alg`: for every key `prk` of the hash
   length of `alg`, every `info` and every length `L`, `kdf_expand alg prk info L` returns
   `ok r`. If the HKDF-Expand of the shared model returns `v`, then `r = .Ok v`. If the
   model fails, then `r = .Err e` for some error `e`.
3. {name Sim.LengthsStd}`LengthsStd inst`: for every AEAD and every KDF, the methods
   `aead_key_length`, `aead_nonce_length` and `kdf_digest_length` of the provider return
   `ok n`, where `n` is the value of the default method of `HpkeCrypto`. These
   are the values of RFC 9180, and 0 for the key and the nonce of the export-only AEAD, for
   which RFC 9180 gives no value.
4. The random generator constructor of the provider, `prng`, returns `ok`. hpke-rs calls it
   when it copies the `Hpke` value into the context.

No extracted provider discharges these premises. Premise 2 quantifies over every output
length `L`. The RustCrypto provider allocates the output before it checks `L`, so in Rust it
panics or aborts on a very large `L`. hpke-rs passes at most 65535. To cover this provider,
the premise must be restricted to these lengths, and the theorems restated and proved again
with the restricted premise. The witness
{name Sim.Witness.key_schedule_instance}`key_schedule_instance` shows that they can hold
together. It defines a provider whose `kdf_extract` and `kdf_expand` compute the shared
model, whose length functions return the values of premise 3, and whose `prng` returns
`ok`. Every other operation of this provider panics. The witness applies the theorem to the
suite DHKEM(X25519, HKDF-SHA256), HKDF-SHA256, AES-128-GCM, with empty inputs. This provider
is a Lean model, not a provider of hpke-rs.

:::fold "The premises in Lean"
{docstring Sim.ExtractIsShared}

{docstring Sim.ExpandIsShared}

{docstring Sim.LengthsStd}
:::

:::heading "4. The shared HKDF model"
:::

The two programs call HKDF through different interfaces. The reference calls the opaque
functions `hkdf_extract` and `hkdf_expand` of its crypto library. The real program calls the
methods of the provider. Both sides are related to one Lean model of HKDF, the module
`Shared.Hkdf`. Hand-written Lean definitions define the two functions of the crypto library
of the reference from this model, for SHA-256. The premises of section 3 relate the provider
to the same model.

The model has two opaque functions: {name Shared.hmacBlock}`hmacBlock`, HMAC on a key that
has the block length, and {name Shared.longKey}`longKey`, the hash of a key that is longer
than the block, padded to the block length. The key padding of RFC 2104 ({name Shared.normKey}`normKey`),
HKDF-Extract ({name Shared.extract}`extract`) and HKDF-Expand ({name Shared.expand}`expand`)
of RFC 5869 are defined from them. Thus the theorems state nothing about HMAC or SHA-2. They
state the structure of HKDF above HMAC.

:::fold "The HKDF model in Lean"
{docstring Shared.extract}

{docstring Shared.expand}

{docstring Shared.extract_salt_zero}

{docstring Shared.expand_ne_none}
:::

:::heading "5. Proof structure"
:::

The two control flows do not match call for call. hpke-rs groups calls into helper
functions, maps the errors after each primitive call and joins several slices in one
`concat`. The reference uses label functions and binary `concat`. So the proof steps
through each side alone. {name Sim.rel_bind_left}`rel_bind_left` takes a step of the real
program, and {name Sim.rel_bind_right}`rel_bind_right` takes a step of the reference. The
two sides meet only at the calls of the shared HKDF functions. The proof does not use the
lockstep rule {name Sim.rel_bind}`rel_bind`. Each side needs closed forms of its small
functions, and no tactic produces them yet.

Five differences of representation need a lemma or a relation:

1. The HKDF salt. In the key schedule context, hpke-rs passes the salt `[0x00]`, where
   RFC 9180 and the reference pass the empty string. HMAC pads short keys with zeros, so
   both give the same pseudorandom key ({name Shared.extract_salt_zero}`extract_salt_zero`).
2. Big-endian encoding: `to_be_bytes` against shifts.
3. Identifiers: lookup tables against enum casts.
4. Lengths: values from the provider against constants.
5. Byte strings: `Seq U8` against `Vec U8`.

Under `LengthsStd`, each HKDF-Expand of the key schedule asks for at most 255 times the
hash length. So the model returns a value there ({name Shared.expand_ne_none}`expand_ne_none`), and `KsRel` has
no error case.

:::heading "6. The KEM and DHKEM(X25519)"
:::

The key schedule receives the shared secret of the KEM as a byte string. The theorem
quantifies over all pairs of equal byte strings in this position, of any length. In HPKE
this string is the KEM output of `Nsecret` bytes. So the theorem does not depend on how the
KEM computed it. The key, the base nonce and the exporter secret depend on the
KEM only through its identifier in the suite identifier. The hpke-rs context also stores a
copy of the `Hpke` value, which holds the KEM identifier. `KsRel` does not compare it.

The hypothesis {name Sim.KemRel}`KemRel` relates the two KEM identifiers. The `KEM` type of
the reference has the five DHKEMs of RFC 9180, so `KemRel` has five cases. The key schedule
theorem covers all five, because it takes the shared secret as an input. It does not apply
to the other KEMs of hpke-rs, for example X-Wing, a hybrid of X25519 and ML-KEM-768. The
original crypto library of hpke-spec implements Diffie-Hellman only for P-256 and X25519.

No theorem relates the DHKEM of the two programs, and no theorem composes the key schedule
with DHKEM(X25519). Five points stand in the way:

1. The reference DHKEM is not in Lean, because its extraction starts from `KeySchedule`.
2. The DHKEM function `ExtractAndExpand` calls `LabeledExtract` and `LabeledExpand` with the
   KDF of the KEM. For DHKEM(X25519, HKDF-SHA256) this KDF is HKDF-SHA256, the KDF that the
   labeled KDF theorems need. A theorem for `ExtractAndExpand` also needs the provider
   premises for this KDF and the hypotheses of these theorems on the arguments.
3. The Diffie-Hellman function needs a shared X25519 model, with a premise on the provider,
   as for HKDF. Track B proves x25519-dalek 2.0.1 against an X25519 reference (chapter
   {ref "x25519"}[X25519]). hpke-rs calls the Diffie-Hellman function of the provider. The
   RustCrypto provider implements it for X25519 with x25519-dalek (version 2 in its
   manifest, 2.0.1 in the build of this project) and adds length checks and the all-zero
   check. A premise, or a proof of this wrapper, must relate the provider to the result of
   track B. Track B uses the hacspec curve25519 spec of hacspec/specs as its reference. The
   reference of this track calls `x25519_scalarmult` of the hacspec/hacspec repository. A
   proof or a review must also relate these two X25519 functions. The RustCrypto provider rejects X25519 keys that do not have 32 bytes. The
   reference checks the length only with a debug assertion of hacspec. In a release build
   it pads a shorter key with zeros and panics on a longer key. A DHKEM theorem must
   require 32-byte keys and encapsulated values, or relate these behaviors.
4. RFC 9180, section 7.1.4, requires recipients to abort when the X25519 Diffie-Hellman
   output is all zero. hpke-spec and its original crypto library pass this output to
   `ExtractAndExpand` without the check.
   hpke-rs leaves the check to the provider, and the RustCrypto provider rejects the
   all-zero value. A DHKEM theorem must exclude these inputs or relate the error of hpke-rs
   to a success of the reference.
5. `Encap` is randomized. The reference takes the ephemeral randomness as an argument.
   hpke-rs draws it from the random generator of the provider, inside `kem::encaps`. Both
   derive the ephemeral key pair with `DeriveKeyPair` (RFC 9180, section 7.1.3). A theorem
   needs a premise or a hypothesis that makes the two randomness inputs equal. On the real
   side, `dh_kem::derive_key_pair` is an axiom of the extraction, and the public key comes
   from the method `secret_to_public` of the provider. Both need a translation or a
   premise.

libsignal encrypts with hpke-rs 0.7.0 in base mode with the suite
DHKEM(X25519, HKDF-SHA256), HKDF-SHA256, AES-256-GCM, through its own provider. The theorem
is about hpke-rs at commit `e1a4b12d` and its key schedule only. This repository has no checked comparison of this commit with 0.7.0,
and no theorem discharges the premises for the libsignal provider. The original crypto
library of hpke-spec does not implement AES-256-GCM, the AEAD of this suite.

:::heading "7. From the Lean theorem to the Rust programs"
:::

The Lean kernel checks the theorem under its hypotheses and the axioms that
`#print axioms` lists. Beyond the three standard axioms `propext`, `Classical.choice` and
`Quot.sound`, the main theorem depends on 28 axioms. 4 are formatting declarations. One is
the type `Formatter` of the Aeneas library, which occurs in the type of the provider
structure. The other 3 are functions of the real extraction. In the code that the key
schedule calls, they occur only on error paths. 24 are auxiliary axioms of `native_decide`: 11 come from the
generated code and 13 come from the proofs. They trust the Lean compiler as well as the
kernel.

The theorem is about the Lean translations, and its premises are about the HKDF model. Its
reading as a statement about the Rust programs and RFC 9180 rests on these parts, which no
proof checks:

1. Charon, Aeneas and the Aeneas Lean library translate the two programs faithfully.
2. The shim of the hacspec library computes the same as the original library. The
   known-answer tests of the spec do not compile against the shim.
3. The Lean model of the crypto library of the reference agrees with the original library.
   It defines `hkdf_extract` and `hkdf_expand` from the shared model for SHA-256. For SHA-384
   and SHA-512 it returns an error, as the original library does. For this reason the
   theorem needs HKDF-SHA256.
4. The Lean models of 6 `std` functions on the real side agree with the Rust functions on
   the success paths of the theorems, when the Rust allocations succeed. The model of
   `<[T]>::join` allows up to `Usize.max` elements, more than a Rust `Vec` can hold. The
   model of `fmt::format` returns one unspecified string, and only error paths call it.
5. The opaque functions of the HKDF model stand for HMAC as RFC 2104 defines it, and a
   provider meets the premises of section 3.
6. The key schedule and the labeled KDF functions of hpke-spec are a correct reading of
   RFC 9180, sections 4 and 5.1. This project does not check it, and the reference behind
   its shim never ran the RFC test vectors. Other parts of hpke-spec differ from the RFC,
   for example in the all-zero check (section 6).

In Aeneas, `Usize.max` depends on the platform: it is $`2^{32} - 1` or $`2^{64} - 1`.
RFC 9180, section 7.2.1, limits `info` to $`2^{61} - 91` bytes for HKDF-SHA256. On a 64-bit
platform, hypothesis 7 admits longer `info` values. On such inputs the theorem relates the
two Lean translations, but RFC 9180 does not define the key schedule, and a Rust `Vec`
cannot hold more than `isize::MAX` bytes. On a 32-bit platform,
hypothesis 7 is stronger than the limit of the RFC. On such a platform, the original hacspec
SHA-256 computes the bit length of its input in `usize`, and this overflows for inputs of
$`2^{29}` bytes or more. On HKDF inputs of about $`2^{29}` bytes or more, the Lean model of
the crypto library can differ from the original library (item 3). In the key schedule
this concerns `info` and the shared secret, which is the salt of the extraction of
`secret`. A shared secret from one of the five DHKEMs has at most 64 bytes, so for these
KEMs only `info` can reach the limit. In the labeled KDF theorems it concerns the suite
identifier, the label, `ikm` and `info`, and the salt of `labeled_extract_refines`. A salt
longer than the block is hashed as the HMAC key.

The
[track README](https://github.com/Beneficial-AI-Foundation/ref-impl-simulation/blob/main/tracks/hpke/README.md)
lists the axioms and the models.

:::heading "8. What is not covered"
:::

The key schedule theorem covers one function, in base mode, with one KDF. Full refinement of base-mode
HPKE needs five more results: the extraction of the reference API above `KeySchedule`, the
KEM, the context, the AEAD and the composition of all layers into theorems for `seal`,
`open` and the secret export functions. `seal` and `open` change the sequence number, and `export`
reads the exporter secret. So the context needs a forward simulation: a relation between
the two contexts that holds at the start. On success, matching calls of `seal` and `open`
must return related results and related next contexts. On failure, the two errors must
correspond. `KsRel` gives the start for the key, the base nonce, the sequence number and
the exporter secret. The relation must also carry the correspondence of the configuration,
which hpke-rs stores in its context and the reference takes as an argument. The nonce computation of hpke-rs calls `util::xor_bytes`, which is an axiom in the extraction. The context proof needs a model of it and a lemma that equal base nonces and sequence numbers give equal nonces. The reference counter is a `u32`, and its
increment overflows at $`2^{32} - 1`, before the reference reaches its own limit of
$`2^{96} - 1`. The counter of hpke-rs is a `u64` with an overflow check. So the forward
simulation needs the counter to stay below $`2^{32} - 1` before each increment, which
allows $`2^{32} - 1` messages. For the export-only AEAD, the context functions `seal` and
`open` of hpke-rs return `InvalidConfig`, but the reference context functions underflow in
`ComputeNonce`. So a theorem for the context functions `seal` and `open` applies only to
the other AEADs. Context `export` computes no nonce, and both programs accept it with the
export-only AEAD. In
the single-shot API, both sides return an error for this AEAD. hpke-rs implements
single-shot encryption with the context methods, and the reference calls the AEAD directly
with the key and the base nonce of the setup. So a single-shot theorem needs only the first
context step. In base mode, hpke-rs takes optional PSK arguments and rejects a nonempty PSK, as RFC 9180 requires. The reference single-shot functions ignore them in base mode. So a single-shot theorem needs absent or empty PSK inputs on the hpke-rs side. The original crypto library of hpke-spec
implements only AES-128-GCM and ChaCha20-Poly1305. The PSK, Auth and AuthPSK modes need the same chain
with their own setup functions. For HKDF-SHA384 and HKDF-SHA512 the reference returns an
error. So a theorem with the relation `KsRel`, which needs `Ok` on both sides, cannot relate
the two programs there.

A comparison of the two programs during the proof found three differences:

1. In the key schedule context, hpke-rs passes the salt `[0x00]` where the RFC passes the
   empty string. Both give the same pseudorandom key (section 5).
2. In the PSK and AuthPSK modes, with a nonempty PSK identifier, hpke-rs rejects a nonempty
   PSK of fewer than 32 bytes, and the reference accepts it. RFC 9180 puts no length check
   in the pseudocode of `VerifyPSKInputs`, and the reference follows that pseudocode.
   RFC 9180, section 9.5, requires at least 32 bytes of entropy in the PSK, so a PSK that
   meets this requirement has at least 32 bytes.
3. In `LabeledExpand`, hpke-rs rejects `L > 65535` and leaves the check against
   `255 · Nh` to the provider. The reference rejects `L > 255 · Nh`.

The theorems do not cover the second difference. The key schedule theorem assumes base mode
and empty PSK inputs, and the labeled KDF theorems do not involve the PSK. They exclude the
third difference by the hypothesis `L ≤ 255 · Nh` of `labeled_expand_refines` and by
`LengthsStd` in the key schedule theorem.

Related work: the [report on SymCrypt](https://arxiv.org/abs/2609.15648) by Microsoft
describes an experimental verification of HPKE over ML-KEM with Aeneas and Lean.

The
[track README](https://github.com/Beneficial-AI-Foundation/ref-impl-simulation/blob/main/tracks/hpke/README.md)
gives the theorems and the trusted base. Its
[appendix](https://github.com/Beneficial-AI-Foundation/ref-impl-simulation/blob/main/tracks/hpke/appendix.md)
gives the sources at their commits, the edits and the steps to reproduce the proofs.

{include 1 RefImplSite.Rfc9180}
