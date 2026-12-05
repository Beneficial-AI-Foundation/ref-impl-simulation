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
*In short.* We proved in Lean that the key schedule of hpke-rs 0.6.1 computes the same
key, base nonce, sequence number and exporter secret as the hacspec reference of RFC 9180.
The theorem covers base mode with HKDF-SHA256. It holds for every crypto provider that
meets four premises. It holds for every shared secret, so it does not depend on how the KEM
computed it.

The theorem is about the Lean translations of the two programs. To read it as a statement
about the Rust code, we trust:

* four premises on the provider, which no extracted provider discharges,
* one Lean model of HKDF that both programs share, with HMAC opaque,
* a 119-line Rust shim of the hacspec library, and Lean models of the crypto library of the
  reference and of 6 `std` functions,
* 28 axioms beyond the three standard axioms of Lean, 24 of them from `native_decide`,
* Charon, Aeneas and the Aeneas Lean library.

No proof shows that the reference follows RFC 9180. The reference behind its shim never ran
the RFC test vectors.
:::

This chapter applies the [refinement method](./) to the key schedule of HPKE
([RFC 9180](https://www.rfc-editor.org/rfc/rfc9180)). The reference $`S` is the
[hacspec specification of HPKE](https://github.com/cryspen/hpke-spec/tree/85429a9ab519ca6eb5b286294203cefe75399223)
(hpke-spec). The implementation $`I` is
[hpke-rs 0.6.1](https://github.com/cryspen/hpke-rs/tree/e1a4b12d3e630c713a89e97a2a91e4a597f3fc82).
The result is a unit theorem: it covers the key schedule, not the public `seal` and `open`
API. The subchapter {ref "rfc9180"}[RFC 9180 and the Lean proofs] puts each part of the RFC
that the track touches next to the code and the theorems.

:::heading "1. The two programs"
:::

The reference is {name Ref.KeySchedule}`KeySchedule` from hpke-spec, a hacspec
specification of 2022. hpke-spec has no license, so the repository does not hold a copy of
it. A script builds a work tree from a clone and a patch. Aeneas cannot read the hacspec
library, because of the supertraits of its sequence trait. A plain-Rust shim of 119 lines
with the same names replaces that library. A second shim of 60 lines gives the signatures of
the crypto library, and Charon treats its 8 functions as opaque. The spec source files are
unchanged. The extraction of the reference starts from `KeySchedule`, so the reference
functions above it, for example the KEM and the setup functions, are not in Lean.

The implementation is hpke-rs 0.6.1. It is generic over the trait `HpkeCrypto`, which
supplies the cryptographic primitives. An instance of this trait is a provider. Aeneas
turns the trait into a structure, so every Lean function takes a provider as an argument.
One source line changed for the extraction: `label: &'static str` became `label: &str`.
The extraction covers the whole public surface of hpke-rs. The RustCrypto provider does not
extract, so the Lean code has no concrete provider.

:::heading "2. The theorems"
:::

The main theorem states that the real `Hpke::key_schedule` refines the reference
`KeySchedule` in base mode, with HKDF-SHA256 and an empty PSK (pre-shared key) and PSK
identifier. Three theorems at the level of the labeled KDF functions have the same form.

:::fold "key_schedule: the contexts agree"
{docstring Sim.key_schedule_base_refines}
:::

:::fold "LabeledExtract: the bytes agree"
{docstring Sim.labeled_extract_refines}
:::

:::fold "LabeledExtract with the salt [0x00] against the empty salt"
{docstring Sim.labeled_extract_refines_zero_salt}
:::

:::fold "LabeledExpand: the bytes agree"
{docstring Sim.labeled_expand_refines}
:::

{name Sim.rel}`rel m₁ m₂ R` is a relational triple. It states that the real program `m₁`
returns some `a`, the reference `m₂` returns some `b`, and `R a b` holds. A panic, an
overflow or divergence on either side makes it false. In the notation of the
[refinement method](./), the premises of the theorem are $`R_{in}`, and
{name Sim.KsRel}`KsRel` is $`R_{out}`. `KsRel` states that both sides return `Ok` and that
the two contexts have equal key, base nonce, sequence number and exporter secret. The real
context also carries a copy of the `Hpke` value with a fresh random generator, and `KsRel`
does not compare it. The KDF theorems use {name Sim.OkRel}`OkRel`: both sides return `Ok`
with equal bytes.

The other premises state that the inputs correspond. The shared secrets and the `info` bytes
are equal. The KEM, KDF and AEAD identifiers match. The length of `info` is at most
`Usize.max - 200`, so that no concatenation overflows.

:::heading "3. The premises on the provider"
:::

hpke-rs calls the provider for every primitive, and the theorem holds for every provider
that meets four premises:

1. {name Sim.ExtractIsShared}`ExtractIsShared`: for the KDF of the suite, `kdf_extract`
   returns the HKDF-Extract of the shared model (section 4).
2. {name Sim.ExpandIsShared}`ExpandIsShared`: for the KDF of the suite and a pseudorandom
   key of hash length, `kdf_expand` returns the HKDF-Expand of the shared model. If the
   model fails, the provider returns some error.
3. {name Sim.LengthsStd}`LengthsStd`: the key, nonce and hash lengths of the provider are
   the RFC 9180 values.
4. The call to the random generator of the provider succeeds.

The premises are weak, so that a real provider can meet them. They constrain only the KDF of
the suite, only keys of hash length, and they accept any error value. They stay assumptions
until a provider extracts. {name Sim.Witness.key_schedule_instance}`key_schedule_instance`
shows that the premises can hold together. It defines a provider that computes HKDF with the
shared model and fails on every other operation. It then applies the theorem to the suite
DHKEM(X25519, HKDF-SHA256), HKDF-SHA256, AES-128-GCM, with empty inputs. This provider is a
model, not a real provider.

:::fold "The premises in Lean"
{docstring Sim.ExtractIsShared}

{docstring Sim.ExpandIsShared}

{docstring Sim.LengthsStd}
:::

:::heading "4. The shared HKDF model"
:::

The two programs call HKDF through different interfaces. The reference calls the opaque
functions `hkdf_extract` and `hkdf_expand` of its crypto library. The real code calls the
methods of the provider. If each side has its own opaque functions, the theorem relates two
sets of axioms that nothing connects. So both sides use one Lean model of HKDF
(`Shared.Hkdf`). Hand-written Lean definitions connect the crypto library of the reference
to this model. The premises of section 3 connect the provider to it.

The model is concrete except for two opaque functions:
{name Shared.hmacBlock}`hmacBlock`, HMAC on a key that already has the block length, and
{name Shared.longKey}`longKey`, the hashed form of a key that is longer than the block.
The key padding of RFC 2104 ({name Shared.normKey}`normKey`), HKDF-Extract
({name Shared.extract}`extract`) and HKDF-Expand ({name Shared.expand}`expand`) of RFC 5869
are defined from them. So the theorem says nothing about HMAC or SHA-2, but it covers the
structure of HKDF.

:::fold "The HKDF model in Lean"
{docstring Shared.extract}

{docstring Shared.expand}

{docstring Shared.extract_salt_zero}

{docstring Shared.expand_ne_none}
:::

:::heading "5. How the proof goes"
:::

The two control flows do not match call for call. hpke-rs groups calls into helper
functions, maps the errors after each primitive call and joins several slices in one
`concat`. The reference uses label functions and binary `concat`. So the proof steps
through each side alone. {name Sim.rel_bind_left}`rel_bind_left` takes a step of the real
program, and {name Sim.rel_bind_right}`rel_bind_right` takes a step of the reference. The
two sides meet only at the calls of the shared HKDF functions. The lockstep rule
{name Sim.rel_bind}`rel_bind` is never used. Each side needs closed forms of its small
functions, and no tactic produces them yet.

Five gaps between the data of the two programs need a lemma or a relation:

1. The HKDF salt. hpke-rs passes `[0x00]` in the key schedule context, where RFC 9180 and
   the reference pass the empty string. HMAC pads short keys with zeros, so both give the
   same pseudorandom key ({name Shared.extract_salt_zero}`extract_salt_zero`).
2. Big-endian encoding: `to_be_bytes` against shifts.
3. Identifiers: lookup tables against enum casts.
4. Lengths: values from the provider against constants.
5. Byte strings: `Seq U8` against `Vec U8`.

Each HKDF-Expand of the key schedule asks for at most 255 times the hash length, so the
model cannot fail there ({name Shared.expand_ne_none}`expand_ne_none`). For this reason
`KsRel` has no error case.

:::heading "6. The KEM and DHKEM(X25519)"
:::

The key schedule takes the shared secret of the KEM as a byte string. The theorem
quantifies over all equal shared secrets, so it does not depend on how the KEM computed
them. The KEM enters the key schedule only through its identifier in the suite identifier.
The premise {name Sim.KemRel}`KemRel` matches the two KEM identifiers. The reference knows
only the five DHKEMs of RFC 9180, so `KemRel` has five cases, and the theorem applies to
suites with one of these KEMs. hpke-rs also has other KEMs, for example X-Wing, which the
theorem does not cover. Elliptic curves enter HPKE only through a DHKEM, such as
DHKEM(X25519).

No theorem composes the key schedule with DHKEM(X25519). Such a composition needs three
more results. First, the reference KEM must be in Lean, but its extraction starts from
`KeySchedule`. Second, DHKEM derives the shared secret with `ExtractAndExpand`, which calls
`LabeledExtract` and `LabeledExpand`. The KDF theorems of section 2 apply to these calls.
Third, the Diffie-Hellman function needs a shared X25519 model, with premises on the
provider, as for HKDF. Track B proves x25519-dalek against the X25519 reference (chapter
{ref "x25519"}[X25519]). But hpke-rs calls the Diffie-Hellman function of the provider, not
x25519-dalek, so a premise must connect the provider to that result.

libsignal encrypts with hpke-rs 0.7.0 in base mode with the suite
DHKEM(X25519, HKDF-SHA256), HKDF-SHA256, AES-256-GCM, through its own provider. The theorem
covers hpke-rs 0.6.1 and its key schedule only. No comparison of 0.6.1 with 0.7.0 exists,
and no theorem discharges the premises for the libsignal provider.

:::heading "7. What the result rests on"
:::

Beyond the premises of sections 2 and 3, the theorem trusts:

1. The HKDF model of section 4.
2. The Lean model of the crypto library of the reference. It defines `hkdf_extract` and
   `hkdf_expand` from the shared model for SHA-256. For SHA-384 and SHA-512 it returns an
   error, as the original library does. For this reason the theorem needs HKDF-SHA256.
3. The shim of the hacspec library computes the same as the original library. Nothing
   checks this. The known-answer tests of the spec do not compile against the shim.
4. Lean models of 6 `std` functions on the real side.
5. 28 axioms beyond `propext`, `Classical.choice` and `Quot.sound`. 4 are formatting
   declarations that occur only on error paths. 24 are auxiliary axioms of `native_decide`:
   11 from the generated code and 13 from the proofs. They trust the Lean compiler as well
   as the kernel.
6. hpke-spec is a correct reading of RFC 9180. This project does not check it.

The
[track README](https://github.com/Beneficial-AI-Foundation/ref-impl-simulation/blob/main/tracks/hpke/README.md)
lists the axioms and the models.

:::heading "8. What is not covered"
:::

The theorem covers one function, in base mode, with one KDF. Full refinement of base-mode
HPKE needs five more results: the extraction of the reference API above `KeySchedule`, the
KEM, the context, the AEAD (authenticated encryption) and the composition of all layers into
theorems for `seal` and `open`. `seal` and `open` change the sequence number, and `export`
reads the exporter secret, so the context needs a forward simulation, a relation that every
call keeps. `KsRel` gives its start. The PSK, Auth and AuthPSK modes need the same chain
with their own setup functions. For HKDF-SHA384 and HKDF-SHA512 the reference returns an
error, so a theorem with the relation `KsRel`, which needs `Ok` on both sides, cannot relate
the two programs there.

The method found three differences between the two programs:

1. hpke-rs passes the salt `[0x00]` where the RFC passes the empty string. Both give the
   same pseudorandom key.
2. In the PSK modes, hpke-rs rejects a PSK shorter than 32 bytes, and the reference accepts
   it.
3. In `LabeledExpand`, hpke-rs checks `L > 65535` and leaves the rest to the provider. The
   reference rejects `L > 255 * Nh`, with `Nh` the hash length in bytes.

Related work: the
[report on SymCrypt](https://arxiv.org/abs/2609.15648) by Microsoft lists an experimental,
unpublished verification of HPKE over ML-KEM with Aeneas and Lean.

The
[track README](https://github.com/Beneficial-AI-Foundation/ref-impl-simulation/blob/main/tracks/hpke/README.md)
gives the theorems and the trusted base. Its
[appendix](https://github.com/Beneficial-AI-Foundation/ref-impl-simulation/blob/main/tracks/hpke/appendix.md)
gives the sources at their commits, the edits and the steps to reproduce the proofs.

{include 1 RefImplSite.Rfc9180}
