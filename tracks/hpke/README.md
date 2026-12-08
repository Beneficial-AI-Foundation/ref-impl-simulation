# Track C: HPKE key schedule (RFC 9180)

Track C proves in Lean that the Aeneas translations of the key schedule of hpke-rs at
commit `e1a4b12d`
and of the key schedule of hpke-spec, a hacspec reference of RFC 9180, agree in base mode
with HKDF-SHA256. hpke-rs is generic over a provider, a trait instance that supplies
cryptographic primitives. Let the provider meet four premises. Let the two sides receive
corresponding KEM, KDF and AEAD identifiers, equal shared secrets, equal `info` bytes of
bounded length, and an empty PSK and PSK identifier. Then the real `Hpke::key_schedule` and
the reference `KeySchedule` both return without panic, overflow or divergence, with equal
key, base nonce, sequence number and exporter secret. This is a unit result: it covers the key
schedule, not the public `seal` and `open` API. Both sides use one shared HKDF model in
which HMAC is opaque. The [appendix](appendix.md) has all the details.

## What is proved

| Real (hpke-rs `e1a4b12d`) | Reference (hpke-spec) | Theorem |
|---|---|---|
| `Hpke::key_schedule`, base mode, HKDF-SHA256 | `KeySchedule` | `Sim.key_schedule_base_refines` |
| `kdf::labeled_extract` | `LabeledExtract` | `Sim.labeled_extract_refines` |
| `kdf::labeled_extract` with salt `[0x00]` | `LabeledExtract` with the empty salt | `Sim.labeled_extract_refines_zero_salt` |
| `kdf::labeled_expand` | `LabeledExpand` | `Sim.labeled_expand_refines` |

The main theorem (`lean/HpkeSim/KeySchedule.lean`):

```lean
theorem key_schedule_base_refines (inst : HpkeCrypto C P E1 E2)
    (self : Real.Hpke C P E1 E2) (hm : self.mode = .Base)
    (hX : ExtractIsShared inst self.kdf_id) (hE : ExpandIsShared inst self.kdf_id)
    (hL : LengthsStd inst) (hP : ∃ p, inst.prng = ok p)
    (k d a) (hS : d = .HKDF_SHA256)
    (hk : KemRel k self.kem_id) (hd : KdfIdRel d self.kdf_id) (ha : AeadRel a self.aead_id)
    (ss info psk psk_id rss rinfo rpsk rpsk_id)
    (h1 : rss.b.val = ss.val) (h2 : rinfo.b.val = info.val)
    (hpsk : psk.val = []) (hpsk_id : psk_id.val = [])
    (hrpsk : rpsk.b.val = []) (hrpsk_id : rpsk_id.b.val = [])
    (hinfo : 200 + info.val.length ≤ Usize.max) :
    rel (Real.Hpke.key_schedule inst self ss info psk psk_id)
        (Ref.KeySchedule (.mode_base, k, d, a) rss rinfo rpsk rpsk_id) KsRel
```

`rel m₁ m₂ R` is a relational triple (`lean/HpkeSim/Rel.lean`). It states that the real
program `m₁` returns some `a`, the reference `m₂` returns some `b`, and `R a b` holds. A
panic, an overflow or divergence on either side makes it false. `rel m₁ m₂ R` unfolds to
`m₁ ⦃ a => m₂ ⦃ b => R a b ⦄ ⦄`. This is the target shape of the root README, with the
input relation as premises and `KsRel` as the output relation. `KsRel` states that both
sides return `Ok` and that the four context fields above are equal.
`lean/HpkeSim/Witness.lean` shows that the premises can hold together. [Appendix section
4](appendix.md#4-statements) gives the other statements.

## How the proof goes

Full refinement relates the public API of the two programs. The table lists corresponding
functions, from single-shot encryption down to the unit, with KDF for key derivation
function. hpke-rs implements single-shot encryption with the context methods. The
reference calls the AEAD directly with the key and the base nonce of the setup. So a
single-shot theorem needs only the first context step, and the forward simulation is needed
for the context API.

| Layer | Reference (`lean/Ref`) | Real (`lean/Real`) | Status |
|---|---|---|---|
| Single-shot API | `HpkeSeal`, `HpkeOpen` | `Hpke::seal`, `Hpke::open` | real side extracted only |
| Setup, base mode | `SetupBaseS`, `SetupBaseR` | `Hpke::setup_sender`, `Hpke::setup_receiver` | real side extracted only |
| KEM | `Encap`, `Decap` | `kem::encaps`, `kem::decaps` | real side extracted only |
| Key schedule (the unit) | `KeySchedule` | `Hpke::key_schedule` | proved for base mode and HKDF-SHA256 |
| Labeled KDF | `LabeledExtract`, `LabeledExpand` | `kdf::labeled_extract`, `kdf::labeled_expand` | proved |
| Context | `ContextS_Seal`, `ContextR_Open`, `Context_Export` | `Context::seal`, `Context::open`, `Context::export` | real side extracted only |
| Secret export | `SendExport`, `ReceiveExport` | `Hpke::send_export`, `Hpke::receiver_export` | real side extracted only |

KEM is the key encapsulation mechanism, which derives the shared secret. Three kinds of
argument close the proved layers:

1. One side at a time. hpke-rs groups calls into helpers, maps errors after each primitive
   and joins slices in one `concat`, so the control flows do not match call for call. The
   proof steps each side alone, and the sides meet only at the shared HKDF calls.
2. Representation lemmas. Five gaps need a lemma: the HKDF salt (`[0x00]` against the
   empty string), big-endian encoding, identifiers, lengths and byte-string types.
3. Bounds. Under `LengthsStd`, each HKDF-Expand in the key schedule asks for at most 255
   times the hash length, so the model cannot fail there (`Shared.expand_ne_none`). For this reason `KsRel` has no error case.

[Appendix section 6](appendix.md#6-proof-structure) explains the proof, and
[section 3](appendix.md#3-translation) the translation.

## What the theorems trust

1. Premises on the provider. Its `kdf_extract` and `kdf_expand` return the shared HKDF
   model for the suite's KDF (`ExtractIsShared`, `ExpandIsShared`). For expansion this
   holds for keys of hash length: the provider returns `ok (.Ok v)` when the model returns
   `v`, and `ok (.Err e)` for some error `e` when the model fails. The premise covers every
   output length. The RustCrypto provider panics or aborts on a very large one. To cover it,
   the premise must be restricted to the lengths that hpke-rs passes, and the theorems
   proved again with the restricted premise. For every AEAD and KDF, its key, nonce and hash length methods return `ok` with the
   values of the default methods of `HpkeCrypto` (`LengthsStd`). These are the RFC 9180 values, and 0 for
   the export-only AEAD, for which the RFC gives no value. Its random generator constructor
   `prng` returns `ok`. No extracted provider discharges these premises, because the
   RustCrypto provider does not extract.
2. The HKDF model (`lean/Shared/Hkdf.lean`). Only HMAC, on a key normalized to the block
   size and a message of any length, and the padded hash of a key longer than a block are
   opaque. The theorem
   says nothing about HMAC or SHA-2.
3. The cryptolib model. Hand-written Lean wrappers connect the reference's HKDF calls to the
   shared HKDF model (`lean/Ref/FunsExternal.lean`).
4. The library shim. A 119-line plain-Rust shim replaces `hacspec_lib`, which Aeneas cannot
   translate. Nothing checks it, and the shimmed reference never ran the RFC test vectors.
5. Models of 6 `std` functions on the real side, written by hand in Lean.
6. 28 non-standard axioms. 4 are formatting declarations: the type
   `Aeneas.Std.core.fmt.Formatter` of the Aeneas library and three `Display` and
   `to_string` functions of the real extraction. `Formatter` occurs in the type of the
   provider structure. In the code that the key schedule calls, the three functions occur
   only on error paths. 24 are
   `native_decide` auxiliary axioms, 11 from `toStr` in the generated code and 13 from the
   proofs. They trust the Lean compiler as well as the kernel.
   [Appendix section 5](appendix.md#5-trusted-base) lists them.
7. The key schedule and the labeled KDF functions of hpke-spec are a correct reading of RFC 9180, sections 4 and 5.1. This project does not check it. Other parts of
   hpke-spec differ from the RFC, for example in the all-zero check.

The theorem also assumes HKDF-SHA256, base mode with an empty PSK (pre-shared key) and
empty PSK identifiers on both sides, equal shared secrets and `info` bytes, matching
algorithm identifiers, and a bound on the length of `info`. [Appendix section
5](appendix.md#5-trusted-base) gives the details.

## What is not covered

The theorem covers one function, in base mode, with one KDF. Full refinement of base-mode
HPKE needs five more results:

1. Extraction of the reference API above `KeySchedule`.
2. The KEM, with a shared X25519 model and premises on the provider. The theorem must also
   make the ephemeral randomness of the two sides equal, and handle the all-zero check of
   RFC 9180, section 7.1.4, which hpke-spec does not do
   ([appendix section 2](appendix.md#2-full-refinement-what-is-missing)).
3. The context. `seal` and `open` change the sequence number, and `export` reads the
   exporter secret. They need a forward simulation: a relation that holds at the start,
   such that matching calls return related results and related next contexts on success,
   and corresponding errors on failure. The relation also carries the configuration. `KsRel` gives
   its start. The reference counter is a `u32` that overflows at $2^{32} - 1$, and hpke-rs
   uses a `u64` with an overflow check. So the simulation needs the counter to stay below
   $2^{32} - 1$ before each increment.
4. The AEAD (authenticated encryption), with a shared model as for HKDF. The original
   crypto library of hpke-spec does not implement AES-256-GCM.
5. Composition of all layers into theorems for `seal`, `open` and the secret export
   functions.

The PSK, Auth and AuthPSK modes need the same chain with their own setup functions. For
HKDF-SHA384 and HKDF-SHA512 the reference returns an error, so a theorem with the current
relation `KsRel`, which needs `Ok` on both sides, cannot relate the two sides.
[Appendix section 2](appendix.md#2-full-refinement-what-is-missing) gives the details.

## Relation to libsignal

libsignal `fc90b90f` encrypts with hpke-rs 0.7.0 in base mode with the suite
DHKEM(X25519, HKDF-SHA256), HKDF-SHA256, AES-256-GCM, through its own provider. The theorem
covers hpke-rs at commit `e1a4b12d` and its key schedule only. This repository has no checked comparison of this commit with 0.7.0,
and no theorem discharges the premises for the libsignal provider.
[Appendix section 1](appendix.md#1-sources) gives the sources.

## Lessons from this track

1. The proof is about the translations of the pinned sources. The hpke-rs source at
   `e1a4b12d` changed by one line, and the spec source files did not change. On the reference side, a shim and Lean models
   replace the hacspec library and the crypto library. On the real side, Lean models
   replace 6 `std` functions ([appendix section 5](appendix.md#5-trusted-base)).
2. Opaque primitives turn into premises. The theorem holds for every provider that meets
   them. The HKDF premises constrain only the KDF of the suite, and the expansion premise
   constrains only PRKs (pseudorandom keys) of hash length and accepts any Rust error value
   when the model fails. No
   proof discharges them for a real provider. An extraction of a provider is a first step
   toward such a proof, not a proof. The HKDF model
   is concrete except for HMAC on a normalized key and the HMAC key for a key longer than a
   block (its hash, padded with zero bytes to the block length),
   so the theorem still covers the HKDF structure.
3. Where the two programs group calls differently, the proof cannot pair their steps. It is
   manual. Each side needs closed forms of its small functions, and no tactic does this yet.
4. A comparison of the two programs during the proof found three differences. hpke-rs
   passes salt `[0x00]` where the RFC passes the empty string, which gives the same PRK. In
   the PSK and AuthPSK modes, with a nonempty PSK identifier, hpke-rs rejects a nonempty PSK
   of fewer than 32 bytes, and the reference accepts it. RFC 9180 puts no length check in
   the pseudocode of `VerifyPSKInputs`, and the reference follows it. RFC 9180, section
   9.5, requires at least 32 bytes of entropy in the PSK. hpke-rs checks `L > 65535` in
   `LabeledExpand`, where the reference rejects `L > 255 * Nh`, with `Nh` the hash length in
   bytes. The theorems do not cover the second difference: the key schedule theorem assumes
   base mode and empty PSK inputs, and the labeled KDF theorems do not involve the PSK. They
   exclude the third by the hypothesis `L ≤ 255 * Nh` and by `LengthsStd`.
5. The reference is a 2022 hacspec spec behind a hand-written shim, and that combination
   never ran the RFC test vectors. A refinement theorem is only as good as its reference.

[Appendix section 6](appendix.md#6-proof-structure) has the differences, and
[section 5](appendix.md#5-trusted-base) the axioms.
