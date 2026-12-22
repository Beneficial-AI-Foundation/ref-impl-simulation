# Track C: HPKE key schedule (RFC 9180)

Track C proves that the key schedule of hpke-rs computes the same as the hacspec reference
of RFC 9180, in base mode with HKDF-SHA256. hpke-rs is generic over a provider, a trait
instance that supplies the cryptographic primitives. For every provider that meets four
premises and for matching inputs, the real `Hpke::key_schedule` and the reference
`KeySchedule` both return without panic, overflow or divergence, with equal key, base
nonce, sequence number and exporter secret. This is a unit result: it covers the key
schedule, not the public `seal` and `open` API. Both sides use one shared HKDF model in
which HMAC is opaque. The proof goes through `Sim.RefPure.keyScheduleBase`, a
pure Lean form of the hpke-spec key schedule. Each program is proved against it alone, and
the relational theorem is a corollary of the two results. hpke-spec is the only reading of
RFC 9180 that the proof uses. The sources are hpke-rs `e1a4b12d` and the hpke-spec fork `50f1ca61`.
The fork pins hacspec `476eed67`, and a shim replaces its library. The hacspec clone for
reading is at `4ecc847f`. The [appendix](appendix.md) has all the details.

## What is proved

| Real (hpke-rs 0.6.1) | Reference (hpke-spec) | Theorem |
|---|---|---|
| `Hpke::key_schedule`, base mode, HKDF-SHA256 | `KeySchedule` | `Sim.key_schedule_base_refines` |
| The same, with the HKDF premises only on a length domain that contains the base-mode inputs | `KeySchedule` | `Sim.key_schedule_base_refines_base` |
| `Hpke::key_schedule` against `Sim.RefPure` | | `Sim.real_key_schedule_base_spec`, `Sim.real_key_schedule_base_spec_on` |
| | `KeySchedule` against `Sim.RefPure` | `Sim.ref_key_schedule_base_spec` |
| `kdf::labeled_extract` | `LabeledExtract` | `Sim.labeled_extract_refines` |
| `kdf::labeled_extract` with salt `[0x00]` | `LabeledExtract` with the empty salt | `Sim.labeled_extract_refines_zero_salt` |
| `kdf::labeled_expand` | `LabeledExpand` | `Sim.labeled_expand_refines` |

The main theorem (`lean/Sim/KeyScheduleSpec.lean`):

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

`rel m₁ m₂ R` is a relational triple (`lean/Sim/Rel.lean`). It states that the real
program `m₁` returns some `a`, the reference `m₂` returns some `b`, and `R a b` holds. A
panic, an overflow or divergence on either side makes it false. `rel m₁ m₂ R` unfolds to
`m₁ ⦃ a => m₂ ⦃ b => R a b ⦄ ⦄`. This is the target shape of the root README, with the
input relation as premises and `KsRel` as the output relation. `KsRel` states that both
sides return `Ok` and that the four context fields above are equal.

The two halves state that each program returns `Ok` with a context equal to
`keyScheduleBase s ss info` for the suite `s` of its configuration. `realCtx` and `refCtx`
read the four fields of each context as a spec value. The real half also states that the
context is well formed for `s` and keeps the mode and the algorithms of `self`. The lemma
`rel_of_specs` (`lean/Sim/Rel.lean`) joins the halves into `key_schedule_base_refines_on`,
and the other two key schedule theorems are its instances.
`lean/Sim/Witness.lean` shows that the premises can hold together. [Appendix section
4](appendix.md#4-statements) gives the other statements.

`lake comparator`, the Lean audit tool, checks the 13 theorems of the track: the
relational theorems of the table above, the two key schedule halves with
`key_schedule_base_refines_on`, and the 4 witness theorems.
`lean/comparator/ComparatorChallenge.lean` states them with `sorry` and imports only
modules that prove none of them: the translations, `Sim/Rel.lean`, `Sim/RefPure.lean` and
the definition modules `Sim/KdfDefs.lean`, `Sim/KeyScheduleDefs.lean`,
`Sim/KeyScheduleSpecDefs.lean` and `Sim/WitnessDefs.lean`. Comparator makes sure that the
proofs have these statements and use only the axioms that `lean/comparator.json` permits.
The statements of the relational theorems do not mention the pure reference `Sim.RefPure`,
so they do not depend on it. The statements of the halves do. The tool runs in a `bwrap`
sandbox, on Linux only. In `tracks/hpke/lean`, after `lake build`, run:

```bash
lake build ComparatorChallenge ComparatorSolution
```

```bash
lake comparator --config comparator.json
```

The output ends with `Your solution is okay!`. If you change one of these statements,
change the challenge too.

## How the proof goes

Full refinement relates the public API of the two programs. The table lists the layers of
the API, with KDF for key derivation function. Single-shot encryption uses the first five
rows. There the real side goes through `Context::seal` and `Context::open`, and the
reference calls the AEAD directly.

| Layer | Reference (`lean/Ref`) | Real (`lean/Real`) | Status |
|---|---|---|---|
| Single-shot API | `HpkeSeal`, `HpkeOpen` | `Hpke::seal`, `Hpke::open` | both sides extracted |
| Setup, base mode | `SetupBaseS`, `SetupBaseR` | `Hpke::setup_sender`, `Hpke::setup_receiver` | both sides extracted |
| KEM | `Encap`, `Decap` | `kem::encaps`, `kem::decaps` | both sides extracted |
| Key schedule (the unit) | `KeySchedule` | `Hpke::key_schedule` | proved for base mode and HKDF-SHA256, each side against `Sim.RefPure` |
| Labeled KDF | `LabeledExtract`, `LabeledExpand` | `kdf::labeled_extract`, `kdf::labeled_expand` | proved |
| Context | `ContextS_Seal`, `ContextR_Open`, `Context_Export` | `Context::seal`, `Context::open`, `Context::export` | real side extracted only |
| Secret export | `SendExport`, `ReceiveExport` | `Hpke::send_export`, `Hpke::receiver_export` | real side extracted only |

KEM is the key encapsulation mechanism, which derives the shared secret. Three kinds of
argument close the proved layers:

1. One side at a time. hpke-rs groups calls into helpers, maps errors after each primitive
   and joins slices in one `concat`, so the control flows do not match call for call. The
   proof steps each side alone against `Sim.RefPure.keyScheduleBase`
   (`lean/Sim/RefPure.lean`). The reference half proves that hpke-spec computes this
   function, so it adds no trust. The sides meet only there.
2. Representation lemmas. Five gaps need a lemma: the HKDF salt (`[0x00]` against the
   empty string), big-endian encoding, identifiers, lengths and byte-string types.
3. Bounds. Each HKDF-Expand in the key schedule asks for at most 255 times the hash length,
   so the model cannot fail there. For this reason `KsRel` has no error case.

[Appendix section 6](appendix.md#6-proof-structure) explains the proof, and
[section 3](appendix.md#3-translation) the translation.

## What the theorems trust

1. Premises on the provider. Its `kdf_extract` and `kdf_expand` return the shared HKDF
   model for the suite's KDF (`ExtractIsShared`, `ExpandIsShared`). For expansion this
   holds for keys of hash length, and the provider returns some error when the model
   fails. Its key, nonce and hash lengths are the RFC values (`LengthsStd`). Its random
   generator call succeeds. No extracted provider discharges them, because the RustCrypto
   provider does not extract. `key_schedule_base_refines_base` needs the HKDF premises
   only on a domain that contains the inputs of base mode (`ExtractIsSharedOn`,
   `ExpandIsSharedOn`): a salt of at
   most 64 bytes, an output of at most `255 * 32` bytes, and inputs under the SHA-256
   message limit. A real provider can meet these, and the unrestricted premises are
   stronger than any real provider allows. `lean/Sim/Provider.lean` states the premises
   for a later theorem on seal and open: X25519 (`DhIsShared`, `PkIsShared`), the AEAD on
   a length domain (`SealIsShared`, `OpenIsShared`) and the PRNG output (`RngYields`).
   `SetupSpec` and `ProviderSpec` group all of them except `RngYields`. No main theorem
   uses them yet. Only the witness theorem `Sim.Witness.real_key_schedule_instance` uses
   some of them. The witness
   provider meets them.
2. The HKDF model (`lean/Shared/Hkdf.lean`). Only HMAC, on a key normalized to the block
   size and a message of any length, and the padded hash of a key longer than a block are
   opaque. The theorem
   says nothing about HMAC or SHA-2.
3. The cryptolib model. Hand-written Lean wrappers connect the reference's HKDF, X25519 and
   AEAD calls to the shared models (`lean/Ref/FunsExternal.lean`). hacspec's own X25519
   and AEADs are not used, and hacspec has no AES-256-GCM.
4. The library shim. A 147-line plain-Rust shim replaces `hacspec_lib`, which Aeneas cannot
   translate. Nothing checks it, and the shimmed reference never ran the RFC test vectors.
   Its XOR and `update_slice` panic on two edge cases where the original does not
   (appendix, section 5, item 11). `ComputeNonce`, their only caller, never reaches them.
5. Models of 11 functions on the real side, written by hand in Lean: 10 `std` functions
   and `util::xor_bytes`.
6. 2 non-standard axioms, the `Display` functions `Str.Insts.CoreFmtDisplay.fmt` and
   `hpke_rs_crypto.error.Error.Insts.CoreFmtDisplay.fmt` of the real extraction. They
   occur only on error paths. No proof uses `native_decide`.
   [Appendix section 5](appendix.md#5-trusted-base) lists them.
7. The hacspec spec is a correct reading of RFC 9180. This project does not check it.

The theorem also assumes HKDF-SHA256, base mode with an empty PSK (pre-shared key) and
empty PSK identifiers on both sides, equal shared secrets and `info` bytes, matching
algorithm identifiers, and a bound on the length of `info`. [Appendix section
5](appendix.md#5-trusted-base) gives the details.

## What is not covered

The theorem covers one function, in base mode, with one KDF. Both sides are extracted up to
`seal` and `open`. Full refinement of base-mode HPKE needs four more results:

1. The KEM, with the shared X25519 model and the premises `DhIsShared` and `PkIsShared`.
2. The context. `seal` and `open` change the sequence number, and `export` reads the
   exporter secret. They need a forward simulation, a relation that every call keeps.
   `KsRel` gives its start.
3. The AEAD (authenticated encryption), with a shared model as for HKDF.
4. Composition of all layers into theorems for `seal` and `open`.

The PSK, Auth and AuthPSK modes need the same chain with their own setup functions. For
HKDF-SHA384 and HKDF-SHA512 the reference returns an error, so a theorem with the current
relation `KsRel`, which needs `Ok` on both sides, cannot relate the two sides.
[Appendix section 2](appendix.md#2-full-refinement-what-is-missing) gives the details.

## Relation to libsignal

libsignal `fc90b90f` encrypts with hpke-rs 0.7.0 in base mode with the suite
DHKEM(X25519, HKDF-SHA256), HKDF-SHA256, AES-256-GCM, through its own provider. The theorem
covers hpke-rs 0.6.1 and its key schedule only. The translated commit `e1a4b12d` and the
0.7.0 release differ in two places that are not on the path of seal or open. One is a line
of a `test_util` helper, and the other is a formatting change in hpke-rs-crypto. `compare-hpke-rs-0.7.0.sh`
checks this against the crate files whose checksums libsignal's `Cargo.lock` records. No
theorem discharges the premises for the libsignal provider.
[Appendix section 1](appendix.md#1-sources) gives the sources.

## Lessons from this track

1. The proof is about the shipped code. hpke-rs changed in 4 lines, 1 in `kdf.rs` and 3 in
   `dh_kem.rs`, and the spec source files did not change.
2. Opaque primitives turn into premises. The theorem holds for every provider that meets
   them. The HKDF premises constrain only the KDF of the suite and only PRKs (pseudorandom
   keys) of hash length, and they accept any error value. In their `On` form, a real
   provider can meet them. They stay assumptions until a provider extracts. The HKDF model
   is concrete except for HMAC, so the theorem still covers the HKDF structure.
3. Where the two programs group calls differently, the proof cannot pair their steps. It is
   manual. Each side needs closed forms of its small functions, and no tactic does this yet.
4. The method found three differences. hpke-rs passes salt `[0x00]` where the RFC passes
   the empty string, which gives the same PRK. hpke-rs rejects a PSK shorter than 32 bytes,
   and the reference accepts it. hpke-rs checks `L > 65535` in `LabeledExpand`, where the
   reference rejects `L > 255 * Nh`, with `Nh` the hash length in bytes.
5. The reference is a 2022 hacspec spec behind a hand-written shim, and that combination
   never ran the RFC test vectors. A refinement theorem is only as good as its reference.

[Appendix section 6](appendix.md#6-proof-structure) has the differences, and
[section 5](appendix.md#5-trusted-base) the axioms.
