# Track C: HPKE base-mode seal and open (RFC 9180)

Track C proves that single-shot `seal` and `open` of hpke-rs compute the same as the
hacspec reference of RFC 9180 in base mode. The suite is DHKEM(X25519, HKDF-SHA256),
HKDF-SHA256 and one of AES-128-GCM, AES-256-GCM and ChaCha20-Poly1305. hpke-rs is generic
over a provider, a trait instance that supplies the cryptographic primitives. Take a
provider that meets `ProviderSpec`, the premises on HKDF, X25519, the AEAD, the lengths
and the PRNG. Take 32-byte keys, inputs with equal bytes on both sides, and lengths in the
AEAD domain of the provider. Give the reference the 32 bytes of the real generator as its
randomness. Then the real `Hpke::seal` and the reference `HpkeSeal` return the same `enc`
and the same ciphertext, or both return an error. The real `Hpke::open` and the reference
`HpkeOpen` return the same plaintext, or both return an error. For the export-only AEAD,
each side returns an error. Both sides use shared models of HKDF, X25519 and the AEAD, in
which HMAC, X25519 and the AEAD are opaque. The proof goes through
`Sim.RefPure.sealBase` and `Sim.RefPure.openBase`, a pure Lean form of hpke-spec. Each
program is proved against it alone, and the relational theorem is a corollary of the two
results. hpke-spec is the only reading of RFC 9180 that the proof uses. The sources are
hpke-rs `e1a4b12d` and the hpke-spec fork `50f1ca61`. The fork pins hacspec `476eed67`,
and a shim replaces its library. The hacspec clone for reading is at `4ecc847f`. The
[appendix](appendix.md) has all the details.

The seal and open theorems chain the layers below them, and each layer has its own
theorems. The key schedule of hpke-rs computes the same as the reference in base mode with
HKDF-SHA256. For every provider that meets four premises and for matching inputs, the real
`Hpke::key_schedule` and the reference `KeySchedule` both return without panic, overflow
or divergence, with equal key, base nonce, sequence number and exporter secret. The proof
goes through `Sim.RefPure.keyScheduleBase`.

Track C also proves the KEM, DHKEM(X25519, HKDF-SHA256), for 32-byte keys with equal
bytes on both sides. Keys of another length are not covered. For encapsulation, take a
provider that meets the X25519, HKDF and random generator premises, and give the reference
the bytes of the real generator as its randomness. Then the real `kem::encaps` and the
reference `Encap` return the same shared secret and the same `enc`, or both return an
error. For decapsulation, take a provider that meets the X25519 and HKDF premises. Then the
real `kem::decaps` and the reference `Decap` return the same shared secret, or both return
an error. Both sides use one shared X25519 model, which is opaque. The proof goes through `Sim.RefPure.encap` and `Sim.RefPure.decap`, in the same
way as for the key schedule.

Track C also proves the setup of base mode, which chains the KEM and the key schedule. Take
the suite DHKEM(X25519, HKDF-SHA256), HKDF-SHA256 and any AEAD, 32-byte keys, and a
provider that meets `SetupSpec`. On the sender side, also give the reference the bytes of
the real generator. Then the real `Hpke::setup_sender` and the reference `SetupBaseS`
return the same `enc` and equal contexts, or both return an error. The real
`Hpke::setup_receiver` and the reference `SetupBaseR` return equal contexts, or both
return an error. The proof goes through `Sim.RefPure.setupBaseS` and
`Sim.RefPure.setupBaseR`.

## What is proved

| Real (hpke-rs 0.6.1) | Reference (hpke-spec) | Theorem |
|---|---|---|
| `Hpke::key_schedule`, base mode, HKDF-SHA256 | `KeySchedule` | `Sim.key_schedule_base_refines` |
| The same, with the HKDF premises only on a length domain that contains the base-mode inputs | `KeySchedule` | `Sim.key_schedule_base_refines_base` |
| `Hpke::key_schedule` against `Sim.RefPure` | | `Sim.real_key_schedule_base_spec`, `Sim.real_key_schedule_base_spec_on` |
| | `KeySchedule` against `Sim.RefPure` | `Sim.ref_key_schedule_base_spec` |
| `kem::encaps`, DHKEM(X25519, HKDF-SHA256) | `Encap` | `Sim.encap_refines` |
| `kem::decaps`, DHKEM(X25519, HKDF-SHA256) | `Decap` | `Sim.decap_refines` |
| `kem::encaps`, `kem::decaps` against `Sim.RefPure` | | `Sim.real_encap_spec`, `Sim.real_decap_spec` |
| | `Encap`, `Decap` against `Sim.RefPure` | `Sim.ref_encap_spec`, `Sim.ref_decap_spec` |
| `Hpke::setup_sender`, base mode | `SetupBaseS` | `Sim.setup_sender_refines` |
| `Hpke::setup_receiver`, base mode | `SetupBaseR` | `Sim.setup_receiver_refines` |
| `Hpke::setup_sender`, `Hpke::setup_receiver` against `Sim.RefPure` | | `Sim.real_setup_sender_spec`, `Sim.real_setup_receiver_spec` |
| | `SetupBaseS`, `SetupBaseR` against `Sim.RefPure` | `Sim.ref_setup_base_s_spec`, `Sim.ref_setup_base_r_spec` |
| `Hpke::seal`, base mode | `HpkeSeal` | `Sim.seal_base_refines` |
| `Hpke::open`, base mode | `HpkeOpen` | `Sim.open_base_refines` |
| `Hpke::seal`, `Hpke::open` against `Sim.RefPure` | | `Sim.real_seal_base_spec`, `Sim.real_open_base_spec` |
| | `HpkeSeal`, `HpkeOpen` against `Sim.RefPure` | `Sim.ref_seal_base_spec`, `Sim.ref_open_base_spec` |
| `Hpke::seal`, `Hpke::open` with the export-only AEAD: an error | | `Sim.real_seal_export_only`, `Sim.real_open_export_only` |
| | `HpkeSeal`, `HpkeOpen` with the export-only AEAD: an error | `Sim.ref_seal_export_only`, `Sim.ref_open_export_only` |
| `kdf::labeled_extract` | `LabeledExtract` | `Sim.labeled_extract_refines` |
| `kdf::labeled_extract` with salt `[0x00]` | `LabeledExtract` with the empty salt | `Sim.labeled_extract_refines_zero_salt` |
| `kdf::labeled_expand` | `LabeledExpand` | `Sim.labeled_expand_refines` |

The main theorem for seal (`lean/Sim/SealOpen/Proofs.lean`):

```lean
theorem seal_base_refines (inst : HpkeCrypto C P E1 E2)
    (self : Real.Hpke C P E1 E2) (hm : self.mode = .Base) (hkem : self.kem_id = .DhKem25519)
    (hkdf : self.kdf_id = .HkdfSha256) (m : Shared.Aead) (hma : realAead self.aead_id = .seal m)
    (D : AeadDomain) (hP : ProviderSpec inst self.aead_id m D)
    (rand : List U8) (hR : RngYields inst self.prng rand)
    (a : Ref.hpke_aead.AEAD) (ha : AeadRel a self.aead_id)
    (pkR info aad pt rpkR rinfo raad rpt rrand)
    (h1 : rpkR.b.val = pkR.value.val) (h2 : rinfo.b.val = info.val) (h3 : raad.b.val = aad.val)
    (h4 : rpt.b.val = pt.val) (h5 : rrand.b.val = rand)
    (hpkR : pkR.value.val.length = 32)
    (hinfo : 200 + info.val.length ≤ Usize.max) (hinfo' : info.val.length ≤ maxInfoLen)
    (hpt : pt.val.length + 16 ≤ Usize.max) (hD : D aad.val.length pt.val.length) :
    rel (Real.Hpke.seal inst self pkR info aad pt none none none)
      (Ref.HpkeSeal (.mode_base, .DHKEM_X25519_HKDF_SHA256, .HKDF_SHA256, a) rpkR rinfo raad rpt
        none none none rrand)
      (fun r s => SealRel r.1 s)
```

`SealRel` has two cases. Both sides return `Ok` with equal `enc` bytes and equal
ciphertext bytes, or both sides return an error. `open_base_refines` has the same form,
with `enc`, `skR` and `ct` in place of `pkR`, `pt` and `rand`, the domain condition
`D aad.length (ct.length - 16)`, and the relation `OpenRel` on the plaintext.

The key schedule theorem (`lean/Sim/KeySchedule/Proofs.lean`):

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
`lean/Sim/Witness/Proofs.lean` shows that the premises can hold together. [Appendix section
4](appendix.md#4-statements) gives the other statements.

The DHKEM theorems (`lean/Sim/DhKem/Proofs.lean`) have the same form. Each half states that its
program agrees with `encap pkR rand` or `decap enc skR` of `Sim.RefPure`. If the spec has a
value, the program returns `Ok` with the same bytes. If the spec has no value, the program
returns an error. The spec has no value only when the X25519 output is all zero. The real
side draws `rand` from its generator (`RngYields`), and the reference takes `rand` as an
input. The relations `EncapRel` and `DecapRel` of `encap_refines` and `decap_refines` have
two cases: both sides return `Ok` with equal bytes, or both sides return an error.

The setup theorems (`lean/Sim/Setup/Proofs.lean`) have the same form, against
`setupBaseS a pkR info rand` and `setupBaseR a enc skR info`. Each half joins the DHKEM half
and the key schedule half of its side. The real side calls `setup_sender` and
`setup_receiver` with no PSK, no PSK identifier and no sender key. The real half also
states that the context keeps the mode and the algorithms of `self`. The relations
`SetupSRel` and `SetupRRel` have two cases. In the first case, both sides return `Ok` with
contexts that satisfy `CtxRel`, and for `SetupSRel` also with equal `enc` bytes. In the
second case, both sides return an error.

The seal and open theorems (`lean/Sim/SealOpen/Proofs.lean`) have the same form, against
`sealBase m pkR info aad pt rand` and `openBase m enc skR info aad ct`. Each half joins the
setup half of its side and one AEAD call. The context is at sequence number 0, so the nonce
is the base nonce. The real side goes through `Context::seal` and `Context::open`, which
compute the nonce with `xor_bytes`. They increment the sequence number only after a
successful AEAD call. The reference
calls `AeadSeal` and `AeadOpen` with the base nonce directly. Both sides return an error
when the X25519 output is all zero or when the AEAD model has no value. The reference
`AeadOpen` also returns an error for a ciphertext shorter than the 16-byte tag, and the
shared model has no value there either.

`lake comparator`, the Lean audit tool, checks the 35 theorems of the track: the
relational theorems of the table above, the key schedule halves with
`key_schedule_base_refines_on`, the DHKEM halves, the setup halves, the seal and open
halves, the 4 export-only lemmas, and the 4 witness theorems.
`lean/comparator/ComparatorChallenge.lean` states them with `sorry` and imports only
modules that prove none of them: the translations, `Sim/Rel.lean`, `Sim/RefPure.lean` and
the definition modules `Sim/Kdf/Defs.lean`, `Sim/KeySchedule/Defs.lean`,
`Sim/KeySchedule/SpecDefs.lean`, `Sim/Provider.lean`, `Sim/DhKem/Defs.lean`,
`Sim/Setup/Defs.lean`, `Sim/SealOpen/Defs.lean` and `Sim/Witness/Defs.lean`. Comparator makes sure that the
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

## Files

The proofs are in `lean/Sim/`, one folder per protocol layer in RFC order. In each folder,
`Defs.lean` holds the definitions that the statements use and proves nothing, and
`Proofs.lean` holds the theorems. The comparator challenge imports only the `Defs.lean`
modules, `Rel.lean`, `RefPure.lean` and `Provider.lean`.

| File | Content | RFC 9180 |
|---|---|---|
| `Sim/Rel.lean` | relational triple `rel` and `rel_of_specs` | |
| `Sim/RefPure.lean` | pure form of hpke-spec, the proof intermediate | 4 to 6.1 |
| `Sim/Provider.lean` | provider premises: X25519, AEAD, PRNG, `SetupSpec`, `ProviderSpec` | |
| `Sim/Kdf/Defs.lean` | HKDF premises and their base-mode domains, `OkRel` | 4 |
| `Sim/Kdf/Proofs.lean` | labeled Extract and Expand, both sides, and shared byte lemmas | 4 |
| `Sim/KeySchedule/Defs.lean` | identifier relations, `LengthsStd`, `CtxRel`, `KsRel` | 5.1 |
| `Sim/KeySchedule/SpecDefs.lean` | spec values of identifiers and contexts (`realCtx`, `refCtx`) | 5.1 |
| `Sim/KeySchedule/Lemmas.lean` | closed forms of the key schedule helpers of both sides | 5.1 |
| `Sim/KeySchedule/Proofs.lean` | key schedule halves and `key_schedule_base_refines` | 5.1 |
| `Sim/DhKem/Defs.lean` | `Agrees`, `EncapRel`, `DecapRel` | 4.1 |
| `Sim/DhKem/Proofs.lean` | DHKEM halves, `encap_refines`, `decap_refines` | 4.1, 7.1 |
| `Sim/Setup/Defs.lean` | `SetupSRel`, `SetupRRel` | 5.1.1 |
| `Sim/Setup/Proofs.lean` | setup halves, `setup_sender_refines`, `setup_receiver_refines` | 5.1.1 |
| `Sim/SealOpen/Defs.lean` | `SealRel`, `OpenRel` | 6.1 |
| `Sim/SealOpen/Proofs.lean` | seal and open halves, `seal_base_refines`, `open_base_refines`, export-only lemmas | 5.2, 6.1 |
| `Sim/Witness/Defs.lean` | witness provider `instR` and its inputs | |
| `Sim/Witness/Proofs.lean` | `instR` meets `ProviderSpec` and `RngYields` | |

## How the proof goes

Full refinement relates the public API of the two programs. The table lists the layers of
the API, with KDF for key derivation function. Single-shot encryption uses the first five
rows and the context at sequence number 0. There the real side goes through
`Context::seal` and `Context::open`, and the reference calls the AEAD directly.

| Layer | Reference (`lean/Ref`) | Real (`lean/Real`) | Status |
|---|---|---|---|
| Single-shot API | `HpkeSeal`, `HpkeOpen` | `Hpke::seal`, `Hpke::open` | proved for base mode, DHKEM(X25519, HKDF-SHA256), HKDF-SHA256 and the three AEADs, each side against `Sim.RefPure` |
| Setup, base mode | `SetupBaseS`, `SetupBaseR` | `Hpke::setup_sender`, `Hpke::setup_receiver` | proved for DHKEM(X25519, HKDF-SHA256) and HKDF-SHA256, each side against `Sim.RefPure` |
| KEM | `Encap`, `Decap` | `kem::encaps`, `kem::decaps` | proved for DHKEM(X25519, HKDF-SHA256), each side against `Sim.RefPure` |
| Key schedule (the unit) | `KeySchedule` | `Hpke::key_schedule` | proved for base mode and HKDF-SHA256, each side against `Sim.RefPure` |
| Labeled KDF | `LabeledExtract`, `LabeledExpand` | `kdf::labeled_extract`, `kdf::labeled_expand` | proved |
| Context | `ContextS_Seal`, `ContextR_Open`, `Context_Export` | `Context::seal`, `Context::open`, `Context::export` | real `seal` and `open` proved at sequence number 0, as single-shot calls them. Other sequence numbers and export are not proved. The reference context functions are not extracted |
| Secret export | `SendExport`, `ReceiveExport` | `Hpke::send_export`, `Hpke::receiver_export` | real side extracted only |

KEM is the key encapsulation mechanism, which derives the shared secret. Three kinds of
argument close the proved layers:

1. One side at a time. hpke-rs groups calls into helpers, maps errors after each primitive
   and joins slices in one `concat`, so the control flows do not match call for call. The
   proof steps each side alone against `Sim.RefPure.keyScheduleBase`, `encap`, `decap`,
   `setupBaseS`, `setupBaseR`, `sealBase` and `openBase` (`lean/Sim/RefPure.lean`). The
   reference half proves that hpke-spec computes each of these functions, so they add no
   trust. The sides meet only there.
2. Representation lemmas. Six gaps need a lemma: the HKDF salt (`[0x00]` against the
   empty string), big-endian encoding, identifiers, lengths, byte-string types, and the
   nonce at sequence number 0 (xor with zero bytes against the base nonce).
3. Bounds. Each HKDF-Expand in the key schedule and the KEM asks for at most 255 times the
   hash length, so the model cannot fail there. For this reason `KsRel` has no error case.
   The KEM and setup relations have one error case, the all-zero X25519 output, which
   both sides reject. The seal and open relations add the case where the AEAD model has
   no value, for example a tag that does not verify.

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
   stronger than any real provider allows. `lean/Sim/Provider.lean` states the other
   premises: X25519 (`DhIsShared`, `PkIsShared`), the AEAD on a length domain
   (`SealIsShared`, `OpenIsShared`) and the PRNG output (`RngYields`). `SetupSpec` and
   `ProviderSpec` group all of them except `RngYields`. The DHKEM theorems use the X25519
   premises, `RngYields` and the HKDF premises on the base-mode domains. The setup
   theorems use `SetupSpec`, and the sender side also uses `RngYields`. The seal and open
   theorems use `ProviderSpec`, which adds the AEAD premises, and seal also uses
   `RngYields`. The AEAD premises hold only on the AEAD domain `D` of the provider, the
   lengths of AAD and plaintext where the provider computes the model without a panic. The
   theorems say nothing outside `D`. The witness provider meets all of them for AES-128-GCM.
   [Appendix section 5](appendix.md#5-trusted-base) gives `D` for the RustCrypto and
   libsignal providers.
2. The HKDF model (`lean/Shared/Hkdf.lean`). Only HMAC, on a key normalized to the block
   size and a message of any length, and the padded hash of a key longer than a block are
   opaque. The theorem
   says nothing about HMAC or SHA-2.
3. The cryptolib model. Hand-written Lean wrappers connect the reference's HKDF, X25519 and
   AEAD calls to the shared models (`lean/Ref/FunsExternal.lean`). hacspec's own X25519
   and AEADs are not used, and hacspec has no AES-256-GCM. The X25519 and AEAD models are
   opaque (`lean/Shared/X25519.lean`, `lean/Shared/Aead.lean`), so the theorems say nothing
   about the X25519 arithmetic or the AEAD algorithms.
4. The library shim. A 147-line plain-Rust shim replaces `hacspec_lib`, which Aeneas cannot
   translate. Nothing checks it, and the shimmed reference never ran the RFC test vectors.
   Its XOR and `update_slice` panic on two edge cases where the original does not
   (appendix, section 5, item 11). `ComputeNonce`, their only caller, never reaches them.
5. Models of 11 functions on the real side, written by hand in Lean: 10 `std` functions
   and `util::xor_bytes`.
6. 2 non-standard axioms. Both are `Display` functions that Aeneas declares as `axiom`
   in `lean/Real/FunsExternal.lean`, because their Rust bodies are outside the
   translation:
   - `Str.Insts.CoreFmtDisplay.fmt` is `impl Display for str` of Rust `core`
     (`core/src/fmt/mod.rs`). hpke-rs calls it through `to_string` when it maps an error
     to an `HpkeError` with a message.
   - `hpke_rs_crypto.error.Error.Insts.CoreFmtDisplay.fmt` is `impl Display for Error` of
     hpke-rs-crypto (`traits/src/error.rs`, line 55). hpke-rs calls it when it formats a
     provider error into an `HpkeError`.

   They occur only on error paths, and no model calls them. The first is an argument of the
   `to_string` model. The second is an argument of `core.fmt.rt.Argument.new_display` of
   the Aeneas library, which discards it and returns `ok ()`. Each is a function into an inhabited type, so they are
   consistent. The reference halves use no non-standard axiom. No proof uses
   `native_decide`. [Appendix section 5](appendix.md#5-trusted-base) gives the axioms of
   each theorem.
7. The hacspec spec is a correct reading of RFC 9180. This project does not check it.

The theorem also assumes HKDF-SHA256, base mode with an empty PSK (pre-shared key) and
empty PSK identifiers on both sides, equal shared secrets and `info` bytes, matching
algorithm identifiers, and a bound on the length of `info`. The KEM theorems assume 32-byte
keys and equal key bytes on both sides, and the reference randomness is the output of the
real generator. The setup theorems assume HKDF-SHA256, base mode, equal key and `info`
bytes, matching algorithm identifiers, the bounds on `info` and 32-byte keys. For the
sender, the reference randomness is the output of the real generator. The real side passes
no PSK, no PSK identifier and no sender key. The setup theorems take no shared secret as an
input: the KEM computes it on both sides. The seal and open theorems assume the same as the
setup theorems, and also an AEAD other than export-only with matching identifiers on both
sides, equal AAD and plaintext or ciphertext bytes, AAD and plaintext lengths in `D`, and
`pt.length + 16 ≤ Usize.max` for seal. For open, the plaintext length in `D` is
`ct.length - 16`. [Appendix section 5](appendix.md#5-trusted-base) gives the details.

## What is not covered

The theorems cover single-shot `seal` and `open` in base mode, with one KEM, one KDF and
the three AEADs, on 32-byte keys. Keys of another length are not covered. The theorems
say nothing outside the AEAD domain `D` of the provider. Full refinement of HPKE needs
more results:

1. The context API. Repeated `seal` and `open` on one context change the sequence number,
   and `export` reads the exporter secret. They need a forward simulation, a relation that
   every call keeps, and the counter limit at `2^64 - 1`. `KsRel` gives its start.
2. Secret export, single-shot and from a context.
3. The PSK, Auth and AuthPSK modes. They need the same chain with their own setup
   functions. The KEM theorems do not cover `AuthEncap` and `AuthDecap`.

For HKDF-SHA384 and HKDF-SHA512 the reference returns an error, so a theorem with the
current relation `KsRel`, which needs `Ok` on both sides, cannot relate the two sides.
[Appendix section 2](appendix.md#2-full-refinement-what-is-missing) gives the details.

## Relation to libsignal

libsignal `fc90b90f` encrypts with hpke-rs 0.7.0 in base mode with the suite
DHKEM(X25519, HKDF-SHA256), HKDF-SHA256, AES-256-GCM, through its own provider. The theorems
cover single-shot `seal` and `open` of hpke-rs 0.6.1 in base mode, for this suite among
others. The translated commit `e1a4b12d` and the
0.7.0 release differ in two places that are not on the path of seal or open. One is a line
of a `test_util` helper, and the other is a formatting change in hpke-rs-crypto. `compare-hpke-rs-0.7.0.sh`
checks this against the crate files whose checksums libsignal's `Cargo.lock` records. No
theorem discharges the premises for the libsignal provider, and no theorem fixes its AEAD
domain `D`.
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
