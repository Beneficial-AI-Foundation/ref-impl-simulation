# Track C: HPKE base-mode seal, open and export (RFC 9180)

Track C proves that hpke-rs computes the same as the hacspec reference of RFC 9180 in base
mode for three parts of the API: single-shot `seal` and `open`, `seal` and `open` on a
context at any sequence number, and secret export. The suite is DHKEM(X25519, HKDF-SHA256),
HKDF-SHA256 and one of AES-128-GCM, AES-256-GCM and ChaCha20-Poly1305. Export also covers
the export-only AEAD. hpke-rs is generic over a provider, a trait instance that supplies
the cryptographic primitives.

## Terms

These terms occur in the results below. `lean/HpkeSim/Provider.lean` and
`lean/HpkeSim/Rel.lean` define them.

- `|x|` is the number of bytes of the byte string `x`. `Usize.max` is the largest `usize`
  value. `maxInfoLen` is `2^61 - 91`, the bound on `info` of RFC 9180, section 7.2.1.
- The shared models are Lean functions for HKDF, X25519 and the AEAD that both sides reach.
  An AEAD model `m` is one of AES-128-GCM, AES-256-GCM and ChaCha20-Poly1305. An AEAD model
  returns bytes or no value, and no value is a failure.
- An AEAD domain `D` is a predicate on the length of the associated data and the length of
  the plaintext. The AEAD premises apply only to lengths in `D`. No theorem fixes `D`.
- `SetupSpec inst`: HKDF-SHA256 of the provider `inst` computes the shared model on the
  lengths of base mode, the key, nonce and digest lengths are those of RFC 9180
  (`LengthsStd`), and the generator constructor succeeds. For X25519, `dh` on two 32-byte
  keys computes the shared model, with an error exactly for the all-zero output
  (`DhIsShared`). `secret_to_public` on every 32-byte private key succeeds and computes the
  shared model (`PkIsShared`).
- `SealIsShared inst id m D` and `OpenIsShared inst id m D`: the AEAD `id` of the provider
  computes the shared model `m` on keys of `stdNk id` bytes (the RFC 9180 key length of
  `id`) and 12-byte nonces, and returns an error exactly when the model has no value. Seal
  needs `D |aad| |pt|` and `|pt| + 16 ≤ Usize.max`. Open needs `D |aad| (|ct| - 16)`, where
  the subtraction gives 0 when `|ct| < 16`. `ProviderSpec` is `SetupSpec`
  with both.
- `RngYields inst p rand`: from the generator state `p`, the generator yields the 32 bytes
  `rand`.
- `rel m₁ m₂ R`: the real program `m₁` returns some `x`, the reference `m₂` returns some
  `y`, and `R x y` holds. A panic, an overflow or divergence on either side makes it false.

The single-shot result has these conditions:

- The provider meets `SetupSpec`, the premises on HKDF, X25519, the lengths and the PRNG.
  Seal also takes `SealIsShared`, and open takes `OpenIsShared`, the AEAD premises.
- The keys have 32 bytes. `seal_base_refines_any_key` and `open_base_refines_any_key` drop
  this condition, with one more premise on the provider (limitation 5).
- The inputs of the two sides have the same bytes.
- For seal, `D |aad| |pt|`. For open, `D |aad| (|ct| - 16)`, where the subtraction gives 0
  when `|ct| < 16`.
- `|info| ≤ maxInfoLen` and `200 + |info| ≤ Usize.max`. For seal, also
  `|pt| + 16 ≤ Usize.max`.
- The reference gets the 32 bytes of the real generator as its randomness.

Then:

- The real `Hpke::seal` and the reference `HpkeSeal` return the same `enc` and the same
  ciphertext, or both return an error.
- The real `Hpke::open` and the reference `HpkeOpen` return the same plaintext, or both
  return an error.

Both sides use shared models of HKDF, X25519 and the AEAD. In these models, HMAC, X25519 and
the AEAD are opaque.

The sources are hpke-rs `e1a4b12d` and the hpke-spec fork `6d07f6c5`. The fork pins hacspec
`476eed67`, and a shim replaces the hacspec library. The [appendix](appendix.md) has the details.

## What is proved

The main theorem for seal (`lean/HpkeSim/SealOpen/Proofs.lean`):

```lean
theorem seal_base_refines (inst : HpkeCrypto C P E1 E2)
    (self : Real.Hpke C P E1 E2) (hm : self.mode = .Base) (hkem : self.kem_id = .DhKem25519)
    (hkdf : self.kdf_id = .HkdfSha256) (m : Shared.Aead) (hma : realAead self.aead_id = .seal m)
    (D : AeadDomain) (hS : SetupSpec inst) (hseal : SealIsShared inst self.aead_id m D)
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

`SealRel` states that both sides return `Ok` with equal
`enc` and ciphertext bytes, or both return an error. If the X25519 output is all zero or
the shared AEAD has no value, both return an error, and only then. `open_base_refines` has
the same form, with `enc`, `skR` and `ct` in place of `pkR`, `pt` and `rand`, and with
`OpenIsShared` in place of `SealIsShared`. Its domain condition is
`D aad.length (ct.length - 16)`, and `OpenRel` relates the plaintexts.

[Multi-shot contexts](#multi-shot-contexts) and [secret export](#secret-export) below give
the two other results.

Each layer below the API, from the setup down to the labeled KDF, has its own refinement
theorem ([appendix section 6](appendix.md#6-proof-structure)). Most relational theorems are
corollaries of two halves, one per side. A real half states that the hpke-rs function
returns the value of a pure Lean function `f`. A reference half states the same for the
hpke-spec function and the same `f`. From the key schedule up, `f` is a function of
`Sim.RefPure`, a pure Lean form of hpke-spec. For the labeled KDF, `f` is the shared model
`Shared.extract` or `Shared.expand`. `rel_of_specs`, or `spec_mono` for the labeled KDF,
joins the halves. The single-shot theorems follow RFC 9180 section 6.1 instead: the
relational setup gives contexts with the context invariant `SimInv`, and the context step
theorem relates the one context call. `rel_bind` joins the two. The any-key theorems apply
the single-shot theorems to 32-byte keys. For
other key lengths, `rel_of_specs` joins two one-sided lemmas that state an error on each
side. `real_random` states that `Hpke::random` returns the bytes of the premise `RngYields`,
not a value of `Sim.RefPure`. So a relational theorem does not need a relational theorem about the
functions that its programs call. For example, no theorem relates `GenerateKeyPair` to
`derive_key_pair`. The reference `GenerateKeyPair` takes the randomness as an argument, and
hpke-rs draws it in `Hpke::random` and then calls `derive_key_pair`. Each side has its own
lemma that it computes `deriveKeyPair` of `Sim.RefPure`, and the KEM halves use these
lemmas. Four lemmas show that
seal and open with the export-only AEAD return an error on both sides. Two more theorems
cover keys of every length. The 7 witness theorems of `lean/HpkeSim/Witness/Proofs.lean`
show that the premises can hold together. [Appendix section 4](appendix.md#4-statements)
gives every statement.

## Multi-shot contexts

`lean/HpkeSim/Context/Proofs.lean` proves that `Context::seal` and `Context::open` of
hpke-rs compute the same as `ContextS_Seal` and `ContextR_Open` of the reference, for every
sequence number. The proof is a forward simulation. The invariant `SimInv m a c t` relates a
real context `c` and a reference context `t`:

- `CtxRel c t`: equal key, base nonce, sequence number and exporter secret.
- Both sides use the AEAD `m`, one of AES-128-GCM, AES-256-GCM and ChaCha20-Poly1305.
- The context is well formed (`Ctx.Wf`): the key has `Nk` bytes, the base nonce has 12
  bytes, the exporter secret has 32 bytes and the sequence number is at most `2^64 - 1`.

`context_seal_refines` and `context_open_refines` state that one call keeps `SimInv`. They
take `LengthsStd`, and `SealIsShared` for seal or `OpenIsShared` for open, on the domain `D`.
The inputs have equal bytes. Seal takes `D |aad| |pt|` and `|pt| + 16 ≤ Usize.max`. Open
takes `D |aad| (|ct| - 16)`. Then both sides return `Ok` with equal bytes and new contexts that
satisfy `SimInv`, or both return an error and the real context still satisfies `SimInv` with
the old reference context. So a failed call leaves the key, the base nonce, the sequence
number and the exporter secret of the real context unchanged.

`run_refines` extends this to a list of calls, seal and open mixed, on one context.
`realRun` and `refRun` are Lean definitions in the statement, not translated code. They model
a caller that makes the calls one after the other and goes on after an error. Each real call
starts from the context that the call before it returned. The reference returns no context
on error, so `refRun` then keeps the old context. The theorem takes both AEAD premises, also for a run with only one kind of call. The
results agree call by call, and the last contexts satisfy `SimInv`. RFC 9180 says that a
sender context must not open and a receiver context must not seal. Both programs allow it,
so the theorem covers it.

`setup_sender_run_refines` and `setup_receiver_run_refines` join the base-mode setup with any
run. They take an AEAD that is not export-only (`realAead self.aead_id = .seal m`),
`ProviderSpec` and the setup conditions of the single-shot result: 32-byte
keys, the two bounds on `info` and, for the sender, `RngYields`. Both setups return an
error, or both return `Ok`, with the same `enc` on the sender side, and every run from the
two new contexts agrees (`RunsAgree`): every pair of lists of calls with the same kinds and
bytes and `OpOk D`.

The counter limit. The step halves `real_context_seal_spec`, `ref_context_s_seal_spec` and
their open forms relate each call to `ctxStep` of `Sim.RefPure`. `ctxStep_at_limit` and
`ctxRun_limit` state that at sequence number `2^64 - 1` every spec step returns no value and
keeps the context. Together they give that, under the premises of the halves, both programs
return an error at this sequence number, and hpke-rs keeps the context. No single theorem
states this for the programs, and no run of `2^64` calls is needed. `computeNonce_inj`
states that for a base nonce of at least 8 bytes, different sequence numbers below `2^64`
give different nonces.

For the export-only AEAD, each side has its own lemma, and no relational theorem joins them.
On the real side, `real_context_seal_export` and `real_context_open_export` state that
`Context::seal` and `Context::open` return `InvalidConfig` and keep the context. On the
reference side, `ref_context_s_seal_export_only` and `ref_context_r_open_export_only` state
that `ContextS_Seal` and `ContextR_Open` return an error, if the context is well formed for an
export-only suite.

## Secret export

`lean/HpkeSim/Export/Proofs.lean` proves three relational theorems for every AEAD
identifier, export-only included, and every output length `L`:

- `context_export_refines`: `Context::export` and `Context_Export`, for a real context with
  DHKEM(X25519, HKDF-SHA256), HKDF-SHA256 and a 32-byte exporter secret, and a reference
  context with `CtxRel`.
- `send_export_refines`: single-shot `Hpke::send_export` and `SendExport`.
- `receiver_export_refines`: single-shot `Hpke::receiver_export` and `ReceiveExport`.

Both sides return `Ok` with equal bytes (and for `send_export` the same `enc`), or both
return an error. They take the premise `ExportSpec` (or, for `context_export_refines`, only
its Expand part). `ExportSpec` is `SetupSpec` with HKDF-SHA256 Expand on a wider domain,
`exportExpandDom`: an info of at most `2^61 - 98` bytes and `L ≤ 65535`. The shared model of
Expand has no value above `255 * 32 = 8160` bytes, so for `8160 < L ≤ 65535` the premise says
that the provider returns an error. The reference rejects `L > 8160` itself, and hpke-rs
rejects `L > 65535` itself. The theorems also take `|exporter_context| ≤ 2^61 - 120` (RFC
9180, Table 4) and `22 + |exporter_context| ≤ Usize.max`. The single-shot theorems take the
setup conditions of the single-shot result: 32-byte keys, the two bounds on `info` and, for
the sender, `RngYields`. `Sim.Witness.exportSpec` shows that the witness provider meets
`ExportSpec`.

## Check

`lake comparator`, the Lean audit tool, checks 66 theorems: the relational theorems, the
halves, the run halves, the export-only lemmas of single-shot seal and open and of the
reference context functions, the two theorems for keys of every length,
three lemmas about the spec of a context (`computeNonce_inj`, `ctxStep_at_limit`,
`ctxRun_limit`) and the witness theorems. The challenge
`lean/comparator/ComparatorChallenge.lean` states them with `sorry` and imports only the
translations, `HpkeSim/Rel.lean`, `HpkeSim/RefPure.lean` and the `HpkeSim` modules that prove nothing.
The two named modules prove only generic rules and lemmas about their own definitions, none
of the 66 theorems. Comparator makes sure that the proofs have these statements and use
only the axioms that `lean/comparator.json` permits. The tool runs in a `bwrap` sandbox,
on Linux only. In `tracks/hpke/lean`, after `lake build`, run:

```bash
lake build ComparatorChallenge ComparatorSolution && lake comparator --config comparator.json
```

The output ends with `Your solution is okay!`. If you change one of these statements,
change the challenge too.

## What the theorems trust

1. Premises on the provider. `ProviderSpec` groups eight premises: HKDF-Extract and
   HKDF-Expand on the base-mode domains, the RFC lengths (`LengthsStd`), a PRNG that
   succeeds, X25519 (`DhIsShared`, `PkIsShared`) and the AEAD on the domain `D`
   (`SealIsShared`, `OpenIsShared`). Seal takes `SetupSpec` and `SealIsShared`, and open
   takes `SetupSpec` and `OpenIsShared`. Seal also takes `RngYields`. The theorems for keys of
   every length also take `DhRejectsLen`. The context step and run theorems take
   `LengthsStd` and the AEAD premises. `send_export_refines` and `receiver_export_refines`
   take `ExportSpec`: `SetupSpec` and HKDF-SHA256 Expand on the wider domain
   `exportExpandDom`. `context_export_refines` takes only that Expand premise. The lower layers take
   subsets, except for their HKDF premises. `key_schedule_base_refines` and the three KDF
   theorems take their HKDF premises on all inputs, for Expand on every PRK of the hash
   length, which is stronger than any real provider allows. `key_schedule_base_refines_on` and
   `real_key_schedule_base_spec_on` take them on domains that the caller chooses.
2. The shared models (`lean/Shared/`). HMAC on a normalized key, the hash of a long key,
   X25519 and the AEAD are opaque.
3. The cryptolib model (`lean/Ref/FunsExternal.lean`). It connects the reference's HKDF,
   X25519 and AEAD calls to the shared models.
4. The `hacspec_lib` shim, 147 lines of plain Rust that replace the hacspec library.
5. 11 hand-written models on the real side: 10 `std` functions and `util::xor_bytes`.
6. 2 non-standard axioms, `Str.Insts.CoreFmtDisplay.fmt` and
   `hpke_rs_crypto.error.Error.Insts.CoreFmtDisplay.fmt`. Aeneas declares these `Display`
   functions as axioms, because their bodies are outside the translation. They occur only
   on error paths, and each is a function into an inhabited type.
7. hpke-spec is a correct reading of RFC 9180.
8. The two source edits in hpke-rs that Aeneas needs keep the behavior. No proof covers
   them. Differential tests against the upstream source, with a mock provider for the
   error exit, give evidence (appendix, section 7, item 6).

[Appendix section 5](appendix.md#5-trusted-base) gives each item in detail, the axioms of
each theorem, and `D` for the RustCrypto and libsignal providers.

## Limitations

1. Contexts. The step and run theorems cover the three AEADs with a key. For the
   export-only AEAD, each side has an error lemma, but no relational theorem joins them. A run is a Lean model of a caller
   (`realRun`, `refRun`), not translated code. The theorems say nothing about round trips:
   that `open` of the output of `seal` gives the plaintext back
   ([Multi-shot contexts](#multi-shot-contexts)).
2. Export. For `8160 < L ≤ 65535`, the export theorems rest on the premise that the provider
   returns an error ([Secret export](#secret-export)).
3. Base mode only. The PSK, Auth and AuthPSK modes, `AuthEncap` and `AuthDecap` are not
   proved ([appendix section 2](appendix.md#2-full-refinement-what-is-missing)).
4. One KEM and one KDF: DHKEM(X25519, HKDF-SHA256) and HKDF-SHA256. For HKDF-SHA384 and
   HKDF-SHA512 the reference returns an error
   ([appendix section 2](appendix.md#2-full-refinement-what-is-missing)). For AES-256-GCM
   the cryptolib model computes the shared AEAD, but hacspec returns an error. The model
   seal can also fail, but hacspec seal never fails
   ([appendix section 5](appendix.md#5-trusted-base)).
5. Keys of another length. `seal_base_refines_any_key` and `open_base_refines_any_key` cover
   a `pkR`, `enc` or `skR` of every length. They take one more premise, `DhRejectsLen`:
   `dh` of X25519 returns an error when a key does not have 32 bytes. For such a key, both
   sides return an error. The KEM and setup theorems still take 32-byte keys
   ([appendix section 6](appendix.md#6-proof-structure)).
6. The AEAD domain `D` and the length premises. The seal, open, step and run theorems say
   nothing outside `D`, and no theorem fixes `D` for a real provider
   ([appendix section 5](appendix.md#5-trusted-base)). The single-shot seal and open theorems
   and the setup run corollaries also take `|info| ≤ maxInfoLen` and
   `200 + |info| ≤ Usize.max`. The seal theorems and the seal step take
   `|pt| + 16 ≤ Usize.max` ([appendix section 4](appendix.md#4-statements)).
7. Provider premises. No theorem proves `ProviderSpec`, `ExportSpec` or `RngYields` for a
   real provider,
   because the RustCrypto provider does not extract. The witness provider is a model
   ([appendix section 5](appendix.md#5-trusted-base)).
8. Opaque models. HMAC, X25519 and the AEAD are opaque, so the theorems say nothing about
   these algorithms ([appendix section 5](appendix.md#5-trusted-base)).
9. Hand-written code. The cryptolib model, the shim and the 11 real-side models are not
   checked ([appendix section 5](appendix.md#5-trusted-base)).
10. Axioms. The theorems use `propext`, `Quot.sound`, `Classical.choice` and the two
    `Display` axioms ([appendix section 5](appendix.md#5-trusted-base)).
11. Allocation limits. The models ignore the length and allocation limits of hacspec and
    of Rust, so the theorems also cover lengths where a program panics
    ([appendix section 5](appendix.md#5-trusted-base)).
12. 32-bit targets. hacspec's SHA-256 overflows for a message of `2^29` bytes or more on a
    32-bit target. The base-mode HKDF domains exclude only the 64-bit limit `2^61`
    ([appendix section 5](appendix.md#5-trusted-base)).
13. The reference. No proof checks hpke-spec against RFC 9180. The shimmed reference passes
    24 RFC test vectors on x86-64, with published Rust primitives in place of the opaque ones
    ([appendix section 5](appendix.md#5-trusted-base)).
14. libsignal. A source comparison, not a proof, relates `e1a4b12d` to the hpke-rs 0.7.0
    of libsignal ([Relation to libsignal](#relation-to-libsignal)).
15. Partial CI. The docs workflow builds the Lean proofs of track C, because the site
    imports `HpkeSim`. The other checks of [appendix section 7](appendix.md#7-checks) run
    by hand.

## Relation to libsignal

libsignal `fc90b90f` encrypts with hpke-rs 0.7.0 in base mode with the suite
DHKEM(X25519, HKDF-SHA256), HKDF-SHA256, AES-256-GCM, through its own provider. It calls
only single-shot `seal` and `open` (`rust/crypto/src/hpke.rs`), so the context and export
theorems add nothing to the claim about libsignal. The manifest at `e1a4b12d` says version 0.6.1. `compare-hpke-rs-0.7.0.sh` compares its source
with the 0.7.0 crate files whose checksums libsignal's `Cargo.lock` records. They differ
in two places off the path of seal and open: a line of a `test_util` helper and a
formatting change in hpke-rs-crypto. No theorem discharges the premises for the libsignal
provider or fixes its AEAD domain `D`
([appendix section 1](appendix.md#1-sources)).

## Lessons from this track

1. The method found three differences. hpke-rs passes salt `[0x00]` where the RFC passes
   the empty string, which gives the same PRK. In the PSK modes, hpke-rs rejects a PSK
   shorter than 32 bytes, and the reference accepts any nonempty PSK. hpke-rs checks
   `L > 65535` in `LabeledExpand`, where the reference rejects `L > 255 * Nh`. The export
   theorems cover the gap with the premise `ExportSpec`.
2. hpke-rs groups the RFC steps into helper functions, and the reference follows the RFC
   step by step. So from the setup down, the proof cannot pair a real step with a reference
   step. Each side is proved alone against a pure Lean form of the reference, `Sim.RefPure`,
   and the two halves give the relational theorem. Only the single-shot theorems pair two
   steps: the setup and the one context call, which have relational theorems of their own. Each half needs a lemma that states the result of
   each small function, for example the bytes of a label. These lemmas are written by hand,
   because no tactic finds them yet. Lean checks them like every other theorem, so they add
   work, not trust.
