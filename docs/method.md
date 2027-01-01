# Method and details

This file gives the method of all tracks, the trust accounting and the rules for the
proofs. It also gives the per-track numbers that the main [README](../README.md) leaves
out, the repository layout and the steps to reproduce. Each track README gives the exact
theorems and the details of its study.

The project asks three questions:

1. Do both kinds of code go through Charon and Aeneas, and with how many edits?
2. Can Lean prove a refinement theorem between the two translations?
3. How much of that proof is generic, so that a tactic can produce it?

Both programs are deterministic. Thus the target theorem of the README states that the
results agree on every input that satisfies the premises. Full refinement for one API pair
says nothing about the other public functions of either program. The end goal is full
refinement for every public function of the real implementation that has a counterpart in
the reference. A full theorem needs the unit theorem and one more result for each layer
between the unit and the API.

## 1. Translation

Aeneas translates safe Rust. Charon reads the MIR of each Rust program and writes LLBC.
Aeneas reads LLBC and writes Lean. Both programs of a track go into one Lake project, in
separate namespaces. Tracks B, C and D use Aeneas `nightly-2026.12.17-ab0f217`, Charon
`0.1.343`, Rust `nightly-2026-11-25` and Lean `v4.36.0`. Track A uses Aeneas
`nightly-2026.10.12-d119a47`, Charon `0.1.281`, Rust `nightly-2026-09-17` and Lean
`v4.31.0`. `tracks/fork/` uses the versions that
curve25519-dalek-fork pins. Each track
records every source edit and every hand-written Lean definition.

Each study started from one unit below one API pair, a small part that tests the method at
a low cost.

## 2. Relation

Each track defines its own relation between the two representations. Track A compares
32-bit word lists. Tracks B and D map five 64-bit limbs in radix `2^51` to an element of
`ZMod (2^255 - 19)` and also bound the limbs. Track C compares byte strings and maps
algorithm identifiers.

## 3. Matching steps

The proofs use the Aeneas `step` tactics. A matching point is a call, a field operation or
a shared primitive that both programs reach. The tracks relate the two sides at these
points in three ways:

1. Lockstep rule. Track A has one rule, `lockstep_bind`. It takes one step on each side
   and relates the results. It handles 16 of the 18 calls of the block core. The last call
   of the double round and of the rounds closes directly by the theorem for that call.
2. Real side by contracts, reference in closed form. In the track B ladder step and in
   track D, the proof steps through the real side one field operation at a time. Each step
   uses a contract stated over the relation. One lemma computes the reference in closed
   form, and ring identities match the results. The track B ladder step has 19 such steps:
   18 field operations and one constant.
3. Each side separately. Track C proves each side alone against a pure Lean form of the
   hpke-spec reference, over the shared models. The relational theorem is a corollary of
   the two results.

Where the control flows differ, the proof needs a hand-written lemma or invariant. The
track B ladder needs an invariant and a scaling argument. After the first iteration, the
two states agree only up to a projective factor, which is nonzero if `u ≠ 0`. The case
`u = 0` is proved separately. The track D rejection tests need two
hand-written arguments.

`tracks/fork/` uses none of these three ways. Its theorems refine through a shared model,
the Lean definitions of curve25519-dalek-fork. The fork proves the dalek translation
against these definitions, and `tracks/fork/` proves the reference against the same
definitions.

## 4. Trust accounting

Each track states its trusted base in four parts:

1. Premises. They appear in the theorem statement.
2. Trusted definitions. These are hand-written Lean models of functions that Aeneas leaves
   opaque, and Rust shims or ports. `#print axioms` does not show them.
3. Axioms. `#print axioms` lists them for every main theorem. Each track names or counts
   every axiom outside `propext`, `Classical.choice` and `Quot.sound`, and gives its
   origin.
4. Tools. rustc's MIR, Charon, Aeneas, the Aeneas Lean library and the Lean kernel.

The shared library `shared/dalek/` adds a fifth part:

5. Edits of the generated Lean. The three patches in `shared/dalek/patches/` each change
   one call, so that Lean elaborates it. `shared/dalek/inline-table.py` replaces the 768
   binds of the basepoint table with one literal. Lean does not check these edits against
   the Aeneas output. The theorems that use `Curve25519Dalek/Funs.lean` hold for the
   edited text.

## 5. Rules for the proofs

No `sorry`. No hand-written proof changes `maxHeartbeats`, so every proof fits the default
limit of 200,000 heartbeats. A proof that does not fit is split into lemmas. Aeneas writes
a `maxHeartbeats` option at the top of each file it generates, 1,000,000 by default. The
extraction commands of tracks A to D, and of the fork's Ristretto reference and
x25519-dalek, pass `-max-heartbeats 200000`, so their generated files also use the default
limit. The fork's X25519 reference extraction (`tracks/fork/extract-ref.sh`) does not pass
it, so its generated files keep 1,000,000.

## 6. Per-track details

### 6.1 Sources and units

| Track | RFC | Reference | Real implementation | Unit |
|---|---|---|---|---|
| [A](../tracks/chacha20poly1305/README.md) | RFC 8439 (ChaCha20) | [hax-style ChaCha20 spec](https://github.com/cryspen/hax/tree/a1ddcfffd617a9f29442acb900a01df7339f3ea8/examples/chacha20) (`cryspen/hax`) | [libcrux HACL ChaCha20](https://github.com/cryspen/libcrux/tree/3ade18381ad3144d755507f97994933d8585839b/crates/algorithms/chacha20poly1305) (`cryspen/libcrux`) | block core |
| [B](../tracks/x25519/README.md) | RFC 7748 (X25519) | [hacspec curve25519 spec](https://github.com/hacspec/specs/blob/c511110d6f4bb4628da193a2c8e44c928d9555b8/curve25519/src/curve25519.rs) (`hacspec/specs`), ported to plain Rust | [x25519-dalek 2.0.1](https://github.com/dalek-cryptography/curve25519-dalek/tree/4ac84dd0668b1d2e51654fcdffe4ae6a687bef00/x25519-dalek) on [curve25519-dalek 4.2.0](https://github.com/Beneficial-AI-Foundation/curve25519-dalek-lean-verify/tree/26d49052347e52cb3923952ea225d28faf48fe72/curve25519-dalek), as modified by `curve25519-dalek-lean-verify` | full refinement for these pairs: `x25519` and the three `diffie_hellman` methods against `x25519_scalarmult`. `x25519` on `X25519_BASEPOINT_BYTES` against `x25519_secret_to_public`. `was_contributory` after `diffie_hellman` against the negation of our all-zero check. The accessors are proved to be the identity |
| [C](../tracks/hpke/README.md) | RFC 9180 (HPKE) | [hacspec HPKE spec](https://github.com/Beneficial-AI-Foundation/hpke-spec/tree/6d07f6c5d9e0c314d2720bf2903cb91b274912af) (`Beneficial-AI-Foundation/hpke-spec`, a fork of `cryspen/hpke-spec`) behind a library shim | [`cryspen/hpke-rs` `e1a4b12d`](https://github.com/cryspen/hpke-rs/tree/e1a4b12d3e630c713a89e97a2a91e4a597f3fc82) | full refinement in base mode, with DHKEM(X25519, HKDF-SHA256), HKDF-SHA256 and the three AEADs, under the provider premises: single-shot `seal` and `open`, context `seal` and `open` at every sequence number, and secret export. The key schedule, the KEM and the setup are proved as layers |
| [D](../tracks/ristretto/README.md) | RFC 9496 (ristretto255) | [hacspec ristretto spec](https://github.com/hacspec/specs/blob/c511110d6f4bb4628da193a2c8e44c928d9555b8/ristretto/src/ristretto.rs) (`hacspec/specs`), ported to plain Rust | [curve25519-dalek 4.2.0](https://github.com/Beneficial-AI-Foundation/curve25519-dalek-lean-verify/tree/26d49052347e52cb3923952ea225d28faf48fe72/curve25519-dalek), as modified by `curve25519-dalek-lean-verify` (the copy of track B) | `CompressedRistretto::decompress` against `decode`, and `RistrettoPoint::compress` against `encode` (full refinement for these pairs) |

### 6.2 API pairs and missing results

The section "How the proof goes" of the track A and D READMEs, and section 6 of the track C
appendix, show the call path from the API down to the unit and the status of each layer.
For tracks A and C, the appendix also lists the missing results. For track B, see [How each layer is
proved](../tracks/x25519/appendix.md#2-how-each-layer-is-proved) in its appendix.

| Track | Public API pair | Main missing result |
|---|---|---|
| [A](../tracks/chacha20poly1305/appendix.md#2-the-unit-in-full-refinement) | `chacha20_encrypt` against `chacha20`, then the AEAD | the key setup, the message loop, and a Poly1305 reference |
| [B](../tracks/x25519/README.md#what-is-not-covered) | `x25519_dalek::x25519` and the three `diffie_hellman` methods against `x25519_scalarmult`, and `was_contributory` after `diffie_hellman` against the negation of our all-zero check | none for these pairs. `X25519Sim.x25519_refines`, `X25519Sim.static_diffie_hellman_as_bytes_refines` and the theorems for the other secret types and for `was_contributory` are proved. The two `From<[u8; 32]>` impls that libsignal uses, at key construction and in the agreement, are linked by review, not by proof. Key generation, `PublicKey::from(&secret)`, which derives the public key through Edwards tables, the conversions and the trait impls are not covered |
| [C](../tracks/hpke/appendix.md#2-full-refinement-what-is-missing) | `Hpke::seal` and `open` against `HpkeSeal` and `HpkeOpen` | none for base mode. Round trips, the PSK, Auth and AuthPSK modes and the other KEMs and KDFs are not covered ([limitations](../tracks/hpke/README.md#limitations)) |
| [D](../tracks/ristretto/README.md#what-is-proved) | `decompress` against `decode`, `compress` against `encode` | none for these pairs. `RistrettoSim.decompress_refines` and `RistrettoSim.compress_refines` are proved. For scalar multiplication, only the reference side is proved (`RistrettoSim.point_mul_spec`). The real side is proved for curve25519-dalek 5.0.0 through the fork ([`tracks/fork/` appendix, section 7](../tracks/fork/appendix.md#7-ristretto-track-d)). The other group operations and `from_uniform_bytes` are not covered |

### 6.3 Theorems and trusted base

| | A ChaCha20 | B X25519 | C HPKE | D Ristretto |
|---|---|---|---|---|
| Main theorem | `Sim.core_refines` | `X25519Sim.x25519_refines`, `X25519Sim.static_diffie_hellman_as_bytes_refines` and `X25519Sim.static_diffie_hellman_was_contributory_refines`, with `X25519Sim.mul_clamped_refines` and the ladder step `X25519Sim.differential_add_and_double_refines_proved` as layers | `Sim.seal_base_refines` and `Sim.open_base_refines`, with the layers `Sim.key_schedule_base_refines`, the KEM `Sim.encap_refines` and `Sim.decap_refines`, and the setup `Sim.setup_sender_refines` and `Sim.setup_receiver_refines`. For contexts, `Sim.context_seal_refines`, `Sim.context_open_refines`, `Sim.run_refines`, `Sim.setup_sender_run_refines` and `Sim.setup_receiver_run_refines`. For export, `Sim.context_export_refines`, `Sim.send_export_refines` and `Sim.receiver_export_refines` | `RistrettoSim.decompress_refines` and `RistrettoSim.compress_refines` |
| Premises | output buffer of 16 words, `ctx` equals the reference state | none for the API theorems. The ladder step theorem needs limb bounds below `2^53` and `2^54` | `SetupSpec` on the provider (HKDF, X25519, the RFC lengths, the PRNG). Seal also takes `SealIsShared` on an AEAD domain `D` and `RngYields`. Open also takes `OpenIsShared` on `D`. Base mode, matching identifiers, equal input bytes, 32-byte keys and bounds on `info`. Two more theorems drop the 32-byte keys under `DhRejectsLen`. The lower layers take subsets, but `key_schedule_base_refines` and the KDF theorems take HKDF premises on all inputs (for Expand, on every PRK of the hash length), and `key_schedule_base_refines_on` and `real_key_schedule_base_spec_on` on domains that the caller chooses. The context step and run theorems take `LengthsStd` and the AEAD premises. The single-shot export theorems take `ExportSpec`, which widens the Expand domain to `L ≤ 65535`. `context_export_refines` takes only that Expand premise | none for decoding. For encoding, every limb of the point is below `2^53` |
| Trusted definitions | none | the plain-Rust port, the `ZMod p` field model, 10 `subtle` and `zeroize` models, 4 of them only for `was_contributory`. For libsignal's use, the review of two `From<[u8; 32]>` impls | the shared HKDF model (HMAC opaque), the shared X25519 model (opaque), the shared AEAD model (opaque), the cryptolib model, the `hacspec_lib` shim, 11 hand-written models | the plain-Rust port, the `ZMod p` field model, 7 `subtle` models and the type `Choice` from the shared library |
| Axioms beyond the standard 3 | none | none | 2 formatting declarations | none |
| Source edits | reference 33 lines, real 0 lines | reference port: 229 changed lines and a 32-line field module. Of the 229 lines, 166 are the port and 63 are our 9-line all-zero check and the new tests. Real: 0 lines here, 361 lines in `curve25519-dalek-lean-verify`, 0 in x25519-dalek | reference 0 lines (shim 147 lines), real 4 lines in two files | reference port: a 175-line `lib.rs`, a 50-line field module, a 52-line `edwards.rs` and a 22-line `scalar.rs`, real 0 lines here (the copy of track B) |
| Matching steps | lockstep at the call level: all 18 calls match, 16 through the lockstep rule | in the ladder step, at the level of field operations: 19 steps (18 field operations and one constant). The ladder needs a hand-written invariant | at the pure functions of `Sim.RefPure`: each side is proved against them, and the relational theorems follow | at the level of field operations, in `sqrt_ratio_i`, `decompress` and `compress`. The rejection tests need two hand-written arguments |

All main theorems are proved. Every relation is total. Each theorem proves that both
programs return on the premise domain, with no panic or overflow, and that the results
agree. For the track C KEM and setup, both results are an error exactly when the X25519
output is all zero. For single-shot seal and open on 32-byte keys, both results are an error exactly
when the X25519 output is all zero or the shared AEAD has no value. On keys of another
length, under `DhRejectsLen`, both results are an error. The track C real side
runs on an abstract provider, so the provider premises stay assumptions.

### 6.4 The fork track

[`tracks/fork/`](../tracks/fork/README.md) builds on
[`curve25519-dalek-fork`](https://github.com/Beneficial-AI-Foundation/curve25519-dalek-fork/tree/95b5831c63ff1c5f6287bd3a77569412a9afdbfb),
which proves its Aeneas translation of curve25519-dalek 5.0.0 against Lean definitions
written by hand. It proves the track B reference equal to the fork's `x25519`. Composed
with the fork's specs, this gives `MontgomeryPoint::mul_base_clamped` and `mul_clamped` of
that translation against the reference. It also proves the track D reference `decode` and
`encode` equal to the fork's `decodeRep` and `encodeRep`. For `encode`, this holds on
every representative `(X, Y, Z, T)` of a point, with `Z ≠ 0` and `X Y = Z T`. It proves
that the reference `point_mul s` multiplies by the representative of `s` below `l` in the
fork's group. Composed with the fork's specs, this gives
`CompressedRistretto::decompress`, `RistrettoPoint::compress` and `Mul<&Scalar> for
&RistrettoPoint` of 5.0.0 against the reference. It also gives decode,
`Scalar::from_bytes_mod_order`, multiplication and encode end to end, on every pair of
32-byte inputs. If the scalar is below `l`, the dalek product and the reference product
are the same point. For an even point they have the same encoding. The translation covers
four builds with the `serial` backend, after the fork's translation patches.

On top of these results, it translates x25519-dalek 3.0.0, the version in libsignal, with
the fork's toolchain. It states each function that x25519-dalek defines or derives, with
libsignal's features and `reusable_secrets`, except `Debug`, `Hash` and the inherited
default trait methods. Key generation is proved under the premises that the RNG returns
and that it returns 32 bytes. It proves `diffie_hellman`, `PublicKey::from(&secret)`,
`x25519`, `was_contributory` after `diffie_hellman` and the two call sequences of
libsignal against the reference. The x25519-dalek theorems state return values, not the
ownership rules of the API or the erasure of secrets from memory. The fork track trusts
three axioms of the fork, `RustAx.core`, `RustAx.subtle` and `RustAx.zeroize` ([fork
appendix, section 4](../tracks/fork/appendix.md#4-assumptions)).

### 6.5 RFC test vectors and reference gaps

No reference is checked against its RFC by proof. Tracks B, C and D run RFC test vectors.
Track C runs 24 RFC 9180 vectors (16 off x86-64) on the shimmed reference, with
published Rust primitives in place of the opaque ones ([appendix, section 5, item
11](../tracks/hpke/appendix.md#5-trusted-base)). Track B runs the RFC 7748 vectors of
sections 5.2 and 6.1 and a set of edge inputs. The iterated test runs up to 1,000
iterations. Track D runs the 45 cases of RFC 9496, Appendix A.1 and A.2, and the 6 cases of
A.4. The reference of track D is modelled
on dalek, so a shared error of the two programs is not found. Track B's reference also
misses two parts of RFC 7748: key generation and the check for the all-zero shared secret.
Track B adds the check to the reference, so the check rests on review and tests. The track
B appendix lists the gaps between the RFC, the reference and x25519-dalek ([section
3](../tracks/x25519/appendix.md#3-gaps-rfc-7748-the-reference-and-x25519-dalek)).

### 6.6 Differences found and code in libsignal

The proofs found real differences between the implementations. hpke-rs passes the HKDF
salt `[0x00]` where RFC 9180 passes the empty salt, and it has its own short-PSK check
(track C). dalek computes `z2` of the ladder step with a different formula from RFC 7748
(track B).

libsignal ships later versions of code that the tracks prove: dalek's X25519 agreement
path from `StaticSecret::diffie_hellman` down (track B), hpke-rs single-shot `seal` and
`open` in base mode (track C), and dalek's Ristretto decoding and encoding (track D). libsignal locks hpke-rs 0.7.0,
and track C proves commit `e1a4b12d`. `tracks/hpke/compare-hpke-rs-0.7.0.sh` compares the
two sources: they differ only in a test helper and in formatting. libsignal uses later
versions of dalek. For tracks B and D, a source comparison, not a proof, relates the
proved code to those versions. `tracks/fork/` proves curve25519-dalek 5.0.0 and
x25519-dalek 3.0.0, the versions in libsignal, through the fork.

## 7. Repository layout

| Path | Content |
|---|---|
| `tracks/<track>/README.md` | the full description of the track |
| `tracks/<track>/lean/` | the Lake project: generated code, hand-written models, proofs in `Sim/` (`HpkeSim/` in track C, `ForkSim/`, `ForkRistretto/` and `ForkCommon/` in `tracks/fork/`) |
| `shared/dalek/` | the curve25519-dalek extraction and Lean library that tracks B and D import ([README](../shared/dalek/README.md)). `lean/Curve25519Dalek/Specs/` has the field specs, the point specs and the spec of `Scalar::as_radix_16`. Most point specs state their results in the group of `DalekSim/Edwards.lean`. A `#guard_msgs` check shows that each of the 41 top-level specs uses the standard axioms only. It also extracts the basepoint table path of the X25519 public key. It proves that entry `j` of row `i` of the table encodes `[(j + 1) 256^i] B` mod `p`. Every limb is below `2^52` |
| `tools/` | scripts that compute certificates and witness points for the proofs in `shared/dalek/lean/DalekSim/`. The proofs check them, so the scripts are not trusted |
| `tracks/<track>/` other directories | work copies of the Rust sources and extraction scripts |
| `scripts/fetch-upstreams.sh` | clones the upstream repositories at the recorded commits and prepares the Lean projects |
| `scripts/check-short-names.py` | finds names in the generated Lean that Lean binds to a different declaration from the crate-level one (Aeneas issue #1458) |
| `NOTICE.md` | the third-party code in this repository and its licenses |

## 8. Reproduce

1. Unpack the Aeneas release `nightly-2026.12.17-ab0f217` into `.aeneas-2026.12.17/` and
   the release `nightly-2026.10.12-d119a47` into `.aeneas/`, both at the repository root.
   Tracks B, C and D use the first one, and track A uses the second one. Each contains
   `aeneas`, `charon`, `charon-driver` and `backends/lean`. Install the Rust toolchain named
   in the `rust-toolchain` file of each release.
2. Run `scripts/fetch-upstreams.sh` from the repository root.
3. In each `tracks/<track>/lean/`, run `lake build`. The first build fetches Mathlib and
   the other Lean packages.
4. For the extraction and the axiom checks, follow the reproduce sections of the track
   appendices: section 8 for tracks A, C and D, section 9 for track B, and sections 6, 7.5
   and 8.5 for `tracks/fork/`.
