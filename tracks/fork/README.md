# Fork track: curve25519-dalek 5.0.0 and x25519-dalek 3.0.0

This track proves that functions of curve25519-dalek 5.0.0 and x25519-dalek 3.0.0 refine
two references: X25519 of track B (RFC 7748) and Ristretto of track D (RFC 9496). Refine
means that the real function returns, and returns what the reference returns. These are
the dalek versions in libsignal. Tracks B and D prove older versions.

The track builds on
[`curve25519-dalek-fork`](https://github.com/Beneficial-AI-Foundation/curve25519-dalek-fork/tree/95b5831c63ff1c5f6287bd3a77569412a9afdbfb)
(the fork). The fork proves that its Aeneas translation of curve25519-dalek computes Lean
definitions written by hand (the fork's model). This track proves that each reference
computes the same model. The two results compose into theorems about dalek against the
reference, with no second proof of the dalek code.

A libsignal user relies on two theorems. `static_diffie_hellman_as_bytes_refines` covers
the X25519 agreement of `PrivateKey::calculate_agreement`, and
`public_key_from_static_as_bytes_refines` covers the public key of
`PrivateKey::derive_public_key_bytes`. Track B proves the agreement for x25519-dalek 2.0.1,
and a source comparison links it to 3.0.0. This track proves it for 3.0.0 directly, and also
proves the public key, which track B leaves open. For Ristretto, this track proves 5.0.0,
where track D proves a copy of 4.2.0.

The [appendix](appendix.md) has the details and the steps to reproduce.

## What is proved

The dalek theorems relate a dalek function to a reference function. Each dalek function
returns without panic, overflow or divergence. For X25519, the reference returns the same
bytes. For Ristretto, `compress` and `encode` give the same bytes, and the other theorems
relate the represented points. The theorems hold for the four builds that the fork
translates: 64-bit and 32-bit Linux targets, each with and without the feature
`precomputed-tables`. The main results:

| Real | Reference | Theorem |
|---|---|---|
| `PublicKey::from(u)`, `StaticSecret::diffie_hellman`, `SharedSecret::as_bytes` (libsignal `calculate_agreement`) | `x25519_scalarmult` | `static_diffie_hellman_as_bytes_refines` |
| `PublicKey::from(&secret)`, `PublicKey::as_bytes` (libsignal `derive_public_key_bytes`) | `x25519_secret_to_public` | `public_key_from_static_as_bytes_refines` |
| `diffie_hellman` on the three secret types, and `x25519` | `x25519_scalarmult` | `static_diffie_hellman_refines`, two others, and `x25519_refines` |
| `CompressedRistretto::decompress` | `decode` | `decompress_refines` |
| `RistrettoPoint::compress` | `encode` | `compress_refines` |
| `Mul<&Scalar> for &RistrettoPoint` | `point_mul` | `mul_refines` |

The X25519 theorems are in the namespace `ForkSim`. The Ristretto theorems have one copy per
build, in a namespace such as `ForkRistretto.«x86_64-tables»`. The theorem for the
libsignal agreement (`lean/ForkSim/X25519Dalek.lean`):

```lean
theorem static_diffie_hellman_as_bytes_refines (k u : Array U8 32#usize) :
    (do
      let pk ← PublicKey.Insts.CoreConvertFromArrayU832.from u
      let ss ← StaticSecret.diffie_hellman k pk
      SharedSecret.as_bytes ss) ⦃ r => x25519_ref.x25519_scalarmult k u = ok r ⦄
```

`⦃ ⦄` is the Aeneas total-correctness triple: the program returns, and its result meets the
condition. Track B has a theorem of the same name, but its statement starts at
`StaticSecret::diffie_hellman` and leaves out `PublicKey::from(u)`.

Ristretto decoding has no premise. Encoding needs a dalek point on the curve with limbs
below `2^52` (below `2^26` on the 32-bit builds). Multiplication also needs a scalar below
`2^255` whose value mod `l` equals the reference scalar. It relates the two results only
if the scalar is below `l` or `l • P = 0`. Other theorems cover the curve25519-dalek
functions under x25519-dalek, the public keys, the all-zero check, the accessors,
`PartialEq` and the `Drop` impls that zero the secrets. The reference theorems relate each
reference to the fork's model. The [appendix](appendix.md#1-statement) gives all
statements, in sections 1, 7.1 and 8.1.

## How the proof goes

The fork's spec of a dalek function gives its result as a value of the fork's model, for
example `curve25519.x25519 k u`. This track proves that the reference returns the same
value. The two facts together give the dalek theorem. So the proof never relates single
steps of the two programs. The other tracks do. Track A steps both programs in lockstep (one
step on each side at a time). Tracks B and D step the real side by contracts. Track C proves
each side alone against a pure Lean form of the reference.

1. X25519. The reference ladder comes from track B as a pure function. The proof shows
   that the fork's clamping and decoding agree with RFC 7748, and that the extra ladder
   step of the reference at bit 255 changes nothing.
2. Ristretto. `decode` and `encode` follow the fork's definitions step by step. Each dalek
   theorem is proved once, then applied to the specs of the four builds.
3. x25519-dalek. The fork has no Lean code for this crate. This track translates it with
   the fork's toolchain and defines its calls into curve25519-dalek as the fork's functions.

[Appendix section 5](appendix.md#5-proof-structure) gives the proof files, and section 7.4
those of Ristretto.

## What the theorems trust

The reference theorems use only `propext`, `Classical.choice` and `Quot.sound`. Most dalek
theorems add one or more of the fork's three axioms. `basepoint_eq` and the six accessor
theorems use only the standard three. Each axiom states that a Rust crate
meets the fork's contracts for it: `RustAx.core` for `core`, `RustAx.subtle` for `subtle`
and `RustAx.zeroize` for `zeroize`. A check in `lean/Checks/` pins the axioms of each
main theorem. It compares the names, not the contracts. The theorems also trust:

1. The fork's model, its hand-written Rust model types
   (`Curve25519Dalek/TypesExternal.lean` and `Subtle/Types.lean`), and the definitions
   that the Ristretto statements use to relate dalek points to reference points.
2. The fork's translation: its patches to the dalek source, which review alone links to
   the published crate, Charon, Aeneas and the four builds.
3. The track B and D field models, the track D scalar model, and the `ref-plain`
   references. These are ports of the hacspec specs to plain Rust, because Aeneas does not
   accept hacspec.
4. Two hand-written files that link x25519-dalek to the fork, and the hypotheses that the
   RNG returns 32 bytes.
5. Our reference function `x25519_is_all_zero` and the review that links it to RFC 7748,
   section 6.1.

[Appendix section 4](appendix.md#4-assumptions) gives the details and the axiom checks, and
sections 7.3 and 8.4 the additions for Ristretto and x25519-dalek.

## What is not covered

1. Other builds, for example the `simd` backend and the aarch64 builds of the mobile
   clients. Only a reading of the source shows that aarch64 uses the proved code.
2. Constant-time execution, the erasure of secrets from memory, and the ownership rules of
   the API. Aeneas does not translate the calls to `drop`.
3. Randomness of key generation, the `Debug` and `Hash` impls, and the features `getrandom`
   and `serde`.
4. The rest of the libsignal functions around the x25519-dalek calls.

[Appendix section 1](appendix.md#1-statement) gives the builds, and sections 8.1 and 8.3
the other limits.

## Relation to libsignal

libsignal `fc90b90f` uses x25519-dalek 3.0.0 and curve25519-dalek 5.0.0, the versions this
track proves. The `src/` of x25519-dalek in the fork equals the crates.io release that
libsignal locks, with the same checksum. The theorems cover two libsignal functions at the
level of their x25519-dalek calls. libsignal does not call `was_contributory`. The fork
locks older versions of `zeroize` and `rand_core` than libsignal. Review shows that the
differences do not change what the proofs use.
[Appendix section 8.2](appendix.md#82-source-and-translation) has the comparison.

## Lessons from this track

1. A shared model lets one proof of the real code serve many references. This track proves
   nothing again that the fork proves.
2. A composed theorem can say only what the fork's specs state. The fork's `decompress`
   spec states the point, not its coordinates, so this track cannot compare them.
3. The two programs read a scalar differently. dalek multiplies by the 32-byte integer,
   and the reference by its value mod `l`, the prime order of the Ristretto group. For the
   point `(0, -1)` and `k = l`, the two products differ, but their Ristretto encodings
   agree.

[Appendix section 7.1](appendix.md#71-statement) gives the scalar argument.
