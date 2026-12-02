# Track B: X25519 (RFC 7748)

Track B proves that x25519-dalek computes X25519 as the hacspec reference does. For every
32-byte scalar and u-coordinate, x25519-dalek's `x25519` returns without panic, overflow or
divergence, and the reference `x25519_scalarmult` returns the same 32 bytes. The same holds
for `diffie_hellman` on the three secret types, one of which libsignal calls. The theorems
have no premises and use only the three standard axioms of Lean.

The [appendix](appendix.md) has the sources, the translation, all statements, the proof
files, the checks and the steps to reproduce.

## What is proved

| Real (x25519-dalek 2.0.1) | Reference | Theorem |
|---|---|---|
| `x25519` | `x25519_scalarmult` | `X25519Sim.x25519_refines` |
| `diffie_hellman` on `StaticSecret`, `EphemeralSecret`, `ReusableSecret` | `x25519_scalarmult` | `static_`, `ephemeral_` and `reusable_diffie_hellman_refines`. `diffie_hellman_refines` states the three and the `as_bytes` row as one theorem |
| `StaticSecret::diffie_hellman`, then `SharedSecret::as_bytes` (the libsignal call) | `x25519_scalarmult` | `static_diffie_hellman_as_bytes_refines` |
| `x25519` on `X25519_BASEPOINT_BYTES` | `x25519_secret_to_public` | `x25519_basepoint_refines` |
| `diffie_hellman`, then `SharedSecret::was_contributory` | `x25519_scalarmult`, then not `x25519_is_all_zero` (our addition) | `static_diffie_hellman_was_contributory_refines` and two others. `diffie_hellman_was_contributory_refines` states the three as one theorem |
| the six accessors `to_bytes` and `as_bytes` | the identity on the bytes | `Sim/X25519.lean` |

The main theorem (`lean/Sim/X25519.lean`):

```lean
theorem x25519_refines (k u : Array U8 32#usize) :
    x25519_dalek.x25519.x25519 k u ⦃ r =>
      x25519_ref.x25519_scalarmult k u = ok r ⦄
```

`⦃ ⦄` is the Aeneas total-correctness triple. The relation on inputs and outputs is
equality of bytes. The next theorem covers the call that libsignal makes,
from `StaticSecret::diffie_hellman` on. Review links the step before it, `PublicKey::from(u)`
(trust item 5):

```lean
theorem static_diffie_hellman_as_bytes_refines (s u : Array U8 32#usize) :
    (do
      let ss ← x25519_dalek.x25519.StaticSecret.diffie_hellman s u
      x25519_dalek.x25519.SharedSecret.as_bytes ss) ⦃ r =>
      x25519_ref.x25519_scalarmult s u = ok r ⦄
```

[Appendix section 5](appendix.md#5-statements) gives the other statements.

## How the proof goes

The proof follows the call path from the API down to the ladder step. Every layer is
proved.

| Layer | Reference | Real | Lean |
|---|---|---|---|
| API functions | `x25519_scalarmult` | `x25519`, `diffie_hellman`, accessors | `Sim/X25519.lean` |
| All-zero check | `x25519_is_all_zero` | `was_contributory` | `Sim/Contributory.lean` |
| Clamped multiplication | `x25519_scalarmult` | `MontgomeryPoint::mul_clamped` | `Sim/Full.lean` |
| Scalar clamping | `decode_scalar`, `mask_scalar` | `scalar::clamp_integer` | `Sim/Full.lean` |
| Point decoding | `decode_point` | `FieldElement51::from_bytes` | `Sim/Full.lean`, `Sim/Bytes.lean` |
| Ladder | `montgomery_ladder` | `Mul<&Scalar> for &MontgomeryPoint` | `Sim/LadderMath.lean`, `Sim/RefSide.lean`, `Sim/RealSide.lean` |
| Ladder step | `point_add_and_double` | `differential_add_and_double` | `Sim/Pilot.lean`, `Sim/Discharge.lean` |
| Point encoding | `encode_point` | `ProjectivePoint::as_affine` | `Sim/Full.lean`, `Sim/Bytes.lean` |

A relation `toZ` maps the five 64-bit limbs of a dalek field element to `ZMod (2^255 - 19)`.
A limb bound travels with it. Three kinds of argument close the layers:

1. Lockstep. In the ladder step, the two sides match operation for operation. 19 `step`
   calls with field contracts and four ring identities close it. One identity is needed
   because dalek computes `z2` as `E * (121666 E + BB)` and RFC 7748 as
   `E * (AA + 121665 E)`.
2. Invariant. The two ladders do not match. The reference runs 256 iterations and swaps the
   two points before and after each step. dalek runs 255 and swaps only when the scalar bit
   changes. A hand-written invariant and a scaling
   argument over a ring relate them. After the first step, the two states agree only up to
   a nonzero factor, and the encoding `x / z` cancels it.
3. Closed forms. Clamping, decoding, encoding and the wrappers reduce to equalities of
   bytes and numbers mod p.

The field operations reuse the proofs of
[`curve25519-dalek-lean-verify`](https://github.com/Beneficial-AI-Foundation/curve25519-dalek-lean-verify),
a project that verifies curve25519-dalek with Aeneas. They are ported to the Aeneas
version of this project. [Appendix section 2](appendix.md#2-how-each-layer-is-proved)
explains each layer, and [section 7](appendix.md#7-proof-structure) the proof files.

## What the theorems trust

The API theorems have no premises, and no theorem uses axioms beyond `propext`,
`Classical.choice` and `Quot.sound`. No primitive is opaque: both sides reduce to
arithmetic mod p. The theorems rest on these points, which `#print axioms` does not show:

1. The reference is a port of the hacspec spec to plain Rust, because Aeneas does not
   accept hacspec. The port and our 9-line all-zero check are trusted. RFC 7748 test
   vectors and edge inputs test them.
2. The Lean field model of the reference, over `ZMod (2^255 - 19)`, is written by hand.
3. 10 hand-written Lean definitions model `subtle` and `zeroize` on the real side.
4. The real code is a copy of curve25519-dalek 4.2.0 that `curve25519-dalek-lean-verify`
   changed in 361 lines to make it extractable. One patch also edits the generated Lean of
   `mul` to fix a name clash, and Lean does not check it against the Aeneas output.
5. libsignal builds `StaticSecret` and `PublicKey` with two `From<[u8; 32]>` impls that
   are not extracted. Charon cannot start from them, and a start from the whole module
   adds 28 opaque functions as axioms. Review of the Rust source, not a proof, shows that
   they are the identity on the bytes.

[Appendix section 6](appendix.md#6-trusted-base) gives the details and the axiom checks.

## What is not covered

1. Public-key derivation `PublicKey::from(&secret)`, which goes through Edwards
   arithmetic and the basepoint table. Parts of the proof exist
   ([appendix section 7](appendix.md#7-proof-structure)). The
   [fork track](../fork/README.md) proves it for curve25519-dalek 5.0.0.
2. Key generation. The reference has none, the extraction does not model the RNG, and
   functional refinement cannot state that bytes are random.
3. The `From` and `AsRef` conversions, the trait impls, constant-time behavior and the
   erasure of secrets.

[Appendix section 3](appendix.md#3-gaps-rfc-7748-the-reference-and-x25519-dalek) compares
RFC 7748, the reference and x25519-dalek item by item.

## Relation to libsignal

libsignal uses x25519-dalek 3.0.0 on curve25519-dalek 5.0.0. The track proves x25519-dalek
2.0.1 on the 4.2.0 copy, because 3.0.0 needs curve25519-dalek 5. A script,
`compare-dalek5.py`, compares the proved path with the libsignal versions. The 14 compared
items of x25519-dalek are identical. They include the two `From<[u8; 32]>` impls, which
are not extracted. On the curve25519-dalek side, four compared items differ through three
reviewed extraction edits. One of them, `mul_bits_be`, is not on the proved path. This is
a source comparison, not a proof. It covers builds with the serial u64 field backend.
[`tracks/fork/`](../fork/README.md) proves the 3.0.0 functions through another route.
[Appendix section 1](appendix.md#1-sources-and-libsignal) has the full comparison.

## Lessons from this track

1. Where the control flows match, as in the ladder step, the proof is mechanical. Where
   they differ, as in the ladder, it needs a hand-written invariant that no generic rule
   produces.
2. The method found a real difference: dalek and the RFC use different formulas for `z2`.
3. The ladder argument is pure algebra over a ring. The Aeneas parts of the proof only
   connect each program to it.
4. The hacspec reference misses two parts of RFC 7748: key generation and the all-zero
   check. We added the check to the port, but key generation stays out. A
   refinement theorem is only as complete as its reference.
5. Proofs ported from another project depend on the goal shapes after `step*`. An Aeneas
   update can break them.
