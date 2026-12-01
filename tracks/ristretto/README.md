# Track D: Ristretto decoding and encoding (RFC 9496)

Track D proves that dalek's Ristretto decoding and encoding compute the same as a hacspec
reference. Ristretto is a prime-order group built on the curve edwards25519. For every
32-byte input, `CompressedRistretto::decompress` returns without panic, overflow or
divergence. The reference `decode` rejects the same inputs, and on the other inputs it
returns the same four coordinates. `RistrettoPoint::compress` returns the bytes of the
reference `encode`, but only for points whose limbs are below `2^53`. A limb is one of the
five 64-bit words that hold a field element. A decoded point meets this bound. For scalar
multiplication, only the reference side is proved. The theorems use only the three standard
axioms of Lean. The [fork track](../fork/README.md) proves decoding, encoding and scalar
multiplication of curve25519-dalek 5.0.0 against the same reference.

The [appendix](appendix.md) has the sources, the translation, all statements, the proof
files, the checks and the steps to reproduce.

## What is proved

| Real (curve25519-dalek 4.2.0 copy) | Reference | Theorem | Premise |
|---|---|---|---|
| `CompressedRistretto::decompress` | `decode` | `RistrettoSim.decompress_refines` | none |
| `RistrettoPoint::compress` | `encode` | `RistrettoSim.compress_refines` | limbs below `2^53` |
| `decompress`, then `compress` | `decode`, then `encode` | `RistrettoSim.decompress_compress_refines` | none |
| `FieldElement51::sqrt_ratio_i` | `sqrt_ratio_m1` | `RistrettoSim.sqrt_ratio_i_refines` | limbs below `2^54` |
| none | `point_mul` of the edwards25519 spec | `RistrettoSim.point_mul_spec` | the input represents a curve point |

The main theorem (`lean/Sim/Decode.lean`):

```lean
theorem decompress_refines (b : Array U8 32#usize) :
    ristretto.CompressedRistretto.decompress b ⦃ r =>
      ∃ q, ristretto_ref.decode b = ok q ∧ DecRel q r ⦄
```

`⦃ ⦄` is the Aeneas total-correctness triple. `DecRel` relates the results: both programs
reject the input, or both return a point with equal coordinates. The coordinates are equal
as elements of the field, which is stronger than equality in the Ristretto group.
`point_mul_spec` states that the reference computes `n • P`, where `n` is the
representative of `s` below `l`, in the group of edwards25519. [Appendix section
4](appendix.md#4-statements) gives all statements.

## How the proof goes

The proof goes call by call. Every layer is proved, except the real side of scalar
multiplication.

| Layer | Reference | Real | Lean | Status |
|---|---|---|---|---|
| Decoding | `decode` | `decompress`, `step_1`, `step_2` | `Sim/Decode.lean` | proved |
| Encoding | `encode` | `compress` | `Sim/Encode.lean` | proved |
| Square root of a ratio | `sqrt_ratio_m1` | `sqrt_ratio_i` | `Sim/SqrtRatio.lean` | proved |
| Range test `≥ p` | `geq_p` | `from_bytes`, `to_bytes` | `Sim/GeqP.lean`, `Sim/Bytes.lean` | proved |
| Constant-time tests | `eq`, `is_negative` | `ct_eq`, `is_negative`, `conditional_assign` | `Sim/Choice.lean` | proved |
| Constants | `D`, `SQRT_M1`, `INVSQRT_A_MINUS_D` | `EDWARDS_D`, `SQRT_M1`, `INVSQRT_A_MINUS_D` | `Sim/Consts.lean` | proved |
| Field operations | `ZMod p` | `FieldElement51` | `Sim/Field.lean`, `shared/dalek` | proved |
| Scalar multiplication | `point_mul` | `Mul<&Scalar>` | `Sim/ScalarMul.lean` | reference side only |

A relation `toZ` maps the five 64-bit limbs of a dalek field element to `ZMod (2^255 - 19)`.
A limb bound travels with it. Four kinds of argument close the layers:

1. Lockstep. Both programs do the same field operations in the same order. A spec gives each
   real operation under `toZ`, and ring identities close the gaps.
2. Range test. dalek compares `to_bytes` of the decoded value with the input. The reference
   runs the loop `geq_p`. Both reject exactly the inputs `≥ p`.
3. `Choice` against `bool`. The `subtle` tests return a `Choice`, and the reference returns
   a `bool`. Each `Choice` lemma gives the condition for the value 1.
4. Group law. The reference `point_add` matches the affine addition of edwards25519, and
   an induction over the bits proves `point_mul`.

[Appendix section 6](appendix.md#6-proof-structure) lists the proof files.

## What the theorems trust

The axioms are `propext`, `Classical.choice` and `Quot.sound`. The real side has no axioms.
The decoding and encoding proofs do not use the group law of Edwards curves. The theorems
rest on these points, which `#print axioms` does not show:

1. The reference is a port of the hacspec spec to plain Rust, because Aeneas does not
   accept hacspec. Rust tests compare the port with the unchanged spec. They also run the
   RFC 9496 vectors: the 16 encodings of A.1, the 29 invalid encodings of A.2 and the 6
   vectors of A.4.
2. The Lean models of the field and of the scalars mod `l` are written by hand.
3. 7 hand-written Lean definitions model `subtle` on the real side, with the hand-written
   type `subtle.Choice`.
4. The real code is the dalek copy of track B: curve25519-dalek 4.2.0 as
   `curve25519-dalek-lean-verify` changed it to make it extractable.

[Appendix section 5](appendix.md#5-trusted-base) gives the details and the axiom checks.

## What is not covered

1. The real side of scalar multiplication. The fork track covers it for 5.0.0.
2. A proof that `encode (decode b) = b` for an accepted `b`. Only tests check it.
3. The other group operations, `from_uniform_bytes`, constant time and the erasure of
   secrets.

[Appendix section 2](appendix.md#2-scope-and-gaps) explains the choice of the reference for
scalar multiplication and the gaps.

## Relation to libsignal

libsignal uses curve25519-dalek 5.0.0 for Ristretto in `zkgroup`, `zkcredential`, `poksho`,
`usernames` and `svrb`. The track proves the 4.2.0 copy. A script, `compare-dalek5.py`,
compares the 29 functions and constants on the proved path with 5.0.0. 23 are identical,
and six differ through reviewed edits. This is a source comparison, not a proof. It covers
builds with 64-bit limbs, not the `fiat` backend or 32-bit limbs. No theorem shows that the
points that libsignal passes to `compress` meet the limb premise.
[Appendix section 1](appendix.md#1-sources-and-libsignal) has the full comparison.

## Lessons from this track

1. The hacspec reference is modelled on dalek and follows a draft of RFC 9496. So it is not
   independent of the real code, and a shared error in the two programs is not found.
2. Where the two programs do the same field operations, the proof is mechanical. Even the
   point coordinates are equal, not only the group elements.
3. The two references for scalar multiplication differ. The Ristretto `mul` returns the
   invalid point `(0, 0, 0, 0)` for some inputs. So the track uses the complete edwards25519
   addition instead.
4. The reference reads a scalar mod `l`, and dalek reads the integer of its bytes. A
   real-side theorem must state this premise.
5. A proof that does not need the group law avoids the `sorry` in the group law of
   `curve25519-dalek-lean-verify`.

[Appendix section 5](appendix.md#5-trusted-base) and
[section 2](appendix.md#2-scope-and-gaps) give the facts behind these lessons.
