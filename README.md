# Reference-to-real simulation through Aeneas

This repository tests one question. Take an RFC, a small Rust reference implementation of
it and a real Rust implementation. Aeneas translates both Rust programs to Lean. Can Lean
then prove that the real implementation computes what the reference computes? Four
studies, one per RFC, answer this. Each study ends in a Lean theorem with no `sorry`.
This README gives the problem, the method and the general findings. Each track README
gives the sources, the exact theorems and the results of its study.

## 1. Problem

A cryptographic RFC often comes with a reference implementation that reads like the
specification. It is small and direct, and it often does not focus on optimizations. The
implementations that ship are different code: optimized, unrolled, with other data
representations. A proof that the real code computes the same as the reference transfers
trust from the readable code to the shipped code.

Aeneas translates safe Rust into pure Lean functions in a `Result` monad, through Charon,
which reads the Rust compiler's MIR. If both programs go through Aeneas, the question
becomes a question about two Lean functions. This project asks three things:

1. Do both kinds of code go through Charon and Aeneas, and with how many edits?
2. Can Lean prove a refinement theorem between the two translations?
3. How much of that proof is generic, so that a tactic can produce it?

The target theorem relates a real function `real.f` and a reference function `ref.f`
through a relation `R_in` on inputs and `R_out` on outputs:

```lean
theorem real_refines_ref (x : RealIn) (y : RefIn) (h : R_in x y) :
    real.f x ⦃ r => ∃ s, ref.f y = .ok s ∧ R_out r s ⦄
```

`⦃ ⦄` is the total-correctness triple of the Aeneas library. If the statement holds, the
real function returns `ok r`, with no panic, no arithmetic overflow and no divergence.
The reference then also returns `ok s`, and `R_out r s` holds. Both
programs are deterministic, so the theorem states that the results agree on every input
that satisfies the premises.

## 2. The four studies

| Track | RFC | Proved |
|---|---|---|
| [A](tracks/chacha20poly1305/README.md) | RFC 8439 (ChaCha20) | unit: the block core |
| [B](tracks/x25519/README.md) | RFC 7748 (X25519) | full refinement: `x25519` and `StaticSecret::diffie_hellman` |
| [C](tracks/hpke/README.md) | RFC 9180 (HPKE) | unit: the key schedule, base mode, HKDF-SHA256 |
| [D](tracks/ristretto/README.md) | RFC 9496 (ristretto255) | full refinement: `decompress` and `compress` |

An API pair is one public function of the real implementation and one public function of
the reference. Full refinement, in this repository, is a theorem that relates the two
functions of an API pair on all inputs. Full refinement for one pair says nothing about the other public functions of
either program. The end goal is full refinement for every public function of the real
implementation that has a counterpart in the reference.

A unit is a small part below one API pair. It tests the method at a low cost. A full
theorem needs the unit theorem and one more result for each layer between the unit and
the API.

Each track README is self-contained and has the same sections:

1. The sources at their commits, the call path from the unit to the API, and the status
   of each layer.
2. The translation, with every source edit and every hand-written Lean definition.
3. The exact statement of each main theorem.
4. The assumptions: premises, trusted definitions and axioms.
5. The proof structure.
6. The checks.
7. The strengths and weaknesses of the track.
8. The steps to reproduce the track.

## 3. Method

Translation. Charon reads the MIR of each Rust program and writes LLBC. Aeneas reads LLBC
and writes Lean. Both programs of a track go into one Lake project, in separate
namespaces. All tracks use one tool version: Aeneas `nightly-2026.10.12-d119a47`, Charon
`0.1.281`, Rust `nightly-2026-09-17` and Lean `v4.31.0`. Each track records every source
edit and every hand-written Lean definition.

Relation. Each track defines its own relation between the two data representations. For
example, the curve tracks map five 64-bit limbs to an element of `ZMod (2^255 - 19)` and
also bound the limbs.

Proof. The proofs use the Aeneas `step` tactics. A matching point is a call, a field
operation or a shared primitive that both programs reach. The tracks relate the two sides
at these points in three ways:

1. Track A has a lockstep rule, `lockstep_bind`. It takes one step on each side and
   relates the results.
2. In the X25519 ladder step and the ristretto255 encoding, the proof steps through the
   real side one operation at a time. Each step uses a contract stated over the relation.
   One lemma computes the reference in closed form, and ring identities match the results.
3. Track C steps through each side separately. The two sides meet only at the calls of
   the shared HKDF functions.

Where the flows differ, the proof needs a hand-written lemma or invariant.

Trust accounting. Each track states its trusted base in four parts:

1. Premises. They appear in the theorem statement.
2. Trusted definitions. These are hand-written Lean models of functions that Aeneas leaves
   opaque, and Rust shims or ports. `#print axioms` does not show them.
3. Axioms. `#print axioms` lists them for every main theorem. Each track names every axiom
   outside `propext`, `Classical.choice` and `Quot.sound`.
4. Tools. rustc's MIR, Charon, Aeneas, the Aeneas Lean library and the Lean kernel.

Rules for the proofs. No `sorry`. No hand-written proof changes `maxHeartbeats`, so every
proof fits the default limit of 200,000 heartbeats. A proof that does not fit is split
into lemmas. The files that Aeneas generates set 1,000,000 for their own definitions.

## 4. Strengths

1. Real code goes through Aeneas with few or no edits.
2. The theorems are total-correctness statements about the translation of the real code.
   Both programs succeed on the premise domain, with no panic or overflow, and the
   results agree.
3. Where the control flows line up, the proof is mechanical. One rule per matching step
   closes most of the proof.
4. The trusted base is explicit. Premises are in the statements, the axioms are listed and
   explained, and no proof raises the heartbeat limit.
5. The method finds real differences between the implementations, for example a
   different constant or a different formula for the same value.
6. Some of the proved code ships in libsignal. libsignal uses later versions of the
   libraries. A source comparison, not a proof, relates the proved code to those versions.

Section 7 of each track README gives the strengths of that track.

## 5. Weaknesses and limits

1. Old hacspec specifications do not go through Aeneas. The reference needs a rewrite, a
   port to plain Rust or a library shim. The ports and the shims are trusted.
2. No reference is checked against its RFC by proof. At most, the tracks run RFC test
   vectors. If the reference is modelled on the real code, a shared error of the two
   programs is not found.
3. Full refinement covers only some API pairs. A unit theorem covers one small part of
   the code. Loops whose shapes differ between the two sides need hand-written
   invariants.
4. Opaque primitives limit what a theorem says. Their behavior enters as premises, and
   the premises stay assumptions.
5. The proofs are manual. No generic lockstep tactic exists yet. Section 5 of each track
   README measures where one applies.
6. The proofs depend on one Aeneas version. Proofs from another Aeneas version need a
   port.

Section 7 of each track README gives the weaknesses of that track and lists what its
theorems do not cover.

## 6. Repository layout

| Path | Content |
|---|---|
| `tracks/<track>/README.md` | the full description of the track |
| `tracks/<track>/lean/` | the Lake project: generated code, hand-written models, proofs in `Sim/` |
| `shared/dalek/` | the curve25519-dalek extraction and Lean library that tracks B and D import, with the field specs in `lean/Curve25519Dalek/Specs/` ([README](shared/dalek/README.md)) |
| `tracks/<track>/` other directories | work copies of the Rust sources and extraction scripts |
| `scripts/fetch-upstreams.sh` | clones the upstream repositories at the recorded commits and prepares the Lean projects |
| `scripts/check-short-names.py` | the name-binding scan that section 6 of each track README runs |
| `NOTICE.md` | the third-party code in this repository and its licenses |

## 7. Reproduce

1. Unpack the Aeneas release `nightly-2026.10.12-d119a47` into `.aeneas/` at the
   repository root. It contains `aeneas`, `charon`, `charon-driver` and
   `backends/lean`. Install the Rust toolchain named in `.aeneas/rust-toolchain`.
2. Run `scripts/fetch-upstreams.sh` from the repository root.
3. In each `tracks/<track>/lean/`, run `lake build`. The first build fetches Mathlib and
   the other Lean packages.
4. Follow section 8 of each track README for the extraction and the axiom checks.

## 8. License

The code and documentation of this repository are under the MIT license (`LICENSE`). The
third-party work copies keep their own licenses, which `NOTICE.md` lists.
