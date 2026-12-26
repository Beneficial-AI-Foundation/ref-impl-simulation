# Reference-to-real simulation through Aeneas

A cryptographic RFC often comes with a small reference implementation that reads like the
specification. The code that ships is different: optimized, unrolled, with other data
representations. This repository takes an RFC, a small Rust reference and a real Rust
implementation. Aeneas, through its front end Charon, translates both Rust programs to
Lean. Can Lean then prove that the real implementation computes what the reference
computes? Yes, for the parts we tried. Five tracks end in Lean theorems with no `sorry`.
Tracks B, D and the fork track prove full refinement for some public functions of
curve25519-dalek and x25519-dalek. Track C proves single-shot HPKE seal and open of
hpke-rs in base mode, for DHKEM(X25519, HKDF-SHA256), HKDF-SHA256 and three AEADs, for keys
of every length. It also proves runs of context seal and open calls at every sequence
number, up to the counter limit, and secret export. The proofs take premises on the crypto
provider, and no theorem discharges them for a real provider. It does not cover the other modes
([limitations](tracks/hpke/README.md#limitations)). Track A proves one unit. The fork track
reuses
[`curve25519-dalek-fork`](https://github.com/Beneficial-AI-Foundation/curve25519-dalek-fork).
That project proves the Aeneas translation of curve25519-dalek 5.0.0 against Lean
definitions written by hand. libsignal uses this version.

## Target theorem

The target theorem relates a real function `real.f` and a reference function `ref.f`
through a relation `R_in` on inputs and `R_out` on outputs:

```lean
theorem real_refines_ref (x : RealIn) (y : RefIn) (h : R_in x y) :
    real.f x ⦃ r => ∃ s, ref.f y = .ok s ∧ R_out r s ⦄
```

`⦃ ⦄` is the total-correctness triple of the Aeneas library. If the statement holds, the
real function returns `ok r`, with no panic, no arithmetic overflow and no divergence.
The reference then also returns `ok s`, and `R_out r s` holds.

An API pair is one public function of the real code and its counterpart in the reference.
Full refinement is this theorem for an API pair, on all inputs or on a stated input
domain. A unit is a small part below an API pair. A unit theorem tests the method at a low
cost.

## Results

| Track | RFC | Proved | Main trusted items |
|---|---|---|---|
| [A](tracks/chacha20poly1305/README.md) | RFC 8439 (ChaCha20) | unit: the block core of libcrux | two premises on the buffer and the state, no models, no extra axioms |
| [B](tracks/x25519/README.md) | RFC 7748 (X25519) | full refinement: x25519-dalek 2.0.1 `x25519`, the three `diffie_hellman` methods, and `was_contributory` after `diffie_hellman` | a plain-Rust port of the reference, a field model, 10 `subtle` and `zeroize` models, a dalek copy edited for extraction |
| [C](tracks/hpke/README.md) | RFC 9180 (HPKE) | full refinement of base mode: hpke-rs `e1a4b12d` `Hpke::seal` and `Hpke::open`, with the key schedule, the KEM and the setup as layers, context seal and open at every sequence number, and secret export | premises on the crypto provider, an HKDF model, an X25519 model, an AEAD model, a library shim, 11 hand-written models, 2 extra axioms |
| [D](tracks/ristretto/README.md) | RFC 9496 (ristretto255) | full refinement: curve25519-dalek 4.2.0 `decompress` on all inputs, `compress` on points whose limbs are below `2^53` | a plain-Rust port of the reference, a field model, 7 `subtle` models, the dalek copy of track B |
| [fork](tracks/fork/README.md) | RFC 7748, RFC 9496 | the B and D references against curve25519-dalek 5.0.0 and x25519-dalek 3.0.0, the versions in libsignal, through the proofs of curve25519-dalek-fork | the fork's definitions, its translation patches and its 3 axioms on `core`, `subtle` and `zeroize`, plus the ports and models of tracks B and D |

Each track README gives the main theorems, the full list of what they trust, what the
track does not cover and the lessons of the track. Next to it, `appendix.md` has the
sources, the translation edits, all statements, the proof structure, the checks and the
steps to reproduce. [docs/method.md](docs/method.md) has the per-track numbers in one
place.

## Findings

1. Real code goes through Aeneas with few edits. Old references in hacspec, a Rust dialect
   for specifications, do not. The HACL ChaCha20 code of track A needs 0 edited lines, and
   the real code of track C needs 4, in two files. Track B uses a copy of dalek that
   `curve25519-dalek-lean-verify` changed in 361 lines to make it extractable. Each
   reference needs a rewrite. Track A uses a port in hax style, a Rust subset with plain
   arrays, tracks B and D a port to plain Rust, and track C a library shim. These rewrites
   are trusted.
2. Where the control flows match, the proof is mechanical. In track A, the two sides match
   call for call, and one lockstep rule handles 16 of the 18 calls. The last call of each
   function closes directly. Where the flows differ, the proof needs a hand-written lemma
   or invariant. The track B ladder needed a scaling argument, because the two states
   agree only up to a projective factor. The case `u = 0` needs its own proof.
3. The method finds real differences between implementations. hpke-rs uses a different
   HKDF salt from RFC 9180 (C). dalek computes one ladder value with a different formula
   from RFC 7748 (B). A lemma shows that a difference is harmless, or a premise excludes
   it.
4. Opaque primitives turn into premises. In track C, HMAC, X25519 and the AEAD are opaque, and the
   RustCrypto provider does not extract. Its behavior stays an assumption in the theorem.
5. No reference is checked against its RFC by proof. Tracks B, C and D run the RFC test
   vectors. The track D reference is modelled on dalek, so a shared error of the two
   programs is not found.
6. The proofs are manual and tied to the Aeneas version they were written for. Tracks A to D
   use one version, and the fork track uses another. No generic lockstep tactic exists
   yet. Proofs from another Aeneas version need a port, as track B shows.
7. Some proved code ships in libsignal, but at later versions. A source comparison, not a
   proof, links tracks B and D to them. The fork track proves
   curve25519-dalek 5.0.0 and x25519-dalek 3.0.0. It covers four builds with the serial
   backend, after translation patches that only review links to the published crates.

## How we work

Aeneas translates safe Rust. Charon reads the MIR of each Rust program, and Aeneas writes
pure Lean functions in a `Result` monad. Both translations of a track go into one Lake
project. Each track defines its own relation between the data representations, for example
five 64-bit limbs mapped to `ZMod (2^255 - 19)`. The proofs match steps in three ways.
Track A steps both sides in lockstep, one call at a time. Tracks B and D step in lockstep
at the level of field operations where the flows match. Where they do not, the proofs use
hand-written invariants and closed forms of the reference. Track C proves each side alone
against a pure Lean form of the reference, and the relational theorem follows. The fork track steps neither program: it proves each
reference equal to the fork's model. Each track lists its trusted base: premises, trusted
definitions, axioms and tools.

[docs/method.md](docs/method.md) has the full method and the trust accounting. It also has
the rules for the proofs (no `sorry`, no `maxHeartbeats` bumps), the repository layout and
the steps to reproduce.

## License

The code and documentation of this repository are under the MIT license (`LICENSE`). The
third-party work copies keep their own licenses, which `NOTICE.md` lists.
