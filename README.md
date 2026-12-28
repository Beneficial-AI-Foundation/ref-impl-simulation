# Reference-to-real simulation through Aeneas

A cryptographic RFC often comes with a small reference implementation that reads like the
specification. The code that ships is different. It is optimized and uses other data
representations.

This repository tests a question: can we use Lean to prove that the shipped code computes what the
reference computes? Aeneas, through its front end Charon, translates both Rust programs to Lean.
Lean proofs then relate the two translations.

For the parts we tried, the answer is yes. Five tracks end in Lean theorems with no
`sorry`. The [results](#results) give the scope of each track. The
[docs site](https://beneficial-ai-foundation.github.io/ref-impl-simulation/) shows the RFC
text, both programs and the Lean theorems side by side for tracks B and C.

## Target theorem

The target theorem relates a real function `real.f` and a reference function `ref.f`
through a relation `R_in` on inputs and `R_out` on outputs:

```lean
theorem real_refines_ref (x : RealIn) (y : RefIn) (h : R_in x y) :
    real.f x ⦃ r => ∃ s, ref.f y = .ok s ∧ R_out r s ⦄
```

`⦃ ⦄` is the total-correctness triple of the Aeneas library. If the theorem holds, the real
function returns `ok r` with no panic, no overflow and no divergence. The reference returns
`ok s`, and `R_out r s` holds.

An API pair is a public function of the real code and its counterpart in the reference.
Full refinement is the theorem for an API pair, on all inputs or on a stated input domain.
A unit is a small part below an API pair.

## Results

| Track | RFC | Proved | Main trusted items |
|---|---|---|---|
| [A](tracks/chacha20poly1305/README.md) | RFC 8439 (ChaCha20) | unit: the block core of libcrux | two premises on the buffer and the state |
| [B](tracks/x25519/README.md) | RFC 7748 (X25519) | full refinement: x25519-dalek 2.0.1 `x25519`, the three `diffie_hellman` methods, and `was_contributory` after `diffie_hellman` | a plain-Rust port of the reference, a field model, 10 `subtle` and `zeroize` models, a dalek copy edited for extraction |
| [C](tracks/hpke/README.md) | RFC 9180 (HPKE) | full refinement in base mode, for DHKEM(X25519, HKDF-SHA256), HKDF-SHA256 and three AEADs: hpke-rs `e1a4b12d` single-shot `seal` and `open`, context `seal` and `open` at every sequence number, and secret export | premises on the crypto provider, HKDF, X25519 and AEAD models with opaque HMAC, X25519 and AEAD, a library shim, 11 hand-written models, 2 extra axioms |
| [D](tracks/ristretto/README.md) | RFC 9496 (ristretto255) | full refinement: curve25519-dalek 4.2.0 `decompress` on all inputs, `compress` on points whose limbs are below `2^53` | a plain-Rust port of the reference, a field model, 7 `subtle` models, the dalek copy of track B |
| [fork](tracks/fork/README.md) | RFC 7748, RFC 9496 | the B and D references against curve25519-dalek 5.0.0 and x25519-dalek 3.0.0, the versions in libsignal | the definitions, translation patches and 3 axioms of curve25519-dalek-fork, the ports and models of tracks B and D |

The fork track reuses
[`curve25519-dalek-fork`](https://github.com/Beneficial-AI-Foundation/curve25519-dalek-fork).
That project proves the Aeneas translation of curve25519-dalek 5.0.0 against Lean
definitions written by hand.

Each track README gives the main theorems, what they trust, what they do not cover and the
lessons of the track. The `appendix.md` next to it has the sources, the edits, all
statements, the proof structure, the checks and the steps to reproduce.

## Findings

1. Real code goes through Aeneas with few edits. The HACL ChaCha20 code of track A needs 0
   edited lines, and hpke-rs needs 4. Track B uses a dalek copy that
   `curve25519-dalek-lean-verify` changed in 361 lines to make it extractable.
2. Each reference needs a rewrite, and the rewrite is trusted. Old references in hacspec, a
   Rust dialect for specifications, do not go through Aeneas. Track A uses a port in hax
   style, tracks B and D a port to plain Rust, and track C a library shim.
3. Where the control flows match, the proof is mechanical. In track A, one lockstep rule
   handles 16 of the 18 calls. Where the flows differ, the proof needs a hand-written lemma
   or invariant. The track B ladder needs a scaling argument, because the two states agree
   only up to a projective factor.
4. The method finds real differences. hpke-rs uses a different HKDF salt from RFC 9180.
   dalek computes one ladder value with a different formula from RFC 7748. A lemma shows
   that each difference is harmless, or a premise excludes it.
5. Opaque primitives turn into premises. In track C, HMAC, X25519 and the AEAD are opaque,
   and the RustCrypto provider does not extract. No theorem proves the provider premises for
   a real provider.
6. No reference is checked against its RFC by proof. Tracks B, C and D run the RFC test
   vectors. The track D reference is modelled on dalek, so a shared error of the two
   programs is not found.
7. The proofs are manual and tied to one Aeneas version. Track A uses one version, tracks B
   to D a second and the fork track a third. A new version needs a port of the proofs. No
   generic lockstep tactic exists yet.
8. Some proved code ships in libsignal. For tracks B, C and D, a source comparison, not a
   proof, links the proved versions to the ones in libsignal. The fork track proves the
   versions that libsignal uses, for four builds with the serial backend.

## How we work

Charon reads the MIR of each Rust program, and Aeneas writes pure Lean functions in a
`Result` monad. Both translations of a track go into one Lake project. Each track defines a
relation between the data representations, for example five 64-bit limbs mapped to
`ZMod (2^255 - 19)`.

The proofs match the two programs in different ways. Track A steps both sides in lockstep.
Tracks B and D step the real side one field operation at a time and compute the reference
in closed form. Track C proves each side alone against a pure Lean form of the reference.
The fork track proves each reference equal to the model of curve25519-dalek-fork.

[docs/method.md](docs/method.md) has the full method, the trust accounting, the rules for
the proofs, the per-track numbers, the repository layout and the steps to reproduce.

## License

The code and documentation of this repository are under the MIT license (`LICENSE`). The
third-party work copies keep their own licenses, which `NOTICE.md` lists.
