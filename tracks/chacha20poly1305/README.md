# Track A: ChaCha20 block core (RFC 8439)

Track A proves that the ChaCha20 block core of libcrux HACL computes the same 16 words as
the hax-style reference of RFC 8439. HACL is the Rust code in libcrux that is generated from
HACL*, a verified cryptographic library. The reference is written in the Rust subset of hax,
a tool that translates Rust to proof languages. The block core is the function that runs the
20 rounds on a 16-word state and adds the input state back. For every input state and
counter, HACL's `chacha20_core` returns without panic, overflow or divergence, and the
reference `chacha20_core` returns the same words. The theorems use only the three standard
axioms of Lean. They cover one unit, a small part below an API pair (a real API function and
its reference), and not full encryption of a message.

The [appendix](appendix.md) has the sources, the translation, all statements, the proof
structure, the checks and the steps to reproduce.

## What is proved

| Real (libcrux HACL `chacha20`) | Reference (hax `chacha20`) | Theorem |
|---|---|---|
| `quarter_round` | `chacha20_quarter_round` | `quarter_round_refines` |
| `double_round` | `chacha20_double_round` | `double_round_refines` |
| `rounds` | `chacha20_rounds` | `rounds_refines` |
| `chacha20_core` | `chacha20_core` | `core_refines` |
| `chacha20_core` at its call site in `chacha20_encrypt_block` | `chacha20_core` | `core_refines_encrypt_block` |

The main theorem (`lean/Sim/Core.lean`):

```lean
theorem core_refines (k ctx : Slice Std.U32) (st0 : Std.Array Std.U32 16#usize)
    (ctr : Std.U32) (hk : k.length = 16) (hc : ctx.val = st0.val) :
    Real.hacl.chacha20.chacha20_core k ctx ctr
      ⦃ r => ∃ s, Ref.chacha20_core ctr st0 = .ok s ∧ r.val = s.val ⦄
```

`⦃ ⦄` is the Aeneas total-correctness triple. The relation on inputs and outputs is
equality of the lists of 32-bit words. The premises say that the output buffer `k` has 16
words and that the real state `ctx` holds the reference state. At the call site in
`chacha20_encrypt_block`, only the premise on `ctx` remains.
[Appendix section 4](appendix.md#4-statements) gives all statements and premises.

## How the proof goes

The table follows the call path of full encryption down to the unit.

| Layer | Reference (`lean/Ref`) | Real (`lean/Real`) | Status |
|---|---|---|---|
| Encryption | `chacha20` | `chacha20_encrypt` | extracted, no theorem |
| Key setup | `chacha20_init` | `chacha20_init` | extracted, no theorem |
| Message loop | `chacha20_update` | `chacha20_update` | extracted, no theorem |
| Block encryption | `chacha20_encrypt_block`, `chacha20_encrypt_last` | `chacha20_encrypt_block`, `chacha20_encrypt_last` | extracted, no theorem |
| Block core (the unit) | `chacha20_core` | `chacha20_core` | proved |
| Rounds | `chacha20_rounds`, `chacha20_double_round`, `chacha20_quarter_round` | `rounds`, `double_round`, `quarter_round` | proved |
| Poly1305 | none | `poly1305_init`, `poly1305_finish` and helpers (`lean/RealAead`) | real only |
| AEAD | none | `aead_chacha20poly1305::encrypt`, `decrypt` (`lean/RealAead`) | real only |

Three kinds of argument close the proved layers:

1. Lockstep, which means that the two sides match call for call. The double round is 8
   quarter-round calls on both sides, and the rounds are 10 double-round calls. One
   generic rule, `lockstep_bind`, and two macros handle 16 of the 18 calls. The last call
   of the double round and of the rounds closes directly by the theorem for that call.
2. Local glue in the quarter round. HACL reads three words and then writes twice. The
   reference writes a word and then reads a word again. The two orders agree only if the
   word it writes is not the word it reads, so the theorem has two premises on the four
   state indices. One bit-vector lemma relates the two forms of rotation.
3. Loops against unrolled code. The reference loops, and HACL unrolls. Each loop needs a
   hand-written lemma or invariant. In the core, HACL adds the counter to word 12 twice
   and the reference once, so word 12 needs associativity and commutativity of
   `wrapping_add`.

[Appendix section 6](appendix.md#6-proof-structure) explains each step and the proof files.

## What the theorems trust

No axioms beyond `propext`, `Classical.choice` and `Quot.sound`, and no `native_decide` or
`bv_decide`. Both sides are extracted, and no primitive is opaque. No hand-written
definition is trusted. The proof defines `coreTail` by hand, and `rfl` shows that it
equals the extracted code. They rest on these points, which `#print axioms` does not show:

1. The reference is the hax-style port of the hacspec spec, because the old hacspec spec
   fails in Aeneas. One `sed` command edits 33 lines of it. Nothing checks that the edit
   keeps its meaning.
2. The hax spec is a correct reading of RFC 8439. This project does not check it.

The HACL ChaCha20 source is unchanged. [Appendix section 3](appendix.md#3-translation) lists
every edit, and [section 5](appendix.md#5-trusted-base) the premises and axiom checks.

## What is not covered

The theorems cover the block core only. Full refinement is a theorem that relates the
real `chacha20_encrypt` to the reference `chacha20` on every key, nonce, counter and
message. It needs four more results:

1. Key setup: the two `chacha20_init` functions build the same 16-word state.
2. Block encryption: both sides XOR the key stream with a 64-byte block and serialize it
   in little-endian order.
3. The message loop, with a premise on the `u32` message length of the real loop.
4. Composition of all layers.

Poly1305 and the AEAD are extracted on the real side only, because no reference for them
goes through Aeneas. A theorem for them needs a reference, for example one written by
hand. It also needs a relation between HACL's 26-bit limbs and the integers mod `2^130 - 5`.
[Appendix section 2](appendix.md#2-the-unit-in-full-refinement) gives the details.

## Relation to libsignal

libsignal does not use libcrux HACL ChaCha20-Poly1305. On 2026-10-30, it used RustCrypto
`chacha20poly1305`, only for the Noise channel to Signal's enclave services. This track
tests the method on code that Signal does not ship.
[Appendix section 1](appendix.md#1-sources-and-libsignal) has the sources.

## Lessons from this track

1. If both sides are extracted and the real code needs no edit, the trusted base is small.
   It is the smallest of all tracks, and the relation is total.
2. Where the call structure matches, one generic rule and two macros close the proof.
3. Loops against unrolled code need a hand-written lemma per loop. Inside the quarter
   round, the proof needs an aliasing premise and glue for each line.
4. A reference must go through Aeneas. The old hacspec spec fails, and Poly1305 has no
   reference that Aeneas accepts. This blocks the AEAD theorem.
