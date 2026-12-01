import VersoManual
import RefImplSite.Card
import Sim.X25519
import Sim.Contributory
import Sim.Discharge

/-! Chapter: full refinement of X25519. This chapter is the canonical text of the post
`blog/x25519-full-refinement.md`. -/

open Verso.Genre Manual
open Verso.Genre.Manual.InlineLean
open RefImplSite

set_option doc.verso true
set_option linter.hashCommand false
set_option verso.docstring.allowMissing true

#doc (Manual) "Full refinement of X25519" =>
%%%
tag := "x25519"
file := "x25519"
htmlSplit := .never
%%%

:::box "site-lead"
*In short.* We proved in Lean that x25519-dalek 2.0.1 gives the same 32 bytes as the
reference for any scalar and any u-coordinate. This holds for
{name x25519_dalek.x25519.x25519}`x25519` and for `diffie_hellman` on `EphemeralSecret`,
`ReusableSecret` and `StaticSecret`. libsignal uses the last one. When
`was_contributory` runs after `diffie_hellman`, it returns the negation of the all-zero
check that our port adds to the reference. The proofs need no premises,
and no axioms beyond the usual three of Lean.

The proofs trust some things. The reference is our port of the hacspec code to plain
Rust, and its field arithmetic is a Lean model in `ZMod p`. Ten small Lean definitions
stand in for the crates `subtle` and `zeroize`. The dalek code is a copy of version 4.2.0, with edits
so that Aeneas can translate it. No proof shows that the reference itself is right about
RFC 7748. Review and the RFC test vectors support it.
:::

This chapter applies the method of the [first page](index.html) to X25519
([RFC 7748](https://www.rfc-editor.org/rfc/rfc7748)). The reference $`S` is the
hacspec specification of RFC 7748. The implementation $`I` is x25519-dalek on
curve25519-dalek. For every 32-byte scalar and u-coordinate, x25519-dalek's `x25519`
returns the same 32 bytes as the reference, with no panic, no overflow and no divergence.
The same holds for `diffie_hellman` on the three secret types. One of them,
`StaticSecret::diffie_hellman`, is the call of libsignal's X25519 agreement.

This chapter describes track B of the repository, which proves x25519-dalek 2.0.1. A second
track, the fork track, proves x25519-dalek 3.0.0, the version in libsignal, by another
route ({ref "x25519-trust"}[section 6]).

# 1. The two programs
%%%
tag := "x25519-programs"
number := false
%%%

The reference is {name x25519_ref.x25519_scalarmult}`x25519_scalarmult` from the
old hacspec specification of curve25519. Aeneas cannot read the hacspec library, so the
study uses a port to plain Rust. Against the 110-line specification, the port has 229
changed lines: 166 for the port itself, and 63 for an all-zero check and new RFC tests. It
adds a 32-line field module. It keeps the order of the field operations. The port also adds
a 9-line function {name x25519_ref.x25519_is_all_zero}`x25519_is_all_zero`, which
the specification does not have ({ref "x25519-not-covered"}[section 7]). We wrote the
Lean field module by hand: a field element is an element of `ZMod (2^255 - 19)`. Addition,
subtraction, multiplication and squaring are the ring operations. Inversion is the `ZMod`
inverse, and two functions decode and encode bytes.

The implementation is x25519-dalek 2.0.1, unchanged, on the copy of curve25519-dalek 4.2.0
in `curve25519-dalek-lean-verify`. That copy differs from upstream by 361 lines that make
the code extractable, for example `for` loops that become `while` loops. The build uses the
serial u64 field backend. A field element is five 64-bit limbs in radix $`2^{51}`.

# 2. The theorems
%%%
tag := "x25519-theorems"
number := false
%%%

{docstring X25519Sim.x25519_refines}

{docstring X25519Sim.static_diffie_hellman_as_bytes_refines}

In the notation of the method post, $`R_{in}` is equality of the inputs and $`R_{out}` is
equality of the output bytes. Neither theorem has a premise. Theorems of the same form
cover `diffie_hellman` on `EphemeralSecret` and `ReusableSecret`, `x25519` on the base
point, and the six accessors `to_bytes` and `as_bytes`. Three more theorems cover
`was_contributory` after each `diffie_hellman` ({ref "x25519-not-covered"}[section 7]).
{ref "rfc7748"}[The next chapter] lists them next to the parts of the RFC.

libsignal computes an X25519 agreement as
`secret.diffie_hellman(&PublicKey::from(u)).as_bytes()`. The second theorem covers this
call for x25519-dalek 2.0.1, from the arguments of `diffie_hellman` on. The two
`From<[u8; 32]>` conversions are not in the extraction. Charon cannot start from them, and
a start from the whole module adds 28 opaque functions as axioms. Review of the Rust source
shows that they are the identity on the bytes. This step rests on review, not on a proof.

# 3. The call path
%%%
tag := "x25519-call-path"
number := false
%%%

![The call path](figures/x25519-fig1-callpath.svg)

_Figure 1. The layers of the proof. Each row is one layer. The top three rows are API
pairs._

The proof follows the call path of the two programs (Figure 1). Most layers are short:

1. Clamping. dalek's {name curve25519_dalek.scalar.clamp_integer}`clamp_integer`
   and the reference {name x25519_ref.mask_scalar}`mask_scalar` have the same
   code. Their Lean translations are equal by `rfl`
   ({name X25519Sim.clamp_eq_mask}`clamp_eq_mask`).
2. Decoding. Both programs read the low 255 bits of the u-coordinate. The reference
   reduces the result mod $`p = 2^{255} - 19`. dalek stores it in five limbs, and
   $`\mathrm{toZ}` of the limbs is the same element of $`\mathbb{Z}/p`.
3. Encoding. dalek's `invert` computes $`z^{p-2}`, which is $`z^{-1}` in $`\mathbb{Z}/p`,
   with $`0^{-1} = 0`. `to_bytes` returns the canonical representative.
4. The wrappers. `x25519` returns the bytes of `mul_clamped`. `diffie_hellman` wraps the
   result of `mul_clamped` in a `SharedSecret`, and `as_bytes` returns its bytes.
5. The all-zero check. dalek's
   {name x25519_dalek.x25519.SharedSecret.was_contributory}`was_contributory`
   decodes the shared secret, compares it with 0 in $`\mathbb{Z}/p` and returns true if it
   is not 0. `x25519_is_all_zero` ORs the 32 bytes and returns true if the result is 0. So
   `was_contributory` matches the negation of `x25519_is_all_zero`. The two tests agree on
   bytes that read as a number below $`p`, and the reference returns such bytes.

The two layers that take real work are the ladder step and the ladder.

# 4. The ladder step: lockstep
%%%
tag := "x25519-ladder-step"
number := false
%%%

Let $`f` be a dalek field element and $`y` an element of the reference field. Inside the
proof, the relation is the following.

$$`R(f, y) \iff \mathrm{toZ}(f) = y \wedge \mathrm{Bnd}_k(f).`

$`\mathrm{toZ}` reads the five limbs in radix $`2^{51}` and reduces mod $`p`.
$`\mathrm{Bnd}_k(f)` states that every limb is below $`2^k`.

![The ladder step](figures/x25519-fig2-step.svg)

_Figure 2. The Montgomery ladder step on both sides. Each row pairs an operation of the
reference with the dalek operation that computes the same value. The last row needs a ring
identity._

The step theorem takes limb bounds as premises: $`\mathrm{Bnd}_{53}` on the four point
coordinates and $`\mathrm{Bnd}_{54}` on $`u`. It concludes three things. The reference step
on the mapped inputs succeeds. The four outputs agree under $`\mathrm{toZ}`. Every output
limb is below $`2^{52}`. The output bound implies the input bounds, so the invariant
carries from one step to the next.

:::fold "The step theorem in Lean"
{docstring X25519Sim.differential_add_and_double_refines_proved}
:::

The proof has three parts:

1. The dalek side. 19 applications of one tactic, one for each of the 18 field operations
   of dalek and one for the constant $`(A+2)/4 = 121666`. Each uses a field contract stated
   over $`\mathrm{toZ}`. The reference step has no failure case, and one lemma computes it
   in closed form.
2. Bounds. 21 goals, each closed by monotonicity of $`\mathrm{Bnd}`.
3. Representation. Four ring identities in $`\mathbb{Z}/p` close the output goals. dalek
   computes $`z_2 = E \cdot (121666\,E + BB)`. RFC 7748 computes
   $`z_2 = E \cdot (AA + 121665\,E)`. The two agree because $`AA = BB + E` (Figure 2, last
   row).

The field contracts come from the proofs of `curve25519-dalek-lean-verify`, ported to the
Aeneas version of this project.

# 5. The ladder: an invariant up to a factor
%%%
tag := "x25519-ladder"
number := false
%%%

![The ladder](figures/x25519-fig3-ladder.svg)

_Figure 3. The two ladders. The reference runs one extra step at bit 255. Let u be the
decoded u-coordinate in Z/p. If u is not 0, the states then agree up to a nonzero factor for
each point, and the encoding x/z cancels the factor. If u is 0, both encodings are 0._

The two loops do not line up (Figure 3). The reference runs 256 iterations from bit 255.
In each iteration, if the bit is 1, it swaps the two points before and after the step.
dalek runs 255 iterations from bit 254, with lazy conditional swaps and one conditional swap
at the end. The proof needs two arguments that no lockstep rule gives.

First, dalek's logical state follows a mathematical ladder that starts from the same state
and reads the same bits. The logical state is the physical pair, swapped by the last bit
that dalek read. The proof is an induction on the number of remaining bits. Each iteration
reads the same bit on both sides and applies the step theorem. The invariant also carries
the limb bound $`2^{52}`.

Second, the reference run is this mathematical ladder with one extra step at the start.
The extra step changes the state only by a factor. Clamping sets bit 255 of the scalar to
0, so the reference runs one step that dalek does not run. After that step, the second
point of the reference is dalek's point times $`4u`, where $`u` is the decoded u-coordinate
in $`\mathbb{Z}/p`. If $`u \neq 0`, each later step scales each projective point by a
nonzero factor, and the encoding $`x / z` cancels the factor. If $`u = 0`, a separate
argument shows that both encodings are 0.

This argument is pure algebra and uses no Aeneas definitions. The scaling invariant holds
over any integral domain. The cancellation needs a field. The proof also needs
$`4 \neq 0`. Then, if $`u \neq 0`, the first factor $`4u` is nonzero. The Aeneas parts of
the proof only connect each program to it. At the commit used,
`curve25519-dalek-lean-verify` has three `sorry`s in its ladder spec, so this study proves
its own.

:::fold "The ladder in Lean: the invariant, the extra step, the case u = 0"
{docstring X25519Sim.LadderMath.ladder_rel}

{docstring X25519Sim.LadderMath.enc_ladder_extra_step}

{docstring X25519Sim.LadderMath.ladder_zero}
:::

# 6. What the theorems trust
%%%
tag := "x25519-trust"
number := false
%%%

1. Premises. None.
2. Trusted definitions. The plain-Rust port computes the same as the hacspec
   specification. The Lean field model computes the same as hacspec's `nat_mod`. Review,
   the RFC 7748 test vectors and a set of edge inputs support these two assumptions. Ten
   hand definitions model `subtle` and `zeroize` on the dalek side. Review supports them.
3. Edits. One patch edits the generated Lean of the dalek function `mul` to fix a name
   clash. Lean does not check the patch against the Aeneas output.
4. Axioms. `propext`, `Classical.choice` and `Quot.sound` only.
5. Tools. The MIR of rustc, Charon, Aeneas, the Aeneas Lean library and Lean.

The theorems hold for the copy of dalek 4.2.0 and for x25519-dalek 2.0.1. libsignal uses
curve25519-dalek 5.0.0 and x25519-dalek 3.0.0. A script compares the proved code with
those versions. It lists 48 items for the paths of the theorems: 34 of curve25519-dalek
and 14 of x25519-dalek. They include the two `From` conversions, which are not extracted,
and `mul_bits_be` and `bits_le`, which the loop of the copy does not call. 44 items are
identical when we remove comments, blank lines and surrounding whitespace. The other 4
differ by three extraction edits. This comparison is a source check, not a proof. It covers
builds with the serial u64 backend.

The fork track proves x25519-dalek 3.0.0 on curve25519-dalek 5.0.0 directly. It reuses
[`curve25519-dalek-fork`](https://github.com/Beneficial-AI-Foundation/curve25519-dalek-fork),
which proves the Aeneas translation of dalek against a model written by hand in Lean. The
fork track proves that the same reference computes this model, and the two results
compose. Its theorem for the libsignal agreement also covers `PublicKey::from(u)`. It
covers four builds: 64-bit and 32-bit Linux targets, each with and without the feature
`precomputed-tables`. It trusts more than track B. It trusts the fork's model, and
translation patches that only review links to the published crate. It also uses three
axioms. They state that `core`, `subtle` and `zeroize` meet the fork's contracts.

# 7. What is not covered
%%%
tag := "x25519-not-covered"
number := false
%%%

Refinement is relative to the reference. The hacspec reference does not have the check for
an all-zero shared secret of RFC 7748. The port adds it as `x25519_is_all_zero`, the OR of
all bytes compared with 0. The theorems on `was_contributory` relate dalek's check to this
function. Its fit to the RFC rests on review and tests. Track B says nothing about:

1. the public key computation `PublicKey::from(&secret)`, which goes through Edwards
   arithmetic, and through the basepoint table with the feature `precomputed-tables`.
   The fork track proves it for curve25519-dalek 5.0.0,
2. key generation, which the reference does not have,
3. the `From` and `AsRef` conversions, the trait impls, constant-time behavior and the
   erasure of secrets.

The
[track README](https://github.com/Beneficial-AI-Foundation/ref-impl-simulation/blob/main/tracks/x25519/README.md)
gives the theorems and the trusted base. Its
[appendix](https://github.com/Beneficial-AI-Foundation/ref-impl-simulation/blob/main/tracks/x25519/appendix.md)
gives the sources at their commits, every edit and the steps to reproduce the proofs. The
[fork track README](https://github.com/Beneficial-AI-Foundation/ref-impl-simulation/blob/main/tracks/fork/README.md)
describes the proof for the libsignal versions.
