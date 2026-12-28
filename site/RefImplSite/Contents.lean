import VersoManual
import RefImplSite.Card
import RefImplSite.Heading
import RefImplSite.X25519
import RefImplSite.Hpke

/-! The root of the site. Its text is the method post. The X25519 and HPKE chapters follow,
then one placeholder chapter for each other track. -/

open Verso.Genre Manual
open Verso.Genre.Manual.InlineLean
open RefImplSite

set_option doc.verso true
set_option linter.hashCommand false

#doc (Manual) "Refinement proofs from RFC reference code to shipped Rust" =>
%%%
shortTitle := "Refinement through Aeneas"
%%%

A cryptographic RFC fixes a function in English text, pseudocode and test vectors. Often a
small reference program accompanies it. The reference reads like the RFC, so a reviewer
can compare the two line by line. The code that ships in products is a different program.
It uses other data layouts, unrolled loops and other formulas, and it is difficult to
compare with the RFC by eye.

Take HPKE as an example. Section 5.2 of
[RFC 9180](https://www.rfc-editor.org/rfc/rfc9180#section-5.2) gives the nonce of each
message in pseudocode. A nonce is a value that the AEAD, the cipher of HPKE, uses only once per
key for encryption. An HPKE context holds a base nonce of `Nn` bytes and a sequence number. The nonce of a
message is the base nonce XOR the sequence number, encoded in `Nn` bytes. hpke-rs computes
the same nonce in
[`Context::compute_nonce`](https://github.com/cryspen/hpke-rs/blob/e1a4b12d3e630c713a89e97a2a91e4a597f3fc82/src/lib.rs#L424-L429).

:::::card
::::rfc (rfc := 9180) (sections := "5.2")
```
def Context<ROLE>.ComputeNonce(seq):
  seq_bytes = I2OSP(seq, Nn)
  return xor(self.base_nonce, seq_bytes)
```
::::
::::impl "hpke-rs, Context::compute_nonce"
```
let seq = self.sequence_number.to_be_bytes();
let mut enc_seq = vec![0u8; self.nonce.len() - seq.len()];
enc_seq.extend_from_slice(&seq);
util::xor_bytes(&enc_seq, &self.nonce)
```
::::
:::::

`self.nonce` is the base nonce. hpke-rs does not call `I2OSP`. It takes the 8 big-endian
bytes of its 64-bit counter and puts `Nn - 8` zero bytes in front of them. The RFC allows
this shorter counter. If `Nn` is at least 8, the result is `I2OSP(seq, Nn)`. The
[hpke-spec reference](https://github.com/Beneficial-AI-Foundation/hpke-spec/blob/50f1ca614fbf54f9625633ea2bad2c44c841548b/hpke/src/hpke.rs#L645-L654)
takes a third route. It starts with `Nn` zero bytes and writes the 8 bytes at offset
`Nn - 8`. For the three AEADs of the RFC, `Nn` is 12, and the three programs compute the
same nonce.

The difficulty is in the subtraction. If the base nonce has fewer than 8 bytes, the
subtraction underflows, and this code can panic. So `compute_nonce` is correct only under a
premise on its input, and the code that establishes the premise is elsewhere. The key
schedule asks the crypto provider for a base nonce of `aead_nonce_length` bytes, and the
default of this function is 12 for each AEAD. For the export-only mode, which encrypts
nothing, `seal` and `open` return an error before they call `compute_nonce`.

The Lean lemma for `compute_nonce` of hpke-rs states the premise: the base nonce has at
least 8 bytes. For the three AEADs in the proved base-mode suites, the proofs of the setup
functions show that the key schedule makes a context with a 12-byte base nonce, under
premises on the crypto provider. The proofs of
`seal` and `open` show that each call keeps this property. A full implementation has many
such premises, and a reviewer must trace each one by hand. In a proof, each lemma states its
premises, and Lean checks that every caller establishes them.

This post describes a method to prove, in Lean, that the shipped program computes what the
reference computes. Both programs are Rust, and Aeneas translates both to Lean. The
repository
[ref-impl-simulation](https://github.com/Beneficial-AI-Foundation/ref-impl-simulation)
applies the method in five tracks. Three of them prove full refinement of public functions
of curve25519-dalek and x25519-dalek, one of them for the versions in libsignal. The
chapter {ref "x25519"}[X25519] gives the X25519 proof in detail. Its subchapter
{ref "rfc7748"}[RFC 7748 and the Lean proofs] puts each part of RFC 7748 next to its Lean
code. The chapter {ref "hpke"}[HPKE] gives the HPKE proof: single-shot `seal` and `open` in
base mode, context `seal` and `open` at every sequence number, and secret export, under
premises on the crypto provider. Its subchapter
{ref "rfc9180"}[RFC 9180 and the Lean proofs] puts each step of RFC 9180 on this path next to
its Lean code, and its subchapter
{ref "hpke-multishot"}[Multi-shot contexts and secret export] does the same for the context
API and secret export.

![The setting](figures/fig1-setting.svg)

_Figure 1. Two Rust programs for one RFC. Review and, where they run, test vectors relate
the reference to the RFC. A Lean proof relates the implementation to the reference._

:::heading "1. Setting"
:::

Fix an RFC and two Rust programs:

* the reference $`S`, a small program written to follow the RFC or a draft of it,
* the implementation $`I`, the program that ships.

Aeneas does not read every Rust program as is, so $`I` can be an edited copy of the
shipped code. The theorem then holds for the copy. A source comparison, not a proof,
relates the copy to the shipped code.

The trust in $`S` comes from review and, in some studies, from the RFC test vectors. A
proof that $`I` computes what $`S` computes moves this trust from $`S` to $`I`. Figure 1
shows the setting.

The reference does not have to be written for this purpose. hacspec is a subset of Rust for
executable specifications, and the hacspec project has specifications for many RFCs. Three
of the four RFCs in the repository reuse such a specification as $`S`.

:::heading "2. From Rust to Lean"
:::

Charon reads the MIR of the Rust compiler and writes LLBC. Aeneas reads LLBC and writes
Lean. Each Rust function $`f : A \to B` becomes a pure Lean function
$`f : A \to \mathrm{Result}\ B`. A value of $`\mathrm{Result}\ B` is $`\mathrm{ok}\ b`, a
failure or divergence. A failure is, for example, a panic, an arithmetic overflow or an
index out of bounds. Some Rust functions take a mutable reference. The Lean function then
also returns the new value of the referenced data, or a function that computes it.

![The pipeline](figures/fig2-pipeline.svg)

_Figure 2. Both programs go through Charon and Aeneas into one Lake project. Aeneas reads a
subset of safe Rust, so some sources need edits. We record each edit._

After the translation, a question about two Rust programs is a question about two Lean
functions, `S.f` and `I.f` (Figure 2).

:::heading "3. Refinement"
:::

*Definition (refinement).* Let $`f_S : A_S \to \mathrm{Result}\ B_S` and
$`f_I : A_I \to \mathrm{Result}\ B_I`. Let $`R = (R_{in}, R_{out})` with
$`R_{in} \subseteq A_I \times A_S` and $`R_{out} \subseteq B_I \times B_S`. We say that the
implementation refines the reference under $`R`, written $`S \sqsubseteq_R I`, if for all
$`x \in A_I` and $`y \in A_S` with $`R_{in}(x, y)`, there exist $`r` and $`s` with these
three properties:

$$`f_I(x) = \mathrm{ok}\ r, \qquad f_S(y) = \mathrm{ok}\ s, \qquad R_{out}(r, s).`

![The commuting square](figures/fig3-square.svg)

_Figure 3. The refinement square._ $`R_{in}` _is the premise and_ $`R_{out}` _is the
conclusion._

In Lean, the definition is a total-correctness triple of the Aeneas library:

```
theorem I_refines_S (x : I.In) (y : S.In) (h : R_in x y) : I.f x ⦃ r => ∃ s, S.f y = .ok s ∧ R_out r s ⦄
```

The triple states that `I.f x` returns `ok r`, with no panic, no overflow and no
divergence, and that the postcondition holds for `r`. Both functions are deterministic.
Thus the theorem states that the results agree on every input that satisfies $`R_{in}`.

The relation usually has the form $`R(x, y) \iff \mathrm{abs}(x) = y \wedge \mathrm{inv}(x)`.

$`\mathrm{abs}` maps the data of $`I` to the data of $`S`. $`\mathrm{inv}` states that
the data of $`I` is well formed. For example, the 64-bit serial backend of curve25519-dalek
stores a field element as five 64-bit limbs in radix $`2^{51}`. The X25519 reference uses
`ZMod (2^255 - 19)`. Here $`\mathrm{abs}` reads the limbs and reduces modulo
$`p = 2^{255} - 19`, and $`\mathrm{inv}` bounds every limb, for example below $`2^{52}`.

:::heading "4. Proof method"
:::

The proof follows the call path of the two programs. We split each program at its calls,
and one lemma relates each pair of calls that match. The main theorem composes the lemmas. The
composition rule is the bind of the $`\mathrm{Result}` monad.

*Lemma (composition).* Assume $`S \sqsubseteq_{(R_0, R_1)} I` for $`g`. Assume
$`S \sqsubseteq_{(R_1, R_2)} I` for $`h`. Then $`S \sqsubseteq_{(R_0, R_2)} I` for
$`h \circ g`. Here $`\circ` is composition in $`\mathrm{Result}`.

![Lockstep and divergent control flow](figures/fig4-lockstep.svg)

_Figure 4. Left: the control flows match, and_ $`R` _holds at each matching point. Right:
the control flows differ. The proof needs a hand-written invariant._

:::heading "Matching control flow" (level := 3)
:::

If the two control flows reach matching points, the proof proceeds in lockstep (Figure 4,
left). A matching point is a call, a field operation or a shared primitive. In the curve
proofs, a tactic steps through $`I` one operation at a time. Each step uses a contract
stated over $`\mathrm{abs}`. One lemma computes $`S` in closed form, and ring identities
match the two results. This part of the proof is mechanical.

:::heading "Different control flow" (level := 3)
:::

Figure 4 (right) shows the other case. Here the proof needs a hand-written argument. Three
cases occur:

1. The two programs compute a value with different formulas. A ring identity closes the
   goal.
2. The loops have different lengths. The proof accounts for the extra steps.
3. The states agree only up to a factor. The loop invariant is a weaker relation $`R'`
   that allows the factor. A later step restores $`R`, for example an encoding that
   cancels the factor.

Most of the effort goes into this second kind of proof. The chapter
{ref "x25519"}[X25519] shows all three cases in the Montgomery ladder.

:::heading "Through a shared model" (level := 3)
:::

One track relates no single steps of the two programs. The project
[curve25519-dalek-fork](https://github.com/Beneficial-AI-Foundation/curve25519-dalek-fork)
proves that the Aeneas translation of dalek computes a model written by hand in Lean. The
fork track proves that the reference computes the same model. The two results compose into
a refinement theorem. So we reuse the proof of the dalek code and do not do it again.

:::heading "5. From a unit to full refinement"
:::

![Layers](figures/fig5-layers.svg)

_Figure 5. A unit theorem relates one small part of the call path. Full refinement relates
the public functions. A proof that steps through the code needs one result for each layer
in between._

A unit is a small part of the code below one public function. A unit theorem tests the
method at a low cost. Full refinement relates one public function of $`I` to one public
function of $`S`. It holds on all inputs, or on all inputs that satisfy a stated premise.
A proof that steps through the code needs the unit theorem and one result for each layer
between the unit and the API (Figure 5). The layers also carry the premises of the units.
For example, the lemma for `compute_nonce` of hpke-rs needs a base nonce of at least 8
bytes, and the layers above it establish this premise. A proof through a shared model composes the
specifications of the public functions instead.

For X25519, the full theorem has no premises, and the relation is equality of bytes. The
chapter {ref "x25519"}[X25519] gives the theorem and its layers.

:::heading "6. What the results rest on"
:::

The Lean kernel checks each theorem. A theorem is about the Lean translations of the two
programs, and it holds under its premises. To read it as a statement about the Rust code
and the RFC, we trust four things:

1. Premises. They appear in the statement. Each study explains the premises that are not
   plain limb bounds or equalities.
2. Trusted definitions. These are hand-written Lean models of functions that Aeneas leaves
   opaque, and Rust ports or shims of the reference. `#print axioms` does not show them,
   so each study lists them.
3. Axioms. `#print axioms` lists them. Each study names or counts every axiom beyond
   `propext`, `Classical.choice` and `Quot.sound`, and gives its origin.
4. Tools. The MIR of rustc, Charon, Aeneas, the Aeneas Lean library and Lean.

Some studies add a fifth part: edits of the generated Lean, for example a patch that fixes
a name clash. Lean does not check these edits against the Aeneas output.

The reference itself is a further assumption. No study proves that the reference as a
whole reads the RFC correctly. Studies run RFC test vectors and some edge tests, and track
B proves two rules of RFC 7748 for its reference, under the trusted field model. The HPKE
reference behind its shim runs no test vectors. The ristretto255 reference follows a draft
of RFC 9496, and we modelled it on dalek. If a reference copies the implementation, the
proof cannot find an error that the two share.

The proofs contain no `sorry`. No hand-written proof raises the heartbeat limit.

:::heading "7. Results"
:::

:::table +header
* * RFC
  * Reference S
  * Implementation I
  * Proved
* * [RFC 8439](https://www.rfc-editor.org/rfc/rfc8439) (ChaCha20)
  * [hax-style spec](https://github.com/cryspen/hax/tree/a1ddcfffd617a9f29442acb900a01df7339f3ea8/examples/chacha20)
  * [libcrux HACL](https://github.com/cryspen/libcrux/tree/3ade18381ad3144d755507f97994933d8585839b/crates/algorithms/chacha20poly1305)
  * unit: the block core, for a 16-word output buffer and matching input states
* * [RFC 7748](https://www.rfc-editor.org/rfc/rfc7748) (X25519)
  * [hacspec](https://github.com/hacspec/specs/blob/c511110d6f4bb4628da193a2c8e44c928d9555b8/curve25519/src/curve25519.rs), ported to plain Rust
  * [x25519-dalek 2.0.1](https://crates.io/crates/x25519-dalek/2.0.1)
  * full: `x25519`, the three `diffie_hellman` methods, `was_contributory` after
    `diffie_hellman`
* * [RFC 9180](https://www.rfc-editor.org/rfc/rfc9180) (HPKE)
  * [hacspec](https://github.com/Beneficial-AI-Foundation/hpke-spec/tree/50f1ca614fbf54f9625633ea2bad2c44c841548b), behind a shim
  * [hpke-rs e1a4b12d](https://github.com/cryspen/hpke-rs/tree/e1a4b12d3e630c713a89e97a2a91e4a597f3fc82)
  * full, with premises: single-shot `seal` and `open` in base mode, with
    DHKEM(X25519, HKDF-SHA256), HKDF-SHA256 and three AEADs, for keys of every length,
    context `seal` and `open` at every sequence number, and secret export
* * [RFC 9496](https://www.rfc-editor.org/rfc/rfc9496) (ristretto255)
  * [hacspec](https://github.com/hacspec/specs/blob/c511110d6f4bb4628da193a2c8e44c928d9555b8/ristretto/src/ristretto.rs), ported to plain Rust
  * [curve25519-dalek 4.2.0](https://crates.io/crates/curve25519-dalek/4.2.0), a copy
  * full: `decompress`. `compress` under a limb bound
* * RFC 7748 and RFC 9496 (fork track)
  * the two references above
  * [x25519-dalek 3.0.0](https://crates.io/crates/x25519-dalek/3.0.0),
    [curve25519-dalek 5.0.0](https://crates.io/crates/curve25519-dalek/5.0.0)
  * full: the libsignal agreement and public key, `decompress`, `compress` and scalar
    multiplication, the last two under premises
:::

The HPKE theorems assume that the crypto provider agrees with shared models of HKDF,
X25519 and the AEAD. No extracted provider discharges these premises. The X25519 and ristretto255 theorems of the
first four rows use only the three standard axioms. The fork track proves the dalek
versions that libsignal uses, for four builds. It adds three axioms of the fork, which
state that the crates `core`, `subtle` and `zeroize` meet the fork's contracts. It proves
the fork's patched source, and only review links that source to the published crates. For
the older versions, a source comparison, not a proof, relates the proved code to the
libsignal versions.

:::heading "8. Limits"
:::

hacspec code does not go through Aeneas as is, because Aeneas cannot read the hacspec
library. Each reference needs a port or a shim, and we trust both. Full refinement covers some public functions, not all. Loops of
different shapes need hand-written invariants, and no generic lockstep tactic exists yet.
Each proof depends on one Aeneas version. The fork track uses a different version from
the other tracks.

The track READMEs give the sources, the exact theorems and the trusted base of each study:
[ChaCha20](https://github.com/Beneficial-AI-Foundation/ref-impl-simulation/blob/main/tracks/chacha20poly1305/README.md),
[X25519](https://github.com/Beneficial-AI-Foundation/ref-impl-simulation/blob/main/tracks/x25519/README.md),
[HPKE](https://github.com/Beneficial-AI-Foundation/ref-impl-simulation/blob/main/tracks/hpke/README.md),
[ristretto255](https://github.com/Beneficial-AI-Foundation/ref-impl-simulation/blob/main/tracks/ristretto/README.md)
and the
[fork track](https://github.com/Beneficial-AI-Foundation/ref-impl-simulation/blob/main/tracks/fork/README.md).
The chapter {ref "x25519"}[X25519] covers track B, and the chapter {ref "hpke"}[HPKE]
covers track C. The other tracks do not have a chapter yet.

{include 0 RefImplSite.X25519}

{include 0 RefImplSite.Hpke}

# Todo: ChaCha20
%%%
tag := "chacha20"
file := "chacha20"
%%%

Track A, [RFC 8439](https://www.rfc-editor.org/rfc/rfc8439). See the
[track README](https://github.com/Beneficial-AI-Foundation/ref-impl-simulation/blob/main/tracks/chacha20poly1305/README.md).

# Todo: ristretto255
%%%
tag := "ristretto255"
file := "ristretto255"
%%%

Track D, [RFC 9496](https://www.rfc-editor.org/rfc/rfc9496). See the
[track README](https://github.com/Beneficial-AI-Foundation/ref-impl-simulation/blob/main/tracks/ristretto/README.md).

# Todo: the fork track
%%%
tag := "fork"
file := "fork"
%%%

The libsignal versions of X25519 and ristretto255. See the
[track README](https://github.com/Beneficial-AI-Foundation/ref-impl-simulation/blob/main/tracks/fork/README.md).
