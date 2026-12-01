import VersoManual
import RefImplSite.Card
import RefImplSite.Source
import Sim.X25519
import Sim.Contributory
import Sim.Discharge
import Sim.LadderMath
import DalekSim.BasepointTable

/-! Chapter: the parts of RFC 7748, each next to the Lean declarations of track B. -/

open Verso.Genre Manual
open Verso.Genre.Manual.InlineLean
open RefImplSite

set_option doc.verso true
set_option linter.hashCommand false
set_option verso.docstring.allowMissing true

#doc (Manual) "RFC 7748 and the Lean proofs" =>
%%%
tag := "rfc7748"
file := "rfc7748"
htmlSplit := .never
%%%

This chapter walks through the X25519 part of
[RFC 7748](https://www.rfc-editor.org/rfc/rfc7748), section by section. Each card has the
RFC on the left, in our own summary with a few short quotes, and the Lean code of track B
on the right. The Lean is the real code of the track, and Lean checks it when the site
builds. Open a fold to see the declarations, and hover over a name to see its type.

The badges name the claim:

* {badge "proved"}[proved against the reference] A Lean theorem relates x25519-dalek to the
  Aeneas translation of the reference port. That the reference matches the RFC rests on
  review and the RFC test vectors, not on a proof.
* {badge "tested"}[tested] Tests run the reference on the RFC vectors. No theorem.
* {badge "open"}[open] The code exists on both sides, but no theorem covers it.
* {badge "out"}[out of scope] Functional refinement cannot state it, or neither program has
  it.

The theorems hold for x25519-dalek 2.0.1 on a copy of curve25519-dalek 4.2.0 that we
edited for extraction, with the serial u64 field backend. The reference is a plain-Rust port
of the hacspec specification of curve25519, with a field model in `ZMod (2^255 - 19)`.

:::table +header
* * Part of RFC 7748
  * Section
  * Status
* * {ref "rfc-clamp"}[Clamping the scalar]
  * 5
  * {badge "proved"}[proved]
* * {ref "rfc-decode"}[Decoding the u-coordinate]
  * 5
  * {badge "proved"}[proved]
* * {ref "rfc-step"}[The ladder step]
  * 5
  * {badge "proved"}[proved]
* * {ref "rfc-ladder"}[The ladder]
  * 5
  * {badge "proved"}[proved]
* * {ref "rfc-encode"}[Encoding the result]
  * 5
  * {badge "proved"}[proved]
* * {ref "rfc-x25519"}[The function X25519(k, u)]
  * 5
  * {badge "proved"}[proved]
* * {ref "rfc-shared"}[The shared secret]
  * 6.1
  * {badge "proved"}[proved]
* * {ref "rfc-basepoint"}[The base point 9]
  * 6.1
  * {badge "proved"}[proved]
* * {ref "rfc-public-key"}[The public key of a secret]
  * 6.1
  * {badge "open"}[open]
* * {ref "rfc-all-zero"}[The all-zero check]
  * 6.1, 7
  * {badge "proved"}[proved, on the added check]
* * {ref "rfc-vectors"}[Test vectors]
  * 5.2, 6.1
  * {badge "tested"}[tested]
* * {ref "rfc-not-covered"}[Key generation, key derivation, side channels, X448]
  * 4.2, 5.1, 6.1, 6.2
  * {badge "out"}[out of scope]
:::

# Clamping the scalar
%%%
tag := "rfc-clamp"
number := false
%%%

:::::card
::::rfc (sections := "5")
_Summary._ The decoder reads the 32 bytes of the scalar as an integer after three bit
edits: clear the three low bits of the first byte, clear the top bit of the last byte, and
set its second most significant bit. The result is $`2^{254}` plus eight times a value below $`2^{251}`.

> "set the three least significant bits of the first byte and the most significant bit of the last to zero, set the second most significant bit of the last byte to 1"

(A. Langley, M. Hamburg, S. Turner, RFC 7748, section 5, `decodeScalar25519`.)
::::
::::formal
{badge "proved"}[proved against the reference]

dalek's {name curve25519_dalek.scalar.clamp_integer}`clamp_integer` and the reference
{name x25519_ref.mask_scalar}`mask_scalar` have the same code, and their Lean translations
are equal by `rfl`: {name X25519Sim.clamp_eq_mask}`clamp_eq_mask`.

_The reference in Lean, as Aeneas translates it from the Rust port:_

{leanSource "X25519Ref.Funs" "x25519_ref.mask_scalar"}

:::fold "Lean: dalek's clamp_integer and the theorem"
{docstring curve25519_dalek.scalar.clamp_integer}

{docstring X25519Sim.clamp_eq_mask}
:::
::::
:::::

# Decoding the u-coordinate
%%%
tag := "rfc-decode"
number := false
%%%

:::::card
::::rfc (sections := "5")
_Summary._ The u-coordinate is 32 little-endian bytes. The decoder masks the top bit of the
last byte, and it accepts values from $`p` to $`2^{255} - 1` as if they were reduced
modulo $`p`.

> "implementations of X25519 (but not X448) MUST mask the most significant bit in the final byte."

> "Implementations MUST accept non-canonical values and process them as if they had been reduced modulo the field prime."

(A. Langley, M. Hamburg, S. Turner, RFC 7748, section 5, `decodeUCoordinate`.)
::::
::::formal
{badge "proved"}[proved against the reference]

The reference {name x25519_ref.decode_point}`decode_point` returns $`(u \bmod 2^{255}, 1)` in
the field model ({name X25519Sim.decode_point_spec}`decode_point_spec`). This proves both
MUST rules for the translated reference, under the trusted field model. dalek's decoding
gives the same field element: {name X25519Sim.from_bytes_z}`from_bytes_z`.

_The reference in Lean, as Aeneas translates it from the Rust port:_

{leanSource "X25519Ref.Funs" "x25519_ref.decode_point"}

:::fold "Lean: the decoded value and the two theorems"
{docstring X25519Sim.decodeU}

{docstring X25519Sim.decode_point_spec}

{docstring X25519Sim.from_bytes_z}
:::
::::
:::::

# The ladder step
%%%
tag := "rfc-step"
number := false
%%%

:::::card
::::rfc (sections := "5")
_Summary._ One step of the Montgomery ladder doubles one projective point and adds the two
points, with the constant $`a_{24} = 121665`. The RFC computes the new $`z_2` as follows.

> `z_2 = E * (AA + a24 * E)`

(A. Langley, M. Hamburg, S. Turner, RFC 7748, section 5.)
::::
::::formal
{badge "proved"}[proved against the reference]

dalek's
{name curve25519_dalek.montgomery.differential_add_and_double}`differential_add_and_double`
and the reference {name x25519_ref.point_add_and_double}`point_add_and_double` compute the
same four coordinates in $`\mathbb{Z}/p`, under limb bounds that carry from one step to the
next: {name X25519Sim.differential_add_and_double_refines_proved}`differential_add_and_double_refines_proved`.
dalek computes $`z_2 = E \cdot (121666\,E + BB)`. The two agree because $`AA = BB + E`.
The {ref "x25519-ladder-step"}[previous chapter] explains the proof.

_The reference in Lean, as Aeneas translates it from the Rust port:_

{leanSource "X25519Ref.Funs" "x25519_ref.point_add_and_double"}

:::fold "Lean: dalek's differential_add_and_double and the theorem"
{docstring curve25519_dalek.montgomery.differential_add_and_double}

{docstring X25519Sim.differential_add_and_double_refines_proved}
:::
::::
:::::

# The ladder
%%%
tag := "rfc-ladder"
number := false
%%%

:::::card
::::rfc (sections := "5")
_Summary._ The ladder starts from $`(1, 0)` and $`(u, 1)` and reads the scalar bits from
the top. For each bit, it swaps the two points when the bit changes, and runs one step. A
last conditional swap ends the loop. The cswap "SHOULD be implemented in constant time".

(A. Langley, M. Hamburg, S. Turner, RFC 7748, section 5.)
::::
::::formal
{badge "proved"}[proved against the reference]

The reference {name x25519_ref.montgomery_ladder}`montgomery_ladder` runs 256 steps from
bit 255. dalek runs 255 steps from bit 254, with lazy swaps. The two runs agree up to a
nonzero factor on each point if $`u \neq 0`: {name X25519Sim.LadderMath.ladder_rel}`ladder_rel` for the
loop, {name X25519Sim.LadderMath.enc_ladder_extra_step}`enc_ladder_extra_step` for the
extra step of the reference, and {name X25519Sim.LadderMath.ladder_zero}`ladder_zero` for
$`u = 0`. {name X25519Sim.mul_clamped_refines}`mul_clamped_refines` puts them together for
dalek's `mul_clamped`. The constant-time rule is a side-channel property, out of scope.

_The reference in Lean, as Aeneas translates it from the Rust port:_

{leanSource "X25519Ref.Funs" "x25519_ref.montgomery_ladder"}

:::fold "Lean: the loop and the step of the reference, the invariant and the ladder theorem"
{leanSource "X25519Ref.Funs" "x25519_ref.ladder_loop"}

{leanSource "X25519Ref.Funs" "x25519_ref.ladder_step"}

{docstring X25519Sim.LadderMath.ladder_rel}

{docstring X25519Sim.LadderMath.enc_ladder_extra_step}

{docstring X25519Sim.LadderMath.ladder_zero}

{docstring X25519Sim.mul_clamped_refines}
:::
::::
:::::

# Encoding the result
%%%
tag := "rfc-encode"
number := false
%%%

:::::card
::::rfc (sections := "5")
_Summary._ The ladder returns $`x_2 \cdot z_2^{p-2}`, which is $`x_2 / z_2` in the field.
The encoder writes the canonical value as 32 little-endian bytes.

> "For X25519, the unused, most significant bit MUST be zero."

(A. Langley, M. Hamburg, S. Turner, RFC 7748, section 5, `encodeUCoordinate`.)
::::
::::formal
{badge "proved"}[proved against the reference]

The reference {name x25519_ref.encode_point}`encode_point` returns the bytes of
$`x \cdot z^{-1}` ({name X25519Sim.encode_point_eq}`encode_point_eq`). dalek's `invert`
computes $`z^{p-2}`, which is $`z^{-1}` with $`0^{-1} = 0`, and `to_bytes` returns the
canonical value, for limbs below $`2^{52}` ({name X25519Sim.as_affine_spec}`as_affine_spec`).
The ladder keeps its limbs below this bound.

_The reference in Lean, as Aeneas translates it from the Rust port:_

{leanSource "X25519Ref.Funs" "x25519_ref.encode_point"}

:::fold "Lean: the two theorems"

{docstring X25519Sim.encode_point_eq}

{docstring X25519Sim.as_affine_spec}
:::
::::
:::::

# The function X25519(k, u)
%%%
tag := "rfc-x25519"
number := false
%%%

:::::card
::::rfc (sections := "5")
_Summary._ X25519 takes a 32-byte scalar and a 32-byte u-coordinate. It decodes both, runs
the ladder and encodes the result.

(A. Langley, M. Hamburg, S. Turner, RFC 7748, section 5.)
::::
::::formal
{badge "proved"}[proved against the reference]

For all inputs, x25519-dalek's {name x25519_dalek.x25519.x25519}`x25519` returns the bytes of
the reference {name x25519_ref.x25519_scalarmult}`x25519_scalarmult`, with no panic, no
overflow and no divergence: {name X25519Sim.x25519_refines}`x25519_refines`.

{docstring X25519Sim.x25519_refines}

_The reference in Lean, as Aeneas translates it from the Rust port:_

{leanSource "X25519Ref.Funs" "x25519_ref.x25519_scalarmult"}

:::fold "Lean: x25519-dalek's x25519"
{leanSource "X25519Dalek.Funs" "x25519_dalek.x25519.x25519"}
:::
::::
:::::

# The shared secret
%%%
tag := "rfc-shared"
number := false
%%%

:::::card
::::rfc (sections := "6.1")
_Summary._ Alice computes the shared secret as $`X25519(a, K_B)` from her private bytes and
Bob's public key, and Bob computes $`X25519(b, K_A)`.

(A. Langley, M. Hamburg, S. Turner, RFC 7748, section 6.1.)
::::
::::formal
{badge "proved"}[proved against the reference]

`diffie_hellman` returns the bytes of `x25519_scalarmult` on each of the three secret types.
The theorem for `StaticSecret` followed by `as_bytes` covers libsignal's agreement call from
the arguments of `diffie_hellman` on. The extraction leaves out the conversion
`PublicKey::from([u8; 32])`. Review shows that it is the identity on the bytes.

{docstring X25519Sim.static_diffie_hellman_as_bytes_refines}

:::fold "Lean: x25519-dalek's StaticSecret::diffie_hellman and the three theorems"
{leanSource "X25519Dalek.Funs" "x25519_dalek.x25519.StaticSecret.diffie_hellman"}
{docstring X25519Sim.static_diffie_hellman_refines}

{docstring X25519Sim.ephemeral_diffie_hellman_refines}

{docstring X25519Sim.reusable_diffie_hellman_refines}
:::
::::
:::::

# The base point 9
%%%
tag := "rfc-basepoint"
number := false
%%%

:::::card
::::rfc (sections := "6.1")
_Summary._ The public key is $`X25519(a, 9)`, where 9 is the u-coordinate of the base point,
encoded as a byte 9 followed by 31 zero bytes.

(A. Langley, M. Hamburg, S. Turner, RFC 7748, section 6.1.)
::::
::::formal
{badge "proved"}[proved against the reference]

dalek's constant `X25519_BASEPOINT_BYTES` is the base point of the reference
({name X25519Sim.basepoint_eq}`basepoint_eq`). `x25519` on it returns the bytes of the
reference {name x25519_ref.x25519_secret_to_public}`x25519_secret_to_public`
({name X25519Sim.x25519_basepoint_refines}`x25519_basepoint_refines`). This covers the bare
`x25519` call, not `PublicKey::from(&secret)`: see the {ref "rfc-public-key"}[next card].

_The reference in Lean, as Aeneas translates it from the Rust port:_

{leanSource "X25519Ref.Funs" "x25519_ref.x25519_secret_to_public"}

:::fold "Lean: the two theorems"
{docstring X25519Sim.basepoint_eq}

{docstring X25519Sim.x25519_basepoint_refines}
:::
::::
:::::

# The public key of a secret
%%%
tag := "rfc-public-key"
number := false
%%%

:::::card
::::rfc (sections := "6.1")
_Summary._ Alice transmits $`K_A = X25519(a, 9)` to Bob.

(A. Langley, M. Hamburg, S. Turner, RFC 7748, section 6.1.)
::::
::::formal
{badge "open"}[open]

x25519-dalek computes the public key with `PublicKey::from(&secret)`. That call goes through
`EdwardsPoint::mul_base_clamped`, not through the ladder. With the feature
`precomputed-tables`, it uses the precomputed base point table. The shared library proves the
table ({name DalekSim.BasepointTable.basepoint_table}`basepoint_table`), after an edit by
`shared/dalek/inline-table.py` that Lean does not check. It also proves a spec of
`to_montgomery`. `mul_base_clamped` has no spec, so no theorem covers this API in track B. The fork track
proves it for curve25519-dalek 5.0.0.

:::fold "Lean: the base point table"
{docstring DalekSim.BasepointTable.basepoint_table}
:::
::::
:::::

# The all-zero check
%%%
tag := "rfc-all-zero"
number := false
%%%

:::::card
::::rfc (sections := "6.1, 7")
_Summary._ The RFC lets both parties check whether the shared secret is all zero, and
abort if it is. One way is to OR all bytes and compare the result with 0.

> "Both MAY check, without leaking extra information about the value of K, whether K is the all-zero value and abort if so"

(A. Langley, M. Hamburg, S. Turner, RFC 7748, section 6.1.)
::::
::::formal
{badge "proved"}[proved against the added check]

The hacspec reference has no such check. The port adds
{name x25519_ref.x25519_is_all_zero}`x25519_is_all_zero`: the OR of all bytes, compared
with 0. dalek's {name x25519_dalek.x25519.SharedSecret.was_contributory}`was_contributory`
compares the decoded value with 0 mod $`p`, and returns the negation. On canonical
bytes, `was_contributory` returns the negation of `x25519_is_all_zero`, and
`diffie_hellman` returns canonical bytes. So the theorems state the
composition: `diffie_hellman` followed by `was_contributory` returns the negation of
`x25519_is_all_zero` on the reference result. That the added check matches the RFC rests on
review and tests. The RFC's rule not to leak the value is a side-channel property, out of
scope.

{docstring X25519Sim.static_diffie_hellman_was_contributory_refines}

_The reference in Lean, as Aeneas translates it from the check that the port adds:_

{leanSource "X25519Ref.Funs" "x25519_ref.x25519_is_all_zero"}

{leanSource "X25519Ref.Funs" "x25519_ref.x25519_is_all_zero_loop"}

:::fold "Lean: dalek's was_contributory and the other two secret types"
{leanSource "X25519Dalek.Funs" "x25519_dalek.x25519.SharedSecret.was_contributory"}

{docstring X25519Sim.ephemeral_diffie_hellman_was_contributory_refines}

{docstring X25519Sim.reusable_diffie_hellman_was_contributory_refines}
:::
::::
:::::

# Test vectors
%%%
tag := "rfc-vectors"
number := false
%%%

:::::card
::::rfc (sections := "5.2, 6.1")
_Summary._ Section 5.2 gives two input and output pairs, and an iterated test after 1, 1,000
and 1,000,000 iterations. Section 6.1 gives the private keys, public keys and shared secret
of Alice and Bob.

(A. Langley, M. Hamburg, S. Turner, RFC 7748, sections 5.2 and 6.1.)
::::
::::formal
{badge "tested"}[tested]

The Lean reference runs all vectors of section 6.1, the two pairs of section 5.2 and the
iterated test after 1 and 1,000 iterations, with `#guard` in
[`Sim/RefVectors.lean`](https://github.com/Beneficial-AI-Foundation/ref-impl-simulation/blob/main/tracks/x25519/lean/Sim/RefVectors.lean).
The Rust tests of the port run the same vectors. The test after 1,000,000 iterations is an
ignored Rust test, because it runs for hours. These are tests, not theorems. The site build
runs the `#guard` checks.
::::
:::::

# Not covered
%%%
tag := "rfc-not-covered"
number := false
%%%

:::::card
::::rfc (sections := "4.2, 5.1, 6.1, 6.2, 7")
_Summary._ The RFC also describes X448, side-channel considerations, the generation of 32
random private bytes, and a key-derivation function of $`K`, $`K_A` and $`K_B`.

(A. Langley, M. Hamburg, S. Turner, RFC 7748.)
::::
::::formal
{badge "out"}[out of scope]

* Key generation. The reference does not describe it, and functional refinement cannot
  state that bytes are random.
* Key derivation. Neither program has it. The caller derives the symmetric key.
* Side channels and constant time. Functional refinement says nothing about timing. dalek
  uses `subtle` for constant-time code.
* X448. Neither program has it.
::::
:::::

# Source of the RFC text
%%%
tag := "rfc-source"
number := false
%%%

The quotes come from RFC 7748, _Elliptic Curves for Security_, by A. Langley, M. Hamburg
and S. Turner, January 2016, an IRTF-stream RFC. Copyright (c) 2016 IETF Trust and the
persons identified as the document authors. The quotes are short and unchanged, with the
section of each one. The summaries are ours. Read the
[full text](https://www.rfc-editor.org/rfc/rfc7748) on rfc-editor.org.
