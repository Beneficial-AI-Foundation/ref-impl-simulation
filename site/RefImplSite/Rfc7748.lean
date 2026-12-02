import VersoManual
import RefImplSite.Card
import RefImplSite.Source
import RefImplSite.Extract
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
[RFC 7748](https://www.rfc-editor.org/rfc/rfc7748), section by section. Each card has five
columns:

1. RFC 7748: unchanged quotes from the RFC.
2. Reference, Rust: the function of the hacspec specification
   (`tracks/x25519/ref-hacspec`), then the same function in our port to plain Rust
   (`tracks/x25519/ref-plain`). Aeneas translates the port, not the hacspec file.
3. Reference, Lean: the Aeneas translation of the port.
4. dalek, Rust: the function in x25519-dalek 2.0.1 or curve25519-dalek 4.2.0.
5. dalek, Lean: the Aeneas translation of that function.

The columns hold only code and text copied from the sources when the site builds. Each piece
of code names its crate or module, its file and its lines, with a link to the file. Below the
columns, each card shows the theorems that relate the reference and dalek, or says that there
are none.

Click the head of a column to fold or expand it. The buttons below do this for all cards.
Hover over a name in the highlighted Lean to see its type. The Lean of curve25519-dalek is
plain text, because its highlighting takes more than 10 minutes to build.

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

{colBar}

# Clamping the scalar
%%%
tag := "rfc-clamp"
number := false
%%%

:::::::card
::::::cols
:::::col "rfc" (sections := "5")
> "For X25519, in order to decode 32 random bytes as an integer scalar, set the three least significant bits of the first byte and the most significant bit of the last to zero, set the second most significant bit of the last byte to 1 and, finally, decode as little-endian. This means that the resulting integer is of the form 2^254 plus eight times a value between 0 and 2^251 - 1 (inclusive)."

```
def decodeScalar25519(k):
    k_list = [ord(b) for b in k]
    k_list[0] &= 248
    k_list[31] &= 127
    k_list[31] |= 64
    return decodeLittleEndian(k_list, 255)
```

```
def decodeLittleEndian(b, bits):
    return sum([b[i] << 8*i for i in range((bits+7)/8)])
```
:::::
:::::col "ref-rust"
{rustItem "tracks/x25519/ref-hacspec/src/lib.rs" "fn mask_scalar("}

{rustItem "tracks/x25519/ref-hacspec/src/lib.rs" "fn decode_scalar("}

{rustOf "x25519_ref.mask_scalar"}

{rustOf "x25519_ref.decode_scalar"}
:::::
:::::col "ref-lean"
{leanSource "X25519Ref.Funs" "x25519_ref.mask_scalar"}

{leanSource "X25519Ref.Funs" "x25519_ref.decode_scalar"}
:::::
:::::col "real-rust"
{rustOf "curve25519_dalek.scalar.clamp_integer"}
:::::
:::::col "real-lean"
{leanText "curve25519_dalek.scalar.clamp_integer"}
:::::
::::::
::::results
{badge "proved"}[proved against the reference]

dalek's {name curve25519_dalek.scalar.clamp_integer}`clamp_integer` and the reference
{name x25519_ref.mask_scalar}`mask_scalar` have the same code, and their Lean translations
are equal by `rfl`.

{docstring X25519Sim.clamp_eq_mask}
::::
:::::::

# Decoding the u-coordinate
%%%
tag := "rfc-decode"
number := false
%%%

:::::::card
::::::cols
:::::col "rfc" (sections := "5")
> "implementations of X25519 (but not X448) MUST mask the most significant bit in the final byte."

> "Implementations MUST accept non-canonical values and process them as if they had been reduced modulo the field prime."

```
def decodeLittleEndian(b, bits):
    return sum([b[i] << 8*i for i in range((bits+7)/8)])

def decodeUCoordinate(u, bits):
    u_list = [ord(b) for b in u]
    # Ignore any unused bits.
    if bits % 8:
        u_list[-1] &= (1<<(bits%8))-1
    return decodeLittleEndian(u_list, bits)
```

> "Here, the "bits" parameter should be set to 255 for X25519 and 448 for X448"
:::::
:::::col "ref-rust"
{rustItem "tracks/x25519/ref-hacspec/src/lib.rs" "fn decode_point("}

{rustOf "x25519_ref.decode_point"}
:::::
:::::col "ref-lean"
{leanSource "X25519Ref.Funs" "x25519_ref.decode_point"}
:::::
:::::col "real-rust"
{rustOf "curve25519_dalek.backend.serial.u64.field.FieldElement51.from_bytes"}
:::::
:::::col "real-lean"
{leanText "curve25519_dalek.backend.serial.u64.field.FieldElement51.from_bytes"}

{leanText "curve25519_dalek.backend.serial.u64.field.FieldElement51.from_bytes.load8_at"}
:::::
::::::
::::results
{badge "proved"}[proved against the reference]

The reference {name x25519_ref.decode_point}`decode_point` returns $`(u \bmod 2^{255}, 1)` in
the field model ({name X25519Sim.decode_point_spec}`decode_point_spec`). This proves both
MUST rules for the translated reference, under the trusted field model. dalek's decoding
gives the same field element: {name X25519Sim.from_bytes_z}`from_bytes_z`.

{docstring X25519Sim.decodeU}

{docstring X25519Sim.decode_point_spec}

{docstring X25519Sim.from_bytes_z}
::::
:::::::

# The ladder step
%%%
tag := "rfc-step"
number := false
%%%

:::::::card
::::::cols
:::::col "rfc" (sections := "5")
> "All calculations are performed in GF(p), i.e., they are performed modulo p. The constant a24 is (486662 - 2) / 4 = 121665 for curve25519/X25519 and (156326 - 2) / 4 = 39081 for curve448/X448."

```
A = x_2 + z_2
AA = A^2
B = x_2 - z_2
BB = B^2
E = AA - BB
C = x_3 + z_3
D = x_3 - z_3
DA = D * A
CB = C * B
x_3 = (DA + CB)^2
z_3 = x_1 * (DA - CB)^2
x_2 = AA * BB
z_2 = E * (AA + a24 * E)
```

> "(Note that these formulas are slightly different from Montgomery's original paper. Implementations are free to use any correct formulas.)"
:::::
:::::col "ref-rust"
{rustItem "tracks/x25519/ref-hacspec/src/lib.rs" "fn point_add_and_double("}

{rustOf "x25519_ref.point_add_and_double"}
:::::
:::::col "ref-lean"
{leanSource "X25519Ref.Funs" "x25519_ref.point_add_and_double"}
:::::
:::::col "real-rust"
{rustOf "curve25519_dalek.montgomery.differential_add_and_double"}
:::::
:::::col "real-lean"
{leanText "curve25519_dalek.montgomery.differential_add_and_double"}
:::::
::::::
::::results
{badge "proved"}[proved against the reference]

dalek's
{name curve25519_dalek.montgomery.differential_add_and_double}`differential_add_and_double`
and the reference {name x25519_ref.point_add_and_double}`point_add_and_double` compute the
same four coordinates in $`\mathbb{Z}/p`, under limb bounds that carry from one step to the
next. dalek computes $`z_2 = E \cdot (121666\,E + BB)`. The two agree because
$`AA = BB + E`. The {ref "x25519-ladder-step"}[previous chapter] explains the proof.

{docstring X25519Sim.differential_add_and_double_refines_proved}
::::
:::::::

# The ladder
%%%
tag := "rfc-ladder"
number := false
%%%

:::::::card
::::::cols
:::::col "rfc" (sections := "5")
> "To implement the X25519(k, u) and X448(k, u) functions (where k is the scalar and u is the u-coordinate), first decode k and u and then perform the following procedure, which is taken from \[curve25519\] and based on formulas from \[montgomery\]."

```
x_1 = u
x_2 = 1
z_2 = 0
x_3 = u
z_3 = 1
swap = 0

For t = bits-1 down to 0:
    k_t = (k >> t) & 1
    swap ^= k_t
    // Conditional swap; see text below.
    (x_2, x_3) = cswap(swap, x_2, x_3)
    (z_2, z_3) = cswap(swap, z_2, z_3)
    swap = k_t

    A = x_2 + z_2
    AA = A^2
    B = x_2 - z_2
    BB = B^2
    E = AA - BB
    C = x_3 + z_3
    D = x_3 - z_3
    DA = D * A
    CB = C * B
    x_3 = (DA + CB)^2
    z_3 = x_1 * (DA - CB)^2
    x_2 = AA * BB
    z_2 = E * (AA + a24 * E)

// Conditional swap; see text below.
(x_2, x_3) = cswap(swap, x_2, x_3)
(z_2, z_3) = cswap(swap, z_2, z_3)
Return x_2 * (z_2^(p - 2))
```

> "The cswap function SHOULD be implemented in constant time (i.e., independent of the swap argument). For example, this can be done as follows:"

```
cswap(swap, x_2, x_3):
      dummy = mask(swap) AND (x_2 XOR x_3)
      x_2 = x_2 XOR dummy
      x_3 = x_3 XOR dummy
      Return (x_2, x_3)
```

> "Where mask(swap) is the all-1 or all-0 word of the same length as x\_2 and x\_3, computed, e.g., as mask(swap) = 0 - swap."
:::::
:::::col "ref-rust"
{rustItem "tracks/x25519/ref-hacspec/src/lib.rs" "fn swap("}

{rustItem "tracks/x25519/ref-hacspec/src/lib.rs" "fn montgomery_ladder("}

{rustOf "x25519_ref.swap"}

{rustOf "x25519_ref.scalar_bit"}

{rustOf "x25519_ref.ladder_step"}

{rustOf "x25519_ref.ladder_loop"}

{rustOf "x25519_ref.montgomery_ladder"}
:::::
:::::col "ref-lean"
{leanSource "X25519Ref.Funs" "x25519_ref.swap"}

{leanSource "X25519Ref.Funs" "x25519_ref.scalar_bit"}

{leanSource "X25519Ref.Funs" "x25519_ref.ladder_step"}

{leanSource "X25519Ref.Funs" "x25519_ref.ladder_loop"}

{leanSource "X25519Ref.Funs" "x25519_ref.montgomery_ladder"}
:::::
:::::col "real-rust"
{rustOf "curve25519_dalek.montgomery.MontgomeryPoint.mul_clamped"}

{rustOf "curve25519_dalek.Shared1MontgomeryPoint.Insts.CoreOpsArithMulShared0ScalarMontgomeryPoint.mul"}
:::::
:::::col "real-lean"
{leanText "curve25519_dalek.montgomery.MontgomeryPoint.mul_clamped"}

{leanText "curve25519_dalek.Shared1MontgomeryPoint.Insts.CoreOpsArithMulShared0ScalarMontgomeryPoint.mul"}

{leanText "curve25519_dalek.Shared1MontgomeryPoint.Insts.CoreOpsArithMulShared0ScalarMontgomeryPoint.mul_loop"}
:::::
::::::
::::results
{badge "proved"}[proved against the reference]

The reference {name x25519_ref.montgomery_ladder}`montgomery_ladder` runs 256 steps from
bit 255. dalek runs 255 steps from bit 254, with lazy swaps. The two runs agree up to a
nonzero factor on each point if $`u \neq 0`: `ladder_rel` for the loop,
`enc_ladder_extra_step` for the extra step of the reference, and `ladder_zero` for $`u = 0`.
`mul_clamped_refines` puts them together for dalek's `mul_clamped`. The constant-time rule is
a side-channel property, out of scope.

{docstring X25519Sim.mul_clamped_refines}

:::fold "The three ladder theorems"
{docstring X25519Sim.LadderMath.ladder_rel}

{docstring X25519Sim.LadderMath.enc_ladder_extra_step}

{docstring X25519Sim.LadderMath.ladder_zero}
:::
::::
:::::::

# Encoding the result
%%%
tag := "rfc-encode"
number := false
%%%

:::::::card
::::::cols
:::::col "rfc" (sections := "5")
```
Return x_2 * (z_2^(p - 2))
```

> "Finally, encode the resulting value as 32 or 56 bytes in little-endian order. For X25519, the unused, most significant bit MUST be zero."

```
def encodeUCoordinate(u, bits):
    u = u % p
    return ''.join([chr((u >> 8*i) & 0xff)
                    for i in range((bits+7)/8)])
```
:::::
:::::col "ref-rust"
{rustItem "tracks/x25519/ref-hacspec/src/lib.rs" "fn encode_point("}

{rustOf "x25519_ref.encode_point"}
:::::
:::::col "ref-lean"
{leanSource "X25519Ref.Funs" "x25519_ref.encode_point"}
:::::
:::::col "real-rust"
{rustOf "curve25519_dalek.montgomery.ProjectivePoint.as_affine"}

{rustOf "curve25519_dalek.backend.serial.u64.field.FieldElement51.to_bytes"}
:::::
:::::col "real-lean"
{leanText "curve25519_dalek.montgomery.ProjectivePoint.as_affine"}

{leanText "curve25519_dalek.backend.serial.u64.field.FieldElement51.to_bytes"}
:::::
::::::
::::results
{badge "proved"}[proved against the reference]

The reference {name x25519_ref.encode_point}`encode_point` returns the bytes of
$`x \cdot z^{-1}` ({name X25519Sim.encode_point_eq}`encode_point_eq`). dalek's `invert`
computes $`z^{p-2}`, which is $`z^{-1}` with $`0^{-1} = 0`, and `to_bytes` returns the
canonical value, for limbs below $`2^{52}` ({name X25519Sim.as_affine_spec}`as_affine_spec`).
The ladder keeps its limbs below this bound.

{docstring X25519Sim.encode_point_eq}

{docstring X25519Sim.as_affine_spec}
::::
:::::::

# The function X25519(k, u)
%%%
tag := "rfc-x25519"
number := false
%%%

:::::::card
::::::cols
:::::col "rfc" (sections := "5")
> "The functions take a scalar and a u-coordinate as inputs and produce a u-coordinate as output. Although the functions work internally with integers, the inputs and outputs are 32-byte strings (for X25519) or 56-byte strings (for X448) and this specification defines their encoding."

> "To implement the X25519(k, u) and X448(k, u) functions (where k is the scalar and u is the u-coordinate), first decode k and u and then perform the following procedure, which is taken from \[curve25519\] and based on formulas from \[montgomery\]."

> "Finally, encode the resulting value as 32 or 56 bytes in little-endian order. For X25519, the unused, most significant bit MUST be zero."
:::::
:::::col "ref-rust"
{rustItem "tracks/x25519/ref-hacspec/src/lib.rs" "pub fn x25519_scalarmult("}

{rustOf "x25519_ref.x25519_scalarmult"}
:::::
:::::col "ref-lean"
{leanSource "X25519Ref.Funs" "x25519_ref.x25519_scalarmult"}
:::::
:::::col "real-rust"
{rustOf "x25519_dalek.x25519.x25519"}
:::::
:::::col "real-lean"
{leanSource "X25519Dalek.Funs" "x25519_dalek.x25519.x25519"}
:::::
::::::
::::results
{badge "proved"}[proved against the reference]

For all inputs, x25519-dalek's {name x25519_dalek.x25519.x25519}`x25519` returns the bytes of
the reference {name x25519_ref.x25519_scalarmult}`x25519_scalarmult`, with no panic, no
overflow and no divergence.

{docstring X25519Sim.x25519_refines}
::::
:::::::

# The shared secret
%%%
tag := "rfc-shared"
number := false
%%%

:::::::card
::::::cols
:::::col "rfc" (sections := "6.1")
> "Using their generated values and the received input, Alice computes X25519(a, K\_B) and Bob computes X25519(b, K\_A)."

> "Both now share K = X25519(a, X25519(b, 9)) = X25519(b, X25519(a, 9)) as a shared secret."
:::::
:::::col "ref-rust"
{rustItem "tracks/x25519/ref-hacspec/src/lib.rs" "pub fn x25519_scalarmult("}

{rustOf "x25519_ref.x25519_scalarmult"}
:::::
:::::col "ref-lean"
{leanSource "X25519Ref.Funs" "x25519_ref.x25519_scalarmult"}
:::::
:::::col "real-rust"
{rustOf "x25519_dalek.x25519.StaticSecret.diffie_hellman"}

{rustOf "x25519_dalek.x25519.SharedSecret.as_bytes"}

{rustOf "x25519_dalek.x25519.EphemeralSecret.diffie_hellman"}

{rustOf "x25519_dalek.x25519.ReusableSecret.diffie_hellman"}
:::::
:::::col "real-lean"
{leanSource "X25519Dalek.Funs" "x25519_dalek.x25519.StaticSecret.diffie_hellman"}

{leanSource "X25519Dalek.Funs" "x25519_dalek.x25519.SharedSecret.as_bytes"}

{leanSource "X25519Dalek.Funs" "x25519_dalek.x25519.EphemeralSecret.diffie_hellman"}

{leanSource "X25519Dalek.Funs" "x25519_dalek.x25519.ReusableSecret.diffie_hellman"}
:::::
::::::
::::results
{badge "proved"}[proved against the reference]

`diffie_hellman` returns the bytes of `x25519_scalarmult` on each of the three secret types.
The theorem for `StaticSecret` followed by `as_bytes` covers libsignal's agreement call from
the arguments of `diffie_hellman` on. The extraction leaves out the conversion
`PublicKey::from([u8; 32])`. Review shows that it is the identity on the bytes.

{docstring X25519Sim.static_diffie_hellman_as_bytes_refines}

:::fold "The theorems for the three secret types"
{docstring X25519Sim.static_diffie_hellman_refines}

{docstring X25519Sim.ephemeral_diffie_hellman_refines}

{docstring X25519Sim.reusable_diffie_hellman_refines}
:::
::::
:::::::

# The base point 9
%%%
tag := "rfc-basepoint"
number := false
%%%

:::::::card
::::::cols
:::::col "rfc" (sections := "6.1")
> "Alice generates 32 random bytes in a\[0\] to a\[31\] and transmits K\_A = X25519(a, 9) to Bob, where 9 is the u-coordinate of the base point and is encoded as a byte with value 9, followed by 31 zero bytes."
:::::
:::::col "ref-rust"
{rustItem "tracks/x25519/ref-hacspec/src/lib.rs" "pub fn x25519_secret_to_public("}

{rustOf "x25519_ref.x25519_secret_to_public"}
:::::
:::::col "ref-lean"
{leanSource "X25519Ref.Funs" "x25519_ref.x25519_secret_to_public"}
:::::
:::::col "real-rust"
{rustOf "x25519_dalek.x25519.X25519_BASEPOINT_BYTES"}
:::::
:::::col "real-lean"
{leanSource "X25519Dalek.Funs" "x25519_dalek.x25519.X25519_BASEPOINT_BYTES"}
:::::
::::::
::::results
{badge "proved"}[proved against the reference]

dalek's constant `X25519_BASEPOINT_BYTES` is the base point of the reference
({name X25519Sim.basepoint_eq}`basepoint_eq`). `x25519` on it returns the bytes of the
reference {name x25519_ref.x25519_secret_to_public}`x25519_secret_to_public`
({name X25519Sim.x25519_basepoint_refines}`x25519_basepoint_refines`). This covers the bare
`x25519` call, not `PublicKey::from(&secret)`: see the {ref "rfc-public-key"}[next card].

{docstring X25519Sim.basepoint_eq}

{docstring X25519Sim.x25519_basepoint_refines}
::::
:::::::

# The public key of a secret
%%%
tag := "rfc-public-key"
number := false
%%%

:::::::card
::::::cols
:::::col "rfc" (sections := "6.1")
> "Alice generates 32 random bytes in a\[0\] to a\[31\] and transmits K\_A = X25519(a, 9) to Bob, where 9 is the u-coordinate of the base point and is encoded as a byte with value 9, followed by 31 zero bytes."

> "Bob similarly generates 32 random bytes in b\[0\] to b\[31\], computes K\_B = X25519(b, 9), and transmits it to Alice."
:::::
:::::col "ref-rust"
{rustItem "tracks/x25519/ref-hacspec/src/lib.rs" "pub fn x25519_secret_to_public("}

{rustOf "x25519_ref.x25519_secret_to_public"}
:::::
:::::col "ref-lean"
{leanSource "X25519Ref.Funs" "x25519_ref.x25519_secret_to_public"}
:::::
:::::col "real-rust"
{rustItem "tracks/x25519/real-x25519/x25519-dalek/src/x25519.rs" "impl<'a> From<&'a StaticSecret> for PublicKey"}

{rustOf "curve25519_dalek.edwards.EdwardsPoint.mul_base_clamped"}

{rustOf "curve25519_dalek.edwards.EdwardsPoint.to_montgomery"}
:::::
:::::col "real-lean"
:::box "col-none"
Aeneas did not translate `From<&StaticSecret> for PublicKey`.
:::

{leanText "curve25519_dalek.edwards.EdwardsPoint.mul_base_clamped"}

{leanText "curve25519_dalek.edwards.EdwardsPoint.to_montgomery"}
:::::
::::::
::::results
{badge "open"}[open]

No theorem relates `PublicKey::from(&secret)` to the reference. That call goes through
`EdwardsPoint::mul_base_clamped`, not through the ladder. With the feature
`precomputed-tables`, it uses the precomputed base point table. The shared library proves the
table ({name DalekSim.BasepointTable.basepoint_table}`basepoint_table`), after an edit by
`shared/dalek/inline-table.py` that Lean does not check. It also proves a spec of
`to_montgomery`. `mul_base_clamped` has no spec, so no theorem covers this API in track B. The
fork track proves it for curve25519-dalek 5.0.0.

:::fold "The base point table"
{docstring DalekSim.BasepointTable.basepoint_table}
:::
::::
:::::::

# The all-zero check
%%%
tag := "rfc-all-zero"
number := false
%%%

:::::::card
::::::cols
:::::col "rfc" (sections := "6.1, 7")
> "Both now share K = X25519(a, X25519(b, 9)) = X25519(b, X25519(a, 9)) as a shared secret. Both MAY check, without leaking extra information about the value of K, whether K is the all-zero value and abort if so (see below)."

> "The check for the all-zero value results from the fact that the X25519 function produces that value if it operates on an input corresponding to a point with small order, where the order divides the cofactor of the curve (see Section 7). The check may be performed by ORing all the bytes together and checking whether the result is zero, as this eliminates standard side-channels in software implementations."

> "This situation can be detected by checking for the all-zero output, which implementations MAY do, as specified in Section 6."
:::::
:::::col "ref-rust"
:::box "col-none"
hacspec-curve25519 has no function for this part.
:::

{rustOf "x25519_ref.x25519_is_all_zero"}
:::::
:::::col "ref-lean"
{leanSource "X25519Ref.Funs" "x25519_ref.x25519_is_all_zero"}

{leanSource "X25519Ref.Funs" "x25519_ref.x25519_is_all_zero_loop"}
:::::
:::::col "real-rust"
{rustOf "x25519_dalek.x25519.SharedSecret.was_contributory"}

{rustOf "x25519_dalek.curve25519_dalek.traits.IsIdentity.Blanket.is_identity"}
:::::
:::::col "real-lean"
{leanSource "X25519Dalek.Funs" "x25519_dalek.x25519.SharedSecret.was_contributory"}

{leanSource "X25519Dalek.Funs" "x25519_dalek.curve25519_dalek.traits.IsIdentity.Blanket.is_identity"}
:::::
::::::
::::results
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

:::fold "The theorems for the other two secret types"
{docstring X25519Sim.ephemeral_diffie_hellman_was_contributory_refines}

{docstring X25519Sim.reusable_diffie_hellman_was_contributory_refines}
:::
::::
:::::::

# Test vectors
%%%
tag := "rfc-vectors"
number := false
%%%

:::::::card
::::::cols
:::::col "rfc" (sections := "5.2, 6.1")
> "The first is a pair of test vectors for each function that consist of expected outputs for the given inputs. The inputs are generally given as 64 or 112 hexadecimal digits that need to be decoded as 32 or 56 binary bytes before processing."

```
X25519:

Input scalar:
  a546e36bf0527c9d3b16154b82465edd62144c0ac1fc5a18506a2244ba449ac4
Input scalar as a number (base 10):
  31029842492115040904895560451863089656
  472772604678260265531221036453811406496
Input u-coordinate:
  e6db6867583030db3594c1a424b15f7c726624ec26b3353b10a903a6d0ab1c4c
Input u-coordinate as a number (base 10):
  34426434033919594451155107781188821651
  316167215306631574996226621102155684838
Output u-coordinate:
  c3da55379de9c6908e94ea4df28d084f32eccf03491c71f754b4075577a28552
```

> "The second type of test vector consists of the result of calling the function in question a specified number of times. Initially, set k and u to be the following values:"

```
For X25519:
  0900000000000000000000000000000000000000000000000000000000000000
```

> "For each iteration, set k to be the result of calling the function and u to be the old value of k. The final result is the value left in k."

```
X25519:

After one iteration:
    422c8e7a6227d7bca1350b3e2bb7279f7897b87bb6854b783c60e80311ae3079
After 1,000 iterations:
    684cf59ba83309552800ef566f2f4d3c1c3887c49360e3875f2eb94d99532c51
After 1,000,000 iterations:
    7c3911e0ab2586fd864497297e575e6f3bc601c0883c30df5f4dd2d24f665424
```

```
Alice's private key, a:
  77076d0a7318a57d3c16c17251b26645df4c2f87ebc0992ab177fba51db92c2a
Alice's public key, X25519(a, 9):
  8520f0098930a754748b7ddcb43ef75a0dbf3a0d26381af4eba4a98eaa9b4e6a
Bob's private key, b:
  5dab087e624a8a4b79e17f8b83800ee66f3bb1292618b6fd1c2f8b27ff88e0eb
Bob's public key, X25519(b, 9):
  de9edb7d7b7dc1b4d35b61c2ece435373f8343c85b78674dadfc7e146f882b4f
Their shared secret, K:
  4a5d9d5ba4ce2de1728e3bf480350f25e07e21c947d19e3376f09b3c1e161742
```
:::::
:::::col "ref-rust"
:::box "col-none"
hacspec-curve25519 has no tests in this repository.
:::

{rustItem "tracks/x25519/ref-plain/src/lib.rs" "fn rfc7748_5_2_vector1("}
:::::
:::::col "ref-lean"
{sourceLines "tracks/x25519/lean/Sim/RefVectors.lean" "-- RFC 7748 section 5.2, first vector."}
:::::
:::::col "real-rust"
{rustItem "tracks/x25519/real-x25519/x25519-dalek/tests/x25519_tests.rs" "fn rfc7748_ladder_test1_vectorset1("}

{rustItem "tracks/x25519/real-x25519/x25519-dalek/tests/x25519_tests.rs" "fn do_rfc7748_ladder_test1("}
:::::
:::::col "real-lean"
:::box "col-none"
No Lean code runs dalek on the vectors.
:::
:::::
::::::
::::results
{badge "tested"}[tested]

No theorem. The Lean reference runs all vectors of section 6.1, the two pairs of section 5.2
and the iterated test after 1 and 1,000 iterations, with `#guard` in
[`Sim/RefVectors.lean`](https://github.com/Beneficial-AI-Foundation/ref-impl-simulation/blob/main/tracks/x25519/lean/Sim/RefVectors.lean).
The Rust tests of the port run the same vectors. The test after 1,000,000 iterations is an
ignored Rust test, because it runs for hours. The site build runs the `#guard` checks.
::::
:::::::

# Not covered
%%%
tag := "rfc-not-covered"
number := false
%%%

:::::::card
::::::cols
:::::col "rfc" (sections := "4.2, 5.1, 6.1, 6.2, 7")
> "Alice generates 32 random bytes in a\[0\] to a\[31\] and transmits K\_A = X25519(a, 9) to Bob, where 9 is the u-coordinate of the base point and is encoded as a byte with value 9, followed by 31 zero bytes."

> "Alice and Bob can then use a key-derivation function that includes K, K\_A, and K\_B to derive a symmetric key."

> "However, this alone does not prevent all side-channels by itself. It is important that the pattern of memory accesses and jumps not depend on the values of any of the bits of k."

> "The X448 function can be used in an ECDH protocol very much like the X25519 function."
:::::
:::::col "ref-rust"
:::box "col-none"
No code for this part.
:::
:::::
:::::col "ref-lean"
:::box "col-none"
No code for this part.
:::
:::::
:::::col "real-rust"
:::box "col-none"
No code for this part on this page.
:::
:::::
:::::col "real-lean"
:::box "col-none"
No code for this part.
:::
:::::
::::::
::::results
{badge "out"}[out of scope]

No theorem.

* Key generation. The reference does not describe it, and functional refinement cannot
  state that bytes are random.
* Key derivation. Neither program has it. The caller derives the symmetric key.
* Side channels and constant time. Functional refinement says nothing about timing. dalek
  uses `subtle` for constant-time code.
* X448. Neither program has it.
::::
:::::::

# Source of the RFC text
%%%
tag := "rfc-source"
number := false
%%%

The quotes come from RFC 7748, _Elliptic Curves for Security_, by A. Langley, M. Hamburg
and S. Turner, January 2016, an IRTF-stream RFC. Copyright (c) 2016 IETF Trust and the
persons identified as the document authors. The quotes, the pseudocode and the Python code are unchanged,
and each card links to its sections. The Python code comes from the code components of the
RFC (between `<CODE BEGINS>` and `<CODE ENDS>`). Read the
[full text](https://www.rfc-editor.org/rfc/rfc7748) on rfc-editor.org.
