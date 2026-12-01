import VersoManual
import RefImplSite.Card
import RefImplSite.X25519
import RefImplSite.Rfc7748

/-! The root of the site: the front page and the two chapters. -/

open Verso.Genre Manual
open Verso.Genre.Manual.InlineLean
open RefImplSite

set_option doc.verso true
set_option linter.hashCommand false

#doc (Manual) "Reference-to-real simulation through Aeneas" =>
%%%
authors := ["Beneficial AI Foundation"]
shortTitle := "Reference-to-real simulation"
%%%

:::box "site-lead"
Does the X25519 code that ships compute what the RFC reference computes? For x25519-dalek
2.0.1, Lean says yes. For every 32-byte scalar and u-coordinate, `x25519` and
`diffie_hellman` return the same bytes as a reference port of RFC 7748, with no panic, no
overflow and no divergence.
:::

Aeneas translates Rust programs to Lean. This site shows one track of the
[ref-impl-simulation](https://github.com/Beneficial-AI-Foundation/ref-impl-simulation)
repository: track B, X25519 in x25519-dalek on curve25519-dalek. The Lean on these pages is
the code of the track, checked when the site is built. Hover over a Lean name to see its
type.

::::::box "site-tiles"
:::box "site-tile"
{ref "x25519"}[Full refinement of X25519]

What the theorems state, how the proof follows the call path, and what the theorems trust.
:::
:::box "site-tile"
{ref "rfc7748"}[RFC 7748 and the Lean proofs]

Each part of RFC 7748, next to the Lean definitions and theorems for it, with its status.
:::
::::::

The method behind the tracks is in the post
[Does the shipped code compute what the RFC reference computes?](https://github.com/Beneficial-AI-Foundation/ref-impl-simulation/blob/main/blog/refinement-through-aeneas.md).
The other tracks, ChaCha20, HPKE, Ristretto and the fork track for the libsignal versions,
are in the [repository](https://github.com/Beneficial-AI-Foundation/ref-impl-simulation).

{include 0 RefImplSite.X25519}

{include 0 RefImplSite.Rfc7748}
