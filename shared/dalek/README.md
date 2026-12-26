# Shared library: curve25519-dalek in Lean

This directory holds one Aeneas extraction of curve25519-dalek and the Lean library built on
it. Track B ([`tracks/x25519`](../../tracks/x25519/README.md)) and track D
([`tracks/ristretto`](../../tracks/ristretto/README.md)) import the library. Their proofs
about the real code use the same Lean definitions.

All paths are relative to `shared/dalek/`.

## 1. Extraction

`extract.sh` runs Charon and Aeneas and applies the hand edits. The script holds the pins:

| Item | Value |
|---|---|
| Rust code | the copy of curve25519-dalek 4.2.0 from `curve25519-dalek-lean-verify` `26d49052`, in `../../tracks/x25519/real-dalek/curve25519-dalek` |
| Backend | serial, 64-bit limbs (`../../tracks/x25519/real-dalek/.cargo/config.toml`) |
| Features | `--no-default-features --features alloc,zeroize,precomputed-tables` |
| Charon | `0.1.343` |
| Aeneas | `nightly-2026.12.17-ab0f217` |
| Rust | `nightly-2026-11-25` (`../../tracks/x25519/real-dalek/rust-toolchain`) |
| Lean | `v4.36.0` |

Charon starts from eleven functions. Track B uses the first four, and track D uses the next
two. Entry points 7 and 8 are the path of the X25519 public key, which multiplies the
basepoint with the precomputed table. Entry points 9 to 11 are the serial variable-base scalar
multiplication and two point operations. The point specs of section 2 cover parts of the last
five. No refinement proof uses them yet:

1. `montgomery::differential_add_and_double`
2. `montgomery::MontgomeryPoint::mul_clamped`
3. `montgomery::MontgomeryPoint::to_bytes`
4. `montgomery::MontgomeryPoint::as_bytes`
5. `ristretto::CompressedRistretto::decompress`
6. `ristretto::RistrettoPoint::compress`
7. `edwards::EdwardsPoint::mul_base_clamped`
8. `edwards::EdwardsPoint::to_montgomery`
9. `backend::serial::scalar_mul::variable_base::mul`
10. `edwards::EdwardsPoint::double`
11. `edwards::EdwardsPoint::as_affine_niels`

Charon cannot start from a method of a trait implementation with generic arguments. So
`EdwardsPoint + EdwardsPoint` (`Add<&EdwardsPoint> for &EdwardsPoint`) is not in the output.

The script writes the clean Aeneas output to `extract/`. It copies `Funs.lean` and
`Types.lean` to `lean/Curve25519Dalek/` and applies three hand edits to the copies:

1. `patches/01-mul-scalar-shadowing.patch`, `patches/02-mul-base-scalar-shadowing.patch` and
   `patches/03-variable-base-mul-scalar-shadowing.patch`. In `MontgomeryPoint::mul`, in
   `EdwardsBasepointTable::mul_base` and in the serial `variable_base::mul`, the parameter
   `scalar` shadows the namespace `scalar`, and Lean does not elaborate the call. The
   headers of the patches give the details.
2. `inline-table.py`. Aeneas writes the basepoint table
   `ED25519_BASEPOINT_TABLE_INNER_DOC_HIDDEN` as 768 monadic binds of
   `FieldElement51::from_limbs`, then `ok` of the 32 x 8 array. The script replaces the
   body with one `ok` of the literal. The two bodies are equal, because `from_limbs` is
   `ok limbs`. The script stops if `from_limbs` has another body, up to the next docstring.
   `Result.bind` is a `partial_fixpoint`, so the binds do not reduce. The edit lets
   `decide +kernel` read the table. A proof by the theorem `bind_ok` does not need the edit,
   but `simp` on the 768 binds exceeds the default limits. As a patch, the edit has more
   than 5,000 lines.

Lean does not check that the edited files are equal to the Aeneas output. The edits are in
the trusted base ([`docs/method.md`](../../docs/method.md#4-trust-accounting), section 4, part 5). `basepoint_table` holds for the table after
`inline-table.py`.

The output has 112 functions and constants, and 20 type and trait declarations. Two of the
types are the closures of `mul_base`. The last five entry points and the feature
`precomputed-tables` do not change the text of any function, constant or type of the first
six. Entry points 9 to 11 add 15 functions and constants and the type
`ProjectiveNielsPoint`, and change no earlier item. They add no external function. Each of these items except `MontgomeryPoint::as_bytes` is also in the earlier
extraction of track B or of track D, with the same text. `as_bytes` came later,
for `SharedSecret::as_bytes` in track B. Its Lean body is `ok self`. The two templates list
15 external functions and the external types `subtle.Choice` and
`core.iter.adapters.filter.Filter`.

Commands, from the repository root, with the Aeneas release in `.aeneas-2026.12.17/`:

```bash
shared/dalek/extract.sh
```

```bash
shared/dalek/extract.sh --check
```

The first command writes `extract/` and the two Lean files. The second command extracts
into a temporary directory and compares the result with the committed files. If they
differ, it fails.
`extract.sh --check-copies` runs neither Charon nor Aeneas. It applies the hand edits to
`extract/` and compares the result with `lean/`.

## 2. Lean library

`lean/` is a Lake package named `dalek` with two libraries. The first is `Curve25519Dalek`:

| File | Source |
|---|---|
| `Funs.lean`, `Types.lean` | `extract/`, with the hand edits of section 1 |
| `FunsExternal.lean` | hand-written definitions of the 15 external functions: 5 of `subtle` and `zeroize` from track B, 6 of `subtle` from track D, plus the loop of the slice `ct_eq` from track D (trusted base: track B appendix, section 6, and track D appendix, section 5), and 4 for the table path: `Iterator::filter`, `Filter::next` (a loop with `partial_fixpoint`, as `find` in `core`), `Rem` on `&usize` and `ConstantTimeEq` on `u16` |
| `TypesExternal.lean` | the type `subtle.Choice`, from `curve25519-dalek-lean-verify`, and `Filter`, a structure of the inner iterator and the predicate, as in `core` |
| `Math/`, `Auxiliary.lean` | `curve25519-dalek-lean-verify` `26d49052`. `Math/Edwards/Curve.lean` keeps the curve parameters `Ed25519` of the upstream file and drops its point type, whose associativity is a `sorry`. In its place it gives the group `Point dEd` of `DalekSim/Edwards.lean` the accessors `x`, `y` and the lemmas `add_x`, `add_y` of the old type. `Math/Edwards/Representation.lean` is the upstream file without the parts on decompression, compression and `AffinePoint`. Its `toPoint` maps each point type into `Point dEd` |
| `Specs/` | the field specs, the point specs and the spec of `Scalar::as_radix_16`. Track B ported the field specs to Aeneas `d119a474` (track B appendix, section 4), and then to `ab0f217`. `Negate.lean` comes from track D and is unchanged from `curve25519-dalek-lean-verify`. The point specs are in `Specs/Backend/Serial/CurveModels/` (the `CompletedPoint`, `ProjectivePoint`, `ProjectiveNielsPoint` and `AffineNielsPoint` operations of entry points 7 to 11), `Specs/Edwards/EdwardsPoint/` (`identity`, `as_projective`, `as_projective_niels`, `as_affine_niels`, `double`, `mul_by_pow_2`, `to_montgomery`) and `Specs/Window/` (`LookupTable<ProjectiveNielsPoint>::from` and `select`). A spec states its result as limb equalities, as relations over `Field51_as_Nat` mod `p`, or through `toPoint` in `Point dEd`. The specs of `add` and `double`, of the conversions `as_extended`, `as_projective` (of `CompletedPoint`) and `as_projective_niels`, of `identity` on `EdwardsPoint` and `ProjectiveNielsPoint`, of `neg` and `conditional_assign` on `ProjectiveNielsPoint`, of `mul_by_pow_2`, and of `from` and `select` use `toPoint`. The specs of `AffineNielsPoint`, `as_affine_niels` and `to_montgomery` do not. `Specs/Axioms.lean` checks with `#guard_msgs` that each of the 41 top-level specs of these files uses the standard axioms only. The spec of `to_montgomery` states that the result `u` is below `p`, that `u ≡ 0` if `Z ≡ Y`, and otherwise that `u Z ≡ u Y + (Z + Y)` mod `p`. It drops the upstream link to the Montgomery curve. `Specs/Subtle.lean` holds the `subtle` lemmas that the upstream `FunsExternal.lean` has next to its definitions. The `AffineNielsPoint` specs do not chain yet: `as_affine_niels` gives `y_plus_x < 2^54`, but `add` needs `y_plus_x < 2^53` and gives no output bounds. The specs of `EdwardsPoint + EdwardsPoint` and of `ProjectiveNielsPoint` subtraction are not ported, because the extraction does not have these functions. `Specs/Scalar/Scalar/AsRadix16.lean` is ported from `curve25519-dalek-lean-verify` (the port note in its header): if byte 31 is at most 127, the 64 digits `d_i` have `Σ d_i 16^i` equal to the scalar value, `-8 ≤ d_i < 8` for `i < 63` and `0 ≤ d_63 ≤ 8`. Upstream states `d_63 ≤ 16`. `mul_base` calls it through `as_radix_2w` with `w = 4`. A clamped scalar and a canonical scalar meet the precondition |

No definition in `FunsExternal.lean` or `TypesExternal.lean` is an axiom. The library does
not contain the relations to the reference programs or the refinement proofs. Those use
the field model of each reference and stay in the `Sim/` directory of each track.

The second library, `DalekSim` (`lean/DalekSim/`), holds the lemmas of the proofs that do
not depend on a reference, in the namespace `DalekSim`:

| File | Content |
|---|---|
| `Bytes.lean` | `U8x32_as_Nat` as base-256 digits (`digits_lt`, `digits_get`, `U8x32_as_Nat_eq`, `byte_lt`, `U8x32_digit`), Horner's rule (`foldr_horner`), clearing bit 255 (`U8x32_mask_top`), the injectivity of `U8x32_as_Nat` (`U8x32_inj`), the value 0 (`U8x32_zero`, `U8x32_eq_zero_iff`) and bytes from digits (`U8x32_of_digits`) |
| `Basic.lean` | the limb bound `Bnd` and `bnd_mono`, and the `Result` lemmas `exists_ok_of_spec` and `eq_ok_of_spec` |
| `Choice.lean` | the slice `ct_eq` of `subtle` on two 32-byte arrays (`ct_eq_loop_u8`, `slice_ct_eq_arr`), and `to_bytes` and the field `ct_eq` over `Field51_as_Nat` mod `p` (`to_bytes_mod`, `fe_ct_eq_mod`). Track D wrote the slice lemmas. Both tracks use them |
| `Edwards.lean` | the group law of the Edwards curve `-x² + y² = 1 + d x² y²` over a field where `2 ≠ 0`, `-1` is a square and `d` is not (class `Complete`): the denominators of the unified addition are never 0, the sum is on the curve, associativity (`add_assoc'`), the group `Point d` with `nsmul` lemmas that a proof of a ladder or of a table of multiples can use, and the instance for edwards25519. `Point d` is a new type. It does not replace `Edwards.Point Ed25519` of curve25519-dalek-lean-verify, and a proof that uses that type still depends on the `sorry` in `add_assoc_Ed25519`. The lemmas do not relate scalar multiplication to the Montgomery ladder, to clamped scalars or to the prime-order subgroup. `dEd` is the parameter `d` as an element of `ZMod p`, with `dEd_not_square` and `dEd_rel` (`121666 d = -121665`), which track B uses in `Sim/EdwardsBridge.lean`. The certificates of the polynomial identities come from Singular, through `tools/edwards-assoc/gen.py`. `linear_combination` checks them, so the script is not trusted |
| `BasepointTable.lean` | the basepoint table `ED25519_BASEPOINT_TABLE` (`basepoint_table`): entry `j` of row `i` encodes `[(j + 1) 256^i] B` in the group `Point dEd` of `Edwards.lean` (`Encodes`): every limb is below `2^52`, and the three field elements are `(y + x, y - x, 2 d x y)` over `Field51_as_Nat` mod `p`. `B` is the point with `y = 4/5` and an even `x` (`B_y`, `Bx_even`). It maps to the X25519 base point `u = (1 + y) / (1 - y) = 9` (`B_u`). The kernel checks the table with `decide +kernel` in about 3 s: the limb bounds and `xy2d` of each entry, the additions within a row, and the 8 doublings from one row to the next. The doublings go through the witness points of `BasepointTableData.lean`, which `tools/basepoint-table/gen.py` writes. The kernel checks every doubling, so the script is not trusted. Standard axioms only. The theorem holds for the table after `inline-table.py` (section 1) |

Tracks B and D open the namespace `DalekSim` in their proofs.

The package requires Aeneas from `lean/aeneas-backend` and PrimeCert from `lean/primecert`.
`scripts/fetch-upstreams.sh` creates both. The two tracks require `dalek` and get Aeneas
and PrimeCert through it. Their lakefiles also set `packagesDir` to
`lean/.lake/packages`, so the library and the two tracks use one copy of Mathlib and of
the other packages. Thus a build of either track writes to the same build directories.
`check.sh` of each track takes a lock (`flock`) on `lean/.lake/check.lock`, so that two
checks do not build at the same time. If `flock` is not installed, the script stops with an
error. `shared/dalek/check.sh` takes no lock, because the tracks call it while they hold
the lock. If you run it, or `lake build`, by hand, do not run a check of a track at the same
time.

## 3. Checks

`check.sh` runs `extract.sh --check-copies`, `lake build` in `lean/` and
`scripts/check-short-names.py` on `lean/Curve25519Dalek/*.lean`. With
`REPLAY_EXTRACTION=1`, it runs `extract.sh --check` in place of `--check-copies`. The
`check.sh` of track B and of track D run it first.
