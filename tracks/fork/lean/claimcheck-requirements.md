# claimcheck requirements for the fork track

Two CSV files pair each top-level `*_refines` theorem of this Lake project with an English
requirement, for the claimcheck workflow (`.github/workflows/claimcheck.yml`). claimcheck
back-translates the Lean statement to English without seeing the requirement, and then compares
the two.

- `claimcheck-requirements-x25519.csv`: the 16 theorems of `ForkSim` (X25519 and x25519-dalek).
- `claimcheck-requirements-ristretto.csv`: the 24 theorems of `ForkRistretto` (Ristretto, 6 per build).

The two halves run as separate jobs. probe-lean loads the modules that it extracts into one Lean
environment, and the two references cannot share one: `X25519Ref/TypesExternal.lean` and
`RistrettoRef/TypesExternal.lean` both declare `field.Fe` and the other names of the root
namespace `field`. So one job extracts the libraries `ForkSim`, `X25519Dalek`, `X25519Ref` and
`ForkCommon`, and the other `ForkRistretto`, `RistrettoRef` and `ForkCommon`.

Each requirement quotes the human-written statement of the theorem in the track appendix
(`tracks/fork/appendix.md`), the track README or the theorem's docstring, close to verbatim.
Phrases that the appendix states once for a group of theorems (for example "Each real function
returns without panic, overflow or divergence" in section 8.1, or "the dalek theorems ... for
each build" in section 7.1) are repeated in each row. In the Ristretto rows, only the build and
the limb bound `n` are filled in, as section 7 of the appendix defines them. No requirement adds
intent that these sources do not state.

When a source changes, update its row in the CSV file and this table together.

## Sources (40 rows)

| Theorem | Sources (file:line) |
|---|---|
| `ForkSim.mul_base_clamped_refines` | tracks/fork/appendix.md:40-42<br>tracks/fork/lean/ForkSim/Montgomery.lean:29-30 (docstring), theorem at line 31 |
| `ForkSim.mul_clamped_refines` | tracks/fork/appendix.md:43-45<br>tracks/fork/lean/ForkSim/Montgomery.lean:39-40 (docstring), theorem at line 41 |
| `ForkSim.static_diffie_hellman_refines` | tracks/fork/appendix.md:404-406,410<br>tracks/fork/lean/ForkSim/X25519Dalek.lean:37-38 (docstring), theorem at line 39 |
| `ForkSim.ephemeral_diffie_hellman_refines` | tracks/fork/appendix.md:404-406,410<br>tracks/fork/lean/ForkSim/X25519Dalek.lean:50 (docstring), theorem at line 51 |
| `ForkSim.reusable_diffie_hellman_refines` | tracks/fork/appendix.md:404-406,410<br>tracks/fork/lean/ForkSim/X25519Dalek.lean:44 (docstring), theorem at line 45 |
| `ForkSim.public_key_from_static_refines` | tracks/fork/appendix.md:404-406,411<br>tracks/fork/lean/ForkSim/X25519Dalek.lean:101-102 (docstring), theorem at line 103 |
| `ForkSim.public_key_from_ephemeral_refines` | tracks/fork/appendix.md:404-406,411<br>tracks/fork/lean/ForkSim/X25519Dalek.lean:109 (docstring), theorem at line 110 |
| `ForkSim.public_key_from_reusable_refines` | tracks/fork/appendix.md:404-406,411<br>tracks/fork/lean/ForkSim/X25519Dalek.lean:116 (docstring), theorem at line 117 |
| `ForkSim.x25519_refines` | tracks/fork/appendix.md:404-406,412<br>tracks/fork/lean/ForkSim/X25519Dalek.lean:125-126 (docstring), theorem at line 127 |
| `ForkSim.x25519_basepoint_refines` | tracks/fork/appendix.md:404-406,413<br>tracks/fork/lean/ForkSim/X25519Dalek.lean:144 (docstring), theorem at line 145 |
| `ForkSim.static_diffie_hellman_was_contributory_refines` | tracks/fork/appendix.md:404-406,414<br>tracks/fork/lean/ForkSim/X25519Dalek.lean:409-410 (docstring), theorem at line 411 |
| `ForkSim.ephemeral_diffie_hellman_was_contributory_refines` | tracks/fork/appendix.md:404-406,414<br>tracks/fork/lean/ForkSim/X25519Dalek.lean:409-410 (docstring), theorem at line 411<br>tracks/fork/lean/ForkSim/X25519Dalek.lean:423 (docstring), theorem at line 424 |
| `ForkSim.reusable_diffie_hellman_was_contributory_refines` | tracks/fork/appendix.md:404-406,414<br>tracks/fork/lean/ForkSim/X25519Dalek.lean:409-410 (docstring), theorem at line 411<br>tracks/fork/lean/ForkSim/X25519Dalek.lean:436 (docstring), theorem at line 437 |
| `ForkSim.static_diffie_hellman_as_bytes_refines` | tracks/fork/appendix.md:404-406,415<br>tracks/fork/README.md:15-16,36<br>tracks/fork/lean/ForkSim/X25519Dalek.lean:164-166 (docstring), theorem at line 167 |
| `ForkSim.public_key_from_static_as_bytes_refines` | tracks/fork/appendix.md:404-406,416<br>tracks/fork/README.md:17-18,37<br>tracks/fork/lean/ForkSim/X25519Dalek.lean:176-177 (docstring), theorem at line 178 |
| `ForkSim.ephemeral_diffie_hellman_drop_refines` | tracks/fork/appendix.md:531-534<br>tracks/fork/lean/ForkSim/X25519Dalek.lean:501-505 (docstring), theorem at line 506 |
| `ForkRistretto.«x86_64-tables».decompress_refines` | tracks/fork/appendix.md:189-193,219-224<br>tracks/fork/lean/ForkRistretto/Dalek.lean:233-234 (docstring), theorem at line 235 |
| `ForkRistretto.«x86_64-tables».compress_refines` | tracks/fork/appendix.md:189-193,225-227<br>tracks/fork/README.md:26-28<br>tracks/fork/lean/ForkRistretto/Dalek.lean:242-243 (docstring), theorem at line 244 |
| `ForkRistretto.«x86_64-tables».mul_refines` | tracks/fork/appendix.md:189-193,228-233<br>tracks/fork/README.md:26-28<br>tracks/fork/lean/ForkRistretto/Dalek.lean:250-253 (docstring), theorem at line 254 |
| `ForkRistretto.«x86_64-tables».mul_compress_refines` | tracks/fork/appendix.md:189-193,234-237<br>tracks/fork/README.md:26-28<br>tracks/fork/lean/ForkRistretto/Dalek.lean:266-268 (docstring), theorem at line 269 |
| `ForkRistretto.«x86_64-tables».decompress_mul_compress_refines` | tracks/fork/appendix.md:189-193,238-242<br>tracks/fork/lean/ForkRistretto/Dalek.lean:280-283 (docstring), theorem at line 284 |
| `ForkRistretto.«x86_64-tables».from_bytes_decompress_mul_compress_refines` | tracks/fork/appendix.md:189-193,243-250<br>tracks/fork/lean/ForkRistretto/Dalek.lean:298-301 (docstring), theorem at line 302 |
| `ForkRistretto.«i686-tables».decompress_refines` | tracks/fork/appendix.md:189-193,219-224<br>tracks/fork/lean/ForkRistretto/Dalek.lean:333-334 (docstring), theorem at line 335 |
| `ForkRistretto.«i686-tables».compress_refines` | tracks/fork/appendix.md:189-193,225-227<br>tracks/fork/README.md:26-28<br>tracks/fork/lean/ForkRistretto/Dalek.lean:342-343 (docstring), theorem at line 344 |
| `ForkRistretto.«i686-tables».mul_refines` | tracks/fork/appendix.md:189-193,228-233<br>tracks/fork/README.md:26-28<br>tracks/fork/lean/ForkRistretto/Dalek.lean:350-353 (docstring), theorem at line 354 |
| `ForkRistretto.«i686-tables».mul_compress_refines` | tracks/fork/appendix.md:189-193,234-237<br>tracks/fork/README.md:26-28<br>tracks/fork/lean/ForkRistretto/Dalek.lean:366-368 (docstring), theorem at line 369 |
| `ForkRistretto.«i686-tables».decompress_mul_compress_refines` | tracks/fork/appendix.md:189-193,238-242<br>tracks/fork/lean/ForkRistretto/Dalek.lean:380-383 (docstring), theorem at line 384 |
| `ForkRistretto.«i686-tables».from_bytes_decompress_mul_compress_refines` | tracks/fork/appendix.md:189-193,243-250<br>tracks/fork/lean/ForkRistretto/Dalek.lean:398-401 (docstring), theorem at line 402 |
| `ForkRistretto.«x86_64-no-tables».decompress_refines` | tracks/fork/appendix.md:189-193,219-224<br>tracks/fork/lean/ForkRistretto/Dalek.lean:433-434 (docstring), theorem at line 435 |
| `ForkRistretto.«x86_64-no-tables».compress_refines` | tracks/fork/appendix.md:189-193,225-227<br>tracks/fork/README.md:26-28<br>tracks/fork/lean/ForkRistretto/Dalek.lean:442-443 (docstring), theorem at line 444 |
| `ForkRistretto.«x86_64-no-tables».mul_refines` | tracks/fork/appendix.md:189-193,228-233<br>tracks/fork/README.md:26-28<br>tracks/fork/lean/ForkRistretto/Dalek.lean:450-453 (docstring), theorem at line 454 |
| `ForkRistretto.«x86_64-no-tables».mul_compress_refines` | tracks/fork/appendix.md:189-193,234-237<br>tracks/fork/README.md:26-28<br>tracks/fork/lean/ForkRistretto/Dalek.lean:466-468 (docstring), theorem at line 469 |
| `ForkRistretto.«x86_64-no-tables».decompress_mul_compress_refines` | tracks/fork/appendix.md:189-193,238-242<br>tracks/fork/lean/ForkRistretto/Dalek.lean:480-483 (docstring), theorem at line 484 |
| `ForkRistretto.«x86_64-no-tables».from_bytes_decompress_mul_compress_refines` | tracks/fork/appendix.md:189-193,243-250<br>tracks/fork/lean/ForkRistretto/Dalek.lean:498-501 (docstring), theorem at line 502 |
| `ForkRistretto.«i686-no-tables».decompress_refines` | tracks/fork/appendix.md:189-193,219-224<br>tracks/fork/lean/ForkRistretto/Dalek.lean:533-534 (docstring), theorem at line 535 |
| `ForkRistretto.«i686-no-tables».compress_refines` | tracks/fork/appendix.md:189-193,225-227<br>tracks/fork/README.md:26-28<br>tracks/fork/lean/ForkRistretto/Dalek.lean:542-543 (docstring), theorem at line 544 |
| `ForkRistretto.«i686-no-tables».mul_refines` | tracks/fork/appendix.md:189-193,228-233<br>tracks/fork/README.md:26-28<br>tracks/fork/lean/ForkRistretto/Dalek.lean:550-553 (docstring), theorem at line 554 |
| `ForkRistretto.«i686-no-tables».mul_compress_refines` | tracks/fork/appendix.md:189-193,234-237<br>tracks/fork/README.md:26-28<br>tracks/fork/lean/ForkRistretto/Dalek.lean:566-568 (docstring), theorem at line 569 |
| `ForkRistretto.«i686-no-tables».decompress_mul_compress_refines` | tracks/fork/appendix.md:189-193,238-242<br>tracks/fork/lean/ForkRistretto/Dalek.lean:580-583 (docstring), theorem at line 584 |
| `ForkRistretto.«i686-no-tables».from_bytes_decompress_mul_compress_refines` | tracks/fork/appendix.md:189-193,243-250<br>tracks/fork/lean/ForkRistretto/Dalek.lean:598-601 (docstring), theorem at line 602 |

## Skipped `*_refines` theorems

These theorems are proof steps, not results that the README or the appendix states. They are
not in the CSV.

| Theorem | Where | Why |
|---|---|---|
| `ForkSim.refines_of_asNat` | tracks/fork/lean/ForkSim/X25519Dalek.lean:28-29 (docstring), theorem at line 30 | proof helper: turns a value spec into an equality of results; not a statement about dalek |
| `ForkSim.mul_base_clamped_to_montgomery_refines` | tracks/fork/lean/ForkSim/X25519Dalek.lean:58-59 (docstring), theorem at line 60 | intermediate step of the three `public_key_from_*_refines`, which the appendix states instead |
| `ForkSim.was_contributory_refines` | tracks/fork/lean/ForkSim/X25519Dalek.lean:390-391 (docstring), theorem at line 392 | helper with the premise `x25519_scalarmult k u = ok r`; the three `*_diffie_hellman_was_contributory_refines` state the composition |
| `ForkRistretto.decompress_refines_of` | tracks/fork/lean/ForkRistretto/Dalek.lean:116 (no docstring) | build-generic lemma over the fork's specs given as hypotheses (section `Compose`, described by the comment above it); each build applies it to its own specs |
| `ForkRistretto.compress_refines_of` | tracks/fork/lean/ForkRistretto/Dalek.lean:125 (no docstring) | build-generic lemma over the fork's specs given as hypotheses (section `Compose`, described by the comment above it); each build applies it to its own specs |
| `ForkRistretto.mul_refines_of` | tracks/fork/lean/ForkRistretto/Dalek.lean:134 (no docstring) | build-generic lemma over the fork's specs given as hypotheses (section `Compose`, described by the comment above it); each build applies it to its own specs |
| `ForkRistretto.mul_compress_refines_of` | tracks/fork/lean/ForkRistretto/Dalek.lean:150 (no docstring) | build-generic lemma over the fork's specs given as hypotheses (section `Compose`, described by the comment above it); each build applies it to its own specs |
| `ForkRistretto.decompress_mul_compress_refines_of` | tracks/fork/lean/ForkRistretto/Dalek.lean:168 (no docstring) | build-generic lemma over the fork's specs given as hypotheses (section `Compose`, described by the comment above it); each build applies it to its own specs |
| `ForkRistretto.from_bytes_decompress_mul_compress_refines_of` | tracks/fork/lean/ForkRistretto/Dalek.lean:195 (no docstring) | build-generic lemma over the fork's specs given as hypotheses (section `Compose`, described by the comment above it); each build applies it to its own specs |

Every top-level `*_refines` theorem has human-written English in the appendix or a docstring,
so none is skipped for lack of intent. The `_of` lemmas have no docstring of their own.
