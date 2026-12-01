# Docs site

This folder builds the documentation site of the repository with
[Verso](https://github.com/leanprover/verso). For now, the site covers track B (X25519):

1. `RefImplSite/Contents.lean` is the first page: the method post. It is the canonical
   text of `blog/refinement-through-aeneas.md`. Its sections use the block `heading`
   (`RefImplSite/Heading.lean`), so that they stay on the first page.
2. `RefImplSite/X25519.lean` is the chapter "Full refinement of X25519". It is the
   canonical text of the post `blog/x25519-full-refinement.md`. Change the chapter first.
3. `RefImplSite/Rfc7748.lean` is the chapter "RFC 7748 and the Lean proofs". It goes through
   the X25519 part of RFC 7748. Each card shows a part of the RFC next to the Lean
   declarations of track B, with a status badge.

The site imports track B. `{docstring}` and `{name}` show the real declarations, with their
types on hover. If a name is wrong, the build fails.

`RefImplSite/Card.lean` defines the blocks of the site (`card`, `rfc`, `formal`, `fold`,
`box`), the role `badge` and the style sheet.

`{leanSource "Module" "name"}` (`RefImplSite/Source.lean`) shows the full source of a
definition, with highlighting and hovers. It reads the file that
`lake build +Module:highlighted` writes, and `build.sh` runs that command for
`X25519Ref.Funs` and `X25519Dalek.Funs`. The RFC 7748 chapter uses it to show the bodies of
the reference functions. The definitions of `Curve25519Dalek.Funs` show only their
signature, because the extraction of that module takes more than 10 minutes.

## Badges

The badges name the claim of a card:

1. `proved`: a Lean theorem relates x25519-dalek to the reference. That the reference
   matches the RFC rests on review and tests.
2. `tested`: tests run the reference on the RFC vectors.
3. `open`: no theorem covers the code.
4. `out`: functional refinement cannot state it, or neither program has it.

## Build

The site uses Lean `v4.31.0` and the Lake packages of `shared/dalek/lean`, like track B.

1. Run `site/bootstrap.sh` once. It creates `shared/dalek/lean/aeneas-backend` from the
   Aeneas release and `shared/dalek/lean/primecert` at the recorded commit.
2. In `site/`, run `lake exe cache get` to download Mathlib.
3. Run `site/build.sh`. It builds the shared library, track B, its checks and the site,
   and renders the site to `site/_out/html-multi`.

`build.sh` takes the lock of the track checks (`shared/dalek/lean/.lake/check.lock`),
because the site writes to the same build folders as tracks B and D.

To view the site, serve the output folder:

```bash
python3 -m http.server 8765 --directory site/_out/html-multi
```

`scripts/check-links.py` checks the links and images of the output.

## CI

`.github/workflows/docs.yml` builds the site for each pull request to `main` that touches
`site/`, `blog/figures/`, `tracks/x25519/lean/`, `shared/dalek/lean/` or the workflow. It deploys the site to GitHub Pages from
`main`. It caches the build folders of the project packages, not Mathlib, which
comes from `lake exe cache get`.
