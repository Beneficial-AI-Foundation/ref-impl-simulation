# Docs site

This folder builds the documentation site of the repository with
[Verso](https://github.com/leanprover/verso). For now, the site covers track B (X25519) and
track C (HPKE):

1. `RefImplSite/Contents.lean` is the first page: the method post. Its sections use the
   block `heading` (`RefImplSite/Heading.lean`), so that they stay on the first page. It
   also has one placeholder chapter for each track that has no chapter yet.
2. `RefImplSite/X25519.lean` is the chapter "X25519". Its sections also use the block
   `heading`, so that they stay on one page.
3. `RefImplSite/Rfc7748.lean` is the subchapter "RFC 7748 and the Lean proofs" of the
   chapter "X25519". It goes through
   the X25519 part of RFC 7748. Each card has five foldable columns: the RFC text, the
   reference in Rust (the hacspec file and its plain-Rust port), its Aeneas translation,
   the dalek function in Rust and its Aeneas translation. Below them, the card shows the
   theorems that relate the reference and dalek, with a status badge.
4. `RefImplSite/Hpke.lean` is the chapter "HPKE". Its sections use the block `heading`.
5. `RefImplSite/Rfc9180.lean` is the subchapter "RFC 9180 and the Lean proofs" of the
   chapter "HPKE". Its cards have the same five columns, for RFC 9180, the hpke-spec fork at
   commit `50f1ca61` and hpke-rs at commit `e1a4b12d`. The page sets
   `set_option refImplSite.cards "hpke"`, which selects the RFC and the column titles
   (`cardSet` in `RefImplSite/Card.lean`).

The site imports track B. `{docstring}` and `{name}` show the real declarations, with their
types on hover. If a name is wrong, the build fails. The site does not import track C,
because track C builds on Lean `v4.36.0` and the site on Lean `v4.31.0`. The HPKE chapters
read the Lean files of track C as text, with the commands `leanDecl`, `leanStmt` and
`rustOfLean` below. Their Lean code has no hover.

`RefImplSite/Card.lean` defines the blocks of the site (`card`, `cols`, `col`, `results`,
`colBar`, `rfc`, `fold`, `box`), the role `badge`, the style sheet and the script that folds
the columns. The columns of a card must contain only text and code copied from the sources.

The code in the columns is read from the files when the site builds, so it cannot drift.
Each command fails the build if it does not find the code:

1. `{rustItem "path" "start"}` (`RefImplSite/Extract.lean`) shows the Rust item whose first
   line starts with `start`, up to its closing brace.
2. `{rustOf "lean.name"}` shows the Rust function that Aeneas translated to the Lean
   definition `lean.name`. It reads the file and the lines from the `Source:` line of the
   Aeneas docstring.
3. `{leanSource "Module" "name"}` (`RefImplSite/Source.lean`) shows the full source of a
   definition, with highlighting and hovers. It reads the file that
   `lake build +Module:highlighted` writes, and `build.sh` runs that command for
   `X25519Ref.Funs` and `X25519Dalek.Funs`.
4. `{leanText "lean.name"}` shows the source of a definition as plain text. The chapter uses
   it for `Curve25519Dalek.Funs`, because the highlighting of that module takes more than
   10 minutes to build.
5. `{sourceLines "path" "start"}` shows the lines of a file from the line that starts with
   `start` to the next empty line.
6. `{leanDecl "path" "start"}` shows the Lean declaration of a file whose first line starts
   with `start`, with its doc comment. For a theorem, it shows the statement without the
   proof. `{leanStmt "path" "start"}` shows the same without the doc comment.
7. `{rustOfLean "path" "start"}` shows the Rust function that Aeneas translated to the Lean
   definition of a file of track C whose first line starts with `start`. It reads the
   `Source:` line of the doc comment. The hpke-spec code comes from the clone
   `tracks/hpke/hpke-spec/` that `bootstrap.sh` makes, and links to the fork on GitHub.

`{statement "Lean.name"}` (`RefImplSite/Extract.lean`) shows the statement of a theorem in
the box of `{docstring}`, without the docstring. The cards use it for their results.

`{definition "Lean.name"}` shows the same box for a definition, with the source text of the
definition inside. The section "Definitions used by the results" uses it for the definitions
that several results share. The names in the theorem statements link to these boxes.

Each piece of code has a caption with its crate and version or its Lean module, its file and
its lines, and a link to the file on GitHub.

Lake does not track the files that these commands read. So `build.sh` removes the trace of
the chapter before `lake build`, and the chapter builds again each time.

## Badges

The badges name the claim of a card:

1. `proved`: a Lean theorem relates the Aeneas translations of the implementation
   (x25519-dalek or hpke-rs) and of the reference. On some HPKE cards, the step is proved
   only inside a larger theorem, or two lemmas, one per translation, give its two results.
   That the reference matches the RFC rests on review. Tests also run both references on
   the RFC vectors.
2. `tested`: tests run the reference on the RFC vectors.
3. `open`: no theorem covers the code.
4. `out`: functional refinement cannot state it, or neither program has it.

## Build

The site uses Lean `v4.31.0` and the Lake packages of `shared/dalek/lean`, like track B.

1. Run `site/bootstrap.sh` once. It creates `shared/dalek/lean/aeneas-backend` from the
   Aeneas release, and `shared/dalek/lean/primecert` and the hpke-spec clone
   `tracks/hpke/hpke-spec` at the recorded commits.
2. In `site/`, run `lake exe cache get` to download Mathlib.
3. Run `site/build.sh`. It builds the shared library, track B, its checks and the site, and
   renders the site to `site/_out/html-multi`.

`build.sh` takes the lock of the track checks (`shared/dalek/lean/.lake/check.lock`),
because the site writes to the same build folders as tracks B and D.

The figures are TikZ files in `site/figures/`. `build.sh` copies their SVG files into the
output. If you change a `.tex` file, run `site/figures/build.sh` to make the SVG files
again. That script needs `lualatex` and `pdftocairo`.

To view the site, serve the output folder:

```bash
python3 -m http.server 8765 --directory site/_out/html-multi
```

`scripts/check-links.py` checks the links and images of the output.

`scripts/check-rfc-chapter.py` checks the cards of the RFC 7748 and RFC 9180 chapters. Each
card has the five columns in order. Every quote and code block in an RFC column occurs in the
text of the RFC (`rfc7748.txt`, `rfc9180.txt`), and code blocks keep their indentation. The
other columns hold only extraction commands and one-line notes. `build.sh` runs it first.

## CI

`.github/workflows/docs.yml` builds the site for each pull request to `main` that touches
`site/`, `tracks/x25519/`, the Lean, shim or hpke-rs folders of `tracks/hpke/`,
`shared/dalek/lean/` or the workflow. It deploys the site to GitHub Pages from
`main`. It caches the build folders of the project packages, not Mathlib, which
comes from `lake exe cache get`.
