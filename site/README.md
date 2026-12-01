# Docs site

This folder builds the documentation site of the repository with
[Verso](https://github.com/leanprover/verso). For now, the site covers track B (X25519):

1. The front page is the first section of the top `README.md`.
2. The method is the post `blog/refinement-through-aeneas.md`.
3. Track B is `tracks/x25519/README.md`, the post `blog/x25519-full-refinement.md` and
   `tracks/x25519/appendix.md`.

The Markdown files are the source of the text. `Main.lean` reads them when the site is
rendered, so a change to them needs no change here. The links between these files become
links inside the site. Links to other files go to GitHub at the commit of the build.

## Side-by-side cards

A side-by-side card shows one requirement of an RFC next to the Lean declarations for it.
The table in section 3 of `tracks/x25519/appendix.md` is shown as cards.
`cards/x25519.toml` gives, for each row of that table, the RFC sections and the Lean names.
`scripts/resolve-cards.py` finds each name in the Lean files, and fails if a name is
missing or not unique, or if the rows do not match the table. The left side of a card
links to the RFC section on rfc-editor.org. The right side shows the docstring and the
statement of each declaration, with a link to its lines on GitHub.

The site does not import the Lean code of the tracks. It shows the statements as source
text, and it does not build Mathlib or the dalek translation.

## Build

The site uses Lean `v4.31.0`, the version of track B. Run from the repository root:

```bash
site/build.sh
```

The output is in `site/_out/html-multi`. `site/build.sh --rev <commit>` makes the GitHub
links use another commit. The default is `git rev-parse HEAD`.

To view the site, serve the output folder:

```bash
python3 -m http.server 8765 --directory site/_out/html-multi
```

The workflow `.github/workflows/docs.yml` builds the site for each pull request and
deploys it to GitHub Pages from `main`.

## Add a track

1. Add its Markdown files to `docs` in `Main.lean`, and add their parts in `site`.
2. If the track has an RFC table, add a TOML file in `cards/`. `build.sh` reads all files
   in `cards/`.

A track on another Lean version needs no change of the site version, because the site
does not import the track.
