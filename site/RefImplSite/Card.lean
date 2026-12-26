import VersoManual

/-! Blocks and inlines for the site: cards with five foldable columns, folds and status badges.
The site style sheet and the script of the columns are attached to the card block. -/

open Lean (Json ToJson FromJson)
open Verso Doc Elab ArgParse
open Verso.Genre (Manual)
open Verso.Genre.Manual
open Verso.Output (Html)

/-- The set of cards of a page: `x25519` (the default) or `hpke`. It selects the RFC and the
titles of the five columns. A page sets it with `set_option refImplSite.cards "hpke"`. -/
register_option refImplSite.cards : String := {
  defValue := "x25519"
  descr := "The set of cards of the page: x25519 or hpke"
}

namespace RefImplSite

/-- The style sheet of the site. -/
def siteCss : String := r#"
:root {
  --site-accent: #3b5bdb;
  --site-rfc: #8a5a00;
  --site-rfc-bg: #fffaf0;
  --site-lean-bg: #f7f8fc;
  --site-border: #dde1ea;
}
/* Wider pages than the Verso default of 47rem. Pages with cards get most of the window,
   because each card has five columns. */
html:root { --verso-content-max-width: 66rem; }
main:has(.rfc-card) { --verso-content-max-width: 92rem; }
/* On those pages, the text outside the cards keeps the normal width. */
main:has(.rfc-card) section > p, main:has(.rfc-card) section > ul,
main:has(.rfc-card) section > ol { max-width: 66rem; }
body { font-family: "Inter", "Source Sans 3", system-ui, -apple-system, "Segoe UI", sans-serif; }
main p, main li { line-height: 1.6; }
main img { display: block; max-width: 100%; margin: 1.5em auto; }
/* The figures. Each figure is zoomed so that its main text has the size of the body
   text (16px). At natural size, 1pt of the SVG is 4/3 px, so text of F pt needs the zoom
   12 / F. The main text is \small (9pt) in figures 1 and 2, \scriptsize (7pt) in figures 3
   to 5 and in the X25519 ladder, and \scriptsize in DejaVu Sans Mono at scale 0.9 (6.3pt) in
   the X25519 call trees and ladder step and in the HPKE call trees (figures/style.tex). The
   percentage max-width resolves in zoomed units, so it keeps a figure within the text width. */
main img[src^="figures/"] { max-width: 100%; }
main img[src="figures/fig1-setting.svg"], main img[src="figures/fig2-pipeline.svg"] {
  zoom: 1.333; }
main img[src="figures/fig3-square.svg"], main img[src="figures/fig4-lockstep.svg"],
main img[src="figures/fig5-layers.svg"], main img[src="figures/x25519-fig3-ladder.svg"] {
  zoom: 1.714; }
main img[src="figures/x25519-fig1-calltree.svg"], main img[src="figures/x25519-fig2-step.svg"],
main img[src="figures/hpke-fig1-calltree.svg"],
main img[src="figures/hpke-fig2-open-calltree.svg"] {
  zoom: 1.905; }

/* Lead paragraph and chapter links of the front page. */
.site-lead { font-size: 1.12em; color: #333; border-left: 4px solid var(--site-accent);
  padding: 0.2em 0 0.2em 1em; margin: 1.2em 0; }
.site-tiles { display: grid; grid-template-columns: repeat(auto-fit, minmax(16rem, 1fr));
  gap: 1rem; margin: 1.5em 0; }
.site-tile { border: 1px solid var(--site-border); border-radius: 10px; padding: 0.4em 1.2em;
  background: #fff; box-shadow: 0 1px 2px rgba(0,0,0,0.04); }
.site-tile:hover { border-color: var(--site-accent); }
.site-tile p:first-child { font-weight: 600; font-size: 1.1em; }

/* Cards with five foldable columns: the RFC, the reference in Rust and in Lean, dalek in Rust
   and in Lean. Open columns share the width. A folded column is a narrow strip. */
.rfc-card { border: 1px solid var(--site-border); border-radius: 10px; overflow: hidden;
  margin: 1em 0 1.5em; box-shadow: 0 1px 3px rgba(0,0,0,0.05); background: #fff; }
.cols { display: flex; align-items: stretch; border-bottom: 1px solid var(--site-border); }
.col { --col-fg: #555; --col-bg: #fff; flex: 1 1 0; min-width: 0; display: flex;
  flex-direction: column; background: var(--col-bg);
  border-right: 1px solid var(--site-border); }
.col:last-child { border-right: none; }
.col-rfc { --col-fg: var(--site-rfc); --col-bg: var(--site-rfc-bg); }
.col-ref-rust, .col-ref-lean { --col-fg: #0b7285; }
.col-real-rust, .col-real-lean { --col-fg: #6741d9; }
.col-ref-lean, .col-real-lean { --col-bg: var(--site-lean-bg); }
.col-head { all: unset; box-sizing: border-box; display: flex; align-items: center;
  gap: 0.45em; width: 100%; padding: 0.5em 0.8em; cursor: pointer; font-size: 0.78em;
  font-weight: 700; text-transform: uppercase; letter-spacing: 0.05em; color: var(--col-fg);
  border-bottom: 1px solid var(--site-border); }
.col-head:hover { background: rgba(0,0,0,0.03); }
.col-head:focus-visible { outline: 2px solid var(--site-accent); outline-offset: -2px; }
.col-dot { width: 0.65em; height: 0.65em; border-radius: 50%; background: var(--col-fg);
  flex: none; }
.col-toggle { margin-left: auto; font-size: 1.25em; line-height: 1; font-weight: 400; }
.col-toggle::before { content: "−"; }
.col.folded .col-toggle::before { content: "+"; }
.col-sub { font-size: 0.78em; color: #555; padding: 0.4em 1em 0; }
.col-sub a { margin-right: 0.5em; }
.col-body { padding: 0.3em 1em 0.8em; max-height: 46rem; overflow: auto; }
.col-body blockquote { margin: 0.6em 0; padding: 0.1em 0 0.1em 0.9em;
  border-left: 3px solid #e2c48a; color: #3d3d3d; }
.col-body pre { font-size: 0.8em; white-space: pre-wrap; overflow-x: auto; }
/* The highlighted Lean of {leanSource} has the size of the other code and wraps. */
.col-body code.hl.lean.block { font-size: 0.8em; white-space: pre-wrap; }
.col.folded { flex: 0 0 2.3rem; }
.col.folded .col-sub, .col.folded .col-body { display: none; }
.col.folded .col-head { writing-mode: vertical-rl; height: 100%; min-height: 9rem;
  padding: 0.7em 0; justify-content: flex-start; border-bottom: none; }
.col.folded .col-toggle { order: -1; margin: 0 0 0.3em; }
/* A note that a column has no code for this part. */
.col-none { font-style: italic; color: #666; margin: 0.8em 0; }
/* The source of a piece of code: crate or module, file and lines. */
figure.src { margin: 0.6em 0 1em; }
figure.src figcaption { font-size: 0.75em; color: #666; margin-bottom: 0.25em;
  overflow-wrap: anywhere; }
figure.src figcaption a { color: inherit; text-decoration: none;
  border-bottom: 1px dotted #999; }
pre.src-code .cm { color: #7a7f87; }
pre.src-code { background: #fff; border: 1px solid var(--site-border); border-radius: 6px;
  padding: 0.5em 0.7em; margin: 0; line-height: 1.45; }
/* The results under the columns. */
.card-results { padding: 0.5em 1.1em 0.9em; }
.side-label { font-size: 0.78em; font-weight: 700; text-transform: uppercase;
  letter-spacing: 0.06em; margin: 0.3em 0 0.6em; color: #2b8a3e; }
/* Lean signatures wrap inside the cards and the folds instead of scrolling. */
.rfc-card .namedocs pre.signature, details.site-fold .namedocs pre.signature {
  white-space: pre-wrap; overflow-x: visible; }
/* The buttons that fold or expand a column in all cards. */
.col-bar { display: flex; flex-wrap: wrap; gap: 0.4em; align-items: center; font-size: 0.88em;
  margin: 1em 0; }
.col-bar button { border: 1px solid var(--site-border); background: #fff; color: #333;
  border-radius: 999px; padding: 0.2em 0.9em; cursor: pointer; font: inherit; }
.col-bar button[aria-pressed="true"] { background: #e7ecff; border-color: var(--site-accent); }
/* When the content area, not the window, is narrow, the columns stack. A folded column is
   one line. Verso makes <main> a container named main. */
@container main (width < 52rem) {
  .cols { flex-direction: column; }
  .col { border-right: none; border-bottom: 1px solid var(--site-border); }
  .col:last-child { border-bottom: none; }
  .col.folded { flex: none; }
  .col.folded .col-head { writing-mode: horizontal-tb; height: auto; min-height: 0;
    padding: 0.5em 0.8em; }
  .col.folded .col-toggle { order: 0; margin: 0 0 0 auto; }
  .col-body { max-height: none; }
}

/* The two-sided card of the first page: RFC text on the left, code on the right
   (`:::rfc` and `:::impl`). */
.rfc-card:has(> .rfc-side) { display: grid;
  grid-template-columns: minmax(0, 2fr) minmax(0, 3fr); }
.rfc-side, .lean-side { padding: 0.6em 1.1em 0.9em; min-width: 0; }
.rfc-side { background: var(--site-rfc-bg); border-right: 1px solid var(--site-border); }
.lean-side { background: var(--site-lean-bg); }
.rfc-side .side-label { color: var(--site-rfc); }
.lean-side .side-label { color: var(--site-accent); }
.side-label a { font-weight: 600; text-transform: none; letter-spacing: 0; margin-left: 0.5em; }
.rfc-side blockquote { margin: 0.6em 0; padding: 0.1em 0 0.1em 0.9em;
  border-left: 3px solid #e2c48a; color: #3d3d3d; }
.rfc-side pre, .lean-side pre { font-size: 0.85em; white-space: pre-wrap; overflow-x: auto; }
@container main (width < 52rem) {
  .rfc-card:has(> .rfc-side) { grid-template-columns: minmax(0, 1fr); }
  .rfc-side { border-right: none; border-bottom: 1px solid var(--site-border); }
}

/* Folds for Lean declarations. */
details.site-fold { margin: 0.6em 0; border: 1px solid var(--site-border); border-radius: 6px;
  background: #fff; }
details.site-fold > summary { cursor: pointer; padding: 0.35em 0.8em; font-size: 0.92em;
  color: #444; }
details.site-fold[open] > summary { border-bottom: 1px solid var(--site-border); }
details.site-fold > .site-fold-body { padding: 0 0.8em 0.4em; }

/* Status badges. */
.badge { display: inline-block; font-size: 0.8em; font-weight: 600; padding: 0.1em 0.6em;
  border-radius: 999px; white-space: nowrap; vertical-align: 0.05em; }
.badge-proved { background: #d3f9d8; color: #1b5e20; }
.badge-tested { background: #d0ebff; color: #0b4a7d; }
.badge-open { background: #fff3bf; color: #6b4e00; }
.badge-out { background: #eceef2; color: #444; }

/* Wide tables scroll on their own. */
table.tabular { display: block; overflow-x: auto; max-width: 100%; }
"#

/-- The script of the columns: a click on the head of a column folds or expands it, and a
button of the bar does this for one column in all cards. -/
def colsJs : String := r##"
(function () {
  function sync() {
    document.querySelectorAll('.col-bar button[data-col]').forEach(function (b) {
      var cs = document.querySelectorAll('.col[data-col="' + b.dataset.col + '"]');
      var open = Array.prototype.every.call(cs, function (c) { return !c.classList.contains('folded'); });
      b.setAttribute('aria-pressed', open ? 'true' : 'false');
    });
  }
  function set(c, open) {
    c.classList.toggle('folded', !open);
    c.querySelector('.col-head').setAttribute('aria-expanded', open ? 'true' : 'false');
  }
  function init() {
    document.querySelectorAll('.col-head').forEach(function (h) {
      h.addEventListener('click', function () {
        var c = h.closest('.col');
        set(c, c.classList.contains('folded'));
        sync();
      });
    });
    document.querySelectorAll('.col-bar button[data-col]').forEach(function (b) {
      b.addEventListener('click', function () {
        var cs = document.querySelectorAll('.col[data-col="' + b.dataset.col + '"]');
        var open = Array.prototype.some.call(cs, function (c) { return c.classList.contains('folded'); });
        cs.forEach(function (c) { set(c, open); });
        sync();
      });
    });
    sync();
  }
  if (document.readyState === 'loading') document.addEventListener('DOMContentLoaded', init);
  else init();
})();
"##

/-- The five columns of the X25519 cards: kind, title, the text under the title, and whether
the column is open when the page loads. -/
def colKindsX25519 : List (String × String × String × Bool) := [
  ("rfc", "RFC 7748", "", true),
  ("ref-rust", "Reference · Rust", "hacspec-curve25519 (ref-hacspec) and its port to plain Rust, x25519-ref (ref-plain), the input of Aeneas", true),
  ("ref-lean", "Reference · Lean", "Aeneas translation of x25519-ref, module X25519Ref.Funs, and the Lean tests that run it", false),
  ("real-rust", "dalek · Rust", "x25519-dalek 2.0.1 and curve25519-dalek 4.2.0 as edited for extraction", true),
  ("real-lean", "dalek · Lean", "Aeneas translation: modules X25519Dalek.Funs and Curve25519Dalek.Funs", false)
]

/-- The five columns of the HPKE cards. The reference Rust column shows the hpke-spec fork at
the commit that track C pins. -/
def colKindsHpke : List (String × String × String × Bool) := [
  ("rfc", "RFC 9180", "", true),
  ("ref-rust", "Reference · Rust", "the hpke-spec fork at commit 50f1ca61, and in the KDF, DH and AEAD cards the signature in the shim of its crypto library (shim/hacspec_cryptolib)", true),
  ("ref-lean", "Reference · Lean", "Aeneas translation of hpke-spec behind the shim (module Ref.Funs), and the hand-written model of its crypto library (module Ref.FunsExternal)", false),
  ("real-rust", "hpke-rs · Rust", "hpke-rs and hpke-rs-crypto at commit e1a4b12d (manifest version 0.6.1), with two edits for extraction", true),
  ("real-lean", "hpke-rs · Lean", "Aeneas translation: module Real.Funs", false)
]

/-- The RFC number and the columns of a set of cards: `x25519` (RFC 7748) or `hpke`
(RFC 9180). -/
def cardSet : String → Nat × List (String × String × String × Bool)
  | "hpke" => (9180, colKindsHpke)
  | _ => (7748, colKindsX25519)

/-- The column kinds. They are the same in all sets. -/
def colKinds : List (String × String × String × Bool) := colKindsX25519

-- A card: five columns, then the results.
block_extension Block.card where
  data := Json.null
  traverse _ _ _ := pure none
  toTeX := none
  toHtml :=
    open Verso.Output.Html in
    some <| fun _ goB _ _ content => do
      pure {{<div class="rfc-card">{{← content.mapM goB}}</div>}}
  extraCss := [siteCss]
  extraJs := [colsJs]

-- The row of columns of a card.
block_extension Block.cols where
  data := Json.null
  traverse _ _ _ := pure none
  toTeX := none
  toHtml :=
    open Verso.Output.Html in
    some <| fun _ goB _ _ content => do
      pure {{<div class="cols">{{← content.mapM goB}}</div>}}

-- One column. The data is its kind, for the RFC column the RFC sections, and the set of cards.
block_extension Block.col (kind : String) (sections : List String) (set : String) where
  data := ToJson.toJson (kind, sections, set)
  traverse _ _ _ := pure none
  toTeX := none
  toHtml :=
    open Verso.Output.Html in
    some <| fun _ goB _ data content => do
      let .ok ((kind, sections, set) : String × List String × String) := FromJson.fromJson? data
        | Verso.reportError "Bad data for a column"; pure .empty
      let (rfc, kinds) := cardSet set
      let some (_, title, sub, open?) := kinds.find? (·.1 == kind)
        | Verso.reportError s!"Unknown column kind {kind}"; pure .empty
      -- A section that starts with a letter is an appendix.
      let links : Array Html := sections.toArray.map fun s =>
        if (s.toList.head?.map Char.isUpper).getD false then
          {{<a href={{s!"https://www.rfc-editor.org/rfc/rfc{rfc}#appendix-{s}"}}>{{s!"App. {s}"}}</a>}}
        else
          {{<a href={{s!"https://www.rfc-editor.org/rfc/rfc{rfc}#section-{s}"}}>{{s!"§{s}"}}</a>}}
      let subHtml : Html :=
        if kind == "rfc" then {{<div class="col-sub">{{links}}</div>}}
        else {{<div class="col-sub">{{sub}}</div>}}
      let cls := s!"col col-{kind}" ++ (if open? then "" else " folded")
      pure {{
        <section class={{cls}} data-col={{kind}}>
          <button type="button" class="col-head" aria-expanded={{if open? then "true" else "false"}}
            title="Fold or expand this column">
            <span class="col-dot"></span>
            <span class="col-title">{{title}}</span>
            <span class="col-toggle" aria-hidden="true"></span>
          </button>
          {{subHtml}}
          <div class="col-body">{{← content.mapM goB}}</div>
        </section>
      }}

-- The results under the columns of a card.
block_extension Block.results where
  data := Json.null
  traverse _ _ _ := pure none
  toTeX := none
  toHtml :=
    open Verso.Output.Html in
    some <| fun _ goB _ _ content => do
      pure {{
        <div class="card-results">
          {{← content.mapM goB}}
        </div>
      }}

-- The bar of buttons that fold or expand one column in all cards. The data is the set of cards.
block_extension Block.colBar (set : String) where
  data := Json.str set
  traverse _ _ _ := pure none
  toTeX := none
  toHtml :=
    open Verso.Output.Html in
    some <| fun _ _ _ data _ => do
      let .str set := data | Verso.reportError "Bad data for a column bar"; pure .empty
      let buttons : Array Html := (cardSet set).2.toArray.map fun (kind, title, _, _) =>
        {{<button type="button" data-col={{kind}}>{{Html.text title}}</button>}}
      pure {{<div class="col-bar"><span>"Columns in all cards:"</span>{{buttons}}</div>}}

-- The RFC side of a two-sided card. The data is the RFC number and its sections.
block_extension Block.rfcSide (rfc : Nat) (sections : List String) where
  data := ToJson.toJson (rfc, sections)
  traverse _ _ _ := pure none
  toTeX := none
  toHtml :=
    open Verso.Output.Html in
    some <| fun _ goB _ data content => do
      let .ok ((rfc, sections) : Nat × List String) := FromJson.fromJson? data
        | Verso.reportError "Bad data for an RFC side"; pure .empty
      let links : Array Html := sections.toArray.map fun s =>
        {{<a href={{s!"https://www.rfc-editor.org/rfc/rfc{rfc}#section-{s}"}}>{{s!"§{s}"}}</a>}}
      pure {{
        <div class="rfc-side">
          <div class="side-label">{{s!"RFC {rfc}"}}{{links}}</div>
          {{← content.mapM goB}}
        </div>
      }}

-- A fold: the content is hidden under a summary line.
block_extension Block.fold (summary : String) where
  data := Json.str summary
  traverse _ _ _ := pure none
  toTeX := none
  toHtml :=
    open Verso.Output.Html in
    some <| fun _ goB _ data content => do
      let .str s := data | Verso.reportError "Bad data for a fold"; pure .empty
      pure {{
        <details class="site-fold">
          <summary>{{s}}</summary>
          <div class="site-fold-body">{{← content.mapM goB}}</div>
        </details>
      }}

-- A box with a CSS class, for the lead and the chapter links of the front page.
block_extension Block.box (cls : String) where
  data := Json.str cls
  traverse _ _ _ := pure none
  toTeX := none
  toHtml :=
    open Verso.Output.Html in
    some <| fun _ goB _ data content => do
      let .str c := data | Verso.reportError "Bad data for a box"; pure .empty
      pure {{<div class={{c}}>{{← content.mapM goB}}</div>}}

-- A status badge. The data is its kind: `proved`, `tested`, `open` or `out`.
inline_extension Inline.badge (kind : String) where
  data := Json.str kind
  traverse _ _ _ := pure none
  toTeX := none
  toHtml :=
    open Verso.Output.Html in
    some <| fun goI _ data content => do
      let .str k := data | Verso.reportError "Bad data for a badge"; pure .empty
      pure {{<span class={{s!"badge badge-{k}"}}>{{← content.mapM goI}}</span>}}

structure StringArg where
  value : String

instance : FromArgs StringArg DocElabM where
  fromArgs := StringArg.mk <$> .positional' `value

structure ColConfig where
  kind : String
  sections : String

instance : FromArgs ColConfig DocElabM where
  fromArgs := ColConfig.mk <$> .positional' `kind <*> .namedD' `sections ""

/-- `:::card` holds a `:::cols` block and a `:::results` block, or the two sides `:::rfc` and
`:::impl`. -/
@[directive]
def card : DirectiveExpanderOf Unit
  | (), stxs => do
    let args ← stxs.mapM elabBlock
    ``(Verso.Doc.Block.other Block.card #[$args,*])

/-- `:::cols` holds the five `:::col` blocks of a card, in order. -/
@[directive]
def cols : DirectiveExpanderOf Unit
  | (), stxs => do
    let args ← stxs.mapM elabBlock
    ``(Verso.Doc.Block.other Block.cols #[$args,*])

/-- `:::col "rfc" (sections := "5, 6.1")` is one column. The kinds are `rfc`, `ref-rust`,
`ref-lean`, `real-rust` and `real-lean`. -/
@[directive]
def col : DirectiveExpanderOf ColConfig
  | cfg, stxs => do
    unless colKinds.any (·.1 == cfg.kind) do
      throwError "unknown column kind {cfg.kind}"
    let sections := cfg.sections.splitOn "," |>.map (·.trimAscii.toString) |>.filter (!·.isEmpty)
    let args ← stxs.mapM elabBlock
    let set := refImplSite.cards.get (← Lean.getOptions)
    ``(Verso.Doc.Block.other (Block.col $(Lean.quote cfg.kind) $(Lean.quote sections) $(Lean.quote set)) #[$args,*])

structure RfcConfig where
  rfc : Nat
  sections : String

instance : FromArgs RfcConfig DocElabM where
  fromArgs := RfcConfig.mk <$> .namedD' `rfc 7748 <*> .namedD' `sections ""

/-- `:::rfc (sections := "5, 6.1")` is the RFC side of a two-sided card, next to an `:::impl`
side. -/
@[directive]
def rfc : DirectiveExpanderOf RfcConfig
  | cfg, stxs => do
    let sections := cfg.sections.splitOn "," |>.map (·.trimAscii.toString) |>.filter (!·.isEmpty)
    let args ← stxs.mapM elabBlock
    ``(Verso.Doc.Block.other (Block.rfcSide $(Lean.quote cfg.rfc) $(Lean.quote sections)) #[$args,*])

/-- `:::results` holds the theorems that relate the reference and dalek for a card. -/
@[directive]
def results : DirectiveExpanderOf Unit
  | (), stxs => do
    let args ← stxs.mapM elabBlock
    ``(Verso.Doc.Block.other Block.results #[$args,*])

/-- `{colBar}` shows the buttons that fold or expand one column in all cards. -/
@[block_command]
def colBar : BlockCommandOf Unit
  | () => do
    let set := refImplSite.cards.get (← Lean.getOptions)
    ``(Verso.Doc.Block.other (Block.colBar $(Lean.quote set)) #[])

/-- `:::fold "summary"` hides its content under the summary. -/
@[directive]
def fold : DirectiveExpanderOf StringArg
  | arg, stxs => do
    let args ← stxs.mapM elabBlock
    ``(Verso.Doc.Block.other (Block.fold $(Lean.quote arg.value)) #[$args,*])

/-- `:::box "class"` wraps its content in a box with a CSS class. -/
@[directive]
def box : DirectiveExpanderOf StringArg
  | arg, stxs => do
    let args ← stxs.mapM elabBlock
    ``(Verso.Doc.Block.other (Block.box $(Lean.quote arg.value)) #[$args,*])

/-- `{badge "proved"}[text]` is a status badge. -/
@[role]
def badge : RoleExpanderOf StringArg
  | arg, inlines => do
    let content ← inlines.mapM elabInline
    ``(Verso.Doc.Inline.other (Inline.badge $(Lean.quote arg.value)) #[$content,*])

end RefImplSite
