import VersoManual

/-! Blocks and inlines for the site: side-by-side cards of RFC text and Lean, folds and
status badges. The site style sheet is attached to the card block. -/

open Lean (Json ToJson FromJson)
open Verso Doc Elab ArgParse
open Verso.Genre (Manual)
open Verso.Genre.Manual
open Verso.Output (Html)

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
/* Wider pages than the Verso default of 47rem. Pages with side-by-side cards get most of
   the window, because each card has two columns. */
html:root { --verso-content-max-width: 62rem; }
main:has(.rfc-card) { --verso-content-max-width: 92rem; }
/* On those pages, the text outside the cards keeps the normal width. */
main:has(.rfc-card) section > p, main:has(.rfc-card) section > ul,
main:has(.rfc-card) section > ol { max-width: 62rem; }
body { font-family: "Inter", "Source Sans 3", system-ui, -apple-system, "Segoe UI", sans-serif; }
main p, main li { line-height: 1.6; }
main img { display: block; max-width: 100%; margin: 1.5em auto; }
/* The blog figures. Each figure is zoomed so that its main text has the size of the body
   text (16px). At natural size, 1pt of the SVG is 4/3 px, so text of F pt needs the zoom
   12 / F. The main text is \small (9pt) in figures 1 and 2, \scriptsize (7pt) in figures 3
   to 5 and in the X25519 ladder, and \scriptsize in DejaVu Sans Mono at scale 0.9 (6.3pt) in
   the X25519 call path and ladder step (blog/figures/style.tex). The percentage max-width
   resolves in zoomed units, so it keeps a figure within the text width. */
main img[src^="figures/"] { max-width: 100%; }
main img[src="figures/fig1-setting.svg"], main img[src="figures/fig2-pipeline.svg"] {
  zoom: 1.333; }
main img[src="figures/fig3-square.svg"], main img[src="figures/fig4-lockstep.svg"],
main img[src="figures/fig5-layers.svg"], main img[src="figures/x25519-fig3-ladder.svg"] {
  zoom: 1.714; }
main img[src="figures/x25519-fig1-callpath.svg"], main img[src="figures/x25519-fig2-step.svg"] {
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

/* Side-by-side cards. */
.rfc-card { display: grid; grid-template-columns: minmax(0, 2fr) minmax(0, 3fr);
  border: 1px solid var(--site-border); border-radius: 10px; overflow: hidden;
  margin: 1em 0 1.5em; box-shadow: 0 1px 3px rgba(0,0,0,0.05); }
.rfc-side, .lean-side { padding: 0.6em 1.1em 0.9em; min-width: 0; }
.rfc-side { background: var(--site-rfc-bg); border-right: 1px solid var(--site-border); }
.lean-side { background: var(--site-lean-bg); }
.side-label { font-size: 0.78em; font-weight: 700; text-transform: uppercase;
  letter-spacing: 0.06em; margin: 0.3em 0 0.6em; }
.rfc-side .side-label { color: var(--site-rfc); }
.lean-side .side-label { color: var(--site-accent); }
.side-label a { font-weight: 600; text-transform: none; letter-spacing: 0; margin-left: 0.5em; }
.rfc-side blockquote { margin: 0.6em 0; padding: 0.1em 0 0.1em 0.9em;
  border-left: 3px solid #e2c48a; color: #3d3d3d; }
.rfc-side pre, .lean-side pre { font-size: 0.85em; white-space: pre-wrap; overflow-x: auto; }
/* Lean signatures wrap inside the cards and the folds instead of scrolling. */
.lean-side .namedocs pre.signature, details.site-fold .namedocs pre.signature {
  white-space: pre-wrap; overflow-x: visible; }
/* Stack the two sides when the content area, not the window, is narrow. Verso makes
   <main> a container named main. */
@container main (width < 52rem) {
  .rfc-card { grid-template-columns: minmax(0, 1fr); }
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

-- A two-column card: an RFC side and a Lean side.
block_extension Block.card where
  data := Json.null
  traverse _ _ _ := pure none
  toTeX := none
  toHtml :=
    open Verso.Output.Html in
    some <| fun _ goB _ _ content => do
      pure {{<div class="rfc-card">{{← content.mapM goB}}</div>}}
  extraCss := [siteCss]

-- The RFC side of a card. The data is the RFC number and its sections.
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

-- The Lean side of a card.
block_extension Block.leanSide where
  data := Json.null
  traverse _ _ _ := pure none
  toTeX := none
  toHtml :=
    open Verso.Output.Html in
    some <| fun _ goB _ _ content => do
      pure {{
        <div class="lean-side">
          <div class="side-label">"Lean"</div>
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

structure RfcConfig where
  rfc : Nat
  sections : String

instance : FromArgs RfcConfig DocElabM where
  fromArgs := RfcConfig.mk <$> .namedD' `rfc 7748 <*> .namedD' `sections ""

structure StringArg where
  value : String

instance : FromArgs StringArg DocElabM where
  fromArgs := StringArg.mk <$> .positional' `value

/-- `:::card` holds an `:::rfc` block and a `:::formal` block. -/
@[directive]
def card : DirectiveExpanderOf Unit
  | (), stxs => do
    let args ← stxs.mapM elabBlock
    ``(Verso.Doc.Block.other Block.card #[$args,*])

/-- `:::rfc (sections := "5, 6.1")` is the RFC side of a card. -/
@[directive]
def rfc : DirectiveExpanderOf RfcConfig
  | cfg, stxs => do
    let sections := cfg.sections.splitOn "," |>.map (·.trimAscii.toString) |>.filter (!·.isEmpty)
    let args ← stxs.mapM elabBlock
    ``(Verso.Doc.Block.other (Block.rfcSide $(Lean.quote cfg.rfc) $(Lean.quote sections)) #[$args,*])

/-- `:::formal` is the Lean side of a card. -/
@[directive]
def formal : DirectiveExpanderOf Unit
  | (), stxs => do
    let args ← stxs.mapM elabBlock
    ``(Verso.Doc.Block.other Block.leanSide #[$args,*])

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
