import VersoManual

/-! A card with two columns: an RFC requirement on the left, the Lean side on the right. -/

open Lean (Json)
open Verso Doc Genre Manual
open Verso.Output (Html)

namespace RefImplSite

-- A side-by-side card. Its contents are three blocks: the head, the left column and the
-- right column.
block_extension Block.card where
  data := Json.null
  traverse _ _ _ := pure none
  toTeX := none
  toHtml :=
    open Verso.Output.Html in
    some <| fun _ goB _ _ content => do
      match content with
      | #[head, left, right] =>
        pure {{
          <div class="rfc-card">
            <div class="rfc-card-head">{{← goB head}}</div>
            <div class="rfc-card-cols">
              <div class="rfc-card-col rfc-card-rfc">{{← goB left}}</div>
              <div class="rfc-card-col rfc-card-lean">{{← goB right}}</div>
            </div>
          </div>
        }}
      | _ =>
        Verso.reportError "A card needs three blocks"
        pure .empty
  extraCss := [r#"
.rfc-card { border: 1px solid #d0d0d0; border-radius: 6px; margin: 1.2em 0; }
.rfc-card-head { padding: 0.4em 0.8em; border-bottom: 1px solid #e4e4e4; background: #f6f6f8; }
.rfc-card-head p { margin: 0.2em 0; }
.rfc-card-cols { display: grid; grid-template-columns: 1fr 1fr; }
.rfc-card-col { padding: 0.4em 0.8em; min-width: 0; }
.rfc-card-col + .rfc-card-col { border-left: 1px solid #e4e4e4; }
.rfc-card-col pre { white-space: pre-wrap; font-size: 85%; overflow-x: auto; }
/* Wide Markdown tables scroll on their own instead of widening the page. */
table.tabular { display: block; overflow-x: auto; max-width: 100%; }
@media (max-width: 800px) {
  .rfc-card-cols { grid-template-columns: 1fr; }
  .rfc-card-col + .rfc-card-col { border-left: none; border-top: 1px solid #e4e4e4; }
}
"#]

end RefImplSite
