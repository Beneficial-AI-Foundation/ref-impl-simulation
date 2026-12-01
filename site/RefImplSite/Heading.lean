import VersoManual

/-! A section heading that is not a part. The landing page uses it, so that the sections of
the method post stay on that page and do not become chapters of the site. -/

open Lean (Json ToJson FromJson)
open Verso Doc Elab ArgParse
open Verso.Genre (Manual)
open Verso.Genre.Manual
open Verso.Output (Html)

namespace RefImplSite

/-- The HTML id of a heading: lower case letters, digits and hyphens. -/
def headingId (s : String) : String :=
  let raw := s.toLower.foldl (init := "") fun acc c =>
    if c.isAlphanum then acc.push c else if c == ' ' || c == '-' then acc.push '-' else acc
  "method-" ++ raw

-- A heading `<h2>` or `<h3>` with an id. The data is the level and the text.
block_extension Block.heading (level : Nat) (text : String) where
  data := ToJson.toJson (level, text)
  traverse _ _ _ := pure none
  toTeX := none
  toHtml :=
    open Verso.Output.Html in
    some <| fun _ _ _ data _ => do
      match (FromJson.fromJson? data : Except String (Nat × String)) with
      | .error _ => Verso.reportError "Bad data for a heading"; pure .empty
      | .ok (lvl, title) =>
        let hid := headingId title
        if lvl ≤ 2 then pure {{<h2 id={{hid}}>{{title}}</h2>}}
        else pure {{<h3 id={{hid}}>{{title}}</h3>}}

structure HeadingArg where
  text : String
  level : Nat

instance : FromArgs HeadingArg DocElabM where
  fromArgs := HeadingArg.mk <$> .positional' `text <*> .namedD' `level 2

/-- `:::heading "1. Setting"` is a heading of level 2, and `(level := 3)` gives level 3. -/
@[directive]
def heading : DirectiveExpanderOf HeadingArg
  | arg, _ => do
    ``(Verso.Doc.Block.other (Block.heading $(Lean.quote arg.level) $(Lean.quote arg.text)) #[])

end RefImplSite
