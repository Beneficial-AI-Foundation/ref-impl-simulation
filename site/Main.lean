import VersoManual
import RefImplSite

/-! Renders the site. Run from `site/` after `scripts/resolve-cards.py` (see `build.sh`).

The Markdown files of the repository are the source of the text. This program reads them at
render time, so a change to them needs no change here. -/

open Lean (Json FromJson)
open Verso.Genre (Manual)
open Verso.Genre.Manual
open RefImplSite

/-- The repository root, relative to `site/`. -/
def repoRoot : System.FilePath := ".."

/-- The Markdown files of the site and their keys. A key is the tag of the part of the file. -/
def docs : List (String × String) := [
  ("README.md", "home"),
  ("blog/refinement-through-aeneas.md", "method"),
  ("tracks/x25519/README.md", "x25519"),
  ("blog/x25519-full-refinement.md", "x25519-post"),
  ("tracks/x25519/appendix.md", "x25519-appendix")
]

/-- The part of a file: its first header, with the given tag and split mode. -/
def filePart (ctx : Ctx) (key : String) (bs : Array MD4Lean.Block)
    (split : HtmlSplitMode := .default) (file shortTitle : Option String := none) :
    Except String MPart := do
  let (lead, secs) := sections bs
  unless lead.isEmpty do throw s!"{ctx.path}: text before the first header"
  let #[p] ← nest ctx key secs.toList
    | throw s!"{ctx.path}: expected one top-level header"
  pure { p with metadata := some { tag := some (Tag.provided key), htmlSplit := split, file, shortTitle } }

def site (blobBase : String) (repo : String) (cards : Array CardTable)
    (files : Std.HashMap String (Array MD4Lean.Block)) : Except String MPart := do
  let keys := Std.HashMap.ofList docs
  -- The headers of `README.md` are not parts of the site: only its first section is.
  let anchors := docs.foldl (init := ({} : Std.HashSet String)) fun acc (path, key) =>
    if key == "home" then acc
    else (anchorsOf (files.getD path #[])).foldl (fun acc a => acc.insert (path ++ "#" ++ a)) acc
  let ctxOf (path : String) : Ctx := { blobBase, path, keys, anchors, cards }
  let get (path : String) := files.getD path #[]
  let home ← filePart (ctxOf "README.md") "home" (get "README.md")
  let method ← filePart (ctxOf "blog/refinement-through-aeneas.md") "method"
    (get "blog/refinement-through-aeneas.md") (split := .never) (file := "method")
    (shortTitle := "The method")
  let readme ← filePart (ctxOf "tracks/x25519/README.md") "x25519" (get "tracks/x25519/README.md")
    (file := "x25519") (shortTitle := "Track B: X25519")
  let post ← filePart (ctxOf "blog/x25519-full-refinement.md") "x25519-post"
    (get "blog/x25519-full-refinement.md") (split := .never) (file := "blog-post")
    (shortTitle := "Blog post: the X25519 proof")
  let appendix ← filePart (ctxOf "tracks/x25519/appendix.md") "x25519-appendix"
    (get "tracks/x25519/appendix.md")
    (file := "appendix") (shortTitle := "Appendix")
  let summary := mkPart #[.text "Summary"] "Summary" "x25519-summary" #[] readme.subParts
    (split := .never) (file := "summary")
  let trackB := { readme with subParts := #[summary, post, appendix] }
  let scope : MBlock := .para #[
    .text "This site covers track B (X25519) for now. The other tracks are in the ",
    .link #[.text "repository"] repo,
    .text ". The site renders the Markdown files of the repository. The links to Lean and Rust files go to GitHub at the commit of the build."]
  pure { home with content := home.content.push scope, subParts := #[method, trackB] }

def main (args : List String) : IO UInt32 := do
  let cardFile ← IO.ofExcept <| (Json.parse (← IO.FS.readFile "_out/cards.json")).bind
    (FromJson.fromJson? (α := CardFile))
  let mut files := {}
  for (path, _) in docs do
    let text ← IO.FS.readFile (repoRoot / path)
    files := files.insert path (← IO.ofExcept (parseMd path text))
  let root ← IO.ofExcept (site s!"{cardFile.repo}/blob/{cardFile.rev}" cardFile.repo
    cardFile.tables files)
  manualMain root (options := args) (config := {
    sourceLink := some cardFile.repo,
    issueLink := some s!"{cardFile.repo}/issues",
    htmlDepth := 3,
    extraFilesHtml := [("_out/figures", "figures")]
  })
