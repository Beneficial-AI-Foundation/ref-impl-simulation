import VersoManual
import MD4Lean
import RefImplSite.Card

/-! Converts the Markdown files of the repository to Verso parts at render time.

Each Markdown header becomes a part. Each part gets a tag `<key>--<anchor>`, where `<anchor>`
is the GitHub anchor of the header, so that the Markdown links between the files of the site
become links inside the site. Links to other files go to GitHub at the revision of the build.
A table that has cards (`site/cards/*.toml`) becomes a list of side-by-side cards. -/

open Lean (Json FromJson ToJson)
open Verso.Genre (Manual)
open Verso.Genre.Manual
open Verso (reportError)

namespace RefImplSite

abbrev MInline := Verso.Doc.Inline Manual
abbrev MBlock := Verso.Doc.Block Manual
abbrev MPart := Verso.Doc.Part Manual

/-- A Lean declaration of a card, as `scripts/resolve-cards.py` writes it. -/
structure CardDecl where
  name : String
  path : String
  line : Nat
  url : String
  doc : Option String
  statement : String
deriving FromJson, Inhabited

structure CardLink where
  label : Option String := none
  path : Option String := none
  url : String
deriving FromJson, Inhabited

structure CardRow where
  rfc : Array CardLink
  lean : Array CardDecl
  files : Array CardLink
deriving FromJson, Inhabited

structure CardTable where
  doc : String
  header : String
  rows : Array CardRow
deriving FromJson, Inhabited

structure CardFile where
  rev : String
  repo : String
  tables : Array CardTable
deriving FromJson, Inhabited

/-- The conversion context of one Markdown file. -/
structure Ctx where
  /-- `https://github.com/<owner>/<repo>/blob/<rev>` -/
  blobBase : String
  /-- The repository path of the current file. -/
  path : String
  /-- The key of each Markdown file in the site, by repository path. -/
  keys : Std.HashMap String String
  /-- The anchors (`<path>#<anchor>`) that are parts of the site. -/
  anchors : Std.HashSet String
  /-- The card tables. -/
  cards : Array CardTable

/-- The anchor that GitHub gives to a header with this text. -/
def githubAnchor (s : String) : String :=
  s.toLower.foldl (init := "") fun acc c =>
    if c.isAlphanum || c == '-' || c == '_' then acc.push c
    else if c == ' ' then acc.push '-'
    else acc

/-- The tag of the part of a header with the given anchor in the file with the given key. -/
def partTag (key anchor : String) : String := key ++ "--" ++ anchor

/-- The plain text of Markdown inline text. -/
partial def plainText (txt : Array MD4Lean.Text) : String :=
  txt.foldl (init := "") fun acc t => acc ++ go t
where
  go : MD4Lean.Text → String
    | .normal s | .br s | .softbr s => s
    | .code ss => String.join ss.toList
    | .em t | .strong t | .u t | .del t | .a _ _ _ t | .wikiLink _ t => plainText t
    | .latexMath ss | .latexMathDisplay ss => String.join ss.toList
    | .entity e => e
    | .img _ _ alt => plainText alt
    | .nullchar => ""

def attrString (val : Array MD4Lean.AttrText) : String :=
  val.foldl (init := "") fun acc a =>
    match a with
    | .normal s => acc ++ s
    | .entity e => acc ++ e
    | .nullchar => acc

/-- Resolves `rel` against the directory `dir` (both repository paths). -/
def resolvePath (dir rel : String) : String :=
  let parts := (if dir.isEmpty then [] else dir.splitOn "/") ++ rel.splitOn "/"
  let out := parts.foldl (init := ([] : List String)) fun acc p =>
    if p == "" || p == "." then acc
    else if p == ".." then acc.dropLast
    else acc ++ [p]
  "/".intercalate out

def dirOf (path : String) : String :=
  match path.splitOn "/" with
  | [] | [_] => ""
  | ps => "/".intercalate ps.dropLast

def decodeEntity : String → String
  | "&amp;" => "&"
  | "&lt;" => "<"
  | "&gt;" => ">"
  | "&quot;" => "\""
  | "&nbsp;" => " "
  | e => e

/-- The target of a link: a tag of the site, or a URL. -/
def linkTarget (ctx : Ctx) (href : String) : Sum String String :=
  if href.startsWith "http://" || href.startsWith "https://" || href.startsWith "mailto:" then
    .inr href
  else
    let (file, anchor) := match href.splitOn "#" with
      | [f] => (f, none)
      | f :: a :: _ => (f, some a)
      | [] => (href, none)
    let path := if file.isEmpty then ctx.path else resolvePath (dirOf ctx.path) file
    match ctx.keys[path]?, anchor with
    | some key, none => .inl key
    | some key, some a =>
      if ctx.anchors.contains (path ++ "#" ++ a) then .inl (partTag key a)
      else .inr s!"{ctx.blobBase}/{path}#{a}"
    | none, _ => .inr (s!"{ctx.blobBase}/{path}" ++ (anchor.map ("#" ++ ·) |>.getD ""))

def mkLink (ctx : Ctx) (href : String) (content : Array MInline) : MInline :=
  match linkTarget ctx href with
  | .inl tag => .other (Inline.ref tag none none) content
  | .inr url => .link content url

/-- The URL of an image: the blog figures are copied to `figures/` of the site. -/
def imageUrl (ctx : Ctx) (src : String) : String :=
  if src.startsWith "http://" || src.startsWith "https://" then src
  else
    let path := resolvePath (dirOf ctx.path) src
    if path.startsWith "blog/figures/" then "figures/" ++ (path.drop "blog/figures/".length).toString
    else s!"{ctx.blobBase}/{path}?raw=true"

partial def inline (ctx : Ctx) : MD4Lean.Text → Except String MInline
  | .normal s | .br s | .softbr s => pure (.text s)
  | .nullchar => pure (.text "")
  | .entity e => pure (.text (decodeEntity e))
  | .em t => .emph <$> t.mapM (inline ctx)
  | .strong t => .bold <$> t.mapM (inline ctx)
  | .u t | .del t | .wikiLink _ t => .concat <$> t.mapM (inline ctx)
  | .a href _ _ t => do
    let content ← t.mapM (inline ctx)
    pure (mkLink ctx (attrString href) content)
  | .img src _ alt => pure (.image (plainText alt) (imageUrl ctx (attrString src)))
  | .code ss => pure (.code (String.join ss.toList))
  | .latexMath ss => pure (.math .inline (String.join ss.toList))
  | .latexMathDisplay ss => pure (.math .display (String.join ss.toList))

def inlines (ctx : Ctx) (t : Array MD4Lean.Text) : Except String (Array MInline) :=
  t.mapM (inline ctx)

def mdFlags : UInt32 :=
  MD4Lean.MD_FLAG_TABLES ||| MD4Lean.MD_FLAG_LATEXMATHSPANS ||| MD4Lean.MD_FLAG_STRIKETHROUGH |||
    MD4Lean.MD_FLAG_NOHTML

def parseMd (path text : String) : Except String (Array MD4Lean.Block) :=
  match MD4Lean.parse text mdFlags with
  | some doc => pure doc.blocks
  | none => throw s!"{path}: the Markdown parser failed"

mutual

/-- Converts a table, as cards when the table has cards, else as a Verso table. -/
partial def table (ctx : Ctx) (head : Array (Array MD4Lean.Text))
    (body : Array (Array (Array MD4Lean.Text))) : Except String (Array MBlock) := do
  let first := (head[0]?.map plainText |>.getD "").trimAscii.toString
  match ctx.cards.find? (fun t => t.doc == ctx.path && t.header == first) with
  | some cards =>
    if cards.rows.size != body.size then
      throw s!"{ctx.path}: the table '{first}' has {body.size} rows, the cards {cards.rows.size}"
    (body.zip cards.rows).mapM fun (row, card) => cardOf ctx head row card
  | none =>
    let cells := head ++ body.flatten
    let items ← cells.mapM fun c => do
      pure (⟨#[.para (← inlines ctx c)]⟩ : Verso.Doc.ListItem MBlock)
    pure #[.other (Block.table head.size true none none) #[.ul items]]

/-- One card: the head shows the middle columns, the left side the first column and the RFC
links, the right side the last column and the Lean declarations. -/
partial def cardOf (ctx : Ctx) (head : Array (Array MD4Lean.Text))
    (row : Array (Array MD4Lean.Text)) (card : CardRow) : Except String MBlock := do
  let n := head.size
  let cell (i : Nat) : Except String (Array MInline) := inlines ctx (row[i]?.getD #[])
  let hdr (i : Nat) : Except String (Array MInline) := inlines ctx (head[i]?.getD #[])
  let mut middle : Array MBlock := #[]
  for i in [1:n - 1] do
    middle := middle.push (.para ((← hdr i).push (.text ": ") ++ (← cell i)))
  let rfcLinks : Array MInline :=
    (card.rfc.map fun l => (.link #[.text (l.label.getD l.url)] l.url : MInline)).toList
      |>.intersperse (.text ", ") |>.toArray
  let left : Array MBlock :=
    #[.para #[.bold (← hdr 0)], .para (← cell 0)] ++
      (if rfcLinks.isEmpty then #[] else #[.para (#[.text "Read: "] ++ rfcLinks)])
  let mut right : Array MBlock :=
    #[.para #[.bold #[.text "Lean"]], .para ((← hdr (n - 1)).push (.text ": ") ++ (← cell (n - 1)))]
  for d in card.lean do
    right := right.push (.para #[.link #[.code d.name] d.url, .text s!" ({d.path}, line {d.line})"])
    if let some doc := d.doc then
      for b in ← parseMd d.path doc do
        right := right ++ (← block ctx b)
    right := right.push (.code (d.statement ++ "\n"))
  for f in card.files do
    right := right.push (.para #[.text "See ", .link #[.code (f.path.getD f.url)] f.url, .text "."])
  pure (.other Block.card #[.concat middle, .concat left, .concat right])

partial def block (ctx : Ctx) : MD4Lean.Block → Except String (Array MBlock)
  | .p t => do pure #[.para (← inlines ctx t)]
  | .ul _ _ items => do pure #[.ul (← items.mapM (listItem ctx))]
  | .ol _ start _ items => do pure #[.ol start (← items.mapM (listItem ctx))]
  | .hr => pure #[]
  | .header _ t => do pure #[.para #[.bold (← inlines ctx t)]]
  | .code _ _ _ ss => pure #[.code (String.join ss.toList)]
  | .html _ => throw s!"{ctx.path}: raw HTML is not supported"
  | .blockquote bs => do pure #[.blockquote (← blocks ctx bs)]
  | .table head body => table ctx head body

partial def listItem (ctx : Ctx) (item : MD4Lean.Li MD4Lean.Block) :
    Except String (Verso.Doc.ListItem MBlock) := do
  pure ⟨← blocks ctx item.contents⟩

partial def blocks (ctx : Ctx) (bs : Array MD4Lean.Block) : Except String (Array MBlock) := do
  let mut out := #[]
  for b in bs do
    out := out ++ (← block ctx b)
  pure out

end

/-- A section of a Markdown file: its header level, title and blocks. -/
structure Section where
  level : Nat
  title : Array MD4Lean.Text
  body : Array MD4Lean.Block

/-- Splits the blocks of a file at its headers. Returns the blocks before the first header,
and the sections. -/
def sections (bs : Array MD4Lean.Block) : Array MD4Lean.Block × Array Section := Id.run do
  let mut lead := #[]
  let mut secs : Array Section := #[]
  for b in bs do
    match b with
    | .header l t => secs := secs.push { level := l, title := t, body := #[] }
    | b =>
      if h : secs.size > 0 then
        let s := secs[secs.size - 1]
        secs := secs.set (secs.size - 1) { s with body := s.body.push b }
      else
        lead := lead.push b
  pure (lead, secs)

/-- The anchors of all headers of a file. -/
def anchorsOf (bs : Array MD4Lean.Block) : Array String :=
  bs.filterMap fun
    | .header _ t => some (githubAnchor (plainText t))
    | _ => none

def mkPart (title : Array MInline) (titleString tag : String) (content : Array MBlock)
    (subParts : Array MPart) (split : HtmlSplitMode := .default) (file : Option String := none)
    (number : Bool := true) : MPart :=
  { title, titleString, content, subParts,
    metadata := some { tag := some (Tag.provided tag), htmlSplit := split, file, number } }

/-- Nests the sections by level. Each section becomes a part with the tag of its anchor. The
parts are not numbered, because the Markdown headers carry their own numbers. -/
partial def nest (ctx : Ctx) (key : String) (secs : List Section) :
    Except String (Array MPart) := do
  match secs with
  | [] => pure #[]
  | s :: rest =>
    let children := rest.takeWhile (·.level > s.level)
    let others := rest.drop children.length
    let title ← inlines ctx s.title
    let content ← blocks ctx s.body
    let sub ← nest ctx key children
    let anchor := githubAnchor (plainText s.title)
    let part := mkPart title (plainText s.title) (partTag key anchor) content sub (file := anchor)
      (number := false)
    pure (#[part] ++ (← nest ctx key others))

end RefImplSite
