import VersoManual

/-! Rust and Lean source text, read from the files of the repository when the site builds.

The block commands of this file copy code from the real files, so the site cannot drift from
them. Each one fails the build if it does not find the code.

* `{rustItem "path" "start"}` shows the Rust item whose first line starts with `start`, up to
  its closing brace, with the `///` and `#[...]` lines above it.
* `{rustOf "lean.name"}` shows the Rust function that Aeneas translated to the Lean
  definition `lean.name`. It reads the `Source:` line that Aeneas writes in the docstring.
* `{leanText "lean.name"}` shows the source text of a Lean declaration, without highlighting.
* `{statement "lean.name"}` shows the statement of a declaration, without its docstring.
* `{sourceLines "path" "start"}` shows the lines of any file from the line that starts with
  `start` to the next empty line.

Paths are relative to the repository root. Lake runs Lean in `site/`, so the files are read
from `../`. -/

open Lean Elab
open Verso Doc Elab ArgParse
open Verso.Genre (Manual)
open Verso.Genre.Manual
open Verso.Output (Html)

namespace RefImplSite

/-- The repository on GitHub, for the links to the source files. -/
def repoBlob : String := "https://github.com/Beneficial-AI-Foundation/ref-impl-simulation/blob/main/"

/-- The repository root, relative to the folder in which Lake runs Lean. -/
def repoRoot : System.FilePath := ".."

/-- The lines of the code, with the comment lines in a `span` of class `cm`: Rust lines that
start with `//`, and Lean block comments that start a line with `/-` and end a line with
`-/`. Only the style changes, not the text. -/
def commentSpans (code : String) : Verso.Output.Html := Id.run do
  let mut out : Array Verso.Output.Html := #[]
  let mut inBlock := false
  for l in code.splitOn "\n" do
    let t := l.trimAscii.toString
    let start := !inBlock && t.startsWith "/-"
    let isComment := inBlock || start || t.startsWith "//" || t.startsWith "--"
    if start then inBlock := true
    if inBlock && (t.endsWith "-/") then inBlock := false
    let line : Verso.Output.Html := .text true l
    out := out.push (if isComment then .tag "span" #[("class", "cm")] line else line)
    out := out.push (.text true "\n")
  return .seq (out.pop)

/-- The lines of the code that are not comments: not `//` or `--` lines, and not in a Lean
`/- -/` or Rust `/* */` block comment. A line that holds the start or the end of a block
comment counts as a comment. The checks for a name look only at these lines, so a name in a
comment does not count. -/
def codeLines (code : String) : List String := Id.run do
  let mut out : Array String := #[]
  let mut close : Option String := none
  for l in code.splitOn "\n" do
    let t := l.trimAscii.toString
    let mut isComment := close.isSome || t.startsWith "//" || t.startsWith "--"
    if close.isNone then
      if (t.splitOn "/-").length > 1 then close := some "-/"; isComment := true
      else if (t.splitOn "/*").length > 1 then close := some "*/"; isComment := true
    if let some c := close then
      if (t.splitOn c).length > 1 && !(t.endsWith (if c == "-/" then "/-" else "/*")) then
        close := none
    unless isComment || t.isEmpty do out := out.push l
  return out.toList

/-- Whether `needle` occurs in a line of `code` that is not a comment. If `needle` ends in a
letter, a digit or `_`, the next character must not be one of these. So ` mask_scalar` does
not match `fn mask_scalar_replacement`. -/
def inCode (code needle : String) : Bool :=
  let isId (c : Char) := c.isAlphanum || c == '_'
  let endsInId := (needle.toList.getLast?.map isId).getD false
  (codeLines code).any fun l =>
    ((l.splitOn needle).drop 1).any fun rest =>
      !endsInId || match rest.toList.head? with
        | some c => !isId c
        | none => true

-- A block of source code with a caption that names its origin. The data is the caption, the
-- link to the source and the code. Without code, the block wraps its content (highlighted Lean).
block_extension Block.source (caption : String) (url : String) (code : String) where
  data := ToJson.toJson (caption, url, code)
  traverse _ _ _ := pure none
  toTeX := none
  toHtml :=
    open Verso.Output.Html in
    some <| fun _ goB _ data content => do
      let .ok ((caption, url, code) : String × String × String) := FromJson.fromJson? data
        | Verso.reportError "Bad data for a source block"; pure .empty
      let body : Html ←
        if code.isEmpty then Html.seq <$> content.mapM goB
        else pure {{<pre class="src-code"><code>{{commentSpans code}}</code></pre>}}
      pure {{
        <figure class="src">
          <figcaption><a href={{url}}>{{caption}}</a></figcaption>
          {{body}}
        </figure>
      }}

/-- Lines `first` to `last` (1-based, inclusive) of a text. -/
def sliceLines (lines : Array String) (first last : Nat) : Array String :=
  lines.extract (first - 1) last

/-- Remove the indentation that all non-empty lines share. -/
def dedent (lines : Array String) : String :=
  let indent (l : String) : Nat := (l.toList.takeWhile (· == ' ')).length
  let ws := lines.filter (!·.trimAscii.isEmpty) |>.map indent
  let n := ws.foldl min (ws[0]?.getD 0)
  "\n".intercalate (lines.map (fun l => String.ofList (l.toList.drop n))).toList

/-- The first line of the item: move up over the doc comments and attributes above `line`
(1-based). -/
def itemStart (lines : Array String) (line : Nat) : Nat := Id.run do
  let mut i := line
  while i > 1 do
    let prev := (lines[i - 2]!).trimAscii.toString
    if prev.startsWith "///" || prev.startsWith "#[" then i := i - 1 else break
  return i

/-- The last line of the item that starts at `line` (1-based): the line of the brace that
closes the first opening brace, or the first `;` outside all brackets if no brace comes before
it. Skips
`//` comments, strings and character literals. -/
def itemEnd (lines : Array String) (line : Nat) : Option Nat := Id.run do
  let mut depth : Nat := 0
  let mut paren : Nat := 0
  let mut opened := false
  for i in [line - 1:lines.size] do
    let cs := (lines[i]!).toList.toArray
    let mut j := 0
    let mut inStr := false
    while j < cs.size do
      let c := cs[j]!
      if inStr then
        if c == '\\' then j := j + 1
        else if c == '"' then inStr := false
      else if c == '/' && cs[j + 1]? == some '/' then break
      else if c == '"' then inStr := true
      else if c == '\'' && cs[j + 2]? == some '\'' then j := j + 2
      else if c == '(' || c == '[' then paren := paren + 1
      else if c == ')' || c == ']' then paren := paren - 1
      else if c == '{' then depth := depth + 1; opened := true
      else if c == '}' then
        depth := depth - 1
        if opened && depth == 0 then return some (i + 1)
      else if c == ';' && !opened && depth == 0 && paren == 0 then return some (i + 1)
      j := j + 1
  return none

/-- The crate name and version of the `Cargo.toml` nearest to `file` (a path relative to the
repository root), and the path of the crate folder. -/
partial def crateOf (file : System.FilePath) : IO (Option (String × String)) := do
  let rec go (dir : System.FilePath) : IO (Option (String × String)) := do
    let toml := repoRoot / dir / "Cargo.toml"
    if ← toml.pathExists then
      let text ← IO.FS.readFile toml
      let pkg := (text.splitOn "[package]")[1]?.getD ""
      let field (k : String) : Option String :=
        (pkg.splitOn "\n").findSome? fun l =>
          let l := l.trimAscii.toString
          if l.startsWith (k ++ " ") || l.startsWith (k ++ "=") then
            (l.splitOn "\"")[1]?
          else none
      if let (some n, some v) := (field "name", field "version") then
        return some (n, v)
    match dir.parent with
    | some p => if p.toString.isEmpty || p == dir then pure none else go p
    | none => pure none
  go (file.parent.getD ".")

/-- "line n" for one line, "lines a–b" for more. -/
def lineRange (first last : Nat) : String :=
  if first == last then s!"line {first}" else s!"lines {first}–{last}"

/-- The fork of hpke-spec that track C uses as its reference, at the pinned commit.
`site/bootstrap.sh` clones it into `tracks/hpke/hpke-spec/`, which git does not track. -/
def hpkeSpecRoot : String := "tracks/hpke/hpke-spec"
def hpkeSpecDir : String := hpkeSpecRoot ++ "/"
def hpkeSpecBlob : String :=
  "https://github.com/Beneficial-AI-Foundation/hpke-spec/blob/50f1ca614fbf54f9625633ea2bad2c44c841548b/"

/-- The caption of a crate `n` with manifest version `v` that holds `file`. The two trees of
track C name their commit: the manifests of hpke-rs at `e1a4b12d` say 0.6.1, and the crates
of the hpke-spec fork say 0.1.0. -/
def crateCaption (file n v : String) : String :=
  if file.startsWith "tracks/hpke/real-work/" then s!"{n} at e1a4b12d (manifest version {v})"
  else if file.startsWith hpkeSpecDir then s!"{n} {v}, hpke-spec fork at 50f1ca61"
  else s!"{n} {v}"

/-- The link to lines `first` to `last` of `file`. A file of the hpke-spec clone links to the
fork on GitHub. -/
def fileUrl (file : String) (first last : Nat) : String :=
  if file.startsWith hpkeSpecDir then
    s!"{hpkeSpecBlob}{(file.drop hpkeSpecDir.length).toString}#L{first}-L{last}"
  else s!"{repoBlob}{file}#L{first}-L{last}"

/-- The caption and the link of lines `first` to `last` of the Rust file `file`. -/
def rustCaption (file : String) (first last : Nat) : IO (String × String) := do
  let crate ← match ← crateOf file with
    | some (n, v) => pure (crateCaption file n v)
    | none => pure "no crate"
  let shown := if file.startsWith hpkeSpecDir then (file.drop hpkeSpecDir.length).toString else file
  pure (s!"{crate} · {shown}, {lineRange first last}", fileUrl file first last)

def readLines (file : String) : DocElabM (Array String) := do
  let path := repoRoot / file
  unless ← path.pathExists do throwError "{file} does not exist"
  return (← IO.FS.readFile path).splitOn "\n" |>.toArray

/-- Lines `first` to `last` of a Rust file, extended up over doc comments and attributes, as a
source block, extended down to the end of the item. Fails if the first line of the item after
its comments and attributes does not contain one of `needles`. So a stale range that holds
another item, even one that calls the item looked for, fails. -/
def rustBlock (file : String) (first last : Nat) (needles : List String) : DocElabM Term := do
  let lines ← readLines file
  unless last ≤ lines.size do throwError "{file} has fewer than {last} lines"
  -- The range can end before the item does: extend it to the end of the item.
  let some e := itemEnd lines first
    | throwError "{file}, line {first}: no end of the item found"
  let last := max last e
  let first := itemStart lines first
  let code := dedent (sliceLines lines first last)
  let decl := ((codeLines code).find? (!·.trimAscii.toString.startsWith "#[")).getD ""
  unless needles.any (inCode decl ·) do
    throwError "{file}, lines {first}-{last}: the item starts with `{decl.trimAscii}`, not with one of {needles}"
  let (caption, url) ← rustCaption file first last
  ``(Verso.Doc.Block.other (Block.source $(quote caption) $(quote url) $(quote code)) #[])

structure RustItemArgs where
  file : String
  start : String

instance : FromArgs RustItemArgs DocElabM where
  fromArgs := RustItemArgs.mk <$> .positional' `file <*> .positional' `start

/-- `{rustItem "tracks/x25519/ref-hacspec/src/lib.rs" "fn mask_scalar("}` shows the Rust item
whose first line, without indentation, starts with the given text. Exactly one line must
match. -/
@[block_command]
def rustItem : BlockCommandOf RustItemArgs
  | args => do
    let lines ← readLines args.file
    let hits := (List.range lines.size).filter fun i =>
      (lines[i]!).trimAsciiStart.toString.startsWith args.start
    let i ← match hits with
      | [i] => pure (i + 1)
      | [] => throwError "no line of {args.file} starts with `{args.start}`"
      | _ => throwError "{hits.length} lines of {args.file} start with `{args.start}`"
    let some last := itemEnd lines i
      | throwError "{args.file}: the item at line {i} does not end"
    rustBlock args.file i last [args.start]

structure NameArg where
  name : String

instance : FromArgs NameArg DocElabM where
  fromArgs := NameArg.mk <$> .positional' `name

/-- The module of an imported declaration, or of the current module. -/
def moduleOf (n : Name) : DocElabM Name := do
  let env ← getEnv
  match env.getModuleIdxFor? n with
  | some idx => pure env.header.moduleNames[idx.toNat]!
  | none => throwError "{n} is not imported"

/-- The folder, relative to the repository root, that holds the Lean files of a module root. -/
def leanRoot : String → Option String
  | "Curve25519Dalek" | "DalekSim" => some "shared/dalek/lean"
  | "X25519Ref" | "X25519Dalek" | "Sim" => some "tracks/x25519/lean"
  | _ => none

/-- The folder, relative to the repository root, against which Aeneas wrote the `Source:`
paths of the modules under a module root. -/
def rustRoot : String → Option String
  | "Curve25519Dalek" => some "tracks/x25519/real-dalek"
  | "X25519Ref" => some "tracks/x25519/ref-plain"
  | "X25519Dalek" => some "tracks/x25519/real-x25519"
  | _ => none

/-- The Lean module of a `.lean` file under one of the Lean folders of `leanRoot`. -/
def leanModuleOf (file : String) : Option String := do
  guard (file.endsWith ".lean")
  let dir ← ["shared/dalek/lean/", "tracks/x25519/lean/", "tracks/hpke/lean/"].find? (file.startsWith ·)
  let rel := (file.drop dir.length).toString
  let rel := rel.dropRight ".lean".length
  return ".".intercalate (rel.splitOn "/")

def moduleRoot (mod : Name) : String :=
  (mod.components.head?.map (·.toString)).getD ""

/-- The Rust item that Aeneas translated to the Lean definition `name`, from the docstring
`doc` that Aeneas wrote for it. `base` is the folder against which Aeneas wrote the
`Source:` path. -/
def rustOfDoc (name : String) (doc : String) (base : String) : DocElabM Term := do
    let rustName := ((doc.splitOn "[")[1]?.bind (·.splitOn "]" |>.head?)).getD ""
    let fnName := (rustName.splitOn "::").getLast!
    let some src := (doc.splitOn "Source: '")[1]?
      | throwError "the docstring of {name} has no `Source:` line"
    let path := (src.splitOn "'").head!
    let range := ((src.splitOn "lines ")[1]?.getD "").trimAscii.toString
    let first := ((range.splitOn ":").head!).toNat!
    let last := (((range.splitOn "-")[1]?.getD "").splitOn ":").head!.toNat!
    if first == 0 || last < first then throwError "{name}: bad source range `{range}`"
    let file := if path.startsWith "tracks/" then path else s!"{base}/{path}"
    -- For a method, the name has the form `path::{Type}::f` or `path::{impl Trait for Type}::f`.
    -- The nearest `impl` line above the item must name `Type`, so that a stale range does not
    -- show the method of the same name on another type.
    if let some seg := (rustName.splitOn "::{")[1]? then
      let seg := ((seg.splitOn "}::").dropLast).foldl (· ++ ·) ""
      let selfTy := if seg.startsWith "impl " then (seg.splitOn " for ").getLast! else seg
      let isId (c : Char) := c.isAlphanum || c == '_'
      -- Drop the generic arguments: `Hpke<Crypto, ...>` names the type `Hpke`.
      let selfTy := (selfTy.splitOn "<").head!
      let ty := String.ofList (((selfTy.splitOn "::").getLast!).toList.filter isId)
      let lines ← readLines file
      let implLine := ((List.range (first - 1)).reverse.map (lines[·]!)).find? (·.startsWith "impl")
      let tokens := (String.ofList ((implLine.getD "").toList.map fun c => if isId c then c else ' ')).splitOn " "
      unless tokens.contains ty do
        throwError "{file}, line {first}: the enclosing impl `{implLine.getD ""}` is not for `{ty}`"
    rustBlock file first last [s!"fn {fnName}", s!"const {fnName}", s!"static {fnName}"]

/-- `{rustOf "curve25519_dalek.scalar.clamp_integer"}` shows the Rust function that Aeneas
translated to this Lean definition. The docstring that Aeneas writes names the function and
its lines: `[curve25519_dalek::scalar::clamp_integer]: Source: 'path', lines 1415:0-1420:1`. -/
@[block_command]
def rustOf : BlockCommandOf NameArg
  | arg => do
    let name := arg.name.toName
    let mod ← moduleOf name
    let some doc ← findDocString? (← getEnv) name
      | throwError "{name} has no docstring"
    let base ← match rustRoot (moduleRoot mod) with
      | some b => pure b
      | none => throwError "no Rust folder is known for the module {mod}"
    rustOfDoc name.toString doc base

/-- `{leanText "curve25519_dalek.scalar.clamp_integer"}` shows the source text of a Lean
declaration, read from its file at the lines that Lean records for it. -/
def leanTextTerm (name : Name) : Verso.Doc.Elab.DocElabM Term := do
    let mod ← moduleOf name
    let some root := leanRoot (moduleRoot mod)
      | throwError "no Lean folder is known for the module {mod}"
    let some ranges ← findDeclarationRanges? name
      | throwError "{name} has no declaration range"
    let file := (mod.components.foldl (fun p c => p / c.toString) (root : System.FilePath))
      |>.addExtension "lean" |>.toString
    let lines ← readLines file
    let first := ranges.range.pos.line
    let last := ranges.range.endPos.line
    let code := dedent (sliceLines lines first last)
    let shortName := (name.componentsRev.head?.map (·.toString)).getD ""
    unless inCode code shortName do
      throwError "{file}, lines {first}-{last}, does not contain `{shortName}` outside comments"
    let caption := s!"{mod} · {file}, {lineRange first last}"
    let url := s!"{repoBlob}{file}#L{first}-L{last}"
    ``(Verso.Doc.Block.other (Block.source $(quote caption) $(quote url) $(quote code)) #[])

@[block_command, inherit_doc leanTextTerm]
def leanText : BlockCommandOf NameArg
  | arg => leanTextTerm arg.name.toName

/-- `{sourceLines "tracks/x25519/lean/Sim/RefVectors.lean" "-- RFC 7748 section 5.2, first"}`
shows the lines of a file from the one line that starts with the given text, without
indentation, to the next empty line. -/
@[block_command]
def sourceLines : BlockCommandOf RustItemArgs
  | args => do
    let lines ← readLines args.file
    let hits := (List.range lines.size).filter fun i =>
      (lines[i]!).trimAsciiStart.toString.startsWith args.start
    let i ← match hits with
      | [i] => pure i
      | [] => throwError "no line of {args.file} starts with `{args.start}`"
      | _ => throwError "{hits.length} lines of {args.file} start with `{args.start}`"
    let mut j := i
    while j + 1 < lines.size && !(lines[j + 1]!).trimAscii.isEmpty do j := j + 1
    let (first, last) := (i + 1, j + 1)
    let code := dedent (sliceLines lines first last)
    if (codeLines code).isEmpty then
      throwError "{args.file}, lines {first}-{last}, has only comments"
    let (caption, url) ←
      if args.file.endsWith ".rs" then rustCaption args.file first last
      else
        let cap := s!"{args.file}, {lineRange first last}"
        let cap := match leanModuleOf args.file with
          | some m => s!"{m} · {cap}"
          | none => cap
        pure (cap, s!"{repoBlob}{args.file}#L{first}-L{last}")
    ``(Verso.Doc.Block.other (Block.source $(quote caption) $(quote url) $(quote code)) #[])

/-- `{statement X25519Sim.x25519_refines}` shows the statement of a declaration in the box of
`{docstring}`, without the docstring. -/
@[block_command]
def statement : BlockCommandOf NameArg
  | arg => do
    let name := arg.name.toName
    unless (← getEnv).contains name do throwError "{name} is not defined"
    let declType ← Block.Docstring.DeclType.ofName name
    let signature ← Signature.forName name
    ``(Verso.Doc.Block.other
        (Verso.Genre.Manual.Block.docstring $(quote name) $(quote declType) $(quote signature) none #[]) #[])


/-- `{definition "X25519Sim.toZ"}` shows the statement box of a definition, as `statement`
does, with the source text of the definition inside the box. Other statements on the site
link to this box. -/
@[block_command]
def definition : BlockCommandOf NameArg
  | arg => do
    let name := arg.name.toName
    unless (← getEnv).contains name do throwError "{name} is not defined"
    let declType ← Block.Docstring.DeclType.ofName name
    let signature ← Signature.forName name
    let body ← leanTextTerm name
    ``(Verso.Doc.Block.other
        (Verso.Genre.Manual.Block.docstring $(quote name) $(quote declType) $(quote signature) none #[])
        #[$body])

/-! Commands that read a Lean file as text. Track C builds on another Lean version than the
site, so the site cannot import it. These commands find a declaration by the text of its
first line, and fail the build if they do not find it. -/

/-- The 0-based index of the one line of `file` that starts, after its indentation, with
`start`, followed by white space or the end of the line, outside block comments. -/
def findStart (file : String) (lines : Array String) (start : String) : DocElabM Nat := do
  -- The lines inside a `/- -/` block comment do not count, so commented-out code fails.
  let mut inComment : Array Bool := #[]
  let mut depth := 0
  for l in lines do
    let t := l.trimAscii.toString
    inComment := inComment.push (depth > 0 || t.startsWith "/-")
    depth := depth + (t.splitOn "/-").length - 1
    depth := depth - ((t.splitOn "-/").length - 1)
  let hits := (List.range lines.size).filter fun i =>
    let t := (lines[i]!).trimAsciiStart.toString
    !inComment[i]! && t.startsWith start &&
      match (t.drop start.length).toString.toList.head? with
      | some c => c == ' '
      | none => true
  match hits with
  | [i] => pure i
  | [] => throwError "no line of {file} starts with `{start}`"
  | _ => throwError "{hits.length} lines of {file} start with `{start}`"

/-- The 0-based index of the first line of the doc comment and the attributes right above
line `i`, or `i` if there are none. -/
def leanDocStart (lines : Array String) (i : Nat) : Nat := Id.run do
  let mut j := i
  while j > 0 do
    let prev := (lines[j - 1]!).trimAscii.toString
    if prev.startsWith "@[" then j := j - 1
    else if prev.endsWith "-/" then
      let mut k := j - 1
      while k > 0 && !((lines[k]!).trimAsciiStart.toString.startsWith "/--") do k := k - 1
      if (lines[k]!).trimAsciiStart.toString.startsWith "/--" then j := k else break
    else break
  return j

/-- The position of the first `:=` in `l` outside all brackets, given the bracket depth at the
start of the line, and the depth at the end of the line. A `:=` inside brackets is a named
argument or a field, not the start of a proof. -/
def topAssign (l : String) (depth : Nat) : Option Nat × Nat := Id.run do
  let cs := l.toList.toArray
  let mut d := depth
  for k in [0:cs.size] do
    let c := cs[k]!
    if c == '(' || c == '[' || c == '{' || c == '⟨' || c == '⦃' then d := d + 1
    else if c == ')' || c == ']' || c == '}' || c == '⟩' || c == '⦄' then d := d - 1
    else if c == ':' && cs[k + 1]? == some '=' && d == 0 then return (some k, d)
  return (none, d)

/-- Whether a line starts a new top-level item: a declaration, a doc comment, an attribute
or a command at the first column. -/
def startsItem (l : String) : Bool :=
  ["def ", "theorem ", "lemma ", "abbrev ", "structure ", "inductive ", "instance ", "opaque ",
   "noncomputable ", "private ", "protected ", "axiom ", "/--", "@[", "end ", "namespace ",
   "section", "open ", "#", "set_option ", "attribute "].any (l.startsWith ·)

/-- The lines of the declaration at line `i` (0-based), without its doc comment. A `theorem`
or `lemma` ends before the first `:=` outside brackets, or before a `where` at the end of a
line, so the proof is left out. Any declaration ends at the next empty line or at the next
line that starts a new item at the first column. -/
def leanDeclLines (lines : Array String) (i : Nat) : Array String := Id.run do
  let t := (lines[i]!).trimAsciiStart.toString
  -- The keyword can follow attributes and modifiers on the same line.
  let thm := ((" " ++ t).splitOn " theorem ").length > 1 || ((" " ++ t).splitOn " lemma ").length > 1
  let mut out : Array String := #[]
  let mut j := i
  let mut depth := 0
  while j < lines.size && !(lines[j]!).trimAscii.isEmpty && (j == i || !startsItem lines[j]!) do
    let l := lines[j]!
    let (pos, d) := topAssign l depth
    depth := d
    if thm then
      if let some k := pos then
        return out.push (String.ofList (l.toList.take k)).trimAsciiEnd.toString
      -- A proof in structure-instance form starts with `where` at the end of a line.
      if depth == 0 && l.trimAsciiEnd.toString.endsWith " where" then
        return out.push (l.trimAsciiEnd.toString.dropEnd " where".length).toString
    out := out.push l
    j := j + 1
  return out

/-- A source block of the declaration of `file` whose first line starts with `start`. With
`doc`, the block also holds the doc comment and the attributes above it. -/
def leanDeclBlock (file start : String) (doc : Bool) : DocElabM Term := do
  let lines ← readLines file
  let i ← findStart file lines start
  let decl := leanDeclLines lines i
  let first := if doc then leanDocStart lines i else i
  let shown := (lines.extract first i) ++ decl
  let code := dedent shown
  let (f, l) := (first + 1, first + shown.size)
  let mod := (leanModuleOf file).getD file
  let caption := s!"{mod} · {file}, {lineRange f l}"
  ``(Verso.Doc.Block.other (Block.source $(quote caption) $(quote (fileUrl file f l)) $(quote code)) #[])

structure FileDeclArgs where
  file : String
  start : String

instance : FromArgs FileDeclArgs DocElabM where
  fromArgs := FileDeclArgs.mk <$> .positional' `file <*> .positional' `start

/-- `{leanDecl "tracks/hpke/lean/Sim/SealOpen/Defs.lean" "def SealRel"}` shows a Lean
declaration with its doc comment, read as text. For a theorem it shows the statement
without the proof. -/
@[block_command]
def leanDecl : BlockCommandOf FileDeclArgs
  | args => leanDeclBlock args.file args.start true

/-- `{leanStmt "tracks/hpke/lean/Sim/SealOpen/Proofs.lean" "theorem seal_base_refines"}` shows
a Lean declaration without its doc comment, read as text. For a theorem it shows the
statement without the proof. -/
@[block_command]
def leanStmt : BlockCommandOf FileDeclArgs
  | args => leanDeclBlock args.file args.start false

/-- The folder against which Aeneas wrote the `Source:` paths of a generated Lean file of
track C: `Real/` translates hpke-rs, and `Ref/` translates the hpke-spec fork. -/
def rustRootOfFile (file : String) : Option String :=
  if file.startsWith "tracks/hpke/lean/Real/" then some "tracks/hpke/real-work"
  else if file.startsWith "tracks/hpke/lean/Ref/" then some hpkeSpecRoot
  else none

/-- `{rustOfLean "tracks/hpke/lean/Real/Funs.lean" "def kdf.labeled_extract"}` shows the Rust
item that Aeneas translated to the Lean definition whose first line starts with the given
text. It reads the `Source:` line of the doc comment above that line. -/
@[block_command]
def rustOfLean : BlockCommandOf FileDeclArgs
  | args => do
    let lines ← readLines args.file
    let i ← findStart args.file lines args.start
    let doc := "\n".intercalate (lines.extract (leanDocStart lines i) i).toList
    let some base := rustRootOfFile args.file
      | throwError "no Rust folder is known for {args.file}"
    rustOfDoc args.start doc base

end RefImplSite
