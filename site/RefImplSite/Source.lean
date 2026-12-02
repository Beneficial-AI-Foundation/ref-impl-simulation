import VersoManual
import SubVerso.Module
import RefImplSite.Extract

/-! The full source of a Lean declaration, with highlighting and hovers.

SubVerso writes the highlighted commands of a module to
`.lake/build/highlighted/<module path>.json` when `lake build +<module>:highlighted` runs
(`build.sh` does this). The block command `leanSource` reads that file at elaboration time
and shows the command that defines the given name. The code is the code of the track, not a copy, and
the build fails if the name is not defined in the module. -/

open Lean Elab
open Verso Doc Elab ArgParse
open Verso.Genre (Manual)
open Verso.Genre.Manual
open SubVerso.Module

namespace RefImplSite

structure SourceArgs where
  module : String
  name : String

instance : FromArgs SourceArgs DocElabM where
  fromArgs := SourceArgs.mk <$> .positional' `module <*> .positional' `name

/-- The highlighted file of a module, relative to the site package. -/
def highlightedFile (module : String) : System.FilePath :=
  (module.splitOn ".").foldl (· / ·) (".lake/build/highlighted" : System.FilePath)
    |>.addExtension "json"

/-- `{leanSource "X25519Ref.Funs" "x25519_ref.mask_scalar"}` shows the source of
`x25519_ref.mask_scalar` from the module `X25519Ref.Funs`. -/
@[block_command]
def leanSource : BlockCommandOf SourceArgs
  | args => do
    let file := highlightedFile args.module
    unless ← file.pathExists do
      throwError "{file} does not exist: run `lake build +{args.module}:highlighted` first"
    let json ← match Json.parse (← IO.FS.readFile file) with
      | .ok j => pure j
      | .error e => throwError "{file}: {e}"
    let mod ← match Module.fromJson? json with
      | .ok m => pure m
      | .error e => throwError "{file}: {e}"
    let name := args.name.toName
    let some item := mod.items.find? (·.defines.contains name)
      | throwError "{args.module} does not define {args.name}"
    let cfg : Verso.Code.External.CodeConfig := { showProofStates := false }
    -- The caption names the file and the lines of the declaration.
    let some ranges ← findDeclarationRanges? name
      | throwError "{name} has no declaration range"
    let some root := leanRoot (moduleRoot args.module.toName)
      | throwError "no Lean folder is known for the module {args.module}"
    let file := ((args.module.splitOn ".").foldl (· / ·) (root : System.FilePath))
      |>.addExtension "lean" |>.toString
    let first := ranges.range.pos.line
    let last := ranges.range.endPos.line
    let caption := s!"{args.module} · {file}, {lineRange first last}"
    let url := s!"{repoBlob}{file}#L{first}-L{last}"
    ``(Verso.Doc.Block.other (Block.source $(quote caption) $(quote url) "")
        #[Verso.Doc.Block.other (Verso.Genre.Manual.Block.lean $(quote item.code) $(quote cfg)) #[]])

end RefImplSite
