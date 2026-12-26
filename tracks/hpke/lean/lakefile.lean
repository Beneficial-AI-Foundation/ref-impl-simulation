import Lake
open Lake DSL

require aeneas from "aeneas-backend"

package hpkesim where
  leanOptions := #[⟨`autoImplicit, false⟩]

@[default_target] lean_lib Shared
@[default_target] lean_lib Ref
@[default_target] lean_lib Real
@[default_target] lean_lib HpkeSim


-- `lake comparator --config comparator.json` checks the published theorems against the
-- challenge in `comparator/`. These two libraries are not default targets, so `lake build`
-- does not build them. The track README gives the commands.
lean_lib ComparatorChallenge where
  srcDir := "comparator"

lean_lib ComparatorSolution where
  srcDir := "comparator"
