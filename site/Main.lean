import VersoManual
import RefImplSite

/-! Renders the site to `_out/html-multi`. Run from `site/` (see `build.sh`). -/

open Verso.Genre Manual

def main := manualMain (%doc RefImplSite.Contents) (config := {
  sourceLink := some "https://github.com/Beneficial-AI-Foundation/ref-impl-simulation",
  issueLink := some "https://github.com/Beneficial-AI-Foundation/ref-impl-simulation/issues",
  htmlDepth := 2,
  extraFilesHtml := [("_out/figures", "figures")]
})
