/-
  SCHEMENAME on Assay
-/

import Lake
open Lake DSL

package schemepackage where
  version := v!"0.1.0"
  leanOptions := #[
    ⟨`autoImplicit, false⟩,
    ⟨`linter.unusedVariables, true⟩,
    ⟨`weak.linter.docPrime, true⟩
  ]

-- The Assay framework at a pinned commit; Mathlib and VCVio come through it at its pins.
-- Keep `lean-toolchain` equal to Assay's, and pin `.github/workflows/lean4-build.yml` to the
-- same commit.
require assay from git "https://github.com/swva-technologies/assay" @ "ASSAYREV"

@[default_target]
lean_lib SCHEMENAME where
  srcDir := "."
  globs := #[.andSubmodules `SCHEMENAME]

-- Known-answer tests (`lake exe kat`), on the Assay runner.
lean_exe kat where
  root := `KnownAnswerTests
  srcDir := "scripts"
