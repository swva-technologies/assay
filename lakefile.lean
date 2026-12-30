/-
  Assay - machine-checked cryptographic reference specifications
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/hatter6822/Orbcrypt/blob/main/LICENSE
-/

import Lake
open Lake DSL

package "assay" where
  version := v!"0.17.16"
  leanOptions := #[
    ⟨`autoImplicit, false⟩,           -- Enforce explicit universe/variable declarations
    ⟨`linter.unusedVariables, true⟩,
    ⟨`weak.linter.docPrime, true⟩    -- weak: the harness imports no Mathlib, where it is defined
  ]

-- Pinned to Mathlib4 commit fc4f59e (tag v4.36.0, matches lake-manifest.json)
-- with lean4:v4.36.0, the pin VCVio uses. Follow VCVio's pin, never ahead of
-- it; see docs/planning/PLAN_2026-12_REDUCTIONS_AND_GA_SIGNATURES.md § 8.
-- The `from git <url>` form avoids a Reservoir lookup during `lake update`.
require mathlib from git "https://github.com/leanprover-community/mathlib4" @ "fc4f59e577feb1a4956671bc04ac18aaaf8cd842"

-- VCVio (oracle computations, Σ-protocols, Fiat–Shamir) for the signature
-- library. Pinned to a commit and bumped deliberately; its Lean and Mathlib
-- pins must equal ours. Only `Assay.Signatures` and the modules below it import
-- it; `Assay.Reductions` builds without it.
-- Temporarily the swva-technologies fork: upstream main plus the patch that
-- assumes Fiat–Shamir HVZK only on generated keys (`euf_cma_bound_of_hvzkOn`),
-- which the multi-key signatures need, and the Σ-protocol products, parallel
-- repetition and special HVZK moved there from this repository. Return to
-- Verified-zkEVM/VCV-io once those changes are merged upstream.
require VCVio from git "https://github.com/swva-technologies/VCVio" @ "4bb7054da0ebaab1d670978a14c128af418bea57"

-- One library: the root module `Assay` and every `Assay.*` submodule, so stray
-- files outside `Assay/` are never built. `lake build Assay.Reductions` builds
-- the group-action and reduction modules alone, without VCVio.
@[default_target]
lean_lib Assay where
  srcDir := "."
  globs := #[
    .andSubmodules `Assay
  ]

-- Self-test of the known-answer-test harness: the NIST generator against the harness's
-- first seed and message, `.rsp` parsing and rendering, and the runner on a toy scheme
-- with deliberate faults.
lean_exe kat_selftest where
  root := `KatSelfTest
  srcDir := "scripts"
