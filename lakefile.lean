/-
  Torsor  - mechanised isomorphism reductions
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/hatter6822/Orbcrypt/blob/main/LICENSE
-/

import Lake
open Lake DSL

package "torsor" where
  version := v!"0.5.0"
  leanOptions := #[
    ⟨`autoImplicit, false⟩,           -- Enforce explicit universe/variable declarations
    ⟨`linter.unusedVariables, true⟩,
    ⟨`linter.docPrime, true⟩
  ]

-- Pinned to Mathlib4 commit fc4f59e (tag v4.36.0, matches lake-manifest.json)
-- with lean4:v4.36.0, the pin VCVio uses. Follow VCVio's pin, never ahead of
-- it; see docs/planning/PLAN_2026-12_REDUCTIONS_AND_GA_SIGNATURES.md § 8.
-- The `from git <url>` form avoids a Reservoir lookup during `lake update`.
require mathlib from git "https://github.com/leanprover-community/mathlib4" @ "fc4f59e577feb1a4956671bc04ac18aaaf8cd842"

-- VCVio (oracle computations, Σ-protocols, Fiat–Shamir) for the signature
-- library. Pinned to a commit and bumped deliberately; its Lean and Mathlib
-- pins must equal ours. Only `TorsorSig` imports it.
-- Temporarily the swva-technologies fork: upstream main plus the patch that
-- assumes Fiat–Shamir HVZK only on generated keys (`euf_cma_bound_of_hvzkOn`),
-- which the multi-key signatures need, and the Σ-protocol products, parallel
-- repetition and special HVZK moved there from this repository. Return to
-- Verified-zkEVM/VCV-io once those changes are merged upstream.
require VCVio from git "https://github.com/swva-technologies/VCVio" @ "c9d2d3aa1db98b3173b7fbb1459a9edc1be3fc89"

-- The explicit `andSubmodules` glob bounds the default target to the root
-- module `TorsorLib` and every `TorsorLib.*` submodule, so stray files outside
-- `TorsorLib/` are never built.
@[default_target]
lean_lib TorsorLib where
  srcDir := "."
  globs := #[
    .andSubmodules `TorsorLib
  ]

-- Group-action identification and signature schemes on VCVio. Kept apart from
-- `TorsorLib` so the reductions build without VCVio.
@[default_target]
lean_lib TorsorSig where
  srcDir := "."
  globs := #[
    .andSubmodules `TorsorSig
  ]
