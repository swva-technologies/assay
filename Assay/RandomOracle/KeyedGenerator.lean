/-
  Assay - machine-checked cryptographic reference specifications
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/hatter6822/Orbcrypt/blob/main/LICENSE
-/

module
public import Assay.RandomOracle.ChallengeOracle

/-!
# Keyed generators with public inputs, as challenge families

A keyed generator `gen : K → X → Y` (a block cipher in counter mode, keyed by `K`, at a public
input such as an IV, a tweak and a length) is pseudorandom when fresh keys, each evaluated at a
few public points, look like independent ideal outputs. As challenge families
(`Assay.RandomOracle.chalGame`), a challenge `z : List (List X)` asks for one fresh key per inner
list, evaluated at its points (`keyedReal`), against independent ideal outputs at the same points
(`keyedIdeal`). The multi-key, multi-point, adaptive game is the usual multi-instance security of
the generator; it is assumed only for named reductions, whose points for one key must not overlap
in the generator's counter blocks.

## Main definitions

* `Assay.RandomOracle.keyedReal`, `Assay.RandomOracle.keyedIdeal` — the two families.
-/

@[expose] public section

open OracleComp OracleSpec

namespace Assay.RandomOracle

variable {K X Y : Type}

/-- **The real keyed family**: one fresh uniform key per inner list, evaluated at its points. -/
noncomputable def keyedReal [SampleableType K] (gen : K → X → Y) (z : List (List X)) :
    ProbComp (List (List Y)) :=
  z.mapM fun xs => (fun k => xs.map (gen k)) <$> ($ᵗ K : ProbComp K)

/-- **The ideal keyed family**: an independent ideal output at each point. -/
def keyedIdeal (ideal : X → ProbComp Y) (z : List (List X)) : ProbComp (List (List Y)) :=
  z.mapM fun xs => xs.mapM ideal

end Assay.RandomOracle
