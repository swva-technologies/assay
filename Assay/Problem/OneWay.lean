/-
  Assay - machine-checked cryptographic reference specifications
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/hatter6822/Orbcrypt/blob/main/LICENSE
-/
module

public import Assay.Problem.Basic
public import VCVio.CryptoFoundations.HardnessAssumptions.OneWay

/-!
# Key recovery for a keyed one-way function

Signatures in the head of a one-way function (FAEST on AES or Rijndael) publish an input `x`
and the output `E k x` of a block cipher under the secret key `k`. Key recovery is finding a
key `k'` with `E k' x = E k x`: any such key signs, so this is the problem the scheme's
security rests on, on the scheme's own key and input distributions.

`cipherOwfGenerable E keyGen inGen` is that problem as a VCVio `GenerableRelation`. The key
distribution is a parameter, as a scheme may reject keys (FAEST rejects keys that make an
S-box input zero). For uniform keys and a fixed input, the experiment is VCVio's one-wayness
experiment for `k ↦ E k x` (`hardRelationExperiment_cipherOwfGenerable`), so bounds stated with
`OneWay.owfAdvantage` apply.

No cipher is assumed one-way here. The cipher, the input distribution and the parameter sets
belong to the scheme model.

## Main definitions

* `Assay.cipherRel`, `Assay.cipherOwfGenerable`.

## Main results

* `Assay.hardRelationExperiment_cipherOwfGenerable`.
-/

@[expose] public section

open OracleSpec OracleComp

namespace Assay

variable {K X Y : Type} [DecidableEq Y]

/-- The key-recovery relation of a keyed function `E`: `k` is a key for the statement `(x, y)`
when `E k x = y`. -/
def cipherRel (E : K → X → Y) (stmt : X × Y) (k : K) : Bool :=
  decide (E k stmt.1 = stmt.2)

/-- Key recovery for a keyed function `E`: draw an input `x ← inGen` and a key `k ← keyGen`,
and publish `(x, E k x)`. -/
def cipherOwfGenerable (E : K → X → Y) (keyGen : ProbComp K) (inGen : ProbComp X) :
    GenerableRelation (X × Y) K (cipherRel E) where
  gen := do
    let x ← inGen
    let k ← keyGen
    return ((x, E k x), k)
  gen_sound := by
    intro stmt k h
    simp only [mem_support_bind_iff, mem_support_pure_iff, Prod.mk.injEq] at h
    obtain ⟨x, -, k', -, rfl, rfl⟩ := h
    simp [cipherRel]

/-- **Key recovery is one-wayness for each input.** With uniform keys, the key-recovery
experiment draws the input and runs VCVio's one-wayness experiment for `k ↦ E k x`, with the
adversary told `x`. -/
theorem hardRelationExperiment_cipherOwfGenerable [SampleableType K] (E : K → X → Y)
    (inGen : ProbComp X) (adv : X × Y → ProbComp K) :
    hardRelationExperiment (cipherOwfGenerable E ($ᵗ K) inGen) adv =
      inGen >>= fun x => OneWay.owfExperiment (fun k => E k x) fun y => adv (x, y) := by
  simp only [hardRelationExperiment, cipherOwfGenerable, OneWay.owfExperiment, OneWay.owfRun,
    bind_assoc, pure_bind, cipherRel]

/-- For a fixed input, the key-recovery success probability is the one-wayness advantage of
`k ↦ E k x`. -/
theorem prEvent_cipherOwfGenerable_pure [SampleableType K] (E : K → X → Y) (x : X)
    (adv : X × Y → ProbComp K) :
    Pr{let b ← hardRelationExperiment (cipherOwfGenerable E ($ᵗ K) (pure x)) adv}[b = true] =
      OneWay.owfAdvantage (fun k => E k x) fun y => adv (x, y) := by
  rw [hardRelationExperiment_cipherOwfGenerable, pure_bind]
  exact prEvent_eq_evalDist_singleton _ true

end Assay
