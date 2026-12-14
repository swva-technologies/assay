/-
  Assay - machine-checked cryptographic reference specifications
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/hatter6822/Orbcrypt/blob/main/LICENSE
-/

module

public import VCVio.CryptoFoundations.HardnessAssumptions.HardRelation
public import VCVio.OracleComp.EvalDist.Measure
public import VCVio.EvalDist.ProbabilityNotation

/-!
# Search problems and reductions between them

The problem library states each hardness assumption as a search problem: a VCVio
`GenerableRelation`, which draws an instance with a witness, and a relation that an answer must
satisfy. `hardRelationExperiment hr adv` runs a solver `adv` on a drawn instance; its success
probability is the quantity a security theorem bounds. No problem is assumed hard: a theorem
names the solver whose success bounds the adversary's, and a hardness assumption is the reader's
judgement that this success is small.

This file proves the generic step of a reduction by *instance translation*: if every instance
of `hr₂` translates (by `gx`) into an instance of `hr₁`, distributed as `hr₁`'s instances, and
every answer to the translated instance translates back (by `gw`) into an answer to the
original, then every solver of `hr₁` gives a solver of `hr₂` that succeeds at least as often.

## Main definitions

* `Assay.translateSolver gx gw adv` — the solver of `hr₂` built from a solver `adv` of `hr₁`.

## Main results

* `Assay.hardRelationExperiment_le_translateSolver` — its success bounds `adv`'s.
* `Assay.prEvent_bind_le`, `Assay.prEvent_bind_le_mul` — pointwise bounds survive a common draw.
-/

@[expose] public section

open OracleSpec OracleComp MeasureTheory
open scoped ENNReal

namespace Assay

/-- A bound `prEvent (f a) ≤ c * prEvent (g a)` for every draw `a` survives a common
first draw. -/
theorem prEvent_bind_le_mul {α : Type} (mx : ProbComp α) (f g : α → ProbComp Prop)
    (c : ℝ≥0∞)
    (h : ∀ a, prEvent (f a) ≤ c * prEvent (g a)) :
    prEvent (mx >>= f) ≤ c * prEvent (mx >>= g) := by
  let : MeasurableSpace α := ⊤
  rw [prEvent_bind_of_discrete, prEvent_bind_of_discrete,
    ← lintegral_const_mul _ Measurable.of_discrete]
  exact lintegral_mono h

/-- Pointwise monotonicity of an event under a common first draw. -/
theorem prEvent_bind_le {α : Type} (mx : ProbComp α) (f g : α → ProbComp Prop)
    (h : ∀ a, prEvent (f a) ≤ prEvent (g a)) :
    prEvent (mx >>= f) ≤ prEvent (mx >>= g) := by
  simpa only [one_mul] using prEvent_bind_le_mul mx f g 1 (by simpa only [one_mul] using h)

variable {X₁ W₁ X₂ W₂ : Type} {r₁ : X₁ → W₁ → Bool}
  {r₂ : X₂ → W₂ → Bool}

/-- A solver for instances in `X₂` from a solver `adv` for instances in `X₁`: translate the
instance by `gx`, run `adv`, and translate its answer back by `gw`. -/
def translateSolver (gx : X₂ → X₁) (gw : X₂ → W₁ → W₂) (adv : X₁ → ProbComp W₁)
    (x : X₂) :
    ProbComp W₂ :=
  gw x <$> adv (gx x)

/-- **Reduction by instance translation.** If the translated instances of `hr₂` are distributed
as the instances of `hr₁`, and an answer to a translated instance that satisfies `r₁` translates
back into one that satisfies `r₂` (on the instances `hr₂` draws), then
`translateSolver gx gw adv` solves `hr₂` at least as often as `adv` solves `hr₁`. -/
theorem hardRelationExperiment_le_translateSolver (hr₁ : GenerableRelation X₁ W₁ r₁)
    (hr₂ : GenerableRelation X₂ W₂ r₂) (gx : X₂ → X₁) (gw : X₂ → W₁ → W₂)
    (hdist : (fun p => gx p.1) <$> hr₂.gen =ᵈ Prod.fst <$> hr₁.gen)
    (hrel : ∀ p ∈ support hr₂.gen, ∀ w,
      r₁ (gx p.1) w = true → r₂ p.1 (gw p.1 w) = true)
    (adv : X₁ → ProbComp W₁) :
    Pr{let b ← hardRelationExperiment hr₁ adv}[b = true] ≤
      Pr{let b ← hardRelationExperiment hr₂ (translateSolver gx gw adv)}[b = true] := by
  -- Compare answers on the drawn instances of `hr₂`, then move the draw to `hr₁`.
  let K : X₁ → ProbComp Prop := fun x => adv x >>= fun w => pure (r₁ x w = true)
  have hlow : prEvent (hr₂.gen >>= fun p => K (gx p.1)) ≤
      Pr{let b ← hardRelationExperiment hr₂ (translateSolver gx gw adv)}[b = true] := by
    simp only [hardRelationExperiment, translateSolver, K, map_bind, map_pure, bind_map_left]
    refine prEvent_bind_mono_of_support _ _ _ fun p hp => ?_
    refine prEvent_bind_le _ _ _ fun w => prEvent_pure_mono (hrel p hp w)
  have hdist' : (hr₂.gen >>= fun p => K (gx p.1)) =ᵈ (hr₁.gen >>= fun p => K p.1) := by
    have h := hdist.bind_left K
    simp only [bind_map_left] at h
    exact h
  have heq := hdist'.prEvent_eq id
  simp only [id_map] at heq
  have hone : Pr{let b ← hardRelationExperiment hr₁ adv}[b = true] =
      prEvent (hr₁.gen >>= fun p => K p.1) := by
    simp only [hardRelationExperiment, K, map_bind, map_pure]
  rw [hone, ← heq]
  exact hlow

end Assay
