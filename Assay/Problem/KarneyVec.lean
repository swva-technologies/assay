/-
  Assay - machine-checked cryptographic reference specifications
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/hatter6822/Orbcrypt/blob/main/LICENSE
-/
module

public import Assay.Problem.KarneyTrials
public import Assay.Problem.GaussianShift

/-!
# Vectors of independent samples close to the discrete Gaussian

A flood of `n` coordinates drawn independently from a law `ν` on `ℤ` is `iidVec ν n`, built
coordinate by coordinate as `Assay.GaussianShift.gaussianVec` is, which is `iidVec` of the
discrete Gaussian (`gaussianVec_eq_iidVec`). Total variation adds over the coordinates
(`statEDist_iidVec_le`), so a per-coordinate sampler within `τ` of Karney's exact sampler gives
vectors within `n τ` of `D_σ^n` (`statEDist_iidVec_gaussianVec_le`), the hypothesis that the
flooding bounds of `Assay.Problem.GaussianTail` take.

## Main results

* `statEDist_iidVec_le`: `n` independent coordinates multiply the per-coordinate distance by
  at most `n`.
* `statEDist_iidVec_gaussianVec_le`: coordinates within `τ` of `Assay.Karney.karney σ 0` give
  vectors within `n τ` of `gaussianVec σ n`.
-/

@[expose] public section

open MeasureTheory ENNReal LatticeCrypto

namespace Assay.Karney

/-- `n` coordinates drawn independently from `ν`, first coordinate first. -/
noncomputable def iidVec (ν : Measure ℤ) : (n : ℕ) → Measure (Fin n → ℤ)
  | 0 => Measure.dirac 0
  | n + 1 => ν.bind fun x =>
      (iidVec ν n).map (fun v : Fin n → ℤ => (Fin.cons x v : Fin (n + 1) → ℤ))

/-- Independent draws from a probability measure form a probability measure. -/
theorem isProbabilityMeasure_iidVec (ν : Measure ℤ) [IsProbabilityMeasure ν] :
    ∀ n, IsProbabilityMeasure (iidVec ν n)
  | 0 => by rw [iidVec]; infer_instance
  | n + 1 => by
    have := isProbabilityMeasure_iidVec ν n
    constructor
    rw [iidVec, Measure.bind_apply MeasurableSet.univ Measurable.of_discrete.aemeasurable]
    simp only [Measure.map_apply Measurable.of_discrete MeasurableSet.univ, Set.preimage_univ,
      measure_univ, lintegral_const, one_mul]

/-- The discrete Gaussian vector is `n` independent draws from `D_σ`. -/
theorem gaussianVec_eq_iidVec (σ : ℝ) :
    ∀ n, Assay.GaussianShift.gaussianVec σ n = iidVec (discreteGaussianMeasure σ 0) n
  | 0 => rfl
  | n + 1 => by
    rw [Assay.GaussianShift.gaussianVec, iidVec, gaussianVec_eq_iidVec σ n]

/-- **Total variation adds over independent coordinates.** -/
theorem statEDist_iidVec_le (ν ν' : Measure ℤ) [IsProbabilityMeasure ν]
    [IsProbabilityMeasure ν'] :
    ∀ n, (iidVec ν n).statEDist (iidVec ν' n) ≤ n * ν.statEDist ν'
  | 0 => by simp [iidVec, Measure.statEDist_self]
  | n + 1 => by
    have := isProbabilityMeasure_iidVec ν n
    rw [iidVec, iidVec]
    refine (Measure.statEDist_bind_bind_le_add_lintegral ν ν' _ _ Measurable.of_discrete
      Measurable.of_discrete.aemeasurable (fun _ => n * ν.statEDist ν')
      (Filter.Eventually.of_forall fun x =>
        (Measure.statEDist_map_le _ _ _ Measurable.of_discrete).trans
          (statEDist_iidVec_le ν ν' n))).trans ?_
    rw [lintegral_const, measure_univ, mul_one]
    push_cast
    rw [add_mul, one_mul, add_comm]

/-- **Coordinates close to Karney's sampler give vectors close to `D_σ^n`.** If each coordinate
is drawn independently from `ν`, within `τ` of Algorithm D's law in total variation, the vector
is within `n τ` of the discrete Gaussian vector. -/
theorem statEDist_iidVec_gaussianVec_le {σ : ℝ} (hσ : 0 < σ) (ν : Measure ℤ)
    [IsProbabilityMeasure ν] {τ : ℝ≥0∞} (hν : ν.statEDist (karney σ 0) ≤ τ) (n : ℕ) :
    (iidVec ν n).statEDist (Assay.GaussianShift.gaussianVec σ n) ≤ n * τ := by
  rw [karney_eq_discreteGaussianMeasure hσ] at hν
  have := isProbabilityMeasure_discreteGaussianMeasure σ 0 hσ
  rw [gaussianVec_eq_iidVec σ n]
  exact (statEDist_iidVec_le _ _ n).trans (mul_le_mul_right hν _)

end Assay.Karney
