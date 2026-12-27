/-
  Assay - machine-checked cryptographic reference specifications
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/hatter6822/Orbcrypt/blob/main/LICENSE
-/
module

public import LatticeCrypto.DiscreteGaussian
public import ToMathlib.MeasureTheory.Measure.TotalVariation.Bind
public import VCVio.EvalDist.MeasureTVDist.Event
public import Mathlib.Data.ZMod.ValMinAbs
public import Assay.Problem.ApproxDecryption

/-!
# Shifting a discrete Gaussian

Noise flooding hides a value `e` by adding a sample of a wide distribution: the sum is close in
total variation to the distribution itself when `e` is small against its width. For the discrete
Gaussian `D_σ` on `ℤ` (VCVio's `discreteGaussianMeasure σ 0`, weights `exp (-x² / (2σ²))`):

* shifting by one moves it by exactly the mass of its mode, `1 / S` for the normalisation
  `S = ∑ₓ exp (-x² / (2σ²))`, because the weights increase up to `0` and decrease after it, so the
  positive differences telescope;
* `S ≥ ⌊σ⌋ + 1/2`, since every weight with `|x| ≤ σ` is at least `1/2`;
* by the triangle inequality, a shift by `c` moves it by at most `|c| / S`, and a shift of the
  `n`-fold product by `c : Fin n → ℤ` by at most `(∑ⱼ |cⱼ|) / S` (`gaussianVec`).

The true unit-shift distance is about `1 / (√(2π) σ)`; the bound `1 / (σ - 1/2)` gives away a
factor of about `2.5`.

## Main results

* `Assay.GaussianShift.statEDist_le_max_tsum` — on a countable space, the statistical distance is
  at most the larger of the two total excesses of one measure over the other.
* `Assay.GaussianShift.statEDist_map_add_one` — shifting `D_σ` by one moves it at most `1 / S`.
* `Assay.GaussianShift.le_discreteGaussianSum` — `⌊σ⌋ + 1/2 ≤ S`.
* `Assay.GaussianShift.statEDist_map_add` — a shift by `c` moves it at most `|c| / S`.
* `Assay.GaussianShift.statEDist_gaussianVec_map_add` — the same for vectors, `(∑ⱼ |cⱼ|) / S`.
* `Assay.GaussianShift.statEDist_gaussianVec_map_add_le` — with the width: at most
  `(∑ⱼ |cⱼ|) / (σ - 1/2)` for `σ > 1/2`.
-/

@[expose] public section

namespace Assay.GaussianShift

open MeasureTheory ENNReal LatticeCrypto

/-! ## The statistical distance on a countable space -/

section Countable

variable {α : Type*} [MeasurableSpace α] [Countable α] [MeasurableSingletonClass α]

/-- A measure of a measurable set exceeds another's by at most the total excess on points. -/
theorem apply_le_add_tsum_tsub (μ ν : Measure α) {s : Set α} (hs : MeasurableSet s) :
    μ s ≤ ν s + ∑' a, (μ {a} - ν {a}) := by
  rw [← Measure.tsum_indicator_apply_singleton μ s hs,
    ← Measure.tsum_indicator_apply_singleton ν s hs, ← tsum_add]
  refine tsum_le_tsum fun a => ?_
  by_cases ha : a ∈ s
  · simp only [Set.indicator_of_mem ha]
    exact le_add_tsub
  · simp only [Set.indicator_of_notMem ha, zero_add, zero_le]

/-- On a countable space, the statistical distance is at most the larger of the two total
excesses. -/
theorem statEDist_le_max_tsum (μ ν : Measure α) :
    μ.statEDist ν ≤ max (∑' a, (μ {a} - ν {a})) (∑' a, (ν {a} - μ {a})) := by
  refine iSup_le fun s => ENNReal.absDiff_le_iff.2 ⟨?_, ?_⟩
  · exact (apply_le_add_tsum_tsub μ ν s.2).trans (add_le_add le_rfl (le_max_left _ _))
  · exact (apply_le_add_tsum_tsub ν μ s.2).trans (add_le_add le_rfl (le_max_right _ _))

end Countable

/-! ## The unit shift -/

section Gaussian

variable {σ : ℝ}

/-- The weights decrease with the absolute value. -/
theorem discreteGaussianPMF_le_of_abs_le (hσ : 0 < σ) {x y : ℤ} (h : |x| ≤ |y|) :
    discreteGaussianPMF σ 0 y ≤ discreteGaussianPMF σ 0 x := by
  unfold discreteGaussianPMF discreteGaussianWeight
  refine div_le_div_of_nonneg_right (Real.exp_le_exp.2 ?_)
    (discreteGaussianSum_pos σ 0 hσ).le
  have hsq : (x : ℝ) ^ 2 ≤ (y : ℝ) ^ 2 := by
    have : |(x : ℝ)| ≤ |(y : ℝ)| := by exact_mod_cast h
    exact sq_le_sq.2 this
  have h2 : 0 < 2 * σ ^ 2 := by positivity
  simp only [sub_zero]
  exact div_le_div_of_nonneg_right (neg_le_neg hsq) h2.le

/-- The weights are symmetric. -/
theorem discreteGaussianPMF_neg (x : ℤ) :
    discreteGaussianPMF σ 0 (-x) = discreteGaussianPMF σ 0 x := by
  simp [discreteGaussianPMF, discreteGaussianWeight]

/-- The total increase of the weights from `x - 1` to `x`, over `x ≥ 1`, is at most the weight
of the mode: the positive differences telescope. -/
theorem tsum_ofReal_sub_le (hσ : 0 < σ) :
    ∑' a : ℤ, ENNReal.ofReal (discreteGaussianPMF σ 0 (a - 1) - discreteGaussianPMF σ 0 a) ≤
      ENNReal.ofReal (discreteGaussianPMF σ 0 0) := by
  set p := discreteGaussianPMF σ 0
  rw [tsum_eq_iSup_sum]
  refine iSup_le fun F => ?_
  classical
  set K := F.sup Int.toNat
  -- The terms with `a ≤ 0` vanish; the others are among `a = i + 1`, `i < K`.
  have hzero : ∀ a ∈ F, ¬ 0 < a → ENNReal.ofReal (p (a - 1) - p a) = 0 := by
    intro a _ ha
    refine ENNReal.ofReal_of_nonpos (sub_nonpos.2 ?_)
    refine discreteGaussianPMF_le_of_abs_le hσ ?_
    rw [abs_of_nonpos (not_lt.1 ha), abs_of_nonpos (by omega)]
    omega
  calc ∑ a ∈ F, ENNReal.ofReal (p (a - 1) - p a)
      = ∑ a ∈ F.filter (0 < ·), ENNReal.ofReal (p (a - 1) - p a) := by
        rw [Finset.sum_filter]
        exact Finset.sum_congr rfl fun a ha => by
          split_ifs with h
          · rfl
          · exact hzero a ha h
    _ ≤ ∑ a ∈ (Finset.range K).image (fun i : ℕ => (i : ℤ) + 1),
          ENNReal.ofReal (p (a - 1) - p a) := by
        refine Finset.sum_le_sum_of_subset fun a ha => ?_
        obtain ⟨haF, hpos⟩ := Finset.mem_filter.1 ha
        refine Finset.mem_image.2 ⟨a.toNat - 1, Finset.mem_range.2 ?_, by omega⟩
        have : a.toNat ≤ K := Finset.le_sup (f := Int.toNat) haF
        omega
    _ = ∑ i ∈ Finset.range K, ENNReal.ofReal (p i - p (i + 1)) := by
        rw [Finset.sum_image fun i _ j _ h => by exact_mod_cast add_right_cancel h]
        refine Finset.sum_congr rfl fun i _ => ?_
        congr 2; ring_nf
    _ = ENNReal.ofReal (∑ i ∈ Finset.range K, (p i - p (i + 1))) := by
        refine (ENNReal.ofReal_sum_of_nonneg fun i _ => sub_nonneg.2 ?_).symm
        refine discreteGaussianPMF_le_of_abs_le hσ ?_
        rw [abs_of_nonneg (by omega), abs_of_nonneg (by omega)]
        omega
    _ ≤ ENNReal.ofReal (p 0) := by
        refine ENNReal.ofReal_le_ofReal ?_
        have h := Finset.sum_range_sub' (fun i : ℕ => p i) K
        push_cast at h
        rw [h]
        simpa using discreteGaussianPMF_nonneg σ 0 hσ K

/-- The mass of a point after the unit shift is that of the point before it. -/
theorem map_add_one_singleton (a : ℤ) :
    (discreteGaussianMeasure σ 0).map (· + 1) {a} = discreteGaussianMeasure σ 0 {a - 1} := by
  rw [Measure.map_apply (Measurable.of_discrete) (measurableSet_singleton a)]
  congr 1
  ext x
  simp only [Set.mem_preimage, Set.mem_singleton_iff]
  omega

/-- **The unit shift.** Shifting the discrete Gaussian by one moves it, in statistical distance,
by at most the mass of its mode. -/
theorem statEDist_map_add_one (hσ : 0 < σ) :
    ((discreteGaussianMeasure σ 0).map (· + 1)).statEDist (discreteGaussianMeasure σ 0) ≤
      ENNReal.ofReal (discreteGaussianPMF σ 0 0) := by
  have hsub : ∀ x y : ℤ, ENNReal.ofReal (discreteGaussianPMF σ 0 x) -
      ENNReal.ofReal (discreteGaussianPMF σ 0 y) =
      ENNReal.ofReal (discreteGaussianPMF σ 0 x - discreteGaussianPMF σ 0 y) := fun x y =>
    (ENNReal.ofReal_sub _ (discreteGaussianPMF_nonneg σ 0 hσ y)).symm
  refine (statEDist_le_max_tsum _ _).trans (max_le ?_ ?_)
  · -- The increases `p (a - 1) - p a`, positive for `a ≥ 1`.
    simp only [map_add_one_singleton, discreteGaussianMeasure_singleton, hsub]
    exact tsum_ofReal_sub_le hσ
  · -- The decreases, the same sum reflected by `a ↦ 1 - a`.
    simp only [map_add_one_singleton, discreteGaussianMeasure_singleton, hsub]
    rw [← (Equiv.subLeft (1 : ℤ)).tsum_eq]
    refine le_of_eq_of_le (tsum_congr fun b => ?_) (tsum_ofReal_sub_le hσ)
    simp only [Equiv.subLeft_apply]
    rw [← discreteGaussianPMF_neg (1 - b), ← discreteGaussianPMF_neg (1 - b - 1)]
    congr 3 <;> ring

/-- The mass of the mode is `1 / S`. -/
theorem discreteGaussianPMF_zero :
    discreteGaussianPMF σ 0 0 = 1 / discreteGaussianSum σ 0 := by
  simp [discreteGaussianPMF, discreteGaussianWeight]

/-- **The normalisation is at least `⌊σ⌋ + 1/2`**: each of the `2 ⌊σ⌋ + 1` weights with
`|x| ≤ σ` is at least `1/2`. -/
theorem le_discreteGaussianSum (hσ : 0 < σ) :
    (⌊σ⌋₊ : ℝ) + 1 / 2 ≤ discreteGaussianSum σ 0 := by
  set n := ⌊σ⌋₊
  have hn : (n : ℝ) ≤ σ := Nat.floor_le hσ.le
  have hhalf : ∀ z ∈ Finset.Icc (-(n : ℤ)) n, 1 / 2 ≤ discreteGaussianWeight σ 0 z := by
    intro z hz
    obtain ⟨h1, h2⟩ := Finset.mem_Icc.1 hz
    have hz' : (z : ℝ) ^ 2 ≤ σ ^ 2 := by
      have : |(z : ℝ)| ≤ σ := by
        rw [abs_le]
        constructor
        · have : (-(n : ℤ) : ℝ) ≤ z := by exact_mod_cast h1
          push_cast at this
          linarith
        · have : (z : ℝ) ≤ (n : ℤ) := by exact_mod_cast h2
          push_cast at this
          linarith
      calc (z : ℝ) ^ 2 = |(z : ℝ)| ^ 2 := (sq_abs _).symm
        _ ≤ σ ^ 2 := pow_le_pow_left₀ (abs_nonneg _) this 2
    have hσ2 : 0 < 2 * σ ^ 2 := by positivity
    have hfrac : (z : ℝ) ^ 2 / (2 * σ ^ 2) ≤ 1 / 2 := by
      rw [div_le_iff₀ hσ2]
      linarith
    unfold discreteGaussianWeight
    have := Real.add_one_le_exp (-((z : ℝ) - 0) ^ 2 / (2 * σ ^ 2))
    have hneg : -((z : ℝ) - 0) ^ 2 / (2 * σ ^ 2) = -((z : ℝ) ^ 2 / (2 * σ ^ 2)) := by
      rw [sub_zero, neg_div]
    rw [hneg] at this ⊢
    linarith
  calc (n : ℝ) + 1 / 2 ≤ ∑ _z ∈ Finset.Icc (-(n : ℤ)) n, (1 / 2 : ℝ) := by
        rw [Finset.sum_const, Int.card_Icc, nsmul_eq_mul]
        have : ((n : ℤ) + 1 - -(n : ℤ)).toNat = 2 * n + 1 := by omega
        rw [this]
        push_cast
        linarith
    _ ≤ ∑ z ∈ Finset.Icc (-(n : ℤ)) n, discreteGaussianWeight σ 0 z := Finset.sum_le_sum hhalf
    _ ≤ discreteGaussianSum σ 0 :=
        (discreteGaussianSum_summable σ 0 hσ).sum_le_tsum _
          fun z _ => discreteGaussianWeight_nonneg σ 0 z

/-- **A shift by `c`** moves the discrete Gaussian by at most `|c| / S`. -/
theorem statEDist_map_add (hσ : 0 < σ) (c : ℤ) :
    ((discreteGaussianMeasure σ 0).map (· + c)).statEDist (discreteGaussianMeasure σ 0) ≤
      c.natAbs * ENNReal.ofReal (1 / discreteGaussianSum σ 0) := by
  set D := discreteGaussianMeasure σ 0
  set u := ENNReal.ofReal (1 / discreteGaussianSum σ 0)
  have hone : (D.map (· + 1)).statEDist D ≤ u := by
    simpa [u, discreteGaussianPMF_zero] using statEDist_map_add_one hσ
  -- Shifts by naturals, one step at a time.
  have hnat : ∀ n : ℕ, (D.map (· + (n : ℤ))).statEDist D ≤ n * u := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      have hcomp : D.map (· + ((n + 1 : ℕ) : ℤ)) = (D.map (· + 1)).map (· + (n : ℤ)) := by
        rw [Measure.map_map Measurable.of_discrete Measurable.of_discrete]
        congr 1
        funext x
        simp only [Function.comp_apply]
        push_cast
        ring
      calc (D.map (· + ((n + 1 : ℕ) : ℤ))).statEDist D
          ≤ ((D.map (· + 1)).map (· + (n : ℤ))).statEDist (D.map (· + (n : ℤ))) +
              (D.map (· + (n : ℤ))).statEDist D := by
            rw [hcomp]
            exact Measure.statEDist_triangle _ _ _
        _ ≤ u + n * u := add_le_add
            ((Measure.statEDist_map_le _ _ _ Measurable.of_discrete).trans hone) ih
        _ = ((n + 1 : ℕ) : ℝ≥0∞) * u := by push_cast; ring
  rcases Int.eq_nat_or_neg c with ⟨n, rfl | rfl⟩
  · simpa using hnat n
  · -- A shift by `-n` is the shift by `n` seen from the other side.
    have hback : (D.map (· + (n : ℤ))).map (· + -(n : ℤ)) = D := by
      rw [Measure.map_map Measurable.of_discrete Measurable.of_discrete,
        show ((· + -(n : ℤ)) ∘ (· + (n : ℤ))) = id from funext fun x => by simp, Measure.map_id]
    calc (D.map (· + -(n : ℤ))).statEDist D
        = (D.map (· + -(n : ℤ))).statEDist ((D.map (· + (n : ℤ))).map (· + -(n : ℤ))) := by
          rw [hback]
      _ ≤ D.statEDist (D.map (· + (n : ℤ))) :=
          Measure.statEDist_map_le _ _ _ Measurable.of_discrete
      _ = (D.map (· + (n : ℤ))).statEDist D := Measure.statEDist_comm _ _
      _ ≤ n * u := hnat n
      _ = (-(n : ℤ)).natAbs * u := by simp

end Gaussian

/-! ## Vectors -/

section Vector

variable (σ : ℝ)

/-- The `n`-fold product of the discrete Gaussian on `Fin n → ℤ`, coordinate `0` first. -/
noncomputable def gaussianVec : (n : ℕ) → Measure (Fin n → ℤ)
  | 0 => Measure.dirac 0
  | n + 1 => (discreteGaussianMeasure σ 0).bind fun x =>
      (gaussianVec n).map (fun v : Fin n → ℤ => (Fin.cons x v : Fin (n + 1) → ℤ))

variable {σ}

/-- The product is a probability measure. -/
theorem isProbabilityMeasure_gaussianVec (hσ : 0 < σ) :
    ∀ n, IsProbabilityMeasure (gaussianVec σ n)
  | 0 => by
    rw [gaussianVec]
    infer_instance
  | n + 1 => by
    have := isProbabilityMeasure_gaussianVec hσ n
    have := isProbabilityMeasure_discreteGaussianMeasure σ 0 hσ
    have hmap : ∀ x : ℤ, ((gaussianVec σ n).map
        (fun v : Fin n → ℤ => (Fin.cons x v : Fin (n + 1) → ℤ))) Set.univ = 1 := fun x => by
      rw [Measure.map_apply Measurable.of_discrete MeasurableSet.univ]
      simp
    constructor
    rw [gaussianVec, Measure.bind_apply MeasurableSet.univ Measurable.of_discrete.aemeasurable]
    simp [hmap]

/-- **A shift of the product by `c`** moves it by at most `(∑ⱼ |cⱼ|) / S`: shift one
coordinate at a time. -/
theorem statEDist_gaussianVec_map_add (hσ : 0 < σ) :
    ∀ (n : ℕ) (c : Fin n → ℤ),
      ((gaussianVec σ n).map (· + c)).statEDist (gaussianVec σ n) ≤
        (∑ j, (c j).natAbs : ℕ) * ENNReal.ofReal (1 / discreteGaussianSum σ 0)
  | 0, c => by
    have : (· + c) = (id : (Fin 0 → ℤ) → Fin 0 → ℤ) := funext fun _ => Subsingleton.elim _ _
    rw [this, Measure.map_id]
    simp
  | n + 1, c => by
    have := isProbabilityMeasure_gaussianVec hσ n
    have := isProbabilityMeasure_discreteGaussianMeasure σ 0 hσ
    set D := discreteGaussianMeasure σ 0
    set G := gaussianVec σ n
    set u := ENNReal.ofReal (1 / discreteGaussianSum σ 0)
    set t : Fin n → ℤ := Fin.tail c
    -- The kernel that shifts the tail by `t`, and the one that does not.
    let k (s : Fin n → ℤ) (x : ℤ) : Measure (Fin (n + 1) → ℤ) :=
      G.map fun v => (Fin.cons x (v + s) : Fin (n + 1) → ℤ)
    have hk : ∀ s, Measurable (k s) := fun _ => Measurable.of_discrete
    have hshift : (gaussianVec σ (n + 1)).map (· + c) = (D.map (· + c 0)).bind (k t) := by
      rw [gaussianVec, Measure.map_bind Measurable.of_discrete.aemeasurable
          Measurable.of_discrete.aemeasurable,
        Measure.bind_map Measurable.of_discrete.aemeasurable (hk t).aemeasurable]
      congr 1
      funext x
      rw [Measure.map_map Measurable.of_discrete Measurable.of_discrete]
      congr 1
      funext v
      refine funext fun j => Fin.cases ?_ (fun j => ?_) j
      · simp [t]
      · simp [t, Fin.tail]
    have hzero : gaussianVec σ (n + 1) = D.bind (k 0) := by
      rw [gaussianVec]
      congr 1
      funext x
      simp only [k, add_zero]
      rfl
    rw [hshift, hzero]
    calc ((D.map (· + c 0)).bind (k t)).statEDist (D.bind (k 0))
        ≤ ((D.map (· + c 0)).bind (k t)).statEDist (D.bind (k t)) +
            (D.bind (k t)).statEDist (D.bind (k 0)) := Measure.statEDist_triangle _ _ _
      _ ≤ (c 0).natAbs * u + (∑ j, (t j).natAbs : ℕ) * u := by
          refine add_le_add ?_ ?_
          · -- The first coordinate.
            have : ∀ x, IsSubprobabilityMeasure (k t x) := fun x => inferInstance
            exact (Measure.statEDist_bind_le _ _ _ (hk t)).trans (statEDist_map_add hσ (c 0))
          · -- The tail, for every first coordinate.
            refine (Measure.statEDist_bind_bind_le_lintegral D _ _ (hk t).aemeasurable
              (hk 0).aemeasurable (fun _ => (∑ j, (t j).natAbs : ℕ) * u)
              (Filter.Eventually.of_forall fun x => ?_)).trans ?_
            · have hmap : ∀ s : Fin n → ℤ, k s x =
                  (G.map (· + s)).map (fun v : Fin n → ℤ => (Fin.cons x v : Fin (n + 1) → ℤ)) := by
                intro s
                rw [Measure.map_map Measurable.of_discrete Measurable.of_discrete]
                rfl
              rw [hmap t, hmap 0]
              refine (Measure.statEDist_map_le _ _ _ Measurable.of_discrete).trans ?_
              have h0 : (G.map (· + (0 : Fin n → ℤ))) = G := by simp
              rw [h0]
              exact statEDist_gaussianVec_map_add hσ n t
            · rw [lintegral_const, measure_univ, mul_one]
      _ = (∑ j, (c j).natAbs : ℕ) * u := by
          rw [Fin.sum_univ_succ]
          simp only [t, Fin.tail]
          push_cast
          ring

/-- **The bound with the width.** For `σ > 1/2`, a shift of the product by `c` moves it by at
most `(∑ⱼ |cⱼ|) / (σ - 1/2)`. -/
theorem statEDist_gaussianVec_map_add_le (hσ : 1 / 2 < σ) (n : ℕ) (c : Fin n → ℤ) :
    ((gaussianVec σ n).map (· + c)).statEDist (gaussianVec σ n) ≤
      ENNReal.ofReal ((∑ j, (c j).natAbs : ℕ) / (σ - 1 / 2)) := by
  have hσ0 : 0 < σ := by linarith
  refine (statEDist_gaussianVec_map_add hσ0 n c).trans ?_
  have hS := le_discreteGaussianSum hσ0
  have hfloor : σ - 1 / 2 < (⌊σ⌋₊ : ℝ) + 1 / 2 := by
    have := Nat.lt_floor_add_one σ
    linarith
  have hpos : 0 < σ - 1 / 2 := by linarith
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _), mul_one_div]
  refine ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_left (Nat.cast_nonneg _) hpos ?_)
  linarith

end Vector

/-! ## Flooding modulo `Q` -/

section Flooding

variable {m : Type → Type*} [Monad m] [LawfulMonad m] [EvalDistSemantics m]
  [LawfulEvalDistSemantics m] {σ : ℝ}

/-- **Flooding with an approximate discrete Gaussian.** Let `sample` draw vectors within `ε` of
the product `D_σ^n` in statistical distance, and read them modulo `Q`. Shifting by `e`, whose
centred coordinates sum in absolute value to at most `B`, moves the result by at most
`B / (σ - 1/2) + 2 ε`. This is the hypothesis `hFlood` of `Assay.ApproxDec.IND_CPAD_Advantage_le`
with `noiseOK e` the bound on `e`. -/
theorem measureETVDist_add_flood_le {n Q : ℕ} [NeZero Q] (hσ : 1 / 2 < σ)
    (sample : m (Fin n → ℤ)) {ε : ℝ≥0∞} (hsample : 𝒟[sample].statEDist (gaussianVec σ n) ≤ ε)
    (e : Fin n → ZMod Q) {B : ℕ} (he : ∑ j, (e j).valMinAbs.natAbs ≤ B) :
    letI : MeasurableSpace (Fin n → ZMod Q) := ⊤
    measureETVDist ((e + ·) <$> ((fun v j => (v j : ZMod Q)) <$> sample))
        ((fun v j => (v j : ZMod Q)) <$> sample) ≤
      ENNReal.ofReal (B / (σ - 1 / 2)) + 2 * ε := by
  let : MeasurableSpace (Fin n → ZMod Q) := ⊤
  set f : (Fin n → ℤ) → Fin n → ZMod Q := fun v j => (v j : ZMod Q)
  set c : Fin n → ℤ := fun j => (e j).valMinAbs
  set μ := 𝒟[sample]
  set G := gaussianVec σ n
  have hf : Measurable f := Measurable.of_discrete
  have hg : Measurable (e + · : (Fin n → ZMod Q) → Fin n → ZMod Q) := measurable_from_top
  -- Shifting by `e` after reading modulo `Q` is shifting by `c` before.
  have hcomm : (e + ·) ∘ f = f ∘ (· + c) := by
    funext v
    funext j
    simp [f, c, add_comm]
  have hshift : (G.map f).map (e + ·) = (G.map (· + c)).map f := by
    rw [Measure.map_map hg hf, Measure.map_map hf Measurable.of_discrete, hcomm]
  simp only [measureETVDist, evalDist_map sample hf, evalDist_map _ hg]
  calc ((μ.map f).map (e + ·)).statEDist (μ.map f)
      ≤ ((μ.map f).map (e + ·)).statEDist ((G.map f).map (e + ·)) +
          (((G.map f).map (e + ·)).statEDist (G.map f) + (G.map f).statEDist (μ.map f)) :=
        (Measure.statEDist_triangle _ _ _).trans
          (add_le_add le_rfl (Measure.statEDist_triangle _ _ _))
    _ ≤ ε + (ENNReal.ofReal (B / (σ - 1 / 2)) + ε) := by
        refine add_le_add ?_ (add_le_add ?_ ?_)
        · exact ((Measure.statEDist_map_le _ _ _ hg).trans
            (Measure.statEDist_map_le _ _ _ hf)).trans hsample
        · rw [hshift]
          refine (Measure.statEDist_map_le _ _ _ hf).trans
            ((statEDist_gaussianVec_map_add_le hσ n c).trans
              (ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right ?_ (by linarith))))
          exact_mod_cast he
        · rw [Measure.statEDist_comm]
          exact (Measure.statEDist_map_le _ _ _ hf).trans hsample
    _ = ENNReal.ofReal (B / (σ - 1 / 2)) + 2 * ε := by ring

/-- The noise bound of `IND_CPAD_Advantage_le_of_gaussian`: the centred coordinates sum in
absolute value to at most `B`. -/
def NoiseWithin {n Q : ℕ} (B : ℕ) (e : Fin n → ZMod Q) : Prop :=
  ∑ j, (e j).valMinAbs.natAbs ≤ B

/-- The noise bound is decidable. -/
instance {n Q B : ℕ} : DecidablePred (NoiseWithin (n := n) (Q := Q) B) :=
  fun _ => inferInstanceAs (Decidable (_ ≤ _))

/-- **IND-CPA^D with Gaussian flooding.** For a scheme whose decryption values lie in
`Fin n → ZMod Q`, flooded by a sampler within `ε` of `D_σ^n` read modulo `Q`, and an adversary
making at most `qD` decryption queries: the IND-CPA^D advantage is at most the IND-CPA advantage
of the named reduction, plus `2 qD (B / (σ - 1/2) + 2 ε)`, plus the probabilities, under either
bit, that a decryption in the simulated game carries a noise beyond `B`. -/
theorem IND_CPAD_Advantage_le_of_gaussian {M PK SK C G : Type} [DecidableEq M] {n Q : ℕ}
    [NeZero Q] (encAlg : AsymmEncAlg ProbComp M PK SK C)
    (hom : ApproxDec.HomEval M PK SK C G (Fin n → ZMod Q)) (hσ : 1 / 2 < σ)
    (sample : ProbComp (Fin n → ℤ)) {ε : ℝ≥0∞}
    (hsample : 𝒟[sample].statEDist (gaussianVec σ n) ≤ ε) (B : ℕ)
    (adversary : ApproxDec.Adversary M PK C G (Fin n → ZMod Q)) {qD : ℕ}
    (hq : ∀ pk, (adversary pk).IsQueryBoundP
      (fun t => ApproxDec.isDecryption M C G (Fin n → ZMod Q) t = true) qD) :
    ApproxDec.IND_CPAD_Advantage encAlg hom ((fun v j => (v j : ZMod Q)) <$> sample)
        adversary ≤
      encAlg.IND_CPA_Advantage (ApproxDec.reduction encAlg hom
          ((fun v j => (v j : ZMod Q)) <$> sample) adversary) +
        2 * (qD * (ENNReal.ofReal (B / (σ - 1 / 2)) + 2 * ε)) +
        ApproxDec.noiseFailure encAlg hom ((fun v j => (v j : ZMod Q)) <$> sample)
          (NoiseWithin B) adversary true +
        ApproxDec.noiseFailure encAlg hom ((fun v j => (v j : ZMod Q)) <$> sample)
          (NoiseWithin B) adversary false :=
  ApproxDec.IND_CPAD_Advantage_le encAlg hom _ (NoiseWithin B)
    (fun e he => measureETVDist_add_flood_le hσ sample hsample e he) adversary hq

end Flooding

end Assay.GaussianShift
