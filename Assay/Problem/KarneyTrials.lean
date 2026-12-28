/-
  Assay - machine-checked cryptographic reference specifications
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/hatter6822/Orbcrypt/blob/main/LICENSE
-/
module

public import Assay.Problem.Karney
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.SpecialFunctions.Exponential

/-!
# The Bernoulli trials of Karney's sampler, from uniform reals

Karney's Algorithm D (`Assay.Problem.Karney`) draws Bernoulli trials of probability
`e^(-1/2)` (Algorithm H) and `e^(-x(2k + x)/(2k + 2))` (Algorithm B), and the geometric
number of successes of the first before a failure (Algorithm G). Each trial is von Neumann's
method on uniform reals in `[0, 1]`: from the state `y = x`, a pass draws `z`, and stops if
`z ≥ y`; it then draws `r`, and stops if `r ≥ f`; otherwise the state becomes `z`. The trial
succeeds when the number of completed passes is even. Algorithm H is the case `x = 1/2`,
`f = 1`, and Algorithm B the case `f = (2k + x) / (2k + 2)`.

The probability of at least `m` passes is the probability that `m` uniform reals decrease from
`x`, each with its test `r < f` passed: `(f x)^m / m!` (`passes_eq`). The success probability
is then `∑ (-f x)^m / m! = e^(-f x)` (`runLaw_eq_bernoulli`).

## Main results

* `passes_eq`: at least `m` passes with probability `(f x)^m / m!`.
* `runLaw_eq_bernoulli`: the trial succeeds with probability `e^(-f x)`.
* `algorithmH_eq`, `algorithmB_eq`: Algorithms H and B are the Bernoulli trials of
  `Assay.Karney.round`.
* `geometric_eq_algorithmG`: `Assay.Karney.geometric` is the law of the number of successes of
  Algorithm H before its first failure.
* `karneyUniform_eq_discreteGaussianMeasure`: Algorithm D with Algorithms G, H and B on uniform
  reals draws exactly from `D_{σ,μ}`.
-/

@[expose] public section

open MeasureTheory ENNReal Set Nat

namespace Assay.Karney

/-- The probability that von Neumann's loop, from the state `y`, makes at least `m` passes. A
pass draws `z` and `r` uniform in `[0, 1]`, and continues, in the state `z`, when `z < y` and
`r < f`. -/
noncomputable def passes (f : ℝ) : ℕ → ℝ → ℝ≥0∞
  | 0, _ => 1
  | m + 1, y => ∫⁻ z in Icc (0 : ℝ) 1, ∫⁻ r in Icc (0 : ℝ) 1,
      if z < y ∧ r < f then passes f m z else 0

/-- The law of the trial from the state `x`: success when the number of passes is even. -/
noncomputable def runLaw (f x : ℝ) : Measure Bool :=
  (∑' m, (passes f (2 * m) x - passes f (2 * m + 1) x)) • Measure.dirac true +
    (∑' m, (passes f (2 * m + 1) x - passes f (2 * m + 2) x)) • Measure.dirac false

/-- The test `r < f`, for `r` uniform in `[0, 1]`, passes with probability `f`. -/
theorem lintegral_Icc_ite_lt {f : ℝ} (hf1 : f ≤ 1) (c : ℝ≥0∞) :
    ∫⁻ r in Icc (0 : ℝ) 1, (if r < f then c else 0) = c * ENNReal.ofReal f := by
  have h : (fun r : ℝ => if r < f then c else 0) = (Iio f).indicator fun _ => c := by
    funext r; simp [Set.indicator, Set.mem_Iio]
  rw [h, lintegral_indicator_const measurableSet_Iio, Measure.restrict_apply measurableSet_Iio]
  have hs : Iio f ∩ Icc (0 : ℝ) 1 = Ico 0 f := by
    ext r; simp only [mem_inter_iff, mem_Iio, mem_Icc, mem_Ico]; constructor
    · rintro ⟨h1, h2, -⟩; exact ⟨h2, h1⟩
    · rintro ⟨h1, h2⟩; exact ⟨h2, h1, by linarith⟩
  rw [hs, Real.volume_Ico, sub_zero]

/-- The integral of `f^(m+1) z^m / m!` over `[0, y)`, for `y ∈ [0, 1]`, is `(f y)^(m+1)/(m+1)!`. -/
theorem lintegral_Icc_ite_pow {f y : ℝ} (hf0 : 0 ≤ f) (hy0 : 0 ≤ y) (hy1 : y ≤ 1) (m : ℕ) :
    ∫⁻ z in Icc (0 : ℝ) 1, (if z < y then
        ENNReal.ofReal ((f * z) ^ m / m !) * ENNReal.ofReal f else 0) =
      ENNReal.ofReal ((f * y) ^ (m + 1) / (m + 1) !) := by
  -- Restrict to `[0, y)`, then to `(0, y]`, and integrate the power.
  set g : ℝ → ℝ := fun z => f ^ (m + 1) / m ! * z ^ m
  have hfun : ∀ z ∈ Icc (0 : ℝ) 1, (if z < y then
      ENNReal.ofReal ((f * z) ^ m / m !) * ENNReal.ofReal f else 0) =
        (Iio y).indicator (fun z => ENNReal.ofReal (g z)) z := by
    intro z hz
    by_cases h : z < y
    · simp only [h, ↓reduceIte]
      rw [Set.indicator_of_mem (mem_Iio.2 h), ← ENNReal.ofReal_mul (by
        have := hz.1; positivity)]
      congr 1
      simp only [g, mul_pow, pow_succ]
      ring
    · simp only [h, ↓reduceIte]
      rw [Set.indicator_of_notMem (by simpa using h)]
  rw [setLIntegral_congr_fun measurableSet_Icc hfun, lintegral_indicator measurableSet_Iio,
    Measure.restrict_restrict measurableSet_Iio]
  have hs : Iio y ∩ Icc (0 : ℝ) 1 = Ico 0 y := by
    ext r; simp only [mem_inter_iff, mem_Iio, mem_Icc, mem_Ico]; constructor
    · rintro ⟨h1, h2, -⟩; exact ⟨h2, h1⟩
    · rintro ⟨h1, h2⟩; exact ⟨h2, h1, by linarith⟩
  have hcont : Continuous g := by fun_prop
  rw [hs, Measure.restrict_congr_set Ico_ae_eq_Ioc, ← ofReal_integral_eq_lintegral_ofReal
    (hcont.integrableOn_Icc.mono_set Ioc_subset_Icc_self)
    ((ae_restrict_iff' measurableSet_Ioc).2 (Filter.Eventually.of_forall fun z hz => by
      have := hz.1.le; positivity)), ← intervalIntegral.integral_of_le hy0]
  congr 1
  simp only [g]
  rw [intervalIntegral.integral_const_mul, integral_pow]
  rw [Nat.factorial_succ]
  push_cast
  field_simp
  ring

/-- **The passes.** From a state `y ∈ [0, 1]`, with `f ∈ [0, 1]`, the loop makes at least `m`
passes with probability `(f y)^m / m!`: `m` uniform reals decrease from `y`, each test passing
with probability `f`. -/
theorem passes_eq {f : ℝ} (hf0 : 0 ≤ f) (hf1 : f ≤ 1) :
    ∀ (m : ℕ) {y : ℝ}, 0 ≤ y → y ≤ 1 → passes f m y = ENNReal.ofReal ((f * y) ^ m / m !)
  | 0, y, _, _ => by simp [passes]
  | m + 1, y, hy0, hy1 => by
    rw [passes]
    have hin : ∀ z ∈ Icc (0 : ℝ) 1, (∫⁻ r in Icc (0 : ℝ) 1,
        if z < y ∧ r < f then passes f m z else 0) =
          if z < y then ENNReal.ofReal ((f * z) ^ m / m !) * ENNReal.ofReal f else 0 := by
      intro z hz
      by_cases h : z < y
      · simp only [h, true_and, ite_true]
        rw [lintegral_Icc_ite_lt hf1, passes_eq hf0 hf1 m hz.1 hz.2]
      · simp [h]
    rw [setLIntegral_congr_fun measurableSet_Icc hin, lintegral_Icc_ite_pow hf0 hy0 hy1]

/-- The terms `(-t)^n / n!` of `e^(-t)`. -/
noncomputable def expTerm (t : ℝ) (n : ℕ) : ℝ := (-t) ^ n / n !

theorem summable_expTerm (t : ℝ) : Summable (expTerm t) :=
  Real.summable_pow_div_factorial (-t)

theorem tsum_expTerm (t : ℝ) : ∑' n, expTerm t n = Real.exp (-t) := by
  rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
  rfl

/-- An even term is `t^(2m) / (2m)!`, an odd one `-t^(2m+1) / (2m+1)!`. -/
theorem expTerm_even (t : ℝ) (m : ℕ) : expTerm t (2 * m) = t ^ (2 * m) / (2 * m) ! := by
  rw [expTerm, Even.neg_pow (even_two_mul m)]

theorem expTerm_odd (t : ℝ) (m : ℕ) :
    expTerm t (2 * m + 1) = -(t ^ (2 * m + 1) / (2 * m + 1) !) := by
  rw [expTerm, Odd.neg_pow (odd_two_mul_add_one m), neg_div]

/-- For `t ∈ [0, 1]` the terms `t^n / n!` decrease. -/
theorem pow_div_factorial_succ_le {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (n : ℕ) :
    t ^ (n + 1) / (n + 1) ! ≤ t ^ n / n ! := by
  have hf : (n ! : ℝ) ≤ (n + 1) ! := by exact_mod_cast Nat.factorial_le (Nat.le_succ n)
  have hpos : (0 : ℝ) < n ! := by exact_mod_cast Nat.factorial_pos n
  calc t ^ (n + 1) / (n + 1) ! ≤ t ^ n / (n + 1) ! :=
        div_le_div_of_nonneg_right (pow_le_pow_of_le_one ht0 ht1 (Nat.le_succ n)) (by positivity)
    _ ≤ t ^ n / n ! := by gcongr

/-- **The trial succeeds with probability `e^(-f x)`.** -/
theorem runLaw_eq_bernoulli {f x : ℝ} (hf0 : 0 ≤ f) (hf1 : f ≤ 1) (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    runLaw f x = bernoulli (ENNReal.ofReal (Real.exp (-(f * x)))) := by
  set t := f * x
  have ht0 : 0 ≤ t := mul_nonneg hf0 hx0
  have ht1 : t ≤ 1 := by nlinarith
  have hp : ∀ n, passes f n x = ENNReal.ofReal (t ^ n / n !) := fun n => passes_eq hf0 hf1 n hx0 hx1
  have hsum := summable_expTerm t
  have hev : Summable fun m => expTerm t (2 * m) :=
    hsum.comp_injective (mul_right_injective₀ two_ne_zero)
  have hod : Summable fun m => expTerm t (2 * m + 1) :=
    hsum.comp_injective fun a b h => by simpa using h
  have hod2 : Summable fun m => expTerm t (2 * m + 2) :=
    hsum.comp_injective fun a b h => by simpa using h
  -- Successes: `∑ (t^(2m)/(2m)! - t^(2m+1)/(2m+1)!) = ∑ (-t)^n / n! = e^(-t)`.
  have htrue : ∑' m, (passes f (2 * m) x - passes f (2 * m + 1) x) =
      ENNReal.ofReal (Real.exp (-t)) := by
    have hterm : ∀ m, passes f (2 * m) x - passes f (2 * m + 1) x =
        ENNReal.ofReal (expTerm t (2 * m) + expTerm t (2 * m + 1)) := fun m => by
      rw [hp, hp, ← ENNReal.ofReal_sub _ (by positivity), expTerm_even, expTerm_odd, sub_eq_add_neg]
    rw [tsum_congr hterm, ← ENNReal.ofReal_tsum_of_nonneg (fun m => by
      rw [expTerm_even, expTerm_odd, ← sub_eq_add_neg]
      exact sub_nonneg.2 (pow_div_factorial_succ_le ht0 ht1 _)) (hev.add hod),
      Summable.tsum_add hev hod, tsum_even_add_odd hev hod, tsum_expTerm]
  -- Failures: `∑ (t^(2m+1)/(2m+1)! - t^(2m+2)/(2m+2)!) = 1 - e^(-t)`.
  have hfalse : ∑' m, (passes f (2 * m + 1) x - passes f (2 * m + 2) x) =
      ENNReal.ofReal (1 - Real.exp (-t)) := by
    have hterm : ∀ m, passes f (2 * m + 1) x - passes f (2 * m + 2) x =
        ENNReal.ofReal (-(expTerm t (2 * m + 1) + expTerm t (2 * m + 2))) := fun m => by
      have h2 : expTerm t (2 * m + 2) = t ^ (2 * m + 2) / (2 * m + 2) ! := by
        rw [show 2 * m + 2 = 2 * (m + 1) by ring, expTerm_even]
      rw [hp, hp, ← ENNReal.ofReal_sub _ (by positivity), expTerm_odd, h2]
      ring_nf
    have hshift : Summable fun n => expTerm t (n + 1) := (summable_nat_add_iff 1).2 hsum
    have hsplit : ∑' m, (expTerm t (2 * m + 1) + expTerm t (2 * m + 2)) =
        ∑' n, expTerm t (n + 1) := by
      rw [Summable.tsum_add hod hod2]
      exact tsum_even_add_odd (f := fun n => expTerm t (n + 1)) hod hod2
    rw [tsum_congr hterm, ← ENNReal.ofReal_tsum_of_nonneg (fun m => by
      have h2 : expTerm t (2 * m + 2) = t ^ (2 * m + 1 + 1) / (2 * m + 1 + 1) ! := by
        rw [show 2 * m + 1 + 1 = 2 * (m + 1) by ring, expTerm_even]
      rw [expTerm_odd, h2, neg_add, neg_neg, ← sub_eq_add_neg]
      exact sub_nonneg.2 (pow_div_factorial_succ_le ht0 ht1 _)) (hod.add hod2).neg,
      tsum_neg, hsplit]
    congr 1
    have h0 := hsum.tsum_eq_zero_add
    rw [tsum_expTerm] at h0
    simp only [expTerm, pow_zero, Nat.factorial_zero, Nat.cast_one, div_one] at h0
    simp only [expTerm]
    linarith
  rw [runLaw, htrue, hfalse, bernoulli, ENNReal.ofReal_sub _ (Real.exp_pos _).le, ofReal_one]

/-! ## Algorithms H, B and G -/

/-- Algorithm H: the trial from the state `1/2` with every test `r < 1` passing. -/
noncomputable def algorithmH : Measure Bool := runLaw 1 (1 / 2)

/-- Algorithm B for `k` and `x`: the trial from the state `x` with the test
`r < (2k + x) / (2k + 2)`. -/
noncomputable def algorithmB (k : ℕ) (x : ℝ) : Measure Bool :=
  runLaw ((2 * k + x) / (2 * k + 2)) x

/-- Algorithm G: the number of successes of Algorithm H before its first failure. -/
noncomputable def algorithmG : Measure ℕ :=
  Measure.sum fun k => (algorithmH {true} ^ k * algorithmH {false}) • Measure.dirac k

/-- **Algorithm H succeeds with probability `e^(-1/2)`.** -/
theorem algorithmH_eq : algorithmH = bernoulli (ENNReal.ofReal halfExp) := by
  rw [algorithmH, runLaw_eq_bernoulli zero_le_one le_rfl (by norm_num) (by norm_num), halfExp,
    one_mul]

/-- **Algorithm B succeeds with probability `e^(-x(2k + x)/(2k + 2))`**, for `x ∈ [0, 1]`. -/
theorem algorithmB_eq (k : ℕ) {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    algorithmB k x = bernoulli (ENNReal.ofReal (trialB k x)) := by
  have hd : (0 : ℝ) < 2 * k + 2 := by positivity
  rw [algorithmB, runLaw_eq_bernoulli (div_nonneg (by positivity) hd.le)
    ((div_le_one hd).2 (by linarith)) hx0 hx1, trialB]
  congr 3
  field_simp

/-- **Algorithm G** returns `k` with probability `(1 - e^(-1/2)) e^(-k/2)`: its law is the
geometric law of `Assay.Karney.round`. -/
theorem geometric_eq_algorithmG : geometric = algorithmG := by
  have h1 : 0 ≤ 1 - halfExp := by linarith [halfExp_lt_one]
  have htrue : algorithmH {true} = ENNReal.ofReal halfExp := by
    rw [algorithmH_eq, bernoulli_true]
  have hfalse : algorithmH {false} = ENNReal.ofReal (1 - halfExp) := by
    rw [algorithmH_eq, ENNReal.ofReal_sub _ halfExp_pos.le, ofReal_one]
    simp [bernoulli]
  rw [geometric, algorithmG, htrue, hfalse]
  congr 1
  funext k
  rw [← ENNReal.ofReal_pow halfExp_pos.le, ← ENNReal.ofReal_mul (pow_nonneg halfExp_pos.le k),
    mul_comm (halfExp ^ k)]

/-! ## Algorithm D on uniform reals -/

open Classical in
/-- A round of Algorithm D with Algorithms G, H and B on uniform reals is the round with exact
trials. -/
theorem roundWith_algorithms {σ : ℝ} (hσ : 0 < σ) (μ : ℝ) :
    roundWith algorithmG algorithmH algorithmB σ μ = round σ μ := by
  rw [round, ← geometric_eq_algorithmG, ← algorithmH_eq, roundWith, roundWith]
  congr 1; funext k; congr 1; funext p
  split_ifs
  · congr 1; funext b; congr 1; funext j
    split_ifs with ha
    · rw [algorithmB_eq k (offset_nonneg hσ μ k b j) ha.1.le]
    · rfl
  · rfl

/-- Algorithm D with Algorithms G, H and B on uniform reals. -/
noncomputable def karneyUniform (σ μ : ℝ) : Measure ℤ :=
  repeatRound (roundWith algorithmG algorithmH algorithmB σ μ)

/-- **Karney's sampler is exact**: Algorithm D, with its trials made by von Neumann's method on
uniform reals, draws from the discrete Gaussian `D_{σ,μ}`. -/
theorem karneyUniform_eq_discreteGaussianMeasure {σ : ℝ} (hσ : 0 < σ) (μ : ℝ) :
    karneyUniform σ μ = LatticeCrypto.discreteGaussianMeasure σ μ := by
  rw [karneyUniform, roundWith_algorithms hσ]
  exact karney_eq_discreteGaussianMeasure hσ μ

end Assay.Karney
