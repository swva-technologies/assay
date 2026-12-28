/-
  Assay - machine-checked cryptographic reference specifications
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/hatter6822/Orbcrypt/blob/main/LICENSE
-/
module

public import Assay.Problem.GaussianShift
public import Assay.Problem.RenyiTwo

/-!
# Gaussian flooding in Rényi divergence

The order-two Rényi divergence (`Assay.RenyiTwo.renyiTwo`) between a discrete Gaussian shifted by
an integer `c` and itself is exactly `exp (c² / σ²)`, and between the product `D_σ^n` shifted by
`c` and itself `exp (‖c‖² / σ²)`. A sampler whose masses are within a factor `1 + ε` of the
Gaussian's, both ways, pays `(1 + ε)³` more. With the adaptive composition of `RenyiTwo`, this
bounds flooded decryption against `q` adaptive queries by `√(exp (q B / σ²) - 1) / 2` in total
variation for noise of squared norm at most `B`: the square-root dependence on the queries and the
norm that divergence-based analyses of noise flooding rely on.

## Main results

* `tsum_shift_sq_div`: `∑_z D_σ(z - c)² / D_σ(z) = exp (c² / σ²)`.
* `tsum_gaussianVec_shift_sq_div`: the same for `D_σ^n`, with `‖c‖²`.
* `renyiTwo_add_flood_le`: a sampler within relative error `ε` of `D_σ^n`, read modulo `Q` and
  shifted by `e`, is within `(1 + ε)³ exp (‖c‖² / σ²)` of itself, `c` the centred lift of `e`.
* `IND_CPAD_Advantage_le_of_gaussian_renyi`: IND-CPA^D with such a flood, through
  `Assay.ApproxDec.IND_CPAD_Advantage_le_of_renyiTwo`: the IND-CPA advantage of the named
  reduction, plus `√(((1 + ε)³ exp (B / σ²))^qD - 1)`, plus the noise-failure probabilities.
-/

@[expose] public section

open MeasureTheory ENNReal LatticeCrypto OracleComp Assay.RenyiTwo Assay.GaussianShift

namespace Assay.GaussianRenyi

variable {σ : ℝ}

/-! ## The discrete Gaussian -/

/-- `ρ(z - c)² / ρ(z) = exp (c² / σ²) ρ(z - 2c)` for the Gaussian weight `ρ`. -/
theorem weight_sq_div (hσ : 0 < σ) (z c : ℤ) :
    discreteGaussianWeight σ 0 (z - c) ^ 2 / discreteGaussianWeight σ 0 z =
      Real.exp (c ^ 2 / σ ^ 2) * discreteGaussianWeight σ 0 (z - 2 * c) := by
  simp only [discreteGaussianWeight, sq (Real.exp _), ← Real.exp_add, ← Real.exp_sub]
  congr 1
  push_cast
  field_simp
  ring

/-- The masses of `D_σ` sum to one. -/
theorem tsum_ofReal_pmf (hσ : 0 < σ) :
    ∑' z : ℤ, ENNReal.ofReal (discreteGaussianPMF σ 0 z) = 1 := by
  rw [← ENNReal.ofReal_tsum_of_nonneg (discreteGaussianPMF_nonneg σ 0 hσ)
    (discreteGaussianPMF_summable σ 0 hσ), discreteGaussianPMF_sum_eq_one σ 0 hσ, ofReal_one]

/-- **The shifted discrete Gaussian in order-two divergence**:
`∑_z D_σ(z - c)² / D_σ(z) = exp (c² / σ²)`. -/
theorem tsum_shift_sq_div (hσ : 0 < σ) (c : ℤ) :
    ∑' z : ℤ, discreteGaussianMeasure σ 0 {z - c} ^ 2 / discreteGaussianMeasure σ 0 {z} =
      ENNReal.ofReal (Real.exp (c ^ 2 / σ ^ 2)) := by
  have hS := discreteGaussianSum_pos σ 0 hσ
  have hterm (z : ℤ) : discreteGaussianMeasure σ 0 {z - c} ^ 2 / discreteGaussianMeasure σ 0 {z} =
      ENNReal.ofReal (Real.exp (c ^ 2 / σ ^ 2)) *
        ENNReal.ofReal (discreteGaussianPMF σ 0 (z - 2 * c)) := by
    simp only [discreteGaussianMeasure_singleton]
    rw [← ENNReal.ofReal_pow (discreteGaussianPMF_nonneg σ 0 hσ _),
      ← ENNReal.ofReal_div_of_pos (discreteGaussianPMF_pos σ 0 hσ _),
      ← ENNReal.ofReal_mul (Real.exp_pos _).le]
    congr 1
    simp only [discreteGaussianPMF]
    have h := weight_sq_div hσ z c
    have hw := discreteGaussianWeight_pos σ 0 z
    rw [mul_div_assoc', ← h]
    field_simp
  simp only [hterm, ENNReal.tsum_mul_left]
  have h := (Equiv.subRight (2 * c)).tsum_eq (fun z => ENNReal.ofReal (discreteGaussianPMF σ 0 z))
  simp only [Equiv.subRight_apply] at h
  rw [h, tsum_ofReal_pmf hσ, mul_one]

/-! ## Vectors -/

/-- The mass of `D_σ^(n+1)` at `cons x w` is `D_σ(x)` times the mass of `D_σ^n` at `w`. -/
theorem gaussianVec_cons_singleton (n : ℕ) (x : ℤ) (w : Fin n → ℤ) :
    gaussianVec σ (n + 1) {(Fin.cons x w : Fin (n + 1) → ℤ)} =
      discreteGaussianMeasure σ 0 {x} * gaussianVec σ n {w} := by
  rw [gaussianVec, Measure.bind_apply (measurableSet_singleton _)
    Measurable.of_discrete.aemeasurable, lintegral_countable']
  have hpre (y : ℤ) : (gaussianVec σ n).map (fun v : Fin n → ℤ => (Fin.cons y v : Fin (n + 1) → ℤ))
      {(Fin.cons x w : Fin (n + 1) → ℤ)} = if y = x then gaussianVec σ n {w} else 0 := by
    rw [Measure.map_apply Measurable.of_discrete (measurableSet_singleton _)]
    split_ifs with h
    · subst h
      congr 1
      ext v
      simp [Fin.cons_inj]
    · convert measure_empty (μ := gaussianVec σ n)
      ext v
      simp [Fin.cons_inj, h]
  simp only [hpre, ite_mul, zero_mul]
  rw [tsum_ite_eq, mul_comm]

/-- `cons x w - c = cons (x - c 0) (w - tail c)`. -/
theorem cons_sub {n : ℕ} (x : ℤ) (w : Fin n → ℤ) (c : Fin (n + 1) → ℤ) :
    (Fin.cons x w : Fin (n + 1) → ℤ) - c = Fin.cons (x - c 0) (w - Fin.tail c) := by
  funext j
  refine Fin.cases ?_ (fun i => ?_) j <;> simp [Fin.tail]

/-- **The shifted product in order-two divergence**:
`∑_v D_σ^n(v - c)² / D_σ^n(v) = exp (‖c‖² / σ²)`. -/
theorem tsum_gaussianVec_shift_sq_div (hσ : 0 < σ) :
    ∀ (n : ℕ) (c : Fin n → ℤ), ∑' v, gaussianVec σ n {v - c} ^ 2 / gaussianVec σ n {v} =
      ENNReal.ofReal (Real.exp ((∑ j, c j ^ 2 : ℤ) / σ ^ 2))
  | 0, c => by
    rw [tsum_eq_single 0 fun v hv => absurd (Subsingleton.elim v 0) hv]
    simp [gaussianVec]
  | n + 1, c => by
    have := isProbabilityMeasure_gaussianVec hσ n
    have := isProbabilityMeasure_discreteGaussianMeasure σ 0 hσ
    rw [← (Fin.consEquiv fun _ : Fin (n + 1) => ℤ).tsum_eq]
    simp only [Fin.consEquiv, Equiv.coe_fn_mk]
    rw [tsum_prod (f := fun (x : ℤ) (w : Fin n → ℤ) =>
      gaussianVec σ (n + 1) {(Fin.cons x w : Fin (n + 1) → ℤ) - c} ^ 2 /
        gaussianVec σ (n + 1) {(Fin.cons x w : Fin (n + 1) → ℤ)})]
    simp only [cons_sub, gaussianVec_cons_singleton,
      mul_sq_div_mul (measure_ne_top _ _) (measure_ne_top _ _), ENNReal.tsum_mul_left,
      ENNReal.tsum_mul_right]
    rw [tsum_gaussianVec_shift_sq_div hσ n, tsum_shift_sq_div hσ, ← ENNReal.ofReal_mul
      (Real.exp_pos _).le, ← Real.exp_add, Fin.sum_univ_succ]
    congr 2
    push_cast
    simp only [Fin.tail]
    ring

/-! ## Samplers -/

/-- A sampler within relative error `ε` of `D_σ^n`: each of its masses is within a factor `1 + ε`
of the Gaussian's, in both directions. -/
def CloseToGaussian {n : ℕ} (σ : ℝ) (ε : ℝ≥0∞) (sample : ProbComp (Fin n → ℤ)) : Prop :=
  ∀ v, Pr{let x ← sample}[x = v] ≤ (1 + ε) * gaussianVec σ n {v} ∧
    gaussianVec σ n {v} ≤ (1 + ε) * Pr{let x ← sample}[x = v]

/-- A sampler within relative error `ε` of `D_σ^n`, shifted by `c`, is within
`(1 + ε)³ exp (‖c‖² / σ²)` of itself in order-two divergence. -/
theorem renyiTwo_shift_le {n : ℕ} (hσ : 0 < σ) {ε : ℝ≥0∞} (hε : ε ≠ ∞)
    {sample : ProbComp (Fin n → ℤ)} (hsample : CloseToGaussian σ ε sample) (c : Fin n → ℤ) :
    renyiTwo ((· + c) <$> sample) sample ≤
      (1 + ε) ^ 3 * ENNReal.ofReal (Real.exp ((∑ j, c j ^ 2 : ℤ) / σ ^ 2)) := by
  have h1 : (1 + ε) ≠ 0 := by simp
  have h1' : (1 + ε) ≠ ∞ := by simp [hε]
  have hmass (v : Fin n → ℤ) :
      Pr{let y ← (· + c) <$> sample}[y = v] = Pr{let x ← sample}[x = v - c] := by
    simp only [prEvent_map]
    congr 2
    funext x
    exact propext eq_sub_iff_add_eq.symm
  rw [← tsum_gaussianVec_shift_sq_div hσ n c, ← ENNReal.tsum_mul_left, renyiTwo]
  refine tsum_le_tsum fun v => ?_
  rw [hmass]
  calc Pr{let x ← sample}[x = v - c] ^ 2 / Pr{let x ← sample}[x = v]
      ≤ ((1 + ε) * gaussianVec σ n {v - c}) ^ 2 / (gaussianVec σ n {v} / (1 + ε)) := by
        refine ENNReal.div_le_div (pow_le_pow_left₀ bot_le (hsample _).1 2) ?_
        exact ENNReal.div_le_of_le_mul (by rw [mul_comm]; exact (hsample v).2)
    _ = (1 + ε) ^ 3 * (gaussianVec σ n {v - c} ^ 2 / gaussianVec σ n {v}) := by
        rw [div_eq_mul_inv _ (_ / _), ENNReal.inv_div (Or.inl h1') (Or.inl h1)]
        simp only [div_eq_mul_inv]
        ring

/-- The squared centred norm of `e` is at most `B`. -/
def NoiseSqWithin {n Q : ℕ} (B : ℕ) (e : Fin n → ZMod Q) : Prop :=
  ∑ j, (e j).valMinAbs ^ 2 ≤ (B : ℤ)

/-- The squared-norm bound is decidable. -/
instance {n Q B : ℕ} : DecidablePred (NoiseSqWithin (n := n) (Q := Q) B) :=
  fun _ => inferInstanceAs (Decidable (_ ≤ _))

/-- **Flooding modulo `Q` in order-two divergence.** A sampler within relative error `ε` of
`D_σ^n`, read modulo `Q` and shifted by `e` of squared centred norm at most `B`, is within
`(1 + ε)³ exp (B / σ²)` of itself. -/
theorem renyiTwo_add_flood_le {n Q : ℕ} [NeZero Q] (hσ : 0 < σ) {ε : ℝ≥0∞} (hε : ε ≠ ∞)
    {sample : ProbComp (Fin n → ℤ)} (hsample : CloseToGaussian σ ε sample)
    (e : Fin n → ZMod Q) {B : ℕ} (he : NoiseSqWithin B e) :
    renyiTwo ((e + ·) <$> ((fun v j => (v j : ZMod Q)) <$> sample))
        ((fun v j => (v j : ZMod Q)) <$> sample) ≤
      (1 + ε) ^ 3 * ENNReal.ofReal (Real.exp (B / σ ^ 2)) := by
  set f : (Fin n → ℤ) → Fin n → ZMod Q := fun v j => (v j : ZMod Q)
  set c : Fin n → ℤ := fun j => (e j).valMinAbs
  -- Shifting by `e` after reading modulo `Q` is shifting by `c` before.
  have hcomm : (e + ·) <$> (f <$> sample) = f <$> ((· + c) <$> sample) := by
    simp only [Functor.map_map]
    congr 1
    funext v
    funext j
    simp [f, c, add_comm]
  rw [hcomm]
  refine (renyiTwo_map_le _ _ f).trans ((renyiTwo_shift_le hσ hε hsample c).trans ?_)
  gcongr
  exact_mod_cast he

/-- **IND-CPA^D with Gaussian flooding, in Rényi divergence.** For a scheme whose decryption values
lie in `Fin n → ZMod Q`, flooded by a sampler within relative error `ε` of `D_σ^n` read modulo `Q`,
and an adversary making at most `qD` decryption queries: the IND-CPA^D advantage is at most the
IND-CPA advantage of the named reduction, plus `√(((1 + ε)³ exp (B / σ²))^qD - 1)`, plus the
probabilities, under either bit, that a decryption in the simulated game carries a noise of
squared centred norm beyond `B`. For small exponents the middle term is about
`√(qD (B / σ² + 3 ε))`. -/
theorem IND_CPAD_Advantage_le_of_gaussian_renyi {M PK SK C G : Type} [DecidableEq M] {n Q : ℕ}
    [NeZero Q] (encAlg : AsymmEncAlg ProbComp M PK SK C)
    (hom : ApproxDec.HomEval M PK SK C G (Fin n → ZMod Q)) (hσ : 0 < σ)
    (sample : ProbComp (Fin n → ℤ)) {ε : ℝ≥0∞} (hε : ε ≠ ∞)
    (hsample : CloseToGaussian σ ε sample) (B : ℕ)
    (adversary : ApproxDec.Adversary M PK C G (Fin n → ZMod Q)) {qD : ℕ}
    (hq : ∀ pk, (adversary pk).IsQueryBoundP
      (fun t => ApproxDec.isDecryption M C G (Fin n → ZMod Q) t = true) qD) :
    ApproxDec.IND_CPAD_Advantage encAlg hom ((fun v j => (v j : ZMod Q)) <$> sample)
        adversary ≤
      encAlg.IND_CPA_Advantage (ApproxDec.reduction encAlg hom
          ((fun v j => (v j : ZMod Q)) <$> sample) adversary) +
        (((1 + ε) ^ 3 * ENNReal.ofReal (Real.exp (B / σ ^ 2))) ^ qD - 1) ^ (1 / 2 : ℝ) +
        ApproxDec.noiseFailure encAlg hom ((fun v j => (v j : ZMod Q)) <$> sample)
          (NoiseSqWithin B) adversary true +
        ApproxDec.noiseFailure encAlg hom ((fun v j => (v j : ZMod Q)) <$> sample)
          (NoiseSqWithin B) adversary false := by
  have hK : 1 ≤ (1 + ε) ^ 3 * ENNReal.ofReal (Real.exp (B / σ ^ 2)) := by
    have h1 : (1 : ℝ≥0∞) ≤ (1 + ε) ^ 3 := one_le_pow₀ le_self_add
    have h2 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal (Real.exp (B / σ ^ 2)) := by
      rw [← ENNReal.ofReal_one]
      exact ENNReal.ofReal_le_ofReal (Real.one_le_exp (by positivity))
    simpa using mul_le_mul' h1 h2
  exact ApproxDec.IND_CPAD_Advantage_le_of_renyiTwo encAlg hom _ (NoiseSqWithin B) hK
    (fun e he => renyiTwo_add_flood_le hσ hε hsample e he) adversary hq

end Assay.GaussianRenyi
