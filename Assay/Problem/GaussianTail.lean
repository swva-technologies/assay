/-
  Assay - machine-checked cryptographic reference specifications
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/hatter6822/Orbcrypt/blob/main/LICENSE
-/
module

public import Assay.Problem.GaussianRenyi
public import Assay.Problem.FloodSwap

/-!
# Flooding with a sampler close to the Gaussian in total variation

`IND_CPAD_Advantage_le_of_gaussian_renyi` asks for a flooding sampler within relative error `ε`
of the discrete Gaussian `D_σ^n` read modulo `Q`, at every point. A sampler that cuts the
Gaussian off at a finite tail, as implementations do, misses points of positive mass, so no
relative error bounds it. This file removes that hypothesis: the flood only needs to be within
`η` of the folded Gaussian in total variation.

The proof builds, for each `ε > 0`, a sampler within relative error `ε` of the folded Gaussian
(`exists_sampler_close`: weights `⌊N p v⌋ + 1` for a large `N`, drawn uniformly from a sigma
type), and moves the IND-CPA^D game from the flood to it in total variation
(`Assay.ApproxDec.IND_CPAD_Advantage_le_of_renyiTwo_of_close`).

## Main results

* `statEDist_le_of_closeToGaussian`: relative error `ε` gives total variation at most `ε`.
* `foldedMass_pos`, `tsum_foldedMass`: the folded Gaussian has full support and mass one.
* `exists_sampler_close`: every distribution of full support on a finite type has samplers
  within any relative error `ε > 0`.
* `IND_CPAD_Advantage_le_of_gaussian_renyi_of_close`: IND-CPA^D for a flood within `η` of the
  folded Gaussian, with the divergence term at relative error `ε` and `6 qD (η + ε)` added.
-/

@[expose] public section

open MeasureTheory ENNReal LatticeCrypto OracleComp Assay.RenyiTwo Assay.GaussianShift

namespace Assay.GaussianRenyi

variable {σ : ℝ}

/-! ## The folded Gaussian -/

/-- Every integer vector has positive mass under `D_σ^n`. -/
theorem gaussianVec_singleton_pos (hσ : 0 < σ) : ∀ (n : ℕ) (w : Fin n → ℤ),
    0 < gaussianVec σ n {w}
  | 0, w => by
    rw [Subsingleton.elim w 0, gaussianVec, Measure.dirac_apply_of_mem rfl]
    exact one_pos
  | n + 1, w => by
    rw [← Fin.cons_self_tail w, gaussianVec_cons_singleton]
    exact ENNReal.mul_pos (discreteGaussianMeasure_singleton_pos σ 0 hσ _).ne'
      (gaussianVec_singleton_pos hσ n _).ne'

/-- Every residue vector has positive mass under the folded Gaussian. -/
theorem foldedMass_pos (hσ : 0 < σ) {n Q : ℕ} [NeZero Q] (u : Fin n → ZMod Q) :
    0 < foldedMass σ n Q u := by
  refine (gaussianVec_singleton_pos hσ n fun j => ((u j).val : ℤ)).trans_le
    (measure_mono ?_)
  intro w hw
  rw [Set.mem_singleton_iff] at hw
  subst hw
  funext j
  simp

/-- The folded Gaussian is the singleton masses of `D_σ^n` mapped modulo `Q`. -/
theorem map_singleton_eq_foldedMass {n Q : ℕ} (u : Fin n → ZMod Q) :
    letI : MeasurableSpace (Fin n → ZMod Q) := ⊤
    (gaussianVec σ n).map (fun v j => (v j : ZMod Q)) {u} = foldedMass σ n Q u := by
  let : MeasurableSpace (Fin n → ZMod Q) := ⊤
  exact Measure.map_apply Measurable.of_discrete (MeasurableSpace.measurableSet_top)

/-- The folded Gaussian has mass one. -/
theorem tsum_foldedMass (hσ : 0 < σ) {n Q : ℕ} [NeZero Q] :
    ∑ u : Fin n → ZMod Q, foldedMass σ n Q u = 1 := by
  let : MeasurableSpace (Fin n → ZMod Q) := ⊤
  have := isProbabilityMeasure_gaussianVec hσ (n := n)
  have hprob : IsProbabilityMeasure ((gaussianVec σ n).map fun v j => (v j : ZMod Q)) :=
    inferInstance
  rw [← measure_univ (μ := (gaussianVec σ n).map fun v j => (v j : ZMod Q)),
    ← Measure.tsum_indicator_apply_singleton _ _ MeasurableSet.univ, tsum_fintype]
  simp only [Set.indicator_univ, map_singleton_eq_foldedMass]

/-- **Relative error bounds total variation.** A sampler within relative error `ε` of the folded
Gaussian is within `ε` of it in total variation. -/
theorem statEDist_le_of_closeToGaussian (hσ : 0 < σ) {n Q : ℕ} [NeZero Q] {ε : ℝ≥0∞}
    {sample : ProbComp (Fin n → ZMod Q)} (hsample : CloseToGaussian σ ε sample) :
    letI : MeasurableSpace (Fin n → ZMod Q) := ⊤
    𝒟[sample].statEDist ((gaussianVec σ n).map fun v j => (v j : ZMod Q)) ≤ ε := by
  -- Pointwise, each excess is at most `ε` times the other mass; both masses sum to at most one.
  let : MeasurableSpace (Fin n → ZMod Q) := ⊤
  have hP : ∀ u, 𝒟[sample] {u} = Pr{let x ← sample}[x = u] := fun u =>
    (prEvent_eq_evalDist_singleton _ _).symm
  have hsum : ∑' u, 𝒟[sample] {u} ≤ 1 := by
    have h := Measure.tsum_indicator_apply_singleton 𝒟[sample] Set.univ MeasurableSet.univ
    simp only [Set.indicator_univ] at h
    rw [h]
    exact prob_le_one
  refine (statEDist_le_max_tsum _ _).trans (max_le ?_ ?_)
  · calc ∑' u, (𝒟[sample] {u} - (gaussianVec σ n).map (fun v j => (v j : ZMod Q)) {u})
        ≤ ∑' u, ε * foldedMass σ n Q u := by
          refine tsum_le_tsum fun u => ?_
          rw [map_singleton_eq_foldedMass, hP, tsub_le_iff_left]
          calc Pr{let x ← sample}[x = u] ≤ (1 + ε) * foldedMass σ n Q u := (hsample u).1
            _ = _ := by ring
      _ = ε := by rw [ENNReal.tsum_mul_left, tsum_fintype, tsum_foldedMass hσ, mul_one]
  · calc ∑' u, ((gaussianVec σ n).map (fun v j => (v j : ZMod Q)) {u} - 𝒟[sample] {u})
        ≤ ∑' u, ε * 𝒟[sample] {u} := by
          refine tsum_le_tsum fun u => ?_
          rw [map_singleton_eq_foldedMass, hP, tsub_le_iff_left]
          calc foldedMass σ n Q u ≤ (1 + ε) * Pr{let x ← sample}[x = u] := (hsample u).2
            _ = _ := by ring
      _ ≤ ε := by
          rw [ENNReal.tsum_mul_left]
          exact mul_le_of_le_one_right' hsum

/-! ## Samplers within a relative error -/

/-- The uniform draw from the sigma type `Σ v, Fin (w v)`, read at its first component, takes
each value `u` with probability `w u / ∑ v, w v`. -/
theorem prEvent_fst_uniformSample {V : Type} [Fintype V] [DecidableEq V] (w : V → ℕ)
    [SampleableType (Σ v, Fin (w v))] (u : V) :
    Pr{let x ← Sigma.fst <$> ($ᵗ (Σ v, Fin (w v)))}[x = u] =
      (w u : ℝ≥0∞) / (∑ v, w v : ℕ) := by
  have hcard : (Finset.univ.filter fun x : Σ v, Fin (w v) => x.1 = u).card = w u := by
    rw [Finset.card_filter, Fintype.sum_sigma]
    simp only [Finset.sum_boole]
    rw [Finset.sum_eq_single u (fun b _ hb => by simp [hb]) (by simp)]
    simp
  rw [prEvent_map, SampleableType.prEvent_uniformSample, Fintype.card_sigma, hcard]
  simp only [Fintype.card_fin, Nat.cast_sum]

/-- Integer weights `⌊N q v⌋ + 1` for a positive distribution `q` and a large enough `N` are
proportional to `q` within relative error `e`, in both directions. -/
theorem weights_close {V : Type} [Fintype V] (q : V → ℝ) (hq : ∑ v, q v = 1)
    (hpos : ∀ v, 0 < q v) {e : ℝ} (he : 0 < e) {N : ℕ}
    (hN : ∑ v, 1 / (e * q v) + Fintype.card V / e < N) (u : V) :
    ((⌊N * q u⌋₊ + 1 : ℕ) : ℝ) / (∑ v, (⌊N * q v⌋₊ + 1 : ℕ) : ℕ) ≤ (1 + e) * q u ∧
      q u ≤ (1 + e) * (((⌊N * q u⌋₊ + 1 : ℕ) : ℝ) / (∑ v, (⌊N * q v⌋₊ + 1 : ℕ) : ℕ)) := by
  -- With `x = N q`: `x ≤ ⌊x⌋ + 1 ≤ x + 1`, so the total lies between `N` and `N + |V|`.
  have hfl : ∀ v, (N : ℝ) * q v ≤ ((⌊N * q v⌋₊ + 1 : ℕ) : ℝ) ∧
      ((⌊N * q v⌋₊ + 1 : ℕ) : ℝ) ≤ N * q v + 1 := by
    intro v
    have h0 : 0 ≤ (N : ℝ) * q v := mul_nonneg (Nat.cast_nonneg _) (hpos v).le
    push_cast
    exact ⟨(Nat.lt_floor_add_one _).le, by linarith [Nat.floor_le h0]⟩
  have hsum1 : ((∑ v, (⌊N * q v⌋₊ + 1 : ℕ) : ℕ) : ℝ) = ∑ v, ((⌊N * q v⌋₊ + 1 : ℕ) : ℝ) := by
    push_cast; rfl
  have hNsum : ∑ v, (N : ℝ) * q v = N := by rw [← Finset.mul_sum, hq, mul_one]
  have hW1 : (N : ℝ) ≤ ((∑ v, (⌊N * q v⌋₊ + 1 : ℕ) : ℕ) : ℝ) := by
    rw [hsum1]
    calc (N : ℝ) = ∑ v, (N : ℝ) * q v := hNsum.symm
      _ ≤ _ := Finset.sum_le_sum fun v _ => (hfl v).1
  have hW2 : ((∑ v, (⌊N * q v⌋₊ + 1 : ℕ) : ℕ) : ℝ) ≤ N + Fintype.card V := by
    rw [hsum1]
    calc ∑ v, ((⌊N * q v⌋₊ + 1 : ℕ) : ℝ) ≤ ∑ v, ((N : ℝ) * q v + 1) :=
          Finset.sum_le_sum fun v _ => (hfl v).2
      _ = N + Fintype.card V := by
          rw [Finset.sum_add_distrib, hNsum, Finset.sum_const, Finset.card_univ, nsmul_one]
  have hone : 1 / (e * q u) ≤ ∑ v, 1 / (e * q v) :=
    Finset.single_le_sum (f := fun v => 1 / (e * q v))
      (fun v _ => (one_div_pos.2 (mul_pos he (hpos v))).le) (Finset.mem_univ u)
  have hcard0 : (0 : ℝ) ≤ Fintype.card V / e := div_nonneg (Nat.cast_nonneg _) he.le
  have hsum0 : (0 : ℝ) ≤ ∑ v, 1 / (e * q v) :=
    Finset.sum_nonneg fun v _ => (one_div_pos.2 (mul_pos he (hpos v))).le
  have hN1 : 1 ≤ e * q u * N := by
    have h := (one_div_le (mul_pos he (hpos u)) (by linarith : (0 : ℝ) < N)).1 (by linarith)
    rw [div_le_iff₀ (by linarith : (0 : ℝ) < N)] at h
    linarith
  have hN2 : (Fintype.card V : ℝ) ≤ e * N := by
    have h : (Fintype.card V : ℝ) / e ≤ N := by linarith
    rw [div_le_iff₀ he] at h
    linarith
  have hNpos : (0 : ℝ) < N := by linarith
  have hWpos : (0 : ℝ) < ((∑ v, (⌊N * q v⌋₊ + 1 : ℕ) : ℕ) : ℝ) := hNpos.trans_le hW1
  set W := ((∑ v, (⌊N * q v⌋₊ + 1 : ℕ) : ℕ) : ℝ)
  set w := ((⌊N * q u⌋₊ + 1 : ℕ) : ℝ)
  have hqu := hpos u
  constructor
  · rw [div_le_iff₀ hWpos]
    nlinarith [(hfl u).2, mul_le_mul_of_nonneg_left hW1 (mul_pos (by linarith : (0 : ℝ) < 1 + e)
      hqu).le]
  · rw [mul_div_assoc', le_div_iff₀ hWpos]
    nlinarith [(hfl u).1, mul_le_mul_of_nonneg_left hW2 hqu.le]

/-- **Samplers within any relative error.** For a distribution `p` of full support on a finite
type and `ε > 0`, some sampler takes each value `u` with probability within relative error `ε`
of `p u`, in both directions. It draws uniformly from `Σ v, Fin (⌊N p v⌋ + 1)` for a large `N`. -/
theorem exists_sampler_close {V : Type} [Fintype V] [DecidableEq V] (p : V → ℝ≥0∞)
    (hp : ∑ v, p v = 1) (hpos : ∀ v, 0 < p v) {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ sample : ProbComp V, ∀ u, Pr{let x ← sample}[x = u] ≤ (1 + ε) * p u ∧
      p u ≤ (1 + ε) * Pr{let x ← sample}[x = u] := by
  -- Work at `e = min ε 1` in the reals, then enlarge the error back to `ε`.
  have hfin : ∀ v, p v ≠ ∞ := fun v =>
    ne_top_of_le_ne_top one_ne_top (hp ▸ Finset.single_le_sum (fun _ _ => bot_le)
      (Finset.mem_univ v))
  set q : V → ℝ := fun v => (p v).toReal
  have hq : ∑ v, q v = 1 := by
    rw [← ENNReal.toReal_sum fun v _ => hfin v, hp, toReal_one]
  have hqpos : ∀ v, 0 < q v := fun v => ENNReal.toReal_pos (hpos v).ne' (hfin v)
  set e : ℝ := (min ε 1).toReal
  have he : 0 < e := ENNReal.toReal_pos (lt_min hε one_pos).ne'
    (ne_top_of_le_ne_top one_ne_top (min_le_right _ _))
  have hee : ENNReal.ofReal e ≤ ε := by
    rw [ENNReal.ofReal_toReal (ne_top_of_le_ne_top one_ne_top (min_le_right _ _))]
    exact min_le_left _ _
  obtain ⟨N, hN⟩ := exists_nat_gt (∑ v, 1 / (e * q v) + Fintype.card V / e)
  set w : V → ℕ := fun v => ⌊N * q v⌋₊ + 1
  have hW : Fintype.card (Σ v, Fin (w v)) = ∑ v, w v := by
    simp only [Fintype.card_sigma, Fintype.card_fin]
  have hV : Nonempty V := by
    by_contra h
    rw [not_nonempty_iff] at h
    simp at hp
  have hne : ∑ v, w v ≠ 0 := by
    intro h0
    have := Finset.single_le_sum (f := w) (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ hV.some)
    rw [h0] at this
    exact absurd this (by simp [w])
  have : NeZero (∑ v, w v) := ⟨hne⟩
  let : SampleableType (Σ v, Fin (w v)) :=
    SampleableType.ofEquiv (Fintype.equivFinOfCardEq hW).symm
  refine ⟨Sigma.fst <$> ($ᵗ (Σ v, Fin (w v))), fun u => ?_⟩
  have hPr : Pr{let x ← Sigma.fst <$> ($ᵗ (Σ v, Fin (w v)))}[x = u] =
      ENNReal.ofReal ((w u : ℝ) / (∑ v, w v : ℕ)) := by
    rw [prEvent_fst_uniformSample,
      ENNReal.ofReal_div_of_pos (Nat.cast_pos.2 (Nat.pos_of_ne_zero hne)),
      ofReal_natCast, ofReal_natCast]
  have hpu : p u = ENNReal.ofReal (q u) := (ENNReal.ofReal_toReal (hfin u)).symm
  have hclose := weights_close q hq hqpos he hN u
  have hmono : ∀ x : ℝ≥0∞, (1 + ENNReal.ofReal e) * x ≤ (1 + ε) * x := fun x => by gcongr
  have hmul : ∀ x : ℝ, 0 ≤ x →
      ENNReal.ofReal ((1 + e) * x) = (1 + ENNReal.ofReal e) * ENNReal.ofReal x := fun x hx => by
    rw [ENNReal.ofReal_mul (by linarith), ENNReal.ofReal_add zero_le_one he.le, ofReal_one]
  rw [hPr, hpu]
  constructor
  · exact (ENNReal.ofReal_le_ofReal hclose.1).trans
      ((hmul _ (hqpos u).le).trans_le (hmono _))
  · exact (ENNReal.ofReal_le_ofReal hclose.2).trans
      ((hmul _ (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))).trans_le (hmono _))

/-! ## IND-CPA^D for a flood close to the folded Gaussian -/

/-- **IND-CPA^D for a flood close to the Gaussian in total variation.** For a scheme whose
decryption values lie in `Fin n → ZMod Q`, flooded by any sampler within `η` of `D_σ^n` read
modulo `Q` in total variation (a sampler cut off at its tails, for one), and an adversary making
at most `qD` decryption queries: for every `ε > 0`, the IND-CPA^D advantage is at most the
IND-CPA advantage of the named reduction on that flood, plus `√(K^qD - 1)` with
`K = (1 + ε)³ exp (B / σ²)`, plus the probabilities, under either bit, that a decryption in the
simulated game carries a noise of squared norm beyond `B`, plus `6 qD (η + ε)`. -/
theorem IND_CPAD_Advantage_le_of_gaussian_renyi_of_close {M PK SK C G : Type} [DecidableEq M]
    {n Q : ℕ} [NeZero Q] (encAlg : AsymmEncAlg ProbComp M PK SK C)
    (hom : ApproxDec.HomEval M PK SK C G (Fin n → ZMod Q)) (hσ : 0 < σ)
    (flood : ProbComp (Fin n → ZMod Q)) {η : ℝ≥0∞}
    (hflood : letI : MeasurableSpace (Fin n → ZMod Q) := ⊤
      𝒟[flood].statEDist ((gaussianVec σ n).map fun v j => (v j : ZMod Q)) ≤ η)
    (B : ℕ) (adversary : ApproxDec.Adversary M PK C G (Fin n → ZMod Q)) {qD : ℕ}
    (hq : ∀ pk, (adversary pk).IsQueryBoundP
      (fun t => ApproxDec.isDecryption M C G (Fin n → ZMod Q) t = true) qD)
    {ε : ℝ≥0∞} (hε : 0 < ε) (hε' : ε ≠ ∞) :
    ApproxDec.IND_CPAD_Advantage encAlg hom flood adversary ≤
      encAlg.IND_CPA_Advantage (ApproxDec.reduction encAlg hom flood adversary) +
        (((1 + ε) ^ 3 * ENNReal.ofReal (Real.exp (B / σ ^ 2))) ^ qD - 1) ^ (1 / 2 : ℝ) +
        ApproxDec.noiseFailure encAlg hom flood (NoiseSqWithin B) adversary true +
        ApproxDec.noiseFailure encAlg hom flood (NoiseSqWithin B) adversary false +
        6 * (qD * (η + ε)) := by
  -- A full-support sampler within relative error `ε` of the folded Gaussian, within `η + ε` of
  -- the flood in total variation; the divergence bound holds for it.
  let : MeasurableSpace (Fin n → ZMod Q) := ⊤
  obtain ⟨sample, hsample⟩ := exists_sampler_close (foldedMass σ n Q) (tsum_foldedMass hσ)
    (foldedMass_pos hσ) hε
  have hclose : CloseToGaussian σ ε sample := hsample
  have hδ : measureETVDist flood sample ≤ η + ε := by
    rw [measureETVDist]
    refine (Measure.statEDist_triangle _ _ _).trans (add_le_add hflood ?_)
    rw [Measure.statEDist_comm]
    exact statEDist_le_of_closeToGaussian hσ hclose
  have hK : 1 ≤ (1 + ε) ^ 3 * ENNReal.ofReal (Real.exp (B / σ ^ 2)) := by
    have h1 : (1 : ℝ≥0∞) ≤ (1 + ε) ^ 3 := one_le_pow₀ le_self_add
    have h2 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal (Real.exp (B / σ ^ 2)) := by
      rw [← ENNReal.ofReal_one]
      exact ENNReal.ofReal_le_ofReal (Real.one_le_exp (by positivity))
    simpa using mul_le_mul' h1 h2
  exact ApproxDec.IND_CPAD_Advantage_le_of_renyiTwo_of_close encAlg hom flood sample hδ
    (NoiseSqWithin B) hK (fun e he => renyiTwo_add_flood_le hσ hε' hclose e he) adversary hq

end Assay.GaussianRenyi
