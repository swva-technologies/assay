/-
  Assay - machine-checked cryptographic reference specifications
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/hatter6822/Orbcrypt/blob/main/LICENSE
-/
module

public import Assay.Problem.ApproxDecryption

/-!
# Swapping the flooding distribution of the IND-CPA^D game

Two flooding distributions within `δ` in total variation give IND-CPA^D games within `qD · δ` at
each bit, against an adversary making at most `qD` decryption queries: only a decryption answer
reads the flood, once. The same holds for the reduction's left-or-right experiments and for the
noise-failure probabilities, so every term of `IND_CPAD_Advantage_le_of_renyiTwo` moves by a
multiple of `qD · δ`.

This lets a bound proved for one flooding distribution (one with full support, for the
divergence argument) cover another close to it in total variation, such as a sampler whose
support is cut off: `IND_CPAD_Advantage_le_of_renyiTwo_of_close` states the IND-CPA^D bound for
`flood` with the divergence hypothesis on `flood'` and every other term on `flood`, plus
`6 qD δ`.

## Main results

* `measureETVDist_run_le`: answers within `δ` keep the game's runs within `qD · δ`.
* `boolDist_experiment_le`, `boolDist_LR_reduction_le`, `noiseFailure_le_add`: the experiments,
  the reduction's experiments and the noise failures move by at most `qD · δ`.
* `IND_CPAD_Advantage_le_of_renyiTwo_of_close`: the divergence bound for a flood close to one
  that meets the divergence hypothesis.
-/

@[expose] public section

open OracleSpec OracleComp ENNReal MeasureTheory

namespace Assay.ApproxDec

variable {M PK SK C G V : Type} [DecidableEq M] [AddCommGroup V]

/-- **Answers within `δ`.** Decryption answers within `δ` in total variation, for every
ciphertext and plaintext, keep the game's runs within `qD · δ` against an adversary making at
most `qD` decryption queries. -/
theorem measureETVDist_run_le (encAlg : AsymmEncAlg ProbComp M PK SK C)
    (hom : HomEval M PK SK C G V) (noiseOK : V → Prop) [DecidablePred noiseOK]
    (adversary : Adversary M PK C G V) (pk : PK) (sk : SK) (b : Bool)
    (answer answer' : C → M → ProbComp V) {δ : ℝ≥0∞}
    (hanswer : ∀ c m,
      letI : MeasurableSpace V := ⊤
      measureETVDist (answer c m) (answer' c m) ≤ δ) {qD : ℕ}
    (hq : (adversary pk).IsQueryBoundP (fun t => isDecryption M C G V t = true) qD) :
    letI : MeasurableSpace (Bool × State M C) := ⊤
    measureETVDist (run encAlg hom noiseOK adversary pk sk b answer)
      (run encAlg hom noiseOK adversary pk sk b answer') ≤ qD * δ := by
  -- VCVio's query-bounded budget: only a decryption query of an answered ciphertext differs.
  let : MeasurableSpace (Bool × State M C) := ⊤
  refine OracleComp.ProgramLogic.Relational.measureETVDist_simulateQ_run_le_queryBoundP_mul
    (gameImpl encAlg hom pk b (noiseBad hom noiseOK sk) answer)
    (gameImpl encAlg hom pk b (noiseBad hom noiseOK sk) answer')
    (fun t => isDecryption M C G V t = true) ?_ ?_ (adversary pk) hq ([], false)
  · intro t ht s
    let : MeasurableSpace ((spec M C G V).Range t × State M C) := ⊤
    rcases t with n | (mm | g) | i
    · exact absurd ht (by simp [isDecryption])
    · exact absurd ht (by simp [isDecryption])
    · exact absurd ht (by simp [isDecryption])
    rw [gameImpl_run_dec, gameImpl_run_dec]
    rcases s.1[i]? with _ | ⟨c, m₀, m₁⟩
    · simp
    by_cases hm : m₀ = m₁
    swap
    · simp [hm]
    simp only [hm, ite_true]
    let : MeasurableSpace V := ⊤
    exact (measureETVDist_map_le _ _ _ measurable_from_top).trans (hanswer c m₁)
  · intro t ht s
    exact gameImpl_run_of_not_isDecryption encAlg hom pk b _ _ _ t ht s

omit [DecidableEq M] in
/-- Floods within `δ` give flooded answers within `δ`. -/
theorem measureETVDist_realAnswer_le (hom : HomEval M PK SK C G V) (flood flood' : ProbComp V)
    (sk : SK) (c : C) (m : M) :
    letI : MeasurableSpace V := ⊤
    measureETVDist (realAnswer hom flood sk c m) (realAnswer hom flood' sk c m) ≤
      measureETVDist flood flood' := by
  let : MeasurableSpace V := ⊤
  exact measureETVDist_map_le _ _ _ measurable_from_top

omit [DecidableEq M] in
/-- Floods within `δ` give simulated answers within `δ`. -/
theorem measureETVDist_simAnswer_le (hom : HomEval M PK SK C G V) (flood flood' : ProbComp V)
    (c : C) (m : M) :
    letI : MeasurableSpace V := ⊤
    measureETVDist (simAnswer hom flood c m) (simAnswer hom flood' c m) ≤
      measureETVDist flood flood' := by
  let : MeasurableSpace V := ⊤
  exact measureETVDist_map_le _ _ _ measurable_from_top

/-- **Key by key.** Answers within `δ`, for every key, ciphertext and plaintext, keep the runs
after key generation within `qD · δ`. -/
theorem measureETVDist_keygen_run_le (encAlg : AsymmEncAlg ProbComp M PK SK C)
    (hom : HomEval M PK SK C G V) (noiseOK : V → Prop) [DecidablePred noiseOK]
    (adversary : Adversary M PK C G V) (b : Bool) (answer answer' : SK → C → M → ProbComp V)
    {δ : ℝ≥0∞}
    (hanswer : ∀ sk c m,
      letI : MeasurableSpace V := ⊤
      measureETVDist (answer sk c m) (answer' sk c m) ≤ δ) {qD : ℕ}
    (hq : ∀ pk, (adversary pk).IsQueryBoundP (fun t => isDecryption M C G V t = true) qD) :
    letI : MeasurableSpace (Bool × State M C) := ⊤
    measureETVDist
      (encAlg.keygen >>= fun ks => run encAlg hom noiseOK adversary ks.1 ks.2 b (answer ks.2))
      (encAlg.keygen >>= fun ks => run encAlg hom noiseOK adversary ks.1 ks.2 b (answer' ks.2)) ≤
      qD * δ := by
  -- The run bound for each key pair, integrated over key generation.
  let : MeasurableSpace (PK × SK) := ⊤
  let : MeasurableSpace (Bool × State M C) := ⊤
  have hks : ∀ ks : PK × SK, measureETVDist
      (run encAlg hom noiseOK adversary ks.1 ks.2 b (answer ks.2))
      (run encAlg hom noiseOK adversary ks.1 ks.2 b (answer' ks.2)) ≤ qD * δ := fun ks =>
    measureETVDist_run_le encAlg hom noiseOK adversary ks.1 ks.2 b (answer ks.2) (answer' ks.2)
      (hanswer ks.2) (hq ks.1)
  refine (measureETVDist_bind_bind_le_lintegral _ _ _ measurable_from_top measurable_from_top
    (fun _ => qD * δ) (Filter.Eventually.of_forall hks)).trans ?_
  rw [lintegral_const]
  exact mul_le_of_le_one_right' prob_le_one

/-- Answers within `δ` keep the guesses after key generation within `qD · δ`, as Boolean
distributions. -/
theorem boolDist_keygen_run_le (encAlg : AsymmEncAlg ProbComp M PK SK C)
    (hom : HomEval M PK SK C G V) (noiseOK : V → Prop) [DecidablePred noiseOK]
    (adversary : Adversary M PK C G V) (b : Bool) (answer answer' : SK → C → M → ProbComp V)
    {δ : ℝ≥0∞}
    (hanswer : ∀ sk c m,
      letI : MeasurableSpace V := ⊤
      measureETVDist (answer sk c m) (answer' sk c m) ≤ δ) {qD : ℕ}
    (hq : ∀ pk, (adversary pk).IsQueryBoundP (fun t => isDecryption M C G V t = true) qD) :
    𝒟[encAlg.keygen >>= fun ks => Prod.fst <$>
        run encAlg hom noiseOK adversary ks.1 ks.2 b (answer ks.2)].boolDist
      𝒟[encAlg.keygen >>= fun ks => Prod.fst <$>
        run encAlg hom noiseOK adversary ks.1 ks.2 b (answer' ks.2)] ≤ qD * δ := by
  -- The guess is the first component of the run: total variation shrinks under the map.
  let : MeasurableSpace (Bool × State M C) := ⊤
  simp only [← map_bind]
  rw [MeasureTheory.Measure.boolDist]
  exact (measure_absDiff_apply_le_measureETVDist _ _ (MeasurableSet.singleton true)).trans
    ((measureETVDist_map_le _ _ _ measurable_from_top).trans
      (measureETVDist_keygen_run_le encAlg hom noiseOK adversary b answer answer' hanswer hq))

/-- Floods within `δ` give IND-CPA^D experiments within `qD · δ` at each bit. -/
theorem boolDist_experiment_le (encAlg : AsymmEncAlg ProbComp M PK SK C)
    (hom : HomEval M PK SK C G V) (flood flood' : ProbComp V) {δ : ℝ≥0∞}
    (hδ : letI : MeasurableSpace V := ⊤
      measureETVDist flood flood' ≤ δ)
    (adversary : Adversary M PK C G V) {qD : ℕ}
    (hq : ∀ pk, (adversary pk).IsQueryBoundP (fun t => isDecryption M C G V t = true) qD)
    (b : Bool) :
    𝒟[IND_CPAD_Experiment encAlg hom flood adversary b].boolDist
      𝒟[IND_CPAD_Experiment encAlg hom flood' adversary b] ≤ qD * δ := by
  have hexp : ∀ f : ProbComp V, IND_CPAD_Experiment encAlg hom f adversary b =
      encAlg.keygen >>= fun ks => Prod.fst <$>
        run encAlg hom (fun _ => True) adversary ks.1 ks.2 b (realAnswer hom f ks.2) := by
    intro f
    unfold IND_CPAD_Experiment
    exact bind_congr fun ks => by simp [bind_pure_comp]
  rw [hexp, hexp]
  exact boolDist_keygen_run_le encAlg hom _ adversary b _ _
    (fun sk c m => (measureETVDist_realAnswer_le hom flood flood' sk c m).trans hδ) hq

/-- Floods within `δ` give left-or-right experiments of the reductions within `qD · δ` at each
bit. -/
theorem boolDist_LR_reduction_le (encAlg : AsymmEncAlg ProbComp M PK SK C)
    (hom : HomEval M PK SK C G V) (flood flood' : ProbComp V) {δ : ℝ≥0∞}
    (hδ : letI : MeasurableSpace V := ⊤
      measureETVDist flood flood' ≤ δ)
    (adversary : Adversary M PK C G V) {qD : ℕ}
    (hq : ∀ pk, (adversary pk).IsQueryBoundP (fun t => isDecryption M C G V t = true) qD)
    (b : Bool) :
    𝒟[encAlg.IND_CPA_LR_Experiment (reduction encAlg hom flood adversary) b].boolDist
      𝒟[encAlg.IND_CPA_LR_Experiment (reduction encAlg hom flood' adversary) b] ≤ qD * δ := by
  rw [IND_CPA_LR_Experiment_reduction encAlg hom flood (fun _ => True),
    IND_CPA_LR_Experiment_reduction encAlg hom flood' (fun _ => True)]
  simp only [bind_pure_comp]
  exact boolDist_keygen_run_le encAlg hom _ adversary b (fun _ => simAnswer hom flood)
    (fun _ => simAnswer hom flood')
    (fun _ c m => (measureETVDist_simAnswer_le hom flood flood' c m).trans hδ) hq

/-- Floods within `δ` give noise failures within `qD · δ`. -/
theorem noiseFailure_le_add (encAlg : AsymmEncAlg ProbComp M PK SK C)
    (hom : HomEval M PK SK C G V) (flood flood' : ProbComp V) {δ : ℝ≥0∞}
    (hδ : letI : MeasurableSpace V := ⊤
      measureETVDist flood flood' ≤ δ)
    (noiseOK : V → Prop) [DecidablePred noiseOK] (adversary : Adversary M PK C G V) {qD : ℕ}
    (hq : ∀ pk, (adversary pk).IsQueryBoundP (fun t => isDecryption M C G V t = true) qD)
    (b : Bool) :
    noiseFailure encAlg hom flood' noiseOK adversary b ≤
      noiseFailure encAlg hom flood noiseOK adversary b + qD * δ := by
  -- The failure is an event of the runs, within their total variation.
  let : MeasurableSpace (Bool × State M C) := ⊤
  have h := (measure_absDiff_apply_le_measureETVDist _ _
    (MeasurableSet.of_discrete (s := {z : Bool × State M C | z.2.2 = true}))).trans
    (measureETVDist_keygen_run_le encAlg hom noiseOK adversary b (fun _ => simAnswer hom flood)
      (fun _ => simAnswer hom flood')
      (fun _ c m => (measureETVDist_simAnswer_le hom flood flood' c m).trans hδ) hq)
  rw [ENNReal.absDiff_le_iff] at h
  simpa only [noiseFailure, prEvent_eq_evalDist_of_discrete] using h.2

/-- Floods within `δ` give advantages of the reductions within `2 qD · δ`. -/
theorem IND_CPA_Advantage_reduction_le (encAlg : AsymmEncAlg ProbComp M PK SK C)
    (hom : HomEval M PK SK C G V) (flood flood' : ProbComp V) {δ : ℝ≥0∞}
    (hδ : letI : MeasurableSpace V := ⊤
      measureETVDist flood flood' ≤ δ)
    (adversary : Adversary M PK C G V) {qD : ℕ}
    (hq : ∀ pk, (adversary pk).IsQueryBoundP (fun t => isDecryption M C G V t = true) qD) :
    encAlg.IND_CPA_Advantage (reduction encAlg hom flood' adversary) ≤
      encAlg.IND_CPA_Advantage (reduction encAlg hom flood adversary) + 2 * (qD * δ) := by
  -- Triangle through the other reduction's experiments at both bits.
  set R := fun b => 𝒟[encAlg.IND_CPA_LR_Experiment (reduction encAlg hom flood adversary) b]
  set R' := fun b => 𝒟[encAlg.IND_CPA_LR_Experiment (reduction encAlg hom flood' adversary) b]
  have h := boolDist_LR_reduction_le encAlg hom flood flood' hδ adversary hq
  have h₁ := MeasureTheory.Measure.boolDist_triangle (R' true) (R true) (R' false)
  have h₂ := MeasureTheory.Measure.boolDist_triangle (R true) (R false) (R' false)
  rw [MeasureTheory.Measure.boolDist_comm (R' true) (R true)] at h₁
  rw [AsymmEncAlg.IND_CPA_Advantage_eq_boolDist_LR, AsymmEncAlg.IND_CPA_Advantage_eq_boolDist_LR]
  calc (R' true).boolDist (R' false)
      ≤ (R true).boolDist (R' true) +
          ((R true).boolDist (R false) + (R false).boolDist (R' false)) :=
        h₁.trans (add_le_add le_rfl h₂)
    _ ≤ qD * δ + ((R true).boolDist (R false) + qD * δ) :=
        add_le_add (h true) (add_le_add le_rfl (h false))
    _ = _ := by ring

/-- **IND-CPA^D for a flood close to a good one.** Against an adversary making at most `qD`
decryption queries, if `flood'` meets the divergence hypothesis of
`IND_CPAD_Advantage_le_of_renyiTwo` and `flood` is within `δ` of it in total variation, the
IND-CPA^D advantage with decryptions flooded by `flood` is at most the IND-CPA advantage of the
named reduction on `flood`, plus `√(K^qD - 1)`, plus the noise failures with `flood`, plus
`6 qD · δ`. A sampler cut off at a finite tail has infinite divergence from its shifts, so the
divergence hypothesis cannot hold for it; it holds for a full-support `flood'` close to it. -/
theorem IND_CPAD_Advantage_le_of_renyiTwo_of_close (encAlg : AsymmEncAlg ProbComp M PK SK C)
    (hom : HomEval M PK SK C G V) (flood flood' : ProbComp V) {δ : ℝ≥0∞}
    (hδ : letI : MeasurableSpace V := ⊤
      measureETVDist flood flood' ≤ δ)
    (noiseOK : V → Prop) [DecidablePred noiseOK] {K : ℝ≥0∞} (hK : 1 ≤ K)
    (hFlood : ∀ e, noiseOK e → RenyiTwo.renyiTwo ((e + ·) <$> flood') flood' ≤ K)
    (adversary : Adversary M PK C G V) {qD : ℕ}
    (hq : ∀ pk, (adversary pk).IsQueryBoundP (fun t => isDecryption M C G V t = true) qD) :
    IND_CPAD_Advantage encAlg hom flood adversary ≤
      encAlg.IND_CPA_Advantage (reduction encAlg hom flood adversary) +
        (K ^ qD - 1) ^ (1 / 2 : ℝ) +
        noiseFailure encAlg hom flood noiseOK adversary true +
        noiseFailure encAlg hom flood noiseOK adversary false + 6 * (qD * δ) := by
  -- Move to `flood'` in the experiments, apply the divergence bound there, and move back in
  -- the reduction's advantage and the noise failures.
  set X := fun b => 𝒟[IND_CPAD_Experiment encAlg hom flood adversary b]
  set X' := fun b => 𝒟[IND_CPAD_Experiment encAlg hom flood' adversary b]
  have hX := boolDist_experiment_le encAlg hom flood flood' hδ adversary hq
  have h' := IND_CPAD_Advantage_le_of_renyiTwo encAlg hom flood' noiseOK hK hFlood adversary hq
  have hR := IND_CPA_Advantage_reduction_le encAlg hom flood flood' hδ adversary hq
  have hT := noiseFailure_le_add encAlg hom flood flood' hδ noiseOK adversary hq true
  have hF := noiseFailure_le_add encAlg hom flood flood' hδ noiseOK adversary hq false
  have h₁ := MeasureTheory.Measure.boolDist_triangle (X true) (X' true) (X false)
  have h₂ := MeasureTheory.Measure.boolDist_triangle (X' true) (X' false) (X false)
  rw [MeasureTheory.Measure.boolDist_comm (X' false)] at h₂
  rw [IND_CPAD_Advantage] at h' ⊢
  calc (X true).boolDist (X false)
      ≤ (X true).boolDist (X' true) +
          ((X' true).boolDist (X' false) + (X false).boolDist (X' false)) :=
        h₁.trans (add_le_add le_rfl h₂)
    _ ≤ qD * δ + ((encAlg.IND_CPA_Advantage (reduction encAlg hom flood adversary) +
          2 * (qD * δ) + (K ^ qD - 1) ^ (1 / 2 : ℝ) +
          (noiseFailure encAlg hom flood noiseOK adversary true + qD * δ) +
          (noiseFailure encAlg hom flood noiseOK adversary false + qD * δ)) + qD * δ) := by
        gcongr
        · exact hX true
        · exact h'.trans (by gcongr)
        · exact hX false
    _ = _ := by ring

end Assay.ApproxDec
