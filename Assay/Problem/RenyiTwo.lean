/-
  Assay - machine-checked cryptographic reference specifications
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/hatter6822/Orbcrypt/blob/main/LICENSE
-/
module

public import VCVio.OracleComp.EvalDist.Sum
public import VCVio.OracleComp.QueryTracking.QueryBound.Basic
public import VCVio.OracleComp.SimSemantics.StateT.Basic
public import VCVio.EvalDist.MeasureTVDist.Basic

/-!
# Rényi divergence of order two between oracle computations

For computations `oa` and `ob` with finite answer types, `renyiTwo oa ob = ∑ₓ P(x)² / Q(x)`,
where `P` and `Q` are their output masses: the Rényi divergence of order two in its exponential
form (one for equal distributions, `1 + χ²` in general). It needs no measurable structure on the
output type, because the outputs are finitely many.

## Main results

* `renyiTwo_bind_le`: `R(oa >>= f ‖ ob >>= g) ≤ R(oa ‖ ob) · K` when every `R(f x ‖ g x) ≤ K`,
  so divergences multiply along a computation, with continuations that may differ.
* `renyiTwo_map_le`: post-processing does not increase it.
* `renyiTwo_simulateQ_run_le_pow`: handlers at divergence at most `K` on charged queries, and
  equal on the others, keep a run making at most `q` charged queries within `K ^ q`, whatever the
  adversary adapts.
* `measureETVDist_le_renyiTwo`: total variation is at most `√(R - 1) / 2`.

For flooding by a discrete Gaussian of width `σ`, a shift by `c` has divergence `exp (c² / σ²)`,
so `q` adaptive queries cost `√(exp (q c² / σ²) - 1) / 2` in total variation, against `q c / σ`
for the per-query total-variation argument.
-/

@[expose] public section

open MeasureTheory OracleSpec OracleComp
open scoped ENNReal

namespace Assay.RenyiTwo

/-! ## Inequalities on extended reals -/

/-- `2 t a ≤ a² / b + t² b`, the inequality of arithmetic and geometric means. -/
theorem two_mul_mul_le {a b t : ℝ≥0∞} (ha : a ≠ ∞) (hb : b ≠ ∞) (ht : t ≠ ∞) :
    2 * t * a ≤ a ^ 2 / b + t ^ 2 * b := by
  rcases eq_or_ne b 0 with rfl | hb0
  · rcases eq_or_ne a 0 with rfl | ha0
    · simp
    · rw [ENNReal.div_zero (pow_ne_zero 2 ha0)]
      simp
  lift a to NNReal using ha
  lift b to NNReal using hb
  lift t to NNReal using ht
  have hb0' : b ≠ 0 := by exact_mod_cast hb0
  rw [← ENNReal.coe_pow, ← ENNReal.coe_div hb0', ← ENNReal.coe_pow]
  norm_cast
  rw [← NNReal.coe_le_coe]
  push_cast
  have hbpos : (0 : ℝ) < b := by positivity
  rw [div_add' _ _ _ hbpos.ne', le_div_iff₀ hbpos]
  nlinarith [sq_nonneg ((a : ℝ) - t * b)]

/-- **Sedrakyan's inequality** (Cauchy–Schwarz): `(∑ aᵢ)² / ∑ bᵢ ≤ ∑ aᵢ² / bᵢ`. -/
theorem tsum_sq_div_le {ι : Type*} (a b : ι → ℝ≥0∞) (ha : ∀ i, a i ≠ ∞) (hb : ∀ i, b i ≠ ∞)
    (hA : ∑' i, a i ≠ ∞) (hB : ∑' i, b i ≠ ∞) :
    (∑' i, a i) ^ 2 / ∑' i, b i ≤ ∑' i, a i ^ 2 / b i := by
  rcases eq_or_ne (∑' i, b i) 0 with hB0 | hB0
  · have hb0 : ∀ i, b i = 0 := tsum_eq_zero_iff.mp hB0
    rcases eq_or_ne (∑' i, a i) 0 with hA0 | hA0
    · simp [hA0]
    · obtain ⟨i, hi⟩ : ∃ i, a i ≠ 0 := by
        by_contra h
        simp only [not_exists, not_not] at h
        exact hA0 (by simp [h])
      calc _ ≤ ⊤ := le_top
        _ = a i ^ 2 / b i := by rw [hb0 i, ENNReal.div_zero (pow_ne_zero 2 hi)]
        _ ≤ _ := le_tsum (fun i => a i ^ 2 / b i) i
  set A := ∑' i, a i
  set B := ∑' i, b i
  set t := A / B
  have ht : t ≠ ∞ := ENNReal.div_ne_top hA hB0
  have key : 2 * t * A ≤ (∑' i, a i ^ 2 / b i) + t ^ 2 * B := by
    calc 2 * t * A = ∑' i, 2 * t * a i := by rw [ENNReal.tsum_mul_left]
      _ ≤ ∑' i, (a i ^ 2 / b i + t ^ 2 * b i) :=
          tsum_le_tsum fun i => two_mul_mul_le (ha i) (hb i) ht
      _ = _ := by rw [tsum_add, ENNReal.tsum_mul_left]
  have hBB : B * B⁻¹ = 1 := ENNReal.mul_inv_cancel hB0 hB
  have hX : t * A = A ^ 2 / B := by
    simp only [t, div_eq_mul_inv]
    ring
  have hX' : t ^ 2 * B = A ^ 2 / B := by
    simp only [t, div_eq_mul_inv]
    calc (A * B⁻¹) ^ 2 * B = A ^ 2 * B⁻¹ * (B * B⁻¹) := by ring
      _ = A ^ 2 * B⁻¹ := by rw [hBB, mul_one]
  have hXfin : A ^ 2 / B ≠ ∞ := ENNReal.div_ne_top (ENNReal.pow_ne_top hA) hB0
  rw [mul_assoc, hX, hX', two_mul] at key
  exact (ENNReal.add_le_add_iff_right hXfin).mp key

/-- `(p q)² / (r s) = (p² / r) (q² / s)` for finite `r` and `s`. -/
theorem mul_sq_div_mul {p q r s : ℝ≥0∞} (hr : r ≠ ∞) (hs : s ≠ ∞) :
    (p * q) ^ 2 / (r * s) = p ^ 2 / r * (q ^ 2 / s) := by
  simp only [div_eq_mul_inv, ENNReal.mul_inv (Or.inr hs) (Or.inl hr)]
  ring

/-! ## The divergence -/

variable {ι : Type} {spec : OracleSpec.{0, 0} ι} [OracleSpec.AnswerMeasure spec]
  [∀ t, Finite (spec.Range t)] {α β : Type}

/-- The Rényi divergence of order two, `∑ₓ P(x)² / Q(x)`, between the output masses of two
computations. -/
noncomputable def renyiTwo (oa ob : OracleComp spec α) : ℝ≥0∞ :=
  ∑' x, Pr{let y ← oa}[y = x] ^ 2 / Pr{let y ← ob}[y = x]

/-- A distribution is at divergence one from itself. -/
@[simp] theorem renyiTwo_self (oa : OracleComp spec α) : renyiTwo oa oa = 1 := by
  rw [renyiTwo, ← tsum_prEvent_eq_one oa]
  refine tsum_congr fun x => ?_
  rcases eq_or_ne Pr{let y ← oa}[y = x] 0 with h | h
  · simp [h]
  · rw [sq, mul_div_assoc, ENNReal.div_self h (prEvent_ne_top _), mul_one]

/-- **Divergences multiply along a bind.** If every pair of continuations is within `K`, the
binds are within `R(oa ‖ ob) · K`. -/
theorem renyiTwo_bind_le (oa ob : OracleComp spec α) (f g : α → OracleComp spec β) {K : ℝ≥0∞}
    (h : ∀ x, renyiTwo (f x) (g x) ≤ K) :
    renyiTwo (oa >>= f) (ob >>= g) ≤ renyiTwo oa ob * K := by
  have hsum (oc : OracleComp spec α) (k : α → OracleComp spec β) (y : β) :
      ∑' x, Pr{let z ← oc}[z = x] * Pr{let w ← k x}[w = y] ≠ ∞ :=
    ne_top_of_le_ne_top ENNReal.one_ne_top <|
      (tsum_le_tsum fun x => mul_le_of_le_one_right' (prEvent_le_one _)).trans
        (tsum_prEvent_le_one oc)
  calc renyiTwo (oa >>= f) (ob >>= g)
      = ∑' y, (∑' x, Pr{let z ← oa}[z = x] * Pr{let w ← f x}[w = y]) ^ 2 /
          ∑' x, Pr{let z ← ob}[z = x] * Pr{let w ← g x}[w = y] := by
        simp only [renyiTwo, prEvent_bind_eq_tsum]
    _ ≤ ∑' y, ∑' x, (Pr{let z ← oa}[z = x] * Pr{let w ← f x}[w = y]) ^ 2 /
          (Pr{let z ← ob}[z = x] * Pr{let w ← g x}[w = y]) :=
        tsum_le_tsum fun y => tsum_sq_div_le _ _
          (fun _ => ENNReal.mul_ne_top (prEvent_ne_top _) (prEvent_ne_top _))
          (fun _ => ENNReal.mul_ne_top (prEvent_ne_top _) (prEvent_ne_top _))
          (hsum oa f y) (hsum ob g y)
    _ = ∑' x, Pr{let z ← oa}[z = x] ^ 2 / Pr{let z ← ob}[z = x] * renyiTwo (f x) (g x) := by
        rw [tsum_comm]
        refine tsum_congr fun x => ?_
        simp only [mul_sq_div_mul (prEvent_ne_top _) (prEvent_ne_top _), renyiTwo,
          ENNReal.tsum_mul_left]
    _ ≤ ∑' x, Pr{let z ← oa}[z = x] ^ 2 / Pr{let z ← ob}[z = x] * K :=
        tsum_le_tsum fun x => by gcongr; exact h x
    _ = renyiTwo oa ob * K := by rw [renyiTwo, ENNReal.tsum_mul_right]

/-- **Data processing.** Post-processing both computations does not increase the divergence. -/
theorem renyiTwo_map_le (oa ob : OracleComp spec α) (f : α → β) :
    renyiTwo (f <$> oa) (f <$> ob) ≤ renyiTwo oa ob := by
  simpa only [map_eq_bind_pure_comp, mul_one] using
    renyiTwo_bind_le oa ob (pure ∘ f) (pure ∘ f) (K := 1) fun x => (renyiTwo_self _).le

/-! ## Total variation -/

/-- `|P - Q|² / Q + 2 P = P² / Q + Q`, pointwise. -/
theorem absDiff_sq_div_add {p q : ℝ≥0∞} (hp : p ≠ ∞) (hq : q ≠ ∞) :
    ENNReal.absDiff p q ^ 2 / q + 2 * p = p ^ 2 / q + q := by
  rcases eq_or_ne q 0 with rfl | hq0
  · rcases eq_or_ne p 0 with rfl | hp0
    · simp
    · rw [ENNReal.absDiff_zero_right, ENNReal.div_zero (pow_ne_zero 2 hp0)]
      simp
  have hd : ENNReal.absDiff p q ≠ ∞ :=
    ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨hp, hq⟩) (ENNReal.absDiff_le_add p q)
  have hl : ENNReal.absDiff p q ^ 2 / q + 2 * p ≠ ∞ :=
    ENNReal.add_ne_top.2 ⟨ENNReal.div_ne_top (ENNReal.pow_ne_top hd) hq0,
      ENNReal.mul_ne_top (by norm_num) hp⟩
  have hr : p ^ 2 / q + q ≠ ∞ :=
    ENNReal.add_ne_top.2 ⟨ENNReal.div_ne_top (ENNReal.pow_ne_top hp) hq0, hq⟩
  rw [← ENNReal.toReal_eq_toReal_iff' hl hr]
  rw [ENNReal.toReal_add (ENNReal.div_ne_top (ENNReal.pow_ne_top hd) hq0)
      (ENNReal.mul_ne_top (by norm_num) hp),
    ENNReal.toReal_add (ENNReal.div_ne_top (ENNReal.pow_ne_top hp) hq0) hq,
    ENNReal.toReal_div, ENNReal.toReal_div, ENNReal.toReal_pow, ENNReal.toReal_pow,
    ENNReal.toReal_mul, ENNReal.absDiff_toReal hp hq, sq_abs]
  have hqr : q.toReal ≠ 0 := ENNReal.toReal_ne_zero.2 ⟨hq0, hq⟩
  simp only [ENNReal.toReal_ofNat]
  field_simp
  ring

/-- **Total variation from the divergence**: `TV ≤ √(R - 1) / 2`. -/
theorem measureETVDist_le_renyiTwo [MeasurableSpace α] (oa ob : OracleComp spec α) :
    measureETVDist oa ob ≤ (renyiTwo oa ob - 1) ^ (1 / 2 : ℝ) / 2 := by
  classical
  set P := fun x => Pr{let y ← oa}[y = x]
  set Q := fun x => Pr{let y ← ob}[y = x]
  have hP : ∑' x, P x = 1 := tsum_prEvent_eq_one oa
  have hQ : ∑' x, Q x = 1 := tsum_prEvent_eq_one ob
  set D := ∑' x, (P x - Q x)
  set D' := ∑' x, (Q x - P x)
  -- The two positive parts have the same mass: each completes the overlap to one.
  have hDD : D = D' := by
    have hmin : ∑' x, (P x ⊓ Q x) ≠ ∞ := ne_top_of_le_ne_top ENNReal.one_ne_top
      ((tsum_le_tsum fun x => inf_le_left).trans hP.le)
    have h1 : D + ∑' x, (P x ⊓ Q x) = 1 := by
      rw [← tsum_add, ← hP]
      exact tsum_congr fun x => tsub_add_min
    have h2 : D' + ∑' x, (P x ⊓ Q x) = 1 := by
      rw [← tsum_add, ← hQ]
      exact tsum_congr fun x => by rw [inf_comm]; exact tsub_add_min
    exact (ENNReal.add_left_inj hmin).mp (h1.trans h2.symm)
  -- Every event is within `D`.
  have hev (A : Set α) (hA : MeasurableSet A) :
      ENNReal.absDiff (𝒟[oa] A) (𝒟[ob] A) ≤ D := by
    have hmass (oc : OracleComp spec α) :
        𝒟[oc] A = ∑' x, if x ∈ A then Pr{let y ← oc}[y = x] else 0 := by
      have h := prEvent_eq_evalDist oc (· ∈ A) hA.mem
      rw [Set.ofPred_mem_eq] at h
      rw [← h]
      exact prEvent_eq_tsum_ite oc (· ∈ A)
    have hle (P' Q' : α → ℝ≥0∞) :
        ∑' x, (if x ∈ A then P' x else 0) ≤
          (∑' x, if x ∈ A then Q' x else 0) + ∑' x, (P' x - Q' x) := by
      rw [← tsum_add]
      refine tsum_le_tsum fun x => ?_
      split_ifs
      · exact le_add_tsub
      · exact bot_le
    rw [hmass, hmass, ENNReal.absDiff_le_iff]
    exact ⟨hle P Q, hDD ▸ hle Q P⟩
  -- `2 D` is the ℓ¹ distance, whose square is at most `R - 1`.
  have hsq : (2 * D) ^ 2 ≤ renyiTwo oa ob - 1 := by
    have hl1 : 2 * D = ∑' x, ENNReal.absDiff (P x) (Q x) := by
      rw [two_mul]
      nth_rewrite 2 [hDD]
      rw [← tsum_add]
      rfl
    have hfin : ∀ x, ENNReal.absDiff (P x) (Q x) ≠ ∞ := fun x =>
      ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨prEvent_ne_top _, prEvent_ne_top _⟩)
        (ENNReal.absDiff_le_add _ _)
    have hsumfin : ∑' x, ENNReal.absDiff (P x) (Q x) ≠ ∞ :=
      ne_top_of_le_ne_top (by norm_num : (2 : ℝ≥0∞) ≠ ∞)
        ((tsum_le_tsum fun x => ENNReal.absDiff_le_add _ _).trans
          (by rw [tsum_add, hP, hQ]; norm_num))
    have hC := tsum_sq_div_le (fun x => ENNReal.absDiff (P x) (Q x)) Q hfin
      (fun _ => prEvent_ne_top _) hsumfin (by rw [hQ]; exact ENNReal.one_ne_top)
    rw [hQ, div_one, ← hl1] at hC
    refine hC.trans ?_
    -- `∑ |P - Q|² / Q + 2 = R + 1`.
    have hid : (∑' x, ENNReal.absDiff (P x) (Q x) ^ 2 / Q x) + 2 = renyiTwo oa ob + 1 := by
      have h := congrArg (fun f : α → ℝ≥0∞ => ∑' x, f x)
        (funext fun x => absDiff_sq_div_add (prEvent_ne_top _) (prEvent_ne_top _) :
          (fun x => ENNReal.absDiff (P x) (Q x) ^ 2 / Q x + 2 * P x) =
            fun x => P x ^ 2 / Q x + Q x)
      rw [tsum_add, tsum_add, ENNReal.tsum_mul_left] at h
      change _ + 2 * ∑' x, P x = (∑' x, P x ^ 2 / Q x) + ∑' x, Q x at h
      rwa [hP, hQ, mul_one] at h
    rcases eq_or_ne (renyiTwo oa ob) ∞ with hR | hR
    · simp [hR]
    refine (ENNReal.le_sub_of_add_le_right ENNReal.one_ne_top ?_)
    have h2 : (2 : ℝ≥0∞) = 1 + 1 := by norm_num
    rw [h2, ← add_assoc] at hid
    exact ((ENNReal.add_left_inj ENNReal.one_ne_top).mp hid).le
  have h2D : 2 * D ≤ (renyiTwo oa ob - 1) ^ (1 / 2 : ℝ) := by
    have h := ENNReal.rpow_le_rpow hsq (by norm_num : (0 : ℝ) ≤ 1 / 2)
    rwa [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul, show ((2 : ℕ) : ℝ) * (1 / 2) = 1 by norm_num,
      ENNReal.rpow_one] at h
  refine iSup_le fun A => (hev A.1 A.2).trans ?_
  rw [ENNReal.le_div_iff_mul_le (Or.inl (by norm_num)) (Or.inl (by norm_num)), mul_comm]
  exact h2D

/-! ## Adaptive composition -/

/-- **Divergences multiply over a query-bounded run.** Handlers whose runs are within `K` on each
charged query (`S t`), from every state, and equal on the other queries keep the runs of a
computation making at most `q` charged queries within `K ^ q`. -/
theorem renyiTwo_simulateQ_run_le_pow {κ σ : Type} {specκ : OracleSpec.{0, 0} κ}
    (impl₁ impl₂ : QueryImpl specκ (StateT σ (OracleComp spec))) (S : κ → Prop)
    [DecidablePred S] {K : ℝ≥0∞} (hK : 1 ≤ K)
    (h_S : ∀ t, S t → ∀ s, renyiTwo ((impl₁ t).run s) ((impl₂ t).run s) ≤ K)
    (h_nS : ∀ t, ¬S t → ∀ s, (impl₁ t).run s = (impl₂ t).run s)
    (oa : OracleComp specκ α) {q : ℕ} (hq : oa.IsQueryBoundP S q) (s₀ : σ) :
    renyiTwo ((simulateQ impl₁ oa).run s₀) ((simulateQ impl₂ oa).run s₀) ≤ K ^ q := by
  induction oa using OracleComp.inductionOn generalizing q s₀ with
  | pure a => simpa using one_le_pow₀ hK
  | query_bind t k ih =>
    rw [isQueryBoundP_query_bind_iff] at hq
    obtain ⟨h_can, h_cont⟩ := hq
    simp only [simulateQ_bind, simulateQ_query, OracleQuery.input_query,
      OracleQuery.cont_query, id_map, StateT.run_bind]
    set q' := if S t then q - 1 else q
    refine (renyiTwo_bind_le _ _ _ _ (K := K ^ q')
      fun us : specκ.Range t × σ => ih us.1 (h_cont us.1) us.2).trans ?_
    by_cases hS : S t
    · have hpos : 0 < q := h_can.resolve_left (not_not.2 hS)
      calc _ ≤ K * K ^ q' := by gcongr; exact h_S t hS s₀
        _ = K ^ q := by
          simp only [q', hS, ↓reduceIte]
          rw [← pow_succ', Nat.sub_add_cancel hpos]
    · rw [h_nS t hS s₀, renyiTwo_self, one_mul]
      simp only [q', hS, ↓reduceIte, le_refl]

end Assay.RenyiTwo
