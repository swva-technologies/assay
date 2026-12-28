/-
  Assay - machine-checked cryptographic reference specifications
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/hatter6822/Orbcrypt/blob/main/LICENSE
-/
module

public import LatticeCrypto.DiscreteGaussian

/-!
# Karney's exact discrete Gaussian sampler

Karney's Algorithm D (*Sampling exactly from the normal distribution*, ACM TOMS 42(1), 2016,
§6) draws from the discrete Gaussian `D_{σ,μ}` on the integers for any real width `σ > 0` and
centre `μ`, using only Bernoulli trials whose probabilities are powers of `e^(-1/2)` and of
`e^(-x(2k + x)/(2k + 2))`. One round:

* D1: `k` from the geometric law of ratio `e^(-1/2)` (Algorithm G);
* D2: accept with probability `e^(-k(k-1)/2)`, as `k(k-1)` trials of probability `e^(-1/2)`
  (Algorithm P);
* D3: a uniform sign `s`;
* D4: `i₀ = ⌈σ k + s μ⌉`, `x₀ = (i₀ - (σ k + s μ)) / σ`, `j` uniform below `⌈σ⌉`,
  `x = x₀ + j / σ`;
* D5, D6: reject if `x ≥ 1`, or if `x = 0`, `s < 0` and `k = 0` (so that the centre is not
  counted twice);
* D7: accept with probability `e^(-x(2k + x)/2)`, as `k + 1` trials of probability
  `e^(-x(2k + x)/(2k + 2))` (Algorithm B);
* D8: output `s (i₀ + j)`.

A rejected round starts again. The algorithm is written here in Mathlib's measure monad, with
every Bernoulli trial exact; the round is a measure of mass below one, its missing mass the
probability of rejection, and the loop is the sum over the number of rejected rounds.

## Main results

* `accepts_output_iff`: each integer is the output of exactly one accepted choice of `k`, `s`
  and `j`, at `x = s (i - μ) / σ - k`.
* `round_singleton`: a round outputs `i` with probability `(1 - e^(-1/2)) / (2 ⌈σ⌉)` times the
  Gaussian weight `e^(-(i - μ)² / (2 σ²))`.
* `karney_eq_discreteGaussianMeasure`: the algorithm draws exactly from `D_{σ,μ}`.
-/

@[expose] public section

open MeasureTheory ENNReal LatticeCrypto

namespace Assay.Karney

/-! ## The choices of a round -/

/-- The sign `s` of D3: `+1` for `true`, `-1` for `false`. -/
def sgn (b : Bool) : ℤ := if b then 1 else -1

/-- `i₀ = ⌈σ k + s μ⌉` (D4). -/
noncomputable def start (σ μ : ℝ) (k : ℕ) (b : Bool) : ℤ := ⌈σ * k + sgn b * μ⌉

/-- `x = (i₀ - (σ k + s μ) + j) / σ` (D4). -/
noncomputable def offset (σ μ : ℝ) (k : ℕ) (b : Bool) (j : ℕ) : ℝ :=
  (start σ μ k b - (σ * k + sgn b * μ) + j) / σ

/-- The tests D5 and D6 pass: `x < 1`, and not `x = 0` with `s < 0` and `k = 0`. -/
def Accepts (σ μ : ℝ) (k : ℕ) (b : Bool) (j : ℕ) : Prop :=
  offset σ μ k b j < 1 ∧ ¬(offset σ μ k b j = 0 ∧ b = false ∧ k = 0)

/-- The output `s (i₀ + j)` (D8). -/
noncomputable def output (σ μ : ℝ) (k : ℕ) (b : Bool) (j : ℕ) : ℤ := sgn b * (start σ μ k b + j)

/-- The sign that reaches `i`: positive unless `i` lies below the centre. -/
noncomputable def signOf (μ : ℝ) (i : ℤ) : Bool := decide (μ ≤ i)

/-- The scaled distance `s (i - μ) / σ`, at the sign that reaches `i`. -/
noncomputable def scaled (σ μ : ℝ) (i : ℤ) : ℝ := sgn (signOf μ i) * (i - μ) / σ

/-- The `k` that reaches `i`: the integer part of the scaled distance. -/
noncomputable def kOf (σ μ : ℝ) (i : ℤ) : ℕ := ⌊scaled σ μ i⌋₊

/-- The `j` that reaches `i`: `s i - i₀`. -/
noncomputable def jOf (σ μ : ℝ) (i : ℤ) : ℕ :=
  (sgn (signOf μ i) * i - start σ μ (kOf σ μ i) (signOf μ i)).toNat

/-- The sign squares to one. -/
theorem sgn_mul_sgn (b : Bool) : sgn b * sgn b = 1 := by cases b <;> simp [sgn]

/-- The sign squares to one, in the reals. -/
theorem sgn_sq_real (b : Bool) : (sgn b : ℝ) * sgn b = 1 := by
  exact_mod_cast sgn_mul_sgn b

/-- The scaled distance is not negative. -/
theorem scaled_nonneg {σ : ℝ} (hσ : 0 < σ) (μ : ℝ) (i : ℤ) : 0 ≤ scaled σ μ i := by
  unfold scaled signOf sgn
  by_cases h : μ ≤ (i : ℝ)
  · simp only [h, decide_true, ite_true, Int.cast_one, one_mul]
    exact div_nonneg (by linarith) hσ.le
  · simp only [h, decide_false, Bool.false_eq_true, ite_false, Int.cast_neg, Int.cast_one]
    exact div_nonneg (by linarith) hσ.le

/-- The offset read off the output: an output `i` puts `x` at `s (i - μ) / σ - k`. -/
theorem offset_eq_of_output {σ μ : ℝ} (hσ : 0 < σ) {k : ℕ} {b : Bool} {j : ℕ} {i : ℤ}
    (hout : output σ μ k b j = i) :
    offset σ μ k b j = sgn b * (i - μ) / σ - k := by
  have hi : (start σ μ k b : ℝ) + j = sgn b * i := by
    have h := congrArg (fun z : ℤ => sgn b * z) hout
    simp only [output, ← mul_assoc, sgn_mul_sgn, one_mul] at h
    exact_mod_cast h
  unfold offset
  field_simp
  linear_combination hi

/-- The offset is never negative: `i₀ ≥ σ k + s μ`. -/
theorem offset_nonneg {σ : ℝ} (hσ : 0 < σ) (μ : ℝ) (k : ℕ) (b : Bool) (j : ℕ) :
    0 ≤ offset σ μ k b j := by
  unfold offset start
  have := Int.le_ceil (σ * k + sgn b * μ)
  exact div_nonneg (by positivity) hσ.le

/-- **Each integer has one preimage.** An accepted choice of `k`, `s` and `j` outputs `i`
exactly when `s` is the sign that reaches `i`, `k` the integer part of `s (i - μ) / σ` and
`j = s i - i₀`. -/
theorem accepts_output_iff {σ : ℝ} (hσ : 0 < σ) (μ : ℝ) (k : ℕ) (b : Bool) (j : ℕ) (i : ℤ) :
    (Accepts σ μ k b j ∧ output σ μ k b j = i) ↔
      (b = signOf μ i ∧ k = kOf σ μ i ∧ j = jOf σ μ i) := by
  constructor
  · rintro ⟨⟨hlt, hne⟩, hout⟩
    have hx := offset_eq_of_output hσ hout
    have h0 := offset_nonneg hσ μ k b j
    have hi : (start σ μ k b : ℤ) + j = sgn b * i := by
      have h := congrArg (fun z : ℤ => sgn b * z) hout
      simpa only [output, ← mul_assoc, sgn_mul_sgn, one_mul] using h
    -- The sign: `s (i - μ) ≥ σ k ≥ 0`, with equality at the centre excluded for `s < 0`.
    have hb : b = signOf μ i := by
      unfold signOf
      cases b with
      | true =>
        have : (k : ℝ) ≤ (i - μ) / σ := by
          rw [hx] at h0; simp only [sgn, ite_true, Int.cast_one, one_mul] at h0; linarith
        have : 0 ≤ (i - μ) / σ := le_trans (Nat.cast_nonneg _) this
        have : μ ≤ i := by
          have := (div_nonneg_iff.1 this)
          rcases this with ⟨h1, _⟩ | ⟨_, h2⟩
          · linarith
          · linarith
        simp [this]
      | false =>
        simp only [sgn, Bool.false_eq_true, ite_false, Int.cast_neg, Int.cast_one, neg_mul,
          one_mul] at hx
        have hk : (k : ℝ) ≤ -(i - μ) / σ := by rw [hx] at h0; linarith
        by_contra hμ
        have hμ' : μ ≤ i := by simpa using (Ne.symm hμ)
        have hneg : -(i - μ) / σ ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hσ.le
        have hk0 : k = 0 := by exact_mod_cast le_antisymm (hk.trans hneg) (Nat.cast_nonneg k)
        have hx0 : offset σ μ k false j = 0 := by
          rw [hx]
          have : -(i - μ) / σ = 0 := le_antisymm hneg (by simpa [hk0] using hk)
          simp only [hk0, Nat.cast_zero, sub_zero]
          exact this
        exact hne ⟨hx0, rfl, hk0⟩
    subst hb
    -- `k` is the integer part of the scaled distance, and `j = s i - i₀`.
    have hk : k = kOf σ μ i := by
      unfold kOf
      rw [eq_comm, Nat.floor_eq_iff (scaled_nonneg hσ μ i)]
      unfold scaled
      rw [hx] at h0 hlt
      constructor <;> linarith
    subst hk
    refine ⟨rfl, rfl, ?_⟩
    unfold jOf
    omega
  · rintro ⟨rfl, rfl, rfl⟩
    set b := signOf μ i
    set k := kOf σ μ i
    have hy := scaled_nonneg hσ μ i
    have hfl := Nat.floor_le hy
    have hlt := Nat.lt_floor_add_one (scaled σ μ i)
    -- `s i ≥ σ k + s μ`, so `s i ≥ i₀` and `j = s i - i₀` is a natural number.
    have hsi : σ * k + sgn b * μ ≤ ((sgn b * i : ℤ) : ℝ) := by
      have : (k : ℝ) ≤ sgn b * (i - μ) / σ := hfl
      rw [le_div_iff₀ hσ] at this
      push_cast
      linarith
    have hge : start σ μ k b ≤ sgn b * i := Int.ceil_le.2 hsi
    have hj : ((jOf σ μ i : ℕ) : ℤ) = sgn b * i - start σ μ k b :=
      Int.toNat_of_nonneg (sub_nonneg.2 hge)
    have hout : output σ μ k b (jOf σ μ i) = i := by
      unfold output
      rw [hj]
      have := sgn_mul_sgn b
      linear_combination (i : ℤ) * this
    refine ⟨⟨?_, ?_⟩, hout⟩
    · rw [offset_eq_of_output hσ hout]
      have : sgn b * (i - μ) / σ < k + 1 := hlt
      linarith
    · rintro ⟨hx0, hb, hk0⟩
      rw [offset_eq_of_output hσ hout, hk0] at hx0
      have hb' : ¬ μ ≤ i := by simpa [b, signOf] using hb
      rw [hb] at hx0
      simp only [sgn, Bool.false_eq_true, ite_false, Int.cast_neg, Int.cast_one,
        Nat.cast_zero, sub_zero] at hx0
      have : -(i - μ) = 0 := by
        rcases div_eq_zero_iff.1 (by linarith : -1 * ((i : ℝ) - μ) / σ = 0) with h | h
        · linarith
        · exact absurd h hσ.ne'
      exact hb' (by linarith)

/-- The canonical `j` is below `⌈σ⌉`: `j / σ ≤ x < 1`. -/
theorem jOf_lt {σ : ℝ} (hσ : 0 < σ) (μ : ℝ) (i : ℤ) : jOf σ μ i < ⌈σ⌉₊ := by
  obtain ⟨⟨hlt, -⟩, -⟩ := (accepts_output_iff hσ μ (kOf σ μ i) (signOf μ i) (jOf σ μ i) i).2
    ⟨rfl, rfl, rfl⟩
  have hc := Int.le_ceil (σ * kOf σ μ i + sgn (signOf μ i) * μ)
  unfold offset start at hlt
  rw [div_lt_one hσ] at hlt
  exact Nat.lt_ceil.2 (by linarith)

/-- At the canonical choices, `k + x` is the scaled distance `s (i - μ) / σ`. -/
theorem kOf_add_offset {σ : ℝ} (hσ : 0 < σ) (μ : ℝ) (i : ℤ) :
    (kOf σ μ i : ℝ) + offset σ μ (kOf σ μ i) (signOf μ i) (jOf σ μ i) = scaled σ μ i := by
  obtain ⟨-, hout⟩ := (accepts_output_iff hσ μ (kOf σ μ i) (signOf μ i) (jOf σ μ i) i).2
    ⟨rfl, rfl, rfl⟩
  rw [offset_eq_of_output hσ hout, scaled]
  ring

/-! ## The algorithm in the measure monad -/

/-- `e^(-1/2)`, the success probability of Algorithm H. -/
noncomputable def halfExp : ℝ := Real.exp (-(1 / 2))

/-- `e^(-1/2)` is positive. -/
theorem halfExp_pos : 0 < halfExp := Real.exp_pos _

/-- `e^(-1/2)` is below one. -/
theorem halfExp_lt_one : halfExp < 1 := Real.exp_lt_one_iff.2 (by norm_num)

/-- A Bernoulli trial of success probability `p`. -/
noncomputable def bernoulli (p : ℝ≥0∞) : Measure Bool :=
  p • Measure.dirac true + (1 - p) • Measure.dirac false

/-- `n` independent trials of success probability `p`, true when all succeed: the loops of
Algorithms P and B, which stop at the first failure. -/
noncomputable def allTrue (t : Measure Bool) : ℕ → Measure Bool
  | 0 => Measure.dirac true
  | n + 1 => t.bind fun c => if c then allTrue t n else Measure.dirac false

/-- The law of Algorithm G: the number `k` of successes of probability `e^(-1/2)` before the
first failure, `(1 - e^(-1/2)) e^(-k/2)`. -/
noncomputable def geometric : Measure ℕ :=
  Measure.sum fun k => ENNReal.ofReal ((1 - halfExp) * halfExp ^ k) • Measure.dirac k

/-- The uniform sign of D3. -/
noncomputable def sign : Measure Bool :=
  (2 : ℝ≥0∞)⁻¹ • Measure.dirac true + (2 : ℝ≥0∞)⁻¹ • Measure.dirac false

/-- The uniform `j` below `m` of D4. -/
noncomputable def uniformBelow (m : ℕ) : Measure ℕ :=
  Measure.sum fun j => (if j < m then (m : ℝ≥0∞)⁻¹ else 0) • Measure.dirac j

/-- The success probability of one trial of Algorithm B, `e^(-x(2k + x)/(2k + 2))`. -/
noncomputable def trialB (k : ℕ) (x : ℝ) : ℝ := Real.exp (-(x * (2 * k + x)) / (2 * k + 2))

open Classical in
/-- One round of Algorithm D (steps D1 to D8), with `G` the law of Algorithm G, `H` that of
Algorithm H and `B k x` that of Algorithm B. Its mass below one is the probability that the
round rejects. -/
noncomputable def roundWith (G : Measure ℕ) (H : Measure Bool) (B : ℕ → ℝ → Measure Bool)
    (σ μ : ℝ) : Measure ℤ :=
  G.bind fun k =>
    (allTrue H (k * (k - 1))).bind fun p =>
      if p then
        sign.bind fun b => (uniformBelow ⌈σ⌉₊).bind fun j =>
          if Accepts σ μ k b j then
            (allTrue (B k (offset σ μ k b j)) (k + 1)).bind fun c =>
              if c then Measure.dirac (output σ μ k b j) else 0
          else 0
      else 0

/-- One round with exact trials: the geometric law of ratio `e^(-1/2)` and Bernoulli trials of
probability `e^(-1/2)` and `e^(-x(2k + x)/(2k + 2))`. -/
noncomputable def round (σ μ : ℝ) : Measure ℤ :=
  roundWith geometric (bernoulli (ENNReal.ofReal halfExp))
    (fun k x => bernoulli (ENNReal.ofReal (trialB k x))) σ μ

/-- Repeating a round until it accepts: the sum, over the number `n` of rejected rounds, of the
rejection probability to the `n` times the accepted round. -/
noncomputable def repeatRound (R : Measure ℤ) : Measure ℤ :=
  Measure.sum fun n => (1 - R Set.univ) ^ n • R

/-- Algorithm D with exact trials: rounds repeat until one accepts. -/
noncomputable def karney (σ μ : ℝ) : Measure ℤ := repeatRound (round σ μ)

/-! ## Masses of the steps -/

/-- A bind over a countable discrete space is a sum over its points. -/
theorem bind_apply_eq_tsum {α β : Type} [MeasurableSpace α] [Countable α]
    [DiscreteMeasurableSpace α] [MeasurableSpace β] (m : Measure α) (f : α → Measure β)
    {s : Set β} (hs : MeasurableSet s) : m.bind f s = ∑' a, m {a} * f a s := by
  rw [Measure.bind_apply hs Measurable.of_discrete.aemeasurable, lintegral_countable']
  exact tsum_congr fun a => mul_comm _ _

/-- The mass a measure on `Bool` puts on `true`, bound to a continuation that stops on
`false`. -/
theorem bind_ite_apply {β : Type} [MeasurableSpace β] (m : Measure Bool) (ν : Measure β)
    {s : Set β} (hs : MeasurableSet s) :
    m.bind (fun c => if c then ν else 0) s = m {true} * ν s := by
  rw [bind_apply_eq_tsum _ _ hs, tsum_fintype, Fintype.sum_bool]
  simp

/-- A trial succeeds with its probability. -/
theorem bernoulli_true (p : ℝ≥0∞) : bernoulli p {true} = p := by
  simp [bernoulli]

/-- A trial of probability at most one has mass one. -/
theorem bernoulli_univ {p : ℝ≥0∞} (hp : p ≤ 1) : bernoulli p Set.univ = 1 := by
  simp [bernoulli, add_tsub_cancel_of_le hp]

/-- All `n` trials succeed with probability `p ^ n`. -/
theorem allTrue_true (t : Measure Bool) : ∀ n, allTrue t n {true} = t {true} ^ n
  | 0 => by simp [allTrue]
  | n + 1 => by
    rw [allTrue, bind_apply_eq_tsum _ _ (measurableSet_singleton _), tsum_fintype,
      Fintype.sum_bool]
    simp only [ite_true, Bool.false_eq_true, ite_false, allTrue_true t n]
    simp [pow_succ, mul_comm]

/-- The trials have total mass one. -/
theorem allTrue_univ {t : Measure Bool} (ht : t Set.univ = 1) : ∀ n, allTrue t n Set.univ = 1
  | 0 => by simp [allTrue]
  | n + 1 => by
    rw [allTrue, Measure.bind_apply MeasurableSet.univ Measurable.of_discrete.aemeasurable,
      lintegral_fintype, Fintype.sum_bool]
    simp only [ite_true, Bool.false_eq_true, ite_false]
    rw [allTrue_univ ht n, one_mul, measure_univ, one_mul, ← ht, ← measure_union (by simp)
      (measurableSet_singleton _)]
    congr 1
    ext c; cases c <;> simp

/-- Algorithm G returns `k` with probability `(1 - e^(-1/2)) e^(-k/2)`. -/
theorem geometric_singleton (k : ℕ) :
    geometric {k} = ENNReal.ofReal ((1 - halfExp) * halfExp ^ k) := by
  rw [geometric, Measure.sum_apply _ (measurableSet_singleton _), tsum_eq_single k]
  · simp
  · intro j hj
    simp [Measure.dirac_apply' _ (measurableSet_singleton k), hj]

/-- Each sign has probability one half. -/
theorem sign_singleton (b : Bool) : sign {b} = (2 : ℝ≥0∞)⁻¹ := by
  cases b <;> simp [sign]

/-- Each `j` below `m` has probability `1/m`. -/
theorem uniformBelow_singleton (m j : ℕ) :
    uniformBelow m {j} = if j < m then (m : ℝ≥0∞)⁻¹ else 0 := by
  rw [uniformBelow, Measure.sum_apply _ (measurableSet_singleton _), tsum_eq_single j]
  · split_ifs <;> simp
  · intro b hb
    split_ifs <;> simp [Measure.dirac_apply' _ (measurableSet_singleton j), hb]

open Classical in
/-- A round's mass at `i`, as a sum over the choices `k`, `s`, `j`. -/
theorem round_singleton_eq_tsum (σ μ : ℝ) (i : ℤ) :
    round σ μ {i} = ∑' k, ∑' b, ∑' j, geometric {k} *
      (ENNReal.ofReal halfExp ^ (k * (k - 1)) * (sign {b} * (uniformBelow ⌈σ⌉₊ {j} *
        (if Accepts σ μ k b j then
          ENNReal.ofReal (trialB k (offset σ μ k b j)) ^ (k + 1) *
            Measure.dirac (output σ μ k b j) {i}
        else 0)))) := by
  rw [round, roundWith, bind_apply_eq_tsum _ _ (measurableSet_singleton _)]
  refine tsum_congr fun k => ?_
  rw [bind_ite_apply _ _ (measurableSet_singleton _), allTrue_true, bernoulli_true,
    bind_apply_eq_tsum _ _ (measurableSet_singleton _), ← ENNReal.tsum_mul_left,
    ← ENNReal.tsum_mul_left]
  refine tsum_congr fun b => ?_
  rw [bind_apply_eq_tsum _ _ (measurableSet_singleton _), ← ENNReal.tsum_mul_left,
    ← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_left]
  refine tsum_congr fun j => ?_
  split_ifs
  · rw [bind_ite_apply _ _ (measurableSet_singleton _), allTrue_true, bernoulli_true]
  · simp

open Classical in
/-- The summand of `round_singleton_eq_tsum` at the choices `k`, `s`, `j`. -/
noncomputable def summand (σ μ : ℝ) (i : ℤ) (k : ℕ) (b : Bool) (j : ℕ) : ℝ≥0∞ :=
  geometric {k} * (ENNReal.ofReal halfExp ^ (k * (k - 1)) * (sign {b} *
    (uniformBelow ⌈σ⌉₊ {j} * (if Accepts σ μ k b j then
      ENNReal.ofReal (trialB k (offset σ μ k b j)) ^ (k + 1) *
        Measure.dirac (output σ μ k b j) {i}
    else 0))))

/-- Only the canonical choices contribute to the mass at `i`. -/
theorem summand_eq_ite {σ : ℝ} (hσ : 0 < σ) (μ : ℝ) (i : ℤ) (k : ℕ) (b : Bool) (j : ℕ) :
    summand σ μ i k b j = if j = jOf σ μ i ∧ b = signOf μ i ∧ k = kOf σ μ i then
      summand σ μ i (kOf σ μ i) (signOf μ i) (jOf σ μ i) else 0 := by
  by_cases h : Accepts σ μ k b j ∧ output σ μ k b j = i
  · obtain ⟨rfl, rfl, rfl⟩ := (accepts_output_iff hσ μ k b j i).1 h
    simp
  · have hc : ¬(j = jOf σ μ i ∧ b = signOf μ i ∧ k = kOf σ μ i) := by
      rintro ⟨rfl, rfl, rfl⟩
      exact h ((accepts_output_iff hσ μ _ _ _ i).2 ⟨rfl, rfl, rfl⟩)
    simp only [hc, ↓reduceIte]
    rw [summand]
    by_cases ha : Accepts σ μ k b j
    · have ho : output σ μ k b j ≠ i := fun ho => h ⟨ha, ho⟩
      simp [ha, Measure.dirac_apply' _ (measurableSet_singleton i), Ne.symm ho]
    · simp [ha]

/-- A round's mass at `i` is the summand at the canonical choices. -/
theorem round_singleton_eq_summand {σ : ℝ} (hσ : 0 < σ) (μ : ℝ) (i : ℤ) :
    round σ μ {i} = summand σ μ i (kOf σ μ i) (signOf μ i) (jOf σ μ i) := by
  rw [round_singleton_eq_tsum]
  change ∑' k, ∑' b, ∑' j, summand σ μ i k b j = _
  rw [show (∑' k, ∑' b, ∑' j, summand σ μ i k b j) = ∑' k, ∑' b, ∑' j,
      if j = jOf σ μ i ∧ b = signOf μ i ∧ k = kOf σ μ i then
        summand σ μ i (kOf σ μ i) (signOf μ i) (jOf σ μ i) else 0 from
    tsum_congr fun k => tsum_congr fun b => tsum_congr fun j => summand_eq_ite hσ μ i k b j]
  simp only [ite_and, tsum_ite_eq]

/-- `k + k (k - 1) = k²` in the natural numbers. -/
theorem add_mul_sub_one_eq_mul_self (k : ℕ) : k + k * (k - 1) = k * k := by
  cases k with
  | zero => rfl
  | succ k => simp only [Nat.add_sub_cancel]; ring

/-- **One round.** A round outputs `i` with probability `(1 - e^(-1/2)) / (2 ⌈σ⌉)` times the
Gaussian weight `e^(-(i - μ)² / (2 σ²))`. -/
theorem round_singleton {σ : ℝ} (hσ : 0 < σ) (μ : ℝ) (i : ℤ) :
    round σ μ {i} =
      ENNReal.ofReal ((1 - halfExp) / (2 * ⌈σ⌉₊) * discreteGaussianWeight σ μ i) := by
  -- At the canonical choices: `e^(-k/2) e^(-k(k-1)/2) e^(-x(2k + x)/2) = e^(-(k + x)²/2)`.
  rw [round_singleton_eq_summand hσ]
  obtain ⟨ha, hout⟩ := (accepts_output_iff hσ μ (kOf σ μ i) (signOf μ i) (jOf σ μ i) i).2
    ⟨rfl, rfl, rfl⟩
  set k := kOf σ μ i
  set x := offset σ μ k (signOf μ i) (jOf σ μ i)
  have hm : (0 : ℝ) < ⌈σ⌉₊ := by exact_mod_cast Nat.ceil_pos.2 hσ
  have hx0 : 0 ≤ x := offset_nonneg hσ μ _ _ _
  have hy : (k : ℝ) + x = scaled σ μ i := kOf_add_offset hσ μ i
  have h1 : 0 ≤ 1 - halfExp := by linarith [halfExp_lt_one]
  rw [summand]
  simp only [ha, ↓reduceIte, hout, uniformBelow_singleton, jOf_lt hσ μ i]
  rw [geometric_singleton, sign_singleton, Measure.dirac_apply_of_mem (Set.mem_singleton i),
    mul_one]
  have h2 : (2 : ℝ≥0∞)⁻¹ = ENNReal.ofReal (1 / 2) := by
    rw [ENNReal.ofReal_div_of_pos two_pos, ofReal_one, ofReal_ofNat, one_div]
  have hmi : (⌈σ⌉₊ : ℝ≥0∞)⁻¹ = ENNReal.ofReal (1 / ⌈σ⌉₊) := by
    rw [ENNReal.ofReal_div_of_pos hm, ofReal_one, ofReal_natCast, one_div]
  rw [h2, hmi, ← ENNReal.ofReal_pow halfExp_pos.le,
    ← ENNReal.ofReal_pow (show 0 ≤ trialB k x from (Real.exp_pos _).le),
    ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by norm_num),
    ← ENNReal.ofReal_mul (pow_nonneg halfExp_pos.le _),
    ← ENNReal.ofReal_mul (mul_nonneg h1 (pow_nonneg halfExp_pos.le _))]
  congr 1
  -- The real identity.
  have hk : (halfExp ^ k * halfExp ^ (k * (k - 1))) = Real.exp (-(k * k : ℝ) / 2) := by
    rw [← pow_add, add_mul_sub_one_eq_mul_self, halfExp, ← Real.exp_nat_mul]
    push_cast
    ring_nf
  have hB : trialB k x ^ (k + 1) = Real.exp (-(x * (2 * k + x)) / 2) := by
    rw [trialB, ← Real.exp_nat_mul]
    congr 1
    push_cast
    field_simp
  have hsq : scaled σ μ i ^ 2 = ((i : ℝ) - μ) ^ 2 / σ ^ 2 := by
    rw [scaled, div_pow, mul_pow, show (sgn (signOf μ i) : ℝ) ^ 2 = 1 by
      rw [sq]; exact sgn_sq_real _, one_mul]
  have hw : discreteGaussianWeight σ μ i = Real.exp (-(k + x) ^ 2 / 2) := by
    rw [discreteGaussianWeight, hy, hsq]
    congr 1
    field_simp
  rw [hw]
  calc (1 - halfExp) * halfExp ^ k * (halfExp ^ (k * (k - 1)) *
        (1 / 2 * (1 / ⌈σ⌉₊ * trialB k x ^ (k + 1))))
      = (1 - halfExp) / (2 * ⌈σ⌉₊) * ((halfExp ^ k * halfExp ^ (k * (k - 1))) *
          trialB k x ^ (k + 1)) := by field_simp
    _ = _ := by
        rw [hk, hB, ← Real.exp_add]
        congr 2
        ring

/-! ## The loop -/

/-- A bind of a measure of mass at most one with kernels of mass at most one has mass at most
one. -/
theorem bind_univ_le_one {α β : Type} [MeasurableSpace α] [DiscreteMeasurableSpace α]
    [MeasurableSpace β] {m : Measure α} {f : α → Measure β} (hm : m Set.univ ≤ 1)
    (hf : ∀ a, f a Set.univ ≤ 1) : m.bind f Set.univ ≤ 1 := by
  rw [Measure.bind_apply MeasurableSet.univ Measurable.of_discrete.aemeasurable]
  calc ∫⁻ a, f a Set.univ ∂m ≤ ∫⁻ _, 1 ∂m := lintegral_mono hf
    _ = m Set.univ := lintegral_one
    _ ≤ 1 := hm

/-- Algorithm G's law has mass one. -/
theorem geometric_univ : geometric Set.univ = 1 := by
  rw [geometric, Measure.sum_apply _ MeasurableSet.univ]
  simp only [FunLike.coe_smul, Pi.smul_apply, measure_univ, smul_eq_mul, mul_one]
  have h1 : 0 < 1 - halfExp := by linarith [halfExp_lt_one]
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun k => mul_nonneg h1.le (pow_nonneg halfExp_pos.le k))
    ((summable_geometric_of_lt_one halfExp_pos.le halfExp_lt_one).mul_left _), tsum_mul_left,
    tsum_geometric_of_lt_one halfExp_pos.le halfExp_lt_one, mul_inv_cancel₀ h1.ne', ofReal_one]

/-- The sign's law has mass one. -/
theorem sign_univ : sign Set.univ = 1 := by
  simp [sign, ENNReal.inv_two_add_inv_two]

/-- The uniform law below `m` has mass at most one (one unless `m = 0`). -/
theorem uniformBelow_univ_le (m : ℕ) : uniformBelow m Set.univ ≤ 1 := by
  rw [uniformBelow, Measure.sum_apply _ MeasurableSet.univ]
  simp only [FunLike.coe_smul, Pi.smul_apply, measure_univ, smul_eq_mul, mul_one]
  rw [tsum_eq_sum (s := Finset.range m) (fun j hj => by simp_all)]
  rw [Finset.sum_congr rfl (g := fun _ => (m : ℝ≥0∞)⁻¹)
      (fun j hj => by simp [Finset.mem_range.1 hj]), Finset.sum_const,
    Finset.card_range, nsmul_eq_mul]
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp
  · rw [ENNReal.mul_inv_cancel (by exact_mod_cast hm.ne') (natCast_ne_top m)]

/-- The trials of Algorithm B have probability at most one: `x ≥ 0`. -/
theorem trialB_le_one {σ : ℝ} (hσ : 0 < σ) (μ : ℝ) (k : ℕ) (b : Bool) (j : ℕ) :
    ENNReal.ofReal (trialB k (offset σ μ k b j)) ≤ 1 := by
  rw [← ofReal_one]
  refine ENNReal.ofReal_le_ofReal (Real.exp_le_one_iff.2 ?_)
  have := offset_nonneg hσ μ k b j
  exact div_nonpos_of_nonpos_of_nonneg (by nlinarith) (by positivity)

open Classical in
/-- A round has mass at most one. -/
theorem round_univ_le_one {σ : ℝ} (hσ : 0 < σ) (μ : ℝ) : round σ μ Set.univ ≤ 1 := by
  have hh : ENNReal.ofReal halfExp ≤ 1 := by
    rw [← ofReal_one]; exact ENNReal.ofReal_le_ofReal halfExp_lt_one.le
  refine bind_univ_le_one geometric_univ.le fun k =>
    bind_univ_le_one (allTrue_univ (bernoulli_univ hh) _).le fun p => ?_
  split_ifs
  · refine bind_univ_le_one sign_univ.le fun b =>
      bind_univ_le_one (uniformBelow_univ_le _) fun j => ?_
    split_ifs
    · refine bind_univ_le_one (allTrue_univ (bernoulli_univ (trialB_le_one hσ μ k b j)) _).le
        fun c => ?_
      split_ifs <;> simp
    · simp
  · simp

/-- A round's total mass, the probability that it accepts: `(1 - e^(-1/2)) / (2 ⌈σ⌉)` times
the Gaussian sum. -/
theorem round_univ {σ : ℝ} (hσ : 0 < σ) (μ : ℝ) :
    round σ μ Set.univ =
      ENNReal.ofReal ((1 - halfExp) / (2 * ⌈σ⌉₊) * discreteGaussianSum σ μ) := by
  have h := Measure.tsum_indicator_apply_singleton (round σ μ) Set.univ MeasurableSet.univ
  simp only [Set.indicator_univ] at h
  have hc : 0 ≤ (1 - halfExp) / (2 * ⌈σ⌉₊) :=
    div_nonneg (by linarith [halfExp_lt_one]) (by positivity)
  rw [← h, tsum_congr (round_singleton hσ μ), ← ENNReal.ofReal_tsum_of_nonneg
    (fun i => mul_nonneg hc (discreteGaussianWeight_nonneg σ μ i))
    ((discreteGaussianSum_summable σ μ hσ).mul_left _), tsum_mul_left, discreteGaussianSum]

/-- **Karney's Algorithm D is exact**: with every Bernoulli trial exact, it draws from the
discrete Gaussian `D_{σ,μ}` for every width `σ > 0` and centre `μ`. -/
theorem karney_eq_discreteGaussianMeasure {σ : ℝ} (hσ : 0 < σ) (μ : ℝ) :
    karney σ μ = discreteGaussianMeasure σ μ := by
  -- The loop divides the round's masses by its acceptance probability.
  have hc : 0 < (1 - halfExp) / (2 * ⌈σ⌉₊) :=
    div_pos (by linarith [halfExp_lt_one]) (by have := Nat.ceil_pos.2 hσ; positivity)
  have hS := discreteGaussianSum_pos σ μ hσ
  have hR := round_univ_le_one hσ μ
  refine Measure.ext_of_singleton fun i => ?_
  rw [karney, repeatRound, Measure.sum_apply _ (measurableSet_singleton _)]
  simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
  rw [ENNReal.tsum_mul_right, ENNReal.tsum_geometric, ENNReal.sub_sub_cancel one_ne_top hR,
    round_univ hσ μ, round_singleton hσ μ, discreteGaussianMeasure_singleton, discreteGaussianPMF,
    ← ENNReal.div_eq_inv_mul, ← ENNReal.ofReal_div_of_pos (mul_pos hc hS)]
  congr 1
  have h1 : 1 - halfExp ≠ 0 := by linarith [halfExp_lt_one]
  field_simp

end Assay.Karney
