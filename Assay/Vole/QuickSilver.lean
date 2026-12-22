/-
  Assay - machine-checked cryptographic reference specifications
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/hatter6822/Orbcrypt/blob/main/LICENSE
-/

module
public import Mathlib.Algebra.Polynomial.BigOperators
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.RingTheory.MvPolynomial.Homogeneous

/-!
# The QuickSilver degree check

VOLE-in-the-head proofs check polynomial constraints on committed values with QuickSilver.
The prover holds values `w i` with tags `V i`; the verifier holds the keys
`Q i = V i + w i * Δ` and the global key `Δ`. For a constraint `f` of total degree at most
`d`, write `f_k` for its homogeneous part of degree `k`. The verifier computes
`∑ k ≤ d, f_k (Q) * Δ ^ (d - k)`. As a function of `Δ` this is the value at `Δ` of a
polynomial `P` of degree at most `d` whose coefficients the prover can compute from `w` and
`V` (`Assay.Vole.checkPoly`), and the coefficient of `Δ ^ d` is `f (w)`.

* **Completeness.** If `f (w) = 0`, the prover sends the `d` lower coefficients of `P` and
  the verifier's value equals them evaluated at `Δ`, whatever `Δ` is.
* **Soundness.** If `f (w) ≠ 0`, then whatever `d` coefficients the prover sends, the check
  holds for at most `d` values of `Δ`: the difference is a nonzero polynomial of degree at
  most `d`. With `Δ` uniform and hidden from the prover, a false constraint passes with
  probability at most `d / |F|`.

FAEST checks the AES constraints and SDitH its multiplexer constraints this way (degree two
and the circuit's degree).

## Main definitions

* `Assay.Vole.checkValue` — the verifier's value `∑ k ≤ d, f_k (Q) * Δ ^ (d - k)`.
* `Assay.Vole.checkPoly` — the polynomial `P` whose value at `Δ` it is.

## Main results

* `Assay.Vole.eval_checkPoly` — `P (Δ)` is the verifier's value on `Q = V + w Δ`.
* `Assay.Vole.natDegree_checkPoly_le`, `Assay.Vole.coeff_checkPoly` — `P` has degree at most
  `d`, and its coefficient of degree `d` is `f (w)`.
* `Assay.Vole.check_complete` — completeness.
* `Assay.Vole.card_check_le` — soundness: at most `d` values of `Δ` pass a false constraint.
-/

@[expose] public section

namespace Assay.Vole

open Polynomial Finset

variable {σ F : Type*} [Field F]

/-- The line `a + b X`. -/
noncomputable def line (a b : F) : F[X] := C b * X + C a

/-- A line has degree at most one. -/
theorem natDegree_line_le (a b : F) : (line a b).natDegree ≤ 1 := natDegree_linear_le

/-- The coefficient of degree one of the line `a + b X` is its slope `b`. -/
theorem coeff_line_one (a b : F) : (line a b).coeff 1 = b := by
  simp [line, coeff_C]

/-- The coefficient of a product at the sum of degree bounds is the product of the
coefficients there, and the product's degree is at most the sum. -/
theorem coeff_prod_sum {ι : Type*} [DecidableEq ι] (s : Finset ι) (p : ι → F[X]) (n : ι → ℕ)
    (h : ∀ i ∈ s, (p i).natDegree ≤ n i) :
    (∏ i ∈ s, p i).natDegree ≤ ∑ i ∈ s, n i ∧
      (∏ i ∈ s, p i).coeff (∑ i ∈ s, n i) = ∏ i ∈ s, (p i).coeff (n i) := by
  -- Induction on `s`, multiplying in one factor at a time.
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hs := ih fun i hi => h i (mem_insert_of_mem hi)
    have hpa := h a (mem_insert_self a s)
    rw [prod_insert ha, sum_insert ha, prod_insert ha]
    refine ⟨natDegree_mul_le.trans (add_le_add hpa hs.1), ?_⟩
    rw [coeff_mul_add_eq_of_natDegree_le hpa hs.1, hs.2]

/-- A monomial evaluated on lines: degree at most the monomial's degree, and the coefficient
there is the monomial evaluated at the slopes. -/
theorem monomial_on_lines (a b : σ → F) (s : σ →₀ ℕ) :
    (∏ i ∈ s.support, line (a i) (b i) ^ s i).natDegree ≤ s.degree ∧
      (∏ i ∈ s.support, line (a i) (b i) ^ s i).coeff s.degree =
        ∏ i ∈ s.support, b i ^ s i := by
  -- Each factor `line ^ k` has degree at most `k` and top coefficient `b ^ k`.
  classical
  have hdeg : ∀ i ∈ s.support, (line (a i) (b i) ^ s i).natDegree ≤ s i := fun i _ =>
    natDegree_pow_le.trans (by simpa using Nat.mul_le_mul_left (s i) (natDegree_line_le _ _))
  have h := coeff_prod_sum s.support (fun i => line (a i) (b i) ^ s i) s hdeg
  rw [Finsupp.degree_apply]
  refine ⟨h.1, h.2.trans (prod_congr rfl fun i _ => ?_)⟩
  simpa [coeff_line_one] using coeff_pow_of_natDegree_le (m := s i) (natDegree_line_le (a i) (b i))

/-- A homogeneous polynomial of degree `k` evaluated on lines: degree at most `k`, and the
coefficient of degree `k` is the polynomial evaluated at the slopes. -/
theorem homogeneous_on_lines {g : MvPolynomial σ F} {k : ℕ} (hg : g.IsHomogeneous k)
    (a b : σ → F) :
    (MvPolynomial.aeval (fun i => line (a i) (b i)) g).natDegree ≤ k ∧
      (MvPolynomial.aeval (fun i => line (a i) (b i)) g).coeff k = MvPolynomial.eval b g := by
  -- Expand `g` into its monomials, each of degree `k`, and apply `monomial_on_lines`.
  classical
  have hdeg : ∀ s ∈ g.support, s.degree = k := fun s hs => by
    have := hg (MvPolynomial.mem_support_iff.mp hs)
    rwa [Finsupp.degree_eq_weight_one]
  rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq, Polynomial.algebraMap_eq]
  refine ⟨natDegree_sum_le_of_forall_le _ _ fun s hs => ?_, ?_⟩
  · exact (natDegree_C_mul_le _ _).trans ((monomial_on_lines a b s).1.trans (hdeg s hs).le)
  · rw [Polynomial.finsetSum_coeff, MvPolynomial.eval_eq]
    refine sum_congr rfl fun s hs => ?_
    rw [coeff_C_mul, ← hdeg s hs, (monomial_on_lines a b s).2]

/-- The verifier's value for the constraint `f` at degree bound `d`, on keys `Q` and global
key `Δ`: `∑ k ≤ d, f_k (Q) * Δ ^ (d - k)`, with `f_k` the homogeneous parts of `f`. -/
noncomputable def checkValue (f : MvPolynomial σ F) (d : ℕ) (Q : σ → F) (Δ : F) : F :=
  ∑ k ∈ range (d + 1), MvPolynomial.eval Q (MvPolynomial.homogeneousComponent k f) * Δ ^ (d - k)

/-- The polynomial in `Δ` that the verifier's value is, when `Q = V + w Δ`: the prover
computes it from its values `w` and tags `V`. -/
noncomputable def checkPoly (f : MvPolynomial σ F) (d : ℕ) (V w : σ → F) : F[X] :=
  ∑ k ∈ range (d + 1),
    MvPolynomial.aeval (fun i => line (V i) (w i)) (MvPolynomial.homogeneousComponent k f) *
      X ^ (d - k)

/-- The polynomial evaluated at `Δ` is the verifier's value on the keys `Q = V + w Δ`. -/
theorem eval_checkPoly (f : MvPolynomial σ F) (d : ℕ) (V w : σ → F) (Δ : F) :
    (checkPoly f d V w).eval Δ = checkValue f d (fun i => V i + w i * Δ) Δ := by
  -- Evaluating at `Δ` commutes with substituting the lines, which become `V i + w i * Δ`.
  have hsub : ∀ g : MvPolynomial σ F,
      (MvPolynomial.aeval (fun i => line (V i) (w i)) g).eval Δ =
        MvPolynomial.eval (fun i => V i + w i * Δ) g := by
    intro g
    have h := congrArg (fun φ : MvPolynomial σ F →ₐ[F] F => φ g)
      (MvPolynomial.comp_aeval (R := F) (fun i => line (V i) (w i)) (Polynomial.aeval Δ))
    simp only [AlgHom.comp_apply, Polynomial.coe_aeval_eq_eval] at h
    rw [h, MvPolynomial.aeval_def, Algebra.algebraMap_self]
    simp only [MvPolynomial.eval, MvPolynomial.coe_eval₂Hom]
    congr 1
    funext i
    simp [line, add_comm]
  simp only [checkPoly, checkValue, eval_finsetSum, eval_mul, eval_pow, eval_X, hsub]

/-- The polynomial has degree at most `d`. -/
theorem natDegree_checkPoly_le (f : MvPolynomial σ F) (d : ℕ) (V w : σ → F) :
    (checkPoly f d V w).natDegree ≤ d := by
  -- The `k`-th term has degree at most `k + (d - k) = d`.
  refine natDegree_sum_le_of_forall_le _ _ fun k hk => ?_
  have hkd : k ≤ d := Nat.lt_succ_iff.mp (mem_range.mp hk)
  refine natDegree_mul_le.trans ?_
  have h1 := (homogeneous_on_lines
    (MvPolynomial.homogeneousComponent_isHomogeneous k f) V w).1
  have h2 : (X ^ (d - k) : F[X]).natDegree ≤ d - k := natDegree_X_pow_le _
  omega

/-- The homogeneous parts of degree at most `d` sum to `f` when `f` has total degree at
most `d`. -/
theorem sum_homogeneousComponent_of_le {f : MvPolynomial σ F} {d : ℕ}
    (h : f.totalDegree ≤ d) :
    ∑ k ∈ range (d + 1), MvPolynomial.homogeneousComponent k f = f := by
  -- The parts above the total degree vanish.
  conv_rhs => rw [← MvPolynomial.sum_homogeneousComponent f]
  symm
  refine sum_subset (range_subset_range.mpr (by omega)) fun k hk hk' => ?_
  exact MvPolynomial.homogeneousComponent_eq_zero k f (by simp at hk'; omega)

/-- The coefficient of degree `d` is the constraint evaluated at the prover's values. -/
theorem coeff_checkPoly {f : MvPolynomial σ F} {d : ℕ} (h : f.totalDegree ≤ d)
    (V w : σ → F) : (checkPoly f d V w).coeff d = MvPolynomial.eval w f := by
  -- Term `k` contributes the coefficient of degree `k` of the `k`-th part, which is that part
  -- evaluated at `w`; the parts sum to `f`.
  rw [checkPoly, finsetSum_coeff]
  conv_rhs => rw [← sum_homogeneousComponent_of_le h, map_sum]
  refine sum_congr rfl fun k hk => ?_
  have hkd : k ≤ d := Nat.lt_succ_iff.mp (mem_range.mp hk)
  have hc := coeff_mul_X_pow (MvPolynomial.aeval (fun i => line (V i) (w i))
    (MvPolynomial.homogeneousComponent k f)) (d - k) k
  rw [show k + (d - k) = d by omega] at hc
  rw [hc]
  exact (homogeneous_on_lines (MvPolynomial.homogeneousComponent_isHomogeneous k f) V w).2

/-- Completeness: if the constraint holds, the verifier's value equals the polynomial's `d`
lower coefficients evaluated at `Δ`, for every `Δ`. -/
theorem check_complete {f : MvPolynomial σ F} {d : ℕ} (h : f.totalDegree ≤ d) {V w : σ → F}
    (hf : MvPolynomial.eval w f = 0) (Δ : F) :
    checkValue f d (fun i => V i + w i * Δ) Δ =
      ∑ j ∈ range d, (checkPoly f d V w).coeff j * Δ ^ j := by
  -- Write the polynomial by its coefficients; the top one is `f (w) = 0`.
  rw [← eval_checkPoly, eval_eq_sum_range' (Nat.lt_succ_of_le (natDegree_checkPoly_le f d V w)),
    sum_range_succ, coeff_checkPoly h, hf, zero_mul, add_zero]

/-- Soundness: if the constraint fails, then for any `d` coefficients the prover sends, at
most `d` values of `Δ` make the verifier's value match them. -/
theorem card_check_le [Fintype F] [DecidableEq F] {f : MvPolynomial σ F} {d : ℕ}
    (h : f.totalDegree ≤ d) {V w : σ → F} (hf : MvPolynomial.eval w f ≠ 0) (c : ℕ → F) :
    (univ.filter fun Δ =>
      checkValue f d (fun i => V i + w i * Δ) Δ = ∑ j ∈ range d, c j * Δ ^ j).card ≤ d := by
  -- The difference `R` of the check polynomial and the prover's polynomial is nonzero (its
  -- coefficient of degree `d` is `f (w)`) and of degree at most `d`; every passing `Δ` is
  -- one of its roots.
  set S : F[X] := ∑ j ∈ range d, C (c j) * X ^ j
  set R : F[X] := checkPoly f d V w - S
  have hSdeg : S.natDegree < d ∨ d = 0 := by
    rcases Nat.eq_zero_or_pos d with hd | hd
    · exact Or.inr hd
    · left
      refine lt_of_le_of_lt (natDegree_sum_le_of_forall_le _ _ (n := d - 1) fun j hj => ?_)
        (by omega)
      have := mem_range.mp hj
      exact (natDegree_C_mul_X_pow_le _ _).trans (by omega)
  have hScoeff : S.coeff d = 0 := by
    rcases hSdeg with hlt | hd
    · exact coeff_eq_zero_of_natDegree_lt hlt
    · simp [S, hd]
  have hRcoeff : R.coeff d = MvPolynomial.eval w f := by
    simp [R, coeff_checkPoly h, hScoeff]
  have hR0 : R ≠ 0 := fun h0 => hf (by rw [← hRcoeff, h0, coeff_zero])
  have hRdeg : R.natDegree ≤ d := by
    refine (natDegree_sub_le _ _).trans (max_le (natDegree_checkPoly_le f d V w) ?_)
    rcases hSdeg with hlt | hd
    · exact hlt.le
    · simp [S, hd]
  have hsub : (univ.filter fun Δ =>
      checkValue f d (fun i => V i + w i * Δ) Δ = ∑ j ∈ range d, c j * Δ ^ j) ⊆
        R.roots.toFinset := by
    intro Δ hΔ
    rw [mem_filter] at hΔ
    rw [Multiset.mem_toFinset, mem_roots hR0, IsRoot, eval_sub, eval_checkPoly, hΔ.2]
    simp [S, eval_finsetSum]
  exact (card_le_card hsub).trans ((Multiset.toFinset_card_le _).trans
    ((card_roots' R).trans hRdeg))

/-! ## The algebra of `checkPoly`

The check polynomial of a circuit built from variables, constants, sums and products is computed
operation by operation: it is additive, multiplicative at summed degree bounds, and raising the
bound multiplies it by a power of `X`. -/

/-- `checkPoly` is additive in the constraint. -/
theorem checkPoly_add (f g : MvPolynomial σ F) (d : ℕ) (V w : σ → F) :
    checkPoly (f + g) d V w = checkPoly f d V w + checkPoly g d V w := by
  -- Homogeneous parts and substitution are linear.
  simp only [checkPoly, map_add, add_mul, sum_add_distrib]

/-- `checkPoly` of a finite sum is the sum. -/
theorem checkPoly_sum {ι : Type*} (s : Finset ι) (f : ι → MvPolynomial σ F) (d : ℕ)
    (V w : σ → F) :
    checkPoly (∑ i ∈ s, f i) d V w = ∑ i ∈ s, checkPoly (f i) d V w := by
  -- Induction on `s`, by `checkPoly_add`.
  classical
  induction s using Finset.induction_on with
  | empty => simp [checkPoly]
  | insert a s ha ih => rw [sum_insert ha, sum_insert ha, checkPoly_add, ih]

/-- A homogeneous constraint of degree `k ≤ D`: its polynomial is the constraint on the lines,
raised by `X ^ (D - k)`. -/
theorem checkPoly_of_isHomogeneous {h : MvPolynomial σ F} {k D : ℕ} (hh : h.IsHomogeneous k)
    (hk : k ≤ D) (V w : σ → F) :
    checkPoly h D V w = MvPolynomial.aeval (fun i => line (V i) (w i)) h * X ^ (D - k) := by
  -- Only the part of degree `k` is nonzero.
  rw [checkPoly, sum_eq_single k]
  · rw [MvPolynomial.homogeneousComponent_eq_self hh]
  · intro b _ hb
    rw [MvPolynomial.homogeneousComponent_of_mem hh]; simp [hb]
  · intro hk'; simp at hk'; omega

/-- **`checkPoly` is multiplicative**: the product of constraints of degrees at most `d` and
`e`, at bound `d + e`, gives the product of the polynomials. -/
theorem checkPoly_mul {f g : MvPolynomial σ F} {d e : ℕ} (hf : f.totalDegree ≤ d)
    (hg : g.totalDegree ≤ e) (V w : σ → F) :
    checkPoly (f * g) (d + e) V w = checkPoly f d V w * checkPoly g e V w := by
  -- Split both into homogeneous parts; the product of parts `a` and `b` is homogeneous of
  -- degree `a + b`.
  conv_lhs => rw [← sum_homogeneousComponent_of_le hf, ← sum_homogeneousComponent_of_le hg,
    sum_mul_sum, checkPoly_sum]
  rw [checkPoly, checkPoly, sum_mul_sum]
  refine sum_congr rfl fun a ha => ?_
  rw [checkPoly_sum]
  refine sum_congr rfl fun b hb => ?_
  have ha' : a ≤ d := Nat.lt_succ_iff.mp (mem_range.mp ha)
  have hb' : b ≤ e := Nat.lt_succ_iff.mp (mem_range.mp hb)
  rw [checkPoly_of_isHomogeneous ((MvPolynomial.homogeneousComponent_isHomogeneous a f).mul
    (MvPolynomial.homogeneousComponent_isHomogeneous b g)) (by omega), map_mul,
    show d + e - (a + b) = (d - a) + (e - b) by omega, pow_add]
  ring

/-- Raising the bound by `k` multiplies the polynomial by `X ^ k`. -/
theorem checkPoly_raise {f : MvPolynomial σ F} {d : ℕ} (hf : f.totalDegree ≤ d) (k : ℕ)
    (V w : σ → F) : checkPoly f (k + d) V w = X ^ k * checkPoly f d V w := by
  -- `f = 1 * f`, and the constant `1` at bound `k` is `X ^ k`.
  have h1 : checkPoly (1 * f) (k + d) V w = checkPoly 1 k V w * checkPoly f d V w :=
    checkPoly_mul (by simp) hf V w
  rw [one_mul] at h1
  rw [h1, checkPoly_of_isHomogeneous (MvPolynomial.isHomogeneous_one σ F) (Nat.zero_le k)]
  simp

/-- A constant `c` at bound `d` gives `c X ^ d`. -/
theorem checkPoly_C (c : F) (d : ℕ) (V w : σ → F) :
    checkPoly (MvPolynomial.C c) d V w = C c * X ^ d := by
  -- A constant is homogeneous of degree zero.
  rw [checkPoly_of_isHomogeneous (MvPolynomial.isHomogeneous_C σ c) (Nat.zero_le d)]
  simp

/-- A variable at bound one gives its line. -/
theorem checkPoly_X (i : σ) (V w : σ → F) :
    checkPoly (MvPolynomial.X i) 1 V w = line (V i) (w i) := by
  -- A variable is homogeneous of degree one.
  rw [checkPoly_of_isHomogeneous (MvPolynomial.isHomogeneous_X F i) le_rfl]
  simp

/-- `checkPoly` commutes with scaling by a constant. -/
theorem checkPoly_C_mul {f : MvPolynomial σ F} (c : F) (d : ℕ) (V w : σ → F) :
    checkPoly (MvPolynomial.C c * f) d V w = C c * checkPoly f d V w := by
  -- Each homogeneous part is scaled by `c`.
  simp only [checkPoly, MvPolynomial.homogeneousComponent_C_mul, map_mul, MvPolynomial.aeval_C,
    Polynomial.algebraMap_eq, mul_sum, mul_assoc]

/-! ### The verifier's value, operation by operation -/

/-- The verifier's value on keys `Q` is the check polynomial with tags `Q` and zero values,
at `Δ`. -/
theorem checkValue_eq_eval_checkPoly (f : MvPolynomial σ F) (d : ℕ) (Q : σ → F) (Δ : F) :
    checkValue f d Q Δ = (checkPoly f d Q 0).eval Δ := by
  -- `eval_checkPoly` with zero values.
  simp [eval_checkPoly]

/-- The verifier's value is additive in the constraint. -/
theorem checkValue_add (f g : MvPolynomial σ F) (d : ℕ) (Q : σ → F) (Δ : F) :
    checkValue (f + g) d Q Δ = checkValue f d Q Δ + checkValue g d Q Δ := by
  -- Through `checkPoly_add`.
  simp only [checkValue_eq_eval_checkPoly, checkPoly_add, eval_add]

/-- The verifier's value of a finite sum of constraints is the sum. -/
theorem checkValue_sum {ι : Type*} (s : Finset ι) (f : ι → MvPolynomial σ F) (d : ℕ)
    (Q : σ → F) (Δ : F) :
    checkValue (∑ i ∈ s, f i) d Q Δ = ∑ i ∈ s, checkValue (f i) d Q Δ := by
  -- Through `checkPoly_sum`.
  simp only [checkValue_eq_eval_checkPoly, checkPoly_sum, eval_finsetSum]

/-- The verifier's value commutes with scaling by a constant. -/
theorem checkValue_C_mul (f : MvPolynomial σ F) (c : F) (d : ℕ) (Q : σ → F) (Δ : F) :
    checkValue (MvPolynomial.C c * f) d Q Δ = c * checkValue f d Q Δ := by
  -- Through `checkPoly_C_mul`.
  simp only [checkValue_eq_eval_checkPoly, checkPoly_C_mul, eval_mul, eval_C]

/-- Raising the bound by `k` multiplies the verifier's value by `Δ ^ k`. -/
theorem checkValue_raise {f : MvPolynomial σ F} {d : ℕ} (hf : f.totalDegree ≤ d) (k : ℕ)
    (Q : σ → F) (Δ : F) : checkValue f (k + d) Q Δ = Δ ^ k * checkValue f d Q Δ := by
  -- Through `checkPoly_raise`.
  simp only [checkValue_eq_eval_checkPoly, checkPoly_raise hf, eval_mul, eval_pow, eval_X]

/-- Renaming the variables of a constraint reads the keys through the renaming. -/
theorem checkValue_rename {τ : Type*} (e : σ → τ) (f : MvPolynomial σ F) (d : ℕ) (Q : τ → F)
    (Δ : F) : checkValue (MvPolynomial.rename e f) d Q Δ = checkValue f d (Q ∘ e) Δ := by
  -- Renaming commutes with taking homogeneous parts and with evaluation.
  simp only [checkValue, ← MvPolynomial.rename_homogeneousComponent, MvPolynomial.eval_rename]

end Assay.Vole
