/-
  Assay - machine-checked cryptographic reference specifications
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/hatter6822/Orbcrypt/blob/main/LICENSE
-/

module

public import Assay.Lattice.Rlwe
public import Assay.Lattice.Rns
public import Assay.Lattice.Switching
public import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.Linarith

/-!
# CKKS: slots, encoding error, rescaling

CKKS keeps a vector of complex numbers in the slots of a plaintext `m ∈ ℤ[X]/(X^n + 1)`: slot
`j` is `m(ζⱼ) / Δ` for the scaling factor `Δ` and roots `ζⱼ` of `X^n + 1` in `ℂ`. Encoding rounds
the coefficients of `Δ` times the inverse embedding; decryption returns the phase `Δ m + e`, whose
slots are off by `e(ζⱼ) / Δ`; rescaling divides a ciphertext by the last modulus, rounding each
coefficient.

* `Negacyclic.evalAt` — evaluation at a root `ζ` of `X^n + 1` as a ring homomorphism to `ℂ`, so
  slots add and multiply with the plaintexts (`map_add`, `map_mul`); it is the sum of the
  coefficients times the powers of `ζ` (`evalAt_eq_sum`).
* `Negacyclic.norm_evalAt_le`, `norm_evalAt_le_of_coeffs` — on the unit circle a slot is at most
  the sum of the coefficients' sizes, `n B` for coefficients of size at most `B`: the error a
  phase error `e` puts in a slot is at most `n B / Δ`.
* `Negacyclic.norm_evalAt_sub_le` — the encoding error: rounding the coefficients of `Δ v` to
  integers moves every slot by at most `n / 2` (`n / (2Δ)` after scaling back).
* `isRounding_roundDiv` — CKKS's rounded division of a lift of `x` modulo `q L` by `L`
  (`Rns.roundDiv`, computed residue by residue by `Rns.rescaleRound`) rounds `x q / (q L)`.
* `RlweCiphertext.coeffs_phaseOf_of_isRounding` — rescaling: if every coefficient of `c'` rounds
  the matching coefficient of `c` from modulus `Q` to `q`, each coefficient `r` of the new phase
  has `2 |Q r - q φ| ≤ Q (1 + ∑ |sᵢ|)` for the old coefficient `φ` and the secret's coefficients
  `sᵢ`. For `Q = q L` this is `2 |L r - φ| ≤ L (1 + ∑ |sᵢ|)`.
-/

@[expose] public section

namespace Assay.Lattice

open Polynomial Finset

/-! ## Rounding -/

/-- Negating both sides keeps a rounding: if `y` rounds `x q / Q`, `-y` rounds `(-x) q / Q`. -/
theorem IsRounding.neg {Q q : ℕ} [NeZero Q] {x : ZMod Q} {y : ZMod q} (h : IsRounding Q q x y) :
    IsRounding Q q (-x) (-y) := by
  -- For `x = 0` take `-k`; otherwise `(-x).val = Q - x.val` and the lift `q - k`.
  obtain ⟨k, hk, hb⟩ := h
  by_cases hx : x = 0
  · subst hx
    refine ⟨-k, by simp [hk], ?_⟩
    simpa [abs_neg] using hb
  · refine ⟨q - k, by simp [hk], ?_⟩
    rw [ZMod.neg_val]
    simp only [hx, ↓reduceIte]
    rw [Nat.cast_sub (ZMod.val_lt x).le]
    rw [show (Q : ℤ) * (q - k) - q * ((Q : ℤ) - x.val) = -((Q : ℤ) * k - q * x.val) by ring,
      abs_neg]
    exact hb

/-- Rounded division by `L` rounds from modulus `q L` to `q`: for an integer lift `x.val` of
`x`, `⌊x.val / L⌉` rounds `x q / (q L)`. -/
theorem isRounding_roundDiv {q L : ℕ} [NeZero q] [NeZero L] (x : ZMod (q * L)) :
    IsRounding (q * L) q x (Rns.roundDiv x.val L) := by
  -- `(q L) k - q x = q (L k - x)` and `2 |x - L k| ≤ L`.
  refine ⟨Rns.roundDiv x.val L, rfl, ?_⟩
  have h := Rns.abs_sub_mul_roundDiv_le (x.val : ℤ) L
  rw [show ((q * L : ℕ) : ℤ) * Rns.roundDiv x.val L - q * x.val =
      -(q * ((x.val : ℤ) - L * Rns.roundDiv x.val L)) by push_cast; ring,
    abs_neg, abs_mul, abs_of_nonneg (by positivity : (0 : ℤ) ≤ q)]
  push_cast
  nlinarith [abs_nonneg ((x.val : ℤ) - L * Rns.roundDiv x.val L)]

/-! ## Rescaling -/

namespace RlweCiphertext

variable {n : ℕ} [NeZero n]

/-- Rescaling (modulus switching of an RLWE ciphertext): if every coefficient of `c'` rounds
the matching coefficient of `c` from `Q` to `q`, and coefficient `k` of the phase of `c` under
the integer secret with coefficients `s` is `φ`, then coefficient `k` of the phase of `c'` is an
integer `r` with `2 |Q r - q φ| ≤ Q (1 + ∑ |sᵢ|)`. -/
theorem coeffs_phaseOf_of_isRounding {Q q : ℕ} [NeZero Q] [Nontrivial (ZMod Q)]
    [Nontrivial (ZMod q)] (s : Fin n → ℤ) (sQ : Negacyclic (ZMod Q) n)
    (sq : Negacyclic (ZMod q) n) (hsQ : Negacyclic.coeffs sQ = fun i => (s i : ZMod Q))
    (hsq : Negacyclic.coeffs sq = fun i => (s i : ZMod q)) (c : RlweCiphertext (ZMod Q) n)
    (c' : RlweCiphertext (ZMod q) n)
    (ha : ∀ i, IsRounding Q q (Negacyclic.coeffs c.1 i) (Negacyclic.coeffs c'.1 i))
    (hb : ∀ i, IsRounding Q q (Negacyclic.coeffs c.2 i) (Negacyclic.coeffs c'.2 i))
    (k : Fin n) (φ : ℤ) (hφ : Negacyclic.coeffs (phaseOf sQ c) k = φ) :
    ∃ r : ℤ, Negacyclic.coeffs (phaseOf sq c') k = r ∧
      2 * |(Q : ℤ) * r - q * φ| ≤ Q * (1 + ∑ i, |s i|) := by
  -- Coefficient `k` of each phase is the phase of the extracted LWE sample, whose mask
  -- entries are coefficients of the mask or their negations, so they still round.
  rw [← phaseOf_sampleExtract, hsQ] at hφ
  have hmask : ∀ j, IsRounding Q q ((sampleExtract c k).1 j) ((sampleExtract c' k).1 j) := by
    intro j
    simp only [sampleExtract, extractMask]
    split_ifs
    exacts [ha _, (ha _).neg]
  obtain ⟨r, hr, hbd⟩ := LweCiphertext.phaseOf_of_isRounding s (sampleExtract c k)
    (sampleExtract c' k) hmask (hb k) φ hφ
  exact ⟨r, by rw [← phaseOf_sampleExtract, hsq]; exact hr, hbd⟩

end RlweCiphertext

/-! ## Slots -/

namespace Negacyclic

variable {R : Type*} [CommRing R] {n : ℕ}

/-- Evaluation at a root `ζ` of `X^n + 1` in `ℂ`, through `φ` on the coefficients: the slot at
`ζ`, as a ring homomorphism. -/
noncomputable def evalAt (φ : R →+* ℂ) (ζ : ℂ) (hζ : ζ ^ n + 1 = 0) : Negacyclic R n →+* ℂ :=
  AdjoinRoot.lift φ ζ (by simpa [eval₂_add, eval₂_X_pow, eval₂_one] using hζ)

variable [Nontrivial R] [NeZero n]

/-- The slot is the sum of the coefficients times the powers of `ζ`. -/
theorem evalAt_eq_sum (φ : R →+* ℂ) {ζ : ℂ} (hζ : ζ ^ n + 1 = 0) (f : Negacyclic R n) :
    evalAt φ ζ hζ f = ∑ i : Fin n, φ (coeffs f i) * ζ ^ (i : ℕ) := by
  conv_lhs => rw [← sum_coeffs f]
  simp only [map_sum, Algebra.smul_def, map_mul, map_pow, evalAt, AdjoinRoot.algebraMap_eq,
    AdjoinRoot.lift_of, AdjoinRoot.lift_root]

/-- On the unit circle a slot is at most the sum of the coefficients' sizes. -/
theorem norm_evalAt_le (φ : R →+* ℂ) {ζ : ℂ} (hζ : ζ ^ n + 1 = 0) (hζ1 : ‖ζ‖ = 1)
    (f : Negacyclic R n) : ‖evalAt φ ζ hζ f‖ ≤ ∑ i : Fin n, ‖φ (coeffs f i)‖ := by
  -- The triangle inequality, with `‖ζ^i‖ = 1`.
  rw [evalAt_eq_sum]
  refine (norm_sum_le _ _).trans (le_of_eq (Finset.sum_congr rfl fun i _ => ?_))
  rw [norm_mul, norm_pow, hζ1, one_pow, mul_one]

/-- A slot of an integer polynomial with coefficients of size at most `B` is at most `n B`. -/
theorem norm_evalAt_le_of_coeffs {ζ : ℂ} (hζ : ζ ^ n + 1 = 0) (hζ1 : ‖ζ‖ = 1)
    (e : Negacyclic ℤ n) {B : ℝ} (he : ∀ i, |((coeffs e i : ℤ) : ℝ)| ≤ B) :
    ‖evalAt (Int.castRingHom ℂ) ζ hζ e‖ ≤ n * B := by
  -- Each of the `n` terms is at most `B`.
  refine (norm_evalAt_le _ hζ hζ1 e).trans ?_
  calc ∑ i : Fin n, ‖(Int.castRingHom ℂ) (coeffs e i)‖ ≤ ∑ _i : Fin n, B :=
        Finset.sum_le_sum fun i _ => by
          simpa [Complex.norm_intCast, Int.cast_abs] using he i
    _ = n * B := by simp

/-- The encoding error: if the integer polynomial `c` rounds the real polynomial `Δ v`
coefficient by coefficient, every slot of `c` is within `n / 2` of `Δ` times the slot of `v`. -/
theorem norm_evalAt_sub_le {ζ : ℂ} (hζ : ζ ^ n + 1 = 0) (hζ1 : ‖ζ‖ = 1) (Δ : ℝ)
    (v : Negacyclic ℝ n) (c : Negacyclic ℤ n)
    (hc : ∀ i, |((coeffs c i : ℤ) : ℝ) - Δ * coeffs v i| ≤ 1 / 2) :
    ‖evalAt (Int.castRingHom ℂ) ζ hζ c - Δ * evalAt Complex.ofRealHom ζ hζ v‖ ≤ n / 2 := by
  -- Termwise, `cᵢ ζ^i - Δ vᵢ ζ^i = (cᵢ - Δ vᵢ) ζ^i`, each of size at most `1/2`.
  rw [evalAt_eq_sum, evalAt_eq_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine (norm_sum_le _ _).trans ?_
  calc ∑ i : Fin n, ‖(Int.castRingHom ℂ) (coeffs c i) * ζ ^ (i : ℕ) -
        (Δ : ℂ) * (Complex.ofRealHom (coeffs v i) * ζ ^ (i : ℕ))‖
      ≤ ∑ _i : Fin n, (1 / 2 : ℝ) := Finset.sum_le_sum fun i _ => by
        rw [show (Int.castRingHom ℂ) (coeffs c i) * ζ ^ (i : ℕ) -
            (Δ : ℂ) * (Complex.ofRealHom (coeffs v i) * ζ ^ (i : ℕ)) =
            ((((coeffs c i : ℤ) : ℝ) - Δ * coeffs v i : ℝ) : ℂ) * ζ ^ (i : ℕ) by
          simp only [eq_intCast, Complex.ofRealHom_eq_coe, Complex.ofReal_sub,
            Complex.ofReal_mul, Complex.ofReal_intCast]; ring,
          norm_mul, norm_pow, hζ1, one_pow, mul_one, Complex.norm_real, Real.norm_eq_abs]
        exact hc i
    _ = n / 2 := by simp; ring

end Negacyclic

end Assay.Lattice
