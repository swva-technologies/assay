/-
  Assay - machine-checked cryptographic reference specifications
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/hatter6822/Orbcrypt/blob/main/LICENSE
-/

module

public import Assay.Lattice.BlindRotation
public import Mathlib.Data.ZMod.ValMinAbs

/-!
# Coefficient bounds in the negacyclic ring

Noise in RLWE and RGSW ciphertexts over `ZMod q` is measured coefficient by coefficient, by the
centred representative `ZMod.valMinAbs` in `(-q/2, q/2]`. `Negacyclic.CoeffBound f B` says that
every coefficient of `f` has centred absolute value at most `B`.

*Coefficients* (`coeffs_neg`, `coeffs_smul`, `coeffs_root_mul`): multiplying by `X` shifts the
coefficients up by one and negates the one that wraps past `X^n`.

*Bounds* (`CoeffBound.add`, `CoeffBound.neg`, `CoeffBound.smul`, `coeffBound_sum`): the bound is
subadditive and scales with the centred size of a scalar. Rotation by any power of `X` keeps it
(`CoeffBound.root_pow_mul`, `CoeffBound.rootZPow_mul`), and a product is bounded by `n` times the
product of the bounds (`CoeffBound.mul`).

*Noise of bootstrapping* (`coeffBound_extProdNoise`, `coeffBound_ternaryNoise`,
`coeffBound_blindRotateNoise`): the external product's noise is at most `2 |t| n D E` for digits
bounded by `D` and row errors by `E`; a ternary step's noise is at most twice the noise of its two
external products, plus the decomposition error; the noise of a chain of steps is at most the sum
of the steps' bounds, because rotations keep bounds.
-/

@[expose] public section

open Polynomial Finset

namespace Assay.Lattice

/-- The centred representative of a product is at most the product of the centred
representatives, in absolute value. -/
theorem natAbs_valMinAbs_mul_le {q : ℕ} [NeZero q] (a b : ZMod q) :
    (ZMod.valMinAbs (a * b)).natAbs ≤ (ZMod.valMinAbs a).natAbs * (ZMod.valMinAbs b).natAbs := by
  -- `valMinAbs a * valMinAbs b` represents `a * b`; the centred representative is the smallest.
  rw [← Int.natAbs_mul]
  apply ZMod.natAbs_min_of_le_div_two q
  · simp
  · exact ZMod.natAbs_valMinAbs_le _

/-- The centred representative of an integer's residue is at most the integer, in absolute
value. -/
theorem natAbs_valMinAbs_intCast_le {q : ℕ} [NeZero q] (e : ℤ) :
    (ZMod.valMinAbs (e : ZMod q)).natAbs ≤ e.natAbs :=
  ZMod.natAbs_min_of_le_div_two q _ _ (by simp) (ZMod.natAbs_valMinAbs_le _)

namespace Negacyclic

section Coefficients

variable {R : Type*} [CommRing R] [Nontrivial R] {n : ℕ} [NeZero n]

/-- Coefficients of a negation. -/
theorem coeffs_neg (f : Negacyclic R n) : coeffs (-f) = -coeffs f := by
  funext k; simp [coeffs]

/-- Coefficients of zero. -/
theorem coeffs_zero : coeffs (0 : Negacyclic R n) = 0 := by
  funext k; simp [coeffs]

/-- Coefficients of a scalar multiple. -/
theorem coeffs_smul (c : R) (f : Negacyclic R n) : coeffs (c • f) = c • coeffs f := by
  funext k; simp [coeffs]

/-- Multiplying by `X` shifts the coefficients up by one; the top one wraps to the constant
coefficient, negated, since `X^n = -1`. -/
theorem coeffs_root_mul (f : Negacyclic R n) (k : Fin n) :
    coeffs (AdjoinRoot.root (X ^ n + 1 : R[X]) * f) k =
      if h : 0 < (k : ℕ) then coeffs f ⟨k - 1, by omega⟩
      else -coeffs f ⟨n - 1, by have := NeZero.pos n; omega⟩ := by
  -- Expand `f` in the basis; `X · X^j = X^(j+1)` has one nonzero coefficient.
  have hlin : ∀ x : Negacyclic R n, coeffs x k = basis.repr x k := fun _ => rfl
  conv_lhs => rw [← sum_coeffs f]
  rw [Finset.mul_sum, hlin, map_sum, Finsupp.finsetSum_apply]
  have hterm : ∀ j : Fin n, basis.repr (AdjoinRoot.root (X ^ n + 1 : R[X]) *
      (coeffs f j • AdjoinRoot.root (X ^ n + 1 : R[X]) ^ (j : ℕ))) k =
      coeffs f j * (if (j : ℕ) + 1 = k then 1 else if (j : ℕ) + 1 = k + n then -1 else 0) := by
    intro j
    rw [mul_smul_comm, ← pow_succ', map_smul, Finsupp.coe_smul, Pi.smul_apply, ← coeffs,
      coeffs_root_pow (by omega), smul_eq_mul]
  simp only [hterm]
  split_ifs with hk
  · rw [Finset.sum_eq_single ⟨k - 1, by omega⟩]
    · simp [show k - 1 + 1 = (k : ℕ) by omega]
    · intro j _ hj
      have : (j : ℕ) + 1 ≠ k := fun h => hj (Fin.ext (by simp; omega))
      simp [this, show (j : ℕ) + 1 ≠ k + n by omega]
    · simp
  · rw [Finset.sum_eq_single ⟨n - 1, by have := NeZero.pos n; omega⟩]
    · have hn := NeZero.pos n
      have hk0 : (k : ℕ) = 0 := by omega
      simp [hk0, show n - 1 + 1 = n by omega, hn.ne']
    · intro j _ hj
      have : (j : ℕ) + 1 ≠ k + n := fun h => hj (Fin.ext (by simp; omega))
      simp [this, show (j : ℕ) + 1 ≠ k by omega]
    · simp

end Coefficients

section Bounds

variable {n : ℕ} [NeZero n] {q : ℕ} [Nontrivial (ZMod q)]

/-- Every coefficient of `f` has centred absolute value at most `B`. -/
def CoeffBound (f : Negacyclic (ZMod q) n) (B : ℕ) : Prop :=
  ∀ k, (ZMod.valMinAbs (coeffs f k)).natAbs ≤ B

/-- Zero meets every bound. -/
theorem coeffBound_zero (B : ℕ) : CoeffBound (0 : Negacyclic (ZMod q) n) B := by
  intro k; simp [coeffs_zero]

/-- A bound can be raised. -/
theorem CoeffBound.mono {f : Negacyclic (ZMod q) n} {B C : ℕ} (h : CoeffBound f B)
    (hBC : B ≤ C) :
    CoeffBound f C := fun k => (h k).trans hBC

/-- Bounds add under sums. -/
theorem CoeffBound.add {f g : Negacyclic (ZMod q) n} {B C : ℕ} (hf : CoeffBound f B)
    (hg : CoeffBound g C) : CoeffBound (f + g) (B + C) := by
  intro k
  rw [coeffs_add, Pi.add_apply]
  exact (ZMod.natAbs_valMinAbs_add_le _ _).trans
    ((Int.natAbs_add_le _ _).trans (add_le_add (hf k) (hg k)))

/-- Negation keeps a bound. -/
theorem CoeffBound.neg {f : Negacyclic (ZMod q) n} {B : ℕ} (hf : CoeffBound f B) :
    CoeffBound (-f) B := by
  intro k; rw [coeffs_neg, Pi.neg_apply, ZMod.natAbs_valMinAbs_neg]; exact hf k

/-- Bounds add under differences. -/
theorem CoeffBound.sub {f g : Negacyclic (ZMod q) n} {B C : ℕ} (hf : CoeffBound f B)
    (hg : CoeffBound g C) : CoeffBound (f - g) (B + C) := by
  rw [sub_eq_add_neg]; exact hf.add hg.neg

/-- A scalar multiple is bounded by the scalar's centred size times the bound. -/
theorem CoeffBound.smul [NeZero q] {f : Negacyclic (ZMod q) n} {B : ℕ} (hf : CoeffBound f B)
    (c : ZMod q) :
    CoeffBound (c • f) ((ZMod.valMinAbs c).natAbs * B) := by
  intro k
  rw [coeffs_smul, Pi.smul_apply, smul_eq_mul]
  exact (natAbs_valMinAbs_mul_le _ _).trans (Nat.mul_le_mul_left _ (hf k))

/-- A finite sum is bounded by the sum of the bounds. -/
theorem coeffBound_sum {ι : Type*} (s : Finset ι) (f : ι → Negacyclic (ZMod q) n) (B : ι → ℕ)
    (h : ∀ i ∈ s, CoeffBound (f i) (B i)) : CoeffBound (∑ i ∈ s, f i) (∑ i ∈ s, B i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using coeffBound_zero 0
  | insert a s ha ih =>
    rw [sum_insert ha, sum_insert ha]
    exact (h a (mem_insert_self a s)).add (ih fun i hi => h i (mem_insert_of_mem hi))

/-- Multiplying by `X` keeps a bound: it permutes the coefficients up to sign. -/
theorem CoeffBound.root_mul {f : Negacyclic (ZMod q) n} {B : ℕ} (hf : CoeffBound f B) :
    CoeffBound (AdjoinRoot.root (X ^ n + 1 : (ZMod q)[X]) * f) B := by
  intro k
  rw [coeffs_root_mul]
  split_ifs
  · exact hf _
  · rw [ZMod.natAbs_valMinAbs_neg]; exact hf _

/-- Multiplying by any power of `X` keeps a bound. -/
theorem CoeffBound.root_pow_mul {f : Negacyclic (ZMod q) n} {B : ℕ} (hf : CoeffBound f B)
    (m : ℕ) :
    CoeffBound (AdjoinRoot.root (X ^ n + 1 : (ZMod q)[X]) ^ m * f) B := by
  induction m with
  | zero => simpa using hf
  | succ m ih => rw [pow_succ', mul_assoc]; exact ih.root_mul

/-- Multiplying by an integer power of `X` keeps a bound. -/
theorem CoeffBound.rootZPow_mul {f : Negacyclic (ZMod q) n} {B : ℕ} (hf : CoeffBound f B)
    (k : ℤ) :
    CoeffBound (rootZPow n k * f) B := hf.root_pow_mul _

/-- A product is bounded by `n` times the product of the bounds. -/
theorem CoeffBound.mul [NeZero q] {f g : Negacyclic (ZMod q) n} {B C : ℕ} (hf : CoeffBound f B)
    (hg : CoeffBound g C) : CoeffBound (f * g) (n * (B * C)) := by
  -- `f g = ∑ f_i X^i g`, and each `X^i g` is bounded by `C`.
  conv_lhs => rw [← sum_coeffs f]
  rw [sum_mul]
  have h := coeffBound_sum univ
    (fun i : Fin n => coeffs f i • AdjoinRoot.root (X ^ n + 1 : (ZMod q)[X]) ^ (i : ℕ) * g)
    (fun _ => B * C) fun i _ => by
      rw [smul_mul_assoc]
      exact ((hg.root_pow_mul i).smul _).mono (Nat.mul_le_mul_right _ (hf i))
  simpa using h

/-- `(X^x - 1) f` is bounded by twice `f`'s bound. -/
theorem coeffBound_root_pow_sub_one_mul {f : Negacyclic (ZMod q) n} {B : ℕ} (hf : CoeffBound f B)
    (x : ℕ) : CoeffBound ((AdjoinRoot.root (X ^ n + 1 : (ZMod q)[X]) ^ x - 1) * f) (2 * B) := by
  rw [sub_mul, one_mul, two_mul]
  exact (hf.root_pow_mul x).sub hf

end Bounds

end Negacyclic

namespace RgswCiphertext

variable {n : ℕ} [NeZero n] {q : ℕ} [NeZero q] [Nontrivial (ZMod q)] {ι : Type*}

open Negacyclic

/-- The external product's noise from the row errors: at most `2 |t| n D E` for digits bounded
by `D` and row errors bounded by `E`. -/
theorem coeffBound_extProdNoise (t : Finset ι) {da db e₀ e₁ : ι → Negacyclic (ZMod q) n}
    {D E : ℕ} (hda : ∀ k ∈ t, CoeffBound (da k) D) (hdb : ∀ k ∈ t, CoeffBound (db k) D)
    (he₀ : ∀ k ∈ t, CoeffBound (e₀ k) E) (he₁ : ∀ k ∈ t, CoeffBound (e₁ k) E) :
    CoeffBound (∑ k ∈ t, (da k * e₀ k + db k * e₁ k)) (t.card * (2 * (n * (D * E)))) := by
  -- Each term is two products, each bounded by `n D E`.
  have h := coeffBound_sum t (fun k => da k * e₀ k + db k * e₁ k) (fun _ => 2 * (n * (D * E)))
    fun k hk => by
      rw [two_mul]
      exact ((hda k hk).mul (he₀ k hk)).add ((hdb k hk).mul (he₁ k hk))
  simpa using h

/-- The decomposition error's contribution `m (δb - δa s)` for `m` zero or one: at most
`Δ + n Δ S` for decomposition errors bounded by `Δ` and a secret bounded by `S`. -/
theorem coeffBound_decompNoise {m s δa δb : Negacyclic (ZMod q) n} (hm : m = 0 ∨ m = 1)
    {Δ S : ℕ} (hδa : CoeffBound δa Δ) (hδb : CoeffBound δb Δ) (hs : CoeffBound s S) :
    CoeffBound (m * (δb - δa * s)) (Δ + n * (Δ * S)) := by
  rcases hm with rfl | rfl
  · simpa using coeffBound_zero _
  · simpa using hδb.sub (hδa.mul hs)

/-- The noise of a ternary step: at most twice each external product's noise, with the
decomposition error, for keys encrypting zero or one. -/
theorem coeffBound_ternaryNoise (t : Finset ι) {s m₁ m₂ δa δb : Negacyclic (ZMod q) n}
    {e₀ e₁ e₀' e₁' da db : ι → Negacyclic (ZMod q) n} (hm₁ : m₁ = 0 ∨ m₁ = 1)
    (hm₂ : m₂ = 0 ∨ m₂ = 1) {D E Δ S : ℕ} (hda : ∀ k ∈ t, CoeffBound (da k) D)
    (hdb : ∀ k ∈ t, CoeffBound (db k) D) (he₀ : ∀ k ∈ t, CoeffBound (e₀ k) E)
    (he₁ : ∀ k ∈ t, CoeffBound (e₁ k) E) (he₀' : ∀ k ∈ t, CoeffBound (e₀' k) E)
    (he₁' : ∀ k ∈ t, CoeffBound (e₁' k) E) (hδa : CoeffBound δa Δ) (hδb : CoeffBound δb Δ)
    (hs : CoeffBound s S) (x : ℕ) :
    CoeffBound (ternaryNoise s m₁ m₂ e₀ e₁ e₀' e₁' t da db δa δb x)
      (4 * (t.card * (2 * (n * (D * E))) + (Δ + n * (Δ * S)))) := by
  -- Each half is `(X^y - 1)` times an external product's noise.
  have h₁ := (coeffBound_extProdNoise t hda hdb he₀ he₁).sub
    (coeffBound_decompNoise hm₁ hδa hδb hs)
  have h₂ := (coeffBound_extProdNoise t hda hdb he₀' he₁').sub
    (coeffBound_decompNoise hm₂ hδa hδb hs)
  have h := (coeffBound_root_pow_sub_one_mul h₁ x).add
    (coeffBound_root_pow_sub_one_mul h₂ ((2 * n - x) % (2 * n)))
  rw [ternaryNoise]
  exact h.mono (by omega)

end RgswCiphertext

namespace Negacyclic

variable {n : ℕ} [NeZero n] {q : ℕ} [Nontrivial (ZMod q)]

/-- The noise of a blind rotation, `∑_k X^(r_k) e_k`, is at most the sum of the steps' noise
bounds: the rotations keep bounds. -/
theorem coeffBound_blindRotateNoise (L : ℕ) (r : ℕ → ℤ) {e : ℕ → Negacyclic (ZMod q) n}
    {B : ℕ → ℕ} (he : ∀ k ∈ range L, CoeffBound (e k) (B k)) :
    CoeffBound (∑ k ∈ range L, rootZPow n (r k) * e k) (∑ k ∈ range L, B k) :=
  coeffBound_sum _ _ _ fun k hk => (he k hk).rootZPow_mul _

end Negacyclic

end Assay.Lattice
