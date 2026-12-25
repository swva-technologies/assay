/-
  Assay - machine-checked cryptographic reference specifications
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/hatter6822/Orbcrypt/blob/main/LICENSE
-/

module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.RingTheory.Coprime.Lemmas
public import Mathlib.Data.Nat.GCD.BigOperators
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Residue number systems

BGV, BFV and CKKS libraries store an integer modulo `Q = q₀ ⋯ q_{k-1}`, for pairwise coprime
word-sized `qᵢ`, as its residues `xᵢ = x mod qᵢ` (the RNS or double-CRT representation), and
never form `x` itself. This file proves the three RNS algorithms those libraries share.

*Reconstruction.* With `q̂ᵢ = Q / qᵢ` and `q̂ᵢ⁻¹` its inverse modulo `qᵢ`, the sum
`S = ∑ᵢ [xᵢ q̂ᵢ⁻¹]_{qᵢ} q̂ᵢ` is congruent to `x` modulo every `qᵢ`, hence modulo `Q`
(`fastBConv_modEq`, `reconstruct_residues`).

*Fast basis extension.* Libraries reduce `S` modulo the moduli `pⱼ` of another basis without
reducing it modulo `Q` first (FastBConv, Bajard–Eynard–Hasan–Zucca; Halevi–Polyakov–Shoup).
Each term lies in `[0, Q)`, so `S = [x]_Q + u Q` for an overshoot `0 ≤ u < k`
(`fastBConv_residues`): the extended residues are those of `[x]_Q + u Q`, the same `u` for every
`pⱼ` (`extend_residues`).

*Rescaling.* Dividing by the last modulus `q_k` works residue by residue:
`(xᵢ - x_k) q_k⁻¹ mod qᵢ` is `⌊x / q_k⌋ mod qᵢ` (`rescale_residues`). Rounding instead of
flooring is the same operation on `x + ⌊q_k / 2⌋`.

## Main definitions

* `Assay.Lattice.Rns.modulus`, `qHat`, `qHatInv` — `Q`, `Q / qᵢ` and its inverse modulo `qᵢ`.
* `Assay.Lattice.Rns.residues` — the RNS representation of an integer.
* `Assay.Lattice.Rns.fastBConv`, `reconstruct`, `extend` — the CRT sum, exact reconstruction,
  fast basis extension.
* `Assay.Lattice.Rns.rescale` — division by the last modulus.

## Main results

* `Assay.Lattice.Rns.reconstruct_residues` — reconstruction recovers `x mod Q`.
* `Assay.Lattice.Rns.fastBConv_residues` — the CRT sum is `[x]_Q + u Q` with `u < k`.
* `Assay.Lattice.Rns.extend_residues` — fast basis extension gives the residues of `[x]_Q + u Q`.
* `Assay.Lattice.Rns.rescale_residues` — rescaling gives the residues of `⌊x / q_k⌋`.
-/

@[expose] public section

namespace Assay.Lattice.Rns

open Function

variable {k : ℕ}

/-- The product `Q` of the moduli. -/
def modulus (q : Fin k → ℕ) : ℕ := ∏ i, q i

/-- `q̂ᵢ = Q / qᵢ`: the product of the other moduli. -/
def qHat (q : Fin k → ℕ) (i : Fin k) : ℕ := ∏ j ∈ Finset.univ.erase i, q j

/-- The inverse of `q̂ᵢ` modulo `qᵢ`, as a natural number below `qᵢ`. -/
def qHatInv (q : Fin k → ℕ) (i : Fin k) : ℕ := ((qHat q i : ZMod (q i))⁻¹).val

/-- The residues `xᵢ = x mod qᵢ`. -/
def residues (q : Fin k → ℕ) (x : ℤ) : Fin k → ℤ := fun i => x % q i

/-- The term `[xᵢ q̂ᵢ⁻¹]_{qᵢ}` of the CRT sum. -/
def crtTerm (q : Fin k → ℕ) (x : Fin k → ℤ) (i : Fin k) : ℤ := x i * qHatInv q i % q i

/-- The CRT sum `∑ᵢ [xᵢ q̂ᵢ⁻¹]_{qᵢ} q̂ᵢ`, not reduced modulo `Q`. -/
def fastBConv (q : Fin k → ℕ) (x : Fin k → ℤ) : ℤ := ∑ i, crtTerm q x i * qHat q i

/-- Exact reconstruction: the CRT sum modulo `Q`. -/
def reconstruct (q : Fin k → ℕ) (x : Fin k → ℤ) : ℤ := fastBConv q x % modulus q

/-- Fast basis extension to the moduli `p`: the CRT sum modulo each `pⱼ`. -/
def extend {m : ℕ} (q : Fin k → ℕ) (p : Fin m → ℕ) (x : Fin k → ℤ) : Fin m → ℤ :=
  fun j => fastBConv q x % p j

/-- `q̂ᵢ qᵢ = Q`. -/
theorem qHat_mul (q : Fin k → ℕ) (i : Fin k) : qHat q i * q i = modulus q :=
  Finset.prod_erase_mul _ _ (Finset.mem_univ i)

/-- `qᵢ` divides `q̂ⱼ` for `j ≠ i`. -/
theorem dvd_qHat (q : Fin k → ℕ) {i j : Fin k} (h : j ≠ i) : q i ∣ qHat q j :=
  Finset.dvd_prod_of_mem _ (Finset.mem_erase.2 ⟨fun e => h e.symm, Finset.mem_univ i⟩)

/-- For pairwise coprime moduli, `q̂ᵢ` is coprime to `qᵢ`. -/
theorem coprime_qHat {q : Fin k → ℕ} (hcop : Pairwise (Nat.Coprime on q)) (i : Fin k) :
    Nat.Coprime (qHat q i) (q i) :=
  Nat.Coprime.prod_left fun _ hj => hcop (Finset.ne_of_mem_erase hj)

/-- `q̂ᵢ q̂ᵢ⁻¹ = 1` modulo `qᵢ`. -/
theorem qHat_mul_qHatInv {q : Fin k → ℕ} (hq : ∀ i, 0 < q i)
    (hcop : Pairwise (Nat.Coprime on q)) (i : Fin k) :
    ((qHat q i : ℤ) : ZMod (q i)) * ((qHatInv q i : ℤ) : ZMod (q i)) = 1 := by
  have : NeZero (q i) := ⟨(hq i).ne'⟩
  simp only [Int.cast_natCast, qHatInv, ZMod.natCast_zmod_val]
  exact ZMod.coe_mul_inv_eq_one _ (coprime_qHat hcop i)

/-- The CRT sum of the residues of `x` is congruent to `x` modulo every `qᵢ`. -/
theorem fastBConv_modEq {q : Fin k → ℕ} (hq : ∀ i, 0 < q i)
    (hcop : Pairwise (Nat.Coprime on q)) (x : ℤ) (i : Fin k) :
    fastBConv q (residues q x) ≡ x [ZMOD q i] := by
  -- Modulo `qᵢ` every term but the `i`-th vanishes (`qᵢ ∣ q̂ⱼ`), and the `i`-th is
  -- `x q̂ᵢ⁻¹ q̂ᵢ = x`.
  rw [← ZMod.intCast_eq_intCast_iff]
  have hzero : ∀ j ∈ Finset.univ, j ≠ i →
      ((crtTerm q (residues q x) j * qHat q j : ℤ) : ZMod (q i)) = 0 := by
    intro j _ hj
    rw [Int.cast_mul, (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).2 (Int.natCast_dvd_natCast.2
      (dvd_qHat q hj)), mul_zero]
  simp only [fastBConv, Int.cast_sum]
  rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ i) hzero]
  simp only [crtTerm, residues, Int.cast_mul, ZMod.intCast_mod]
  calc (x : ZMod (q i)) * ((qHatInv q i : ℤ) : ZMod (q i)) * ((qHat q i : ℤ) : ZMod (q i))
      = x * (((qHat q i : ℤ) : ZMod (q i)) * ((qHatInv q i : ℤ) : ZMod (q i))) := by ring
    _ = x := by rw [qHat_mul_qHatInv hq hcop, mul_one]

/-- The CRT sum of the residues of `x` is congruent to `x` modulo `Q`. -/
theorem fastBConv_modEq_modulus {q : Fin k → ℕ} (hq : ∀ i, 0 < q i)
    (hcop : Pairwise (Nat.Coprime on q)) (x : ℤ) :
    fastBConv q (residues q x) ≡ x [ZMOD modulus q] := by
  -- Every `qᵢ` divides the difference, and the `qᵢ` are pairwise coprime.
  refine (Int.modEq_iff_dvd.2 ?_).symm
  have h : ∏ i : Fin k, (q i : ℤ) ∣ fastBConv q (residues q x) - x :=
    Finset.prod_dvd_of_coprime
      (fun i _ j _ hij => Nat.isCoprime_iff_coprime.2 (hcop hij))
      fun i _ => Int.ModEq.dvd (fastBConv_modEq hq hcop x i).symm
  simpa [modulus] using h

/-- Reconstruction recovers `x mod Q` from the residues of `x`. -/
theorem reconstruct_residues {q : Fin k → ℕ} (hq : ∀ i, 0 < q i)
    (hcop : Pairwise (Nat.Coprime on q)) (x : ℤ) :
    reconstruct q (residues q x) = x % modulus q :=
  fastBConv_modEq_modulus hq hcop x

/-- Each term of the CRT sum lies in `[0, Q)`. -/
theorem crtTerm_mul_qHat_mem {q : Fin k → ℕ} (hq : ∀ i, 0 < q i) (x : Fin k → ℤ)
    (i : Fin k) :
    0 ≤ crtTerm q x i * qHat q i ∧ crtTerm q x i * qHat q i < modulus q := by
  have hqi : (0 : ℤ) < q i := by exact_mod_cast hq i
  have h0 : 0 ≤ crtTerm q x i := Int.emod_nonneg _ hqi.ne'
  have h1 : crtTerm q x i < q i := Int.emod_lt_of_pos _ hqi
  have hQ : (modulus q : ℤ) = q i * qHat q i := by
    rw [← qHat_mul q i]; push_cast; ring
  refine ⟨mul_nonneg h0 (Int.natCast_nonneg _), ?_⟩
  have hhat : (0 : ℤ) < qHat q i := by
    have : 0 < qHat q i * q i := by rw [qHat_mul]; exact Finset.prod_pos fun j _ => hq j
    exact_mod_cast Nat.pos_of_mul_pos_right this
  rw [hQ]
  exact mul_lt_mul_of_pos_right h1 hhat

/-- Fast basis extension's overshoot: the CRT sum of the residues of `x` is `[x]_Q + u Q` for
some `u < k`. -/
theorem fastBConv_residues {q : Fin k → ℕ} (hq : ∀ i, 0 < q i)
    (hcop : Pairwise (Nat.Coprime on q)) (hk : 0 < k) (x : ℤ) :
    ∃ u : ℕ, u < k ∧ fastBConv q (residues q x) = x % modulus q + u * modulus q := by
  -- `S ≡ [x]_Q (mod Q)`; `0 ≤ S` and `[x]_Q < Q` give `u ≥ 0`, and `S < k Q` gives `u < k`.
  set S := fastBConv q (residues q x)
  set Q := (modulus q : ℤ)
  have hQ : 0 < Q := by
    simp only [Q, modulus]; exact_mod_cast Finset.prod_pos fun j _ => hq j
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun i _ => (crtTerm_mul_qHat_mem hq _ i).1
  have hSlt : S < k * Q := by
    have : S < ∑ _i : Fin k, Q := by
      have : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
      exact Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty
        fun i _ => (crtTerm_mul_qHat_mem hq _ i).2
    simpa using this
  have hdvd : Q ∣ S - x % Q :=
    Int.ModEq.dvd ((Int.mod_modEq x Q).trans (fastBConv_modEq_modulus hq hcop x).symm)
  obtain ⟨u, hu⟩ := hdvd
  have hr0 : 0 ≤ x % Q := Int.emod_nonneg _ hQ.ne'
  have hr1 : x % Q < Q := Int.emod_lt_of_pos _ hQ
  have hu0 : 0 ≤ u := by
    by_contra h
    have : Q * u ≤ Q * (-1) := mul_le_mul_of_nonneg_left (by omega) hQ.le
    nlinarith
  have huk : u < k := by
    by_contra h
    have : Q * (k : ℤ) ≤ Q * u := mul_le_mul_of_nonneg_left (by omega) hQ.le
    nlinarith
  refine ⟨u.toNat, by omega, ?_⟩
  rw [Int.toNat_of_nonneg hu0]
  linarith

/-- Fast basis extension gives the residues of `[x]_Q + u Q` in the new basis, for one
overshoot `u < k` shared by every new modulus. -/
theorem extend_residues {m : ℕ} {q : Fin k → ℕ} (hq : ∀ i, 0 < q i)
    (hcop : Pairwise (Nat.Coprime on q)) (hk : 0 < k) (p : Fin m → ℕ) (x : ℤ) :
    ∃ u : ℕ, u < k ∧ ∀ j, extend q p (residues q x) j = (x % modulus q + u * modulus q) % p j := by
  obtain ⟨u, hu, h⟩ := fastBConv_residues hq hcop hk x
  exact ⟨u, hu, fun j => by simp only [extend, h]⟩

/-- The inverse of the last modulus modulo `qᵢ`, as a natural number below `qᵢ`. -/
def lastInv (q : Fin (k + 1) → ℕ) (i : Fin k) : ℕ :=
  ((q (Fin.last k) : ZMod (q i.castSucc))⁻¹).val

/-- Rescaling by the last modulus: `(xᵢ - x_k) q_k⁻¹ mod qᵢ` for `i < k`. -/
def rescale (q : Fin (k + 1) → ℕ) (x : Fin (k + 1) → ℤ) (i : Fin k) : ℤ :=
  (x i.castSucc - x (Fin.last k)) * lastInv q i % q i.castSucc

/-- Rescaling the residues of `x` gives the residues of `⌊x / q_k⌋` modulo the other moduli. -/
theorem rescale_residues {q : Fin (k + 1) → ℕ} (hq : ∀ i, 0 < q i)
    (hcop : Pairwise (Nat.Coprime on q)) (x : ℤ) (i : Fin k) :
    rescale q (residues q x) i = x / q (Fin.last k) % q i.castSucc := by
  -- `xᵢ - x_k ≡ x - [x]_{q_k} = q_k ⌊x / q_k⌋ (mod qᵢ)`, and `q_k q_k⁻¹ ≡ 1`.
  set n := q i.castSucc
  set L := q (Fin.last k)
  have : NeZero n := ⟨(hq _).ne'⟩
  have hinv : ((L : ℤ) : ZMod n) * ((lastInv q i : ℤ) : ZMod n) = 1 := by
    simp only [Int.cast_natCast, lastInv, ZMod.natCast_zmod_val]
    exact ZMod.coe_mul_inv_eq_one _ (hcop (Fin.castSucc_lt_last i).ne')
  simp only [rescale, residues]
  rw [← ZMod.intCast_eq_intCast_iff', Int.cast_mul, Int.cast_sub, ZMod.intCast_mod,
    Int.emod_def x L, Int.cast_sub, Int.cast_mul]
  calc ((x : ZMod n) - (x - (L : ℤ) * ((x / L : ℤ) : ZMod n))) * ((lastInv q i : ℤ) : ZMod n)
      = ((L : ℤ) : ZMod n) * ((lastInv q i : ℤ) : ZMod n) * ((x / L : ℤ) : ZMod n) := by ring
    _ = ((x / L : ℤ) : ZMod n) := by rw [hinv, one_mul]

/-- The negated inverse `-t⁻¹` of the plaintext modulus modulo the last modulus, as a natural
number below it. -/
def negTInv (q : Fin (k + 1) → ℕ) (t : ℕ) : ℕ := ((-(t : ZMod (q (Fin.last k))))⁻¹).val

/-- The correction of BGV's modulus reduction: `δ = [x_k · (-t⁻¹)]_{q_k}`, which makes
`x + t δ` divisible by `q_k` without changing it modulo `t`. -/
def modReduceCorrection (q : Fin (k + 1) → ℕ) (t : ℕ) (x : Fin (k + 1) → ℤ) : ℤ :=
  x (Fin.last k) * negTInv q t % q (Fin.last k)

/-- BGV's modulus reduction by the last modulus: `(xᵢ + t δ) q_k⁻¹ mod qᵢ` for `i < k`. -/
def modReduce (q : Fin (k + 1) → ℕ) (t : ℕ) (x : Fin (k + 1) → ℤ) (i : Fin k) : ℤ :=
  (x i.castSucc + t * modReduceCorrection q t x) * lastInv q i % q i.castSucc

/-- The corrected value `x + t δ` is divisible by the last modulus. -/
theorem dvd_add_mul_modReduceCorrection {q : Fin (k + 1) → ℕ} (hq : ∀ i, 0 < q i) {t : ℕ}
    (ht : Nat.Coprime t (q (Fin.last k))) (x : ℤ) :
    (q (Fin.last k) : ℤ) ∣ x + t * modReduceCorrection q t (residues q x) := by
  -- Modulo `q_k`: `x + t · x · (-t)⁻¹ = x - x = 0`.
  set L := q (Fin.last k)
  have : NeZero L := ⟨(hq _).ne'⟩
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  have hunit : IsUnit (-(t : ZMod L)) :=
    (ZMod.unitOfCoprime t ht).isUnit.neg
  have hinv : (t : ZMod L) * (-(t : ZMod L))⁻¹ = -1 := by
    have h := ZMod.mul_inv_of_unit _ hunit
    linear_combination -h
  simp only [modReduceCorrection, residues, negTInv, Int.cast_add, Int.cast_mul,
    ZMod.intCast_mod, Int.cast_natCast, ZMod.natCast_zmod_val]
  linear_combination (x : ZMod L) * hinv

/-- BGV's modulus reduction of the residues of `x` gives the residues of `(x + t δ) / q_k`, an
exact quotient (`dvd_add_mul_modReduceCorrection`) congruent to `q_k⁻¹ x` modulo `t`. -/
theorem modReduce_residues {q : Fin (k + 1) → ℕ} (hq : ∀ i, 0 < q i)
    (hcop : Pairwise (Nat.Coprime on q)) {t : ℕ} (ht : Nat.Coprime t (q (Fin.last k)))
    (x : ℤ) (i : Fin k) :
    modReduce q t (residues q x) i =
      (x + t * modReduceCorrection q t (residues q x)) / q (Fin.last k) % q i.castSucc := by
  -- `y = x + t δ = q_k (y / q_k)`, so modulo `qᵢ`, `(xᵢ + t δ) q_k⁻¹ = (y / q_k) q_k q_k⁻¹`.
  set n := q i.castSucc
  set L := q (Fin.last k)
  set y := x + t * modReduceCorrection q t (residues q x)
  have : NeZero n := ⟨(hq _).ne'⟩
  have hinv : ((L : ℤ) : ZMod n) * ((lastInv q i : ℤ) : ZMod n) = 1 := by
    simp only [Int.cast_natCast, lastInv, ZMod.natCast_zmod_val]
    exact ZMod.coe_mul_inv_eq_one _ (hcop (Fin.castSucc_lt_last i).ne')
  have hy : y = L * (y / L) :=
    (Int.mul_ediv_cancel' (dvd_add_mul_modReduceCorrection hq ht x)).symm
  have hcast : ((x % n : ℤ) : ZMod n) + ((t * modReduceCorrection q t (residues q x) : ℤ) :
      ZMod n) = ((L : ℤ) : ZMod n) * ((y / L : ℤ) : ZMod n) := by
    rw [ZMod.intCast_mod, ← Int.cast_add, ← Int.cast_mul, ← hy]
  simp only [modReduce, residues] at hcast ⊢
  rw [← ZMod.intCast_eq_intCast_iff', Int.cast_mul, Int.cast_add, hcast]
  calc ((L : ℤ) : ZMod n) * ((y / L : ℤ) : ZMod n) * ((lastInv q i : ℤ) : ZMod n)
      = ((L : ℤ) : ZMod n) * ((lastInv q i : ℤ) : ZMod n) * ((y / L : ℤ) : ZMod n) := by ring
    _ = ((y / L : ℤ) : ZMod n) := by rw [hinv, one_mul]

/-- The corrected value is `x` modulo `t`: BGV's modulus reduction keeps the message, scaled by
`q_k⁻¹` modulo `t`. -/
theorem add_mul_modReduceCorrection_modEq (q : Fin (k + 1) → ℕ) (t : ℕ) (x : ℤ) :
    x + t * modReduceCorrection q t (residues q x) ≡ x [ZMOD t] :=
  (Int.modEq_iff_dvd.2 ⟨-modReduceCorrection q t (residues q x), by ring⟩)

/-- The exact quotient of BGV's modulus reduction is `q_k⁻¹ x` modulo `t`: multiplied by the last
modulus, it is congruent to `x`. -/
theorem mul_modReduceQuotient_modEq {q : Fin (k + 1) → ℕ} (hq : ∀ i, 0 < q i) {t : ℕ}
    (ht : Nat.Coprime t (q (Fin.last k))) (x : ℤ) :
    (q (Fin.last k) : ℤ) * ((x + t * modReduceCorrection q t (residues q x)) /
      q (Fin.last k)) ≡ x [ZMOD t] := by
  -- The quotient is exact, so `q_k` times it is the numerator `x + t δ`.
  rw [Int.mul_ediv_cancel' (dvd_add_mul_modReduceCorrection hq ht x)]
  exact add_mul_modReduceCorrection_modEq q t x

end Assay.Lattice.Rns
