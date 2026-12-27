/-
  Assay - machine-checked cryptographic reference specifications
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/hatter6822/Orbcrypt/blob/main/LICENSE
-/

module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.ZMod.ValMinAbs
public import Mathlib.RingTheory.Coprime.Lemmas
public import Mathlib.Data.Nat.GCD.BigOperators
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Data.Rat.Floor
import Mathlib.Tactic.FieldSimp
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
`pⱼ` (`extend_residues`). Exact basis switching (Halevi–Polyakov–Shoup) subtracts the rounded
overshoot `⌊S / Q + 1/2⌋ Q` instead, which leaves a centred `x` itself (`switchBasis_residues`).

*Rescaling.* Dividing by the last modulus `q_k` works residue by residue:
`(xᵢ - x_k) q_k⁻¹ mod qᵢ` is `⌊x / q_k⌋ mod qᵢ` (`rescale_residues`). Rounding instead of
flooring is the same operation on `x + ⌊q_k / 2⌋`.

## Main definitions

* `Assay.Lattice.Rns.modulus`, `qHat`, `qHatInv` — `Q`, `Q / qᵢ` and its inverse modulo `qᵢ`.
* `Assay.Lattice.Rns.residues` — the RNS representation of an integer.
* `Assay.Lattice.Rns.fastBConv`, `reconstruct`, `extend` — the CRT sum, exact reconstruction,
  fast basis extension.
* `Assay.Lattice.Rns.roundCount`, `switchBasis` — the rounded overshoot, exact basis switching.
* `Assay.Lattice.Rns.rescale` — division by the last modulus.
* `Assay.Lattice.Rns.roundDiv`, `rescaleRound` — rounded division, and rescaling rounded as CKKS
  rounds.

## Main results

* `Assay.Lattice.Rns.reconstruct_residues` — reconstruction recovers `x mod Q`.
* `Assay.Lattice.Rns.fastBConv_residues` — the CRT sum is `[x]_Q + u Q` with `u < k`.
* `Assay.Lattice.Rns.extend_residues` — fast basis extension gives the residues of `[x]_Q + u Q`.
* `Assay.Lattice.Rns.switchBasis_residues` — exact basis switching gives the residues of a
  centred `x`.
* `Assay.Lattice.Rns.rescale_residues` — rescaling gives the residues of `⌊x / q_k⌋`.
* `Assay.Lattice.Rns.rescaleRound_residues` — rounded rescaling gives the residues of `x / q_k`
  rounded to the nearest integer (`abs_sub_mul_roundDiv_le`).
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

/-- The correction of BGV's modulus reduction: `δ = [x_k · (-t⁻¹)]_{q_k}`, centred (in
`(-q_k/2, q_k/2]`, as OpenFHE switches it to the other moduli), which makes `x + t δ` divisible by
`q_k` without changing it modulo `t`. -/
def modReduceCorrection (q : Fin (k + 1) → ℕ) (t : ℕ) (x : Fin (k + 1) → ℤ) : ℤ :=
  ZMod.valMinAbs ((x (Fin.last k) : ZMod (q (Fin.last k))) * (-(t : ZMod (q (Fin.last k))))⁻¹)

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
  simp only [modReduceCorrection, residues, Int.cast_add, Int.cast_mul, ZMod.coe_valMinAbs,
    ZMod.intCast_mod, Int.cast_natCast]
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

/-- The rounded overshoot `⌊S / Q + 1/2⌋ = ⌊(2 S + Q) / (2 Q)⌋` of the CRT sum `S`. -/
def roundCount (q : Fin k → ℕ) (x : Fin k → ℤ) : ℤ :=
  (2 * fastBConv q x + modulus q) / (2 * modulus q)

/-- Exact basis switching (Halevi, Polyakov and Shoup): the CRT sum minus its rounded overshoot
times `Q`, modulo each `pⱼ`. -/
def switchBasis {m : ℕ} (q : Fin k → ℕ) (p : Fin m → ℕ) (x : Fin k → ℤ) : Fin m → ℤ :=
  fun j => (fastBConv q x - roundCount q x * modulus q) % p j

/-- The rounded overshoot as a floor of rationals: `⌊∑ᵢ [xᵢ q̂ᵢ⁻¹]_{qᵢ} / qᵢ + 1/2⌋`, the sum
implementations compute in floating point. -/
theorem roundCount_eq_floor {q : Fin k → ℕ} (hq : ∀ i, 0 < q i) (x : Fin k → ℤ) :
    roundCount q x = ⌊∑ i, (crtTerm q x i : ℚ) / q i + 1 / 2⌋ := by
  -- `S / Q = ∑ᵢ cᵢ q̂ᵢ / Q = ∑ᵢ cᵢ / qᵢ`, and the integer quotient is the floor.
  have hQ : (0 : ℚ) < modulus q := by exact_mod_cast Finset.prod_pos fun j _ => hq j
  have h := Rat.floor_intCast_div_natCast (2 * fastBConv q x + modulus q) (2 * modulus q)
  push_cast at h
  rw [roundCount, ← h]
  congr 1
  have hterm : ∀ i, ((crtTerm q x i * qHat q i : ℤ) : ℚ) / modulus q = crtTerm q x i / q i := by
    intro i
    have hqi : (q i : ℚ) ≠ 0 := by exact_mod_cast (hq i).ne'
    have hQi : (modulus q : ℚ) = qHat q i * q i := by exact_mod_cast (qHat_mul q i).symm
    have hhat : (qHat q i : ℚ) ≠ 0 := by
      intro h; rw [h, zero_mul] at hQi; linarith
    rw [hQi]; push_cast; field_simp
  have hsum : (fastBConv q x : ℚ) / modulus q = ∑ i, (crtTerm q x i : ℚ) / q i := by
    rw [← Finset.sum_congr rfl fun i _ => hterm i]
    simp only [fastBConv, Int.cast_sum, div_eq_mul_inv, Finset.sum_mul]
  rw [← hsum]
  field_simp

/-- Exact basis switching recovers a centred integer: for `-Q ≤ 2 x < Q`, the CRT sum of the
residues of `x` minus its rounded overshoot times `Q` is `x` itself. -/
theorem fastBConv_sub_roundCount {q : Fin k → ℕ} (hq : ∀ i, 0 < q i)
    (hcop : Pairwise (Nat.Coprime on q)) {x : ℤ} (hlo : -(modulus q : ℤ) ≤ 2 * x)
    (hhi : 2 * x < modulus q) :
    fastBConv q (residues q x) - roundCount q (residues q x) * modulus q = x := by
  -- `S = x + w Q` for some `w`; then `(2 S + Q) / (2 Q) = w + (2 x + Q) / (2 Q) = w`.
  set S := fastBConv q (residues q x)
  set Q := (modulus q : ℤ)
  have hQ : 0 < Q := by
    simp only [Q, modulus]; exact_mod_cast Finset.prod_pos fun j _ => hq j
  obtain ⟨w, hw⟩ := Int.ModEq.dvd (fastBConv_modEq_modulus hq hcop x).symm
  have hS : S = x + Q * w := by linarith
  have hdiv : (2 * S + Q) / (2 * Q) = w := by
    rw [hS, show 2 * (x + Q * w) + Q = (2 * x + Q) + w * (2 * Q) by ring,
      Int.add_mul_ediv_right _ _ (by omega)]
    have : (2 * x + Q) / (2 * Q) = 0 := Int.ediv_eq_zero_of_lt (by omega) (by omega)
    omega
  simp only [roundCount]
  change S - (2 * S + Q) / (2 * Q) * Q = x
  rw [hdiv, hS]; ring

/-- Exact basis switching gives the residues of a centred `x` in the new basis. -/
theorem switchBasis_residues {m : ℕ} {q : Fin k → ℕ} (hq : ∀ i, 0 < q i)
    (hcop : Pairwise (Nat.Coprime on q)) (p : Fin m → ℕ) {x : ℤ}
    (hlo : -(modulus q : ℤ) ≤ 2 * x) (hhi : 2 * x < modulus q) :
    switchBasis q p (residues q x) = residues p x := by
  funext j
  simp only [switchBasis, fastBConv_sub_roundCount hq hcop hlo hhi, residues]

/-! ## Rounded rescaling -/

/-- Division by `L` rounded to the nearest integer, through the centred residue:
`(x - [x]_L) / L` with `[x]_L` the representative of `x` modulo `L` in `(-L/2, L/2]`. -/
def roundDiv (x : ℤ) (L : ℕ) : ℤ := (x - ((x : ZMod L).valMinAbs)) / L

/-- `L` times the rounded quotient is `x` minus its centred residue. -/
theorem mul_roundDiv (x : ℤ) (L : ℕ) : (L : ℤ) * roundDiv x L = x - ((x : ZMod L).valMinAbs) := by
  -- `x - [x]_L ≡ 0 (mod L)` since the centred residue lifts the class of `x`.
  apply Int.mul_ediv_cancel'
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, ZMod.coe_valMinAbs, sub_self]

/-- The rounded quotient is within half a step: `2 |x - L ⌊x / L⌉| ≤ L`. -/
theorem abs_sub_mul_roundDiv_le (x : ℤ) (L : ℕ) [NeZero L] :
    2 * |x - L * roundDiv x L| ≤ L := by
  -- The difference is the centred residue, of absolute value at most `L / 2`.
  rw [mul_roundDiv, sub_sub_cancel, ← Int.natCast_natAbs]
  have := ZMod.natAbs_valMinAbs_le (x : ZMod L)
  have h2 := Nat.mul_div_le L 2
  omega

/-- Rescaling rounded to the nearest integer, as CKKS rescales:
`(xᵢ - [x_k]_{q_k}) q_k⁻¹ mod qᵢ` for `i < k`, with the centred residue of the last modulus. -/
def rescaleRound (q : Fin (k + 1) → ℕ) (x : Fin (k + 1) → ℤ) (i : Fin k) : ℤ :=
  (x i.castSucc - ((x (Fin.last k) : ZMod (q (Fin.last k))).valMinAbs)) * lastInv q i %
    q i.castSucc

/-- Rounded rescaling of the residues of `x` gives the residues of `x / q_k` rounded to the
nearest integer (`roundDiv`) modulo the other moduli. -/
theorem rescaleRound_residues {q : Fin (k + 1) → ℕ} (hq : ∀ i, 0 < q i)
    (hcop : Pairwise (Nat.Coprime on q)) (x : ℤ) (i : Fin k) :
    rescaleRound q (residues q x) i = roundDiv x (q (Fin.last k)) % q i.castSucc := by
  -- `[x mod q_k]` and `[x]` have the same centred residue, and `xᵢ - [x]_{q_k}` is
  -- `q_k ⌊x / q_k⌉` modulo `qᵢ`; then `q_k q_k⁻¹ ≡ 1`.
  set n := q i.castSucc
  set L := q (Fin.last k)
  have : NeZero n := ⟨(hq _).ne'⟩
  have hinv : ((L : ℤ) : ZMod n) * ((lastInv q i : ℤ) : ZMod n) = 1 := by
    simp only [Int.cast_natCast, lastInv, ZMod.natCast_zmod_val]
    exact ZMod.coe_mul_inv_eq_one _ (hcop (Fin.castSucc_lt_last i).ne')
  simp only [rescaleRound, residues]
  rw [ZMod.intCast_mod x (q (Fin.last k))]
  rw [← ZMod.intCast_eq_intCast_iff', Int.cast_mul, Int.cast_sub, ZMod.intCast_mod]
  have hm := congrArg (fun z : ℤ => (z : ZMod n)) (mul_roundDiv x L)
  simp only [Int.cast_mul, Int.cast_sub] at hm
  rw [← hm]
  calc ((L : ℤ) : ZMod n) * ((roundDiv x L : ℤ) : ZMod n) * ((lastInv q i : ℤ) : ZMod n)
      = ((L : ℤ) : ZMod n) * ((lastInv q i : ℤ) : ZMod n) * ((roundDiv x L : ℤ) : ZMod n) := by
        ring
    _ = ((roundDiv x L : ℤ) : ZMod n) := by rw [hinv, one_mul]

end Assay.Lattice.Rns
