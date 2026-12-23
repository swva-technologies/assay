/-
  Assay - machine-checked cryptographic reference specifications
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/hatter6822/Orbcrypt/blob/main/LICENSE
-/

module
public import Assay.Lattice.Lwe
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Push

/-!
# Modulus switching and key switching of LWE ciphertexts

FHEW-style bootstrapping ends by moving an LWE ciphertext to a small modulus and to the short
secret: from modulus `Q` to `q` by rounding every coordinate, and from the secret `z` to `s`
by a key-switching key. Both change the phase by a controlled amount.

*Modulus switching.* A coordinate `x` modulo `Q` becomes any `y` modulo `q` with an integer
lift `k` of `y` satisfying `|Q k - q x| ≤ Q/2` (`IsRounding`): the nearest-integer rounding of
`x q / Q` (`roundTo`), and also the other neighbour at an exact tie, as libraries choose to
balance the rounding error. With the secret's integer coordinates `s`, a phase `φ` modulo `Q`
becomes a phase `r` modulo `q` with `|Q r - q φ| ≤ Q (1 + ‖s‖₁) / 2`
(`phaseOf_of_isRounding`): the scaled phase plus at most half a step per rounded coordinate.

*Key switching.* Write each mask coordinate `a i < q ≤ B^d` in base `B` with `d` digits.
A key-switching key holds, for each coordinate `i`, digit position `k` and digit value `j`, an
LWE ciphertext under `s` whose phase is `j B^k z i` plus an error. Subtracting the rows the
digits select from `(0, b)` gives a ciphertext under `s` whose phase is the input's phase under
`z` minus the sum of the selected errors (`phaseOf_keySwitch`).

## Main definitions

* `Assay.Lattice.IsRounding` — `y` is `x q / Q` rounded to a neighbouring integer.
* `Assay.Lattice.roundTo` — the nearest-integer rounding, ties upwards.
* `Assay.Lattice.LweCiphertext.modSwitch` — round every coordinate.
* `Assay.Lattice.digit` — the digit at position `k` in base `B`.
* `Assay.Lattice.LweCiphertext.keySwitch` — subtract the key rows the digits select.

## Main results

* `Assay.Lattice.LweCiphertext.phaseOf_of_isRounding` — the modulus-switching phase bound.
* `Assay.Lattice.LweCiphertext.phaseOf_modSwitch` — the bound for `modSwitch`, and
  `phaseOf_modSwitch_of_ternary` for ternary secrets.
* `Assay.Lattice.sum_digit_mul_pow` — the digits recompose `x mod B^d`.
* `Assay.Lattice.LweCiphertext.phaseOf_keySwitch` — the key-switching phase equation.
-/

@[expose] public section

namespace Assay.Lattice

open Finset

/-! ## Modulus switching -/

/-- `y` modulo `q` rounds `x q / Q` to a neighbouring integer: some integer lift `k` of `y` is
within `Q / 2` of `q x` after scaling by `Q`. -/
def IsRounding (Q q : ℕ) (x : ZMod Q) (y : ZMod q) : Prop :=
  ∃ k : ℤ, (k : ZMod q) = y ∧ 2 * |(Q : ℤ) * k - q * x.val| ≤ Q

/-- The nearest integer to `x q / Q`, ties upwards, reduced modulo `q`:
`⌊(2 x q + Q) / (2 Q)⌋`. -/
def roundTo (q : ℕ) {Q : ℕ} (x : ZMod Q) : ZMod q :=
  (((2 * x.val * q + Q) / (2 * Q) : ℕ) : ZMod q)

/-- The nearest-integer rounding rounds to a neighbouring integer. -/
theorem isRounding_roundTo {Q : ℕ} [NeZero Q] (q : ℕ) (x : ZMod Q) :
    IsRounding Q q x (roundTo q x) := by
  -- With `t = 2 x q + Q`, the quotient `k = t / (2Q)` has `2Q k ≤ t < 2Q k + 2Q`.
  refine ⟨((2 * x.val * q + Q) / (2 * Q) : ℕ),
    by simp only [roundTo, Int.cast_natCast], ?_⟩
  have hQ : 0 < Q := Nat.pos_of_ne_zero (NeZero.ne Q)
  set t := 2 * x.val * q + Q with ht
  set k := t / (2 * Q) with hk
  have h1 : 2 * Q * k ≤ t := Nat.mul_div_le t (2 * Q)
  have h2 : t < 2 * Q * k + 2 * Q := by
    have := Nat.lt_mul_div_succ t (show 0 < 2 * Q by omega)
    rw [Nat.mul_succ, ← hk] at this; linarith
  have h1' : (2 * Q * k : ℤ) ≤ 2 * x.val * q + Q := by exact_mod_cast h1
  have h2' : (2 * x.val * q + Q : ℤ) < 2 * Q * k + 2 * Q := by exact_mod_cast h2
  rw [show (2 : ℤ) * |(Q : ℤ) * (k : ℕ) - q * x.val| = |2 * ((Q : ℤ) * (k : ℕ) - q * x.val)| by
    rw [abs_mul]; norm_num, abs_le]
  constructor <;> nlinarith

/-- At an exact tie, `2 (x q mod Q) = Q`, rounding down instead of up also rounds to a
neighbouring integer. -/
theorem isRounding_roundTo_sub_one {Q : ℕ} [NeZero Q] (q : ℕ) (x : ZMod Q)
    (htie : 2 * (x.val * q % Q) = Q) : IsRounding Q q x (roundTo q x - 1) := by
  -- At a tie `2 x q + Q = 2Q (x q / Q + 1)`, so `roundTo` is `x q / Q + 1` and the
  -- scaled error of `x q / Q` is exactly `-Q/2`.
  refine ⟨((x.val * q / Q : ℕ) : ℤ), ?_, ?_⟩
  · have hdiv : (2 * x.val * q + Q) / (2 * Q) = x.val * q / Q + 1 := by
      have hQ : 0 < Q := Nat.pos_of_ne_zero (NeZero.ne Q)
      have hdm := Nat.div_add_mod (x.val * q) Q
      apply Nat.div_eq_of_lt_le <;> nlinarith
    simp only [roundTo, hdiv, Int.cast_natCast, Nat.cast_add, Nat.cast_one, add_sub_cancel_right]
  · have hdm := Nat.div_add_mod (x.val * q) Q
    have h : (Q : ℤ) * ((x.val * q / Q : ℕ) : ℤ) - q * x.val = -((x.val * q % Q : ℕ) : ℤ) := by
      have : ((Q * (x.val * q / Q) + x.val * q % Q : ℕ) : ℤ) = ((x.val * q : ℕ) : ℤ) := by
        rw [hdm]
      push_cast at this ⊢; linarith
    rw [h, abs_neg, abs_of_nonneg (by positivity)]
    exact_mod_cast htie.le

namespace LweCiphertext

variable {n : ℕ}

/-- Modulus switching from `Q` to `q`: every coordinate rounded with `roundTo`. -/
def modSwitch (q : ℕ) {Q : ℕ} (c : LweCiphertext n Q) : LweCiphertext n q :=
  (fun i => roundTo q (c.1 i), roundTo q c.2)

/-- Modulus switching changes the phase by at most half a step per rounded coordinate.
If every coordinate of `c'` rounds the matching coordinate of `c` and `c` has phase `φ` under
the integer secret `s`, then `c'` has phase `r` under `s` with
`2 |Q r - q φ| ≤ Q (1 + ∑ |s i|)`. -/
theorem phaseOf_of_isRounding {Q q : ℕ} [NeZero Q] (s : Fin n → ℤ) (c : LweCiphertext n Q)
    (c' : LweCiphertext n q) (ha : ∀ i, IsRounding Q q (c.1 i) (c'.1 i))
    (hb : IsRounding Q q c.2 c'.2) (φ : ℤ) (hφ : phaseOf (fun i => (s i : ZMod Q)) c = φ) :
    ∃ r : ℤ, phaseOf (fun i => (s i : ZMod q)) c' = r ∧
      2 * |(Q : ℤ) * r - q * φ| ≤ Q * (1 + ∑ i, |s i|) := by
  -- Lift: `b - ∑ a i s i = φ + Q t` over the integers; then
  -- `Q r - q φ = (Q k_b - q b) - ∑ (Q k_i - q a_i) s_i` for `r = k_b - ∑ k_i s_i - q t`.
  choose k hk hk2 using ha
  obtain ⟨kb, hkb, hkb2⟩ := hb
  have hlift : ((((c.2.val : ℤ) - ∑ i, ((c.1 i).val : ℤ) * s i) : ℤ) : ZMod Q) = (φ : ZMod Q) := by
    rw [← hφ]; simp [phaseOf]
  obtain ⟨t, ht⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mp hlift.symm
  refine ⟨kb - ∑ i, k i * s i - q * t, ?_, ?_⟩
  · simp [phaseOf, ← hkb, ← hk]
  · have heq : (Q : ℤ) * (kb - ∑ i, k i * s i - q * t) - q * φ =
        ((Q : ℤ) * kb - q * c.2.val) - ∑ i, ((Q : ℤ) * k i - q * (c.1 i).val) * s i := by
      have hdist : ∑ i, ((Q : ℤ) * k i - q * (c.1 i).val) * s i =
          (Q : ℤ) * ∑ i, k i * s i - q * ∑ i, ((c.1 i).val : ℤ) * s i := by
        simp only [sub_mul, Finset.sum_sub_distrib, Finset.mul_sum, mul_assoc]
      rw [hdist]
      linear_combination (q : ℤ) * ht
    rw [heq]
    have hsum : |∑ i, ((Q : ℤ) * k i - q * (c.1 i).val) * s i| ≤
        ∑ i, |(Q : ℤ) * k i - q * (c.1 i).val| * |s i| := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans (le_of_eq ?_)
      simp [abs_mul]
    have hterm : 2 * ∑ i, |(Q : ℤ) * k i - q * (c.1 i).val| * |s i| ≤ Q * ∑ i, |s i| := by
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ => ?_
      have := hk2 i
      nlinarith [abs_nonneg (s i)]
    have htri := abs_sub ((Q : ℤ) * kb - q * c.2.val)
      (∑ i, ((Q : ℤ) * k i - q * (c.1 i).val) * s i)
    nlinarith

/-- `modSwitch` changes the phase by at most half a step per coordinate:
`2 |Q r - q φ| ≤ Q (1 + ∑ |s i|)`. -/
theorem phaseOf_modSwitch {Q : ℕ} [NeZero Q] (q : ℕ) (s : Fin n → ℤ) (c : LweCiphertext n Q)
    (φ : ℤ) (hφ : phaseOf (fun i => (s i : ZMod Q)) c = φ) :
    ∃ r : ℤ, phaseOf (fun i => (s i : ZMod q)) (modSwitch q c) = r ∧
      2 * |(Q : ℤ) * r - q * φ| ≤ Q * (1 + ∑ i, |s i|) :=
  phaseOf_of_isRounding s c _ (fun i => isRounding_roundTo q (c.1 i))
    (isRounding_roundTo q c.2) φ hφ

/-- For a ternary secret (`|s i| ≤ 1`), `modSwitch` changes the phase by at most `(n + 1) / 2`
steps: `2 |Q r - q φ| ≤ Q (n + 1)`. -/
theorem phaseOf_modSwitch_of_ternary {Q : ℕ} [NeZero Q] (q : ℕ) (s : Fin n → ℤ)
    (hs : ∀ i, |s i| ≤ 1) (c : LweCiphertext n Q) (φ : ℤ)
    (hφ : phaseOf (fun i => (s i : ZMod Q)) c = φ) :
    ∃ r : ℤ, phaseOf (fun i => (s i : ZMod q)) (modSwitch q c) = r ∧
      2 * |(Q : ℤ) * r - q * φ| ≤ Q * (n + 1) := by
  -- `∑ |s i| ≤ n` and the general bound.
  obtain ⟨r, hr, hb⟩ := phaseOf_modSwitch q s c φ hφ
  refine ⟨r, hr, hb.trans ?_⟩
  have hsum : ∑ i, |s i| ≤ n := by
    simpa using Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => hs i
  have hQ : (0 : ℤ) ≤ Q := by positivity
  nlinarith

end LweCiphertext

/-! ## Key switching -/

/-- The digit at position `k` of `x` in base `B`. -/
def digit (B k x : ℕ) : ℕ := x / B ^ k % B

/-- The first `d` digits of `x` in base `B` recompose `x mod B^d`. -/
theorem sum_digit_mul_pow (B d x : ℕ) :
    ∑ k : Fin d, digit B k x * B ^ (k : ℕ) = x % B ^ d := by
  induction d with
  | zero => simp [Nat.mod_one]
  | succ d ih =>
    rw [Fin.sum_univ_castSucc, Nat.mod_pow_succ]
    simp only [Fin.val_castSucc, Fin.val_last]
    rw [ih, digit]
    ring

namespace LweCiphertext

variable {n N q : ℕ}

/-- Key switching with base `B` and `d` digits: subtract from `(0, b)` the key row
`K i k j` for every coordinate `i` and digit position `k`, where `j` is the digit at `k` of
`a i`. -/
def keySwitch (B d : ℕ) (K : Fin N → Fin d → ℕ → LweCiphertext n q) (c : LweCiphertext N q) :
    LweCiphertext n q :=
  (0, c.2) - ∑ i, ∑ k, K i k (digit B k (c.1 i).val)

/-- Key switching moves the phase from `z` to `s` and subtracts the selected errors. If every
row `K i k j` with `j < B` (for a base `B > 0`) has phase `j B^k z i + err i k j` under `s`, and `q ≤ B^d`, then the
switched ciphertext's phase under `s` is the input's phase under `z` minus the errors of the
rows the digits select. -/
theorem phaseOf_keySwitch [NeZero q] {B d : ℕ} (hB : 0 < B) (hq : q ≤ B ^ d) (s : Fin n → ZMod q)
    (z : Fin N → ZMod q) (K : Fin N → Fin d → ℕ → LweCiphertext n q)
    (err : Fin N → Fin d → ℕ → ZMod q)
    (hK : ∀ i k j, j < B → phaseOf s (K i k j) = ((j * B ^ (k : ℕ) : ℕ) : ZMod q) * z i + err i k j)
    (c : LweCiphertext N q) :
    phaseOf s (keySwitch B d K c) =
      phaseOf z c - ∑ i, ∑ k, err i k (digit B k (c.1 i).val) := by
  -- Each coordinate's selected rows carry `(∑ k digit · B^k) z i = (a i) z i`.
  have hrow : ∀ i, ∑ k, phaseOf s (K i k (digit B k (c.1 i).val)) =
      c.1 i * z i + ∑ k, err i k (digit B k (c.1 i).val) := by
    intro i
    simp only [hK _ _ _ (Nat.mod_lt _ hB), digit, Finset.sum_add_distrib, ← Finset.sum_mul]
    congr 1
    have := sum_digit_mul_pow B d (c.1 i).val
    simp only [digit] at this
    rw [← Nat.cast_sum, this, Nat.mod_eq_of_lt ((ZMod.val_lt _).trans_le hq),
      ZMod.natCast_zmod_val]
  have hsum : ∀ (f : Fin N → Fin d → LweCiphertext n q),
      phaseOf s (∑ i, ∑ k, f i k) = ∑ i, ∑ k, phaseOf s (f i k) := by
    intro f
    simp only [← phaseLinear_apply, map_sum]
  rw [keySwitch, phaseOf_sub, hsum]
  simp only [hrow, Finset.sum_add_distrib]
  simp [phaseOf]
  ring

end LweCiphertext

end Assay.Lattice
