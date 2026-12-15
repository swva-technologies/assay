/-
  Assay - machine-checked cryptographic reference specifications
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/hatter6822/Orbcrypt/blob/main/LICENSE
-/

module

public import Mathlib.Basic.ENNReal.Inv
public import Mathlib.Data.Nat.Log
public import Mathlib.Algebra.BigOperators.Group.List.Basic
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Security levels of parameter sets

A scheme's proved bound is a sum of terms, each a count over the size of a space: a challenge
space (`1 / C(t, w) r^w` in LESS), a soundness error (`d / 2^(κτ)` in VOLE-in-the-head), or
an assumption's advantage times a reduction's loss (`m^w / C(n, w) · ε` for SDitH's SD-to-RSD
step, read as `1 / 2^λ'` for a `λ'`-bit assumption). A parameter set meets `λ` bits when the
whole sum is at most `2^-λ`. This file states that check once, so that each scheme states its
terms per parameter set and decides the check by kernel evaluation.

`Term.Within λ t` is `t.count * 2^λ ≤ t.space`, a statement on natural numbers that
`decide +kernel` settles for the sizes of real parameter sets (with `Nat.choose` written as
`Nat.descFactorial n k / k !`, which the kernel evaluates in linear time). `Term.value_le`
turns it into `t.count / t.space ≤ 2^-λ` in `ℝ≥0∞`. `Bound.Meets λ slack` asks every term to
be within `λ + slack` bits and the number of terms to be at most `2^slack`;
`Bound.value_le_of_meets` concludes that the sum is at most `2^-λ`. `Term.bits` is the largest
`λ` a term is within, computed with `Nat.log`.

The NIST categories (`Category`) give the target: categories 1, 3 and 5 ask for the classical
cost of key search on AES-128, AES-192 and AES-256, and categories 2 and 4 for the cost of a
collision on SHA-256 and SHA-384; `Category.bits` is that classical cost in bits (128, 128, 192,
192, 256). A proved bound only meets a category when every term of the scheme's bound, the
assumption's included, is accounted for: a term left out (a forking loss, a collision term)
makes the check say nothing about it.

## Main definitions

* `Assay.Category`, `Assay.Category.bits` — the NIST categories and their classical bits.
* `Assay.SecurityLevel.Term` — a count over a space size; `Term.value`, `Term.Within`,
  `Term.bits`.
* `Assay.SecurityLevel.Bound` — a list of terms; `Bound.value`, `Bound.Meets`.

## Main results

* `Assay.SecurityLevel.Term.value_le` — a term within `λ` bits is at most `2^-λ`.
* `Assay.SecurityLevel.Term.within_bits` — every term with a nonzero count is within
  `Term.bits` bits.
* `Assay.SecurityLevel.Bound.value_le_of_meets` — a bound that meets `λ` with any slack is at
  most `2^-λ`.
* `Assay.SecurityLevel.Bound.le_of_le_terms` — a sum of quantities, each at most its term, is at
  most the bound's value.
-/

@[expose] public section

open scoped ENNReal

namespace Assay

/-- The five NIST security categories of the post-quantum standardisation calls. -/
inductive Category
  | one
  | two
  | three
  | four
  | five
  deriving DecidableEq, Repr

namespace Category

/-- The classical cost of the category's reference attack, in bits: key search on AES-128,
AES-192 and AES-256 for categories 1, 3 and 5, a collision on SHA-256 and SHA-384 for
categories 2 and 4. -/
def bits : Category → ℕ
  | one => 128
  | two => 128
  | three => 192
  | four => 192
  | five => 256

end Category

namespace SecurityLevel

/-- A term of a bound: `count` outcomes, or `count` times an assumption's advantage, over a space
of `space` elements. -/
structure Term where
  /-- The numerator: the number of bad outcomes, or the reduction's loss factor. -/
  count : ℕ
  /-- The denominator: the size of the space, or `2^λ'` for a `λ'`-bit assumption. -/
  space : ℕ
  deriving DecidableEq, Repr

namespace Term

/-- The term's value, `count / space`, in `ℝ≥0∞`. -/
noncomputable def value (t : Term) : ℝ≥0∞ := t.count / t.space

/-- The term is within `λ` bits: `count * 2^λ ≤ space`, a statement on natural numbers. -/
def Within (level : ℕ) (t : Term) : Prop := t.count * 2 ^ level ≤ t.space

instance (level : ℕ) (t : Term) : Decidable (Within level t) :=
  inferInstanceAs (Decidable (t.count * 2 ^ level ≤ t.space))

/-- **A term within `λ` bits is at most `2^-λ`.** -/
theorem value_le {level : ℕ} {t : Term} (h : Within level t) : t.value ≤ ((2 : ℝ≥0∞) ^ level)⁻¹ := by
  -- `count ≤ space / 2^level`, then divide by `space`.
  have h2 : (2 : ℝ≥0∞) ^ level ≠ 0 := pow_ne_zero _ two_ne_zero
  have h2' : (2 : ℝ≥0∞) ^ level ≠ ∞ := ENNReal.pow_ne_top ENNReal.ofNat_ne_top
  have hcast : (t.count : ℝ≥0∞) * 2 ^ level ≤ t.space := by exact_mod_cast h
  have hle : (t.count : ℝ≥0∞) ≤ ((2 : ℝ≥0∞) ^ level)⁻¹ * t.space := by
    rw [mul_comm, ← div_eq_mul_inv]
    exact (ENNReal.le_div_iff_mul_le (Or.inl h2) (Or.inl h2')).2 hcast
  exact ENNReal.div_le_of_le_mul hle

/-- Within more bits is within fewer. -/
theorem Within.mono {level μ : ℕ} {t : Term} (h : Within μ t) (hle : level ≤ μ) : Within level t :=
  le_trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right two_pos hle)) h

/-- The largest number of bits the term is within, for a nonzero count:
`⌊log₂ (space / count)⌋`. -/
def bits (t : Term) : ℕ := Nat.log 2 (t.space / t.count)

/-- **A term is within its bits.** -/
theorem within_bits {t : Term} (hc : t.count ≠ 0) (hs : t.count ≤ t.space) :
    Within t.bits t := by
  -- `2^⌊log₂ n⌋ ≤ n` for `n = space / count ≥ 1`, and `(space / count) * count ≤ space`.
  have hq : t.space / t.count ≠ 0 :=
    (Nat.div_pos hs (Nat.pos_of_ne_zero hc)).ne'
  calc t.count * 2 ^ t.bits ≤ t.count * (t.space / t.count) :=
        Nat.mul_le_mul_left _ (Nat.pow_log_le_self 2 hq)
    _ ≤ t.space := Nat.mul_div_le t.space t.count

end Term

/-- A bound: the sum of its terms. -/
abbrev Bound := List Term

namespace Bound

/-- The bound's value, the sum of its terms' values. -/
noncomputable def value (b : Bound) : ℝ≥0∞ := (b.map Term.value).sum

/-- **The bound meets `λ` bits with slack `s`**: at most `2^s` terms, each within `λ + s`
bits. -/
def Meets (level s : ℕ) (b : Bound) : Prop := b.length ≤ 2 ^ s ∧ ∀ t ∈ b, Term.Within (level + s) t

instance (level s : ℕ) (b : Bound) : Decidable (Meets level s b) :=
  inferInstanceAs (Decidable (_ ∧ _))

/-- Each term within `μ` bits gives a sum of at most `length * 2^-μ`. -/
theorem value_le_length_mul {μ : ℕ} {b : Bound} (h : ∀ t ∈ b, Term.Within μ t) :
    b.value ≤ b.length * ((2 : ℝ≥0∞) ^ μ)⁻¹ := by
  -- Term by term, by induction on the list.
  induction b with
  | nil => simp [value]
  | cons t b ih =>
      simp only [value, List.map_cons, List.sum_cons, List.length_cons, Nat.cast_succ,
        add_mul, one_mul] at ih ⊢
      rw [add_comm (_ * _)]
      exact add_le_add (Term.value_le (h t (List.mem_cons_self ..)))
        (ih fun t' ht' => h t' (List.mem_cons_of_mem _ ht'))

/-- **A bound that meets `λ` bits is at most `2^-λ`**, whatever the slack. -/
theorem value_le_of_meets {level s : ℕ} {b : Bound} (h : Meets level s b) :
    b.value ≤ ((2 : ℝ≥0∞) ^ level)⁻¹ := by
  -- `length * 2^-(level + s) ≤ 2^s * 2^-(level + s) = 2^-level`.
  refine (value_le_length_mul h.2).trans ?_
  have hs : ((2 : ℝ≥0∞) ^ s) ≠ 0 := pow_ne_zero _ two_ne_zero
  have hs' : ((2 : ℝ≥0∞) ^ s) ≠ ∞ := ENNReal.pow_ne_top ENNReal.ofNat_ne_top
  calc (b.length : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ (level + s))⁻¹
      ≤ (2 : ℝ≥0∞) ^ s * ((2 : ℝ≥0∞) ^ (level + s))⁻¹ := by
        gcongr
        exact_mod_cast h.1
    _ = ((2 : ℝ≥0∞) ^ level)⁻¹ := by
        rw [pow_add, ENNReal.mul_inv (Or.inl (pow_ne_zero _ two_ne_zero))
          (Or.inl (ENNReal.pow_ne_top ENNReal.ofNat_ne_top)), mul_comm (_ ^ level)⁻¹, ← mul_assoc,
          ENNReal.mul_inv_cancel hs hs', one_mul]

/-- **Quantities bounded term by term sum to at most the bound.** If `ε i ≤ value (b[i])` for
every index, then `Σ ε i ≤ value b`: the bridge from a scheme's proved bound, written as a sum,
to its terms. -/
theorem le_of_le_terms {b : Bound} (ε : Fin b.length → ℝ≥0∞)
    (h : ∀ i, ε i ≤ (b.get i).value) : ∑ i, ε i ≤ b.value := by
  -- The bound's value is the sum of its terms over their indices.
  have hsum : b.value = ∑ i : Fin b.length, (b.get i).value := by
    rw [value, ← List.sum_ofFn, List.ofFn_comp', List.ofFn_get]
  rw [hsum]
  exact Finset.sum_le_sum fun i _ => h i

end Bound

end SecurityLevel

end Assay
