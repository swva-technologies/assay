/-
  Assay - machine-checked cryptographic reference specifications
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/hatter6822/Orbcrypt/blob/main/LICENSE
-/

module

public import Mathlib.Data.Fintype.Prod
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Data.Fintype.BigOperators

/-!
# Counting accepting transcripts round by round

The soundness of a public-coin protocol with uniform challenges is a count: of all challenge
tuples, few make the verifier accept a false statement. The count goes round by round. After
a challenge `a`, either `a` is bad (few challenges are), or the next rounds are left with a
false statement, and few later challenges let it through. This file states that step for a
product of two finite challenge spaces.

## Main results

* `Assay.Vole.card_filter_prod_eq_sum` — the pairs that satisfy a predicate, counted by their
  first coordinate.
* `Assay.Vole.card_filter_prod_le` — if every `a` leaves at most `k` values of `b`, at most
  `|α| k` pairs.
* `Assay.Vole.card_filter_prod_le_right` — the same, counted by the second coordinate.
* `Assay.Vole.card_filter_prod_le_add` — if every `a` outside a bad set leaves at most `k`
  values of `b`, at most `|bad| |β| + |α| k` pairs: as probabilities,
  `Pr[bad] + k / |β|`.
-/

@[expose] public section

namespace Assay.Vole

open Finset

variable {α β : Type*} [Fintype α] [Fintype β]

/-- The pairs `(a, b)` with `P (a, b)`, counted by their first coordinate. -/
theorem card_filter_prod_eq_sum (P : α × β → Prop) [DecidablePred P] :
    (Finset.univ.filter P).card =
      ∑ a, (Finset.univ.filter fun b => P (a, b)).card := by
  -- Count with indicator sums and split the sum over the product.
  simp only [Finset.card_filter, Fintype.sum_prod_type]

/-- **One round.** If every first challenge `a` leaves at most `k` second challenges `b` with
`P (a, b)`, at most `|α| k` pairs satisfy `P`. -/
theorem card_filter_prod_le (P : α × β → Prop) [DecidablePred P] {k : ℕ}
    (h : ∀ a, (Finset.univ.filter fun b => P (a, b)).card ≤ k) :
    (Finset.univ.filter P).card ≤ Fintype.card α * k := by
  -- Sum the bound over `a`.
  rw [card_filter_prod_eq_sum]
  calc _ ≤ ∑ _a : α, k := Finset.sum_le_sum fun a _ => h a
    _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Nat.cast_id]

/-- **One round, counted by the second challenge.** If every `b` leaves at most `k` values of
`a` with `P (a, b)`, at most `k |β|` pairs satisfy `P`. -/
theorem card_filter_prod_le_right (P : α × β → Prop) [DecidablePred P] {k : ℕ}
    (h : ∀ b, (Finset.univ.filter fun a => P (a, b)).card ≤ k) :
    (Finset.univ.filter P).card ≤ k * Fintype.card β := by
  -- Swap the coordinates and count by `b`.
  have hswap : (Finset.univ.filter P).card =
      (Finset.univ.filter fun y : β × α => P y.swap).card := by
    refine Finset.card_bij (fun x _ => x.swap) (by simp) (by simp) ?_
    intro y hy
    exact ⟨y.swap, by simpa using hy, by simp⟩
  rw [hswap, Nat.mul_comm]
  exact card_filter_prod_le (fun y : β × α => P y.swap) h

/-- **One round with a bad first challenge.** If every first challenge `a` outside a set `A`
leaves at most `k` second challenges `b` with `P (a, b)`, at most `|A| |β| + |α| k` pairs satisfy
`P`: for uniform challenges, `Pr[P] ≤ Pr[A] + k / |β|`. -/
theorem card_filter_prod_le_add (P : α × β → Prop) [DecidablePred P] (A : α → Prop)
    [DecidablePred A] {k : ℕ} (h : ∀ a, ¬ A a → (Finset.univ.filter fun b => P (a, b)).card ≤ k) :
    (Finset.univ.filter P).card ≤
      (Finset.univ.filter A).card * Fintype.card β + Fintype.card α * k := by
  -- Bound the count of each `a` by `|β|` on `A` and by `k` off it.
  rw [card_filter_prod_eq_sum]
  calc _ ≤ ∑ a : α, ((if A a then Fintype.card β else 0) + k) := by
        refine Finset.sum_le_sum fun a _ => ?_
        by_cases ha : A a
        · simp only [ha, ↓reduceIte]
          exact (Finset.card_le_univ _).trans (Nat.le_add_right _ _)
        · simp only [ha, ↓reduceIte, zero_add]
          exact h a ha
    _ = _ := by
        rw [Finset.sum_add_distrib, ← Finset.sum_filter, Finset.sum_const, Finset.sum_const,
          Finset.card_univ, nsmul_eq_mul, nsmul_eq_mul, Nat.cast_id, Nat.cast_id]

end Assay.Vole
