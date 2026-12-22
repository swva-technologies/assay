/-
  Assay - machine-checked cryptographic reference specifications
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/hatter6822/Orbcrypt/blob/main/LICENSE
-/

module

public import Assay.BinaryField.Algebra

/-!
# Horner's rule in several lanes

Executable polynomial evaluation in a binary field at several points at once, as universal hashes
compute it: lane `j` keeps `y_j` and each step replaces it with `y_j · s_j + x_i`.
`hornerFold_spec` says what the loop computes: the polynomial with coefficients `x_0, …, x_k`,
leading first, at the lane's point.

## Main results

* `Assay.BinaryField.size_hornerFold` — the loop keeps one entry per lane.
* `Assay.BinaryField.hornerFold_spec` — lane `j` holds `Σ_{i ≤ k} x_i s_j^(k-i)`.
-/

@[expose] public section

namespace Assay

namespace BinaryField

open Finset

/-- One Horner step in lanes `0, …, n - 1`: `y_j ↦ y_j · s_j + x_i`. -/
def hornerStep (F : BinaryField) (n : Nat) (s xs : Array Nat) (y : Array Nat) (i : Nat) :
    Array Nat :=
  (Array.range n).map fun j => F.mul y[j]! s[j]! ^^^ xs[i]!

/-- The Horner loop over the inputs `1, …, k` in `n` lanes, from `x_0` in every lane. -/
def hornerFold (F : BinaryField) (n : Nat) (s xs : Array Nat) (k : Nat) : Array Nat :=
  (List.range' 1 k).foldl (hornerStep F n s xs) (Array.replicate n xs[0]!)

/-- The Horner loop keeps one entry per lane. -/
theorem size_hornerFold (F : BinaryField) (n : Nat) (s xs : Array Nat) (k : Nat) :
    (hornerFold F n s xs k).size = n := by
  -- Every step maps over `range n`.
  induction k with
  | zero => simp [hornerFold]
  | succ k _ =>
    rw [hornerFold, List.range'_concat, List.foldl_append, List.foldl_cons, List.foldl_nil]
    simp [hornerStep]

/-- **Horner's rule**: lane `j` of the loop over `x_0, …, x_k` holds the polynomial with these
coefficients, leading first, at `s_j`. -/
theorem hornerFold_spec (F : BinaryField) (hF : F.WellFormed) (n : Nat) (s xs : Array Nat)
    (k : Nat) {j : Nat} (hj : j < n) :
    F.elem (hornerFold F n s xs k)[j]! =
      ∑ i ∈ range (k + 1), F.elem xs[i]! * F.elem s[j]! ^ (k - i) := by
  -- Induction on `k`: one more step multiplies by `s_j` and adds `x_{k+1}`.
  induction k with
  | zero =>
    simp [hornerFold, hj]
  | succ k ih =>
    rw [hornerFold, List.range'_concat, List.foldl_append, List.foldl_cons, List.foldl_nil,
      ← hornerFold]
    have hsz : j < ((Array.range n).map fun j => F.mul (hornerFold F n s xs k)[j]! s[j]! ^^^
        xs[1 + 1 * k]!).size := by simpa using hj
    rw [hornerStep, getElem!_pos _ j hsz, Array.getElem_map, Array.getElem_range,
      elem_xor, elem_mul _ hF, ih, Finset.sum_range_succ _ (k + 1), Finset.sum_mul]
    rw [show 1 + 1 * k = k + 1 by omega, Nat.sub_self, pow_zero, mul_one]
    congr 1
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [mem_range] at hi
    rw [mul_assoc, ← pow_succ, show k + 1 - i = k - i + 1 by omega]

/-- **The Horner loop stays in the field's range**: on inputs below `2 ^ bits`, every lane
holds a value below `2 ^ bits`. -/
theorem hornerFold_lt (F : BinaryField) (hF : F.WellFormed) (n : Nat) (s xs : Array Nat)
    (hxs : ∀ i : Nat, xs[i]! < 2 ^ F.bits) (k j : Nat) : (hornerFold F n s xs k)[j]! < 2 ^ F.bits := by
  -- Each lane starts at `x_0` and each step is a product plus an input; missing entries are 0.
  have hpos : (0 : ℕ) < 2 ^ F.bits := Nat.two_pow_pos _
  induction k generalizing j with
  | zero =>
    by_cases hj : j < n
    · simp [hornerFold, hj, hxs 0]
    · simp [hornerFold, hj, hpos]
  | succ k ih =>
    rw [hornerFold, List.range'_concat, List.foldl_append, List.foldl_cons, List.foldl_nil,
      ← hornerFold, hornerStep]
    by_cases hj : j < n
    · rw [getElem!_pos _ j (by simpa using hj), Array.getElem_map, Array.getElem_range]
      exact Nat.xor_lt_two_pow (F.mul_lt hF _ _) (hxs _)
    · rw [getElem!_neg _ j (by simpa using hj)]
      exact hpos

end BinaryField

end Assay
