/-
  Assay - machine-checked cryptographic reference specifications
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/hatter6822/Orbcrypt/blob/main/LICENSE
-/

module

public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# Signed gadget decomposition

RGSW-based bootstrapping multiplies a ring element by a key through its digits in a gadget base
`g`: `x = ∑ d_k g^k` with small digits `d_k`. Signed digits in `[-g/2, g/2)` halve the noise of
unsigned ones. The excess-`H` construction computes them without carries: add the bias
`H = ∑_{k<D} (g/2) g^k` to a representative `t` of `x`, read the base-`g` windows of
`w = t + H`, and subtract `g/2` from each (`signedDigit`). The top window keeps every higher
digit, so no carry is lost.

*Exact.* The `D` signed digits recompose `w - H = t` (`sum_signedDigit`).

*Approximate.* Dropping the lowest digit, as FHEW-style bootstrapping does to save one key row
per digit, recomposes `t - d_0` (`sum_signedDigit_drop`): the error is the dropped digit, at
most `g/2` in absolute value (`signedDigit_bounds`). `gadget_approx` states it modulo `Q`.

## Main definitions

* `Assay.Lattice.excessBias` — `H = ∑_{k<D} (g/2) g^k`.
* `Assay.Lattice.signedDigit` — the window of `w` at position `k`, minus `g/2`.

## Main results

* `Assay.Lattice.sum_signedDigit` — exact recomposition: `∑_{k<D} d_k g^k = w - H`.
* `Assay.Lattice.sum_signedDigit_drop` — without the lowest digit: `w - H - d_0`.
* `Assay.Lattice.signedDigit_bounds` — every digit below the top lies in `[-g/2, g - g/2)`.
* `Assay.Lattice.signedDigit_top_lt` — the top digit is below `c - g/2` when `w < c g^top`.
* `Assay.Lattice.gadget_approx` — modulo `Q`, the kept digits recompose `x - d_0`.
-/

@[expose] public section

namespace Assay.Lattice

open Finset

/-- The bias of the excess-`H` decomposition: `g/2` in each of the `D` digit positions. -/
def excessBias (g D : ℕ) : ℕ := ∑ k ∈ range D, g / 2 * g ^ k

/-- The signed digit at position `k` of `w` in base `g`: the window `⌊w / g^k⌋ mod g`, or the
whole of `⌊w / g^k⌋` at the top position, minus `g/2`. -/
def signedDigit (g top k w : ℕ) : ℤ :=
  ((if k = top then w / g ^ k else w / g ^ k % g : ℕ) : ℤ) - (g / 2 : ℕ)

/-- The windows below position `m`, with everything from `m` up as one value, recompose `w`. -/
theorem sum_window_add_top (g w m : ℕ) :
    ∑ k ∈ range m, w / g ^ k % g * g ^ k + w / g ^ m * g ^ m = w := by
  -- Split `⌊w / g^m⌋` into its window and `⌊w / g^(m+1)⌋`, one position at a time.
  induction m with
  | zero => simp
  | succ m ih =>
    have h := Nat.mod_add_div (w / g ^ m) g
    rw [Nat.div_div_eq_div_mul, ← pow_succ] at h
    have hstep : w / g ^ m % g * g ^ m + w / g ^ (m + 1) * g ^ (m + 1) = w / g ^ m * g ^ m := by
      calc w / g ^ m % g * g ^ m + w / g ^ (m + 1) * g ^ (m + 1)
          = (w / g ^ m % g + g * (w / g ^ (m + 1))) * g ^ m := by ring
        _ = w / g ^ m * g ^ m := by rw [h]
    rw [sum_range_succ, add_assoc, hstep, ih]

/-- Exact recomposition: the `D ≥ 1` signed digits of `w` (the top one at position `D - 1`)
recompose `w - H`. With `w = t + H` they recompose `t`. -/
theorem sum_signedDigit (g D w : ℕ) (hD : 1 ≤ D) :
    ∑ k ∈ range D, signedDigit g (D - 1) k w * (g ^ k : ℕ) = (w : ℤ) - excessBias g D := by
  -- The windows recompose `w` (`sum_window_add_top`); the subtracted halves make `H`.
  obtain ⟨m, rfl⟩ : ∃ m, D = m + 1 := ⟨D - 1, by omega⟩
  have hw := sum_window_add_top g w m
  have hcast : ((∑ k ∈ range m, w / g ^ k % g * g ^ k + w / g ^ m * g ^ m : ℕ) : ℤ) = w := by
    rw [hw]
  simp only [Nat.cast_add, Nat.cast_sum, Nat.cast_mul] at hcast
  simp only [signedDigit, excessBias, Nat.add_sub_cancel, sum_range_succ, ↓reduceIte]
  have hlow : ∑ k ∈ range m, (((if k = m then w / g ^ k else w / g ^ k % g : ℕ) : ℤ) -
      (g / 2 : ℕ)) * ((g ^ k : ℕ) : ℤ) =
      ∑ k ∈ range m, (((w / g ^ k % g : ℕ) : ℤ) - (g / 2 : ℕ)) * ((g ^ k : ℕ) : ℤ) := by
    refine sum_congr rfl fun k hk => ?_
    simp only [show k ≠ m by simp at hk; omega, ↓reduceIte]
  rw [hlow]
  simp only [sub_mul, sum_sub_distrib, Nat.cast_add, Nat.cast_sum, Nat.cast_mul]
  linarith [hcast]

/-- Approximate recomposition: without the lowest digit, the signed digits of `w` recompose
`w - H - d_0`; the error is the dropped digit. -/
theorem sum_signedDigit_drop (g D w : ℕ) (hD : 2 ≤ D) :
    ∑ k ∈ Ico 1 D, signedDigit g (D - 1) k w * (g ^ k : ℕ) =
      (w : ℤ) - excessBias g D - signedDigit g (D - 1) 0 w := by
  -- `range D` is `0` followed by `Ico 1 D`.
  have h := sum_signedDigit g D w (by omega)
  rw [range_eq_Ico, sum_eq_sum_Ico_succ_bot (by omega)] at h
  simp only [pow_zero, Nat.cast_one, mul_one] at h
  linarith

/-- Every digit below the top position lies in `[-g/2, g - g/2)`, so its absolute value is at
most `g/2` for an even base. -/
theorem signedDigit_bounds {g top k : ℕ} (w : ℕ) (hg : 0 < g) (hk : k ≠ top) :
    -((g / 2 : ℕ) : ℤ) ≤ signedDigit g top k w ∧
      signedDigit g top k w < (g : ℤ) - (g / 2 : ℕ) := by
  have h := Nat.mod_lt (w / g ^ k) hg
  simp only [signedDigit, hk, ↓reduceIte]
  constructor <;> omega

/-- The top digit is below `c - g/2` when `w < c g^top`. -/
theorem signedDigit_top_lt {g top c w : ℕ} (hg : 0 < g) (hw : w < c * g ^ top) :
    signedDigit g top top w < (c : ℤ) - (g / 2 : ℕ) := by
  have hpos : 0 < g ^ top := pow_pos hg top
  have : w / g ^ top < c := (Nat.div_lt_iff_lt_mul hpos).2 hw
  simp only [signedDigit, ↓reduceIte]
  omega

/-- The approximate gadget decomposition modulo `Q`: for a representative `t` of `x` with
`w = t + H ≥ 0`, the signed digits of `w` at positions `1, …, D - 1` recompose `x - d_0`, where
the dropped digit `d_0` lies in `[-g/2, g - g/2)` (`signedDigit_bounds`). -/
theorem gadget_approx {Q : ℕ} (g D : ℕ) (hD : 2 ≤ D) (x : ZMod Q) (t : ℤ) (ht : (t : ZMod Q) = x)
    (hw : 0 ≤ t + excessBias g D) :
    ∑ k ∈ Ico 1 D, ((signedDigit g (D - 1) k (t + excessBias g D).toNat : ℤ) : ZMod Q) *
        ((g ^ k : ℕ) : ZMod Q) =
      x - (signedDigit g (D - 1) 0 (t + excessBias g D).toNat : ZMod Q) := by
  -- Cast `sum_signedDigit_drop` to `ZMod Q`; `w - H = t`.
  have h := sum_signedDigit_drop g D (t + excessBias g D).toNat hD
  rw [Int.toNat_of_nonneg hw, add_sub_cancel_right] at h
  have hc := congrArg (fun z : ℤ => (z : ZMod Q)) h
  simp only [Int.cast_sum, Int.cast_mul, Int.cast_sub, Int.cast_natCast] at hc
  rw [hc, ht]

end Assay.Lattice
