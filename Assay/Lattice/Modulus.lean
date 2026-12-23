/-
  Assay - machine-checked cryptographic reference specifications
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/hatter6822/Orbcrypt/blob/main/LICENSE
-/

module

public import Mathlib.Data.Nat.Digits.Lemmas
public import Mathlib.Data.Nat.Prime.Defs

/-!
# Prime moduli and digit counts

Two pieces of arithmetic that every lattice library's parameter setup performs.

*NTT-friendly primes.* A negacyclic NTT of dimension `N` modulo a prime `Q` needs
`Q ≡ 1 (mod 2N)`. Libraries pick `Q` by searching down from `2^bits` in steps of `m = 2N`
(OpenFHE's `LastPrime`). `IsLastPrime bits m Q` states what such a search returns with an exact
primality test: `Q` is prime, `Q ≡ 1 (mod m)`, `Q` has `bits` bits, and no prime `≡ 1 (mod m)`
lies between `Q` and `2^bits`. `not_prime_of_candidates` reduces the last clause to the finitely
many values `Q + m j` below the bound, which a scheme model checks one by one.

*Digit counts.* Gadget and key-switching decompositions write every value below `x` with
`digitCount x B` digits in base `B`: the length of `x - 1` in base `B` (OpenFHE's
`GetDigitCount`). `le_pow_digitCount` is the fact a decomposition needs, `x ≤ B ^ digitCount x B`;
it is the hypothesis `q ≤ B^d` of key switching with `d` digits.

## Main definitions

* `Assay.Lattice.IsLastPrime` — the largest prime `≡ 1 (mod m)` below `2^bits`, with `bits` bits.
* `Assay.Lattice.digitCount` — the number of base-`B` digits of the values below `x`.

## Main results

* `Assay.Lattice.not_prime_of_candidates` — only the values `Q + m j` need checking.
* `Assay.Lattice.le_pow_digitCount` — `x ≤ B ^ digitCount x B` for `B ≥ 2`.
-/

@[expose] public section

namespace Assay.Lattice

/-! ## NTT-friendly primes -/

/-- What a search down from `2^bits` in steps of `m` returns with an exact primality test: the
largest prime `Q ≡ 1 (mod m)` below `2^bits`, with `bits` bits. -/
def IsLastPrime (bits m Q : ℕ) : Prop :=
  Q.Prime ∧ Q % m = 1 ∧ 2 ^ (bits - 1) ≤ Q ∧ Q < 2 ^ bits ∧
    ∀ p, Q < p → p < 2 ^ bits → p % m = 1 → ¬ p.Prime

/-- Every value above `Q`, below `top` and `≡ Q (mod m)` is `Q + m j` with `j > 0`, so checking
those is enough to rule out primes between `Q` and `top`. -/
theorem not_prime_of_candidates {Q m top : ℕ} (hQ : Q % m = 1)
    (h : ∀ j, 0 < j → Q + m * j < top → ¬ (Q + m * j).Prime) :
    ∀ p, Q < p → p < top → p % m = 1 → ¬ p.Prime := by
  -- `m ∣ p - Q`, and `j = (p - Q) / m` is positive.
  intro p hQp hp hpm
  obtain ⟨j, hj⟩ := (Nat.modEq_iff_dvd' hQp.le).mp (hQ.trans hpm.symm)
  have hpj : p = Q + m * j := by omega
  subst hpj
  refine h j ?_ hp
  rcases Nat.eq_zero_or_pos j with rfl | hj0
  · simp at hQp
  · exact hj0

/-! ## Digit counts -/

/-- The number of base-`B` digits that the values below `x` need: the length of `x - 1` in
base `B`, and `0` when `x < 2`. -/
def digitCount (x B : ℕ) : ℕ :=
  if x < 2 then 0 else (Nat.digits B (x - 1)).length

/-- The digits cover every value below `x`: `x ≤ B ^ digitCount x B` for a base `B ≥ 2`. -/
theorem le_pow_digitCount {B : ℕ} (hB : 2 ≤ B) (x : ℕ) : x ≤ B ^ digitCount x B := by
  -- `x - 1` has `digitCount x B` digits, so it is below `B ^ digitCount x B`.
  unfold digitCount
  split_ifs with hx
  · simp only [pow_zero]; omega
  · have := Nat.lt_base_pow_length_digits (b := B) (m := x - 1) (by omega)
    omega

end Assay.Lattice
