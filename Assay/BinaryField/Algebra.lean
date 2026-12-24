/-
  Assay - machine-checked cryptographic reference specifications
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/hatter6822/Orbcrypt/blob/main/LICENSE
-/

module

public import Assay.BinaryField.Basic
public import Mathlib.Algebra.Polynomial.Div
public import Mathlib.Data.ZMod.Basic
public import Mathlib.RingTheory.AdjoinRoot
public import Mathlib.FieldTheory.Finite.Extension
public import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# The executable field arithmetic is polynomial arithmetic over `F₂`

A natural number `a` stands for the polynomial `toPoly a` over `F₂` whose coefficient of
`x^i` is bit `i` of `a`. Under this reading XOR is addition, a left shift by `k` is
multiplication by `x^k`, `Assay.clmul` is the product of polynomials, and
`Assay.BinaryField.reduce` is the remainder modulo the field's modulus, so
`Assay.BinaryField.mul` is the product in `F₂[x] / (modulus)`.

## Main results

* `Assay.toPoly_clmul`, `Assay.BinaryField.toPoly_reduce`, `Assay.BinaryField.toPoly_mul`: the
  carry-less product is the product of polynomials, reduction is `%ₘ modulus`, and the field
  product is their composite.
* `Assay.natDegree_prod_range_le`: a product of polynomials over `F_2` has degree at most the sum
  of its factors' bounds.
* `Assay.adjoinRoot_add_self`: every element of a quotient of `F_2[x]` is its own negative.
* `Assay.monic_toPoly`, `Assay.toPoly_foldl_shift`: nonzero numbers are monic polynomials, and
  shift-and-add over the low `n` bits of `a` multiplies by `a mod 2^n`.
* `Assay.toPoly_two_pow`, `Assay.toPoly_mod_two_pow`, `Assay.irreducible_toPoly_three`,
  `Assay.list_prod_dvd_of_pairwise`: powers of two are powers of `x`, low bits are remainders
  modulo `x^k`, `x` and `x + 1` are irreducible, and pairwise coprime divisors multiply.
* `Assay.eq_one_of_isUnit_toPoly`: the only number that is a unit of `F_2[x]` is `1`.
* `Assay.BinaryField.elem_xor`, `Assay.BinaryField.elem_mul`: read in
  `AdjoinRoot modulus`, XOR is addition and `Assay.BinaryField.mul` is multiplication;
  `Assay.BinaryField.elem_foldl_xor` turns an XOR fold into a sum.
* `Assay.BinaryField.elem_pow`, `Assay.BinaryField.elem_mul_inv`: `pow` is exponentiation, and
  with an irreducible modulus `inv` is the inverse of every nonzero element.
* `Assay.BinaryField.elem_bijective`: the numbers below `2^bits` are exactly the elements of
  `AdjoinRoot modulus`, which has `2^bits` elements (`Assay.BinaryField.natCard_quotient`).
* `Assay.natDegree_toPoly`, `Assay.natDegree_prod_toPoly`: a nonzero number has degree its
  binary logarithm, and a product of nonzero numbers the sum of theirs.
* `Assay.isCoprime_toPoly_of_irreducible_ne`, `Assay.isCoprime_list_prod_left`,
  `Assay.isCoprime_of_modByMonic_eq`, `Assay.modByMonic_modByMonic_of_dvd`: coprimality of
  distinct irreducibles, of products, and through residues.
* `Assay.irreducible_of_rabin`: Rabin's irreducibility test over `F₂` with the maximal proper
  divisors of the degree.
* `Assay.BinaryField.irreducible_modulus_of`: Rabin's irreducibility test with numbers, as
  repeated squaring and Bézout certificates the kernel checks.
* `Assay.BinaryField.nonempty_algEquiv_galoisField`: with an irreducible modulus the quotient
  is `GaloisField 2 bits`.

The executable `reduce` is a fuelled recursion (`Assay.BinaryField.reduceWithin`), and the
kernel checks use the structurally recursive `clmulBits`, `reduceBits` and `squareIter`,
proved equal to the executable operations.
-/

@[expose] public section

namespace Assay

open Polynomial

/-! ## Natural numbers as polynomials over `F₂` -/

/-- The polynomial over `F₂` whose coefficient of `x^i` is bit `i` of `a`. -/
noncomputable def toPoly (a : ℕ) : (ZMod 2)[X] :=
  ∑ i ∈ Finset.range a, if a.testBit i then X ^ i else 0

/-- A bit as an element of `F₂`. -/
def bitF2 (b : Bool) : ZMod 2 := if b then 1 else 0

/-- The coefficients of `toPoly a` are the bits of `a`. -/
theorem coeff_toPoly (a i : ℕ) : (toPoly a).coeff i = bitF2 (a.testBit i) := by
  -- Only the term `x^i` contributes, and it is present exactly when bit `i` is set, which
  -- forces `i < 2^i ≤ a`.
  rw [toPoly, finsetSum_coeff]
  simp only [apply_ite (fun p : (ZMod 2)[X] => p.coeff i), coeff_X_pow, coeff_zero]
  rw [Finset.sum_eq_single i]
  · by_cases h : a.testBit i <;> simp [h, bitF2]
  · intro j _ hj; simp [Ne.symm hj]
  · intro hi
    have : a.testBit i = false := by
      by_contra h
      have h2 := Nat.ge_two_pow_of_testBit (Bool.not_eq_false _ ▸ h)
      have h3 := Nat.lt_two_pow_self (n := i)
      simp at hi; omega
    simp [this]

/-- XOR of bits is addition in `F₂`. -/
theorem bitF2_xor (x y : Bool) : bitF2 (x ^^ y) = bitF2 x + bitF2 y := by
  cases x <;> cases y <;> decide

/-- XOR is addition. -/
theorem toPoly_xor (a b : ℕ) : toPoly (a ^^^ b) = toPoly a + toPoly b := by
  ext i; simp [coeff_toPoly, Nat.testBit_xor, bitF2_xor]

/-- A left shift by `k` is multiplication by `x^k`. -/
theorem toPoly_shiftLeft (a k : ℕ) : toPoly (a <<< k) = X ^ k * toPoly a := by
  ext i
  rw [coeff_toPoly, coeff_X_pow_mul', Nat.testBit_shiftLeft]
  by_cases h : k ≤ i <;> simp [h, coeff_toPoly, bitF2]

/-- Distinct numbers are distinct polynomials. -/
theorem toPoly_injective : Function.Injective toPoly := fun a b h =>
  Nat.eq_of_testBit_eq fun i => by
    have := congrArg (·.coeff i) h
    simp only [coeff_toPoly, bitF2] at this
    cases ha : a.testBit i <;> cases hb : b.testBit i <;> simp_all

/-- Zero is the zero polynomial. -/
theorem toPoly_zero : toPoly 0 = 0 := by simp [toPoly]

/-- Splitting at bit `k`: the low bits plus `x^k` times the high bits. -/
theorem toPoly_split (a k : ℕ) : toPoly a = toPoly (a % 2 ^ k) + X ^ k * toPoly (a >>> k) := by
  ext i
  rw [coeff_add, coeff_toPoly, coeff_toPoly, coeff_X_pow_mul', Nat.testBit_mod_two_pow]
  by_cases h : k ≤ i
  · simp [h, coeff_toPoly, Nat.testBit_shiftRight, Nat.add_sub_cancel' h, show ¬ i < k by omega,
      bitF2]
  · simp [h, show i < k by omega]

/-- A number below `2^k` has degree below `k`. -/
theorem degree_toPoly_lt {a k : ℕ} (h : a < 2 ^ k) : (toPoly a).degree < k := by
  rw [degree_lt_iff_coeff_zero]
  intro i hi
  rw [coeff_toPoly, Nat.testBit_lt_two_pow (lt_of_lt_of_le h (Nat.pow_le_pow_right (by omega) hi))]
  rfl

/-! ## The carry-less product -/

/-- Pure `if`s in `Id` loop bodies are a pure `if`. -/
theorem ite_pure_yield {β : Type} (c : Prop) [Decidable c] (x y : β) :
    (if c then pure (ForInStep.yield x) else pure (ForInStep.yield y) : Id (ForInStep β)) =
      pure (ForInStep.yield (if c then x else y)) := by
  split <;> rfl

/-- `j >>> i % 2 = 1` tests bit `i` of `j`. -/
theorem shiftRight_mod_two_eq_one_iff (j i : ℕ) : j >>> i % 2 = 1 ↔ j.testBit i = true := by
  rw [Nat.testBit_eq_decide_div_mod_eq, Nat.shiftRight_eq_div_pow, decide_eq_true_iff]

/-- The product of `a` with the low `n` bits of `j`, as the table loop of `Assay.clmul`
computes it. -/
theorem toPoly_foldl_partial (a j n : ℕ) :
    toPoly ((List.range' 0 n).foldl (fun b i => if j >>> i % 2 = 1 then b ^^^ a <<< i else b) 0) =
      toPoly a * toPoly (j % 2 ^ n) := by
  -- Induction on `n`: step `n` adds `x^n · a` exactly when bit `n` of `j` is set.
  induction n with
  | zero => simp [toPoly_zero, Nat.mod_one]
  | succ n ih =>
    rw [List.range'_concat, List.foldl_append, List.foldl_cons, List.foldl_nil]
    simp only [Nat.zero_add, Nat.one_mul]
    have hsplit : toPoly (j % 2 ^ (n + 1)) = toPoly (j % 2 ^ n) +
        (if j.testBit n then X ^ n else 0) := by
      ext i
      rw [coeff_add, coeff_toPoly, coeff_toPoly, Nat.testBit_mod_two_pow, Nat.testBit_mod_two_pow]
      by_cases hin : i = n
      · subst hin; by_cases hb : j.testBit i <;> simp [hb, bitF2]
      · have : (i < n + 1) = (i < n) := by apply propext; omega
        by_cases hb : j.testBit n <;> simp [hb, coeff_X_pow, hin, this]
    split_ifs with hb
    · rw [shiftRight_mod_two_eq_one_iff] at hb
      rw [toPoly_xor, ih, toPoly_shiftLeft, hsplit, ite_eq_left hb]; ring
    · rw [shiftRight_mod_two_eq_one_iff] at hb
      rw [ih, hsplit, ite_eq_right hb, add_zero]

/-- Entries of an array after writing `g k` at each index `k` of `l`. -/
theorem getElem!_foldl_set! {α : Type} [Inhabited α] (g : ℕ → α) (l : List ℕ) (init : Array α)
    (hl : ∀ k ∈ l, k < init.size) (j : ℕ) :
    (l.foldl (fun b k => b.set! k (g k)) init)[j]! = if j ∈ l then g j else init[j]! := by
  induction l generalizing init with
  | nil => simp
  | cons k l ih =>
    rw [List.foldl_cons, ih _ (fun k' hk' => by simpa using hl k' (by simp [hk']))]
    have hk : k < init.size := hl k (by simp)
    by_cases hjl : j ∈ l
    · simp [hjl]
    · by_cases hjk : j = k
      · subst hjk
        simp only [hjl, ite_false, List.mem_cons, true_or, ite_true]
        exact Array.getElem!_set!_self _ _ _ hk
      · simp only [hjl, ite_false, List.mem_cons, hjk, false_or]
        rw [Array.set!_eq_setIfInBounds, ← Array.set!_eq_setIfInBounds,
          Array.getElem!_set!_ne _ _ _ _ (Ne.symm hjk)]

/-- **The carry-less product is the product of polynomials.** -/
theorem toPoly_clmul (a b : ℕ) : toPoly (clmul a b) = toPoly a * toPoly b := by
  -- The table holds `a · k` for every nibble `k`; the main loop reads `b` from its top nibble
  -- down, so after `t` steps it holds `a · (b >>> 4 (N - t))`.
  unfold clmul
  simp only [Id.run, Std.Legacy.Range.forIn_eq_forIn_range', ite_pure_yield,
    List.forIn_pure_yield_eq_foldl, pure_bind, Std.Legacy.Range.size]
  set N := (b.log2 + 4) / 4 with hN
  set T := (List.range' 1 ((16 - 1 + 1 - 1) / 1)).foldl
    (fun t k => t.set! k ((List.range' 0 ((4 - 0 + 1 - 1) / 1)).foldl
      (fun r i => if k >>> i % 2 = 1 then r ^^^ a <<< i else r) 0)) (Array.replicate 16 0) with hT
  have htable : ∀ k < 16, toPoly T[k]! = toPoly a * toPoly k := fun k hk => by
    rw [hT, getElem!_foldl_set! _ _ _ (fun k' hk' => by simp at hk' ⊢; omega)]
    split_ifs with hmem
    · rw [toPoly_foldl_partial, Nat.mod_eq_of_lt (by simpa using hk)]
    · have : k = 0 := by simp at hmem; omega
      subst this
      simp [toPoly_zero]
  have hloop : ∀ t ≤ N, toPoly ((List.range' 0 t).foldl
      (fun r i => r <<< 4 ^^^ T[b >>> (4 * (N - 1 - i)) % 16]!) 0) =
        toPoly a * toPoly (b >>> (4 * (N - t))) := fun t => by
    induction t with
    | zero =>
      intro _
      have hb : b >>> (4 * N) = 0 := by
        rw [Nat.shiftRight_eq_div_pow, Nat.div_eq_zero_iff_lt (by positivity)]
        calc b < 2 ^ (b.log2 + 1) := Nat.lt_log2_self
          _ ≤ 2 ^ (4 * N) := Nat.pow_le_pow_right (by omega) (by omega)
      simp [hb, toPoly_zero]
    | succ t ih =>
      intro ht
      rw [List.range'_concat, List.foldl_append, List.foldl_cons, List.foldl_nil]
      simp only [Nat.zero_add, Nat.one_mul]
      rw [toPoly_xor, toPoly_shiftLeft, ih (by omega), htable _ (Nat.mod_lt _ (by omega))]
      have hc := toPoly_split (b >>> (4 * (N - 1 - t))) 4
      rw [← Nat.shiftRight_add, show 4 * (N - 1 - t) + 4 = 4 * (N - t) by omega] at hc
      rw [show N - (t + 1) = N - 1 - t by omega, hc]
      norm_num
      ring
  have := hloop N le_rfl
  simp only [Nat.sub_self, Nat.mul_zero, Nat.shiftRight_zero] at this
  rw [show (N - 0 + 1 - 1) / 1 = N by omega]
  exact this

/-! ## Reduction and multiplication -/

/-- Below `2^k` exactly when the degree is below `k`. -/
theorem lt_two_pow_iff_degree_lt (a k : ℕ) : a < 2 ^ k ↔ (toPoly a).degree < k := by
  refine ⟨degree_toPoly_lt, fun h => Nat.lt_pow_two_of_testBit a fun i hi => ?_⟩
  have := (degree_lt_iff_coeff_zero _ _).mp h i (by exact_mod_cast hi)
  rw [coeff_toPoly] at this
  cases hb : a.testBit i
  · rfl
  · rw [hb] at this; exact absurd this (by decide)

/-- Every element of a quotient of `F_2[x]` is its own negative: `x + x = 0`. -/
theorem adjoinRoot_add_self {f : (ZMod 2)[X]} (x : AdjoinRoot f) : x + x = 0 := by
  -- Through a representative: `g + g = 0` in `F_2[x]`.
  induction x using AdjoinRoot.induction_on with
  | ih g => rw [← map_add, CharTwo.add_self_eq_zero, map_zero]

namespace BinaryField

variable (F : BinaryField)

/-- The modulus `x^bits + low`. -/
noncomputable def modulus : (ZMod 2)[X] := X ^ F.bits + toPoly F.low

/-- The field description is well formed: the modulus has positive degree `bits` and `low` is
below `x^bits`. -/
def WellFormed : Prop := 0 < F.bits ∧ F.low < 2 ^ F.bits

/-- The modulus is monic. -/
theorem modulus_monic (hF : F.WellFormed) : F.modulus.Monic :=
  monic_X_pow_add (degree_toPoly_lt hF.2)

/-- The modulus has degree `bits`. -/
theorem degree_modulus (hF : F.WellFormed) : F.modulus.degree = F.bits := by
  rw [modulus, degree_add_eq_left_of_degree_lt] <;> simp [degree_toPoly_lt hF.2]

/-- One folding step adds a multiple of the modulus. -/
theorem toPoly_fold (v : ℕ) :
    toPoly (v % 2 ^ F.bits ^^^ clmul (v >>> F.bits) F.low) =
      toPoly v + toPoly (v >>> F.bits) * F.modulus := by
  -- `v = lo + x^bits · hi`, and `lo + hi · low = v + hi · (x^bits + low)` in characteristic 2.
  rw [toPoly_xor, toPoly_clmul, modulus, toPoly_split v F.bits]
  have h2 : ∀ p : (ZMod 2)[X], p + p = 0 := fun p => by
    rw [← two_mul, show (2 : (ZMod 2)[X]) = 0 from by
      rw [show (2 : (ZMod 2)[X]) = C 2 from rfl, show (2 : ZMod 2) = 0 from rfl, C_0], zero_mul]
  set lo := toPoly (v % 2 ^ F.bits)
  set hi := toPoly (v >>> F.bits)
  rw [show lo + X ^ F.bits * hi + hi * (X ^ F.bits + toPoly F.low) =
      lo + hi * toPoly F.low + (X ^ F.bits * hi + X ^ F.bits * hi) by ring, h2, add_zero]

/-- Degrees below `a` and `b` (both positive) give a product of degree below `a + b - 1`. -/
theorem degree_mul_lt_of_lt {p q : (ZMod 2)[X]} {a b : ℕ} (hp : p.degree < a) (hq : q.degree < b) :
    (p * q).degree < (a + b - 1 : ℕ) := by
  by_cases hp0 : p = 0
  · simp [hp0]
  by_cases hq0 : q = 0
  · simp [hq0]
  have hpa := (natDegree_lt_iff_degree_lt hp0).mpr hp
  have hqb := (natDegree_lt_iff_degree_lt hq0).mpr hq
  calc (p * q).degree ≤ ((p * q).natDegree : WithBot ℕ) := degree_le_natDegree
    _ ≤ ((p.natDegree + q.natDegree : ℕ) : WithBot ℕ) := by exact_mod_cast natDegree_mul_le
    _ < (a + b - 1 : ℕ) := by exact_mod_cast (by omega)

/-- `reduceWithin` with enough fuel ends below `2^bits` and differs from its input by a
multiple of the modulus. -/
theorem reduceWithin_spec (hF : F.WellFormed) (fuel v : ℕ) (hv : v < 2 ^ (fuel + F.bits)) :
    F.reduceWithin fuel v < 2 ^ F.bits ∧
      ∃ q, toPoly v = toPoly (F.reduceWithin fuel v) + q * F.modulus := by
  -- Induction on the fuel: each step keeps the residue and lowers the degree bound by one.
  induction fuel generalizing v with
  | zero => exact ⟨by simpa [reduceWithin] using hv, 0, by simp [reduceWithin]⟩
  | succ fuel ih =>
    unfold reduceWithin
    split_ifs with h0
    · refine ⟨?_, 0, by simp⟩
      rw [Nat.shiftRight_eq_div_pow, Nat.div_eq_zero_iff_lt (by positivity)] at h0
      exact h0
    · have hhi : v >>> F.bits < 2 ^ (fuel + 1) := by
        rw [Nat.shiftRight_eq_div_pow, Nat.div_lt_iff_lt_mul (by positivity), ← Nat.pow_add]
        exact hv
      have hnext : v % 2 ^ F.bits ^^^ clmul (v >>> F.bits) F.low < 2 ^ (fuel + F.bits) := by
        rw [lt_two_pow_iff_degree_lt, toPoly_xor, toPoly_clmul]
        refine lt_of_le_of_lt (degree_add_le _ _) (max_lt ?_ ?_)
        · exact lt_of_lt_of_le (degree_toPoly_lt (Nat.mod_lt _ (by positivity)))
            (by exact_mod_cast (by omega))
        · have := degree_mul_lt_of_lt ((lt_two_pow_iff_degree_lt _ _).mp hhi)
            ((lt_two_pow_iff_degree_lt _ _).mp hF.2)
          exact lt_of_lt_of_le this (by exact_mod_cast (by have := hF.1; omega))
      obtain ⟨hlt, q, hq⟩ := ih _ hnext
      refine ⟨hlt, q + toPoly (v >>> F.bits), ?_⟩
      rw [toPoly_fold] at hq
      have h2 : ∀ p : (ZMod 2)[X], p + p = 0 := fun p => by
        rw [← two_mul, show (2 : (ZMod 2)[X]) = 0 from by
          rw [show (2 : (ZMod 2)[X]) = C 2 from rfl, show (2 : ZMod 2) = 0 from rfl, C_0], zero_mul]
      set r := toPoly (F.reduceWithin fuel (v % 2 ^ F.bits ^^^ clmul (v >>> F.bits) F.low))
      set h := toPoly (v >>> F.bits)
      calc toPoly v = toPoly v + h * F.modulus + h * F.modulus := by
            rw [add_assoc, h2, add_zero]
        _ = r + q * F.modulus + h * F.modulus := by rw [hq]
        _ = r + (q + h) * F.modulus := by ring

/-- **Reduction is the remainder modulo the modulus.** -/
theorem toPoly_reduce (hF : F.WellFormed) (v : ℕ) :
    toPoly (F.reduce v) = toPoly v %ₘ F.modulus := by
  obtain ⟨hlt, q, hq⟩ := F.reduceWithin_spec hF (v.log2 + 1) v
    (lt_of_lt_of_le Nat.lt_log2_self (Nat.pow_le_pow_right (by omega) (by omega)))
  rw [reduce, hq, add_modByMonic, mul_comm, self_mul_modByMonic (F.modulus_monic hF), add_zero,
    (modByMonic_eq_self_iff (F.modulus_monic hF)).mpr]
  rw [F.degree_modulus hF]
  exact (lt_two_pow_iff_degree_lt _ _).mp hlt

/-- **Field multiplication is the product modulo the modulus.** -/
theorem toPoly_mul (hF : F.WellFormed) (a b : ℕ) :
    toPoly (F.mul a b) = toPoly a * toPoly b %ₘ F.modulus := by
  rw [mul, toPoly_reduce F hF, toPoly_clmul]

end BinaryField

/-! ## Kernel-checkable arithmetic -/

/-- Carry-less product by structural recursion on the low `fuel` bits of `b`, for checks the
kernel evaluates. -/
def clmulBits : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 0
  | fuel + 1, a, b => (if b % 2 = 1 then a else 0) ^^^ (clmulBits fuel a (b / 2) <<< 1)

/-- One is the constant polynomial `1`. -/
theorem toPoly_one : toPoly 1 = 1 := by
  ext i; rw [coeff_toPoly, coeff_one]; rcases i with _ | i <;> simp [bitF2, Nat.testBit_succ]

/-- A unit of `F₂[x]` given by a natural number is `1`: the only nonzero constant is `1`. -/
theorem eq_one_of_isUnit_toPoly {r : ℕ} (h : IsUnit (toPoly r)) : r = 1 := by
  obtain ⟨c, hc, hr⟩ := Polynomial.isUnit_iff.1 h
  have hc1 : c = 1 := (by decide : ∀ c : ZMod 2, c ≠ 0 → c = 1) c hc.ne_zero
  apply toPoly_injective
  rw [← hr, hc1, map_one, toPoly_one]

/-- A nonzero number is a monic polynomial over `F_2`. -/
theorem monic_toPoly {a : ℕ} (ha : a ≠ 0) : (toPoly a).Monic := by
  -- The leading coefficient is a nonzero element of `ZMod 2`, so it is `1`.
  have hne : toPoly a ≠ 0 := fun h => ha (toPoly_injective (by rw [h, toPoly_zero]))
  unfold Polynomial.Monic
  have := Polynomial.leadingCoeff_ne_zero.2 hne
  generalize (toPoly a).leadingCoeff = c at this ⊢
  fin_cases c
  · exact absurd rfl this
  · rfl

/-- The low `n + 1` bits are the low `n` bits plus `x^n` when bit `n` is set. -/
theorem toPoly_mod_two_pow_succ (a n : ℕ) :
    toPoly (a % 2 ^ (n + 1)) = toPoly (a % 2 ^ n) + (if a.testBit n then X ^ n else 0) := by
  -- As numbers, the low `n + 1` bits are the low `n` bits XOR bit `n`.
  have : a % 2 ^ (n + 1) = a % 2 ^ n ^^^ (if a.testBit n then 2 ^ n else 0) := by
    apply Nat.eq_of_testBit_eq
    intro j
    rw [Nat.testBit_xor, Nat.testBit_mod_two_pow, Nat.testBit_mod_two_pow]
    split_ifs with h
    · rw [Nat.testBit_two_pow]
      by_cases hj : j = n
      · subst hj; simp [h]
      · rcases Nat.lt_or_gt_of_ne hj with hl | hl
        · simp [hl, show j < n + 1 by omega, show n ≠ j by omega]
        · simp [show ¬ j < n + 1 by omega, show ¬ j < n by omega, show n ≠ j by omega]
    · rw [Nat.zero_testBit, Bool.xor_false]
      by_cases hj : j = n
      · subst hj; simp [h]
      · rcases Nat.lt_or_gt_of_ne hj with hl | hl
        · simp [hl, show j < n + 1 by omega]
        · simp [show ¬ j < n + 1 by omega, show ¬ j < n by omega]
  rw [this, toPoly_xor]
  split_ifs
  · rw [← Nat.one_shiftLeft, toPoly_shiftLeft, toPoly_one, mul_one]
  · rw [toPoly_zero]

/-- Shift-and-add over the low `n` bits of `a` multiplies `b` by the low `n` bits of `a`. -/
theorem toPoly_foldl_shift (a b n : ℕ) :
    toPoly ((List.range n).foldl (fun acc d => acc ^^^ ((if a.testBit d then b else 0) <<< d))
      0) = toPoly (a % 2 ^ n) * toPoly b := by
  -- One more bit adds `x^n · b` exactly when bit `n` is set.
  induction n with
  | zero => simp [toPoly_zero, Nat.mod_one]
  | succ n ih =>
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, toPoly_xor, ih,
      toPoly_mod_two_pow_succ, add_mul, toPoly_shiftLeft]
    split_ifs <;> simp [toPoly_zero, mul_comm]

/-- Below `2^k`, `toPoly a` is the sum of its first `k` monomials. -/
theorem toPoly_eq_sum_range {a k : ℕ} (ha : a < 2 ^ k) :
    toPoly a = ∑ i ∈ Finset.range k, C (bitF2 (a.testBit i)) * X ^ i := by
  -- Compare coefficients: bit `i` of `a` is zero for `i ≥ k`.
  ext i
  simp only [coeff_toPoly, finsetSum_coeff, coeff_C_mul, coeff_X_pow, mul_ite, mul_one,
    mul_zero, Finset.sum_ite_eq, Finset.mem_range]
  split_ifs with hi
  · rfl
  · rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le ha (Nat.pow_le_pow_right (by omega) (not_lt.1 hi)))]
    rfl

/-- With enough fuel, `clmulBits` is the product of polynomials. -/
theorem toPoly_clmulBits (fuel a b : ℕ) (hb : b < 2 ^ fuel) :
    toPoly (clmulBits fuel a b) = toPoly a * toPoly b := by
  induction fuel generalizing b with
  | zero => simp at hb; subst hb; simp [clmulBits, toPoly_zero]
  | succ fuel ih =>
    have hsplit := toPoly_split b 1
    rw [pow_one, Nat.shiftRight_one] at hsplit
    rw [clmulBits, toPoly_xor, toPoly_shiftLeft, ih (b / 2) (by omega), hsplit]
    rcases Nat.mod_two_eq_zero_or_one b with h | h <;> simp [h, toPoly_zero, toPoly_one] <;> ring

/-! ## Degrees, coprimality and Rabin's test -/

/-- The degree of a nonzero number, read as a polynomial, is its binary logarithm. -/
theorem natDegree_toPoly {a : ℕ} (ha : a ≠ 0) : (toPoly a).natDegree = a.log2 := by
  -- The number is below `2^(log₂ a + 1)` and not below `2^(log₂ a)`.
  have hne : toPoly a ≠ 0 := fun h => ha (toPoly_injective (by rw [h, toPoly_zero]))
  have h1 := (lt_two_pow_iff_degree_lt a (a.log2 + 1)).1 Nat.lt_log2_self
  have h2 : ¬ (toPoly a).degree < (a.log2 : WithBot ℕ) := fun h =>
    absurd ((lt_two_pow_iff_degree_lt a a.log2).2 h) (not_lt.2 (Nat.log2_self_le ha))
  rw [Polynomial.degree_eq_natDegree hne] at h1 h2
  have h1' : (toPoly a).natDegree < a.log2 + 1 := by exact_mod_cast h1
  have h2' : ¬ (toPoly a).natDegree < a.log2 := fun h => h2 (by exact_mod_cast h)
  omega

/-- A product of nonzero numbers, read as polynomials, is monic, of degree the sum of the
binary logarithms. -/
theorem natDegree_prod_toPoly {l : List ℕ} (hl : ∀ m ∈ l, m ≠ 0) :
    ((l.map toPoly).prod).Monic ∧ ((l.map toPoly).prod).natDegree = (l.map Nat.log2).sum := by
  induction l with
  | nil => simp
  | cons x l ih =>
    obtain ⟨hmon, hdeg⟩ := ih fun m hm => hl m (List.mem_cons_of_mem x hm)
    have hx := monic_toPoly (hl x List.mem_cons_self)
    rw [List.map_cons, List.prod_cons, List.map_cons, List.sum_cons]
    exact ⟨hx.mul hmon, by rw [hx.natDegree_mul hmon, hdeg,
      natDegree_toPoly (hl x List.mem_cons_self)]⟩

/-- Distinct numbers that are irreducible polynomials are coprime polynomials: both are monic,
so neither divides the other. -/
theorem isCoprime_toPoly_of_irreducible_ne {a b : ℕ} (ha : Irreducible (toPoly a))
    (hb : Irreducible (toPoly b)) (hab : a ≠ b) : IsCoprime (toPoly a) (toPoly b) := by
  rw [ha.coprime_iff_not_dvd]
  intro hd
  have ha0 : a ≠ 0 := by rintro rfl; rw [toPoly_zero] at ha; exact not_irreducible_zero ha
  have hb0 : b ≠ 0 := by rintro rfl; rw [toPoly_zero] at hb; exact not_irreducible_zero hb
  exact hab (toPoly_injective (eq_of_monic_of_associated (monic_toPoly ha0) (monic_toPoly hb0)
    (ha.associated_of_dvd hb hd)))

/-- A product of elements each coprime to `x` is coprime to `x`. -/
theorem isCoprime_list_prod_left {R : Type*} [CommSemiring R] {l : List R} {x : R}
    (h : ∀ y ∈ l, IsCoprime y x) : IsCoprime l.prod x := by
  induction l with
  | nil => exact isCoprime_one_left
  | cons y l ih =>
    rw [List.prod_cons]
    exact (h y List.mem_cons_self).mul_left (ih fun z hz => h z (List.mem_cons_of_mem y hz))

/-- Residues modulo a monic divisor `d` of `M` survive reduction modulo `M`. -/
theorem modByMonic_modByMonic_of_dvd {R : Type*} [CommRing R] {p M d : R[X]} (hd : d.Monic)
    (hdM : d ∣ M) : (p %ₘ M) %ₘ d = p %ₘ d :=
  Polynomial.modByMonic_eq_of_dvd_sub hd (hdM.trans (Polynomial.dvd_modByMonic_sub p M))

/-- Coprimality to `f` depends only on the residue modulo `f`. -/
theorem isCoprime_of_modByMonic_eq {R : Type*} [CommRing R] {f a b : R[X]}
    (ha : IsCoprime f a) (hab : a %ₘ f = b %ₘ f) : IsCoprime f b := by
  -- Pass through the common residue: `a = a mod f + f · (a / f)`, and the same for `b`.
  have h1 : IsCoprime f (a %ₘ f) := by
    have := Polynomial.modByMonic_add_div a f
    exact IsCoprime.of_add_mul_left_right (by rw [this]; exact ha)
  rw [hab] at h1
  have := IsCoprime.add_mul_left_right h1 (b /ₘ f)
  rwa [Polynomial.modByMonic_add_div b f] at this

/-- **Rabin's test with the maximal divisors** for a polynomial `f` over `F₂` of degree
`d > 0`: if `f` divides `x^(2^d) - x` and is coprime to `x^(2^(d/p)) - x` for each prime
`p ∣ d`, then `f` is irreducible. Every proper divisor `m` of `d` divides some `d / p`, and then
`x^(2^m) - x` divides `x^(2^(d/p)) - x`. -/
theorem irreducible_of_rabin {f : (ZMod 2)[X]} (hd : 0 < f.natDegree)
    (hdiv : f ∣ X ^ 2 ^ f.natDegree - X)
    (hcop : ∀ p, p.Prime → p ∣ f.natDegree → IsCoprime f (X ^ 2 ^ (f.natDegree / p) - X)) :
    Irreducible f := by
  rw [irreducible_iff_dvd_X_pow_card_pow_sub_X_and_isCoprime hd, Nat.card_zmod]
  refine ⟨hdiv, fun m hm hne => ?_⟩
  -- Write `d = m · k` with `k ≠ 1` and take a prime `p ∣ k`; then `m ∣ d / p`.
  obtain ⟨k, hk⟩ := hm
  have hk1 : k ≠ 1 := by rintro rfl; exact hne (by rw [hk, mul_one])
  obtain ⟨p, hp, hpk⟩ := Nat.exists_prime_and_dvd hk1
  have hmd : m ∣ f.natDegree / p := ⟨k / p, by rw [hk, Nat.mul_div_assoc _ hpk]⟩
  exact (hcop p hp (hk ▸ dvd_mul_of_dvd_right hpk m)).of_isCoprime_of_dvd_right
    (dvd_pow_pow_sub_self_of_dvd hmd)

namespace BinaryField

variable (F : BinaryField)

/-- `reduceWithin` with the product `clmulBits`, for kernel checks. -/
def reduceBits : ℕ → ℕ → ℕ
  | 0, v => v
  | fuel + 1, v =>
    if v >>> F.bits = 0 then v
    else reduceBits fuel (v % 2 ^ F.bits ^^^ clmulBits F.bits (v >>> F.bits) F.low)

/-- Field multiplication with `clmulBits`, for kernel checks on elements below `2^bits`. -/
def mulBits (a b : ℕ) : ℕ := F.reduceBits F.bits (clmulBits F.bits a b)

/-- `k` squarings. -/
def squareIter : ℕ → ℕ → ℕ
  | 0, r => r
  | k + 1, r => squareIter k (F.mulBits r r)

end BinaryField

namespace BinaryField

variable (F : BinaryField)

/-! ## The quotient ring -/

/-- The element of `F₂[x] / (modulus)` that `a` stands for. -/
noncomputable def elem (a : ℕ) : AdjoinRoot F.modulus := AdjoinRoot.mk F.modulus (toPoly a)

/-- Reducing modulo the modulus does not change the class in the quotient ring. -/
theorem mk_modByMonic (p : (ZMod 2)[X]) :
    AdjoinRoot.mk F.modulus (p %ₘ F.modulus) = AdjoinRoot.mk F.modulus p := by
  have hdiv := modByMonic_add_div p F.modulus
  rw [AdjoinRoot.mk_eq_mk]
  exact ⟨-(p /ₘ F.modulus), by nth_rewrite 2 [← hdiv]; ring⟩

/-- XOR is addition in the quotient. -/
theorem elem_xor (a b : ℕ) : F.elem (a ^^^ b) = F.elem a + F.elem b := by
  simp [elem, toPoly_xor]

/-- `BinaryField.mul` is multiplication in the quotient. -/
theorem elem_mul (hF : F.WellFormed) (a b : ℕ) : F.elem (F.mul a b) = F.elem a * F.elem b := by
  rw [elem, toPoly_mul F hF, F.mk_modByMonic _, map_mul]; rfl

/-- `0` is zero in the quotient. -/
theorem elem_zero : F.elem 0 = 0 := by
  simp [elem, toPoly_zero]

/-- `1` is one in the quotient. -/
theorem elem_one : F.elem 1 = 1 := by
  simp [elem, toPoly_one]

/-- A bit `(a >>> i) % 2`, read in the quotient, is the bit as an element of `F₂`. -/
theorem elem_shiftRight_mod_two (a i : ℕ) :
    F.elem (a >>> i % 2) = algebraMap (ZMod 2) _ (bitF2 (a.testBit i)) := by
  -- The bit is `1` exactly when `testBit` holds, and `0` otherwise.
  cases h : a.testBit i
  · have h1 : a >>> i % 2 = 0 := by
      have := (shiftRight_mod_two_eq_one_iff a i).not.2 (by simp [h])
      omega
    simp [h1, elem_zero, bitF2]
  · rw [(shiftRight_mod_two_eq_one_iff a i).2 h]
    simp [elem_one, bitF2]

/-- An XOR fold over `0, …, n - 1`, read in the quotient, is a sum. -/
theorem elem_foldl_xor (g : ℕ → ℕ) (a n : ℕ) :
    F.elem ((List.range n).foldl (fun acc i => acc ^^^ g i) a) =
      F.elem a + ∑ i ∈ Finset.range n, F.elem (g i) := by
  -- Induction on `n`: the last step XORs in `g n`.
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, elem_xor, ih,
      Finset.sum_range_succ, add_assoc]

/-- `reduceBits` is `reduceWithin`. -/
theorem reduceBits_eq (hF : F.WellFormed) (fuel v : ℕ) :
    F.reduceBits fuel v = F.reduceWithin fuel v := by
  induction fuel generalizing v with
  | zero => rfl
  | succ fuel ih =>
    simp only [reduceBits, reduceWithin]
    split_ifs
    · rfl
    · rw [ih]
      congr 2
      exact toPoly_injective (by rw [toPoly_clmulBits _ _ _ hF.2, toPoly_clmul])

/-- `mulBits` on elements below `2^bits` is multiplication in the quotient, and stays below
`2^bits`. -/
theorem mulBits_spec (hF : F.WellFormed) {a b : ℕ} (ha : a < 2 ^ F.bits) (hb : b < 2 ^ F.bits) :
    F.mulBits a b < 2 ^ F.bits ∧ F.elem (F.mulBits a b) = F.elem a * F.elem b := by
  have hprod : clmulBits F.bits a b < 2 ^ (F.bits + F.bits) := by
    rw [lt_two_pow_iff_degree_lt, toPoly_clmulBits _ _ _ hb]
    exact lt_of_lt_of_le (degree_mul_lt_of_lt ((lt_two_pow_iff_degree_lt _ _).mp ha)
      ((lt_two_pow_iff_degree_lt _ _).mp hb)) (by exact_mod_cast (by omega))
  obtain ⟨hlt, q, hq⟩ := F.reduceWithin_spec hF F.bits _ hprod
  rw [mulBits, F.reduceBits_eq hF]
  refine ⟨hlt, ?_⟩
  have : F.elem (clmulBits F.bits a b) = F.elem (F.reduceWithin F.bits (clmulBits F.bits a b)) := by
    rw [elem, elem, hq, map_add, map_mul, AdjoinRoot.mk_self, mul_zero, add_zero]
  rw [← this, elem, toPoly_clmulBits _ _ _ hb, map_mul]; rfl

/-- `reduce` lands below `2^bits`. -/
theorem reduce_lt (hF : F.WellFormed) (v : ℕ) : F.reduce v < 2 ^ F.bits :=
  (F.reduceWithin_spec hF (v.log2 + 1) v
    (lt_of_lt_of_le Nat.lt_log2_self (Nat.pow_le_pow_right (by omega) (by omega)))).1

/-- The field product lands below `2^bits`. -/
theorem mul_lt (hF : F.WellFormed) (a b : ℕ) : F.mul a b < 2 ^ F.bits := F.reduce_lt hF _


/-- `squareIter k` raises to the power `2^k`. -/
theorem squareIter_spec (hF : F.WellFormed) (k : ℕ) {r : ℕ} (hr : r < 2 ^ F.bits) :
    F.squareIter k r < 2 ^ F.bits ∧ F.elem (F.squareIter k r) = F.elem r ^ 2 ^ k := by
  induction k generalizing r with
  | zero => exact ⟨hr, by simp [squareIter]⟩
  | succ k ih =>
    obtain ⟨h1, h2⟩ := F.mulBits_spec hF hr hr
    obtain ⟨h3, h4⟩ := ih h1
    refine ⟨h3, ?_⟩
    rw [squareIter, h4, h2, ← sq, ← pow_mul, ← pow_succ']

/-- The modulus as a number. -/
def modulusNat : ℕ := 2 ^ F.bits ^^^ F.low

/-- Two is the polynomial `x`. -/
theorem toPoly_two : toPoly 2 = X := by
  ext i; rw [coeff_toPoly, coeff_X]
  rcases i with _ | _ | i <;> simp [bitF2, Nat.testBit_succ]

/-- `modulusNat` is the modulus as a number. -/
theorem toPoly_modulusNat : toPoly F.modulusNat = F.modulus := by
  rw [modulusNat, toPoly_xor, modulus]
  congr 1
  rw [← Nat.one_shiftLeft, toPoly_shiftLeft, toPoly_one, mul_one]

/-- If `x^(2^n) = x` in the quotient (`squareIter n 2 = 2`), the modulus divides
`x^(2^n) - x`. -/
theorem dvd_of_squareIter (hF : F.WellFormed) (h2 : 2 < 2 ^ F.bits) (n : ℕ)
    (h : F.squareIter n 2 = 2) : F.modulus ∣ X ^ 2 ^ n - X := by
  have := (F.squareIter_spec hF n h2).2
  rw [h, elem, toPoly_two] at this
  rw [← AdjoinRoot.mk_eq_mk, map_pow]
  exact this.symm

/-- A Bézout certificate `u · modulus + v · (x^(2^m) mod modulus + x) = 1`, checked on numbers,
shows that the modulus is coprime to `x^(2^m) - x`. -/
theorem isCoprime_of_certificate (hF : F.WellFormed) (h2 : 2 < 2 ^ F.bits) (m u v fuel : ℕ)
    (hfuel1 : F.modulusNat < 2 ^ fuel) (hfuel2 : F.squareIter m 2 ^^^ 2 < 2 ^ fuel)
    (h : clmulBits fuel u F.modulusNat ^^^ clmulBits fuel v (F.squareIter m 2 ^^^ 2) = 1) :
    IsCoprime F.modulus (X ^ 2 ^ m - X) := by
  -- `R = x^(2^m) mod modulus` satisfies `x^(2^m) = R + modulus · Q`, so
  -- `x^(2^m) - x = (R + x) + modulus · Q`, and the certificate makes `R + x` coprime.
  have hc := congrArg toPoly h
  rw [toPoly_xor, toPoly_clmulBits _ _ _ hfuel1, toPoly_clmulBits _ _ _ hfuel2, toPoly_xor,
    toPoly_two, toPoly_modulusNat F, toPoly_one] at hc
  set R := toPoly (F.squareIter m 2)
  have hcop : IsCoprime F.modulus (R + X) := ⟨_, _, hc⟩
  have hR := (F.squareIter_spec hF m h2).2
  have hdiv : F.modulus ∣ R - X ^ 2 ^ m := by
    rw [← AdjoinRoot.mk_eq_mk, map_pow]
    simpa [elem, toPoly_two] using hR
  obtain ⟨Q, hQ⟩ := hdiv
  have hX : X ^ 2 ^ m - X = (R + X) + F.modulus * Q := by
    rw [← hQ, CharTwo.sub_eq_add, CharTwo.sub_eq_add,
      show R + X + (R + X ^ 2 ^ m) = (R + R) + (X ^ 2 ^ m + X) by ring,
      CharTwo.add_self_eq_zero, zero_add]
  rw [hX]
  exact hcop.add_mul_left_right Q

/-! ## Irreducibility -/

/-- The modulus has degree `bits`. -/
theorem natDegree_modulus (hF : F.WellFormed) : F.modulus.natDegree = F.bits :=
  natDegree_eq_of_degree_eq_some (F.degree_modulus hF)

/-- Rabin's test with numbers: if `x^(2^bits) = x` in the quotient and the modulus is coprime to
`x^(2^m) - x` for every proper divisor `m` of `bits`, the modulus is irreducible. -/
theorem irreducible_modulus_of (hF : F.WellFormed) (h2 : 2 < 2 ^ F.bits)
    (hdiv : F.squareIter F.bits 2 = 2)
    (hcop : ∀ m, m ∣ F.bits → m ≠ F.bits → IsCoprime F.modulus (X ^ 2 ^ m - X)) :
    Irreducible F.modulus := by
  rw [irreducible_iff_dvd_X_pow_card_pow_sub_X_and_isCoprime (by rw [F.natDegree_modulus hF]; exact hF.1),
    F.natDegree_modulus hF, Nat.card_zmod]
  exact ⟨F.dvd_of_squareIter hF h2 _ hdiv, hcop⟩

/-- Squaring `a + b` times is squaring `b` times, then `a` times. -/
theorem squareIter_add (a b r : ℕ) : F.squareIter (a + b) r = F.squareIter a (F.squareIter b r) := by
  -- Induction on `b`, peeling the first squaring.
  induction b generalizing r with
  | zero => rfl
  | succ b ih => exact ih (F.mulBits r r)

/-- **A chain of checkpoints**: if squaring `s` times takes each checkpoint `c k` to the next,
squaring `s · k` times takes `c 0` to `c k`. The kernel then checks one link at a time. -/
theorem squareIter_chain {s K : ℕ} {c : ℕ → ℕ} (h : ∀ k < K, F.squareIter s (c k) = c (k + 1)) :
    ∀ k ≤ K, F.squareIter (s * k) (c 0) = c k := by
  intro k hk
  induction k with
  | zero => rfl
  | succ k ih => rw [Nat.mul_succ, Nat.add_comm, squareIter_add, ih (by omega), h k (by omega)]

/-- **Rabin's test with the maximal divisors only**: it suffices that the modulus is coprime to
`x^(2^(n/p)) - x` for each prime `p ∣ n`, since every proper divisor `m` of `n` divides some
`n / p`, and then `x^(2^m) - x` divides `x^(2^(n/p)) - x`. -/
theorem irreducible_modulus_of_primes (hF : F.WellFormed) (h2 : 2 < 2 ^ F.bits)
    (hdiv : F.squareIter F.bits 2 = 2)
    (hcop : ∀ p, p.Prime → p ∣ F.bits → IsCoprime F.modulus (X ^ 2 ^ (F.bits / p) - X)) :
    Irreducible F.modulus := by
  refine irreducible_of_rabin (by rw [F.natDegree_modulus hF]; exact hF.1) ?_ ?_ <;>
    rw [F.natDegree_modulus hF]
  · exact F.dvd_of_squareIter hF h2 _ hdiv
  · exact hcop

/-- A Bézout certificate for `x^(2^m) - x`, with the fuel the bounds need. -/
theorem isCoprime_of_certificate' (hF : F.WellFormed) (h2 : 2 < 2 ^ F.bits) (m u v : ℕ)
    (h : clmulBits (F.bits + 1) u F.modulusNat ^^^
      clmulBits (F.bits + 1) v (F.squareIter m 2 ^^^ 2) = 1) :
    IsCoprime F.modulus (X ^ 2 ^ m - X) := by
  refine F.isCoprime_of_certificate hF h2 m u v (F.bits + 1) ?_ ?_ h
  · have hlt : 2 ^ F.bits < 2 ^ (F.bits + 1) := Nat.pow_lt_pow_right (by omega) (by omega)
    exact Nat.xor_lt_two_pow hlt (lt_trans hF.2 hlt)
  · exact lt_trans (Nat.xor_lt_two_pow (F.squareIter_spec hF m h2).1 h2)
      (Nat.pow_lt_pow_right (by omega) (by omega))

/-- The field with `2^bits` elements: `F₂[x] / (modulus)` has `2^bits` elements. -/
theorem natCard_quotient (hF : F.WellFormed) : Nat.card (AdjoinRoot F.modulus) = 2 ^ F.bits := by
  have := (AdjoinRoot.powerBasis' (F.modulus_monic hF)).finite
  rw [Module.natCard_eq_pow_finrank (K := ZMod 2),
    (AdjoinRoot.powerBasis' (F.modulus_monic hF)).finrank, Nat.card_zmod,
    AdjoinRoot.powerBasis'_dim, F.natDegree_modulus hF]

/-- Distinct numbers below `2^bits` are distinct elements of the quotient ring. -/
theorem elem_inj (hF : F.WellFormed) {a b : ℕ} (ha : a < 2 ^ F.bits) (hb : b < 2 ^ F.bits)
    (h : F.elem a = F.elem b) : a = b := by
  -- The modulus divides `toPoly (a ^^^ b)`, whose degree is below that of the modulus.
  rw [elem, elem, AdjoinRoot.mk_eq_mk, CharTwo.sub_eq_add, ← toPoly_xor] at h
  have hdeg : (toPoly (a ^^^ b)).degree < F.modulus.degree := by
    rw [F.degree_modulus hF]; exact degree_toPoly_lt (Nat.xor_lt_two_pow ha hb)
  have h0 := eq_zero_of_dvd_of_degree_lt h hdeg
  rw [← toPoly_zero] at h0
  have hx := congrArg (· ^^^ b) (toPoly_injective h0)
  simpa [Nat.xor_assoc] using hx

/-- On elements below `2^bits`, the executable product equals the kernel-friendly `mulBits`,
so a kernel computation with `mulBits` decides statements about `mul`. -/
theorem mul_eq_mulBits (hF : F.WellFormed) {a b : ℕ} (ha : a < 2 ^ F.bits)
    (hb : b < 2 ^ F.bits) : F.mul a b = F.mulBits a b := by
  -- Both are below `2^bits` and stand for the same element of the quotient.
  obtain ⟨hlt, he⟩ := F.mulBits_spec hF ha hb
  exact F.elem_inj hF (F.mul_lt hF a b) hlt (by rw [F.elem_mul hF, he])

/-- Numbers below `2^bits` correspond one to one with the elements of the quotient ring. -/
theorem elem_bijective (hF : F.WellFormed) :
    Function.Bijective fun a : Fin (2 ^ F.bits) => F.elem a := by
  have := (AdjoinRoot.powerBasis' (F.modulus_monic hF)).finite
  have : Finite (AdjoinRoot F.modulus) := Module.finite_of_finite (ZMod 2)
  refine Function.Injective.bijective_of_nat_card_le
    (fun a b h => Fin.ext (F.elem_inj hF a.2 b.2 h)) ?_
  rw [F.natCard_quotient hF, Nat.card_eq_fintype_card, Fintype.card_fin]

/-- With an irreducible modulus, the quotient ring is the Galois field with `2^bits` elements. -/
theorem nonempty_algEquiv_galoisField (hF : F.WellFormed) (hirr : Irreducible F.modulus) :
    letI := Fact.mk hirr
    Nonempty (AdjoinRoot F.modulus ≃ₐ[ZMod 2] GaloisField 2 F.bits) :=
  letI := Fact.mk hirr
  ⟨GaloisField.algEquivGaloisField (p := 2) (n := F.bits) (F.natCard_quotient hF)⟩

/-- **`BinaryField.pow` is exponentiation in the quotient.** -/
theorem elem_pow (hF : F.WellFormed) (a e : ℕ) : F.elem (F.pow a e) = F.elem a ^ e := by
  -- After `k` rounds of the loop, `r = a ^ (e mod 2^k)` and `c = a ^ (2^k)`.
  unfold pow
  simp only [Id.run, Std.Legacy.Range.forIn_eq_forIn_range', ite_pure_yield,
    List.forIn_pure_yield_eq_foldl, pure_bind, Std.Legacy.Range.size, Nat.sub_zero,
    Nat.add_sub_cancel, Nat.div_one]
  let step : ℕ × ℕ → ℕ → ℕ × ℕ := fun b i =>
    if e >>> i % 2 = 1 then (F.mul b.1 b.2, F.mul b.2 b.2) else (b.1, F.mul b.2 b.2)
  have key : ∀ n, F.elem ((List.range' 0 n).foldl step (1, a)).1 = F.elem a ^ (e % 2 ^ n) ∧
      F.elem ((List.range' 0 n).foldl step (1, a)).2 = F.elem a ^ 2 ^ n := by
    intro n
    induction n with
    | zero => simp [elem, toPoly_one, Nat.mod_one]
    | succ n ih =>
      rw [List.range'_concat, List.foldl_append, List.foldl_cons, List.foldl_nil]
      simp only [Nat.zero_add, Nat.one_mul]
      obtain ⟨h1, h2⟩ := ih
      have hmod : e % 2 ^ (n + 1) = e % 2 ^ n + (if e.testBit n then 2 ^ n else 0) := by
        rw [Nat.mod_pow_succ, Nat.testBit_eq_decide_div_mod_eq]
        rcases Nat.mod_two_eq_zero_or_one (e / 2 ^ n) with h | h <;> simp [h]
      by_cases hb : e >>> n % 2 = 1
      · simp only [step, hb, ↓reduceIte]
        rw [shiftRight_mod_two_eq_one_iff] at hb
        rw [elem_mul F hF, elem_mul F hF, h1, h2, hmod, ite_eq_left_of_eq_true _ _ (eq_true hb)]
        constructor <;> ring
      · simp only [step, hb, ↓reduceIte]
        rw [shiftRight_mod_two_eq_one_iff] at hb
        rw [elem_mul F hF, h1, h2, hmod, ite_eq_right_of_eq_false _ _ (eq_false hb), add_zero]
        constructor <;> ring
  change F.elem ((List.range' 0 (e.log2 + 1)).foldl step (1, a)).1 = _
  rw [(key _).1, Nat.mod_eq_of_lt Nat.lt_log2_self]

/-- **`BinaryField.inv` is the inverse in the field**, for an irreducible modulus and a
nonzero element. -/
theorem elem_mul_inv (hF : F.WellFormed) (hirr : Irreducible F.modulus) (a : ℕ)
    (ha : F.elem a ≠ 0) : F.elem a * F.elem (F.inv a) = 1 := by
  -- `inv a = a ^ (2^bits - 2)`, and every nonzero element of a field with `q` elements
  -- satisfies `x ^ (q - 1) = 1`.
  let := Fact.mk hirr
  have := (AdjoinRoot.powerBasis' (F.modulus_monic hF)).finite
  have : Finite (AdjoinRoot F.modulus) := Module.finite_of_finite (ZMod 2)
  let := Fintype.ofFinite (AdjoinRoot F.modulus)
  have hcard : Fintype.card (AdjoinRoot F.modulus) = 2 ^ F.bits := by
    rw [← Nat.card_eq_fintype_card, F.natCard_quotient hF]
  have h2 : 2 ≤ 2 ^ F.bits := by
    calc 2 = 2 ^ 1 := rfl
      _ ≤ 2 ^ F.bits := Nat.pow_le_pow_right (by omega) hF.1
  rw [inv, elem_pow F hF, ← pow_succ', show 2 ^ F.bits - 2 + 1 = 2 ^ F.bits - 1 by omega,
    ← hcard, FiniteField.pow_card_sub_one_eq_one _ ha]

end BinaryField

/-- The degree of a product is at most the sum of the factors' degree bounds. -/
theorem natDegree_prod_range_le (f : ℕ → Polynomial (ZMod 2)) (d : ℕ → ℕ)
    (hf : ∀ k, (f k).natDegree ≤ d k) (n : ℕ) :
    ((List.range n).map f).prod.natDegree ≤ ∑ k ∈ Finset.range n, d k := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.map_append, List.prod_append, Finset.sum_range_succ]
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
    exact (Polynomial.natDegree_mul_le).trans (Nat.add_le_add ih (hf n))

/-! ## Powers of two, small polynomials, and products of coprime divisors -/

/-- `2^k` is `x^k`. -/
theorem toPoly_two_pow (k : ℕ) : toPoly (2 ^ k) = X ^ k := by
  rw [← Nat.one_shiftLeft, toPoly_shiftLeft, toPoly_one, mul_one]

/-- The low `k` bits are the remainder modulo `x^k`. -/
theorem toPoly_mod_two_pow (a k : ℕ) : toPoly (a % 2 ^ k) = toPoly a %ₘ X ^ k := by
  have hm : (X ^ k : (ZMod 2)[X]).Monic := monic_X_pow k
  conv_rhs => rw [toPoly_split a k]
  rw [modByMonic_eq_of_dvd_sub hm (p₂ := toPoly (a % 2 ^ k)) ⟨toPoly (a >>> k), by ring⟩,
    (modByMonic_eq_self_iff hm).2]
  rw [degree_X_pow]
  exact degree_toPoly_lt (Nat.mod_lt _ (by positivity))

/-- A number below `2^n` has degree at most `n - 1`. -/
theorem natDegree_toPoly_le {a n : ℕ} (ha : a < 2 ^ n) : (toPoly a).natDegree ≤ n - 1 := by
  rw [natDegree_le_iff_coeff_eq_zero]
  intro N hN
  rw [coeff_toPoly, Nat.testBit_lt_two_pow (lt_of_lt_of_le ha
    (Nat.pow_le_pow_right (by omega) (by omega)))]
  rfl

/-- `3` is `x + 1`. -/
theorem toPoly_three : toPoly 3 = X + 1 := by
  rw [show (3 : ℕ) = 2 ^^^ 1 by rfl, toPoly_xor, BinaryField.toPoly_two, toPoly_one]

/-- `x` is irreducible. -/
theorem irreducible_toPoly_two : Irreducible (toPoly 2) := by
  rw [BinaryField.toPoly_two]; exact irreducible_X

/-- `x + 1` is irreducible. -/
theorem irreducible_toPoly_three : Irreducible (toPoly 3) := by
  rw [toPoly_three, ← C_1]; exact irreducible_of_degree_eq_one (degree_X_add_C _)

/-- Over `F_2`, substituting `x + 1` is an involution, so only zero becomes zero. -/
theorem eq_zero_of_comp_X_add_one {p : (ZMod 2)[X]} (h : p.comp (X + 1) = 0) : p = 0 := by
  have : (p.comp (X + 1)).comp (X + 1) = p := by
    rw [comp_assoc, add_comp, X_comp, one_comp, add_assoc, CharTwo.add_self_eq_zero, add_zero,
      comp_X]
  rw [← this, h, zero_comp]

/-- A product of pairwise coprime divisors divides. -/
theorem list_prod_dvd_of_pairwise {R : Type*} [CommRing R] :
    ∀ (L : List R), L.Pairwise IsCoprime → ∀ {C : R}, (∀ x ∈ L, x ∣ C) → L.prod ∣ C
  | [], _, _, _ => one_dvd _
  | x :: L, hL, C, h => by
    rw [List.pairwise_cons] at hL
    rw [List.prod_cons]
    have hco : IsCoprime x L.prod := by
      clear h
      induction L with
      | nil => exact isCoprime_one_right
      | cons y L ih =>
        rw [List.prod_cons]
        exact IsCoprime.mul_right (hL.1 y (by simp))
          (ih ⟨fun z hz => hL.1 z (by simp [hz]), (List.pairwise_cons.1 hL.2).2⟩)
    exact hco.mul_dvd (h x (by simp))
      (list_prod_dvd_of_pairwise L hL.2 fun y hy => h y (by simp [hy]))

end Assay
