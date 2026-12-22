/-
  Assay - machine-checked cryptographic reference specifications
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/hatter6822/Orbcrypt/blob/main/LICENSE
-/

module
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Words and arrays in executable bit code

Lemmas about the core data that executable models of bit-oriented references use: XOR and
shifts of `UInt64` words, reading the low bit of a word, loops in `Id`, and arrays built by
folds (appending one array per step, pushing one value per step) or changed by
`Array.modify`. Scheme models use them to prove what their word-level helpers compute.

## Main results

* `Assay.uint64_xor_shiftRight`, `uint64_xor_xor_shiftRight` — shifts distribute over XOR.
* `Assay.uint64_and_one_beq_one`, `uint64_xor_and_one_beq_one` — the low bit of a word, and of
  a XOR of words.
* `Assay.toUInt64_xor` — the low word of a XOR of naturals.
* `Assay.size_foldl_append`, `getElem!_foldl_append` — arrays appended one after the other.
* `Assay.foldl_push_append`, `getElem!_modify_eq_ite`, `list_sum_map_range`, `id_map_eq_pure`.
* `Assay.forIn_list_rel`, `forIn_range_rel` — loops in `Id` keep a relation between their
  states when their bodies do, so two runs of one loop on related states stay related.
-/

@[expose] public section

namespace Assay

open Finset

/-! ## Words -/

/-- Shifting distributes over XOR of words. -/
theorem uint64_xor_shiftRight (a b s : UInt64) : (a ^^^ b) >>> s = (a >>> s) ^^^ (b >>> s) := by
  apply UInt64.toBitVec_inj.1
  simp [BitVec.ushiftRight_xor_distrib]

/-- One folding step of `parity64` is XOR-linear. -/
theorem uint64_xor_xor_shiftRight (a b s : UInt64) :
    (a ^^^ b) ^^^ ((a ^^^ b) >>> s) = (a ^^^ (a >>> s)) ^^^ (b ^^^ (b >>> s)) := by
  rw [uint64_xor_shiftRight]
  apply UInt64.toBitVec_inj.1
  simp only [UInt64.toBitVec_xor]
  ac_rfl

/-- `w &&& 1 == 1` reads bit `0` of the word. -/
theorem uint64_and_one_beq_one (x : UInt64) : (x &&& 1 == 1) = x.toNat.testBit 0 := by
  have h : (x &&& 1 == 1) = ((x &&& 1).toNat == 1) := by
    rw [Bool.eq_iff_iff]
    simp only [beq_iff_eq]
    exact ⟨fun h => by rw [h]; rfl, fun h => UInt64.toNat_inj.1 (by rw [h]; rfl)⟩
  rw [h, UInt64.toNat_and, show UInt64.toNat 1 = 1 from rfl, Nat.and_one_is_mod, Nat.testBit_zero]
  cases h2 : x.toNat % 2 == 1 <;> simp_all

/-- The low bit of a XOR of words. -/
theorem uint64_xor_and_one_beq_one (a b : UInt64) :
    ((a ^^^ b) &&& 1 == 1) = ((a &&& 1 == 1) ^^ (b &&& 1 == 1)) := by
  rw [uint64_and_one_beq_one, uint64_and_one_beq_one, uint64_and_one_beq_one, UInt64.toNat_xor,
    Nat.testBit_xor]

/-- Reading the low word commutes with XOR. -/
theorem toUInt64_xor (m n : ℕ) : (m ^^^ n).toUInt64 = m.toUInt64 ^^^ n.toUInt64 := by
  apply UInt64.toNat_inj.1
  simp [UInt64.toNat_xor]

/-! ## Arrays and folds -/

/-- A map in `Id` is the function applied. -/
theorem id_map_eq_pure {α β : Type} (f : α → β) (x : Id α) : f <$> x = pure (f x.run) := rfl

/-- An entry of `Array.modify`. -/
theorem getElem!_modify_eq_ite (cols : Array ℕ) (a x : ℕ) (f : ℕ → ℕ) :
    (cols.modify a f)[x]! = if x = a ∧ a < cols.size then f cols[x]! else cols[x]! := by
  rw [Array.getElem!_eq_getD, Array.getD_eq_getD_getElem?, Array.getElem?_modify]
  by_cases hx : x < cols.size
  · rw [Array.getElem?_eq_getElem hx]
    by_cases h : x = a
    · subst h; simp [hx]
    · simp [Ne.symm h, h, hx]
  · rw [Array.getElem?_eq_none (by omega)]
    simp [Array.getElem!_eq_getD, Array.getD_eq_getD_getElem?,
      Array.getElem?_eq_none (by omega : cols.size ≤ x)]
    intro h; omega

/-- A sum along `List.range` is the sum over `Finset.range`. -/
theorem list_sum_map_range {M : Type*} [AddCommMonoid M] (f : ℕ → M) (n : ℕ) :
    ((List.range n).map f).sum = ∑ i ∈ range n, f i := by
  rw [Finset.sum_eq_multiset_sum]; rfl

/-- The arrays `A i`, `i < n`, one after the other. -/
theorem size_foldl_append {α : Type*} (A : ℕ → Array α) (n : ℕ) (acc : Array α) :
    ((List.range n).foldl (fun acc i => acc ++ A i) acc).size =
      acc.size + ∑ i ∈ range n, (A i).size := by
  induction n with
  | zero => simp
  | succ n ih => simp [List.range_succ, ih, sum_range_succ, add_assoc]

/-- Entry `d` of the `i`-th array, in the arrays one after the other. -/
theorem getElem!_foldl_append {α : Type*} [Inhabited α] (A : ℕ → Array α) (n : ℕ)
    (acc : Array α) (i : ℕ) (hi : i < n) (d : ℕ) (hd : d < (A i).size) :
    ((List.range n).foldl (fun acc i => acc ++ A i) acc)[acc.size + ∑ t ∈ range i, (A t).size +
      d]! =
      (A i)[d]! := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi | rfl
    · have hlt : acc.size + ∑ t ∈ range i, (A t).size + d <
          ((List.range n).foldl (fun acc i => acc ++ A i) acc).size := by
        rw [size_foldl_append]
        have := Finset.sum_range_succ (fun t => (A t).size) i
        have := Finset.sum_le_sum_of_subset (f := fun t => (A t).size)
          (Finset.range_subset_range.2 (show i + 1 ≤ n by omega))
        omega
      rw [Array.getElem!_eq_getD, Array.getD_eq_getD_getElem?, Array.getElem?_append_left hlt,
        ← Array.getD_eq_getD_getElem?, ← Array.getElem!_eq_getD, ih hi]
    · rw [Array.getElem!_eq_getD, Array.getD_eq_getD_getElem?, Array.getElem?_append_right
        (by rw [size_foldl_append]; omega), size_foldl_append, Nat.add_sub_cancel_left,
        ← Array.getD_eq_getD_getElem?, ← Array.getElem!_eq_getD]

/-- A fold that pushes one value and appends one array per step. -/
theorem foldl_push_append {α β : Type*} (f : ℕ → α) (g : ℕ → Array β) (l : List ℕ)
    (a : Array α) (b : Array β) :
    l.foldl (fun acc i => (acc.1.push (f i), acc.2 ++ g i)) (a, b) =
      (a ++ (l.map f).toArray, l.foldl (fun acc i => acc ++ g i) b) := by
  induction l generalizing a b with
  | nil => simp
  | cons x l ih =>
    simp only [List.foldl_cons, ih, List.map_cons, Prod.mk.injEq, and_true]
    apply Array.toList_inj.1; simp

/-- Two `ForInStep`s of the same kind whose values are related. -/
def ForInStep.Rel {α β : Type} (R : α → β → Prop) : ForInStep α → ForInStep β → Prop
  | .yield a, .yield b => R a b
  | .done a, .done b => R a b
  | _, _ => False

/-- Loops in `Id` keep a relation between their states when their bodies do. -/
theorem forIn_list_rel {α β : Type} (R : α → β → Prop) (l : List ℕ) (a : α) (b : β)
    (f : ℕ → α → Id (ForInStep α)) (g : ℕ → β → Id (ForInStep β)) (hab : R a b)
    (hfg : ∀ i ∈ l, ∀ x y, R x y → ForInStep.Rel R (f i x).run (g i y).run) :
    R (forIn l a f).run (forIn l b g).run := by
  -- One step at a time: each body yields or stops on both sides at once.
  induction l generalizing a b with
  | nil => simpa using hab
  | cons i l ih =>
    simp only [List.forIn_cons]
    have h := hfg i (by simp) a b hab
    change R (match (f i a).run with
        | ForInStep.done b => pure b
        | ForInStep.yield b => forIn l b f).run
      (match (g i b).run with
        | ForInStep.done b => pure b
        | ForInStep.yield b => forIn l b g).run
    revert h
    rcases (f i a).run with x | x <;> rcases (g i b).run with y | y <;>
      simp only [ForInStep.Rel, false_imp_iff]
    · exact id
    · exact fun hxy => ih x y hxy fun j hj => hfg j (List.mem_cons_of_mem _ hj)

/-- Loops over a range in `Id` keep a relation between their states when their bodies do. -/
theorem forIn_range_rel {α β : Type} (R : α → β → Prop) (n : ℕ) (a : α) (b : β)
    (f : ℕ → α → Id (ForInStep α)) (g : ℕ → β → Id (ForInStep β)) (hab : R a b)
    (hfg : ∀ i < n, ∀ x y, R x y → ForInStep.Rel R (f i x).run (g i y).run) :
    R (forIn [:n] a f).run (forIn [:n] b g).run := by
  -- A range is the list `range' 0 n`.
  simp only [Std.Legacy.Range.forIn_eq_forIn_range']
  exact forIn_list_rel R _ a b f g hab fun i hi x y hxy =>
    hfg i (by simp [List.mem_range'] at hi; omega) x y hxy

end Assay
