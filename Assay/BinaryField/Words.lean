/-
  Assay - machine-checked cryptographic reference specifications
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/hatter6822/Orbcrypt/blob/main/LICENSE
-/

module
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith

/-!
# Words and arrays in executable bit code

Lemmas about the core data that executable models of bit-oriented references use: XOR and
shifts of `UInt64` words and of bytes, reading the low bit of a word, loops in `Id`, folds over
lists, arrays read by index, and arrays built by folds (appending one array per step, pushing
one value per step), changed by `Array.modify` or concatenated from equal-length blocks.
Scheme models use them to prove what their word-level helpers compute.

## Main results

* `Assay.uint64_xor_shiftRight`, `uint64_xor_xor_shiftRight` — shifts distribute over XOR.
* `Assay.uint64_and_one_beq_one`, `uint64_xor_and_one_beq_one` — the low bit of a word, and of
  a XOR of words.
* `Assay.toUInt64_xor` — the low word of a XOR of naturals.
* `Assay.size_foldl_append`, `getElem!_foldl_append` — arrays appended one after the other.
* `Assay.foldl_push_append`, `getElem!_modify_eq_ite`, `list_sum_map_range`, `id_map_eq_pure`.
* `Assay.sum_map_range'`, `sum_map_range'_eq_sum_ite`, `sum_map_range'_succ_eq_sum_ite`,
  `sum_map_range'_zero` — sums along `List.range'` as finite sums, over an interval or `Fin d`;
  `sum_fin_mul_eq_sum_sum` — a sum over `Fin (k * o)` as a double sum.
* `Assay.forIn_list_rel`, `forIn_range_rel`, `forIn_range_from_rel` — loops in `Id` keep a
  relation between their states when their bodies do, so two runs of one loop on related states
  stay related.
* `Assay.foldl_and_iff`, `foldl_xor_init`, `foldl_xor_lt`, `foldl_xor_lt_of_mem`,
  `foldl_xor_split`, `foldl_xor_ite`, `foldl_bxor`, `foldl_xor_testBit`,
  `foldl_bxor_eq_of_nodup`, `foldl_two_pow_induction`, `foldl_check` — folds over lists.
* `Assay.foldl_set!_getElem!`, `foldl_set!_pair`, `forIn_id_invariant` — arrays updated entry by
  entry in a fold, and invariants of loops in `Id`.
* `Assay.testBit_foldl_or`, `testBit_foldl_or_if`, `foldl_or_two_pow_eq_xor`,
  `getElem?_filter_range`, `forall_mem_of_chunks` — OR folds, filtered ranges, chunked checks.
* `Assay.eq_of_basis_add` — a map additive under XOR is fixed below `2^n` by the powers of two.
* `Assay.testBit_foldl_setBits`, `foldl_setBits_lt`, `lt_two_pow_of_testBit`,
  `or_shiftLeft_eq_xor`, `xor_self_eq_zero_of`, `toUInt8_sum_bits` — bits of naturals and bytes.
* `Assay.set!_or_eq_modify`, `and_testBit_getElem!`, `foldl_range_getElem!`,
  `foldl_range_array_getElem!`, `foldl_push₂_getElem!`, `toList_eq_map_range` — arrays and the
  folds that build or read them.
* `Assay.getElem!_map_eq`, `getElem!_extract_eq`, `getElem!_append_eq`, `getElem!_push_lt`,
  `getElem!_eq_of_ext`, `eq_of_words`, `extract_append_mid`, `getElem!_lt_of_forall` — arrays read
  by index.
* `Assay.concatBlocks` — the concatenation of equal-length blocks, with its size
  (`size_concatBlocks`), its entries (`getElem!_concatBlocks`) and its blocks
  (`extract_concatBlocks`, `concatBlocks_extract`); `data_foldl_range_append` — a byte array
  appended block by block is that concatenation.
* `Assay.bitBlocks` — blocks of given bit widths concatenated from bit `0`, at offsets
  `bitBlockOff`: its bound (`bitBlocks_lt`), its bits (`testBit_bitBlocks`), XOR-linearity
  (`bitBlocks_xor`), the folds that build it (`bitBlocks_fold`, `bitBlocks_fold₂`), a single
  nonzero block (`bitBlocks_single`), the block of a position (`exists_bitBlockOff`), sums of
  widths (`sum_map_eq_bitBlockOff`, `foldl_add_eq_bitBlockOff`) and lists concatenated block by
  block (`getElem?_flatMap_bitBlockOff`, `length_flatMap_range`).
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

/-- A sum along `List.range' a n` is the sum over `i < n` of the terms at `a + i`. -/
theorem sum_map_range' {M : Type*} [AddCommMonoid M] (g : ℕ → M) (a n : ℕ) :
    ((List.range' a n).map g).sum = ∑ i ∈ range n, g (a + i) := by
  -- Peel the first index: `range' a (n + 1) = a :: range' (a + 1) n`.
  induction n generalizing a with
  | zero => simp
  | succ n ih =>
    rw [List.range'_succ, List.map_cons, List.sum_cons, ih, Finset.sum_range_succ']
    simp only [Nat.add_zero, add_comm]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    congr 1; omega

/-- A sum along `List.range' i (d - i)` is the sum over `k < d` of the terms with `i ≤ k`. -/
theorem sum_map_range'_eq_sum_ite {M : Type*} [AddCommMonoid M] (g : ℕ → M) (i d : ℕ) :
    ((List.range' i (d - i)).map g).sum = ∑ k : Fin d, if i ≤ k.val then g k else 0 := by
  -- Both are the sum over `Ico i d`.
  rw [sum_map_range', ← Finset.sum_Ico_eq_sum_range, Fin.sum_univ_eq_sum_range
    (fun k => if i ≤ k then g k else 0), ← Finset.sum_filter]
  congr 1
  ext k
  simp only [Finset.mem_Ico, Finset.mem_filter, Finset.mem_range]
  omega

/-- A sum along `List.range' 0 (i + 1)`, `i < d`, is the sum over `k < d` of the terms with
`k ≤ i`. -/
theorem sum_map_range'_succ_eq_sum_ite {M : Type*} [AddCommMonoid M] (g : ℕ → M) {i d : ℕ}
    (h : i < d) :
    ((List.range' 0 (i + 1)).map g).sum = ∑ k : Fin d, if k.val ≤ i then g k else 0 := by
  rw [sum_map_range', Fin.sum_univ_eq_sum_range (fun k => if k ≤ i then g k else 0),
    ← Finset.sum_filter]
  simp only [Nat.zero_add]
  congr 1
  ext k
  simp only [Finset.mem_range, Finset.mem_filter]
  omega

/-- A sum along `List.range' 0 d` is the sum over `Fin d`. -/
theorem sum_map_range'_zero {M : Type*} [AddCommMonoid M] (g : ℕ → M) (d : ℕ) :
    ((List.range' 0 d).map g).sum = ∑ k : Fin d, g k := by
  rw [sum_map_range', Fin.sum_univ_eq_sum_range]
  simp

/-- A sum over `r < k o` as a double sum over `i < k`, `c < o`, with `r = i o + c`. -/
theorem sum_fin_mul_eq_sum_sum {M : Type*} [AddCommMonoid M] (f : ℕ → M) (k o : ℕ) :
    ∑ r : Fin (k * o), f r.val = ∑ i : Fin k, ∑ c : Fin o, f (i.val * o + c.val) := by
  -- Both sides as sums over ranges; then induction on `k`, one block of `o` terms at a time.
  have hin : ∀ i : Fin k, ∑ c : Fin o, f (i.val * o + c.val) =
      ∑ c ∈ range o, f (i.val * o + c) :=
    fun i => Fin.sum_univ_eq_sum_range (fun c => f (i.val * o + c)) o
  rw [Fin.sum_univ_eq_sum_range f, Finset.sum_congr rfl fun i _ => hin i,
    Fin.sum_univ_eq_sum_range (fun i => ∑ c ∈ range o, f (i * o + c)) k]
  clear hin
  induction k with
  | zero => simp
  | succ k ih => rw [Nat.succ_mul, Finset.sum_range_add, ih, Finset.sum_range_succ]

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

/-! ## Loops -/

/-- Loops over `[m:n]` in `Id` keep a relation between their states when their bodies do. -/
theorem forIn_range_from_rel {α β : Type} (R : α → β → Prop) (m n : ℕ) (a : α) (b : β)
    (f : ℕ → α → Id (ForInStep α)) (g : ℕ → β → Id (ForInStep β)) (hab : R a b)
    (hfg : ∀ i, m ≤ i → i < n → ∀ x y, R x y → ForInStep.Rel R (f i x).run (g i y).run) :
    R (forIn [m:n] a f).run (forIn [m:n] b g).run := by
  -- A range is the list `range' m (n - m)`.
  simp only [Std.Legacy.Range.forIn_eq_forIn_range']
  exact forIn_list_rel R _ a b f g hab fun i hi x y hxy =>
    hfg i (by simp [List.mem_range'] at hi; omega) (by simp [List.mem_range'] at hi; omega) x y hxy

/-- `pure` in `Id` is the value. -/
theorem id_pure_eq {α : Type} (x : α) : (pure x : Id α) = x := rfl

/-! ## Conditionals and folds over lists -/

/-- A fold that conjoins two conditions on each element holds exactly when the start holds and
every element meets both. -/
theorem foldl_and_iff {α : Type} (A B : α → Prop) (l : List α) (z : Prop) :
    l.foldl (fun z x => (z ∧ A x) ∧ B x) z ↔ z ∧ ∀ x ∈ l, A x ∧ B x := by
  induction l generalizing z with
  | nil => simp
  | cons a l ih => rw [List.foldl_cons, ih]; simp [and_assoc]

/-- A fold of XORs from `a` is `a` XOR the fold from `0`. -/
theorem foldl_xor_init (f : ℕ → ℕ) (l : List ℕ) (a : ℕ) :
    l.foldl (fun x y => x ^^^ f y) a = a ^^^ l.foldl (fun x y => x ^^^ f y) 0 := by
  induction l generalizing a with
  | nil => simp
  | cons t l ih => rw [List.foldl_cons, List.foldl_cons, ih, ih (0 ^^^ f t), Nat.zero_xor,
      Nat.xor_assoc]

/-- A fold of XORs of reduced values stays reduced. -/
theorem foldl_xor_lt {N : ℕ} (g : ℕ → ℕ) (hg : ∀ i, g i < 2 ^ N) :
    ∀ (l : List ℕ) (a : ℕ), a < 2 ^ N → l.foldl (fun acc i => acc ^^^ g i) a < 2 ^ N
  | [], _, ha => ha
  | i :: l, _, ha => foldl_xor_lt g hg l _ (Nat.xor_lt_two_pow ha (hg i))

/-- The XOR of two bits is a bit. -/
theorem bit_xor_le {a b : ℕ} (ha : a ≤ 1) (hb : b ≤ 1) : a ^^^ b ≤ 1 := by
  interval_cases a <;> interval_cases b <;> decide

/-- `i / n` is `(i - 1) / n`, plus one when `n` divides `i`. -/
theorem div_eq_pred_div {n i : ℕ} (_hn : 0 < n) (hi : 1 ≤ i) :
    i / n = (i - 1) / n + if n ∣ i then 1 else 0 := by
  conv_lhs => rw [show i = (i - 1) + 1 by omega]
  rw [Nat.succ_div, show i - 1 + 1 = i by omega]

/-! ## Bytes -/

/-- The low bit of a byte, as a decision. -/
theorem uint8_and_one_ne_zero (y : UInt8) : (y &&& 1 != 0) = decide (y.toNat % 2 = 1) := by
  have : (y &&& 1).toNat = y.toNat % 2 := by simp [UInt8.toNat_and, Nat.and_one_is_mod]
  rcases Nat.mod_two_eq_zero_or_one y.toNat with h | h
  · have : y &&& 1 = 0 := UInt8.toNat_inj.1 (by simp [this, h])
    simp [this, h]
  · have : y &&& 1 ≠ 0 := fun h0 => by
      have := congrArg UInt8.toNat h0; simp_all
    simp [this, h]

/-- XOR cancellation: `b ⊕ ((a ⊕ b ⊕ c) ⊕ c) = a`. -/
theorem uint8_xor_xor_cancel_mid (a b c : UInt8) : b ^^^ ((a ^^^ b ^^^ c) ^^^ c) = a := by
  rw [UInt8.xor_assoc (a ^^^ b), UInt8.xor_self, UInt8.xor_zero, ← UInt8.xor_assoc,
    UInt8.xor_comm b a, UInt8.xor_assoc, UInt8.xor_self, UInt8.xor_zero]

/-- XOR cancellation: `(b ⊕ (a ⊕ c)) ⊕ b ⊕ c = a`. -/
theorem uint8_xor_xor_cancel_outer (a b c : UInt8) : (b ^^^ (a ^^^ c)) ^^^ b ^^^ c = a := by
  rw [UInt8.xor_comm b, UInt8.xor_assoc, UInt8.xor_assoc, ← UInt8.xor_assoc b b, UInt8.xor_self,
    UInt8.zero_xor, UInt8.xor_assoc, UInt8.xor_self, UInt8.xor_zero]

/-! ## Reading arrays by index -/

/-- An entry of a mapped array, in range or not. -/
theorem getElem!_map_eq {α β : Type} [Inhabited β] (a : Array α) (f : α → β) (i : ℕ) :
    (a.map f)[i]! = if h : i < a.size then f a[i] else default := by
  split_ifs with h
  · rw [getElem!_pos _ i (by simpa using h), Array.getElem_map]
  · rw [getElem!_neg _ i (by simpa using h)]

/-- Entry `k` of `(range n).map f` is `f k`. -/
theorem getElem!_map_range {α : Type} [Inhabited α] (f : ℕ → α) {n k : ℕ} (hk : k < n) :
    ((Array.range n).map f)[k]! = f k := by
  rw [getElem!_pos _ k (by simpa using hk), Array.getElem_map, Array.getElem_range]

/-- An entry of `(range n).map f`, in range or not. -/
theorem getElem!_map_range_eq {β : Type} [Inhabited β] (f : ℕ → β) (n i : ℕ) :
    ((Array.range n).map f)[i]! = if i < n then f i else default := by
  rw [getElem!_map_eq]; simp

/-- An entry of an extract, in range or not. -/
theorem getElem!_extract_eq {α : Type} [Inhabited α] (a : Array α) (b e i : ℕ) :
    (a.extract b e)[i]! = if b + i < e then a[b + i]! else default := by
  by_cases h1 : i < (a.extract b e).size
  · rw [getElem!_pos _ i h1, Array.getElem_extract]
    simp only [Array.size_extract] at h1
    rw [getElem!_pos _ _ (by omega)]; simp only [show b + i < e by omega, ite_true]
  · rw [getElem!_neg _ i h1]
    simp only [Array.size_extract, not_lt] at h1
    split_ifs with h2
    · rw [getElem!_neg _ _ (by omega)]
    · rfl

/-- An entry of an append, in range or not. -/
theorem getElem!_append_eq {α : Type} [Inhabited α] (a b : Array α) (i : ℕ) :
    (a ++ b)[i]! = if i < a.size then a[i]! else b[i - a.size]! := by
  split_ifs with h
  · rw [getElem!_pos (a ++ b) i (by simp; omega), Array.getElem_append_left h,
      getElem!_pos a i h]
  · by_cases h2 : i - a.size < b.size
    · rw [getElem!_pos (a ++ b) i (by simp; omega), Array.getElem_append_right (by omega),
        getElem!_pos b _ h2]
    · rw [getElem!_neg (a ++ b) i (by simp; omega), getElem!_neg b _ h2]

/-- `getElem!` of an append, below the left part's size, reads the left part. -/
theorem getElem!_append_lt {α : Type} [Inhabited α] {A B : Array α} {i : ℕ} (h : i < A.size) :
    (A ++ B)[i]! = A[i]! := by
  simp only [getElem!_def]; rw [Array.getElem?_append_left h]

/-- `getElem!` of an append, at or past the left part's size, reads the right part. -/
theorem getElem!_append_ge {α : Type} [Inhabited α] {A B : Array α} {i : ℕ} (h : A.size ≤ i) :
    (A ++ B)[i]! = B[i - A.size]! := by
  simp only [getElem!_def]; rw [Array.getElem?_append_right h]

/-- Pushing a value leaves the earlier entries unchanged. -/
theorem getElem!_push_lt {α : Type} [Inhabited α] {A : Array α} (a : α) {x : ℕ} (h : x < A.size) :
    (A.push a)[x]! = A[x]! := by
  rw [getElem!_pos _ x (by simp; omega), Array.getElem_push_lt h, ← getElem!_pos]

/-- The pushed value is at the old size. -/
theorem getElem!_push_size {α : Type} [Inhabited α] (A : Array α) (a : α) :
    (A.push a)[A.size]! = a := by
  rw [getElem!_pos _ A.size (by simp), Array.getElem_push_eq]

/-- Two arrays of naturals of the same size that agree under `getElem!` below it are equal. -/
theorem getElem!_eq_of_ext {a b : Array ℕ} (hs : a.size = b.size)
    (h : ∀ i < a.size, a[i]! = b[i]!) : a = b := by
  apply Array.ext hs
  intro i h1 h2
  have := h i h1
  rwa [getElem!_pos a i h1, getElem!_pos b i h2] at this

/-- Two arrays agree below word `N` if they agree on the first `n` words and each later word
agrees once the words before it do. -/
theorem eq_of_words {α : Type} [Inhabited α] {A B : Array α} {n N : ℕ}
    (h0 : ∀ x < 4 * n, A[x]! = B[x]!)
    (hstep : ∀ i, n ≤ i → i < N → (∀ x < 4 * i, A[x]! = B[x]!) →
      ∀ b < 4, A[4 * i + b]! = B[4 * i + b]!) :
    ∀ x < 4 * N, A[x]! = B[x]! := by
  -- Induction on `N`.
  induction N with
  | zero => intro x hx; omega
  | succ N ih =>
    have ih := ih fun i h1 h2 => hstep i h1 (by omega)
    intro x hx
    by_cases hxN : x < 4 * N
    · exact ih x hxN
    by_cases hN : N < n
    · exact h0 x (by omega)
    obtain ⟨b, hb, rfl⟩ : ∃ b < 4, x = 4 * N + b := ⟨x - 4 * N, by omega, by omega⟩
    exact hstep N (by omega) (by omega) ih b hb

/-- The middle part of a three-way append, extracted at its offset. -/
theorem extract_append_mid {α : Type} (A B C : Array α) {n : ℕ} (hn : A.size = n) :
    (A ++ B ++ C).extract n (n + B.size) = B := by
  subst hn
  apply Array.ext (by simp)
  intro i h1 h2
  simp only [Array.getElem_extract]
  rw [Array.getElem_append_left (by simp; omega), Array.getElem_append_right (by omega)]
  simp

/-- The right part of an append, extracted at its offset. -/
theorem extract_append_last {α : Type} (A B : Array α) {n : ℕ} (hn : A.size = n) :
    (A ++ B).extract n (n + B.size) = B := by
  have := extract_append_mid A B #[] hn
  rwa [Array.append_empty] at this

/-- An entry read from an array of values below `2^k` is below `2^k`. -/
theorem getElem!_lt_of_forall {a : Array ℕ} {k : ℕ} (h : ∀ x ∈ a, x < 2 ^ k) (i : ℕ) :
    a[i]! < 2 ^ k := by
  by_cases hi : i < a.size
  · rw [getElem!_pos a i hi]; exact h _ (Array.getElem_mem hi)
  · rw [getElem!_neg a i hi]; exact Nat.two_pow_pos k

/-! ## Arrays of equal-length blocks -/

/-- The concatenation `f 0 ++ f 1 ++ … ++ f (n - 1)`. -/
def concatBlocks {α : Type} (f : ℕ → Array α) : ℕ → Array α
  | 0 => #[]
  | n + 1 => concatBlocks f n ++ f n

/-- The size of `concatBlocks` of blocks of size `b`. -/
theorem size_concatBlocks {α : Type} {f : ℕ → Array α} {b : ℕ} (h : ∀ q, (f q).size = b) (n : ℕ) :
    (concatBlocks f n).size = b * n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [concatBlocks, ih, h, Nat.mul_succ]

/-- `concatBlocks` reads only its first `n` blocks. -/
theorem concatBlocks_congr {α : Type} {f g : ℕ → Array α} {n : ℕ} (h : ∀ q < n, f q = g q) :
    concatBlocks f n = concatBlocks g n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [concatBlocks, concatBlocks, ih fun q hq => h q (by omega), h n (by omega)]

/-- `size_concatBlocks` when only the first `n` blocks have size `b`. -/
theorem size_concatBlocks_of {α : Type} {f : ℕ → Array α} {b n : ℕ} (h : ∀ q < n, (f q).size = b) :
    (concatBlocks f n).size = b * n := by
  -- Induction on the number of blocks, one block of size `b` per step.
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [concatBlocks, Array.size_append, ih fun q hq => h q (by omega), h n (by omega),
      Nat.mul_succ]

/-- Entry `i` of block `q` of `concatBlocks`. -/
theorem getElem!_concatBlocks {α : Type} [Inhabited α] {f : ℕ → Array α} {b : ℕ}
    (h : ∀ q, (f q).size = b) {n q i : ℕ}
    (hq : q < n) (hi : i < b) : (concatBlocks f n)[b * q + i]! = (f q)[i]! := by
  induction n with
  | zero => omega
  | succ n ih =>
    simp only [concatBlocks, getElem!_def]
    rcases Nat.lt_succ_iff_lt_or_eq.1 hq with hq | rfl
    · rw [Array.getElem?_append_left (by rw [size_concatBlocks h]; nlinarith)]
      have := ih hq
      simpa only [getElem!_def] using this
    · rw [Array.getElem?_append_right (by rw [size_concatBlocks h]; exact Nat.le_add_right _ _),
        size_concatBlocks h, Nat.add_sub_cancel_left]

/-- `getElem!_concatBlocks` when only the first `n` blocks have size `b`. -/
theorem getElem!_concatBlocks_of {α : Type} [Inhabited α] {f : ℕ → Array α} {b n q i : ℕ}
    (h : ∀ q < n, (f q).size = b)
    (hq : q < n) (hi : i < b) : (concatBlocks f n)[b * q + i]! = (f q)[i]! := by
  -- Pad the blocks past `n`.
  have hc := concatBlocks_congr (n := n) (f := f)
    (g := fun q => if q < n then f q else Array.replicate b default) fun q hq => by simp [hq]
  rw [hc, getElem!_concatBlocks (fun q => by by_cases hq : q < n <;> simp [hq, h]) hq hi]
  simp [hq]

/-- Block `q` of `concatBlocks`, extracted. -/
theorem extract_concatBlocks {α : Type} [Inhabited α] {f : ℕ → Array α} {b : ℕ}
    (h : ∀ q, (f q).size = b) {n q : ℕ}
    (hq : q < n) : (concatBlocks f n).extract (b * q) (b * q + b) = f q := by
  have hle : b * q + b ≤ b * n := by
    rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ hq
  apply Array.ext (by simp [size_concatBlocks h, h]; omega)
  intro i h1 h2
  rw [h] at h2
  rw [Array.getElem_extract, ← getElem!_pos, ← getElem!_pos (f q) i, getElem!_concatBlocks h hq h2]


/-- Consecutive four-entry words of `E` concatenate to its prefix. -/
theorem concatBlocks_extract {α : Type} (E : Array α) {n : ℕ} (hn : 4 * n ≤ E.size) :
    concatBlocks (fun i => E.extract (4 * i) (4 * i + 4)) n = E.extract 0 (4 * n) := by
  induction n with
  | zero => simp [concatBlocks]
  | succ n ih =>
    rw [concatBlocks, ih (by omega), Array.extract_append_extract]
    congr 1; omega

/-! ## Byte arrays built by folds -/

/-- Appending blocks to `a` in a fold over `range n` appends their concatenation. -/
theorem data_foldl_append (g : ℕ → ByteArray) (a : ByteArray) (n : ℕ) :
    ((List.range n).foldl (fun acc i => acc ++ g i) a).data =
      a.data ++ concatBlocks (fun i => (g i).data) n := by
  induction n with
  | zero => simp [concatBlocks]
  | succ n ih => rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil,
      ByteArray.data_append, ih, concatBlocks, Array.append_assoc]

/-- A fold that appends to `a` appends to `a` what the same fold appends to the empty array. -/
theorem data_foldl_append_list {α : Type} (g : α → ByteArray) (l : List α) (a : ByteArray) :
    (l.foldl (fun acc b => acc ++ g b) a).data =
      a.data ++ (l.foldl (fun acc b => acc ++ g b) ByteArray.empty).data := by
  induction l generalizing a with
  | nil => exact Array.append_empty.symm
  | cons b l ih =>
    rw [List.foldl_cons, List.foldl_cons, ih, ih (ByteArray.empty ++ g b), ByteArray.data_append,
      ByteArray.data_append, show ByteArray.empty.data = #[] from rfl, Array.empty_append,
      Array.append_assoc]

/-- Appending blocks to the empty array in a fold over `range n` gives their concatenation. -/
theorem data_foldl_range_append (g : ℕ → ByteArray) (n : ℕ) :
    ((List.range n).foldl (fun acc i => acc ++ g i) ByteArray.empty).data =
      concatBlocks (fun i => (g i).data) n := by
  rw [data_foldl_append, show ByteArray.empty.data = #[] from rfl, Array.empty_append]

/-! ## Entries of arrays -/

/-- An entry of the array of a function on `range n`: the function's value inside the range, the
default outside. -/
theorem getElem!_toArray_map_range {α : Type} [Inhabited α] (n : ℕ) (f : ℕ → α) (c : ℕ) :
    ((List.range n).map f).toArray[c]! = if c < n then f c else default := by
  by_cases hc : c < n
  · rw [getElem!_pos _ _ (by simpa using hc)]
    simp [hc]
  · rw [getElem!_neg _ _ (by simpa using hc)]
    simp [hc]

/-- Setting an entry to `v` keeps every entry that already was `v`. -/
theorem getElem!_set!_of_eq {α : Type} [Inhabited α] {s : Array α} {c : ℕ} (j : ℕ) {v : α}
    (h : s[c]! = v) : (s.set! j v)[c]! = v := by
  by_cases hcj : c = j
  · subst hcj
    by_cases hb : c < s.size
    · exact Array.getElem!_set!_self _ _ _ hb
    · simp only [Array.set!, Array.setIfInBounds, hb, dite_false]
      exact h
  · rw [Array.getElem!_set!_ne _ _ _ _ (Ne.symm hcj)]
    exact h

/-! ## Folds of bits and arrays -/

/-- Setting entry `k` to itself or `v` is modifying it by `· ||| v`. -/
theorem set!_or_eq_modify (a : Array ℕ) (k v : ℕ) :
    a.set! k (a[k]! ||| v) = a.modify k (· ||| v) := by
  unfold Array.modify Array.modifyM
  by_cases h : k < a.size
  · simp [h, Array.set!, Array.setIfInBounds]
  · simp [h, Array.set!, Array.setIfInBounds]

/-- Bit `g` of the number that sets bit `i < n` where `P i` holds is `g < n ∧ P g`. -/
theorem testBit_foldl_setBits (P : ℕ → Bool) (n g : ℕ) :
    ((List.range n).foldl (fun acc i => if P i then acc ||| 1 <<< i else acc) 0).testBit g =
      (decide (g < n) && P g) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    split_ifs with h
    · rw [Nat.testBit_or, ih, Nat.testBit_shiftLeft]
      by_cases hj : g = n
      · subst hj; simp [h]
      · rcases Nat.lt_or_gt_of_ne hj with hlt | hgt
        · have h1 : ¬ n ≤ g := by omega
          have h2 : g < n + 1 := by omega
          simp [hlt, h1, h2]
        · have h1 : ¬ g < n := by omega
          have h2 : ¬ g < n + 1 := by omega
          have h3 : Nat.testBit 1 (g - n) = false :=
            Nat.testBit_lt_two_pow (lt_of_lt_of_le (by decide : 1 < 2 ^ 1)
              (Nat.pow_le_pow_right (by omega) (by omega)))
          simp [h1, h2, h3]
    · rw [ih]
      by_cases hj : g = n
      · subst hj; simp [h]
      · have : (decide (g < n + 1)) = decide (g < n) := by
          by_cases hj' : g < n <;> simp [hj'] <;> omega
        rw [this]

/-- A fold that conjoins tests along the iterates of `g`: the conjunction of the tests at the
iterates, and the last iterate. -/
theorem foldl_check (f : ℕ → ℕ → Bool) (g : ℕ → ℕ) (n : ℕ) (b : Bool) (c : ℕ) :
    (List.range n).foldl (fun (s : Bool × ℕ) i => (s.1 && f i s.2, g s.2)) (b, c) =
      (b && (List.range n).all fun i => f i (g^[i] c), g^[n] c) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.foldl_append, ih, List.foldl_cons, List.foldl_nil, List.all_append,
      Function.iterate_succ_apply']
    simp [Bool.and_assoc]

/-- A fold over the indices of a list, reading its entries, is the fold over the list. -/
theorem foldl_range_getElem! {α : Type} (F : α → ℕ → α) (l : List ℕ) (init : α) :
    (List.range l.length).foldl (fun s k => F s l[k]!) init = l.foldl F init := by
  induction l using List.reverseRecOn generalizing init with
  | nil => simp
  | append_singleton l x ih =>
    rw [List.length_append, List.length_singleton, List.range_succ, List.foldl_append,
      List.foldl_append]
    rw [List.foldl_ext (fun s k => F s (l ++ [x])[k]!) (fun s k => F s l[k]!) init
      (fun s k hk => by
        rw [List.mem_range] at hk
        simp [List.getElem!_eq_getElem?_getD, List.getElem?_append_left hk])]
    rw [ih]
    simp [List.getElem!_eq_getElem?_getD]

/-- A fold over the indices of an array, reading its entries, is the fold over the array. -/
theorem foldl_range_array_getElem! {α : Type} (F : α → ℕ → α) (arr : Array ℕ) (init : α) :
    (List.range arr.size).foldl (fun s k => F s arr[k]!) init = arr.foldl F init := by
  rw [← Array.foldl_toList, ← Array.length_toList]
  rw [← foldl_range_getElem! F arr.toList init]
  apply List.foldl_ext
  intro s k hk
  simp [Array.getElem!_eq_getD, List.getElem!_eq_getElem?_getD, Array.getD_eq_getD_getElem?]

/-- Below `2^off`, or-ing a block shifted to `off` is an exclusive or. -/
theorem or_shiftLeft_eq_xor {v off : ℕ} (hv : v < 2 ^ off) (y : ℕ) :
    v ||| (y <<< off) = v ^^^ (y <<< off) := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_or, Nat.testBit_xor, Nat.testBit_shiftLeft]
  by_cases hi : off ≤ i
  · rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le hv (Nat.pow_le_pow_right (by omega) hi))]
    simp
  · simp [hi]

/-- A number whose set bits are below `n` is below `2^n`. -/
theorem lt_two_pow_of_testBit {x n : ℕ} (h : ∀ i, x.testBit i = true → i < n) : x < 2 ^ n :=
  Nat.lt_pow_two_of_testBit x fun i hi => by
    cases hx : x.testBit i
    · rfl
    · exact absurd (h i hx) (by omega)

/-- Out of an array's bounds `arr[r]!` is `0`, so the bound test may be dropped. -/
theorem and_testBit_getElem! (arr : Array ℕ) (r g : ℕ) :
    (decide (r < arr.size) && arr[r]!.testBit g) = arr[r]!.testBit g := by
  by_cases h : r < arr.size
  · simp [h]
  · simp [h]

/-- A property of the accumulator kept by every exclusive or with a `2^b` holds after the fold. -/
theorem foldl_two_pow_induction (P : ℕ → Prop) (L : List ℕ) (a : ℕ) (h0 : P a)
    (hstep : ∀ x b, b ∈ L → P x → P (x ^^^ 2 ^ b)) :
    P (L.foldl (fun acc b => acc ^^^ 2 ^ b) a) := by
  induction L generalizing a with
  | nil => exact h0
  | cons b L ih =>
    exact ih _ (hstep a b (by simp) h0) (fun x b' hb' hx => hstep x b' (by simp [hb']) hx)

/-- A number equal to its exclusive or with itself is zero. -/
theorem xor_self_eq_zero_of {x : ℕ} (h : x = x ^^^ x) : x = 0 := by rwa [Nat.xor_self] at h

/-- A fold of exclusive ors from `acc` is `acc` plus the fold from `false`. -/
theorem foldl_bxor (g : ℕ → Bool) (L : List ℕ) (acc : Bool) :
    L.foldl (fun a b => a ^^ g b) acc = (acc ^^ L.foldl (fun a b => a ^^ g b) false) := by
  induction L generalizing acc with
  | nil => simp
  | cons b L ih =>
    simp only [List.foldl_cons, ih (acc ^^ g b), ih (false ^^ g b)]; cases acc <;> simp

/-- Bit `r` of an exclusive or of `C b` over a list is the exclusive or of their bits `r`. -/
theorem foldl_xor_testBit (C : ℕ → ℕ) (L : List ℕ) (a r : ℕ) :
    (L.foldl (fun acc b => acc ^^^ C b) a).testBit r =
      (a.testBit r ^^ L.foldl (fun acc b => acc ^^ (C b).testBit r) false) := by
  induction L generalizing a with
  | nil => simp
  | cons b L ih =>
    simp only [List.foldl_cons, ih, Nat.testBit_xor]
    rw [foldl_bxor _ L (false ^^ _)]
    cases a.testBit r <;> simp

/-- Over a list without duplicates, the exclusive or of the tests `b = j` is membership of `j`. -/
theorem foldl_bxor_eq_of_nodup {L : List ℕ} (hL : L.Nodup) (j : ℕ) :
    L.foldl (fun acc b => acc ^^ decide (b = j)) false = decide (j ∈ L) := by
  induction L with
  | nil => simp
  | cons b L ih =>
    rw [List.foldl_cons, foldl_bxor, ih hL.of_cons]
    have hb := (List.nodup_cons.1 hL).1
    by_cases h : b = j
    · subst h; simp [hb]
    · simp [h, Ne.symm h]

/-- Two arrays pushed by one fold: their entries. -/
theorem foldl_push₂_getElem! {f g : ℕ → ℕ} (n : ℕ) {m : ℕ} (hm : m < n) :
    ((List.range n).foldl (fun (b : Array ℕ × Array ℕ) a => (b.1.push (f a), b.2.push (g a)))
      (#[], #[])).1[m]! = f m ∧
    ((List.range n).foldl (fun (b : Array ℕ × Array ℕ) a => (b.1.push (f a), b.2.push (g a)))
      (#[], #[])).2[m]! = g m := by
  have h : ∀ n, (List.range n).foldl
      (fun (b : Array ℕ × Array ℕ) a => (b.1.push (f a), b.2.push (g a)))
      (#[], #[]) = (((List.range n).map f).toArray, ((List.range n).map g).toArray) := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [List.range_succ, List.foldl_append, ih]
      simp [List.map_append]
  rw [h]
  simp [hm]

/-- XOR-folding a fixed value under a condition is the value under the condition's parity. -/
theorem foldl_xor_ite (P : ℕ → Bool) (U : ℕ) (L : List ℕ) :
    L.foldl (fun acc r => acc ^^^ (if P r then U else 0)) 0 =
      if L.foldl (fun a r => a ^^ P r) false then U else 0 := by
  suffices h : ∀ (a : ℕ) (b : Bool), (a = if b then U else 0) →
      L.foldl (fun acc r => acc ^^^ (if P r then U else 0)) a =
        if L.foldl (fun a r => a ^^ P r) b then U else 0 from h 0 false rfl
  induction L with
  | nil => intro a b h; exact h
  | cons r L ih =>
    intro a b h
    apply ih
    subst h
    cases b <;> cases hP : P r <;> simp [hP]

/-- An XOR fold of a sum of terms is the XOR of the two folds. -/
theorem foldl_xor_split (f g : ℕ → ℕ) (L : List ℕ) :
    L.foldl (fun acc d => acc ^^^ (f d ^^^ g d)) 0 =
      L.foldl (fun acc d => acc ^^^ f d) 0 ^^^ L.foldl (fun acc d => acc ^^^ g d) 0 := by
  suffices h : ∀ a b, L.foldl (fun acc d => acc ^^^ (f d ^^^ g d)) (a ^^^ b) =
      L.foldl (fun acc d => acc ^^^ f d) a ^^^ L.foldl (fun acc d => acc ^^^ g d) b by
    simpa using h 0 0
  induction L with
  | nil => simp
  | cons d L ih =>
    intro a b
    simp only [List.foldl_cons]
    rw [← ih]
    congr 1; ac_rfl

/-- An array's list is its entries over `range size`. -/
theorem toList_eq_map_range (a : Array ℕ) : a.toList = (List.range a.size).map (a[·]!) := by
  apply List.ext_getElem (by simp)
  intro i h1 h2
  simp only [List.getElem_map, List.getElem_range, Array.getElem_toList]
  rw [getElem!_pos a i (by simpa using h1)]

/-- An XOR fold of values below `2 ^ n` stays below `2 ^ n`. -/
theorem foldl_xor_lt_of_mem {f : ℕ → ℕ} {n : ℕ} (L : List ℕ) (hf : ∀ i ∈ L, f i < 2 ^ n) {a : ℕ}
    (ha : a < 2 ^ n) : L.foldl (fun acc i => acc ^^^ f i) a < 2 ^ n := by
  induction L generalizing a with
  | nil => exact ha
  | cons i L ih =>
    exact ih (fun j hj => hf j (List.mem_cons_of_mem _ hj))
      (Nat.xor_lt_two_pow ha (hf i List.mem_cons_self))


/-- Setting the bits below `n` that `P` selects gives a number below `2^n`. -/
theorem foldl_setBits_lt (P : ℕ → Bool) (n : ℕ) :
    (List.range n).foldl (fun acc i => if P i then acc ||| 1 <<< i else acc) 0 < 2 ^ n :=
  lt_two_pow_of_testBit fun i hi => by
    rw [testBit_foldl_setBits, Bool.and_eq_true, decide_eq_true_iff] at hi; exact hi.1

/-- A byte is the sum of its bits times their powers of two. -/
theorem toUInt8_sum_bits : ∀ b : UInt8,
    (∑ k : Fin 8, (b.toNat >>> (k : ℕ)) % 2 * 2 ^ (k : ℕ)).toUInt8 = b := by
  decide +kernel

/-! ## Concatenated bit blocks -/

/-- The offset of block `n`: the widths of the blocks before it. -/
def bitBlockOff (w : ℕ → ℕ) (n : ℕ) : ℕ := ∑ t ∈ range n, w t

/-- Blocks `F 0, …, F (n-1)` of widths `w`, concatenated from bit `0`. -/
def bitBlocks (w F : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | n + 1 => bitBlocks w F n ^^^ (F n <<< bitBlockOff w n)

/-- Blocks below their widths concatenate to a number below `2 ^ bitBlockOff w n`. -/
theorem bitBlocks_lt {w F : ℕ → ℕ} {n : ℕ} (hF : ∀ t < n, F t < 2 ^ w t) :
    bitBlocks w F n < 2 ^ bitBlockOff w n := by
  induction n with
  | zero => simp [bitBlocks, bitBlockOff]
  | succ n ih =>
    have h1 := ih fun t ht => hF t (by omega)
    have h2 := hF n (by omega)
    rw [bitBlocks, show bitBlockOff w (n + 1) = bitBlockOff w n + w n by
      simp [bitBlockOff, sum_range_succ]]
    apply Nat.xor_lt_two_pow
    · exact lt_of_lt_of_le h1 (Nat.pow_le_pow_right (by omega) (by omega))
    · rw [Nat.shiftLeft_eq, pow_add, mul_comm (2 ^ bitBlockOff w n)]
      exact Nat.mul_lt_mul_of_pos_right h2 (by positivity)

/-- `bitBlocks` is XOR-linear in its blocks. -/
theorem bitBlocks_xor (w F G : ℕ → ℕ) (n : ℕ) :
    bitBlocks w (fun k => F k ^^^ G k) n = bitBlocks w F n ^^^ bitBlocks w G n := by
  induction n with
  | zero => simp [bitBlocks]
  | succ n ih =>
    simp only [bitBlocks, ih, Nat.shiftLeft_xor_distrib]
    ac_rfl

/-- `bitBlocks` depends only on the first `n` blocks. -/
theorem bitBlocks_congr {w F G : ℕ → ℕ} {n : ℕ} (h : ∀ k < n, F k = G k) :
    bitBlocks w F n = bitBlocks w G n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [bitBlocks, ih fun k hk => h k (by omega), h n (by omega)]

/-- Bit `d` of block `k` of a concatenation is bit `d` of `F k`. -/
theorem testBit_bitBlocks {w F : ℕ → ℕ} {n : ℕ} (hF : ∀ t < n, F t < 2 ^ w t) {k d : ℕ}
    (hk : k < n) (hd : d < w k) :
    (bitBlocks w F n).testBit (bitBlockOff w k + d) = (F k).testBit d := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [bitBlocks, Nat.testBit_xor, Nat.testBit_shiftLeft]
    rcases Nat.lt_or_ge k n with hkn | hkn
    · rw [ih (fun t ht => hF t (by omega)) hkn]
      have : bitBlockOff w k + d < bitBlockOff w n := by
        have : bitBlockOff w (k + 1) ≤ bitBlockOff w n := sum_le_sum_of_subset (by
          intro x; simp only [mem_range]; omega)
        simp only [bitBlockOff, sum_range_succ] at this ⊢; omega
      simp [show ¬ bitBlockOff w n ≤ bitBlockOff w k + d by omega]
    · obtain rfl : k = n := by omega
      have h1 := bitBlocks_lt (w := w) (F := F) (n := k) (fun t ht => hF t (by omega))
      rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le h1 (Nat.pow_le_pow_right (by omega) (by omega)))]
      simp [show bitBlockOff w k + d - bitBlockOff w k = d by omega]

/-- A concatenation is its first block followed by the shifted others. -/
theorem bitBlocks_cons (w F : ℕ → ℕ) (n : ℕ) :
    bitBlocks w F (n + 1) =
      F 0 ^^^ (bitBlocks (fun k => w (k + 1)) (fun k => F (k + 1)) n <<< w 0) := by
  induction n with
  | zero => simp [bitBlocks, bitBlockOff]
  | succ n ih =>
    rw [bitBlocks, ih, bitBlocks, Nat.shiftLeft_xor_distrib, Nat.xor_assoc, ← Nat.shiftLeft_add]
    congr 3
    simp only [bitBlockOff, sum_range_succ']

/-- A fold that ORs each block in at a running offset computes `bitBlocks`. -/
theorem bitBlocks_fold (w : ℕ → ℕ) (G : ℕ → ℕ → ℕ) (n : ℕ) (hG : ∀ t < n, ∀ o, G t o < 2 ^ w t) :
    (List.range n).foldl (fun (b : ℕ × ℕ) a => (b.1 ||| G a b.2 <<< b.2, b.2 + w a)) (0, 0) =
      (bitBlocks w (fun k => G k (bitBlockOff w k)) n, bitBlockOff w n) := by
  induction n with
  | zero => simp [bitBlocks, bitBlockOff]
  | succ n ih =>
    rw [List.range_succ, List.foldl_append, ih fun t ht => hG t (by omega), List.foldl_cons,
      List.foldl_nil, or_shiftLeft_eq_xor (bitBlocks_lt fun t ht => hG t (by omega) _)]
    simp [bitBlocks, bitBlockOff, sum_range_succ]

/-- Two concatenations built by one fold, with a running offset. -/
theorem bitBlocks_fold₂ (w : ℕ → ℕ) (A B : ℕ → ℕ → ℕ) (n : ℕ)
    (hA : ∀ t < n, ∀ o, A t o < 2 ^ w t) (hB : ∀ t < n, ∀ o, B t o < 2 ^ w t) :
    (List.range n).foldl (fun (b : ℕ × ℕ × ℕ) a =>
        (b.1 ||| A a b.2.2 <<< b.2.2, b.2.1 ||| B a b.2.2 <<< b.2.2, b.2.2 + w a)) (0, 0, 0) =
      (bitBlocks w (fun k => A k (bitBlockOff w k)) n,
        bitBlocks w (fun k => B k (bitBlockOff w k)) n, bitBlockOff w n) := by
  induction n with
  | zero => simp [bitBlocks, bitBlockOff]
  | succ n ih =>
    rw [List.range_succ, List.foldl_append, ih (fun t ht => hA t (by omega))
      (fun t ht => hB t (by omega)), List.foldl_cons, List.foldl_nil,
      or_shiftLeft_eq_xor (bitBlocks_lt fun t ht => hA t (by omega) _),
      or_shiftLeft_eq_xor (bitBlocks_lt fun t ht => hB t (by omega) _)]
    simp [bitBlocks, bitBlockOff, sum_range_succ]

/-- Offsets depend only on the widths before them. -/
theorem bitBlockOff_congr {w w' : ℕ → ℕ} {n : ℕ} (h : ∀ k < n, w k = w' k) {k : ℕ} (hk : k ≤ n) :
    bitBlockOff w k = bitBlockOff w' k :=
  sum_congr rfl fun t ht => h t (by rw [mem_range] at ht; omega)

/-- Concatenations depend only on the first `n` widths. -/
theorem bitBlocks_congr_w {w w' F : ℕ → ℕ} {n : ℕ} (h : ∀ k < n, w k = w' k) :
    bitBlocks w F n = bitBlocks w' F n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [bitBlocks, ih fun k hk => h k (by omega), bitBlockOff_congr h (Nat.le_succ n)]


/-- A running sum of widths `f m` over a list is the offset after all its blocks. -/
theorem foldl_add_eq_bitBlockOff (f : ℕ → ℕ) (l : List ℕ) (a : ℕ) :
    l.foldl (fun o m => o + f m) a = a + bitBlockOff (fun i => f l[i]!) l.length := by
  induction l generalizing a with
  | nil => simp [bitBlockOff]
  | cons x l ih =>
    rw [List.foldl_cons, ih, List.length_cons]
    simp only [bitBlockOff, Finset.sum_range_succ', List.getElem!_cons_succ,
      List.getElem!_cons_zero]
    omega

/-- A sum of widths `f m` over a list is the offset after all its blocks. -/
theorem sum_map_eq_bitBlockOff (f : ℕ → ℕ) :
    ∀ l : List ℕ, (l.map f).sum = bitBlockOff (fun i => f l[i]!) l.length
  | [] => by simp [bitBlockOff]
  | x :: l => by
    rw [List.map_cons, List.sum_cons, sum_map_eq_bitBlockOff f l, List.length_cons]
    simp only [bitBlockOff, Finset.sum_range_succ', List.getElem!_cons_succ,
      List.getElem!_cons_zero]
    omega

/-- Entry `b` of block `k` of a concatenation of lists of lengths `f m`, one per entry `m` of
`l`. -/
theorem getElem?_flatMap_bitBlockOff (f : ℕ → ℕ) (g : ℕ → ℕ → ℕ) :
    ∀ (l : List ℕ) {k b : ℕ}, k < l.length → b < f l[k]! →
      (l.flatMap fun m => (List.range (f m)).map (g m))[bitBlockOff (fun i => f l[i]!) k + b]? =
        some (g l[k]! b)
  | [], _, _, hk, _ => absurd hk (by simp)
  | x :: l, 0, b, _, hb => by
    simp only [List.getElem!_cons_zero] at hb ⊢
    simp only [bitBlockOff, Finset.range_zero, Finset.sum_empty, Nat.zero_add, List.flatMap_cons]
    rw [List.getElem?_append_left (by simpa using hb)]
    simp [hb]
  | x :: l, k + 1, b, hk, hb => by
    simp only [List.getElem!_cons_succ] at hb ⊢
    have ih := getElem?_flatMap_bitBlockOff f g l (by simpa using hk) hb
    have hoff : bitBlockOff (fun i => f (x :: l)[i]!) (k + 1) =
        f x + bitBlockOff (fun i => f l[i]!) k := by
      simp only [bitBlockOff, Finset.sum_range_succ', List.getElem!_cons_succ,
        List.getElem!_cons_zero]
      omega
    rw [hoff, List.flatMap_cons, List.getElem?_append_right (by simp; omega)]
    simpa [Nat.add_assoc] using ih

/-- A concatenation of lists of lengths `f m`, one per entry `m` of `l`, has the total width. -/
theorem length_flatMap_range (f : ℕ → ℕ) (g : ℕ → ℕ → ℕ) (l : List ℕ) :
    (l.flatMap fun m => (List.range (f m)).map (g m)).length =
      bitBlockOff (fun i => f l[i]!) l.length := by
  rw [List.length_flatMap, ← sum_map_eq_bitBlockOff]
  simp

/-- A position below the total width lies in some block. -/
theorem exists_bitBlockOff (w : ℕ → ℕ) {n j : ℕ} (hj : j < bitBlockOff w n) :
    ∃ k < n, ∃ b < w k, j = bitBlockOff w k + b := by
  induction n with
  | zero => simp [bitBlockOff] at hj
  | succ n ih =>
    by_cases h : j < bitBlockOff w n
    · obtain ⟨k, hk, b, hb, rfl⟩ := ih h
      exact ⟨k, by omega, b, hb, rfl⟩
    · refine ⟨n, by omega, j - bitBlockOff w n, ?_, by omega⟩
      simp only [bitBlockOff, Finset.sum_range_succ] at hj h ⊢
      omega

/-- A concatenation with one nonzero block is that block, shifted to its offset. -/
theorem bitBlocks_single (w : ℕ → ℕ) {n k : ℕ} (hk : k < n) (x : ℕ) :
    bitBlocks w (fun i => if i = k then x else 0) n = x <<< bitBlockOff w k := by
  -- The blocks below `k` are zero, block `k` is `x`, and the blocks above are zero.
  have h0 : ∀ m, m ≤ k → bitBlocks w (fun i => if i = k then x else 0) m = 0 := by
    intro m hm
    induction m with
    | zero => rfl
    | succ m ihm =>
      rw [bitBlocks, ihm (by omega)]
      simp only [show ¬ m = k from by omega, ↓reduceIte, Nat.zero_shiftLeft, Nat.xor_zero]
  induction n with
  | zero => omega
  | succ n ih =>
    rw [bitBlocks]
    by_cases h : k < n
    · rw [ih h]
      simp only [show ¬ n = k from by omega, ↓reduceIte, Nat.zero_shiftLeft, Nat.xor_zero]
    · obtain rfl : k = n := by omega
      simp only [↓reduceIte]
      rw [h0 k le_rfl, Nat.zero_xor]

/-! ## Folds that set bits and entries, filtered ranges, and maps additive under XOR -/

/-- Shifting an XOR fold of powers of two shifts every exponent. -/
theorem shiftLeft_foldl_two_pow (k : ℕ) : ∀ (L : List ℕ) (a : ℕ),
    (L.foldl (fun acc b => acc ^^^ 2 ^ b) a) <<< k =
      L.foldl (fun acc b => acc ^^^ 2 ^ (b + k)) (a <<< k)
  | [], _ => rfl
  | b :: L, a => by
    rw [List.foldl_cons, shiftLeft_foldl_two_pow k L, List.foldl_cons, Nat.shiftLeft_xor_distrib,
      Nat.shiftLeft_eq (2 ^ b), ← pow_add]

/-- Writing an entry back unchanged leaves the array as it was. -/
theorem set!_getElem!_self {α : Type*} [Inhabited α] (a : Array α) (r : ℕ) :
    a.set! r a[r]! = a := by
  by_cases hr : r < a.size
  · rw [getElem!_pos a r hr]; simp [Array.setIfInBounds, hr]
  · simp [Array.setIfInBounds, hr]

/-- Writing one entry twice keeps the second value. -/
theorem set!_set!_self {α : Type*} (a : Array α) (r : ℕ) (v w : α) :
    (a.set! r v).set! r w = a.set! r w :=
  Array.setIfInBounds_setIfInBounds ..

/-- A loop in `Id` that always continues is a left fold. -/
theorem forIn_id_yield_eq_foldl {α β : Type*} (l : List α) (f : α → β → β) (init : β) :
    forIn (m := Id) l init (fun a b => ForInStep.yield (f a b)) =
      l.foldl (fun b a => f a b) init :=
  List.forIn_pure_yield_eq_foldl ..

/-- Updating the entries listed in `L` (without repeats), each from its old value: an entry
reads its update when it is listed and in range, else its old value. -/
theorem foldl_set!_getElem! (F : ℕ → ℕ → ℕ) :
    ∀ (L : List ℕ), L.Nodup → ∀ (a : Array ℕ) (i : ℕ),
    (L.foldl (fun a r => a.set! r (F r a[r]!)) a)[i]! =
      if i ∈ L ∧ i < a.size then F i a[i]! else a[i]!
  | [], _, a, i => by simp
  | r :: L, hL, a, i => by
    rw [List.nodup_cons] at hL
    rw [List.foldl_cons, foldl_set!_getElem! F L hL.2, Array.size_set!]
    by_cases hir : i = r
    · subst hir
      by_cases hs : i < a.size
      · rw [Array.getElem!_set!_self _ _ _ hs]; simp [hL.1, hs]
      · simp [hL.1, hs, Array.setIfInBounds]
    · rw [Array.getElem!_set!_ne _ _ _ _ (Ne.symm hir)]
      simp [hir]

/-- Updating entries in a fold keeps the size. -/
theorem foldl_set!_size (F : ℕ → ℕ → ℕ) : ∀ (L : List ℕ) (a : Array ℕ),
    (L.foldl (fun a r => a.set! r (F r a[r]!)) a).size = a.size
  | [], a => rfl
  | r :: L, a => by rw [List.foldl_cons, foldl_set!_size F L, Array.size_set!]

/-- A fold updating two arrays at the same indices is two folds. -/
theorem foldl_set!_pair (F G : ℕ → ℕ → ℕ) : ∀ (L : List ℕ) (a b : Array ℕ),
    L.foldl (fun (s : Array ℕ × Array ℕ) r =>
        (s.1.set! r (F r s.1[r]!), s.2.set! r (G r s.2[r]!)))
      (a, b) = (L.foldl (fun a r => a.set! r (F r a[r]!)) a,
        L.foldl (fun b r => b.set! r (G r b[r]!)) b)
  | [], a, b => rfl
  | r :: L, a, b => by rw [List.foldl_cons, foldl_set!_pair F G L]; rfl

/-- Setting bit `i` for every listed `i` satisfying `P`: bit `k` is set when it was, or when
`k` is listed and satisfies `P`. -/
theorem testBit_foldl_or_if (P : ℕ → Prop) [DecidablePred P] (k : ℕ) :
    ∀ (L : List ℕ) (a : ℕ),
    (L.foldl (fun acc i => if P i then acc ||| 1 <<< i else acc) a).testBit k =
      (a.testBit k || decide (k ∈ L ∧ P k))
  | [], a => by simp
  | i :: L, a => by
    rw [List.foldl_cons, testBit_foldl_or_if P k L]
    by_cases hP : P i
    · simp only [hP, ↓reduceIte, Nat.testBit_or, Nat.one_shiftLeft, Nat.testBit_two_pow,
        List.mem_cons]
      by_cases hik : i = k
      · subst hik; simp [hP]
      · simp [hik, Ne.symm hik]
    · simp only [hP, ↓reduceIte, List.mem_cons]
      by_cases hik : i = k
      · subst hik; simp [hP]
      · simp [Ne.symm hik]

/-- A conditional XOR fold of values below `2^n` stays below `2^n`. -/
theorem foldl_ite_xor_lt {n : ℕ} (B : ℕ → Bool) (v : ℕ → ℕ) : ∀ (L : List ℕ),
    (∀ i ∈ L, B i = false → v i < 2 ^ n) → ∀ a, a < 2 ^ n →
      L.foldl (fun nr i => if B i then nr else nr ^^^ v i) a < 2 ^ n
  | [], _, _, ha => ha
  | i :: L, h, a, ha => by
    rw [List.foldl_cons]
    apply foldl_ite_xor_lt B v L (fun j hj => h j (by simp [hj]))
    cases hB : B i
    · simp only [Bool.false_eq_true, ↓reduceIte]
      exact Nat.xor_lt_two_pow ha (h i (by simp) hB)
    · simpa using ha

/-- An OR fold has bit `k` when the start or some listed number does. -/
theorem testBit_foldl_or {k : ℕ} : ∀ (L : List ℕ) (a : ℕ),
    (L.foldl (· ||| ·) a).testBit k = (a.testBit k || L.any (·.testBit k))
  | [], a => by simp
  | x :: L, a => by
    rw [List.foldl_cons, testBit_foldl_or L, Nat.testBit_or, List.any_cons, Bool.or_assoc]

/-- Setting distinct bits that are clear is flipping them: OR is XOR here. -/
theorem foldl_or_two_pow_eq_xor (σ : ℕ → ℕ) : ∀ (L : List ℕ), (L.map σ).Nodup → ∀ a,
    (∀ i ∈ L, a.testBit (σ i) = false) →
      L.foldl (fun nr i => nr ||| 1 <<< σ i) a = L.foldl (fun nr i => nr ^^^ 1 <<< σ i) a
  | [], _, _, _ => rfl
  | i :: L, hnd, a, ha => by
    rw [List.map_cons, List.nodup_cons] at hnd
    have hor : a ||| 1 <<< σ i = a ^^^ 1 <<< σ i := by
      apply Nat.eq_of_testBit_eq
      intro k
      rw [Nat.testBit_or, Nat.testBit_xor, Nat.one_shiftLeft, Nat.testBit_two_pow]
      by_cases hk : σ i = k
      · subst hk; simp [ha i (by simp)]
      · simp [hk]
    rw [List.foldl_cons, List.foldl_cons, hor]
    apply foldl_or_two_pow_eq_xor σ L hnd.2
    intro j hj
    rw [Nat.testBit_xor, ha j (by simp [hj]), Nat.one_shiftLeft, Nat.testBit_two_pow]
    have : σ i ≠ σ j := fun h => hnd.1 (h ▸ List.mem_map_of_mem hj)
    simp [this]

/-- Counting kept indices: a kept index is counted before every later one. -/
theorem length_filter_range_lt {P : ℕ → Bool} {i j : ℕ} (hP : P i = true) (hij : i < j) :
    ((List.range i).filter P).length < ((List.range j).filter P).length := by
  have h1 : ((List.range (i + 1)).filter P).length = ((List.range i).filter P).length + 1 := by
    rw [List.range_succ, List.filter_append]; simp [hP]
  have h2 : ((List.range (i + 1)).filter P).length ≤ ((List.range j).filter P).length := by
    apply List.Sublist.length_le
    apply List.Sublist.filter
    have := List.range_add (n := i + 1) (m := j - (i + 1))
    rw [show i + 1 + (j - (i + 1)) = j by omega] at this
    rw [this]
    exact List.sublist_append_left _ _
  omega

/-- The kept indices below `n`, in order: a kept index `i` sits at the position given by the
number of kept indices below it. -/
theorem getElem?_filter_range {P : ℕ → Bool} {i n : ℕ} (hP : P i = true) (hi : i < n) :
    ((List.range n).filter P)[((List.range i).filter P).length]? = some i := by
  have := List.range_add (n := i + 1) (m := n - (i + 1))
  rw [show i + 1 + (n - (i + 1)) = n by omega] at this
  rw [this, List.range_succ, List.filter_append, List.filter_append]
  simp [hP]

/-- A set bit of a number below `2^n` is below `n`. -/
theorem lt_of_testBit_of_lt_two_pow {x i n : ℕ} (hx : x < 2 ^ n) (h : x.testBit i = true) :
    i < n := by
  by_contra hi
  rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le hx (Nat.pow_le_pow_right (by omega)
    (by omega : n ≤ i)))] at h
  exact absurd h (by simp)

/-- A loop in `Id` keeps an invariant that every step keeps, whether it continues or stops. -/
theorem forIn_id_invariant {α β : Type*} (P : β → Prop) :
    ∀ (l : List α) (init : β) (f : α → β → Id (ForInStep β)), P init →
      (∀ x ∈ l, ∀ s, P s → P (Id.run (f x s)).value) → P (Id.run (forIn l init f))
  | [], init, f, h0, _ => h0
  | x :: l, init, f, h0, hs => by
    rw [List.forIn_cons]
    have h1 := hs x List.mem_cons_self init h0
    simp only [Id.run, bind] at h1 ⊢
    cases hfx : f x init with
    | done b => rw [hfx] at h1; exact h1
    | yield b =>
      rw [hfx] at h1
      exact forIn_id_invariant P l b f h1 fun y hy s hs' => hs y (List.mem_cons_of_mem _ hy) s hs'

/-- A list with at most one nonzero entry sums to zero or to one of its entries. -/
theorem sum_eq_zero_or_mem_of_filter_length_le_one :
    ∀ (l : List ℕ), (l.filter (· ≠ 0)).length ≤ 1 → l.sum = 0 ∨ l.sum ∈ l
  | [], _ => Or.inl rfl
  | x :: t, h => by
    by_cases hx : x = 0
    · subst hx
      simp only [List.filter_cons, ne_eq, not_true_eq_false, decide_false] at h
      rcases sum_eq_zero_or_mem_of_filter_length_le_one t (by simpa using h) with h' | h'
      · left; simpa using h'
      · right; simp [h']
    · simp only [List.filter_cons, ne_eq, hx, not_false_eq_true, decide_true, ite_true,
        List.length_cons] at h
      have ht : (t.filter fun x => decide ¬x = 0) = [] := List.eq_nil_of_length_eq_zero (by omega)
      have hsum : t.sum = 0 := by
        rw [List.sum_eq_zero_iff]
        intro y hy
        by_contra hy0
        have : y ∈ t.filter fun x => decide ¬x = 0 :=
          List.mem_filter.2 ⟨hy, by simpa using hy0⟩
        rw [ht] at this
        simp at this
      right; simp [hsum]

/-- A property of every element of a list, checked chunk by chunk: the `n` chunks of `c`
elements cover a list of at most `c * n` elements. -/
theorem forall_mem_of_chunks {α : Type*} {P : α → Prop} (l : List α) {c : ℕ} (hc : 0 < c)
    (n : ℕ)
    (h : ∀ k < n, ∀ q ∈ (l.drop (c * k)).take c, P q) (hl : l.length ≤ c * n) :
    ∀ q ∈ l, P q := by
  intro q hq
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hq
  have hdiv : c * (i / c) ≤ i := Nat.mul_div_le i c
  have hmod : i - c * (i / c) < c := by rw [← Nat.mod_eq_sub_mul_div]; exact Nat.mod_lt i hc
  have hk : i / c < n := by
    rw [Nat.div_lt_iff_lt_mul hc]; rw [Nat.mul_comm] at hl; omega
  apply h (i / c) hk
  have : ((l.drop (c * (i / c))).take c)[i - c * (i / c)]'(by simp; omega) = l[i] := by
    simp only [List.getElem_take, List.getElem_drop]; congr 1; omega
  rw [← this]; exact List.getElem_mem _

/-- An additive map out of numbers under exclusive or is determined below `2^n` by its values
on the powers of two below `2^n`. -/
theorem eq_of_basis_add {M : Type*} [AddCommGroup M] (φ ψ : ℕ → M)
    (hφ : ∀ x y, φ (x ^^^ y) = φ x + φ y) (hψ : ∀ x y, ψ (x ^^^ y) = ψ x + ψ y)
    {n c : ℕ}
    (h : ∀ j < n, φ (2 ^ j) = ψ (2 ^ j)) (hc : c < 2 ^ n) : φ c = ψ c := by
  -- Induction on `n`: below `2^(n+1)`, `c` is `c - 2^n` XOR `2^n` or already below `2^n`.
  have h0 : ∀ χ : ℕ → M, (∀ x y, χ (x ^^^ y) = χ x + χ y) → χ 0 = 0 := by
    intro χ hχ
    have := hχ 0 0; rw [Nat.xor_self] at this; exact add_eq_left.mp this.symm
  induction n generalizing c with
  | zero =>
    obtain rfl : c = 0 := by omega
    rw [h0 φ hφ, h0 ψ hψ]
  | succ n ih =>
    by_cases hlt : c < 2 ^ n
    · exact ih (fun j hj => h j (by omega)) hlt
    · have hpow : 2 ^ (n + 1) = 2 ^ n + 2 ^ n := by rw [pow_succ]; omega
      have hd : c - 2 ^ n < 2 ^ n := by omega
      have hc' : c = (c - 2 ^ n) ^^^ 2 ^ n := by
        have h1 : (c - 2 ^ n) ||| 2 ^ n = (c - 2 ^ n) ^^^ 2 ^ n := by
          simpa [Nat.one_shiftLeft] using or_shiftLeft_eq_xor hd 1
        have h2 : 2 ^ n + (c - 2 ^ n) = 2 ^ n ||| (c - 2 ^ n) := by
          simpa using Nat.two_pow_add_eq_or_of_lt hd 1
        rw [← h1, Nat.or_comm, ← h2]; omega
      rw [hc', hφ, hψ, ih (fun j hj => h j (by omega)) hd, h n (by omega)]

/-- Setting the entries at positions `P i`, for `i ∈ l`, to `true`: an entry is set when it was,
or when it is in range and one of those positions; the size does not change. -/
theorem getElem!_foldl_set!_true (P : ℕ → ℕ) :
    ∀ (l : List ℕ) (s : Array Bool) (c : ℕ),
      ((l.foldl (fun s i => s.set! (P i) true) s)[c]! = true ↔
        s[c]! = true ∨ (c < s.size ∧ ∃ i ∈ l, c = P i)) ∧
      (l.foldl (fun s i => s.set! (P i) true) s).size = s.size
  | [], s, c => by simp
  | i :: l, s, c => by
    rw [List.foldl_cons]
    obtain ⟨h1, h2⟩ := getElem!_foldl_set!_true P l (s.set! (P i) true) c
    rw [Array.size_set!] at h1 h2
    refine ⟨?_, h2⟩
    rw [h1]
    by_cases hc : c = P i
    · subst hc
      by_cases hs : P i < s.size
      · rw [Array.getElem!_set!_self _ _ _ hs]; simp [hs]
      · simp only [Array.set!, Array.setIfInBounds, hs, ↓reduceDIte]
        rw [getElem!_neg s _ hs]; simp
    · rw [Array.getElem!_set!_ne _ _ _ _ (Ne.symm hc)]
      simp only [List.mem_cons]
      constructor
      · rintro (h | ⟨hcs, j, hj, rfl⟩)
        · exact Or.inl h
        · exact Or.inr ⟨hcs, j, Or.inr hj, rfl⟩
      · rintro (h | ⟨hcs, j, rfl | hj, rfl⟩)
        · exact Or.inl h
        · exact absurd rfl hc
        · exact Or.inr ⟨hcs, j, hj, rfl⟩

/-- The `filterMap` of `0, …, n - 1` has one entry for each index that maps to some value. -/
theorem length_filterMap_range' {β : Type*} (g : ℕ → Option β) :
    ∀ n, ((List.range' 0 n).filterMap g).length =
      ∑ r ∈ range n, if (g r).isSome then 1 else 0
  | 0 => rfl
  | n + 1 => by
    rw [List.range'_concat, List.filterMap_append, List.length_append,
      length_filterMap_range' g n, Finset.sum_range_succ, Nat.zero_add]
    congr 1
    cases hg : g n <;> simp [hg]

/-- A sum over `0, …, 2n` is the term at `0` plus the pairs `2i + 1, 2i + 2` for `i < n` (in
heap order, the root and the children of the first `n` nodes). -/
theorem sum_range_two_mul_add_one {M : Type*} [AddCommMonoid M] (f : ℕ → M) :
    ∀ n, ∑ β ∈ range (2 * n + 1), f β =
      f 0 + ∑ i ∈ range n, (f (2 * i + 1) + f (2 * i + 2))
  | 0 => by simp
  | n + 1 => by
    rw [show 2 * (n + 1) + 1 = 2 * n + 1 + 1 + 1 by omega, Finset.sum_range_succ,
      Finset.sum_range_succ, sum_range_two_mul_add_one f n, Finset.sum_range_succ]
    simp only [add_assoc]


/-- The number of marked entries among the first `n` of a Boolean array. -/
def markSum (n : ℕ) (s : Array Bool) : ℕ := ∑ β ∈ range n, if s[β]! then 1 else 0

/-- Marking an entry adds at most one marked entry. -/
theorem markSum_set!_le (n : ℕ) (s : Array Bool) (j : ℕ) :
    markSum n (s.set! j true) ≤ markSum n s + 1 := by
  -- Pointwise, the new marks are the old ones plus at most entry `j`.
  unfold markSum
  calc ∑ β ∈ range n, (if (s.set! j true)[β]! then 1 else 0)
      ≤ ∑ β ∈ range n, ((if s[β]! then 1 else 0) + if β = j then 1 else 0) := by
        refine Finset.sum_le_sum fun β _ => ?_
        by_cases hβ : β = j
        · subst hβ; split_ifs <;> simp_all
        · rw [Array.getElem!_set!_ne _ _ _ _ (Ne.symm hβ)]; simp [hβ]
    _ ≤ ∑ β ∈ range n, (if s[β]! then 1 else 0) + 1 := by
        rw [Finset.sum_add_distrib, Finset.sum_ite_eq']
        split_ifs <;> omega

/-- **Marks of a tree in heap order, counted**: for marks closed upwards (a marked node's parent
`(β - 1) / 2` is marked) and downwards on the first `n` nodes (a marked node has a marked child),
with the root marked, the nodes `i < n` with exactly one marked child, plus twice the marked
nodes in `n, …, 2n`, number the marked nodes in `0, …, 2n` plus one: each marked node but the
root is a marked node's child. -/
theorem oneMarkedChild_add_two_mul_markSum (n : ℕ) (s : Array Bool)
    (hpc : ∀ β : ℕ, s[β]! = true → 0 < β → s[(β - 1) / 2]! = true)
    (hcc : ∀ i < n, s[i]! = true → s[2 * i + 1]! = true ∨ s[2 * i + 2]! = true)
    (hroot : s[0]! = true) :
    (∑ i ∈ range n, if (s[2 * i + 1]! != s[2 * i + 2]!) = true then 1 else 0) +
        2 * ∑ β ∈ Ico n (2 * n + 1), (if s[β]! then 1 else 0) =
      markSum (2 * n + 1) s + 1 := by
  -- Each internal node's marked children, plus one if exactly one is marked, are twice its mark.
  have hnode : ∀ i < n, ((if s[2 * i + 1]! then 1 else 0) + (if s[2 * i + 2]! then 1 else 0)) +
      (if (s[2 * i + 1]! != s[2 * i + 2]!) = true then 1 else 0) =
        2 * (if s[i]! then 1 else 0) := by
    intro i hi
    have h1 : s[2 * i + 1]! = true → s[i]! = true := fun h => by
      have := hpc _ h (by omega); rwa [show (2 * i + 1 - 1) / 2 = i by omega] at this
    have h2 : s[2 * i + 2]! = true → s[i]! = true := fun h => by
      have := hpc _ h (by omega); rwa [show (2 * i + 2 - 1) / 2 = i by omega] at this
    have h3 := hcc i hi
    cases ha : s[2 * i + 1]! <;> cases hb : s[2 * i + 2]! <;> cases hc : s[i]! <;> simp_all
  have hsplit := Finset.sum_range_add_sum_Ico (fun β => if s[β]! then 1 else 0)
    (show n ≤ 2 * n + 1 by omega)
  have hch := sum_range_two_mul_add_one (fun β => if s[β]! then 1 else 0) n
  have hsum := Finset.sum_congr rfl fun i hi => hnode i (Finset.mem_range.1 hi)
  rw [Finset.sum_add_distrib, ← Finset.mul_sum] at hsum
  unfold markSum
  simp only [hroot, ite_true] at hch
  omega

end Assay
