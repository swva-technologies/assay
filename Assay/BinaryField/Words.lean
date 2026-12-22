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
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith

/-!
# Words and arrays in executable bit code

Lemmas about the core data that executable models of bit-oriented references use: XOR and
shifts of `UInt64` words and of bytes, reading the low bit of a word, loops in `Id`, folds over
lists, arrays read by index, and arrays built by folds (appending one array per step, pushing
one value per step), changed by `Array.modify` or concatenated from equal-length blocks. Scheme models use them to prove what their
word-level helpers compute.

## Main results

* `Assay.uint64_xor_shiftRight`, `uint64_xor_xor_shiftRight` — shifts distribute over XOR.
* `Assay.uint64_and_one_beq_one`, `uint64_xor_and_one_beq_one` — the low bit of a word, and of
  a XOR of words.
* `Assay.toUInt64_xor` — the low word of a XOR of naturals.
* `Assay.size_foldl_append`, `getElem!_foldl_append` — arrays appended one after the other.
* `Assay.foldl_push_append`, `getElem!_modify_eq_ite`, `list_sum_map_range`, `id_map_eq_pure`.
* `Assay.forIn_list_rel`, `forIn_range_rel`, `forIn_range_from_rel` — loops in `Id` keep a
  relation between their states when their bodies do, so two runs of one loop on related states
  stay related.
* `Assay.foldl_congr_mem`, `foldl_and_iff`, `foldl_xor_init`, `foldl_xor_lt` — folds over lists.
* `Assay.getElem!_map_eq`, `getElem!_extract_eq`, `getElem!_append_eq`, `getElem!_push_lt`,
  `getElem!_eq_of_ext`, `eq_of_words`, `extract_append_mid` — arrays read by index.
* `Assay.concatBlocks` — the concatenation of equal-length blocks, with its size
  (`size_concatBlocks`), its entries (`getElem!_concatBlocks`) and its blocks
  (`extract_concatBlocks`, `concatBlocks_extract`); `data_foldl_range_append` — a byte array
  appended block by block is that concatenation.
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

/-- An `if` whose condition holds is its first branch. -/
theorem ite_pos_eq {α : Type} {c : Prop} [Decidable c] (h : c) (a b : α) :
    (if c then a else b) = a := by simp [h]

/-- An `if` whose condition fails is its second branch. -/
theorem ite_neg_eq {α : Type} {c : Prop} [Decidable c] (h : ¬c) (a b : α) :
    (if c then a else b) = b := by simp [h]

/-- Two folds agree when their step functions agree on the list's elements. -/
theorem foldl_congr_mem {α β : Type} {f g : α → β → α} :
    ∀ (l : List β) (init : α), (∀ b ∈ l, ∀ a, f a b = g a b) → l.foldl f init = l.foldl g init
  | [], _, _ => rfl
  | b :: l, init, h => by
    rw [List.foldl_cons, List.foldl_cons, h b (by simp) init]
    exact foldl_congr_mem l _ fun b' hb' a => h b' (by simp [hb']) a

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

/-- XOR with the same number twice cancels. -/
theorem nat_xor_xor_cancel_left (x y : ℕ) : x ^^^ (x ^^^ y) = y := by
  rw [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor]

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

/-- A byte lies below 256. -/
theorem uint8_toNat_lt_256 (b : UInt8) : b.toNat < 256 := b.toNat_lt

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

/-- `getD` with default `0` is `getElem!`. -/
theorem getD_zero_eq (a : Array ℕ) (i : ℕ) : a.getD i 0 = a[i]! := by
  by_cases h : i < a.size
  · rw [getElem!_pos a i h]; simp [Array.getD, h]
  · rw [getElem!_neg a i h]; simp [Array.getD, h]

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

end Assay
