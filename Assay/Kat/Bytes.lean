/-
  Assay - machine-checked cryptographic reference specifications
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/hatter6822/Orbcrypt/blob/main/LICENSE
-/

module

/-!
# Byte-array lemmas

Facts about `ByteArray` concatenation that Lean's core library does not state, for proofs
that read fields back out of a scheme's byte encodings: folding `++` from an accumulator,
reading a byte (`get!`) inside or after a prefix, the prefix or suffix of a concatenation, a slice of
equal-length blocks as the concatenation of its blocks, and cancelling a prefix or a suffix of
known length.
-/

@[expose] public section

namespace Assay.Kat.Bytes

/-- Folding `++` from an accumulator appends the fold from the empty array. -/
theorem foldl_append_eq (acc : ByteArray) (xs : List ByteArray) :
    xs.foldl (· ++ ·) acc = acc ++ xs.foldl (· ++ ·) ByteArray.empty := by
  induction xs generalizing acc with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldl_cons]
    rw [ih (acc ++ x), ih (ByteArray.empty ++ x), ByteArray.empty_append, ByteArray.append_assoc]

/-- Reading after a prefix `a` reads the rest, byte by byte. -/
theorem get!_append_size_add (a b : ByteArray) (k : Nat) :
    (a ++ b).get! (a.size + k) = b.get! k := by
  change (a ++ b).data[a.size + k]! = b.data[k]!
  by_cases hk : k < b.size
  · rw [getElem!_pos (a ++ b).data _ (by simp; omega), getElem!_pos b.data _ (by simpa using hk)]
    simp only [ByteArray.data_append]
    rw [Array.getElem_append_right (by simp)]
    simp
  · rw [getElem!_neg (a ++ b).data _ (by simp; omega), getElem!_neg b.data _ (by simpa using hk)]

/-- Reading inside a prefix `a` reads `a`, byte by byte. -/
theorem get!_append_left (a b : ByteArray) (k : Nat) (hk : k < a.size) :
    (a ++ b).get! k = a.get! k := by
  change (a ++ b).data[k]! = a.data[k]!
  rw [getElem!_pos (a ++ b).data _ (by simp; omega), getElem!_pos a.data _ (by simpa using hk)]
  simp only [ByteArray.data_append]
  exact Array.getElem_append_left _

/-- The suffix of `a ++ b` after `a` is `b`. -/
theorem extract_append_size_size (a b : ByteArray) : (a ++ b).extract a.size (a ++ b).size = b :=
  ByteArray.extract_append_eq_right rfl (by simp [ByteArray.size_append])

/-- A slice that ends inside a prefix `a` of `a ++ b` is a slice of `a`. -/
theorem extract_append_of_le (a b : ByteArray) {i j : Nat} (h : j ≤ a.size) :
    (a ++ b).extract i j = a.extract i j := by
  rw [ByteArray.extract_append, Nat.sub_eq_zero_of_le h]
  ext1
  simp

/-- The first `L` bytes of `a ++ b`, for `a` of length `L`, are `a`. -/
theorem extract_prefix_of_size (a b : ByteArray) {L : Nat} (ha : a.size = L) :
    (a ++ b).extract 0 L = a := by
  subst ha
  rw [extract_append_of_le _ _ (Nat.le_refl _), ByteArray.extract_zero_size]

/-- The last `n` bytes of `a ++ b`, for `b` of length `n`, are `b`. -/
theorem extract_suffix_of_size (a b : ByteArray) {n : Nat} (hb : b.size = n) :
    (a ++ b).extract ((a ++ b).size - n) (a ++ b).size = b := by
  have : (a ++ b).size - n = a.size := by
    rw [ByteArray.size_append, hb]
    omega
  rw [this]
  exact extract_append_size_size a b

/-- The slice of `a ++ b ++ c` after `a`, of the length of `b`, is `b`. -/
theorem extract_append_append_mid (a b c : ByteArray) {i j : Nat} (hi : i = a.size)
    (hj : j = a.size + b.size) : (a ++ b ++ c).extract i j = b := by
  rw [extract_append_of_le _ _ (by simp [hj]), ByteArray.extract_append_eq_right hi hj]

/-- Inside the array, `get!` is the checked read. -/
theorem get!_eq_getElem (b : ByteArray) (k : Nat) (h : k < b.size) : b.get! k = b[k] := by
  obtain ⟨arr⟩ := b
  simp only [ByteArray.get!, ByteArray.getElem_eq_getElem_data]
  exact getElem!_pos arr k h

/-- A slice of `len` blocks of `n` bytes, from offset `a`, is the concatenation of its blocks. -/
theorem extract_eq_foldl_ofFn (b : ByteArray) (a n : Nat) :
    ∀ len, b.extract a (a + n * len) =
      (List.ofFn fun i : Fin len => b.extract (a + n * i) (a + n * (i + 1))).foldl (· ++ ·)
        ByteArray.empty
  | 0 => by simp
  | len + 1 => by
    -- Split off the last block and fold the rest by induction.
    rw [List.ofFn_succ_last, List.foldl_append]
    simp only [Fin.val_castSucc, Fin.val_last, List.foldl_cons, List.foldl_nil]
    rw [← extract_eq_foldl_ofFn b a n len,
      ByteArray.extract_eq_extract_append_extract (a + n * len) (by omega)
        (Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.le_succ _)) _)]

/-- Block `i` of a concatenation of blocks of `n` bytes is the `i`-th block. -/
theorem extract_foldl_append_block {n : Nat} :
    ∀ (l : List ByteArray), (∀ b ∈ l, b.size = n) → ∀ i (hi : i < l.length),
      (l.foldl (· ++ ·) ByteArray.empty).extract (n * i) (n * (i + 1)) = l[i]
  | [], _, i, hi => absurd hi (by simp)
  | b :: l, hl, 0, _ => by
    rw [List.foldl_cons, foldl_append_eq, ByteArray.empty_append]
    simp only [Nat.mul_zero, Nat.zero_add, Nat.mul_one, List.getElem_cons_zero]
    exact ByteArray.extract_append_eq_left (hl b (by simp)).symm
  | b :: l, hl, i + 1, hi => by
    -- Skip the first block and use the blocks of the rest.
    rw [List.foldl_cons, foldl_append_eq, ByteArray.empty_append]
    have hb : b.size = n := hl b (by simp)
    rw [show n * (i + 1) = b.size + n * i by rw [hb, Nat.mul_succ, Nat.add_comm],
      show n * (i + 1 + 1) = b.size + n * (i + 1) by rw [hb, Nat.mul_succ n (i + 1), Nat.add_comm],
      ByteArray.extract_append_size_add]
    simp only [List.getElem_cons_succ]
    exact extract_foldl_append_block l (fun c hc => hl c (by simp [hc])) i
      (by simpa using hi)

/-- The total length of the first `m` lists of a family. -/
theorem length_flatMap_range {α : Type} (g : Nat → List α) (m : Nat) :
    ((List.range m).flatMap g).length = ((List.range m).map fun t => (g t).length).sum := by
  simp [List.length_flatMap]

/-- The total length of the first `m` lists grows with `m`. -/
theorem sum_range_length_mono {α : Type} (g : Nat → List α) {m m' : Nat} (h : m ≤ m') :
    ((List.range m).map fun t => (g t).length).sum ≤
      ((List.range m').map fun t => (g t).length).sum := by
  induction h with
  | refl => exact Nat.le_refl _
  | step _ ih => simp only [List.range_succ, List.map_append, List.sum_append] at ih ⊢; omega

/-- Entry `Σ_{t<i} |g t| + j` of the concatenation of the lists `g 0, …, g (n-1)` is entry `j`
of `g i` (blocks of varying lengths, such as the leaves of trees of several depths). -/
theorem getElem?_flatMap_range {α : Type} (g : Nat → List α) :
    ∀ n i, i < n → ∀ j, j < (g i).length →
      ((List.range n).flatMap g)[((List.range i).map fun t => (g t).length).sum + j]? =
        (g i)[j]?
  | 0, _, hi, _, _ => absurd hi (by simp)
  | n + 1, i, hi, j, hj => by
    rw [List.range_succ, List.flatMap_append]
    rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi | rfl
    · rw [List.getElem?_append_left]
      · exact getElem?_flatMap_range g n i hi j hj
      · rw [length_flatMap_range]
        have := sum_range_length_mono g (Nat.succ_le_of_lt hi)
        simp only [List.range_succ, List.map_append, List.sum_append] at this
        simp at this
        omega
    · rw [List.getElem?_append_right (by rw [length_flatMap_range]; omega),
        length_flatMap_range]
      simp

/-- The block of `g i` in the concatenation of the lists `g 0, …, g (n-1)`, as arrays: the slice
from `Σ_{t<i} |g t|` of length `|g i|`. -/
theorem extract_toArray_flatMap_range {α : Type} (g : Nat → List α) {n i : Nat} (hi : i < n) :
    ((List.range n).flatMap g).toArray.extract (((List.range i).map fun t => (g t).length).sum)
        (((List.range i).map fun t => (g t).length).sum + (g i).length) = (g i).toArray := by
  -- Strategy: entry by entry, `getElem?_flatMap_range`; the block ends inside the concatenation.
  have hle : ((List.range i).map fun t => (g t).length).sum + (g i).length ≤
      ((List.range n).flatMap g).length := by
    have := sum_range_length_mono g (Nat.succ_le_of_lt hi)
    simp only [List.range_succ, List.map_append, List.sum_append, List.map_cons, List.map_nil,
      List.sum_cons, List.sum_nil, Nat.add_zero] at this
    rw [length_flatMap_range]
    exact this
  apply Array.ext
  · simp only [Array.size_extract, List.size_toArray]
    omega
  · intro j h1 h2
    simp only [Array.getElem_extract, List.getElem_toArray]
    have h := getElem?_flatMap_range g n i hi j (by simpa using h2)
    have h1' : ((List.range i).map fun t => (g t).length).sum + j <
        ((List.range n).flatMap g).length := by
      simp only [Array.size_extract, List.size_toArray] at h1
      omega
    rw [List.getElem?_eq_getElem h1', List.getElem?_eq_getElem (by simpa using h2)] at h
    exact Option.some.inj h

/-- Two byte strings with suffixes of equal length agree when their concatenations do. -/
theorem append_inj_of_size_eq_right {a b c d : ByteArray} (h : a ++ b = c ++ d)
    (hs : b.size = d.size) : a = c ∧ b = d := by
  have h' : a.data.toList ++ b.data.toList = c.data.toList ++ d.data.toList := by
    have := congrArg (fun x : ByteArray => x.data.toList) h
    simp only [ByteArray.data_append, Array.toList_append] at this
    exact this
  obtain ⟨h1, h2⟩ := List.append_inj' h' (by rw [Array.length_toList, Array.length_toList]; exact hs)
  exact ⟨ByteArray.ext (Array.toList_inj.mp h1), ByteArray.ext (Array.toList_inj.mp h2)⟩

/-- Two byte strings with prefixes of equal length agree when their concatenations do. -/
theorem append_inj_of_size_eq_left {a b c d : ByteArray} (h : a ++ b = c ++ d)
    (hs : a.size = c.size) : a = c ∧ b = d := by
  have h' : a.data.toList ++ b.data.toList = c.data.toList ++ d.data.toList := by
    have := congrArg (fun x : ByteArray => x.data.toList) h
    simp only [ByteArray.data_append, Array.toList_append] at this
    exact this
  obtain ⟨h1, h2⟩ := List.append_inj h' (by rw [Array.length_toList, Array.length_toList]; exact hs)
  exact ⟨ByteArray.ext (Array.toList_inj.mp h1), ByteArray.ext (Array.toList_inj.mp h2)⟩

end Assay.Kat.Bytes
