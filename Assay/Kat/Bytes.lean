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
equal-length blocks as the concatenation of its blocks, cancelling a prefix or a suffix of
known length, entries of concatenations and of built arrays, folds of steps that keep the size
or an invariant, nibbles of a byte, the blocks of a row-by-row layout, slice updates
(`pointwise`), and the offsets of an upper-triangular layout stored row by row (`triIndex`).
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

/-! ## Reading and building byte arrays -/

/-- Entries of a concatenation before the split are the first part's. -/
theorem getElem!_append_of_lt {a b : ByteArray} {j : Nat} (h : j < a.size) :
    (a ++ b)[j]! = a[j]! := by
  rw [getElem!_pos (a ++ b) j (by rw [ByteArray.size_append]; omega), getElem!_pos a j h,
    ByteArray.getElem_append_left h]

/-- An entry of a slice of a byte array, in range or not. -/
theorem getElem!_extract_bytes (b : ByteArray) (o e i : Nat) :
    (b.extract o e)[i]! = if o + i < e then b[o + i]! else 0 := by
  by_cases h1 : i < (b.extract o e).size
  · rw [getElem!_pos _ i h1, ByteArray.getElem_extract]
    simp only [ByteArray.size_extract] at h1
    rw [getElem!_pos b _ (by omega)]
    simp only [show o + i < e by omega, ↓reduceIte]
  · rw [getElem!_neg _ i h1]
    simp only [ByteArray.size_extract, Nat.not_lt] at h1
    split
    · rw [getElem!_neg b _ (by omega)]
    · rfl

/-- Entries of a concatenation after the split are the second part's. -/
theorem getElem!_append_size_add (a b : ByteArray) (j : Nat) : (a ++ b)[a.size + j]! = b[j]! := by
  by_cases h : j < b.size
  · rw [getElem!_pos (a ++ b) _ (by rw [ByteArray.size_append]; omega), getElem!_pos b j h,
      ByteArray.getElem_append_right (by omega)]
    simp
  · rw [getElem!_neg (a ++ b) _ (by rw [ByteArray.size_append]; omega), getElem!_neg b j h]

/-- Byte arrays of equal size with equal entries are equal. -/
theorem ext_getElem! {a b : ByteArray} (hs : a.size = b.size)
    (h : ∀ j < a.size, a[j]! = b[j]!) : a = b := by
  cases a with | mk a => cases b with | mk b =>
  congr 1
  refine Array.ext hs fun j h1 h2 => ?_
  have := h j h1
  rwa [getElem!_pos (ByteArray.mk a) j h1, getElem!_pos (ByteArray.mk b) j (hs ▸ h1)] at this

/-- An array of `n` equal bytes has `n` bytes. -/
@[simp] theorem size_mk_replicate (n : Nat) (x : UInt8) :
    (ByteArray.mk (Array.replicate n x)).size = n :=
  Array.size_replicate

/-- An array of zeros reads zero everywhere. -/
theorem getElem!_replicate_zero (n j : Nat) : (ByteArray.mk (Array.replicate n 0))[j]! = 0 := by
  by_cases h : j < n
  · rw [getElem!_pos (ByteArray.mk (Array.replicate n 0)) j
      (by change j < (Array.replicate n 0).size; simpa using h)]
    simp [ByteArray.getElem_eq_getElem_data]
  · rw [getElem!_neg (ByteArray.mk (Array.replicate n 0)) j
      (by change ¬ j < (Array.replicate n 0).size; simpa using h)]; rfl

/-- Entry `i < n` of an array built by `Array.ofFn`. -/
theorem getElem!_mk_ofFn {n : Nat} (g : Fin n → UInt8) (i : Nat) (h : i < n) :
    (ByteArray.mk (Array.ofFn g))[i]! = g ⟨i, h⟩ := by
  have hs : i < (ByteArray.mk (Array.ofFn g)).size := by
    show i < (Array.ofFn g).size; simpa using h
  rw [getElem!_pos (ByteArray.mk (Array.ofFn g)) i hs]
  show (Array.ofFn g)[i]'(by simpa using h) = _
  simp

/-- A fold of size-preserving steps keeps the size. -/
theorem size_foldl_of_size {β : Type _} (step : β → ByteArray → ByteArray)
    (hsize : ∀ b acc, (step b acc).size = acc.size) (l : List β) (acc : ByteArray) :
    (l.foldl (fun a b => step b a) acc).size = acc.size := by
  induction l generalizing acc with
  | nil => rfl
  | cons b l ih => rw [List.foldl_cons, ih, hsize]

/-- A fold keeps an invariant that each of its steps keeps. -/
theorem foldl_invariant {β : Type _} (P : ByteArray → Prop) (step : β → ByteArray → ByteArray)
    (l : List β) (hstep : ∀ b ∈ l, ∀ acc, P acc → P (step b acc)) (acc : ByteArray) (h : P acc) :
    P (l.foldl (fun a b => step b a) acc) := by
  induction l generalizing acc with
  | nil => exact h
  | cons b l ih =>
    exact ih (fun b' hb' => hstep b' (List.mem_cons_of_mem _ hb')) _
      (hstep b (List.mem_cons_self ..) acc h)

/-- The XOR of bytes below `2^k` is below `2^k`. -/
theorem uint8_toNat_xor_lt {a b : UInt8} {k : Nat} (ha : a.toNat < 2 ^ k) (hb : b.toNat < 2 ^ k) :
    (a ^^^ b).toNat < 2 ^ k := by
  rw [UInt8.toNat_xor]; exact Nat.xor_lt_two_pow ha hb

/-! ## Nibbles -/

/-- The nibbles of a byte are below `16`. -/
theorem uint8_nibbles_lt : ∀ x : UInt8, (x &&& (0xf : UInt8)) < 16 ∧ (x >>> (4 : UInt8)) < 16 := by
  decide

/-- Joining a byte's nibbles gives the byte. -/
theorem uint8_nibbles_join : ∀ x : UInt8,
    (x &&& (0xf : UInt8)) ||| ((x >>> (4 : UInt8)) <<< (4 : UInt8)) = x := by
  decide

/-- Splitting two joined nibbles gives the nibbles. -/
theorem uint8_nibbles_split : ∀ a b : Fin 16,
    ((a.val.toUInt8 ||| (b.val.toUInt8 <<< (4 : UInt8))) &&& (0xf : UInt8)) = a.val.toUInt8 ∧
    ((a.val.toUInt8 ||| (b.val.toUInt8 <<< (4 : UInt8))) >>> (4 : UInt8)) = b.val.toUInt8 := by
  decide

/-- The low nibble of a byte as a number: the byte modulo `16`. -/
theorem uint8_toNat_and_0xf (x : UInt8) : (x &&& (0xf : UInt8)).toNat = x.toNat % 16 := by
  rw [UInt8.toNat_and, show (UInt8.toNat 0xf) = 2 ^ 4 - 1 from rfl,
    Nat.and_two_pow_sub_one_eq_mod]

/-- The low nibble of a byte is below `16`, as a number. -/
theorem uint8_toNat_and_0xf_lt (x : UInt8) : (x &&& (0xf : UInt8)).toNat < 16 := by
  rw [uint8_toNat_and_0xf]
  exact Nat.mod_lt _ (by decide)

/-- Packing the low nibbles of `a` and `b` into one byte and splitting it again gives them
back. -/
theorem uint8_pack_nibbles (a b : UInt8) :
    ((a &&& (0xf : UInt8)) ||| ((b &&& (0xf : UInt8)) <<< (4 : UInt8))) &&& (0xf : UInt8) =
        a &&& (0xf : UInt8) ∧
      ((a &&& (0xf : UInt8)) ||| ((b &&& (0xf : UInt8)) <<< (4 : UInt8))) >>> (4 : UInt8) =
        b &&& (0xf : UInt8) := by
  -- Each low nibble is the byte of a number below `16`; check those `16 × 16` pairs.
  have h : ∀ x : UInt8, x &&& (0xf : UInt8) =
      (⟨(x &&& (0xf : UInt8)).toNat, uint8_toNat_and_0xf_lt x⟩ : Fin 16).val.toUInt8 :=
    fun x => by simp
  rw [h a, h b]
  exact uint8_nibbles_split _ _

/-! ## Blocks of a layout -/

/-- Position `j m + k` (`k < m`) lies in block `j'` of length `m` exactly when `j' = j`. -/
theorem mem_block_iff {m k : Nat} (hk : k < m) (j j' : Nat) :
    (j' * m ≤ j * m + k ∧ j * m + k < j' * m + m) ↔ j' = j := by
  -- Blocks before `j` end by `j m`, blocks after it start at `(j + 1) m` or later.
  constructor
  · rintro ⟨h1, h2⟩
    rcases Nat.lt_trichotomy j' j with h | h | h
    · have : (j' + 1) * m ≤ j * m := Nat.mul_le_mul_right m h
      rw [Nat.succ_mul] at this; omega
    · exact h
    · have : (j + 1) * m ≤ j' * m := Nat.mul_le_mul_right m h
      rw [Nat.succ_mul] at this; omega
  · rintro rfl; omega

/-- Block `j < d` of length `m` ends within `d m`. -/
theorem block_end_le {m d j : Nat} (hj : j < d) : j * m + m ≤ d * m := by
  have := Nat.mul_le_mul_right m (Nat.succ_le_of_lt hj)
  rwa [Nat.succ_mul] at this

/-- Row-by-row positions `i o + j` (`j < o`) determine the row and the column. -/
theorem mul_add_inj {o i j i' j' : Nat} (hj : j < o) (hj' : j' < o)
    (h : i * o + j = i' * o + j') : i = i' ∧ j = j' := by
  have hpos : 0 < o := by omega
  have h1 : (i * o + j) / o = i := by
    rw [Nat.mul_comm, Nat.mul_add_div hpos, Nat.div_eq_of_lt hj, Nat.add_zero]
  have h2 : (i' * o + j') / o = i' := by
    rw [Nat.mul_comm, Nat.mul_add_div hpos, Nat.div_eq_of_lt hj', Nat.add_zero]
  have hi : i = i' := by rw [← h1, ← h2, h]
  subst hi; omega

/-- Position `(i, j)` of a `d × o` matrix stored row by row lies within `d o`. -/
theorem mul_add_lt_mul {o d i j : Nat} (hi : i < d) (hj : j < o) : i * o + j < d * o := by
  have := block_end_le (m := o) hi
  omega

/-! ## Slice updates -/

/-- Replace `a[off + k]` by `g k a[off + k]` for `k < len`. -/
@[inline] def pointwise (a : ByteArray) (off len : Nat) (g : Nat → UInt8 → UInt8) : ByteArray :=
  Nat.fold len (fun k _ acc => acc.set! (off + k) (g k acc[off + k]!)) a

/-- `pointwise` keeps the size. -/
@[simp] theorem size_pointwise (a : ByteArray) (off len : Nat) (g : Nat → UInt8 → UInt8) :
    (pointwise a off len g).size = a.size := by
  induction len with
  | zero => simp [pointwise]
  | succ n ih => simp only [pointwise, Nat.fold_succ] at ih ⊢; simp [ih]

/-- `pointwise` changes exactly its slice. -/
theorem getElem!_pointwise (a : ByteArray) (off len : Nat) (g : Nat → UInt8 → UInt8)
    (h : off + len ≤ a.size) (j : Nat) :
    (pointwise a off len g)[j]! = if off ≤ j ∧ j < off + len then g (j - off) a[j]! else a[j]! := by
  -- Induction on the length: step `n` writes entry `off + n`, untouched before.
  induction len generalizing j with
  | zero => simp only [pointwise, Nat.fold_zero]; split <;> first | rfl | omega
  | succ n ih =>
    have ih' := ih (by omega)
    simp only [pointwise, Nat.fold_succ] at ih' ⊢
    have hs :
        off + n < (Nat.fold n (fun k _ acc => acc.set! (off + k) (g k acc[off + k]!)) a).size := by
      have := size_pointwise a off n g; simp only [pointwise] at this; omega
    rw [ByteArray.getElem!_set! _ _ _ _ hs, ih' (off + n), ih' j]
    by_cases hj : off + n = j
    · subst hj; simp
    · simp only [hj, ite_false]
      by_cases h1 : off ≤ j ∧ j < off + n
      · simp [h1, show off ≤ j ∧ j < off + (n + 1) from ⟨h1.1, by omega⟩]
      · have : ¬ (off ≤ j ∧ j < off + (n + 1)) := by omega
        simp [h1, this]

/-! ## Upper-triangular layouts -/

/-- The number of entries of an upper-triangular `k × k` matrix. -/
def triangle (k : Nat) : Nat := k * (k + 1) / 2

/-- The offset of entry `(i, j)`, `i ≤ j`, of an upper-triangular `d × d` matrix stored row
by row, counted in entries. -/
@[inline] def triIndex (d i j : Nat) : Nat := i * d - i * (i - 1) / 2 + (j - i)

/-- The offset of row `i` of an upper-triangular `d × d` matrix stored row by row: the rows
before it hold `d, d - 1, …, d - i + 1` entries. -/
def triRow (d : Nat) : Nat → Nat
  | 0 => 0
  | i + 1 => triRow d i + (d - i)

/-- Twice the row offset: `2 · triRow d i = 2 i d - i (i - 1)`. -/
theorem two_mul_triRow {d i : Nat} (h : i ≤ d) : 2 * triRow d i + i * (i - 1) = 2 * i * d := by
  -- Each step adds `2 (d - i)` on the left and `2 i + 2 d - 2 i` on the right.
  induction i with
  | zero => simp [triRow]
  | succ i ih =>
    have ih := ih (by omega)
    simp only [triRow, Nat.add_sub_cancel]
    have e1 : (i + 1) * i = i * (i - 1) + 2 * i := by
      cases i with
      | zero => rfl
      | succ k => simp only [Nat.add_sub_cancel, Nat.mul_succ, Nat.succ_mul]; omega
    have e2 : 2 * (i + 1) * d = 2 * i * d + 2 * d := by
      rw [Nat.mul_add, Nat.add_mul, Nat.mul_one]
    rw [e1, e2]; omega

/-- The product of consecutive numbers is even. -/
theorem mul_pred_mod_two (i : Nat) : i * (i - 1) % 2 = 0 := by
  rw [Nat.mul_mod]
  rcases Nat.mod_two_eq_zero_or_one i with h | h
  · simp [h]
  · have : (i - 1) % 2 = 0 := by omega
    simp [this]

/-- The closed form `triIndex` is the row offset plus the column within the row. -/
theorem triIndex_eq {d i j : Nat} (h : i ≤ d) : triIndex d i j = triRow d i + (j - i) := by
  have h2 := two_mul_triRow (d := d) h
  have heven := mul_pred_mod_two i
  have hm : 2 * i * d = 2 * (i * d) := Nat.mul_assoc ..
  unfold triIndex
  omega

/-- Row offsets increase. -/
theorem triRow_mono {d a b : Nat} (h : a ≤ b) : triRow d a ≤ triRow d b := by
  induction b with
  | zero => simp at h; subst h; exact Nat.le_refl _
  | succ b ih =>
    rcases Nat.eq_or_lt_of_le h with rfl | h
    · exact Nat.le_refl _
    · simp only [triRow]; have := ih (by omega); omega

/-- An entry of row `a` lies before row `a + 1`. -/
theorem triIndex_lt_triRow_succ {d a b : Nat} (hab : a ≤ b) (hb : b < d) :
    triIndex d a b < triRow d (a + 1) := by
  rw [triIndex_eq (by omega)]; simp only [triRow]; omega

/-- Distinct upper-triangular entries have distinct offsets. -/
theorem triIndex_inj {d a b a' b' : Nat} (hab : a ≤ b) (hb : b < d) (hab' : a' ≤ b')
    (hb' : b' < d) (h : triIndex d a b = triIndex d a' b') : a = a' ∧ b = b' := by
  -- An earlier row ends before a later one starts; within a row the column decides.
  have e1 := triIndex_eq (j := b) (show a ≤ d by omega)
  have e2 := triIndex_eq (j := b') (show a' ≤ d by omega)
  have l1 := triIndex_lt_triRow_succ hab hb
  have l2 := triIndex_lt_triRow_succ hab' hb'
  rcases Nat.lt_trichotomy a a' with h' | rfl | h'
  · have := triRow_mono (d := d) (show a + 1 ≤ a' by omega); omega
  · omega
  · have := triRow_mono (d := d) (show a' + 1 ≤ a by omega); omega

/-- The `d` rows hold `triangle d = d (d + 1) / 2` entries. -/
theorem triRow_self (d : Nat) : triRow d d = triangle d := by
  have h2 := two_mul_triRow (Nat.le_refl d)
  have hm : 2 * d * d = 2 * (d * d) := Nat.mul_assoc ..
  have e : d * (d + 1) = d * d + d := Nat.mul_succ ..
  have hd : d * d = d * (d - 1) + d := by
    cases d with
    | zero => rfl
    | succ k => simp only [Nat.add_sub_cancel, Nat.mul_succ]
  unfold triangle
  omega

/-- Every upper-triangular entry lies within the `triangle d` entries. -/
theorem triIndex_lt_triangle {d a b : Nat} (hab : a ≤ b) (hb : b < d) :
    triIndex d a b < triangle d :=
  Nat.lt_of_lt_of_le (triIndex_lt_triRow_succ hab hb)
    (triRow_self d ▸ triRow_mono (by omega))

end Assay.Kat.Bytes
