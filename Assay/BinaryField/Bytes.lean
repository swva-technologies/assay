/-
  Assay - machine-checked cryptographic reference specifications
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/hatter6822/Orbcrypt/blob/main/LICENSE
-/

module

public import Assay.BinaryField.Basic
public import Mathlib.Data.Nat.Bitwise
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.Ring

/-!
# Little-endian byte encodings

What `ofLE` and `toLE` compute: bit `i` of `ofLE b` is bit `i % 8` of byte `i / 8`, so the value
is below `2^(8 · size)`, and on strings of a fixed length the two maps are inverse bijections
between strings and the numbers below `2^(8 · len)`. Scheme models use them to read field
elements and challenges from bytes.

## Main results

* `Assay.testBit_ofLE`, `Assay.ofLE_lt` — the bits of a string's value; its bound.
* `Assay.ofLE_mod_two_pow` — the value modulo `2^(8k)` is the value of the first `k` bytes.
* `Assay.toLE_spec`, `Assay.size_toLE` — the bytes of `toLE x len`.
* `Assay.ofLE_toLE`, `Assay.toLE_ofLE` — the two maps are inverse on fixed lengths.
* `Assay.byteArray_get!_extract`, `Assay.byteArray_ext_get!` — slices, and equality byte by byte.
* `Assay.byteStringEquivFin` — byte strings of length `n` are the numbers below `2^(8n)`.
* `Assay.card_byteString`, `Assay.byteStringAppendEquiv` — there are `2^(8n)` strings of length
  `n`; a string of length `m + n` is a pair of strings.
* `Assay.testBit_bitsAt`, `Assay.bitsAt_lt`, `Assay.bitsAt_bitsAt_zero` — the bits of a bit
  field, its bound, and a field read inside a wider low field.
-/

@[expose] public section

namespace Assay

/-- `get!` of a byte string reads its array. -/
theorem byteArray_get!_eq_data (b : ByteArray) (i : ℕ) : b.get! i = b.data[i]! := by
  -- By the definition of `get!`.
  cases b
  rfl

/-- Past its end, a byte string reads `0`. -/
theorem byteArray_get!_of_le (b : ByteArray) {i : ℕ} (h : b.size ≤ i) : b.get! i = 0 := by
  -- Out of range, `getElem!` is the default.
  have hs : b.data.size = b.size := rfl
  rw [byteArray_get!_eq_data, getElem!_neg b.data i (by omega)]
  rfl

/-- Byte `j` of a slice `[s, e)` is byte `s + j` of the string, inside the slice. -/
theorem byteArray_get!_extract (b : ByteArray) {s e j : ℕ} (h : s + j < e) :
    (b.extract s e).get! j = b.get! (s + j) := by
  -- Inside the string both read the same entry; past its end both read `0`.
  by_cases hb : s + j < b.size
  · have hj : j < (b.extract s e).size := by simp; omega
    rw [byteArray_get!_eq_data, byteArray_get!_eq_data, getElem!_pos _ j (by simpa using hj),
      getElem!_pos _ (s + j) (by simpa using hb)]
    simp [ByteArray.data_extract, Array.getElem_extract]
  · rw [byteArray_get!_of_le _ (by simp; omega), byteArray_get!_of_le _ (by omega)]

/-- Byte strings of the same length that agree at every position are equal. -/
theorem byteArray_ext_get! {a b : ByteArray} (hs : a.size = b.size)
    (h : ∀ k < a.size, a.get! k = b.get! k) : a = b := by
  -- Compare the arrays entry by entry.
  obtain ⟨a⟩ := a
  obtain ⟨b⟩ := b
  have hs' : a.size = b.size := hs
  congr 1
  apply Array.ext hs'
  intro k hk _
  have := h k hk
  rw [byteArray_get!_eq_data, byteArray_get!_eq_data, getElem!_pos _ k hk,
    getElem!_pos _ k (by omega)] at this
  exact this

/-- Bit `i` of a byte string's little-endian value is bit `i % 8` of byte `i / 8`. -/
theorem testBit_ofLE (b : ByteArray) (i : ℕ) :
    (ofLE b).testBit i = (b.get! (i / 8)).toNat.testBit (i % 8) := by
  -- The loop ORs in the bytes from the last down; after `t` steps it holds the bits of the
  -- last `t` bytes.
  unfold ofLE
  simp only [Id.run, Std.Legacy.Range.forIn_eq_forIn_range', List.forIn_pure_yield_eq_foldl,
    pure_bind, Std.Legacy.Range.size]
  have hpast : ∀ j, b.size ≤ j / 8 → (b.get! (j / 8)).toNat.testBit (j % 8) = false := by
    intro j hj
    rw [byteArray_get!_of_le b hj]
    simp
  have key : ∀ t ≤ b.size, ∀ j, ((List.range' 0 t).foldl
      (fun acc k => acc ||| (b.get! (b.size - 1 - k)).toNat <<< (8 * (b.size - 1 - k))) 0).testBit j =
        (decide (b.size - t ≤ j / 8) && (b.get! (j / 8)).toNat.testBit (j % 8)) := by
    intro t
    induction t with
    | zero =>
      intro _ j
      by_cases hj : b.size ≤ j / 8
      · simp [hpast j hj]
      · simp [show ¬ b.size ≤ j / 8 from hj]
    | succ t ih =>
      intro ht j
      rw [List.range'_concat, List.foldl_append, List.foldl_cons, List.foldl_nil, Nat.zero_add,
        Nat.testBit_or, ih (by omega), Nat.testBit_shiftLeft, Nat.one_mul]
      have hlt := (b.get! (b.size - 1 - t)).toNat_lt
      by_cases hk : j / 8 = b.size - 1 - t
      · rw [← hk, show j - 8 * (j / 8) = j % 8 by omega]
        simp [show 8 * (j / 8) ≤ j by omega, show ¬ b.size - t ≤ j / 8 by omega,
          show b.size - (t + 1) ≤ j / 8 by omega]
      · have hbit : j ≥ 8 * (b.size - 1 - t) →
            (b.get! (b.size - 1 - t)).toNat.testBit (j - 8 * (b.size - 1 - t)) = false := fun h =>
          Nat.testBit_lt_two_pow (lt_of_lt_of_le hlt (Nat.pow_le_pow_right (by omega) (by omega)))
        by_cases hge : j ≥ 8 * (b.size - 1 - t)
        · rw [hbit hge]
          have : (b.size - t ≤ j / 8) = (b.size - (t + 1) ≤ j / 8) := by
            apply propext; omega
          simp [this]
        · have h1 : ¬ b.size - t ≤ j / 8 := by omega
          have h2 : ¬ b.size - (t + 1) ≤ j / 8 := by omega
          simp [h1, h2, show ¬ j ≥ 8 * (b.size - 1 - t) from hge]
  rw [show (b.size - 0 + 1 - 1) / 1 = b.size by omega]
  exact (key b.size le_rfl i).trans (by simp)

/-- A byte string's little-endian value is below `2^(8 · size)`. -/
theorem ofLE_lt (b : ByteArray) : ofLE b < 2 ^ (8 * b.size) := by
  -- No bit from `8 · size` on is set.
  apply Nat.lt_pow_two_of_testBit
  intro i hi
  rw [testBit_ofLE, byteArray_get!_of_le b (by omega)]
  simp

/-- After `t` steps of `toLE`'s loop: `t` bytes, byte `k` is byte `k` of `x`, and the rest of
`x` is `x >>> 8t`. -/
theorem toLE_loop (x : ℕ) (acc : ByteArray) (hacc : acc.size = 0) (t : ℕ) :
    let st := (List.range' 0 t).foldl
      (fun b (_ : ℕ) => (b.1.push (b.2 % 256).toUInt8, b.2 >>> 8)) (acc, x)
    st.2 = x >>> (8 * t) ∧ st.1.size = t ∧
      ∀ k < t, st.1.get! k = ((x >>> (8 * k)) % 256).toUInt8 := by
  -- Induction on `t`: each step pushes the low byte of the rest and shifts it out.
  induction t with
  | zero => simp [hacc]
  | succ t ih =>
    obtain ⟨h2, h1, hk⟩ := ih
    simp only [List.range'_concat, List.foldl_append, List.foldl_cons, List.foldl_nil]
    generalize (List.range' 0 t).foldl
      (fun b (_ : ℕ) => (b.1.push (b.2 % 256).toUInt8, b.2 >>> 8)) (acc, x) = st at h2 h1 hk
    refine ⟨by rw [h2, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow,
      Nat.shiftRight_eq_div_pow, Nat.div_div_eq_div_mul, ← pow_add]; ring_nf, by simp [h1],
      fun k hkt => ?_⟩
    rw [byteArray_get!_eq_data, ByteArray.data_push]
    by_cases hkt' : k < t
    · rw [getElem!_pos _ k (by simp [← ByteArray.size_data] at h1 ⊢; omega),
        Array.getElem_push_lt (by simpa [← ByteArray.size_data] using (show k < st.1.size by omega)),
        ← getElem!_pos st.1.data k
          (by simpa [← ByteArray.size_data] using (show k < st.1.size by omega)),
        ← byteArray_get!_eq_data, hk k hkt']
    · have hkt2 : k = t := by omega
      subst hkt2
      rw [getElem!_pos _ k (by simp [← ByteArray.size_data] at h1 ⊢; omega)]
      have : k = st.1.data.size := by simpa [← ByteArray.size_data] using h1.symm
      simp only [this, Array.getElem_push_eq]
      rw [h2, ← this]

/-- `toLE x len` has `len` bytes, byte `k` being byte `k` of `x`. -/
theorem toLE_spec (x len : ℕ) : (toLE x len).size = len ∧
    ∀ k < len, (toLE x len).get! k = ((x >>> (8 * k)) % 256).toUInt8 := by
  -- The loop invariant at `len` steps.
  have h := toLE_loop x (ByteArray.emptyWithCapacity len) rfl len
  unfold Assay.toLE
  simp only [Id.run, Std.Legacy.Range.forIn_eq_forIn_range', List.forIn_pure_yield_eq_foldl,
    pure_bind, Std.Legacy.Range.size, show (len - 0 + 1 - 1) / 1 = len by omega]
  exact ⟨h.2.1, h.2.2⟩

/-- `toLE x len` has `len` bytes. -/
theorem size_toLE (x len : ℕ) : (toLE x len).size = len := (toLE_spec x len).1

/-- Reading back `len` little-endian bytes of `x < 2^(8 len)` gives `x`. -/
theorem ofLE_toLE {x len : ℕ} (hx : x < 2 ^ (8 * len)) : ofLE (toLE x len) = x := by
  -- Bit by bit: bit `i` of the string is bit `i` of `x`, and both vanish past `8 len`.
  obtain ⟨hs, hk⟩ := toLE_spec x len
  apply Nat.eq_of_testBit_eq
  intro i
  rw [testBit_ofLE]
  by_cases hi : i / 8 < len
  · rw [hk _ hi, UInt8.toNat_ofNat', show (256 : ℕ) = 2 ^ 8 by norm_num, Nat.mod_mod,
      Nat.testBit_mod_two_pow, Nat.testBit_shiftRight]
    simp [Nat.mod_lt i (by norm_num : 0 < 8), Nat.div_add_mod]
  · rw [byteArray_get!_of_le _ (by omega)]
    simp only [UInt8.toNat_zero, Nat.zero_testBit]
    exact (Nat.testBit_lt_two_pow (lt_of_lt_of_le hx
      (Nat.pow_le_pow_right (by norm_num) (by omega)))).symm

/-- Writing a string's value back in as many bytes gives the string. -/
theorem toLE_ofLE (b : ByteArray) : toLE (ofLE b) b.size = b := by
  -- Byte by byte: byte `k` of the value is byte `k` of the string.
  obtain ⟨hs, hk⟩ := toLE_spec (ofLE b) b.size
  refine byteArray_ext_get! hs fun k hk' => ?_
  rw [hs] at hk'
  rw [hk k hk']
  apply UInt8.toNat_inj.mp
  rw [UInt8.toNat_ofNat']
  apply Nat.eq_of_testBit_eq
  intro i
  rw [show (256 : ℕ) = 2 ^ 8 by norm_num, Nat.mod_mod, Nat.testBit_mod_two_pow,
    Nat.testBit_shiftRight, testBit_ofLE]
  by_cases hi : i < 8
  · simp [hi, show (8 * k + i) / 8 = k by omega, show (8 * k + i) % 8 = i by omega]
  · simp only [hi, decide_false, Bool.false_and]
    exact (Nat.testBit_lt_two_pow (lt_of_lt_of_le (b.get! k).toNat_lt
      (Nat.pow_le_pow_right (by norm_num) (by omega)))).symm

/-- Byte strings of length `n` are the numbers below `2^(8n)`, little-endian. -/
def byteStringEquivFin (n : ℕ) : {b : ByteArray // b.size = n} ≃ Fin (2 ^ (8 * n)) where
  toFun b := ⟨ofLE b.1, lt_of_lt_of_eq (ofLE_lt b.1) (by rw [b.2])⟩
  invFun x := ⟨toLE x n, size_toLE x n⟩
  left_inv b := by
    -- `toLE` inverts `ofLE` on strings of length `n`.
    obtain ⟨b, rfl⟩ := b
    exact Subtype.ext (toLE_ofLE b)
  right_inv x := by
    -- `ofLE` inverts `toLE` below `2^(8n)`.
    exact Fin.ext (ofLE_toLE (x := x.1) x.2)

/-- Byte strings of a fixed length are finitely many. -/
instance (n : ℕ) : Fintype {b : ByteArray // b.size = n} :=
  Fintype.ofEquiv _ (byteStringEquivFin n).symm

/-- There are `2^(8n)` byte strings of length `n`. -/
theorem card_byteString (n : ℕ) : Fintype.card {b : ByteArray // b.size = n} = 2 ^ (8 * n) := by
  -- Count through the equivalence with `Fin (2^(8n))`.
  rw [Fintype.card_congr (byteStringEquivFin n), Fintype.card_fin]

/-- A byte string of length `m + n` is its first `m` bytes followed by its last `n`. -/
def byteStringAppendEquiv (m n : ℕ) :
    {b : ByteArray // b.size = m + n} ≃ {b : ByteArray // b.size = m} × {b : ByteArray // b.size = n}
    where
  toFun b := (⟨b.1.extract 0 m, by simp [b.2]⟩, ⟨b.1.extract m (m + n), by simp [b.2]⟩)
  invFun x := ⟨x.1.1 ++ x.2.1, by simp [x.1.2, x.2.2]⟩
  left_inv b := by
    -- The two pieces put back together give the string.
    obtain ⟨b, hb⟩ := b
    apply Subtype.ext
    simp only
    rw [ByteArray.extract_append_extract, Nat.min_eq_left (Nat.zero_le _),
      Nat.max_eq_right (by omega), ← hb, ByteArray.extract_zero_size]
  right_inv x := by
    -- Cutting a concatenation at its first piece gives the pieces.
    obtain ⟨⟨a, ha⟩, ⟨c, hc⟩⟩ := x
    simp only [Prod.mk.injEq, Subtype.mk.injEq]
    exact ⟨ByteArray.extract_append_eq_left ha.symm,
      ByteArray.extract_append_eq_right ha.symm (by rw [ha, hc])⟩

/-- At most `2^(8(n - m))` byte strings of length `n` begin with a given string. -/
theorem card_filter_extract_eq_le {n m : ℕ} (hm : m ≤ n) (c : ByteArray) :
    (Finset.univ.filter fun b : {b : ByteArray // b.size = n} => b.1.extract 0 m = c).card ≤
      2 ^ (8 * (n - m)) := by
  -- The last `n - m` bytes determine a string with given first `m` bytes.
  classical
  rw [← card_byteString (n - m), ← Finset.card_univ]
  refine Finset.card_le_card_of_injOn (fun b => ⟨b.1.extract m n, by simp [b.2]⟩)
    (fun _ _ => Finset.mem_univ _) ?_
  intro b hb b' hb' h
  simp only [Finset.coe_filter, Finset.mem_univ, true_and] at hb hb'
  simp only [Subtype.mk.injEq] at h
  have split : ∀ x : {b : ByteArray // b.size = n}, x.1 = x.1.extract 0 m ++ x.1.extract m n :=
    fun ⟨x, hx⟩ => by
      rw [ByteArray.extract_append_extract, Nat.min_eq_left (Nat.zero_le _),
        Nat.max_eq_right hm]
      subst hx
      exact ByteArray.extract_zero_size.symm
  exact Subtype.ext (by rw [split b, split b', hb, hb', h])

/-- A byte string's little-endian value below `2^(8k)` is that of its first `k` bytes. -/
theorem ofLE_mod_two_pow (b : ByteArray) (k : ℕ) :
    Assay.ofLE b % 2 ^ (8 * k) = Assay.ofLE (b.extract 0 k) := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_mod_two_pow, Assay.testBit_ofLE, Assay.testBit_ofLE]
  by_cases hi : i < 8 * k
  · have hik : i / 8 < k := by omega
    by_cases hs : i / 8 < b.size
    · rw [Assay.byteArray_get!_extract b (s := 0) (e := k) (j := i / 8) (by omega)]
      simp [hi]
    · rw [Assay.byteArray_get!_of_le b (by omega), Assay.byteArray_get!_of_le]
      · simp
      · simp only [ByteArray.size_extract]; omega
  · rw [Assay.byteArray_get!_of_le (b.extract 0 k) (by simp only [ByteArray.size_extract]; omega)]
    simp [hi]

/-! ## Bit fields -/

/-- The bits of `bitsAt x width off` are bits `off …` of `x`. -/
theorem testBit_bitsAt (x width off j : ℕ) :
    (bitsAt x width off).testBit j = (decide (j < width) && x.testBit (off + j)) := by
  -- A shift followed by a reduction modulo `2^width`.
  simp [bitsAt, Nat.testBit_mod_two_pow, Nat.testBit_shiftRight]

/-- `bitsAt x width off` is below `2^width`. -/
theorem bitsAt_lt (x width off : ℕ) : bitsAt x width off < 2 ^ width :=
  Nat.mod_lt _ (Nat.two_pow_pos _)

/-- A block of bits below `m` reads the same in the low `m` bits. -/
theorem bitsAt_bitsAt_zero {x m n off : ℕ} (h : off + n ≤ m) :
    bitsAt (bitsAt x m 0) n off = bitsAt x n off := by
  refine Nat.eq_of_testBit_eq fun i => ?_
  rw [testBit_bitsAt, testBit_bitsAt, testBit_bitsAt]
  by_cases hi : i < n
  · simp only [hi, decide_true, Bool.true_and, Nat.zero_add]
    rw [show decide (off + i < m) = true from decide_eq_true (by omega), Bool.true_and]
  · simp [hi]

end Assay
