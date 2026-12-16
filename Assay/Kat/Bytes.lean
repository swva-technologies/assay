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
reading a byte (`get!`) inside or after a prefix, the suffix of a concatenation, and a slice of
equal-length blocks as the concatenation of its blocks.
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

end Assay.Kat.Bytes
