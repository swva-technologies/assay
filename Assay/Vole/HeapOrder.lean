/-
  Assay - machine-checked cryptographic reference specifications
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/hatter6822/Orbcrypt/blob/main/LICENSE
-/

module

public import Mathlib.Data.Nat.Bitwise
public import Mathlib.Data.Nat.Log

/-!
# Seed-tree nodes in heap order

Seed trees stored as arrays number their nodes in heap order: node `1` is the
root and node `i` has children `2i` and `2i + 1`, so the parent of `c` is
`c / 2`, its sibling is `c ^^^ 1`, and the ancestors of `a` are the numbers
`a / 2^k` that are at least `1`. This file gives the ancestor relation in that
numbering and the nodes on the paths from a set of nodes to the root, the
vocabulary of openings that reveal the siblings of a set of hidden paths.
(`Assay.SeedTree` numbers nodes by their paths from the root instead.)

## Main definitions

* `Assay.HeapOrder.IsAncestor i a`: `i` is `a` or an ancestor of `a`.
* `Assay.HeapOrder.OnPath H i`: `i` is on the path from a node of `H` to the
  root.

## Main results

* `IsAncestor.total`: two ancestors of a node are comparable.
* `not_isAncestor_both`: a node and its sibling have no common descendant.
* `IsAncestor.exists_child`: a proper ancestor is the parent of an ancestor.
* `isAncestor_one`: the root is an ancestor of every node.
* `not_onPath_leaf`: a leaf outside `H` is not on the paths above `H`.
-/

@[expose] public section

namespace Assay.HeapOrder

/-! ## Ancestors in heap order -/

/-- `i` is `a` or an ancestor of `a`: `i = a / 2^k` for some `k`, and `i` is a node. -/
def IsAncestor (i a : ℕ) : Prop := 1 ≤ i ∧ ∃ k, a / 2 ^ k = i

/-- A node is its own ancestor. -/
theorem isAncestor_self {a : ℕ} (ha : 1 ≤ a) : IsAncestor a a := ⟨ha, 0, by simp⟩

/-- An ancestor of a node's parent is an ancestor of the node. -/
theorem IsAncestor.of_parent {i a : ℕ} (h : IsAncestor i (a / 2)) : IsAncestor i a := by
  obtain ⟨hi, k, hk⟩ := h
  exact ⟨hi, k + 1, by rw [pow_succ', ← Nat.div_div_eq_div_mul, hk]⟩

/-- A proper ancestor of a node is an ancestor of its parent. -/
theorem IsAncestor.to_parent {i a : ℕ} (h : IsAncestor i a) (hne : i ≠ a) :
    IsAncestor i (a / 2) := by
  obtain ⟨hi, k, hk⟩ := h
  rcases k with _ | k
  · simp at hk; exact absurd hk.symm hne
  · exact ⟨hi, k, by rw [Nat.div_div_eq_div_mul, ← pow_succ', hk]⟩

/-- Ancestors are transitive. -/
theorem IsAncestor.trans {i j a : ℕ} (hij : IsAncestor i j) (hja : IsAncestor j a) :
    IsAncestor i a := by
  obtain ⟨hi, k, hk⟩ := hij
  obtain ⟨-, l, hl⟩ := hja
  exact ⟨hi, l + k, by rw [pow_add, ← Nat.div_div_eq_div_mul, hl, hk]⟩

/-- An ancestor is at most the node. -/
theorem IsAncestor.le {i a : ℕ} (h : IsAncestor i a) : i ≤ a := by
  obtain ⟨-, k, rfl⟩ := h
  exact Nat.div_le_self _ _

/-- A node is at least `1`. -/
theorem IsAncestor.one_le {i a : ℕ} (h : IsAncestor i a) : 1 ≤ a := h.1.trans h.le

/-- A proper ancestor is at most half the node. -/
theorem IsAncestor.two_mul_le {i a : ℕ} (h : IsAncestor i a) (hne : i ≠ a) : 2 * i ≤ a := by
  have := (h.to_parent hne).le
  omega

/-- Two ancestors of one node are comparable. -/
theorem IsAncestor.total {i j a : ℕ} (hi : IsAncestor i a) (hj : IsAncestor j a) :
    IsAncestor i j ∨ IsAncestor j i := by
  obtain ⟨hi1, k, hk⟩ := hi
  obtain ⟨hj1, l, hl⟩ := hj
  rcases le_total k l with hkl | hkl
  · right
    refine ⟨hj1, l - k, ?_⟩
    rw [← hk, Nat.div_div_eq_div_mul, ← pow_add, Nat.add_sub_cancel' hkl, hl]
  · left
    refine ⟨hi1, k - l, ?_⟩
    rw [← hl, Nat.div_div_eq_div_mul, ← pow_add, Nat.add_sub_cancel' hkl, hk]

/-- The sibling is the neighbour: `c - 1` for odd `c`, `c + 1` for even `c`. -/
theorem sibling_eq (c : ℕ) : c ^^^ 1 = if c % 2 = 1 then c - 1 else c + 1 := by
  split_ifs with h
  · exact Nat.xor_one_of_odd (Nat.odd_iff.2 h)
  · exact Nat.xor_one_of_even (Nat.even_iff.2 (by omega))

/-- A node and its sibling have the same parent. -/
theorem sibling_div_two (c : ℕ) : (c ^^^ 1) / 2 = c / 2 := by
  rw [sibling_eq]; split_ifs <;> omega

/-- The sibling of the sibling is the node. -/
theorem sibling_sibling (c : ℕ) : c ^^^ 1 ^^^ 1 = c := by
  rw [Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]

/-- `c ^^^ n = 1` exactly when `n` is the sibling of `c`. -/
theorem xor_eq_one_iff (c n : ℕ) : c ^^^ n = 1 ↔ n = c ^^^ 1 := by
  constructor
  · intro h; rw [← h, ← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor]
  · rintro rfl; rw [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor]

/-- Siblings are not ancestors of each other. -/
theorem not_isAncestor_sibling {c : ℕ} (hc : 2 ≤ c) : ¬ IsAncestor (c ^^^ 1) c := by
  -- A proper ancestor is at most half the node, but the sibling is at least `c - 1`.
  intro h
  have hne : c ^^^ 1 ≠ c := by rw [sibling_eq]; split_ifs <;> omega
  have := h.two_mul_le hne
  rw [sibling_eq] at this; split_ifs at this <;> omega

/-- Siblings are not ancestors of each other (the other direction). -/
theorem not_isAncestor_of_sibling {c : ℕ} (hc : 2 ≤ c) : ¬ IsAncestor c (c ^^^ 1) := by
  have h2 : 2 ≤ c ^^^ 1 := by rw [sibling_eq]; split_ifs <;> omega
  have := not_isAncestor_sibling h2
  rwa [sibling_sibling] at this

/-- Two siblings are never both ancestors of one node. -/
theorem not_isAncestor_both {c a : ℕ} (hc : 2 ≤ c) (h : IsAncestor c a)
    (hs : IsAncestor (c ^^^ 1) a) : False := by
  rcases h.total hs with h' | h'
  · exact not_isAncestor_of_sibling hc h'
  · exact not_isAncestor_sibling hc h'

/-- A proper ancestor of the sibling is an ancestor of the node. -/
theorem IsAncestor.of_sibling {i c : ℕ} (h : IsAncestor i (c ^^^ 1)) (hne : i ≠ c ^^^ 1) :
    IsAncestor i c := by
  have := h.to_parent hne
  rw [sibling_div_two] at this
  exact this.of_parent

/-! ## Paths above a set of nodes -/

/-- `i` is on a path above one of the nodes of `H`. -/
def OnPath (H : List ℕ) (i : ℕ) : Prop := ∃ h ∈ H, IsAncestor i h

/-- A node on a path above the queue is at most some queued node. -/
theorem OnPath.exists_le {Q : List ℕ} {i : ℕ} (h : OnPath Q i) : ∃ q ∈ Q, i ≤ q := by
  obtain ⟨q, hq, hi⟩ := h
  exact ⟨q, hq, hi.le⟩

/-- A node on a path above a subqueue is on a path above the queue. -/
theorem OnPath.mono {Q Q' : List ℕ} (hsub : ∀ q ∈ Q', OnPath Q q) {i : ℕ} (h : OnPath Q' i) :
    OnPath Q i := by
  obtain ⟨q, hq, hi⟩ := h
  obtain ⟨r, hr, hqr⟩ := hsub q hq
  exact ⟨r, hr, hi.trans hqr⟩

/-- The parent of a node on a path above `H` is on it, if it is a node. -/
theorem OnPath.parent {H : List ℕ} {c : ℕ} (h : OnPath H c) (hc : 2 ≤ c) : OnPath H (c / 2) := by
  obtain ⟨x, hx, hcx⟩ := h
  have hp : IsAncestor (c / 2) c := ⟨by omega, 1, by simp⟩
  exact ⟨x, hx, hp.trans hcx⟩

/-- The depth of the parent is one less. -/
theorem log_div_two_add_one {c : ℕ} (hc : 2 ≤ c) : Nat.log 2 (c / 2) + 1 = Nat.log 2 c := by
  rw [Nat.log_div_base]
  have := Nat.log_pos (b := 2) (by decide) hc
  omega

/-- A node's parent is its ancestor. -/
theorem isAncestor_parent {c : ℕ} (hc : 2 ≤ c) : IsAncestor (c / 2) c := ⟨by omega, 1, by simp⟩

/-- A proper ancestor of a node is the parent of an ancestor of the node. -/
theorem IsAncestor.exists_child {i a : ℕ} (h : IsAncestor i a) (hne : i ≠ a) :
    ∃ c, c / 2 = i ∧ IsAncestor c a := by
  obtain ⟨hi, k, hk⟩ := h
  rcases k with _ | k
  · simp at hk; exact absurd hk.symm hne
  · have hc : a / 2 ^ k / 2 = i := by rw [Nat.div_div_eq_div_mul, ← pow_succ, hk]
    exact ⟨a / 2 ^ k, hc, ⟨by omega, k, rfl⟩⟩

/-- The root is an ancestor of every node. -/
theorem isAncestor_one {h : ℕ} (hh : 1 ≤ h) : IsAncestor 1 h := by
  induction h using Nat.strong_induction_on with
  | _ h ih =>
    by_cases h1 : h = 1
    · subst h1; exact isAncestor_self le_rfl
    · exact (ih (h / 2) (by omega) (by omega)).of_parent

/-- Two nodes with the same parent are equal or siblings. -/
theorem eq_or_eq_sibling_of_div_two {c x : ℕ} (h : c / 2 = x / 2) : c = x ∨ c = x ^^^ 1 := by
  have := sibling_eq x
  split_ifs at this <;> omega

/-- In a tree with leaves `nl, …, 2 nl - 1`, a leaf outside a set `H` of leaves is not on the
paths above `H`: a proper descendant of a leaf would be at least `2 nl`. -/
theorem not_onPath_leaf {H : List ℕ} {nl n : ℕ} (hH : ∀ h ∈ H, h < 2 * nl) (hn : nl ≤ n)
    (hnH : n ∉ H) : ¬ OnPath H n := by
  rintro ⟨h, hh, hnh⟩
  by_cases hne : n = h
  · exact hnH (hne ▸ hh)
  · have := hnh.two_mul_le hne
    have := hH h hh
    omega

end Assay.HeapOrder
