/-
  Assay - machine-checked cryptographic reference specifications
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/hatter6822/Orbcrypt/blob/main/LICENSE
-/

module
public import Mathlib.Data.List.Infix
public import Mathlib.Data.List.TakeDrop
public import Mathlib.Data.Nat.Find

/-!
# GGM seed trees

The fixed-weight Fiat–Shamir signatures of `Assay` open only `w` of their
`t` rounds against the public key; the other `t - w` rounds are revealed by
disclosing their commitment seeds. Sending `t - w` seeds individually is
wasteful, so LESS-style schemes derive the per-round seeds from a binary
*GGM tree*: the root seed expands into two child seeds, each child into two
grandchildren, and so on, with the round seeds at the leaves. To reveal a set
of leaves the signer publishes, for each maximal subtree all of whose leaves
are revealed, only that subtree's root seed; the verifier re-expands it to
recover every leaf below. This file formalises that construction and proves
it recovers exactly the intended leaf seeds.

A node is a path from the root, a `List Bool` (`false` = left child,
`true` = right child). The leaves are any prefix-free set of paths: the paths
of length `d` for a complete tree, or paths of several lengths for a truncated
one.
The tree is parametrised by a *seed type* `S` and a deterministic expansion
`expand : S → Bool → S` giving a node's two children from the node's seed.
The concrete expansion used by LESS (SHAKE with a salt and the node index for
domain separation) and the exact byte layout of the published seeds are
refinements left to the downstream instance; the results here depend only on
`expand` being a function, i.e. on the tree being deterministic.

## Main definitions

* `SeedTree.descend expand s p` — follow the path `p` from seed `s`.
* `SeedTree.seedAt expand root ℓ` — the seed the tree assigns to node `ℓ`.
* `SeedTree.PrefixFree L` — no leaf of `L` lies below another; `depthLeaves d`
  (the complete tree of depth `d`) is prefix-free.
* `SeedTree.IsFull L P v` — every leaf of `L` below node `v` lies in `P`.
* `SeedTree.InCover L P v` — `v` is a published node: a full subtree whose
  parent is not full (the maximal full subtrees).

## Main results

* `SeedTree.descend_append` — descending is associative along concatenation,
  the determinism that makes rebuilding work.
* `SeedTree.seedAt_eq_descend_of_cover` — re-expanding a published node's seed
  recovers the true leaf seed for every leaf below it.
* `SeedTree.exists_inCover_prefix` — in a prefix-free leaf set, every revealed
  leaf has a published ancestor, so the verifier recovers all of them
  (completeness of the cover).
* `SeedTree.mem_of_inCover_prefix` — only revealed leaves have a published
  ancestor, so the verifier recovers nothing else (soundness of the cover).
-/

@[expose] public section

namespace Assay.SeedTree

variable {S : Type*}

/-- Follow a path of child selectors from a seed, expanding one level per
step. `false` takes the left child, `true` the right. -/
def descend (expand : S → Bool → S) (s : S) : List Bool → S
  | [] => s
  | b :: bs => descend expand (expand s b) bs

/-- Following the empty path leaves the seed unchanged. -/
@[simp] lemma descend_nil (expand : S → Bool → S) (s : S) :
    descend expand s [] = s := rfl

/-- Following `b :: bs` expands once along `b`, then follows `bs`. -/
lemma descend_cons (expand : S → Bool → S) (s : S) (b : Bool) (bs : List Bool) :
    descend expand s (b :: bs) = descend expand (expand s b) bs := rfl

/-- Descending along a concatenated path is descending along the parts in
turn: the determinism of the tree. -/
lemma descend_append (expand : S → Bool → S) (s : S) (p q : List Bool) :
    descend expand s (p ++ q) = descend expand (descend expand s p) q := by
  induction p generalizing s with
  | nil => simp
  | cons b bs ih => simp only [List.cons_append, descend_cons, ih]

/-- The seed the depth-`d` tree with root seed `root` assigns to the node
reached by path `ℓ`. The root is `seedAt expand root []`; the round seeds are
the values at the depth-`d` leaves. -/
def seedAt (expand : S → Bool → S) (root : S) (ℓ : List Bool) : S :=
  descend expand root ℓ

/-- The seed below node `p` along `q` is obtained by descending from `p`'s
seed: `descend_append` for `seedAt`. -/
lemma seedAt_append (expand : S → Bool → S) (root : S) (p q : List Bool) :
    seedAt expand root (p ++ q) = descend expand (seedAt expand root p) q := by
  simp only [seedAt, descend_append]

/-- Re-expanding the seed stored at an ancestor `v` of a leaf `ℓ` recovers the
leaf's seed. This is the step the verifier performs for every published node;
because `descend` is deterministic it holds for *any* ancestor, so publishing
one ancestor per revealed leaf suffices. -/
lemma seedAt_eq_descend_of_cover (expand : S → Bool → S) (root : S)
    {v ℓ : List Bool} (h : v <+: ℓ) :
    seedAt expand root ℓ = descend expand (seedAt expand root v) (ℓ.drop v.length) := by
  obtain ⟨t, rfl⟩ := h
  rw [seedAt_append]
  congr 1
  simp

/-! ## The published cover

The tree's leaves form a set `L` of paths. In a complete tree of depth `d`
they are the paths of length `d` (`depthLeaves d`); a truncated tree, as
LESS uses when the number of rounds is not a power of two, has leaves at
several depths. What the cover needs is that `L` is *prefix-free*: no leaf
lies below another.

For a set `P` of revealed leaves, a node `v` is *full* when every leaf below
it is revealed. The signer publishes the *maximal* full subtrees: a full
node of the tree whose parent (`dropLast`) is not full, or the root when it
is full. Re-expanding the seeds of exactly these nodes recovers the revealed
leaves and nothing else. -/

/-- No leaf of `L` is a proper prefix of another: the leaves of a tree. -/
def PrefixFree (L : Set (List Bool)) : Prop :=
  ∀ ℓ ∈ L, ∀ ℓ' ∈ L, ℓ <+: ℓ' → ℓ = ℓ'

/-- The leaves of the complete binary tree of depth `d`: the paths of length
`d`. -/
def depthLeaves (d : ℕ) : Set (List Bool) := {ℓ | ℓ.length = d}

/-- The leaves of a complete tree are prefix-free. -/
lemma prefixFree_depthLeaves (d : ℕ) : PrefixFree (depthLeaves d) :=
  fun _ hℓ _ hℓ' hpre => hpre.eq_of_length (hℓ.trans hℓ'.symm)

/-- Every leaf of `L` below node `v` lies in the revealed set `P`. -/
def IsFull (L : Set (List Bool)) (P : List Bool → Prop) (v : List Bool) : Prop :=
  ∀ ℓ ∈ L, v <+: ℓ → P ℓ

/-- `v` is a published node of the cover of `P`: a node of the tree (a
prefix of some leaf) whose subtree is full and maximal, i.e. `v` is the root
or its parent is not full. -/
def InCover (L : Set (List Bool)) (P : List Bool → Prop) (v : List Bool) : Prop :=
  IsFull L P v ∧ (∃ ℓ ∈ L, v <+: ℓ) ∧ (v = [] ∨ ¬ IsFull L P v.dropLast)

/-- Soundness of the cover: a leaf below a published node is revealed, so
re-expanding the published seeds recovers only intended leaves. -/
lemma mem_of_inCover_prefix {L : Set (List Bool)} {P : List Bool → Prop} {v ℓ : List Bool}
    (hv : InCover L P v) (hℓ : ℓ ∈ L) (hpre : v <+: ℓ) : P ℓ :=
  hv.1 ℓ hℓ hpre

/-- In a prefix-free leaf set, a revealed leaf is a full subtree of itself:
its only leaf descendant is itself. -/
lemma isFull_self {L : Set (List Bool)} {P : List Bool → Prop} {ℓ : List Bool}
    (hL : PrefixFree L) (hℓ : ℓ ∈ L) (hP : P ℓ) : IsFull L P ℓ := by
  intro ℓ' hℓ' hpre
  rw [← hL ℓ hℓ ℓ' hℓ' hpre]; exact hP

/-- Completeness of the cover: in a prefix-free leaf set, every revealed leaf
has a published ancestor, so the verifier recovers all of them. The ancestor
is the shortest full prefix of the leaf; its parent is not full by
minimality. -/
lemma exists_inCover_prefix {L : Set (List Bool)} {P : List Bool → Prop} {ℓ : List Bool}
    (hL : PrefixFree L) (hℓ : ℓ ∈ L) (hP : P ℓ) :
    ∃ v, InCover L P v ∧ v <+: ℓ := by
  classical
  -- The leaf itself is full; take the shortest full prefix.
  have hd : IsFull L P (ℓ.take ℓ.length) := by
    rw [List.take_length]; exact isFull_self hL hℓ hP
  have hex : ∃ k, IsFull L P (ℓ.take k) := ⟨ℓ.length, hd⟩
  obtain ⟨k₀, hfull, hmin⟩ :
      ∃ k, IsFull L P (ℓ.take k) ∧ ∀ m, m < k → ¬ IsFull L P (ℓ.take m) :=
    ⟨Nat.find hex, Nat.find_spec hex, fun m hm => Nat.find_min hex hm⟩
  have hk0 : k₀ ≤ ℓ.length := by
    by_contra h
    exact hmin _ (by omega) hd
  refine ⟨ℓ.take k₀, ⟨hfull, ⟨ℓ, hℓ, List.take_prefix _ _⟩, ?_⟩, List.take_prefix _ _⟩
  rcases Nat.eq_zero_or_pos k₀ with h0 | hpos
  · exact Or.inl (by rw [h0]; rfl)
  · refine Or.inr ?_
    have hdl : (ℓ.take k₀).dropLast = ℓ.take (k₀ - 1) := by
      rw [List.dropLast_take_eq_take_dropLast, List.dropLast_eq_take, List.take_take]
      congr 1
      omega
    rw [hdl]
    exact hmin _ (Nat.sub_lt hpos Nat.one_pos)

end Assay.SeedTree
