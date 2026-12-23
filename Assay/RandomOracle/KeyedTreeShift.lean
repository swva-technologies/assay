/-
  Assay - machine-checked cryptographic reference specifications
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/hatter6822/Orbcrypt/blob/main/LICENSE
-/
module
public import Assay.RandomOracle.KeyedTree

/-!
# Changing what a keyed tree's hybrid view shows at one node

In a hybrid view of a keyed tree (`KeyedTree.hybridView`), a marked node above the hybrid's depth
draws its outputs from the ideal family. If that draw is invariant in distribution under a map
`φ` of the outputs, and `φ` changes neither the children's keys nor anything the view shows but
through a map `f` of the shown part, then the hybrid view is invariant in distribution under
applying `f` at that node (`hybridView_mapAt_evalDistEq`). With uniform outputs and `φ` a xor by
a constant, this says that the shown part of an ideal output can be shifted by any constant.

The proof follows the recursion of the hybrids: the view of the subtree at `β` shows nothing
outside that subtree (`hybridStep_restrict`), so at most one child's view meets the node. The
same recursion says what a hybrid view can show at a node: nothing, or the node's `reveal` of
outputs drawn ideally, drawn at the hybrid's depth, or generated under some key
(`hybridStep_revealed`), and at a node reached through marked internal nodes it is the latter
(`hybridStep_marked`).

## Main definitions

* `Assay.RandomOracle.KeyedTree.isBelow` — whether a node lies in the subtree at another.
* `Assay.RandomOracle.TreeView.restrict`, `Assay.RandomOracle.TreeView.mapAt` — a view restricted
  to some nodes, and a view with what it shows at one node changed.

## Main statements

* `Assay.RandomOracle.KeyedTree.hybridStep_restrict` — the hybrids show nothing outside the
  subtree they start at.
* `Assay.RandomOracle.KeyedTree.hybridView_mapAt_evalDistEq` — the hybrid view is invariant in
  distribution under `f` at a node whose ideal outputs are invariant under `φ`.
* `Assay.RandomOracle.KeyedTree.hybridStep_revealed` — what a hybrid view can show at a node.
* `Assay.RandomOracle.forall₂_of_mem_support_mapM` — the outputs of a list of draws lie in the
  draws' supports.
* `Assay.RandomOracle.KeyedTree.hybridStep_marked` — at a node reached through marked internal
  nodes, a hybrid view shows the node's revealed outputs.
* `Assay.RandomOracle.map_shift_invariant_evalDistEq` — a distribution invariant under every
  shift is invariant under the shift that an invariant of the outcome chooses;
  `map_shift_invariant_evalDistEq_of_support` needs the invariant only on the support.
-/

@[expose] public section

open OracleComp OracleSpec

namespace Assay.RandomOracle

/-- The outputs of a list of draws lie, one by one, in the supports of the draws. -/
theorem forall₂_of_mem_support_mapM {α β : Type} (f : α → ProbComp β) :
    ∀ (l : List α) (outs : List β), outs ∈ support (l.mapM f) →
      List.Forall₂ (fun b a => b ∈ support (f a)) outs l
  | [], outs, h => by simp at h; subst h; exact .nil
  | a :: l, outs, h => by
    simp only [List.mapM_cons, bind_pure_comp, support_bind, support_map, Set.mem_iUnion,
      Set.mem_image] at h
    obtain ⟨b, hb, outs', hout, rfl⟩ := h
    exact .cons hb (forall₂_of_mem_support_mapM f l outs' hout)

namespace TreeView

variable {K Y : Type}

/-- The view on the nodes satisfying `P`, showing nothing elsewhere. -/
def restrict (P : ℕ → Bool) (V : TreeView K Y) : TreeView K Y :=
  fun β => if P β then V β else (none, [])

/-- The view with what it shows at node `α` changed by `f`. -/
def mapAt (α : ℕ) (f : List Y → List Y) (V : TreeView K Y) : TreeView K Y :=
  fun β => if β = α then ((V β).1, f (V β).2) else V β

/-- A change of what a view shows at a node keeps the keys it shows. -/
theorem mapAt_fst (α : ℕ) (f : List Y → List Y) (V : TreeView K Y) (β : ℕ) :
    (V.mapAt α f β).1 = (V β).1 := by
  unfold mapAt; split_ifs <;> rfl

/-- A change at a node where a view shows nothing that `f` keeps empty leaves the view. -/
theorem mapAt_of_snd_eq_nil {α : ℕ} {f : List Y → List Y} (hf : f [] = []) {V : TreeView K Y}
    (h : (V α).2 = []) : V.mapAt α f = V := by
  funext β
  unfold mapAt
  split_ifs with hβ
  · subst hβ; exact Prod.ext rfl (by simp [h, hf])
  · rfl

/-- A change at a node commutes with merging, when one of the two views shows nothing there. -/
theorem mapAt_merge {α : ℕ} {f : List Y → List Y} (hf : f [] = []) {a b : TreeView K Y}
    (h : (a α).2 = [] ∨ (b α).2 = []) :
    (a.merge b).mapAt α f = (a.mapAt α f).merge (b.mapAt α f) := by
  funext β
  unfold mapAt merge
  split_ifs with hβ
  · subst hβ
    rcases h with h | h <;> simp [h, hf]
  · simp [hβ]

end TreeView

namespace KeyedTree

/-- Whether node `γ` lies in the subtree at `β`, in heap order: some ancestor of `γ`, or `γ`
itself, is `β`. -/
def isBelow (β γ : ℕ) : Bool := (List.range (γ + 2)).any fun n => (γ + 1) / 2 ^ n == β + 1

theorem isBelow_iff {β γ : ℕ} : isBelow β γ = true ↔ ∃ n, (γ + 1) / 2 ^ n = β + 1 := by
  unfold isBelow
  simp only [List.any_eq_true, List.mem_range, beq_iff_eq]
  constructor
  · rintro ⟨n, -, h⟩; exact ⟨n, h⟩
  · rintro ⟨n, h⟩
    refine ⟨n, ?_, h⟩
    by_contra hn
    have hlt : γ + 1 < 2 ^ n := lt_of_lt_of_le (by omega) (Nat.lt_two_pow_self (n := n)).le
    rw [Nat.div_eq_of_lt hlt] at h
    omega

theorem isBelow_self (β : ℕ) : isBelow β β = true := isBelow_iff.2 ⟨0, by simp⟩

/-- Every node is below the root. -/
theorem isBelow_zero (β : ℕ) : isBelow 0 β = true := by
  refine isBelow_iff.2 ⟨Nat.log 2 (β + 1), ?_⟩
  have h1 := Nat.pow_log_le_self 2 (Nat.succ_ne_zero β)
  have h2 := Nat.lt_pow_succ_log_self (b := 2) (by omega) (β + 1)
  have hq : 1 ≤ (β + 1) / 2 ^ Nat.log 2 (β + 1) := (Nat.one_le_div_iff (by positivity)).2 h1
  have hq' : (β + 1) / 2 ^ Nat.log 2 (β + 1) < 2 :=
    (Nat.div_lt_iff_lt_mul (by positivity)).2 (by rw [pow_succ] at h2; omega)
  omega

/-- A node above the left child of `α` is that child or above `α`. -/
theorem isBelow_two_mul_add_one {γ α : ℕ} (h : isBelow γ (2 * α + 1) = true) :
    γ = 2 * α + 1 ∨ ∃ n, (α + 1) / 2 ^ n = γ + 1 := by
  obtain ⟨n, hn⟩ := isBelow_iff.1 h
  rcases n with _ | n
  · simp at hn; omega
  · right; refine ⟨n, ?_⟩
    rw [pow_succ', ← Nat.div_div_eq_div_mul, show (2 * α + 1 + 1) / 2 = α + 1 by omega] at hn
    exact hn

/-- A node below a child is below its parent. -/
theorem isBelow_of_left {β γ : ℕ} (h : isBelow (2 * β + 1) γ = true) : isBelow β γ = true := by
  obtain ⟨n, hn⟩ := isBelow_iff.1 h
  refine isBelow_iff.2 ⟨n + 1, ?_⟩
  rw [pow_succ, ← Nat.div_div_eq_div_mul, hn]; omega

/-- A node below a child is below its parent. -/
theorem isBelow_of_right {β γ : ℕ} (h : isBelow (2 * β + 2) γ = true) : isBelow β γ = true := by
  obtain ⟨n, hn⟩ := isBelow_iff.1 h
  refine isBelow_iff.2 ⟨n + 1, ?_⟩
  rw [pow_succ, ← Nat.div_div_eq_div_mul, hn]; omega

/-- A node strictly below `β` is below one of its children. -/
theorem isBelow_child_of_ne {β γ : ℕ} (h : isBelow β γ = true) (hne : γ ≠ β) :
    isBelow (2 * β + 1) γ = true ∨ isBelow (2 * β + 2) γ = true := by
  obtain ⟨n, hn⟩ := isBelow_iff.1 h
  rcases n with _ | n
  · simp at hn; omega
  · rw [pow_succ, ← Nat.div_div_eq_div_mul] at hn
    have h2 : (γ + 1) / 2 ^ n = 2 * β + 2 ∨ (γ + 1) / 2 ^ n = 2 * β + 3 := by omega
    rcases h2 with h2 | h2
    · exact Or.inl (isBelow_iff.2 ⟨n, h2⟩)
    · exact Or.inr (isBelow_iff.2 ⟨n, h2⟩)

/-- No node is below both children. -/
theorem not_isBelow_left_and_right {β γ : ℕ} (hl : isBelow (2 * β + 1) γ = true)
    (hr : isBelow (2 * β + 2) γ = true) : False := by
  obtain ⟨a, ha⟩ := isBelow_iff.1 hl
  obtain ⟨b, hb⟩ := isBelow_iff.1 hr
  have hdiv : ∀ x y : ℕ, x < y → (γ + 1) / 2 ^ y = (γ + 1) / 2 ^ x / 2 ^ (y - x) := by
    intro x y hxy
    rw [Nat.div_div_eq_div_mul, ← pow_add, Nat.add_sub_cancel' hxy.le]
  have hhalf : ∀ z n : ℕ, 0 < n → z / 2 ^ n ≤ z / 2 := fun z n hn =>
    Nat.div_le_div_left (by simpa using Nat.pow_le_pow_right (by omega) hn) (by omega)
  rcases lt_trichotomy a b with hab | hab | hab
  · have h1 := hdiv a b hab
    rw [ha, hb] at h1
    have h2 := hhalf (2 * β + 2) (b - a) (by omega)
    have h3 : (2 * β + 2) / 2 = β + 1 := by omega
    rw [← h1] at h2
    omega
  · subst hab; omega
  · have h1 := hdiv b a hab
    rw [ha, hb] at h1
    have h2 := hhalf (2 * β + 3) (a - b) (by omega)
    have h3 : (2 * β + 3) / 2 = β + 1 := by omega
    rw [← h1] at h2
    omega

/-- A node is not below its children. -/
theorem isBelow_left_self (β : ℕ) : isBelow (2 * β + 1) β = false := by
  rw [Bool.eq_false_iff]; intro h
  obtain ⟨n, hn⟩ := isBelow_iff.1 h
  have := Nat.div_le_self (β + 1) (2 ^ n); omega

/-- A node is not below its children. -/
theorem isBelow_right_self (β : ℕ) : isBelow (2 * β + 2) β = false := by
  rw [Bool.eq_false_iff]; intro h
  obtain ⟨n, hn⟩ := isBelow_iff.1 h
  have := Nat.div_le_self (β + 1) (2 ^ n); omega

variable {K X Y : Type} (T : KeyedTree K X Y)

/-- A view of one node, restricted to its subtree, is itself. -/
theorem single_restrict (α : ℕ) (v : Option K × List Y) :
    (TreeView.single α v).restrict (isBelow α) = TreeView.single α v := by
  funext γ
  unfold TreeView.restrict TreeView.single
  by_cases hγ : γ = α
  · subst hγ; simp [isBelow_self]
  · simp [hγ]

/-- Restricting a node's view to its subtree, when the children's views are restricted to theirs,
changes nothing. -/
theorem nodeView_restrict (α : ℕ) (outs : List Y) (vl vr : TreeView K Y) :
    (T.nodeView α outs (vl.restrict (isBelow (2 * α + 1))) (vr.restrict (isBelow (2 * α + 2)))).restrict
        (isBelow α) =
      T.nodeView α outs (vl.restrict (isBelow (2 * α + 1))) (vr.restrict (isBelow (2 * α + 2))) := by
  funext γ
  unfold TreeView.restrict
  split_ifs with hγ
  · rfl
  · have hne : γ ≠ α := fun h => by subst h; simp [isBelow_self] at hγ
    have hl : isBelow (2 * α + 1) γ = false := by
      rw [Bool.eq_false_iff]; exact fun h => hγ (isBelow_of_left h)
    have hr : isBelow (2 * α + 2) γ = false := by
      rw [Bool.eq_false_iff]; exact fun h => hγ (isBelow_of_right h)
    simp [nodeView, TreeView.merge, TreeView.single, hne, hl, hr]

/-- **The real view of the subtree at `α` shows nothing outside it.** -/
theorem realView_restrict (α : ℕ) (k : K) :
    (T.realView α k).restrict (isBelow α) = T.realView α k := by
  rw [realView]
  split_ifs with hm hi
  · have hl := realView_restrict (2 * α + 1) (T.childKeys α ((T.points α).map (T.gen k))).1
    have hr := realView_restrict (2 * α + 2) (T.childKeys α ((T.points α).map (T.gen k))).2
    simp only
    rw [← hl, ← hr, T.nodeView_restrict]
  · exact single_restrict α _
  · exact single_restrict α _
termination_by T.inner - α
decreasing_by all_goals omega

section Hybrid

variable (ideal : X → ProbComp Y) (d : ℕ) (atD : ℕ → K → ProbComp (List Y))

/-- One marked inner node above depth `d`, unfolded. -/
theorem hybridStep_of_marked_inner {e α : ℕ} (k : K) (hm : T.marked α = true) (he : e < d)
    (hi : α < T.inner) :
    T.hybridStep ideal d atD e α k = (do
      let outs ← (T.points α).mapM ideal
      let vl ← T.hybridStep ideal d atD (e + 1) (2 * α + 1) (T.childKeys α outs).1
      let vr ← T.hybridStep ideal d atD (e + 1) (2 * α + 2) (T.childKeys α outs).2
      pure (T.nodeView α outs vl vr)) := by
  rw [hybridStep, ite_eq_left_of_eq_true _ _ (eq_true ⟨hm, he⟩)]
  simp only [hi, ↓reduceIte]

/-- One marked leaf above depth `d`, unfolded. -/
theorem hybridStep_of_marked_leaf {e α : ℕ} (k : K) (hm : T.marked α = true) (he : e < d)
    (hi : ¬α < T.inner) :
    T.hybridStep ideal d atD e α k = (do
      let outs ← (T.points α).mapM ideal
      pure (TreeView.single α (none, T.reveal α outs))) := by
  rw [hybridStep, ite_eq_left_of_eq_true _ _ (eq_true ⟨hm, he⟩)]
  simp only [hi, ↓reduceIte]

/-- An unmarked node shows its key. -/
theorem hybridStep_of_unmarked {e α : ℕ} (k : K) (hm : T.marked α = false) :
    T.hybridStep ideal d atD e α k = pure (TreeView.single α (some k, [])) := by
  rw [hybridStep, ite_eq_right_of_eq_false _ _ (eq_false (by simp [hm])),
    ite_eq_right_of_eq_false _ _ (eq_false (by simp [hm])), realView]
  simp [hm]

/-- **The hybrids from the subtree at `α` show nothing outside it.** -/
theorem hybridStep_restrict (e α : ℕ) (k : K) :
    (fun V => V.restrict (isBelow α)) <$> T.hybridStep ideal d atD e α k =
      T.hybridStep ideal d atD e α k := by
  by_cases hm : T.marked α = true
  · by_cases he : e < d
    · by_cases hi : α < T.inner
      · rw [T.hybridStep_of_marked_inner ideal d atD k hm he hi]
        have key : ∀ outs : List Y, (do
            let vl ← T.hybridStep ideal d atD (e + 1) (2 * α + 1) (T.childKeys α outs).1
            let vr ← T.hybridStep ideal d atD (e + 1) (2 * α + 2) (T.childKeys α outs).2
            pure (T.nodeView α outs vl vr)) = (do
            let vl ← T.hybridStep ideal d atD (e + 1) (2 * α + 1) (T.childKeys α outs).1
            let vr ← T.hybridStep ideal d atD (e + 1) (2 * α + 2) (T.childKeys α outs).2
            pure (T.nodeView α outs (vl.restrict (isBelow (2 * α + 1)))
              (vr.restrict (isBelow (2 * α + 2))))) := fun outs => by
          conv_lhs => rw [← hybridStep_restrict (e + 1) (2 * α + 1),
            ← hybridStep_restrict (e + 1) (2 * α + 2)]
          simp only [bind_map_left]
        simp only [key, map_bind, map_pure, T.nodeView_restrict]
      · rw [T.hybridStep_of_marked_leaf ideal d atD k hm he hi]
        simp only [map_bind, map_pure]
        refine bind_congr fun outs => ?_
        rw [single_restrict]
    · by_cases hed : e = d
      · rw [hybridStep, ite_eq_right_of_eq_false _ _ (eq_false (by omega)),
          ite_eq_left_of_eq_true _ _ (eq_true ⟨hm, hed⟩)]
        simp only [map_bind]
        refine bind_congr fun outs => ?_
        split_ifs with hi
        · rw [map_pure, ← T.realView_restrict (2 * α + 1), ← T.realView_restrict (2 * α + 2),
            T.nodeView_restrict]
        · rw [map_pure, single_restrict]
      · rw [hybridStep, ite_eq_right_of_eq_false _ _ (eq_false (by omega)),
          ite_eq_right_of_eq_false _ _ (eq_false (by omega)), map_pure, T.realView_restrict]
  · rw [T.hybridStep_of_unmarked ideal d atD k (by simpa using hm), map_pure]
    rw [single_restrict]
termination_by T.inner - α
decreasing_by all_goals omega

/-- **Changing what one node shows keeps the hybrids' distribution**: for a node `α₀` reached
above depth `d` from `(e, α)`, if its ideal outputs are invariant in distribution under `φ`,
and `φ` changes neither its children's keys nor what it shows but through `f`, then applying `f`
at `α₀` keeps the hybrid from `(e, α)` in distribution. -/
theorem hybridStep_mapAt_evalDistEq (α₀ : ℕ) (φ f : List Y → List Y) (hf : f [] = [])
    (hout : φ <$> (T.points α₀).mapM ideal =ᵈ (T.points α₀).mapM ideal)
    (hchild : α₀ < T.inner → ∀ outs, T.childKeys α₀ (φ outs) = T.childKeys α₀ outs)
    (hrev : ∀ outs, T.reveal α₀ (φ outs) = f (T.reveal α₀ outs)) (e α : ℕ) (k : K)
    (hdep : ∀ n, (α₀ + 1) / 2 ^ n = α + 1 → e + n < d) :
    TreeView.mapAt α₀ f <$> T.hybridStep ideal d atD e α k =ᵈ T.hybridStep ideal d atD e α k := by
  -- Strategy: outside the subtree at `α` nothing changes (`hybridStep_restrict`). At `α₀` the
  -- outputs are drawn through `φ`; strictly above it, exactly one child's view meets `α₀`.
  by_cases hb : isBelow α α₀ = true
  swap
  · conv_lhs => rw [← T.hybridStep_restrict ideal d atD e α k]
    rw [Functor.map_map]
    have hid : (fun V : TreeView K Y => (V.restrict (isBelow α)).mapAt α₀ f) =
        fun V => V.restrict (isBelow α) := by
      funext V
      exact TreeView.mapAt_of_snd_eq_nil hf (by simp [TreeView.restrict, hb])
    rw [hid, T.hybridStep_restrict]
  obtain ⟨n₀, hn₀⟩ := isBelow_iff.1 hb
  have hed : e < d := by have := hdep n₀ hn₀; omega
  by_cases hm : T.marked α = true
  swap
  · rw [T.hybridStep_of_unmarked ideal d atD k (by simpa using hm), map_pure,
      TreeView.mapAt_of_snd_eq_nil hf (by simp [TreeView.single]; split_ifs <;> rfl)]
  by_cases hi : α < T.inner
  swap
  · rw [T.hybridStep_of_marked_leaf ideal d atD k hm hed hi]
    simp only [map_bind, map_pure]
    by_cases hα : α = α₀
    · subst hα
      have h1 : ∀ outs : List Y, TreeView.mapAt α f (TreeView.single (K := K) α (none, T.reveal α outs)) =
          TreeView.single (K := K) α (none, T.reveal α (φ outs)) := by
        intro outs
        funext γ
        unfold TreeView.mapAt TreeView.single
        split_ifs with hγ
        · rw [hrev]
        · rfl
      simp only [h1]
      have := hout.bind_left
        (fun outs => (pure (TreeView.single (K := K) α (none, T.reveal α outs)) : ProbComp _))
      rwa [bind_map_left] at this
    · have h1 : ∀ outs : List Y, TreeView.mapAt α₀ f (TreeView.single (K := K) α (none, T.reveal α outs)) =
          TreeView.single (K := K) α (none, T.reveal α outs) := fun outs =>
        TreeView.mapAt_of_snd_eq_nil hf (by simp [TreeView.single, Ne.symm hα])
      simp only [h1]
      exact .rfl
  rw [T.hybridStep_of_marked_inner ideal d atD k hm hed hi]
  -- The children's views, restricted to their subtrees.
  have key : ∀ outs : List Y, (do
      let vl ← T.hybridStep ideal d atD (e + 1) (2 * α + 1) (T.childKeys α outs).1
      let vr ← T.hybridStep ideal d atD (e + 1) (2 * α + 2) (T.childKeys α outs).2
      pure (T.nodeView α outs vl vr)) = (do
      let vl ← T.hybridStep ideal d atD (e + 1) (2 * α + 1) (T.childKeys α outs).1
      let vr ← T.hybridStep ideal d atD (e + 1) (2 * α + 2) (T.childKeys α outs).2
      pure (T.nodeView α outs (vl.restrict (isBelow (2 * α + 1)))
        (vr.restrict (isBelow (2 * α + 2))))) := fun outs => by
    conv_lhs => rw [← T.hybridStep_restrict ideal d atD (e + 1) (2 * α + 1),
      ← T.hybridStep_restrict ideal d atD (e + 1) (2 * α + 2)]
    simp only [bind_map_left]
  simp only [key, map_bind, map_pure]
  by_cases hα : α = α₀
  · subst hα
    have h1 : ∀ (outs : List Y) (vl vr : TreeView K Y), TreeView.mapAt α f
        (T.nodeView α outs (vl.restrict (isBelow (2 * α + 1))) (vr.restrict (isBelow (2 * α + 2)))) =
        T.nodeView α (φ outs) (vl.restrict (isBelow (2 * α + 1)))
          (vr.restrict (isBelow (2 * α + 2))) := fun outs vl vr => by
      funext γ
      by_cases hγ : γ = α
      · subst hγ
        simp [TreeView.mapAt, nodeView, TreeView.merge, TreeView.single, TreeView.restrict, hrev,
          isBelow_left_self, isBelow_right_self]
      · simp [TreeView.mapAt, nodeView, TreeView.merge, TreeView.single, hγ]
    simp only [h1]
    let G := fun outs : List Y => (do
      let vl ← T.hybridStep ideal d atD (e + 1) (2 * α + 1) (T.childKeys α outs).1
      let vr ← T.hybridStep ideal d atD (e + 1) (2 * α + 2) (T.childKeys α outs).2
      pure (T.nodeView α outs (vl.restrict (isBelow (2 * α + 1)))
        (vr.restrict (isBelow (2 * α + 2)))))
    calc _ = (φ <$> (T.points α).mapM ideal) >>= G := by
          rw [bind_map_left]
          refine bind_congr fun a => ?_
          simp only [hchild hi a]
      _ =ᵈ (T.points α).mapM ideal >>= G := hout.bind_left G
  · -- Exactly one child's subtree holds `α₀`.
    have hdepL : ∀ n, (α₀ + 1) / 2 ^ n = 2 * α + 1 + 1 → e + 1 + n < d := fun n hn => by
      have := hdep (n + 1) (by rw [pow_succ, ← Nat.div_div_eq_div_mul, hn]; omega); omega
    have hdepR : ∀ n, (α₀ + 1) / 2 ^ n = 2 * α + 2 + 1 → e + 1 + n < d := fun n hn => by
      have := hdep (n + 1) (by rw [pow_succ, ← Nat.div_div_eq_div_mul, hn]; omega); omega
    have h1 : ∀ (outs : List Y) (vl vr : TreeView K Y), TreeView.mapAt α₀ f
        (T.nodeView α outs (vl.restrict (isBelow (2 * α + 1))) (vr.restrict (isBelow (2 * α + 2)))) =
        T.nodeView α outs ((vl.restrict (isBelow (2 * α + 1))).mapAt α₀ f)
          ((vr.restrict (isBelow (2 * α + 2))).mapAt α₀ f) := fun outs vl vr => by
      unfold nodeView
      rw [TreeView.mapAt_merge hf (Or.inl (by simp [TreeView.single, Ne.symm hα])),
        TreeView.mapAt_of_snd_eq_nil hf (V := TreeView.single α _)
          (by simp [TreeView.single, Ne.symm hα])]
      congr 1
      refine TreeView.mapAt_merge hf ?_
      by_cases hl : isBelow (2 * α + 1) α₀ = true
      · have hr : isBelow (2 * α + 2) α₀ = false := by
          rw [Bool.eq_false_iff]; exact fun hr => not_isBelow_left_and_right hl hr
        exact Or.inr (by simp [TreeView.restrict, hr])
      · exact Or.inl (by simp [TreeView.restrict, hl])
    simp only [h1]
    refine EvalDistEq.bind_right _ fun outs => ?_
    have ihL := hybridStep_mapAt_evalDistEq α₀ φ f hf hout hchild hrev (e + 1) (2 * α + 1)
      (T.childKeys α outs).1 hdepL
    have ihR := hybridStep_mapAt_evalDistEq α₀ φ f hf hout hchild hrev (e + 1) (2 * α + 2)
      (T.childKeys α outs).2 hdepR
    rw [← T.hybridStep_restrict ideal d atD (e + 1) (2 * α + 1)] at ihL
    rw [← T.hybridStep_restrict ideal d atD (e + 1) (2 * α + 2)] at ihR
    rw [Functor.map_map] at ihL ihR
    calc _ = (do
          let vl ← (fun V => (V.restrict (isBelow (2 * α + 1))).mapAt α₀ f) <$>
            T.hybridStep ideal d atD (e + 1) (2 * α + 1) (T.childKeys α outs).1
          let vr ← (fun V => (V.restrict (isBelow (2 * α + 2))).mapAt α₀ f) <$>
            T.hybridStep ideal d atD (e + 1) (2 * α + 2) (T.childKeys α outs).2
          pure (T.nodeView α outs vl vr)) := by simp only [bind_map_left]
      _ =ᵈ (do
          let vl ← (fun V => V.restrict (isBelow (2 * α + 1))) <$>
            T.hybridStep ideal d atD (e + 1) (2 * α + 1) (T.childKeys α outs).1
          let vr ← (fun V => V.restrict (isBelow (2 * α + 2))) <$>
            T.hybridStep ideal d atD (e + 1) (2 * α + 2) (T.childKeys α outs).2
          pure (T.nodeView α outs vl vr)) :=
        ihL.bind_congr fun _ => ihR.bind_congr fun _ => .rfl
      _ = _ := by simp only [bind_map_left]
termination_by T.inner - α
decreasing_by all_goals omega

/-- **Changing what one node shows keeps the hybrid view's distribution**: `hybridStep_mapAt_evalDistEq`
from the root, for a node above depth `d`. -/
theorem hybridView_mapAt_evalDistEq (α₀ : ℕ) (φ f : List Y → List Y) (hf : f [] = [])
    (hout : φ <$> (T.points α₀).mapM ideal =ᵈ (T.points α₀).mapM ideal)
    (hchild : α₀ < T.inner → ∀ outs, T.childKeys α₀ (φ outs) = T.childKeys α₀ outs)
    (hrev : ∀ outs, T.reveal α₀ (φ outs) = f (T.reveal α₀ outs)) (k : K)
    (hdep : Nat.log 2 (α₀ + 1) < d) :
    TreeView.mapAt α₀ f <$> T.hybridView ideal d k =ᵈ T.hybridView ideal d k := by
  refine T.hybridStep_mapAt_evalDistEq ideal d _ α₀ φ f hf hout hchild hrev 0 0 k fun n hn => ?_
  have h1 : 2 ^ n ≤ α₀ + 1 := by
    by_contra h; rw [not_le] at h; rw [Nat.div_eq_of_lt h] at hn; omega
  have : n ≤ Nat.log 2 (α₀ + 1) := Nat.le_log_of_pow_le (by norm_num) h1
  omega

end Hybrid

/-! ### What a hybrid view shows -/

section Revealed

/-- At a node, a node view shows its own outputs, or what one child's view shows there, when the
children's views show nothing outside their subtrees. -/
theorem nodeView_apply_snd (α : ℕ) (outs : List Y) (vl vr : TreeView K Y)
    (hl : vl.restrict (isBelow (2 * α + 1)) = vl) (hr : vr.restrict (isBelow (2 * α + 2)) = vr)
    (β : ℕ) :
    (T.nodeView α outs vl vr β).2 = if β = α then T.reveal α outs else (vl β).2 ++ (vr β).2 := by
  unfold nodeView TreeView.merge TreeView.single
  by_cases hβ : β = α
  · subst hβ
    have h1 : (vl β).2 = [] := by
      rw [← hl]; simp [TreeView.restrict, isBelow_left_self]
    have h2 : (vr β).2 = [] := by
      rw [← hr]; simp [TreeView.restrict, isBelow_right_self]
    simp [h1, h2]
  · simp [hβ]

variable (G : ℕ → List Y → Prop)

/-- Two children's views, each showing nothing outside its subtree, show at a node what one of
them shows. -/
theorem append_revealed (α : ℕ) (vl vr : TreeView K Y)
    (hl : vl.restrict (isBelow (2 * α + 1)) = vl) (hr : vr.restrict (isBelow (2 * α + 2)) = vr)
    (β : ℕ) (hvl : (vl β).2 = [] ∨ G β (vl β).2) (hvr : (vr β).2 = [] ∨ G β (vr β).2) :
    (vl β).2 ++ (vr β).2 = [] ∨ G β ((vl β).2 ++ (vr β).2) := by
  by_cases hb : isBelow (2 * α + 1) β = true
  · have h : (vr β).2 = [] := by
      rw [← hr]
      have : isBelow (2 * α + 2) β = false := by
        rw [Bool.eq_false_iff]; exact fun h => not_isBelow_left_and_right hb h
      simp [TreeView.restrict, this]
    rw [h, List.append_nil]; exact hvl
  · have h : (vl β).2 = [] := by
      rw [← hl]; simp [TreeView.restrict, hb]
    rw [h, List.nil_append]; exact hvr

/-- **What a real view shows**: at each node, nothing, or `reveal` of the generator's outputs under
some key, when `G` holds of those. -/
theorem realView_revealed (hreal : ∀ β k, G β (T.reveal β ((T.points β).map (T.gen k))))
    (α : ℕ) (k : K) (β : ℕ) : ((T.realView α k) β).2 = [] ∨ G β ((T.realView α k) β).2 := by
  rw [realView]
  split_ifs with hm hi
  · have hl := realView_revealed hreal (2 * α + 1) (T.childKeys α ((T.points α).map (T.gen k))).1 β
    have hr := realView_revealed hreal (2 * α + 2) (T.childKeys α ((T.points α).map (T.gen k))).2 β
    simp only
    rw [T.nodeView_apply_snd _ _ _ _ (T.realView_restrict _ _) (T.realView_restrict _ _)]
    split_ifs with hβ
    · subst hβ; exact .inr (hreal β k)
    · exact append_revealed G α _ _ (T.realView_restrict _ _) (T.realView_restrict _ _) β hl hr
  · simp only [TreeView.single]
    split_ifs with hβ
    · subst hβ; exact .inr (hreal β k)
    · exact .inl rfl
  · unfold TreeView.single
    split_ifs <;> exact .inl rfl
termination_by T.inner - α
decreasing_by all_goals omega

/-- **A real view shows the marked nodes**: at a node below `α` reached through marked internal
nodes, `reveal` of the generator's outputs, when `G` holds of those. -/
theorem realView_marked (hreal : ∀ β k, G β (T.reveal β ((T.points β).map (T.gen k))))
    (α : ℕ) (k : K) {β : ℕ} (hb : isBelow α β = true)
    (hpath : ∀ γ, isBelow α γ = true → isBelow γ β = true → T.marked γ = true)
    (hinner : ∀ γ, isBelow α γ = true → isBelow γ β = true → γ ≠ β → γ < T.inner) :
    G β ((T.realView α k) β).2 := by
  have hm := hpath α (isBelow_self α) hb
  rw [realView]
  simp only [hm, ↓reduceIte]
  by_cases hβ : β = α
  · subst hβ
    split_ifs with hi
    · rw [T.nodeView_apply_snd _ _ _ _ (T.realView_restrict _ _) (T.realView_restrict _ _)]
      simp only [↓reduceIte]; exact hreal β k
    · simp only [TreeView.single, ↓reduceIte]; exact hreal β k
  have hi := hinner α (isBelow_self α) hb (Ne.symm hβ)
  simp only [hi, ↓reduceIte]
  rw [T.nodeView_apply_snd _ _ _ _ (T.realView_restrict _ _) (T.realView_restrict _ _)]
  simp only [hβ, ↓reduceIte]
  rcases isBelow_child_of_ne hb hβ with hc | hc
  · have hr : ((T.realView (2 * α + 2) (T.childKeys α ((T.points α).map (T.gen k))).2) β).2
        = [] := by
      rw [← T.realView_restrict (2 * α + 2)]
      have : isBelow (2 * α + 2) β = false := by
        rw [Bool.eq_false_iff]; exact fun h => not_isBelow_left_and_right hc h
      simp [TreeView.restrict, this]
    rw [hr, List.append_nil]
    exact realView_marked hreal _ _ hc (fun γ h1 h2 => hpath γ (isBelow_of_left
      h1) h2) (fun γ h1 h2 h3 => hinner γ (isBelow_of_left h1) h2 h3)
  · have hl : ((T.realView (2 * α + 1) (T.childKeys α ((T.points α).map (T.gen k))).1) β).2
        = [] := by
      rw [← T.realView_restrict (2 * α + 1)]
      have : isBelow (2 * α + 1) β = false := by
        rw [Bool.eq_false_iff]; exact fun h => not_isBelow_left_and_right h hc
      simp [TreeView.restrict, this]
    rw [hl, List.nil_append]
    exact realView_marked hreal _ _ hc (fun γ h1 h2 => hpath γ (isBelow_of_right h1) h2)
      (fun γ h1 h2 h3 => hinner γ (isBelow_of_right h1) h2 h3)
termination_by T.inner - α
decreasing_by all_goals omega

variable (ideal : X → ProbComp Y) (d : ℕ) (atD : ℕ → K → ProbComp (List Y))

omit G in
/-- A view the hybrids from the subtree at `α` can draw shows nothing outside it. -/
theorem restrict_of_mem_support_hybridStep {e α : ℕ} {k : K} {V : TreeView K Y}
    (hV : V ∈ support (T.hybridStep ideal d atD e α k)) : V.restrict (isBelow α) = V := by
  rw [← T.hybridStep_restrict ideal d atD e α k, support_map] at hV
  obtain ⟨W, -, rfl⟩ := hV
  funext γ
  simp only [TreeView.restrict]
  split_ifs <;> rfl

/-- **What a hybrid view shows**: at each node, nothing, or `reveal` of outputs drawn ideally,
drawn by `atD`, or generated under some key, when `G` holds of all of those. -/
theorem hybridStep_revealed
    (hideal : ∀ β outs, outs ∈ support ((T.points β).mapM ideal) → G β (T.reveal β outs))
    (hatD : ∀ β k outs, outs ∈ support (atD β k) → G β (T.reveal β outs))
    (hreal : ∀ β k, G β (T.reveal β ((T.points β).map (T.gen k)))) (e α : ℕ) (k : K)
    (V : TreeView K Y) (hV : V ∈ support (T.hybridStep ideal d atD e α k)) (β : ℕ) :
    (V β).2 = [] ∨ G β (V β).2 := by
  have hsingle : ∀ outs, G α (T.reveal α outs) →
      ((TreeView.single α (none, T.reveal α outs) : TreeView K Y) β).2 = [] ∨
        G β ((TreeView.single α (none, T.reveal α outs) : TreeView K Y) β).2 := fun outs h => by
    simp only [TreeView.single]
    split_ifs with hβ
    · subst hβ; exact .inr h
    · exact .inl rfl
  rw [hybridStep] at hV
  split_ifs at hV with h1 hi h2 hi'
  · simp only [support_bind, Set.mem_iUnion, support_pure, Set.mem_singleton_iff] at hV
    obtain ⟨outs, hout, vl, hvl, vr, hvr, rfl⟩ := hV
    rw [T.nodeView_apply_snd _ _ _ _ (T.restrict_of_mem_support_hybridStep ideal d atD hvl)
      (T.restrict_of_mem_support_hybridStep ideal d atD hvr)]
    split_ifs with hβ
    · subst hβ; exact .inr (hideal β outs hout)
    · exact append_revealed G α _ _ (T.restrict_of_mem_support_hybridStep ideal d atD hvl)
        (T.restrict_of_mem_support_hybridStep ideal d atD hvr) β
        (hybridStep_revealed hideal hatD hreal _ _ _ vl hvl β)
        (hybridStep_revealed hideal hatD hreal _ _ _ vr hvr β)
  · simp only [support_bind, Set.mem_iUnion, support_pure, Set.mem_singleton_iff] at hV
    obtain ⟨outs, hout, rfl⟩ := hV
    exact hsingle outs (hideal α outs hout)
  · simp only [support_bind, Set.mem_iUnion, support_pure, Set.mem_singleton_iff] at hV
    obtain ⟨outs, hout, rfl⟩ := hV
    rw [T.nodeView_apply_snd _ _ _ _ (T.realView_restrict _ _) (T.realView_restrict _ _)]
    split_ifs with hβ
    · subst hβ; exact .inr (hatD β k outs hout)
    · exact append_revealed G α _ _ (T.realView_restrict _ _) (T.realView_restrict _ _) β
        (T.realView_revealed G hreal _ _ β) (T.realView_revealed G hreal _ _ β)
  · simp only [support_bind, Set.mem_iUnion, support_pure, Set.mem_singleton_iff] at hV
    obtain ⟨outs, hout, rfl⟩ := hV
    exact hsingle outs (hatD α k outs hout)
  · simp only [support_pure, Set.mem_singleton_iff] at hV
    subst hV
    exact T.realView_revealed G hreal α k β
termination_by T.inner - α
decreasing_by all_goals omega

/-- **A hybrid view shows the marked nodes**: at a node below `α` reached through marked internal
nodes, `reveal` of outputs drawn ideally, drawn by `atD`, or generated under some key, when `G`
holds of all of those. -/
theorem hybridStep_marked
    (hideal : ∀ β outs, outs ∈ support ((T.points β).mapM ideal) → G β (T.reveal β outs))
    (hatD : ∀ β k outs, outs ∈ support (atD β k) → G β (T.reveal β outs))
    (hreal : ∀ β k, G β (T.reveal β ((T.points β).map (T.gen k)))) (e α : ℕ) (k : K)
    (V : TreeView K Y) (hV : V ∈ support (T.hybridStep ideal d atD e α k)) {β : ℕ}
    (hb : isBelow α β = true)
    (hpath : ∀ γ, isBelow α γ = true → isBelow γ β = true → T.marked γ = true)
    (hinner : ∀ γ, isBelow α γ = true → isBelow γ β = true → γ ≠ β → γ < T.inner) :
    G β (V β).2 := by
  have hm := hpath α (isBelow_self α) hb
  -- Below a node, `β` is the node itself or lies below one child; the other child shows nothing.
  have hchild : ∀ (vl vr : TreeView K Y), vl.restrict (isBelow (2 * α + 1)) = vl →
      vr.restrict (isBelow (2 * α + 2)) = vr → β ≠ α →
      (isBelow (2 * α + 1) β = true ∧ (vl β).2 ++ (vr β).2 = (vl β).2) ∨
        (isBelow (2 * α + 2) β = true ∧ (vl β).2 ++ (vr β).2 = (vr β).2) := by
    intro vl vr hl hr hβ
    rcases isBelow_child_of_ne hb hβ with hc | hc
    · refine .inl ⟨hc, ?_⟩
      have : isBelow (2 * α + 2) β = false := by
        rw [Bool.eq_false_iff]; exact fun h => not_isBelow_left_and_right hc h
      rw [← hr]; simp [TreeView.restrict, this]
    · refine .inr ⟨hc, ?_⟩
      have : isBelow (2 * α + 1) β = false := by
        rw [Bool.eq_false_iff]; exact fun h => not_isBelow_left_and_right h hc
      rw [← hl]; simp [TreeView.restrict, this]
  have hleaf : ¬ α < T.inner → β = α := fun hi => by
    by_contra hβ; exact hi (hinner α (isBelow_self α) hb (Ne.symm hβ))
  rw [hybridStep] at hV
  split_ifs at hV with h1 hi h2 hi'
  · simp only [support_bind, Set.mem_iUnion, support_pure, Set.mem_singleton_iff] at hV
    obtain ⟨outs, hout, vl, hvl, vr, hvr, rfl⟩ := hV
    have hl := T.restrict_of_mem_support_hybridStep ideal d atD hvl
    have hr := T.restrict_of_mem_support_hybridStep ideal d atD hvr
    rw [T.nodeView_apply_snd _ _ _ _ hl hr]
    split_ifs with hβ
    · subst hβ; exact hideal β outs hout
    · rcases hchild vl vr hl hr hβ with ⟨hc, he⟩ | ⟨hc, he⟩ <;> rw [he]
      · exact hybridStep_marked hideal hatD hreal _ _ _ vl hvl hc
          (fun γ h1 h2 => hpath γ (isBelow_of_left h1) h2)
          (fun γ h1 h2 h3 => hinner γ (isBelow_of_left h1) h2 h3)
      · exact hybridStep_marked hideal hatD hreal _ _ _ vr hvr hc
          (fun γ h1 h2 => hpath γ (isBelow_of_right h1) h2)
          (fun γ h1 h2 h3 => hinner γ (isBelow_of_right h1) h2 h3)
  · simp only [support_bind, Set.mem_iUnion, support_pure, Set.mem_singleton_iff] at hV
    obtain ⟨outs, hout, rfl⟩ := hV
    obtain rfl := hleaf hi
    simp only [TreeView.single, ↓reduceIte]; exact hideal β outs hout
  · simp only [support_bind, Set.mem_iUnion, support_pure, Set.mem_singleton_iff] at hV
    obtain ⟨outs, hout, rfl⟩ := hV
    rw [T.nodeView_apply_snd _ _ _ _ (T.realView_restrict _ _) (T.realView_restrict _ _)]
    split_ifs with hβ
    · subst hβ; exact hatD β k outs hout
    · rcases hchild _ _ (T.realView_restrict _ _) (T.realView_restrict _ _) hβ with
        ⟨hc, he⟩ | ⟨hc, he⟩ <;> rw [he]
      · exact T.realView_marked G hreal _ _ hc
          (fun γ h1 h2 => hpath γ (isBelow_of_left h1) h2)
          (fun γ h1 h2 h3 => hinner γ (isBelow_of_left h1) h2 h3)
      · exact T.realView_marked G hreal _ _ hc
          (fun γ h1 h2 => hpath γ (isBelow_of_right h1) h2)
          (fun γ h1 h2 h3 => hinner γ (isBelow_of_right h1) h2 h3)
  · simp only [support_bind, Set.mem_iUnion, support_pure, Set.mem_singleton_iff] at hV
    obtain ⟨outs, hout, rfl⟩ := hV
    obtain rfl := hleaf hi'
    simp only [TreeView.single, ↓reduceIte]; exact hatD β k outs hout
  · simp only [support_pure, Set.mem_singleton_iff] at hV
    subst hV
    exact T.realView_marked G hreal α k hb hpath hinner
termination_by T.inner - α
decreasing_by all_goals omega

end Revealed

end KeyedTree

/-! ### Shifts chosen by an invariant -/

/-- **A shift chosen by an invariant keeps a shift-invariant distribution**: if `mx` is invariant
in distribution under every `shift δ`, and `g` is invariant under every shift, then shifting each
outcome `x` by `g x` keeps `mx` in distribution. -/
theorem map_shift_invariant_evalDistEq {α Δ : Type} [Countable Δ] (mx : ProbComp α)
    (shift : Δ → α → α) (g : α → Δ) (hinv : ∀ δ, shift δ <$> mx =ᵈ mx)
    (hg : ∀ δ x, g (shift δ x) = g x) :
    (fun x => shift (g x) x) <$> mx =ᵈ mx := by
  -- Strategy: split each event along the fibres of `g`; on the fibre `g = δ` the map is
  -- `shift δ`, which keeps both the fibre and the distribution.
  let _ : MeasurableSpace α := ⊤
  rw [evalDistEq_iff_evalDist_eq]
  have hμ : ∀ δ, (evalDist mx).map (shift δ) = evalDist mx := fun δ => by
    rw [← evalDist_map mx (measurable_from_top (f := shift δ))]
    exact evalDistEq_iff_evalDist_eq.1 (hinv δ)
  rw [evalDist_map mx (measurable_from_top (f := fun x => shift (g x) x))]
  ext A hA
  rw [MeasureTheory.Measure.map_apply measurable_from_top hA]
  have hpart : ∀ B : Set α, evalDist mx B = ∑' δ, evalDist mx (B ∩ g ⁻¹' {δ}) := fun B => by
    rw [← MeasureTheory.measure_iUnion (fun a b hab => ?_) (fun _ => MeasurableSpace.measurableSet_top)]
    · congr 1; ext x; simp
    · exact Set.disjoint_left.2 fun x hx hx' => hab (by
        simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff] at hx hx'
        rw [← hx.2, hx'.2])
  rw [hpart, hpart A]
  refine tsum_congr fun δ => ?_
  have hset : (fun x => shift (g x) x) ⁻¹' A ∩ g ⁻¹' {δ} = shift δ ⁻¹' (A ∩ g ⁻¹' {δ}) := by
    ext x
    simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff, hg]
    constructor
    · rintro ⟨h1, rfl⟩; exact ⟨h1, rfl⟩
    · rintro ⟨h1, rfl⟩; exact ⟨h1, rfl⟩
  rw [hset, ← MeasureTheory.Measure.map_apply measurable_from_top MeasurableSpace.measurableSet_top, hμ]

/-- **A shift chosen by an invariant on the support keeps a shift-invariant distribution**: as
`map_shift_invariant_evalDistEq`, with `g` invariant under the shifts only at the outcomes of
`mx`. -/
theorem map_shift_invariant_evalDistEq_of_support {α Δ : Type} [Countable Δ] (mx : ProbComp α)
    (shift : Δ → α → α) (g : α → Δ) (hinv : ∀ δ, shift δ <$> mx =ᵈ mx)
    (hg : ∀ δ, ∀ x ∈ support mx, g (shift δ x) = g x) :
    (fun x => shift (g x) x) <$> mx =ᵈ mx := by
  -- Strategy: as for `map_shift_invariant_evalDistEq`, the two sets on each fibre now agree on
  -- the support, which carries all the mass.
  let _ : MeasurableSpace α := ⊤
  rw [evalDistEq_iff_evalDist_eq]
  have hμ : ∀ δ, (evalDist mx).map (shift δ) = evalDist mx := fun δ => by
    rw [← evalDist_map mx (measurable_from_top (f := shift δ))]
    exact evalDistEq_iff_evalDist_eq.1 (hinv δ)
  have hnull : evalDist mx (support mx)ᶜ = 0 :=
    evalDist.apply_eq_zero_of_disjoint_support mx MeasurableSpace.measurableSet_top
      fun x hx hx' => hx' hx
  have hon : ∀ X Y : Set α, X ∩ support mx = Y ∩ support mx → evalDist mx X = evalDist mx Y := by
    intro X Y h
    have hX := MeasureTheory.measure_inter_add_sdiff (μ := evalDist mx) X
      (MeasurableSpace.measurableSet_top (s := support mx))
    have hY := MeasureTheory.measure_inter_add_sdiff (μ := evalDist mx) Y
      (MeasurableSpace.measurableSet_top (s := support mx))
    have h0 : ∀ Z : Set α, evalDist mx (Z \ support mx) = 0 := fun Z =>
      MeasureTheory.measure_mono_null (fun x hx => hx.2) hnull
    rw [← hX, ← hY, h0, h0, h]
  rw [evalDist_map mx (measurable_from_top (f := fun x => shift (g x) x))]
  ext A hA
  rw [MeasureTheory.Measure.map_apply measurable_from_top hA]
  have hpart : ∀ B : Set α, evalDist mx B = ∑' δ, evalDist mx (B ∩ g ⁻¹' {δ}) := fun B => by
    rw [← MeasureTheory.measure_iUnion (fun a b hab => ?_) (fun _ => MeasurableSpace.measurableSet_top)]
    · congr 1; ext x; simp
    · exact Set.disjoint_left.2 fun x hx hx' => hab (by
        simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff] at hx hx'
        rw [← hx.2, hx'.2])
  rw [hpart, hpart A]
  refine tsum_congr fun δ => ?_
  have hset : (fun x => shift (g x) x) ⁻¹' A ∩ g ⁻¹' {δ} ∩ support mx =
      shift δ ⁻¹' (A ∩ g ⁻¹' {δ}) ∩ support mx := by
    ext x
    simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff]
    constructor
    · rintro ⟨⟨h1, rfl⟩, hx⟩; exact ⟨⟨h1, hg _ x hx⟩, hx⟩
    · rintro ⟨⟨h1, h2⟩, hx⟩
      rw [hg δ x hx] at h2
      subst h2
      exact ⟨⟨h1, rfl⟩, hx⟩
  rw [hon _ _ hset, ← MeasureTheory.Measure.map_apply measurable_from_top
    MeasurableSpace.measurableSet_top, hμ]

end Assay.RandomOracle
