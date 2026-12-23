/-
  Assay - machine-checked cryptographic reference specifications
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/hatter6822/Orbcrypt/blob/main/LICENSE
-/

module
public import Assay.RandomOracle.KeyedGenerator

/-!
# Keyed trees with hidden paths, one depth at a time

A GGM-style tree in heap order: node `α < inner` is internal, its children are `2α + 1` and
`2α + 2`, and the root's key is uniform. Each node evaluates a keyed generator at its public
points; an internal node's outputs give its children's keys. Some nodes are *marked*: in GGM
puncturing, the paths from the hidden leaves to the root. The *view* of the tree shows the key of
every unmarked node whose ancestors on the way are marked, and, for every marked node, part of its
outputs (`reveal`); everything below an unmarked node is a function of its key.

When the generator is pseudorandom, the view is close to the view in which every marked node's
outputs are ideal. The hybrids replace the marked nodes' outputs depth by depth: the hybrid `d`
draws ideal outputs for the marked nodes above depth `d` (`hybridView`). The marked nodes at
depth `d` then have fresh uniform keys, so the step from hybrid `d` to `d + 1` is the keyed
generator's challenge (`keyedReal` against `keyedIdeal`) at their points (`hopPoints`), answered
through `relayView`: `hybridView_real_evalDistEq_keyedReal` and
`hybridView_succ_evalDistEq_keyedIdeal`. Against a challenge oracle on views, a reduction that
answers each query by `relayView` (`treeRelay`) turns the hybrids' steps into the keyed
generator's challenge advantages (`prEvent_chalGame_hybridView_le`).

What the real view shows at a node is read off the path to it (`keyFrom`, `realView_apply`): the
key the marked nodes above pass down, if any.

## Main definitions

* `Assay.RandomOracle.KeyedTree` — the tree's shape, generator, marks and view.
* `Assay.RandomOracle.KeyedTree.realView` — the view of the tree from a root key.
* `Assay.RandomOracle.KeyedTree.hybridView` — the hybrid `d`.
* `Assay.RandomOracle.KeyedTree.hopPoints`, `Assay.RandomOracle.KeyedTree.relayView` — the
  challenge of the step at depth `d`, and the view from its answers.
* `Assay.RandomOracle.KeyedTree.keyFrom` — the key the path of marked nodes passes to a node.
* `Assay.RandomOracle.KeyedTree.treeRelay` — the reduction's answer to a query on views.

## Main statements

* `Assay.RandomOracle.KeyedTree.hybridView_zero` — the hybrid `0` is the real view.
* `Assay.RandomOracle.KeyedTree.hybridView_real_evalDistEq_keyedReal`,
  `Assay.RandomOracle.KeyedTree.hybridView_succ_evalDistEq_keyedIdeal` — the hybrids `d` and
  `d + 1` are the relayed view on the real and the ideal family.
* `Assay.RandomOracle.KeyedTree.realView_apply` — the real view at a node.
* `Assay.RandomOracle.KeyedTree.prEvent_chalGame_hybridView_le` — the challenge game on real
  views is won at most the sum of the keyed generator's advantages, depth by depth, more often
  than on the hybrid at depth `D`.
-/

@[expose] public section

open OracleComp OracleSpec

namespace Assay.RandomOracle

/-- The view of a keyed tree: for each node, its key if it is shown, and the outputs shown. -/
abbrev TreeView (K Y : Type) := ℕ → Option K × List Y

namespace TreeView

variable {K Y : Type}

/-- The view showing `v` at the node `α` only. -/
def single (α : ℕ) (v : Option K × List Y) : TreeView K Y :=
  fun β => if β = α then v else (none, [])

/-- Two views of disjoint parts of the tree, together. -/
def merge (a b : TreeView K Y) : TreeView K Y :=
  fun β => ((a β).1 <|> (b β).1, (a β).2 ++ (b β).2)

end TreeView

/-- **A keyed tree in heap order**: node `α < inner` is internal with children `2α + 1` and
`2α + 2`; node `α` evaluates `gen` at `points α` under its key; an internal node's outputs give its
children's keys (`childKeys`); `marked` picks the hidden paths, and `reveal` what the view shows of
a marked node's outputs. -/
structure KeyedTree (K X Y : Type) where
  /-- The number of internal nodes. -/
  inner : ℕ
  /-- The keyed generator. -/
  gen : K → X → Y
  /-- The generator's public points at each node. -/
  points : ℕ → List X
  /-- The children's keys from an internal node's outputs. -/
  childKeys : ℕ → List Y → K × K
  /-- What the view shows of a marked node's outputs. -/
  reveal : ℕ → List Y → List Y
  /-- The marked nodes. -/
  marked : ℕ → Bool

namespace KeyedTree

variable {K X Y : Type} (T : KeyedTree K X Y)

/-- The view at a marked node with outputs `outs`, above the views of its subtrees. -/
def nodeView (α : ℕ) (outs : List Y) (vl vr : TreeView K Y) : TreeView K Y :=
  (TreeView.single α (none, T.reveal α outs)).merge (vl.merge vr)

/-- **The view of the subtree at `α` from its key**: an unmarked node shows its key; a marked node
shows `reveal` of its outputs, above its children's views. -/
def realView (α : ℕ) (k : K) : TreeView K Y :=
  if T.marked α then
    let outs := (T.points α).map (T.gen k)
    if α < T.inner then
      T.nodeView α outs (realView (2 * α + 1) (T.childKeys α outs).1)
        (realView (2 * α + 2) (T.childKeys α outs).2)
    else TreeView.single α (none, T.reveal α outs)
  else TreeView.single α (some k, [])
termination_by T.inner - α
decreasing_by all_goals omega

/-- **The hybrids, from depth `e`**: a marked node above depth `d` draws ideal outputs; a marked
node at depth `d` draws its outputs from `atD`, its subtrees real; every other node is real. -/
def hybridStep (ideal : X → ProbComp Y) (d : ℕ) (atD : ℕ → K → ProbComp (List Y)) (e α : ℕ)
    (k : K) : ProbComp (TreeView K Y) :=
  if T.marked α ∧ e < d then do
    let outs ← (T.points α).mapM ideal
    if α < T.inner then do
      let vl ← hybridStep ideal d atD (e + 1) (2 * α + 1) (T.childKeys α outs).1
      let vr ← hybridStep ideal d atD (e + 1) (2 * α + 2) (T.childKeys α outs).2
      pure (T.nodeView α outs vl vr)
    else pure (TreeView.single α (none, T.reveal α outs))
  else if T.marked α ∧ e = d then do
    let outs ← atD α k
    if α < T.inner then
      pure (T.nodeView α outs (T.realView (2 * α + 1) (T.childKeys α outs).1)
        (T.realView (2 * α + 2) (T.childKeys α outs).2))
    else pure (TreeView.single α (none, T.reveal α outs))
  else pure (T.realView α k)
termination_by T.inner - α
decreasing_by all_goals omega

/-- **The hybrid `d`**: the marked nodes above depth `d` draw ideal outputs, the others are real. -/
def hybridView (ideal : X → ProbComp Y) (d : ℕ) (k : K) : ProbComp (TreeView K Y) :=
  T.hybridStep ideal d (fun α k => pure ((T.points α).map (T.gen k))) 0 0 k

/-- **The challenge at depth `d`**: the points of the marked nodes at depth `d`, left to right. -/
def hopPoints (d e α : ℕ) : List (List X) :=
  if T.marked α ∧ e < d then
    if α < T.inner then hopPoints d (e + 1) (2 * α + 1) ++ hopPoints d (e + 1) (2 * α + 2)
    else []
  else if T.marked α ∧ e = d then [T.points α]
  else []
termination_by T.inner - α
decreasing_by all_goals omega

/-- **The view from the challenge's answers**: as the hybrid `d`, with the marked nodes at depth
`d` taking their outputs from `ans`, left to right. -/
def relayView (ideal : X → ProbComp Y) (d e α : ℕ) (k : K) (ans : List (List Y)) :
    ProbComp (TreeView K Y) :=
  if T.marked α ∧ e < d then do
    let outs ← (T.points α).mapM ideal
    if α < T.inner then do
      let n := (T.hopPoints d (e + 1) (2 * α + 1)).length
      let vl ← relayView ideal d (e + 1) (2 * α + 1) (T.childKeys α outs).1 (ans.take n)
      let vr ← relayView ideal d (e + 1) (2 * α + 2) (T.childKeys α outs).2 (ans.drop n)
      pure (T.nodeView α outs vl vr)
    else pure (TreeView.single α (none, T.reveal α outs))
  else if T.marked α ∧ e = d then
    let outs := ans.headD []
    if α < T.inner then
      pure (T.nodeView α outs (T.realView (2 * α + 1) (T.childKeys α outs).1)
        (T.realView (2 * α + 2) (T.childKeys α outs).2))
    else pure (TreeView.single α (none, T.reveal α outs))
  else pure (T.realView α k)
termination_by T.inner - α
decreasing_by all_goals omega

/-! ### What the real view shows at each node -/

/-- One step down from the parent's key: the key of `β` from its parent's key `kp`, when the
parent is a marked inner node. -/
def stepKey (β : ℕ) (kp : Option K) : Option K :=
  match kp with
  | some kp =>
    let π := (β - 1) / 2
    if T.marked π = true ∧ π < T.inner then
      some (if β % 2 = 1 then (T.childKeys π ((T.points π).map (T.gen kp))).1
        else (T.childKeys π ((T.points π).map (T.gen kp))).2)
    else none
  | none => none

/-- **The key of `β` below `α`**, if the path from `α` down to `β` runs through marked inner nodes
only: the real view of the subtree at `α` reaches `β` exactly then. -/
def keyFrom (α : ℕ) (k : K) (β : ℕ) : Option K :=
  if β = α then some k
  else if β ≤ α then none
  else T.stepKey β (keyFrom α k ((β - 1) / 2))
termination_by β
decreasing_by omega

/-- At `α` itself, the key is `α`'s. -/
theorem keyFrom_self (α : ℕ) (k : K) : T.keyFrom α k α = some k := by
  rw [keyFrom, ite_eq_left_of_eq_true _ _ (eq_true rfl)]

/-- Above or beside `α` in heap order, no key. -/
theorem keyFrom_of_le {α β : ℕ} (k : K) (hle : β ≤ α) (hne : β ≠ α) : T.keyFrom α k β = none := by
  rw [keyFrom, ite_eq_right_of_eq_false _ _ (eq_false hne),
    ite_eq_left_of_eq_true _ _ (eq_true hle)]

/-- Below `α`, one step down from the parent. -/
theorem keyFrom_of_lt {α β : ℕ} (k : K) (hlt : α < β) :
    T.keyFrom α k β = T.stepKey β (T.keyFrom α k ((β - 1) / 2)) := by
  rw [keyFrom, ite_eq_right_of_eq_false _ _ (eq_false (by omega)),
    ite_eq_right_of_eq_false _ _ (eq_false (by omega))]

/-- Below `α`, the key of `β` comes from exactly one of `α`'s subtrees, if `α` is a marked inner
node, and from none otherwise. -/
theorem keyFrom_split (α : ℕ) (k : K) : ∀ β, β ≠ α →
    T.keyFrom α k β = (if T.marked α = true ∧ α < T.inner then
      (T.keyFrom (2 * α + 1) (T.childKeys α ((T.points α).map (T.gen k))).1 β <|>
        T.keyFrom (2 * α + 2) (T.childKeys α ((T.points α).map (T.gen k))).2 β) else none) ∧
    (T.keyFrom (2 * α + 1) (T.childKeys α ((T.points α).map (T.gen k))).1 β = none ∨
      T.keyFrom (2 * α + 2) (T.childKeys α ((T.points α).map (T.gen k))).2 β = none) := by
  intro β
  induction β using Nat.strong_induction_on with
  | _ β ih =>
  intro hne
  set kl := (T.childKeys α ((T.points α).map (T.gen k))).1
  set kr := (T.childKeys α ((T.points α).map (T.gen k))).2
  by_cases hlt : β < α
  · rw [T.keyFrom_of_le k hlt.le hne, T.keyFrom_of_le kl (by omega) (by omega),
      T.keyFrom_of_le kr (by omega) (by omega)]
    simp
  by_cases hL : β = 2 * α + 1
  · subst hL
    have h1 : (2 * α + 1 - 1) / 2 = α := by omega
    have h2 : (2 * α + 1) % 2 = 1 := by omega
    rw [T.keyFrom_of_lt k (by omega), h1, T.keyFrom_self, T.keyFrom_self,
      T.keyFrom_of_le kr (by omega) (by omega)]
    simp only [stepKey, h1, h2]
    split_ifs <;> simp_all [kl]
  by_cases hR : β = 2 * α + 2
  · subst hR
    have h1 : (2 * α + 2 - 1) / 2 = α := by omega
    have h2 : (2 * α + 2) % 2 = 0 := by omega
    rw [T.keyFrom_of_lt k (by omega), T.keyFrom_of_lt kl (by omega), h1, T.keyFrom_self,
      T.keyFrom_of_le kl (by omega) (by omega), T.keyFrom_self]
    simp only [stepKey, h1, h2]
    split_ifs <;> first | contradiction | simp_all [kr]
  by_cases hsmall : β < 2 * α + 1
  · have hπ : (β - 1) / 2 < α := by omega
    rw [T.keyFrom_of_lt k (by omega), T.keyFrom_of_le k (by omega) (by omega),
      T.keyFrom_of_le kl (by omega) (by omega), T.keyFrom_of_le kr (by omega) (by omega)]
    simp [stepKey]
  · have hπne : (β - 1) / 2 ≠ α := by omega
    obtain ⟨hπ, hex⟩ := ih ((β - 1) / 2) (by omega) hπne
    rw [T.keyFrom_of_lt k (by omega), T.keyFrom_of_lt kl (by omega), T.keyFrom_of_lt kr (by omega),
      hπ]
    split_ifs with hc
    · rcases hex with h | h
      · rw [h]; simp [stepKey]
      · rw [h]; simp [stepKey]
    · simp only [stepKey, true_and]
      rcases hex with h | h
      · rw [h]; simp
      · rw [h]; simp

/-- **What the real view shows at `β`**: nothing, unless the path from `α` down to `β` runs
through marked inner nodes; then `reveal` of `β`'s outputs if `β` is marked, and its key if not. -/
theorem realView_apply (α : ℕ) (k : K) (β : ℕ) :
    T.realView α k β = match T.keyFrom α k β with
      | none => (none, [])
      | some kb => if T.marked β = true then (none, T.reveal β ((T.points β).map (T.gen kb)))
        else (some kb, []) := by
  -- Strategy: unfold one node; at `α` itself the subtrees show nothing, and below it exactly one
  -- subtree reaches `β` (`keyFrom_split`).
  rw [realView]
  by_cases hβ : β = α
  · subst hβ
    rw [T.keyFrom_self]
    split_ifs with hm hi
    · rw [nodeView, TreeView.merge, TreeView.merge, TreeView.single,
        realView_apply (2 * β + 1), realView_apply (2 * β + 2),
        T.keyFrom_of_le _ (by omega) (by omega), T.keyFrom_of_le _ (by omega) (by omega)]
      simp
    · simp [TreeView.single]
    · simp [TreeView.single]
  · obtain ⟨hsplit, hex⟩ := T.keyFrom_split α k β hβ
    rw [hsplit]
    by_cases hm : T.marked α = true
    · by_cases hi : α < T.inner
      · have hc : T.marked α = true ∧ α < T.inner := ⟨hm, hi⟩
        simp only [hc, ↓reduceIte]
        rw [nodeView, TreeView.merge, TreeView.merge, TreeView.single,
          realView_apply (2 * α + 1), realView_apply (2 * α + 2)]
        generalize T.keyFrom (2 * α + 1) _ β = oL at hex ⊢
        generalize T.keyFrom (2 * α + 2) _ β = oR at hex ⊢
        rcases oL with _ | kb <;> rcases oR with _ | kb' <;> simp at hex <;> simp [hβ]
      · have hc : ¬(T.marked α = true ∧ α < T.inner) := fun h => hi h.2
        simp [hm, hi, TreeView.single, hβ]
    · have hc : ¬(T.marked α = true ∧ α < T.inner) := fun h => hm h.1
      simp [hm, TreeView.single, hβ]
termination_by T.inner - α
decreasing_by all_goals omega

/-! ### The first hybrid, and the ideal step at depth `d` -/

/-- From depth `d`, the hybrid `d` with real outputs at depth `d` is the real view. -/
theorem hybridStep_real_self (ideal : X → ProbComp Y) (d α : ℕ) (k : K) :
    T.hybridStep ideal d (fun α k => pure ((T.points α).map (T.gen k))) d α k =
      pure (T.realView α k) := by
  rw [hybridStep, ite_eq_right_of_eq_false _ _ (eq_false (by omega)), realView.eq_1 T α k]
  by_cases hm : T.marked α
  · rw [ite_eq_left_of_eq_true _ _ (eq_true ⟨hm, rfl⟩), pure_bind, ite_eq_left_of_eq_true _ _ (eq_true hm)]
    split_ifs <;> rfl
  · rw [ite_eq_right_of_eq_false _ _ (eq_false (by simp [hm])),
      ite_eq_right_of_eq_false _ _ (eq_false (by simp [hm]))]

/-- **The hybrid `0` is the real view.** -/
theorem hybridView_zero (ideal : X → ProbComp Y) (k : K) :
    T.hybridView ideal 0 k = pure (T.realView 0 k) :=
  T.hybridStep_real_self ideal 0 0 k

/-- The hybrid `d + 1` is the hybrid `d` with ideal outputs at depth `d`. -/
theorem hybridStep_succ (ideal : X → ProbComp Y) (d e α : ℕ) (he : e ≤ d) (k : K) :
    T.hybridStep ideal (d + 1) (fun α k => pure ((T.points α).map (T.gen k))) e α k =
      T.hybridStep ideal d (fun α _ => (T.points α).mapM ideal) e α k := by
  -- Strategy: above depth `d` both draw ideal outputs and recurse; at depth `d` the left side's
  -- subtrees are the hybrid `d + 1` from its own depth, which is real.
  rw [hybridStep, hybridStep]
  by_cases hm : T.marked α
  · by_cases hlt : e < d
    · rw [ite_eq_left_of_eq_true _ _ (eq_true ⟨hm, by omega⟩), ite_eq_left_of_eq_true _ _ (eq_true ⟨hm, hlt⟩)]
      refine bind_congr fun outs => ?_
      split_ifs
      · rw [hybridStep_succ ideal d (e + 1) (2 * α + 1) (by omega),
          hybridStep_succ ideal d (e + 1) (2 * α + 2) (by omega)]
      · rfl
    · have hed : e = d := by omega
      subst hed
      rw [ite_eq_left_of_eq_true _ _ (eq_true ⟨hm, by omega⟩), ite_eq_right_of_eq_false _ _ (eq_false (by omega)),
        ite_eq_left_of_eq_true _ _ (eq_true ⟨hm, rfl⟩)]
      refine bind_congr fun outs => ?_
      split_ifs
      · rw [T.hybridStep_real_self, T.hybridStep_real_self]
        simp
      · rfl
  · rw [ite_eq_right_of_eq_false _ _ (eq_false (by simp [hm])), ite_eq_right_of_eq_false _ _ (eq_false (by simp [hm])),
      ite_eq_right_of_eq_false _ _ (eq_false (by simp [hm])), ite_eq_right_of_eq_false _ _ (eq_false (by simp [hm]))]
termination_by T.inner - α
decreasing_by all_goals omega

/-- Every output of `z.mapM f` has one entry per entry of `z`. -/
theorem length_of_mem_support_mapM {A B : Type} (f : A → ProbComp B) :
    ∀ (z : List A) (ans : List B), ans ∈ support (z.mapM f) → ans.length = z.length
  | [], ans, h => by simpa using h
  | x :: z, ans, h => by
    simp only [List.mapM_cons, bind_pure_comp, support_bind, support_map, Set.mem_iUnion,
      Set.mem_image] at h
    obtain ⟨b, _, bs, hbs, rfl⟩ := h
    simp [length_of_mem_support_mapM f z bs hbs]

/-! ### The step at depth `d` is the keyed challenge -/

section Step

variable [SampleableType K] (ideal : X → ProbComp Y) (d : ℕ)
  (atD : ℕ → K → ProbComp (List Y)) (f : List X → ProbComp (List Y))

/-- **The hybrid from depth `e` is the relayed view on the family `f`**, when `f` at each
node's points is `atD` under a fresh key (`hF`), and each marked inner node's ideal outputs give
fresh uniform keys to its children, independent of what the view shows (`hsplit`). -/
theorem hybridStep_evalDistEq
    (hF : ∀ α, (do let k ← $ᵗ K; atD α k) =ᵈ f (T.points α))
    (hsplit : ∀ α, T.marked α = true → α < T.inner →
      (fun o => (T.childKeys α o, T.reveal α o)) <$> (T.points α).mapM ideal =ᵈ
        (do
          let kl ← $ᵗ K
          let kr ← $ᵗ K
          let r ← T.reveal α <$> (T.points α).mapM ideal
          pure ((kl, kr), r)))
    (e α : ℕ) :
    (do let k ← $ᵗ K; T.hybridStep ideal d atD e α k) =ᵈ
      (do
        let ans ← (T.hopPoints d e α).mapM f
        let k ← $ᵗ K
        T.relayView ideal d e α k ans) := by
  -- Strategy: unfold one node. Above depth `d`, split the node's ideal outputs into its
  -- children's fresh keys and the shown part, reorder the draws so each child's key sits before
  -- its subtree, and use the claim for both children; at depth `d`, the node's outputs are the
  -- family's answer (`hF`); elsewhere both sides are the real view.
  by_cases hm : T.marked α = true ∧ e < d
  · by_cases hi : α < T.inner
    · have ihL := hybridStep_evalDistEq hF hsplit (e + 1) (2 * α + 1)
      have ihR := hybridStep_evalDistEq hF hsplit (e + 1) (2 * α + 2)
      let M := (T.points α).mapM ideal
      let R := T.reveal α <$> M
      let zl := T.hopPoints d (e + 1) (2 * α + 1)
      let zr := T.hopPoints d (e + 1) (2 * α + 2)
      let HL := T.hybridStep ideal d atD (e + 1) (2 * α + 1)
      let HR := T.hybridStep ideal d atD (e + 1) (2 * α + 2)
      let RL := fun a kl => T.relayView ideal d (e + 1) (2 * α + 1) kl a
      let RR := fun a kr => T.relayView ideal d (e + 1) (2 * α + 2) kr a
      let nv : List Y → TreeView K Y → TreeView K Y → TreeView K Y := fun r vl vr =>
        (TreeView.single α (none, r)).merge (vl.merge vr)
      have hH : ∀ k, T.hybridStep ideal d atD e α k = (do
          let outs ← M
          let vl ← HL (T.childKeys α outs).1
          let vr ← HR (T.childKeys α outs).2
          pure (nv (T.reveal α outs) vl vr)) := fun k => by
        rw [hybridStep, ite_eq_left_of_eq_true _ _ (eq_true hm)]
        simp only [hi, ↓reduceIte]
        rfl
      have hP : T.hopPoints d e α = zl ++ zr := by
        rw [hopPoints, ite_eq_left_of_eq_true _ _ (eq_true hm), ite_eq_left_of_eq_true _ _ (eq_true hi)]
      have hR : ∀ k ans, T.relayView ideal d e α k ans = (do
          let outs ← M
          let vl ← RL (ans.take zl.length) (T.childKeys α outs).1
          let vr ← RR (ans.drop zl.length) (T.childKeys α outs).2
          pure (nv (T.reveal α outs) vl vr)) := fun k ans => by
        rw [relayView, ite_eq_left_of_eq_true _ _ (eq_true hm)]
        simp only [hi, ↓reduceIte]
        rfl
      -- the node's outputs, split into the children's keys and the shown part
      have hsv : ∀ FL FR : K → ProbComp (TreeView K Y), (do
          let outs ← M
          let vl ← FL (T.childKeys α outs).1
          let vr ← FR (T.childKeys α outs).2
          pure (nv (T.reveal α outs) vl vr)) =ᵈ (do
          let kl ← $ᵗ K
          let kr ← $ᵗ K
          let r ← R
          let vl ← FL kl
          let vr ← FR kr
          pure (nv r vl vr)) := fun FL FR => by
        have h := (hsplit α hm.1 hi).bind_left (fun p => do
          let vl ← FL p.1.1
          let vr ← FR p.1.2
          pure (nv p.2 vl vr))
        simp only [bind_assoc, pure_bind] at h
        rw [bind_map_left] at h
        exact h
      simp only [hH, hP, hR]
      -- the left side, reordered
      have hA : (do
          let _ ← ($ᵗ K : ProbComp K)
          let outs ← M
          let vl ← HL (T.childKeys α outs).1
          let vr ← HR (T.childKeys α outs).2
          pure (nv (T.reveal α outs) vl vr)) =ᵈ (do
          let al ← zl.mapM f
          let kl ← $ᵗ K
          let vl ← RL al kl
          let ar ← zr.mapM f
          let kr ← $ᵗ K
          let vr ← RR ar kr
          let r ← R
          pure (nv r vl vr)) := by
        refine ((EvalDistEq.bind_const _ _).trans (hsv HL HR)).trans ?_
        refine (EvalDistEq.bind_right _ fun kl => EvalDistEq.bind_right _ fun kr =>
          EvalDistEq.bind_bind_swap R (HL kl) _).trans ?_
        refine (EvalDistEq.bind_right _ fun kl => EvalDistEq.bind_bind_swap ($ᵗ K) (HL kl) _).trans ?_
        refine (EvalDistEq.bind_right _ fun kl => EvalDistEq.bind_right _ fun vl =>
          EvalDistEq.bind_right _ fun kr => EvalDistEq.bind_bind_swap R (HR kr) _).trans ?_
        have h1 := ihL.bind_left (fun vl => do
          let kr ← ($ᵗ K : ProbComp K)
          let vr ← HR kr
          let r ← R
          pure (nv r vl vr))
        simp only [bind_assoc] at h1
        refine h1.trans (EvalDistEq.bind_right _ fun al => EvalDistEq.bind_right _ fun kl =>
          EvalDistEq.bind_right _ fun vl => ?_)
        have h2 := ihR.bind_left (fun vr => do
          let r ← R
          pure (nv r vl vr))
        simp only [bind_assoc] at h2
        exact h2
      refine hA.trans (EvalDistEq.symm ?_)
      -- the right side, reordered
      rw [List.mapM_append]
      simp only [bind_assoc, pure_bind]
      refine EvalDistEq.trans (my := do
          let al ← zl.mapM f
          let ar ← zr.mapM f
          let kl ← ($ᵗ K : ProbComp K)
          let kr ← ($ᵗ K : ProbComp K)
          let r ← R
          let vl ← RL al kl
          let vr ← RR ar kr
          pure (nv r vl vr))
        (EvalDistEq.bind_congr_of_support (zl.mapM f) fun al hal =>
          EvalDistEq.bind_right (zr.mapM f) fun ar => ?_) ?_
      · have hlen := length_of_mem_support_mapM f zl al hal
        rw [List.take_left' hlen, List.drop_left' hlen]
        exact (EvalDistEq.bind_const _ _).trans (hsv (RL al) (RR ar))
      refine (EvalDistEq.bind_right _ fun al => EvalDistEq.bind_right _ fun ar =>
        EvalDistEq.bind_right _ fun kl => EvalDistEq.bind_right _ fun kr =>
          EvalDistEq.bind_bind_swap R (RL al kl) _).trans ?_
      refine (EvalDistEq.bind_right _ fun al => EvalDistEq.bind_right _ fun ar =>
        EvalDistEq.bind_right _ fun kl => EvalDistEq.bind_bind_swap ($ᵗ K) (RL al kl) _).trans ?_
      refine (EvalDistEq.bind_right _ fun al => EvalDistEq.bind_right _ fun ar =>
        EvalDistEq.bind_right _ fun kl => EvalDistEq.bind_right _ fun vl =>
          EvalDistEq.bind_right _ fun kr => EvalDistEq.bind_bind_swap R (RR ar kr) _).trans ?_
      refine (EvalDistEq.bind_right _ fun al => EvalDistEq.bind_bind_swap (zr.mapM f) ($ᵗ K) _).trans ?_
      exact EvalDistEq.bind_right _ fun al => EvalDistEq.bind_right _ fun kl =>
        EvalDistEq.bind_bind_swap (zr.mapM f) (RL al kl) _
    · have hH : ∀ k, T.hybridStep ideal d atD e α k = (do
          let outs ← (T.points α).mapM ideal
          pure (TreeView.single α (none, T.reveal α outs))) := fun k => by
        rw [hybridStep, ite_eq_left_of_eq_true _ _ (eq_true hm)]
        simp only [hi, ↓reduceIte]
      have hR : ∀ k ans, T.relayView ideal d e α k ans = (do
          let outs ← (T.points α).mapM ideal
          pure (TreeView.single α (none, T.reveal α outs))) := fun k ans => by
        rw [relayView, ite_eq_left_of_eq_true _ _ (eq_true hm)]
        simp only [hi, ↓reduceIte]
      have hP : T.hopPoints d e α = [] := by
        rw [hopPoints, ite_eq_left_of_eq_true _ _ (eq_true hm), ite_eq_right_of_eq_false _ _ (eq_false hi)]
      simp only [hH, hR, hP, List.mapM_nil, pure_bind]
      exact EvalDistEq.refl _
  · by_cases hd : T.marked α = true ∧ e = d
    · let real : List Y → TreeView K Y := fun outs =>
        if α < T.inner then
          T.nodeView α outs (T.realView (2 * α + 1) (T.childKeys α outs).1)
            (T.realView (2 * α + 2) (T.childKeys α outs).2)
        else TreeView.single α (none, T.reveal α outs)
      have hH : ∀ k, T.hybridStep ideal d atD e α k = real <$> atD α k := fun k => by
        rw [hybridStep, ite_eq_right_of_eq_false _ _ (eq_false hm),
          ite_eq_left_of_eq_true _ _ (eq_true hd), map_eq_bind_pure_comp]
        refine bind_congr fun outs => ?_
        simp only [Function.comp_apply, real]
        split_ifs <;> rfl
      have hR : ∀ k ans, T.relayView ideal d e α k ans = pure (real (ans.headD [])) := fun k ans => by
        rw [relayView, ite_eq_right_of_eq_false _ _ (eq_false hm),
          ite_eq_left_of_eq_true _ _ (eq_true hd)]
        simp only [real]
        split_ifs <;> rfl
      have hP : T.hopPoints d e α = [T.points α] := by
        rw [hopPoints, ite_eq_right_of_eq_false _ _ (eq_false hm),
          ite_eq_left_of_eq_true _ _ (eq_true hd)]
      simp only [hH, hR, hP, List.mapM_cons, List.mapM_nil, bind_assoc, pure_bind,
        List.headD_cons]
      have h := (hF α).map real
      rw [map_bind] at h
      refine h.trans ?_
      rw [map_eq_bind_pure_comp]
      exact EvalDistEq.bind_right _ fun o => (EvalDistEq.bind_const _ _).symm
    · have hH : ∀ k, T.hybridStep ideal d atD e α k = pure (T.realView α k) := fun k => by
        rw [hybridStep, ite_eq_right_of_eq_false _ _ (eq_false hm),
          ite_eq_right_of_eq_false _ _ (eq_false hd)]
      have hR : ∀ k ans, T.relayView ideal d e α k ans = pure (T.realView α k) := fun k ans => by
        rw [relayView, ite_eq_right_of_eq_false _ _ (eq_false hm),
          ite_eq_right_of_eq_false _ _ (eq_false hd)]
      have hP : T.hopPoints d e α = [] := by
        rw [hopPoints, ite_eq_right_of_eq_false _ _ (eq_false hm),
          ite_eq_right_of_eq_false _ _ (eq_false hd)]
      simp only [hH, hR, hP, List.mapM_nil, pure_bind]
      exact EvalDistEq.refl _
termination_by T.inner - α
decreasing_by all_goals omega

/-- **The hybrid `d` is the relayed view on the real keyed family** at the points of the marked
nodes at depth `d`. -/
theorem hybridView_real_evalDistEq_keyedReal
    (hsplit : ∀ α, T.marked α = true → α < T.inner →
      (fun o => (T.childKeys α o, T.reveal α o)) <$> (T.points α).mapM ideal =ᵈ
        (do
          let kl ← $ᵗ K
          let kr ← $ᵗ K
          let r ← T.reveal α <$> (T.points α).mapM ideal
          pure ((kl, kr), r))) :
    (do let k ← $ᵗ K; T.hybridView ideal d k) =ᵈ
      (do
        let ans ← keyedReal T.gen (T.hopPoints d 0 0)
        let k ← $ᵗ K
        T.relayView ideal d 0 0 k ans) :=
  T.hybridStep_evalDistEq ideal d _ (fun xs => (fun k => xs.map (T.gen k)) <$> ($ᵗ K : ProbComp K))
    (fun α => by rw [map_eq_bind_pure_comp]; exact EvalDistEq.refl _) hsplit 0 0

/-- **The hybrid `d + 1` is the relayed view on the ideal keyed family** at the points of the
marked nodes at depth `d`. -/
theorem hybridView_succ_evalDistEq_keyedIdeal
    (hsplit : ∀ α, T.marked α = true → α < T.inner →
      (fun o => (T.childKeys α o, T.reveal α o)) <$> (T.points α).mapM ideal =ᵈ
        (do
          let kl ← $ᵗ K
          let kr ← $ᵗ K
          let r ← T.reveal α <$> (T.points α).mapM ideal
          pure ((kl, kr), r))) :
    (do let k ← $ᵗ K; T.hybridView ideal (d + 1) k) =ᵈ
      (do
        let ans ← keyedIdeal ideal (T.hopPoints d 0 0)
        let k ← $ᵗ K
        T.relayView ideal d 0 0 k ans) := by
  simp only [hybridView, T.hybridStep_succ ideal d 0 0 (Nat.zero_le d)]
  exact T.hybridStep_evalDistEq ideal d _ (fun xs => xs.mapM ideal)
    (fun α => EvalDistEq.bind_const _ _) hsplit 0 0

end Step

/-! ### The hybrids against an adversary -/

section Game

variable {Z : Type} [SampleableType K]

/-- **The relay of the step at depth `d`**: for the tree `T z`, ask the keyed challenge at the
points of its marked nodes at depth `d`, then build the view from the answers. -/
noncomputable def treeRelay (T : Z → KeyedTree K X Y) (ideal : X → ProbComp Y) (d : ℕ) (z : Z) :
    OracleComp (ChalSpec (List (List X)) (List (List Y))) (TreeView K Y) := do
  let ans ← liftM ((ChalSpec (List (List X)) (List (List Y))).query (.inr ((T z).hopPoints d 0 0)))
  liftM (do let k ← $ᵗ K; (T z).relayView ideal d 0 0 k ans : ProbComp (TreeView K Y))

/-- The relay against the challenge oracle for `G` draws the answers from `G`. -/
theorem simulateQ_chalImpl_treeRelay (T : Z → KeyedTree K X Y) (ideal : X → ProbComp Y) (d : ℕ)
    (G : List (List X) → ProbComp (List (List Y))) (z : Z) :
    simulateQ (chalImpl G) (treeRelay T ideal d z) = (do
      let ans ← G ((T z).hopPoints d 0 0)
      let k ← $ᵗ K
      (T z).relayView ideal d 0 0 k ans) := by
  simp [treeRelay, chalImpl, QueryImpl.simulateQ_add_liftM_left, simulateQ_id']

/-- **Keyed trees with hidden paths look ideal, depth by depth**: the challenge game on the real
views (the hybrid `0`) is won at most the sum, over the depths `d < D`, of the keyed generator's
challenge advantages of `treeRelay d` more often than on the hybrid `D`. -/
theorem prEvent_chalGame_hybridView_le (T : Z → KeyedTree K X Y) (gen : K → X → Y)
    (hgen : ∀ z, (T z).gen = gen) (ideal : X → ProbComp Y)
    (hsplit : ∀ z α, (T z).marked α = true → α < (T z).inner →
      (fun o => ((T z).childKeys α o, (T z).reveal α o)) <$> ((T z).points α).mapM ideal =ᵈ
        (do
          let kl ← $ᵗ K
          let kr ← $ᵗ K
          let r ← (T z).reveal α <$> ((T z).points α).mapM ideal
          pure ((kl, kr), r)))
    (adv : OracleComp (ChalSpec Z (TreeView K Y)) Bool) (D : ℕ) :
    Pr{let b ← chalGame (fun z => do let k ← $ᵗ K; pure ((T z).realView 0 k)) adv}[b = true] ≤
      Pr{let b ← chalGame (fun z => do let k ← $ᵗ K; (T z).hybridView ideal D k) adv}[b = true] +
        ∑ d ∈ Finset.range D, chalAdvantage (keyedReal gen) (keyedIdeal ideal)
          (simulateQ (chalRelay (treeRelay T ideal d)) adv) := by
  -- Strategy: the hybrids telescope (`prEvent_chalGame_le_sum`), and each step is the relayed
  -- keyed challenge in distribution.
  have h := prEvent_chalGame_le_sum (fun d z => do let k ← $ᵗ K; (T z).hybridView ideal d k) adv D
  simp only [hybridView_zero] at h
  refine h.trans (add_le_add le_rfl (le_of_eq (Finset.sum_congr rfl fun d _ => ?_)))
  refine chalAdvantage_eq_chalRelay_of_evalDistEq _ _ _ _ _ (fun z => ?_) (fun z => ?_) adv
  · rw [simulateQ_chalImpl_treeRelay]
    have := (T z).hybridView_real_evalDistEq_keyedReal ideal d (hsplit z)
    rw [hgen z] at this
    exact this.symm
  · rw [simulateQ_chalImpl_treeRelay]
    exact ((T z).hybridView_succ_evalDistEq_keyedIdeal ideal d (hsplit z)).symm

end Game

end KeyedTree

end Assay.RandomOracle
