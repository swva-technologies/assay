/-
  Assay - machine-checked cryptographic reference specifications
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/hatter6822/Orbcrypt/blob/main/LICENSE
-/

module

public import Assay.Hardness.GrochowQiao.StructureTensor
public import Assay.Hardness.GrochowQiao.AlgebraWrapper
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Fintype.BigOperators

@[expose] public section

/-!
# Present arrows and path-algebra slots

Bookkeeping that connects the encoder's slot indices (`Fin (dimGQ m)`) to the
basis `QuiverArrow m` of the path algebra:

* the slot index sets `vertexSlotIndices`, `presentArrowSlotIndices` and
  `pathSlotIndices`;
* `slotOfArrow`, the inverse of `slotToArrow ∘ slotEquiv`;
* `presentArrowsSubspace m adj`, the span of the vertices and the arrows
  present in `adj`, which `PathOnlyAlgebra.lean` turns into a subalgebra;
* `pathOnlyStructureTensor`, the encoder restricted to path-algebra slots.
-/

namespace Assay
namespace GrochowQiao

open Assay

/-- Boolean predicate: `i` is a vertex slot. -/
def isVertexSlot (m : ℕ) (i : Fin (dimGQ m)) : Bool :=
  match slotEquiv m i with
  | .vertex _ => true
  | .arrow _ _ => false

/-- Boolean predicate: `i` is a present-arrow slot for the given adjacency. -/
def isPresentArrowSlot (m : ℕ) (adj : Fin m → Fin m → Bool)
    (i : Fin (dimGQ m)) : Bool :=
  match slotEquiv m i with
  | .vertex _ => false
  | .arrow u v => adj u v

/-- The Finset of **vertex slot indices** in `Fin (dimGQ m)`.

A slot index `i` is a vertex slot iff `slotEquiv m i` has the form
`.vertex v` for some `v : Fin m`.  By the `slotEquiv` definition,
this is the lex-first `m` indices in `Fin (dimGQ m)`. -/
def vertexSlotIndices (m : ℕ) : Finset (Fin (dimGQ m)) :=
  Finset.univ.filter (fun i => isVertexSlot m i = true)

/-- The Finset of **present-arrow slot indices** in `Fin (dimGQ m)` for a
given adjacency.

A slot index `i` is a present-arrow slot iff `slotEquiv m i` has the
form `.arrow u v` *and* `adj u v = true`. -/
def presentArrowSlotIndices (m : ℕ) (adj : Fin m → Fin m → Bool) :
    Finset (Fin (dimGQ m)) :=
  Finset.univ.filter (fun i => isPresentArrowSlot m adj i = true)

/-- The Finset of **path-algebra slot indices** in `Fin (dimGQ m)` for a
given adjacency.

This is the union of vertex slots (always path-algebra) and
present-arrow slots (path-algebra iff `adj u v = true`).  Equivalently,
the support of the `isPathAlgebraSlot m adj` predicate. -/
def pathSlotIndices (m : ℕ) (adj : Fin m → Fin m → Bool) :
    Finset (Fin (dimGQ m)) :=
  Finset.univ.filter (fun i => isPathAlgebraSlot m adj i = true)

/-- `i ∈ vertexSlotIndices m` iff `slotEquiv m i` is a vertex slot. -/
theorem mem_vertexSlotIndices_iff (m : ℕ) (i : Fin (dimGQ m)) :
    i ∈ vertexSlotIndices m ↔ ∃ v : Fin m, slotEquiv m i = .vertex v := by
  rw [vertexSlotIndices, Finset.mem_filter, isVertexSlot]
  simp only [Finset.mem_univ, true_and]
  cases h : slotEquiv m i with
  | vertex v =>
    constructor
    · intro _; exact ⟨v, rfl⟩
    · intro _; rfl
  | arrow u v =>
    constructor
    · intro h_eq; exact Bool.noConfusion h_eq
    · rintro ⟨w, hw⟩; nomatch hw

/-- `i ∈ presentArrowSlotIndices m adj` iff `slotEquiv m i` is an arrow
slot `(u, v)` with `adj u v = true`. -/
theorem mem_presentArrowSlotIndices_iff
    (m : ℕ) (adj : Fin m → Fin m → Bool) (i : Fin (dimGQ m)) :
    i ∈ presentArrowSlotIndices m adj ↔
    ∃ u v : Fin m, slotEquiv m i = .arrow u v ∧ adj u v = true := by
  rw [presentArrowSlotIndices, Finset.mem_filter, isPresentArrowSlot]
  simp only [Finset.mem_univ, true_and]
  cases h : slotEquiv m i with
  | vertex v =>
    constructor
    · intro h_eq; exact Bool.noConfusion h_eq
    · rintro ⟨u, w, hw, _⟩; nomatch hw
  | arrow u v =>
    constructor
    · intro h_adj; exact ⟨u, v, rfl, h_adj⟩
    · rintro ⟨u', v', hw, h_adj⟩
      have h_inj : u = u' ∧ v = v' := SlotKind.arrow.injEq u v u' v' |>.mp hw
      obtain ⟨rfl, rfl⟩ := h_inj
      exact h_adj

/-- `i ∈ pathSlotIndices m adj` iff `isPathAlgebraSlot m adj i = true`. -/
@[simp] theorem mem_pathSlotIndices_iff
    (m : ℕ) (adj : Fin m → Fin m → Bool) (i : Fin (dimGQ m)) :
    i ∈ pathSlotIndices m adj ↔ isPathAlgebraSlot m adj i = true := by
  unfold pathSlotIndices
  simp [Finset.mem_filter]

/-- `pathSlotIndices m adj = vertexSlotIndices m ∪ presentArrowSlotIndices m adj`.

The path-algebra slots are exactly the union of vertex slots and
present-arrow slots, since `isPathAlgebraSlot` is `true` on vertex slots
unconditionally and on arrow slots iff `adj u v = true`. -/
theorem pathSlotIndices_eq_vertex_union_presentArrow
    (m : ℕ) (adj : Fin m → Fin m → Bool) :
    pathSlotIndices m adj =
    vertexSlotIndices m ∪ presentArrowSlotIndices m adj := by
  apply Finset.ext
  intro i
  -- Substitute `i = (slotEquiv m).symm (slotEquiv m i)` to set up case analysis
  -- on the slot kind.
  have h_i : i = (slotEquiv m).symm (slotEquiv m i) := (Equiv.symm_apply_apply _ _).symm
  rw [h_i]
  set s := slotEquiv m i with hs
  -- Now the goal is in terms of `(slotEquiv m).symm s` for `s : SlotKind m`.
  cases s with
  | vertex v =>
    simp only [Finset.mem_union, mem_pathSlotIndices_iff, mem_vertexSlotIndices_iff,
      mem_presentArrowSlotIndices_iff, isPathAlgebraSlot_vertex,
      Equiv.apply_symm_apply, true_iff]
    refine Or.inl ⟨v, rfl⟩
  | arrow u v =>
    simp only [Finset.mem_union, mem_pathSlotIndices_iff, mem_vertexSlotIndices_iff,
      mem_presentArrowSlotIndices_iff, isPathAlgebraSlot_arrow,
      Equiv.apply_symm_apply]
    constructor
    · intro h_adj
      exact Or.inr ⟨u, v, rfl, h_adj⟩
    · rintro (⟨w, hw⟩ | ⟨u', v', hw, h_adj⟩)
      · nomatch hw
      · have h_uv : u = u' ∧ v = v' := SlotKind.arrow.injEq u v u' v' |>.mp hw
        rw [h_uv.1, h_uv.2]
        exact h_adj

/-- The inverse of `slotToArrow`: convert a `QuiverArrow m` basis element
back to its `SlotKind m` representation. -/
def arrowToSlot (m : ℕ) : QuiverArrow m → SlotKind m
  | .id v => .vertex v
  | .edge u v => .arrow u v

/-- `slotToArrow` and `arrowToSlot` are mutually inverse. -/
@[simp] theorem slotToArrow_arrowToSlot (m : ℕ) (a : QuiverArrow m) :
    slotToArrow m (arrowToSlot m a) = a := by
  cases a <;> rfl

/-- `arrowToSlot` is the left inverse of `slotToArrow`. -/
@[simp] theorem arrowToSlot_slotToArrow (m : ℕ) (s : SlotKind m) :
    arrowToSlot m (slotToArrow m s) = s := by
  cases s <;> rfl

/-- Slot-of-arrow: convert a `QuiverArrow m` to a slot index in
`Fin (dimGQ m)`.  This is the unique slot index `a` such that
`slotToArrow m (slotEquiv m a) = q`. -/
def slotOfArrow (m : ℕ) (q : QuiverArrow m) : Fin (dimGQ m) :=
  (slotEquiv m).symm (arrowToSlot m q)

/-- Round-trip: the slot index `slotOfArrow m q` recovers the arrow `q`. -/
@[simp] theorem slotToArrow_slotEquiv_slotOfArrow (m : ℕ) (q : QuiverArrow m) :
    slotToArrow m (slotEquiv m (slotOfArrow m q)) = q := by
  unfold slotOfArrow
  rw [Equiv.apply_symm_apply, slotToArrow_arrowToSlot]

/-- **Membership in `presentArrows m adj`** iff `adj u v = true`
(direct unfolding of the `presentArrows` definition).

This is the bridge between the algebraic notion of "arrow element
in the path algebra subspace" and the graph-theoretic notion of
"adjacency". -/
theorem mem_presentArrows_iff (m : ℕ) (adj : Fin m → Fin m → Bool)
    (u v : Fin m) :
    (.edge u v : QuiverArrow m) ∈ presentArrows m adj ↔ adj u v = true := by
  unfold presentArrows
  simp only [Finset.mem_union, Finset.mem_image, Finset.mem_filter,
    Finset.mem_univ, true_and]
  -- LHS: (∃ v', .id v' = .edge u v) ∨ (∃ p, adj p.1 p.2 = true ∧ .edge p.1 p.2 = .edge u v)
  -- RHS: adj u v = true
  constructor
  · rintro (⟨w, hw⟩ | ⟨⟨p₁, p₂⟩, h_adj, h_eq⟩)
    · exact absurd hw (by simp)
    · -- .edge p₁ p₂ = .edge u v ⇒ p₁ = u, p₂ = v.
      have h_inj := QuiverArrow.edge.injEq p₁ p₂ u v |>.mp h_eq
      obtain ⟨rfl, rfl⟩ := h_inj
      exact h_adj
  · intro h_adj
    refine Or.inr ⟨(u, v), h_adj, rfl⟩

/-- The **present-arrows subspace** of `pathAlgebraQuotient m`: vectors
that vanish outside `presentArrows m adj`.

This is the natural codomain of the algebra-iso construction in Phase 3 —
the path-algebra `F[Q_G] / J²` of `adj` is precisely
`presentArrowsSubspace m adj` equipped with the convolution multiplication
inherited from `pathAlgebraQuotient m`. -/
def presentArrowsSubspace (m : ℕ) (adj : Fin m → Fin m → Bool) :
    Submodule ℚ (pathAlgebraQuotient m) where
  carrier := { f : QuiverArrow m → ℚ | ∀ a, a ∉ presentArrows m adj → f a = 0 }
  zero_mem' := by intro a _; rfl
  add_mem' := by
    intro f g hf hg a ha
    show f a + g a = 0
    rw [hf a ha, hg a ha, add_zero]
  smul_mem' := by
    intro c f hf a ha
    show c • f a = 0
    rw [hf a ha, smul_zero]

/-- Membership characterization for `presentArrowsSubspace`. -/
@[simp] theorem mem_presentArrowsSubspace_iff (m : ℕ)
    (adj : Fin m → Fin m → Bool) (f : pathAlgebraQuotient m) :
    f ∈ presentArrowsSubspace m adj ↔
      ∀ a, a ∉ presentArrows m adj → f a = 0 := Iff.rfl

/-- The **vertex-idempotent basis element** `vertexIdempotent m v` lies in
the present-arrows subspace for any adjacency. -/
theorem vertexIdempotent_mem_presentArrowsSubspace (m : ℕ)
    (adj : Fin m → Fin m → Bool) (v : Fin m) :
    vertexIdempotent m v ∈ presentArrowsSubspace m adj := by
  intro a ha
  cases a with
  | id w =>
    -- id w ∈ presentArrows m adj always, contradicting ha.
    exact absurd (presentArrows_id_mem m adj w) ha
  | edge u w =>
    -- vertexIdempotent at edge basis element is 0.
    rfl

/-- The **arrow-element basis** `arrowElement m u v` lies in the
present-arrows subspace iff `adj u v = true`. -/
theorem arrowElement_mem_presentArrowsSubspace (m : ℕ)
    (adj : Fin m → Fin m → Bool) (u v : Fin m) (h : adj u v = true) :
    arrowElement m u v ∈ presentArrowsSubspace m adj := by
  intro a ha
  cases a with
  | id w =>
    -- arrowElement at id basis element is 0.
    rfl
  | edge u' v' =>
    -- We must show arrowElement m u v (.edge u' v') = 0.
    -- arrowElement m u v (.edge u' v') = if u = u' ∧ v = v' then 1 else 0.
    show (if u = u' ∧ v = v' then (1 : ℚ) else 0) = 0
    by_cases h_eq : u = u' ∧ v = v'
    · obtain ⟨rfl, rfl⟩ := h_eq
      -- Then edge u v ∈ presentArrows iff adj u v = true, which holds.
      exact absurd ((presentArrows_edge_mem_iff m adj u v).mpr h) ha
    · simp [h_eq]

/-- Helper: when `i ∈ pathSlotIndices m adj`, the arrow basis element
`slotToArrow m (slotEquiv m i)` lies in `presentArrows m adj`. -/
theorem slotToArrow_mem_presentArrows_of_path
    (m : ℕ) (adj : Fin m → Fin m → Bool) (i : Fin (dimGQ m))
    (h : i ∈ pathSlotIndices m adj) :
    slotToArrow m (slotEquiv m i) ∈ presentArrows m adj := by
  -- Case-split on slotEquiv m i:
  cases h_slot : slotEquiv m i with
  | vertex v =>
    -- slotToArrow (vertex v) = id v, always in presentArrows.
    simp [slotToArrow, presentArrows_id_mem]
  | arrow u w =>
    -- slotToArrow (arrow u w) = edge u w; in presentArrows iff adj u w.
    -- From h_slot and h, we know adj u w = true (i is path slot).
    have h_adj : adj u w = true := by
      rw [pathSlotIndices_eq_vertex_union_presentArrow] at h
      rcases Finset.mem_union.mp h with hv | hp
      · -- i ∈ vertexSlotIndices contradicts slotEquiv m i = arrow u w
        rw [mem_vertexSlotIndices_iff] at hv
        obtain ⟨_, hv'⟩ := hv
        rw [h_slot] at hv'
        nomatch hv'
      · -- i ∈ presentArrowSlotIndices ⇒ adj u w = true.
        rw [mem_presentArrowSlotIndices_iff] at hp
        obtain ⟨u', w', hp', h_adj'⟩ := hp
        rw [h_slot] at hp'
        have : u = u' ∧ w = w' := SlotKind.arrow.injEq u w u' w' |>.mp hp'
        obtain ⟨rfl, rfl⟩ := this
        exact h_adj'
    show QuiverArrow.edge u w ∈ presentArrows m adj
    exact (presentArrows_edge_mem_iff m adj u w).mpr h_adj

/-- Helper: when `a ∈ presentArrows m adj`, the slot index `slotOfArrow m a`
lies in `pathSlotIndices m adj`. -/
theorem slotOfArrow_mem_pathSlotIndices_of_present
    (m : ℕ) (adj : Fin m → Fin m → Bool) (a : QuiverArrow m)
    (h : a ∈ presentArrows m adj) :
    slotOfArrow m a ∈ pathSlotIndices m adj := by
  cases a with
  | id v =>
    -- slotOfArrow (id v) = (slotEquiv m).symm (.vertex v) — a vertex slot.
    rw [pathSlotIndices_eq_vertex_union_presentArrow]
    apply Finset.mem_union_left
    rw [mem_vertexSlotIndices_iff]
    exact ⟨v, by simp [slotOfArrow, arrowToSlot]⟩
  | edge u w =>
    -- a = edge u w ⇒ adj u w = true ⇒ slotOfArrow lies in presentArrowSlotIndices.
    rw [presentArrows_edge_mem_iff] at h
    rw [pathSlotIndices_eq_vertex_union_presentArrow]
    apply Finset.mem_union_right
    rw [mem_presentArrowSlotIndices_iff]
    exact ⟨u, w, by simp [slotOfArrow, arrowToSlot], h⟩

/-- **Sub-task A.4.1 — Path-only structure tensor.**

The Grochow–Qiao encoder restricted to the path-algebra slots of `adj`.
The new tensor has type `Tensor3 (pathSlotIndices m adj).card ℚ`,
indexed by the `Fin`-coercion of `pathSlotIndices m adj` (whose
underlying `Finset` is exhibited by `Fintype.card` and the standard
`Finset.equivFin` enumeration).

`pathOnlyStructureTensor m adj` is the encoder evaluated at the
`Finset.equivFin`-image of each input; `PathOnlyAlgebra.lean` identifies
it with the structure tensor of the present-arrows subalgebra. -/
noncomputable def pathOnlyStructureTensor
    (m : ℕ) (adj : Fin m → Fin m → Bool) :
    Tensor3 (pathSlotIndices m adj).card ℚ :=
  fun i j k =>
    let i' := (pathSlotIndices m adj).equivFin.symm i
    let j' := (pathSlotIndices m adj).equivFin.symm j
    let k' := (pathSlotIndices m adj).equivFin.symm k
    grochowQiaoEncode m adj i'.val j'.val k'.val

/-- **Sub-task A.4.1 (apply) — `pathOnlyStructureTensor` unfolding.** -/
theorem pathOnlyStructureTensor_apply
    (m : ℕ) (adj : Fin m → Fin m → Bool)
    (i j k : Fin (pathSlotIndices m adj).card) :
    pathOnlyStructureTensor m adj i j k =
    grochowQiaoEncode m adj
      ((pathSlotIndices m adj).equivFin.symm i).val
      ((pathSlotIndices m adj).equivFin.symm j).val
      ((pathSlotIndices m adj).equivFin.symm k).val := rfl


end GrochowQiao
end Assay
