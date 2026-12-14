/-
  Assay - machine-checked cryptographic reference specifications
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/hatter6822/Orbcrypt/blob/main/LICENSE
-/

module

public import Mathlib.Algebra.BigOperators.Pi
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.Option
public import Mathlib.Data.Sym.Card
public import Mathlib.Algebra.Module.Basic
public import Assay.Hardness.LinearCode

@[expose] public section

/-!
# GI ≤ linear permutation code equivalence

An encoder from simple graphs on `Fin m` to linear codes over any field `F`,
and a proof that two graphs are isomorphic iff their codes are permutation
equivalent. It is a variant of the incidence code of Petrank and Roth.

## The code

Generators are indexed by `RowIndex m = Fin m ⊕ Sym2 (Fin m)`: one *vertex
row* per vertex and one *edge row* per unordered pair. Coordinates are
`Coord m = (RowIndex m × Fin 3) ⊕ Fin m`: three private coordinates for
every generator, and one shared coordinate per vertex.

* The vertex row of `v` is `1` on its three private coordinates and on the
  shared coordinate of `v` (weight 4).
* The edge row of `s(a, b)` is `1` on its three private coordinates and on
  the shared coordinates of `a` and `b` (weight 5).

`code G` is the span of all vertex rows and of the edge rows of the edges of
`G`. The length depends only on `m`.

## Reverse direction

Every codeword is the combination of the rows with coefficients read off the
private coordinates (`eq_sum_of_mem_code`). Two generators with non-zero
coefficients already give six non-zero private coordinates, so a codeword of
weight at most 5 is a multiple of a single generator
(`exists_support_eq_of_mem_code`). A coordinate permutation between codes
preserves weight, so it maps the support of each vertex row onto the support
of a vertex row (a vertex bijection `τ`) and the support of each edge row
onto the support of an edge row. An edge row meets the vertex rows of its
two endpoints and no others, so `τ` carries edges to edges. Applying the
same argument to the inverse permutation gives the converse.

## Main results

* `GraphCode.code_iff`: `Nonempty (G₁ ≃g G₂) ↔ ArePermEquivalentLinear (code G₁) (code G₂)`.
* `GraphCode.gcProjection`, `GraphCode.spanRows_gcProjection`: the generator
  matrix, with a zero row for each absent edge, is a projection of the
  adjacency matrix whose rows span the code.
* `GraphCode.graphCode_reducesToLinearCE : GIReducesToLinearCE F` and
  `GraphCode.graphCode_reducesToMonomialCE : GIReducesToMonomialCE F`, for
  every field `F`.

## References

* E. Petrank, R. M. Roth, *Is code equivalence easy to decide?*, IEEE Trans.
  Inform. Theory 43(5) (1997), 1602–1604. Their code is the span of the edge
  rows alone; the vertex rows here pin down the vertex coordinates.
-/

namespace Assay
namespace GraphCode

variable {F : Type*} [Field F] {m : ℕ}

/-- Generator indices: a vertex, or an unordered pair of vertices. -/
abbrev RowIndex (m : ℕ) := Fin m ⊕ Sym2 (Fin m)

/-- Coordinates: three private coordinates per generator index, and one
shared coordinate per vertex. -/
abbrev Coord (m : ℕ) := (RowIndex m × Fin 3) ⊕ Fin m

/-- The vertices whose shared coordinate a generator uses: `v` for the
vertex row of `v`, the two endpoints for the edge row of a pair. -/
def touches : RowIndex m → Fin m → Bool
  | .inl v, w => decide (w = v)
  | .inr s, w => decide (w ∈ s)

/-- The generator with index `i`: `1` on its private coordinates and on the
shared coordinates it touches, `0` elsewhere. -/
def row (i : RowIndex m) : Coord m → F
  | .inl (j, _) => if j = i then 1 else 0
  | .inr w => if touches i w then 1 else 0

/-- The generators used by `G`: every vertex row, and the edge rows of the
edges of `G`. -/
def Active (G : SimpleGraph (Fin m)) : RowIndex m → Prop
  | .inl _ => True
  | .inr s => s ∈ G.edgeSet

/-- The linear code of a simple graph. -/
def code (F : Type*) [Field F] (G : SimpleGraph (Fin m)) : Submodule F (Coord m → F) :=
  Submodule.span F (row '' {i | Active G i})

/-- On the private coordinates of `j`, the generator `i` is `1` if `j = i`
and `0` otherwise. -/
@[simp] theorem row_private (i j : RowIndex m) (k : Fin 3) :
    (row i (.inl (j, k)) : F) = if j = i then 1 else 0 := rfl

/-- On the shared coordinate of `w`, the generator `i` is `1` if it touches
`w` and `0` otherwise. -/
@[simp] theorem row_shared (i : RowIndex m) (w : Fin m) :
    (row i (.inr w) : F) = if touches i w then 1 else 0 := rfl

/-- A combination of generators has the coefficient of `i` on each private
coordinate of `i`. -/
theorem sum_smul_row_private (c : RowIndex m → F) (i : RowIndex m) (k : Fin 3) :
    (∑ j, c j • row j) (.inl (i, k)) = c i := by
  rw [Finset.sum_apply, Finset.sum_eq_single i]
  · simp
  · intro j _ hji; simp [Ne.symm hji]
  · simp

/-- Every codeword is the combination of the generators with coefficients
read off the first private coordinates. -/
theorem eq_sum_of_mem_code {G : SimpleGraph (Fin m)} {x : Coord m → F}
    (hx : x ∈ code F G) : x = ∑ i, x (.inl (i, 0)) • row i := by
  -- The identity is linear in `x` and holds for each generator.
  let Φ : (Coord m → F) →ₗ[F] (Coord m → F) :=
    ∑ i, (LinearMap.proj (.inl (i, 0)) : (Coord m → F) →ₗ[F] F).smulRight (row i)
  have hΦ : ∀ y, Φ y = ∑ i, y (.inl (i, 0)) • row i := fun y => by
    simp [Φ, LinearMap.sum_apply]
  have hle : code F G ≤ LinearMap.ker (LinearMap.id - Φ) := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨j, -, rfl⟩
    show row j - Φ (row j) = 0
    rw [sub_eq_zero, hΦ, Finset.sum_eq_single j]
    · simp
    · intro i _ hij; simp [hij]
    · simp
  have := hle hx
  rw [← hΦ]
  exact (sub_eq_zero.1 this)

/-- A codeword vanishes on the private coordinates of unused generators. -/
theorem private_eq_zero_of_not_active {G : SimpleGraph (Fin m)} {x : Coord m → F}
    (hx : x ∈ code F G) {i : RowIndex m} (hi : ¬ Active G i) (k : Fin 3) :
    x (.inl (i, k)) = 0 := by
  have hle : code F G ≤ LinearMap.ker (LinearMap.proj (.inl (i, k)) :
      (Coord m → F) →ₗ[F] F) := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨j, hj, rfl⟩
    have hij : i ≠ j := fun h => hi (h ▸ hj)
    simp [hij]
  exact hle hx

/-- All three private coordinates of a generator carry the same value. -/
theorem private_eq_of_mem_code {G : SimpleGraph (Fin m)} {x : Coord m → F}
    (hx : x ∈ code F G) (i : RowIndex m) (k : Fin 3) :
    x (.inl (i, k)) = x (.inl (i, 0)) := by
  rw [eq_sum_of_mem_code hx, sum_smul_row_private, sum_smul_row_private]

-- ============================================================================
-- Supports and weights of the generators
-- ============================================================================

/-- The support of a generator: its private coordinates and the shared
coordinates it touches. -/
theorem support_row (i : RowIndex m) :
    Function.support (row i : Coord m → F) =
      Set.range (fun k : Fin 3 => (Sum.inl (i, k) : Coord m)) ∪
        Sum.inr '' {w | touches i w = true} := by
  ext c
  rcases c with ⟨j, k⟩ | w
  · simp only [Function.mem_support, row_private, ne_eq, ite_eq_right_iff, one_ne_zero,
      imp_false, not_not, Set.mem_union, Set.mem_range, Sum.inl.injEq, Prod.mk.injEq,
      Set.mem_image, reduceCtorEq, and_false, exists_false, or_false]
    constructor
    · rintro rfl; exact ⟨k, rfl, rfl⟩
    · rintro ⟨_, h, -⟩; exact h.symm
  · simp [row_shared]

/-- The weight of a generator is three plus the number of vertices it
touches. -/
theorem ncard_support_row (i : RowIndex m) :
    (Function.support (row i : Coord m → F)).ncard = 3 + {w | touches i w = true}.ncard := by
  rw [support_row, Set.ncard_union_eq, Set.ncard_range_of_injective,
    Set.ncard_image_of_injective _ Sum.inr_injective]
  · simp
  · intro a b h; simpa using h
  · rw [Set.disjoint_left]
    rintro _ ⟨k, rfl⟩ ⟨w, -, h⟩
    exact Sum.inr_ne_inl h

/-- A vertex row has weight 4. -/
theorem ncard_support_row_vertex (v : Fin m) :
    (Function.support (row (.inl v) : Coord m → F)).ncard = 4 := by
  rw [ncard_support_row]
  have : {w | touches (.inl v : RowIndex m) w = true} = {v} := by
    ext w; simp [touches]
  rw [this, Set.ncard_singleton]

/-- The edge row of a pair of distinct vertices has weight 5. -/
theorem ncard_support_row_edge {s : Sym2 (Fin m)} (hs : ¬ s.IsDiag) :
    (Function.support (row (.inr s) : Coord m → F)).ncard = 5 := by
  rw [ncard_support_row]
  have : {w | touches (.inr s : RowIndex m) w = true} = ↑s.toFinset := by
    ext w; simp [touches]
  rw [this, Set.ncard_coe_finset, Sym2.card_toFinset_of_not_isDiag s hs]

/-- Generators with different indices have different supports. -/
theorem support_row_injective :
    Function.Injective (fun i : RowIndex m => Function.support (row i : Coord m → F)) := by
  intro i j h
  have hi : (Sum.inl (i, 0) : Coord m) ∈ Function.support (row i : Coord m → F) := by simp
  have hj : (Sum.inl (i, 0) : Coord m) ∈ Function.support (row j : Coord m → F) := by
    simpa only [h] using hi
  simpa using hj

/-- The edge row of `s` and the vertex row of `v` share a coordinate iff `v`
is an endpoint of `s`. -/
theorem support_row_edge_inter_vertex_nonempty (s : Sym2 (Fin m)) (v : Fin m) :
    (Function.support (row (.inr s) : Coord m → F) ∩
      Function.support (row (.inl v) : Coord m → F)).Nonempty ↔ v ∈ s := by
  constructor
  · rintro ⟨c, h₁, h₂⟩
    rcases c with ⟨j, k⟩ | w
    · simp only [Function.mem_support, row_private, ne_eq, ite_eq_right_iff, one_ne_zero,
        imp_false, not_not] at h₁ h₂
      exact absurd (h₁.symm.trans h₂) (by simp)
    · simp only [Function.mem_support, row_shared, ne_eq, ite_eq_right_iff, one_ne_zero,
        imp_false, not_not, touches, decide_eq_true_eq] at h₁ h₂
      exact h₂ ▸ h₁
  · intro hv
    exact ⟨.inr v, by simp [touches, hv], by simp [touches]⟩

-- ============================================================================
-- Low-weight codewords
-- ============================================================================

/-- **Low-weight codewords.** A non-zero codeword of weight at most 5 has
the support of a single used generator. -/
theorem exists_support_eq_of_mem_code {G : SimpleGraph (Fin m)} {x : Coord m → F}
    (hx : x ∈ code F G) (h0 : x ≠ 0) (hw : (Function.support x).ncard ≤ 5) :
    ∃ i, Active G i ∧ Function.support x = Function.support (row i : Coord m → F) := by
  -- Strategy: two generators with non-zero coefficients give six non-zero
  -- private coordinates, so exactly one coefficient is non-zero.
  have hunique : ∀ i j, x (.inl (i, 0)) ≠ 0 → x (.inl (j, 0)) ≠ 0 → i = j := by
    intro i j hi hj
    by_contra hij
    let f : Bool × Fin 3 → Coord m := fun p => .inl (if p.1 then i else j, p.2)
    have hf : Function.Injective f := by
      rintro ⟨b₁, k₁⟩ ⟨b₂, k₂⟩ h
      simp only [f, Sum.inl.injEq, Prod.mk.injEq] at h
      obtain ⟨h₁, rfl⟩ := h
      cases b₁ <;> cases b₂ <;> simp_all [eq_comm]
    have hsub : Set.range f ⊆ Function.support x := by
      rintro _ ⟨⟨b, k⟩, rfl⟩
      cases b
      · simpa [f, Function.mem_support, private_eq_of_mem_code hx] using hj
      · simpa [f, Function.mem_support, private_eq_of_mem_code hx] using hi
    have h6 := Set.ncard_le_ncard hsub (Set.toFinite _)
    rw [Set.ncard_range_of_injective hf] at h6
    simp at h6
    omega
  have hsum := eq_sum_of_mem_code hx
  obtain ⟨i, hi⟩ : ∃ i, x (.inl (i, 0)) ≠ 0 := by
    by_contra hall
    push Not at hall
    exact h0 (by rw [hsum]; simp [hall])
  have hxi : x = x (.inl (i, 0)) • row i := by
    conv_lhs => rw [hsum]
    rw [Finset.sum_eq_single i]
    · intro j _ hji
      have : x (.inl (j, 0)) = 0 := by
        by_contra hj; exact hji (hunique j i hj hi)
      simp [this]
    · simp
  refine ⟨i, ?_, ?_⟩
  · by_contra hact
    exact hi (private_eq_zero_of_not_active hx hact 0)
  · rw [hxi]
    ext c
    simp [hi]

-- ============================================================================
-- Reverse direction
-- ============================================================================

/-- Used generators have weight at most 5. -/
theorem ncard_support_row_le_of_active {G : SimpleGraph (Fin m)} {i : RowIndex m}
    (hi : Active G i) : (Function.support (row i : Coord m → F)).ncard ≤ 5 := by
  rcases i with v | s
  · rw [ncard_support_row_vertex]; omega
  · rw [ncard_support_row_edge (G.not_isDiag_of_mem_edgeSet hi)]

/-- A linear map that moves supports along a coordinate permutation `π`
(a permutation or monomial map) and maps `code G₁` into `code G₂` carries the
support of every used generator of `G₁` onto the support of a used
generator of `G₂`. -/
theorem exists_row_image {G₁ G₂ : SimpleGraph (Fin m)} {π : Equiv.Perm (Coord m)}
    {f : (Coord m → F) →ₗ[F] (Coord m → F)}
    (hf : ∀ x, Function.support (f x) = π '' Function.support x)
    (h : (code F G₁).map f ≤ code F G₂) {i : RowIndex m} (hi : Active G₁ i) :
    ∃ j, Active G₂ j ∧
      Function.support (row j : Coord m → F) = π '' Function.support (row i : Coord m → F) := by
  have hy : f (row i : Coord m → F) ∈ code F G₂ :=
    h ⟨row i, Submodule.subset_span ⟨i, hi, rfl⟩, rfl⟩
  have hne : f (row i : Coord m → F) ≠ 0 := by
    intro h0
    have hmem : π (.inl (i, 0)) ∈ Function.support (f (row i : Coord m → F)) := by
      rw [hf]; exact ⟨_, by simp, rfl⟩
    simp [h0] at hmem
  obtain ⟨j, hj, hsupp⟩ := exists_support_eq_of_mem_code hy hne
    (by rw [hf, Set.ncard_image_of_injective _ π.injective]
        exact ncard_support_row_le_of_active hi)
  exact ⟨j, hj, by rw [← hsupp, hf]⟩

/-- **One direction of the reverse argument.** A linear map that moves
supports along a coordinate permutation `π` and maps `code G₁` into
`code G₂` induces a vertex map `τ`, matching vertex-row supports, that
carries edges of `G₁` to edges of `G₂`. -/
theorem exists_vertex_map {G₁ G₂ : SimpleGraph (Fin m)} {π : Equiv.Perm (Coord m)}
    {f : (Coord m → F) →ₗ[F] (Coord m → F)}
    (hf : ∀ x, Function.support (f x) = π '' Function.support x)
    (h : (code F G₁).map f ≤ code F G₂) :
    ∃ τ : Fin m → Fin m,
      (∀ v, Function.support (row (.inl (τ v)) : Coord m → F) =
        π '' Function.support (row (.inl v) : Coord m → F)) ∧
      ∀ a b, G₁.Adj a b → G₂.Adj (τ a) (τ b) := by
  -- Vertex rows go to vertex rows: weight 4 is not the weight of an edge row.
  have hvert : ∀ v : Fin m, ∃ w : Fin m,
      Function.support (row (.inl w) : Coord m → F) =
        π '' Function.support (row (.inl v) : Coord m → F) := by
    intro v
    obtain ⟨j, hj, hsupp⟩ := exists_row_image hf h (i := .inl v) trivial
    rcases j with w | s
    · exact ⟨w, hsupp⟩
    · have h5 := ncard_support_row_edge (F := F) (G₂.not_isDiag_of_mem_edgeSet hj)
      rw [hsupp, Set.ncard_image_of_injective _ π.injective, ncard_support_row_vertex] at h5
      omega
  choose τ hτ using hvert
  refine ⟨τ, hτ, fun a b hab => ?_⟩
  have hs : s(a, b) ∈ G₁.edgeSet := hab
  obtain ⟨j, hj, hsupp⟩ := exists_row_image hf h (i := .inr s(a, b)) hs
  rcases j with w | s'
  · have h4 := ncard_support_row_vertex (F := F) w
    rw [hsupp, Set.ncard_image_of_injective _ π.injective,
      ncard_support_row_edge (G₁.not_isDiag_of_mem_edgeSet hs)] at h4
    omega
  -- `τ a` and `τ b` are endpoints of `s'`.
  have hend : ∀ v ∈ s(a, b), τ v ∈ s' := by
    intro v hv
    refine (support_row_edge_inter_vertex_nonempty (F := F) s' (τ v)).1 ?_
    rw [hsupp, hτ, ← Set.image_inter π.injective]
    exact ((support_row_edge_inter_vertex_nonempty (F := F) _ v).2 hv).image _
  have hne : τ a ≠ τ b := by
    intro hab'
    have := hτ a
    rw [hab', hτ b] at this
    have := support_row_injective (F := F) ((Set.image_injective.2 π.injective) this)
    exact G₁.ne_of_adj hab (Sum.inl_injective this).symm
  have hs' : s' = s(τ a, τ b) :=
    (Sym2.mem_and_mem_iff hne).1 ⟨hend a (Sym2.mem_mk_left a b), hend b (Sym2.mem_mk_right a b)⟩
  have : s(τ a, τ b) ∈ G₂.edgeSet := hs' ▸ hj
  exact this

/-- **Reverse direction, monomial form.** Monomially equivalent codes come
from isomorphic graphs. -/
theorem nonempty_iso_of_areMonomialEquivalentLinear {G₁ G₂ : SimpleGraph (Fin m)}
    (h : AreMonomialEquivalentLinear (code F G₁) (code F G₂)) : Nonempty (G₁ ≃g G₂) := by
  -- Strategy: vertex maps `τ` from `(π, d)` and `τ'` from its inverse;
  -- `τ' ∘ τ = id` because vertex-row supports determine the vertex.
  obtain ⟨π, d, hπ⟩ := h
  have hinv : (code F G₂).map (monoCode π⁻¹ (fun i => (d (π i))⁻¹)) = code F G₁ := by
    rw [← hπ, ← Submodule.map_comp, monoCode_inv_comp, Submodule.map_id]
  obtain ⟨τ, hτ, hadj⟩ := exists_vertex_map (support_monoCode π d) hπ.le
  obtain ⟨τ', hτ', hadj'⟩ := exists_vertex_map (support_monoCode π⁻¹ _) hinv.le
  have hleft : ∀ v, τ' (τ v) = v := by
    intro v
    have h₁ := hτ' (τ v)
    have hid : (fun x => π⁻¹ (π x)) = id := funext fun x => by simp
    rw [hτ v, Set.image_image, hid, Set.image_id] at h₁
    exact Sum.inl_injective (support_row_injective (F := F) h₁)
  have hbij : Function.Bijective τ :=
    Finite.injective_iff_bijective.1 (Function.LeftInverse.injective hleft)
  refine ⟨{ toEquiv := Equiv.ofBijective τ hbij, map_rel_iff' := ?_ }⟩
  intro a b
  simp only [Equiv.ofBijective_apply]
  constructor
  · intro h₂
    have := hadj' _ _ h₂
    rwa [hleft, hleft] at this
  · exact hadj a b

/-- **Reverse direction.** Permutation-equivalent codes come from isomorphic
graphs. -/
theorem nonempty_iso_of_arePermEquivalentLinear {G₁ G₂ : SimpleGraph (Fin m)}
    (h : ArePermEquivalentLinear (code F G₁) (code F G₂)) : Nonempty (G₁ ≃g G₂) :=
  nonempty_iso_of_areMonomialEquivalentLinear h.areMonomialEquivalentLinear

-- ============================================================================
-- Forward direction
-- ============================================================================

/-- A vertex permutation acting on unordered pairs. -/
def sym2Perm (e : Equiv.Perm (Fin m)) : Equiv.Perm (Sym2 (Fin m)) where
  toFun := Sym2.map e
  invFun := Sym2.map e.symm
  left_inv s := by simp [Sym2.map_map]
  right_inv s := by simp [Sym2.map_map]

/-- A vertex permutation acting on generator indices. -/
def rowPerm (e : Equiv.Perm (Fin m)) : Equiv.Perm (RowIndex m) :=
  Equiv.sumCongr e (sym2Perm e)

/-- A vertex permutation acting on coordinates. -/
def coordPerm (e : Equiv.Perm (Fin m)) : Equiv.Perm (Coord m) :=
  Equiv.sumCongr (Equiv.prodCongr (rowPerm e) (Equiv.refl _)) e

/-- Permuting coordinates by `coordPerm e` permutes the generators by
`rowPerm e`. -/
theorem permCode_coordPerm_row (e : Equiv.Perm (Fin m)) (i : RowIndex m) :
    permCode (coordPerm e) (row i : Coord m → F) = row (rowPerm e i) := by
  ext c
  rcases c with ⟨j, k⟩ | w
  · simp only [permCode_apply, coordPerm, Equiv.sumCongr_symm, Equiv.sumCongr_apply,
      Sum.map_inl, Equiv.prodCongr_symm, Equiv.prodCongr_apply, Prod.map, row_private]
    congr 1
    exact propext (Equiv.symm_apply_eq _)
  · simp only [permCode_apply, coordPerm, Equiv.sumCongr_symm, Equiv.sumCongr_apply,
      Sum.map_inr, row_shared]
    congr 1
    rcases i with v | s
    · simp [touches, rowPerm, Equiv.symm_apply_eq]
    · simp only [touches, rowPerm, Equiv.sumCongr_apply, Sum.map_inr, sym2Perm,
        Equiv.coe_fn_mk, Sym2.mem_map, decide_eq_true_eq]
      apply propext
      constructor
      · intro h; exact ⟨_, h, by simp⟩
      · rintro ⟨a, ha, rfl⟩; simpa using ha

/-- A graph isomorphism maps used generators to used generators. -/
theorem active_rowPerm {G₁ G₂ : SimpleGraph (Fin m)} (σ : G₁ ≃g G₂) (i : RowIndex m) :
    Active G₂ (rowPerm σ.toEquiv i) ↔ Active G₁ i := by
  rcases i with v | s
  · exact Iff.rfl
  · exact σ.map_mem_edgeSet_iff

/-- **Forward direction.** Isomorphic graphs have permutation-equivalent
codes. -/
theorem arePermEquivalentLinear_of_iso {G₁ G₂ : SimpleGraph (Fin m)} (σ : G₁ ≃g G₂) :
    ArePermEquivalentLinear (code F G₁) (code F G₂) := by
  refine ⟨coordPerm σ.toEquiv, ?_⟩
  rw [code, code, Submodule.map_span, Set.image_image]
  congr 1
  ext y
  simp only [Set.mem_image, Set.mem_ofPred_eq, permCode_coordPerm_row]
  constructor
  · rintro ⟨i, hi, rfl⟩
    exact ⟨_, (active_rowPerm σ i).2 hi, rfl⟩
  · rintro ⟨j, hj, rfl⟩
    refine ⟨(rowPerm σ.toEquiv).symm j, (active_rowPerm σ _).1 (by simpa using hj), by simp⟩

/-- **GI ≤ linear permutation code equivalence.** Two simple graphs are
isomorphic iff their codes are permutation equivalent, over any field. -/
theorem code_iff (G₁ G₂ : SimpleGraph (Fin m)) :
    Nonempty (G₁ ≃g G₂) ↔ ArePermEquivalentLinear (code F G₁) (code F G₂) :=
  ⟨fun ⟨σ⟩ => arePermEquivalentLinear_of_iso σ, nonempty_iso_of_arePermEquivalentLinear⟩

/-- The code length: the number of coordinates, `3 · (m + #Sym2 (Fin m)) + m`. -/
def dimGC (m : ℕ) : ℕ := Fintype.card (Coord m)

/-- The code of `G` with coordinates relabelled to `Fin (dimGC m)`. -/
noncomputable def codeFin (F : Type*) [Field F] (G : SimpleGraph (Fin m)) :
    Submodule F (Fin (dimGC m) → F) :=
  (code F G).map (reindexCode (Fintype.equivFin (Coord m)))

/-- **GI ≤ monomial code equivalence.** Two simple graphs are isomorphic iff
their codes are monomially equivalent, over any field. Monomial equivalence
is the code equivalence problem of LESS. -/
theorem code_iff_monomial (G₁ G₂ : SimpleGraph (Fin m)) :
    Nonempty (G₁ ≃g G₂) ↔ AreMonomialEquivalentLinear (code F G₁) (code F G₂) :=
  ⟨fun ⟨σ⟩ => (arePermEquivalentLinear_of_iso σ).areMonomialEquivalentLinear,
    nonempty_iso_of_areMonomialEquivalentLinear⟩

-- ============================================================================
-- The encoder as a projection
-- ============================================================================

/-- The number of generators, `m + #Sym2 (Fin m)`. -/
def rowsGC (m : ℕ) : ℕ := Fintype.card (RowIndex m)

/-- The ordered pair of vertices the edge row of `s` reads: a representative
of the unordered pair. -/
noncomputable def edgeEnds (s : Sym2 (Fin m)) : Fin m × Fin m := Quot.out s

/-- The representative represents the pair. -/
theorem mk_edgeEnds (s : Sym2 (Fin m)) : s((edgeEnds s).1, (edgeEnds s).2) = s :=
  Quot.out_eq s

/-- The generator matrix of an adjacency matrix: every vertex row, and the
edge row of `s` when the adjacency bit of its ends is set (a zero row
otherwise). -/
noncomputable def genRow (F : Type*) [Field F] (adj : Fin m → Fin m → Bool) :
    RowIndex m → Coord m → F
  | .inl v => row (.inl v)
  | .inr s => if adj (edgeEnds s).1 (edgeEnds s).2 then row (.inr s) else 0

/-- An edge row is used by `G` exactly when the adjacency bit of its ends is
set. -/
theorem active_inr_iff (G : SimpleGraph (Fin m)) (s : Sym2 (Fin m)) :
    Active G (.inr s) ↔ adjBool G (edgeEnds s).1 (edgeEnds s).2 = true := by
  rw [adjBool_eq_true]
  have h := SimpleGraph.mem_edgeSet G (v := (edgeEnds s).1) (w := (edgeEnds s).2)
  rw [mk_edgeEnds] at h
  exact h

/-- The rows of the generator matrix of `adjBool G` span the code of `G`:
the zero rows add nothing. -/
theorem spanRows_genRow (G : SimpleGraph (Fin m)) :
    spanRows (genRow F (adjBool G)) = code F G := by
  apply le_antisymm
  · refine Submodule.span_le.2 ?_
    rintro _ ⟨i, rfl⟩
    rcases i with v | s
    · exact Submodule.subset_span ⟨.inl v, trivial, rfl⟩
    · simp only [genRow]
      split_ifs with h
      · exact Submodule.subset_span ⟨.inr s, (active_inr_iff G s).2 h, rfl⟩
      · exact zero_mem _
  · refine Submodule.span_le.2 ?_
    rintro _ ⟨i, hi, rfl⟩
    rcases i with v | s
    · exact Submodule.subset_span ⟨.inl v, rfl⟩
    · exact Submodule.subset_span ⟨.inr s, by simp [genRow, (active_inr_iff G s).1 hi]⟩

/-- The generators, numbered `0, …, rowsGC m - 1`. -/
noncomputable def rowEquiv (m : ℕ) : Fin (rowsGC m) ≃ RowIndex m :=
  (Fintype.equivFin _).symm

/-- The coordinates, numbered `0, …, dimGC m - 1`. -/
noncomputable def coordEquiv (m : ℕ) : Fin (dimGC m) ≃ Coord m :=
  (Fintype.equivFin _).symm

/-- The adjacency bit a generator-matrix entry reads: the ends of the pair
for an edge row, none for a vertex row. -/
noncomputable def genBit (x : Fin (rowsGC m) × Fin (dimGC m)) : Option (Fin m × Fin m) :=
  match rowEquiv m x.1 with
  | .inl _ => none
  | .inr s => some (edgeEnds s)

/-- **The graph-code encoder as a projection.** Entry `(r, c)` of the
generator matrix is a constant on vertex rows and reads the adjacency bit of
the pair on edge rows. -/
noncomputable def gcProjection (F : Type*) [Field F] (m : ℕ) :
    AdjProjection m (Fin (rowsGC m) × Fin (dimGC m)) F :=
  AdjProjection.ofLocal genBit fun x adj => genRow F adj (rowEquiv m x.1) (coordEquiv m x.2)

/-- The projection computes the generator matrix, renumbered. -/
theorem gcProjection_matrix (adj : Fin m → Fin m → Bool) :
    (gcProjection F m).matrix adj = fun r c => genRow F adj (rowEquiv m r) (coordEquiv m c) := by
  -- Only edge rows read `adj`, and they read the bit `genBit` names.
  have hloc : ∀ (x : Fin (rowsGC m) × Fin (dimGC m)) (adj adj' : Fin m → Fin m → Bool),
      (∀ q, genBit x = some q → adj q.1 q.2 = adj' q.1 q.2) →
      genRow F adj (rowEquiv m x.1) (coordEquiv m x.2) =
        genRow F adj' (rowEquiv m x.1) (coordEquiv m x.2) := by
    intro x adj adj' h
    unfold genBit at h
    generalize rowEquiv m x.1 = i at h ⊢
    rcases i with v | s
    · rfl
    · simp only [genRow, h _ rfl]
  funext r c
  exact congrFun (AdjProjection.eval_ofLocal hloc adj) (r, c)

/-- The rows of the projection's matrix span the code of `G`, with its
coordinates renumbered. -/
theorem spanRows_gcProjection (G : SimpleGraph (Fin m)) :
    spanRows ((gcProjection F m).matrix (adjBool G)) = codeFin F G := by
  rw [gcProjection_matrix, codeFin, ← spanRows_genRow, spanRows, spanRows, Submodule.map_span,
    ← Set.range_comp]
  exact congrArg (Submodule.span F) ((rowEquiv m).surjective.range_comp
    (fun i c => genRow F (adjBool G) i (coordEquiv m c)))

/-- There are at most `m + m²` generators. -/
theorem rowsGC_le (m : ℕ) : rowsGC m ≤ m + m * m := by
  have h : Fintype.card (Sym2 (Fin m)) ≤ m * m := by
    have := Fintype.card_le_of_surjective (fun p : Fin m × Fin m => s(p.1, p.2))
      (fun s => by obtain ⟨p, rfl⟩ := Quot.mk_surjective s; exact ⟨p, rfl⟩)
    simpa using this
  simp only [rowsGC, RowIndex, Fintype.card_sum, Fintype.card_fin]
  omega

/-- The code length is `3 · rowsGC m + m`. -/
theorem dimGC_eq (m : ℕ) : dimGC m = 3 * rowsGC m + m := by
  simp only [dimGC, rowsGC, Coord, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
  omega

/-- Both sizes are at most `7 (m + 1)²`. -/
theorem rowsGC_le_sq (m : ℕ) : rowsGC m ≤ 7 * (m + 1) ^ 2 ∧ dimGC m ≤ 7 * (m + 1) ^ 2 := by
  have hr := rowsGC_le m
  have hsq : m * m ≤ (m + 1) ^ 2 := by
    rw [sq]; exact Nat.mul_le_mul (Nat.le_succ m) (Nat.le_succ m)
  have hm : m + 1 ≤ (m + 1) ^ 2 := Nat.le_self_pow (by decide) _
  rw [dimGC_eq]
  generalize (m + 1) ^ 2 = t at hsq hm
  generalize m * m = q at hr hsq
  omega

/-- **GI ≤ linear permutation code equivalence over every field**, by a
projection to `rowsGC m × dimGC m` generator matrices, with
`rowsGC m = m + #Sym2 (Fin m)` and `dimGC m = 3 · rowsGC m + m`. -/
theorem graphCode_reducesToLinearCE (F : Type*) [Field F] : GIReducesToLinearCE F :=
  ⟨rowsGC, dimGC, gcProjection F, ⟨7, 2, fun m => (rowsGC_le_sq m).1⟩,
    ⟨7, 2, fun m => (rowsGC_le_sq m).2⟩, fun _ G₁ G₂ => by
      rw [spanRows_gcProjection, spanRows_gcProjection]
      exact (code_iff G₁ G₂).trans (arePermEquivalentLinear_reindex_iff _ _ _).symm⟩

/-- **GI ≤ monomial code equivalence over every field**, by the same
projection. Monomial equivalence is the code equivalence problem of LESS. -/
theorem graphCode_reducesToMonomialCE (F : Type*) [Field F] : GIReducesToMonomialCE F :=
  ⟨rowsGC, dimGC, gcProjection F, ⟨7, 2, fun m => (rowsGC_le_sq m).1⟩,
    ⟨7, 2, fun m => (rowsGC_le_sq m).2⟩, fun _ G₁ G₂ => by
      rw [spanRows_gcProjection, spanRows_gcProjection]
      exact (code_iff_monomial G₁ G₂).trans (areMonomialEquivalentLinear_reindex_iff _ _ _).symm⟩

end GraphCode
end Assay
