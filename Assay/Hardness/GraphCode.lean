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
public import Assay.Hardness.CodePadding
public import Mathlib.Order.Sym2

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
* `GraphCode.gcUniform`, `GraphCode.spanRows_gcUniform`: a uniform
  projection of the adjacency matrix (one row per vertex and per ordered pair
  of vertices, zero unless the pair is an edge `u < v`) whose rows span the
  code padded with zero coordinates (`padCode`).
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

/-- **GI ≤ monomial code equivalence.** Two simple graphs are isomorphic iff
their codes are monomially equivalent, over any field. Monomial equivalence
is the code equivalence problem of LESS. -/
theorem code_iff_monomial (G₁ G₂ : SimpleGraph (Fin m)) :
    Nonempty (G₁ ≃g G₂) ↔ AreMonomialEquivalentLinear (code F G₁) (code F G₂) :=
  ⟨fun ⟨σ⟩ => (arePermEquivalentLinear_of_iso σ).areMonomialEquivalentLinear,
    nonempty_iso_of_areMonomialEquivalentLinear⟩

-- ============================================================================
-- The encoder as a uniform projection
-- ============================================================================

open ArithTerm

/-- The number of uniform rows, `m + m²`: the vertices, then the ordered pairs. -/
def rowsT : ArithTerm 2 := size + size * size
/-- The first vertex of the pair of row `r ≥ m`: `(r - m) / m`. -/
def pairUT : ArithTerm 2 := (var 0 - size) / size
/-- The second vertex of the pair of row `r ≥ m`: `(r - m) % m`. -/
def pairVT : ArithTerm 2 := (var 0 - size) % size
/-- `[r < m]`: row `r` is a vertex row. -/
def vertexRowT : ArithTerm 2 := ltT (var 0) size
/-- `[c is a private coordinate of row r]`. -/
def privHitT : ArithTerm 2 := ltT (var 1) (const 3 * rowsT) * eqT (var 1 / const 3) (var 0)
/-- `[c is the shared coordinate of vertex t]`. -/
def sharedT (t : ArithTerm 2) : ArithTerm 2 := eqT (var 1) (const 3 * rowsT + t)

/-- **The graph-code encoder as a uniform projection.** Rows `0, …, m - 1` are
the vertex rows; row `m + m·u + v` is the edge row of the pair `(u, v)`, which
reads the adjacency bit `(u, v)` when `u < v` and is zero otherwise.
Coordinates `3r, 3r + 1, 3r + 2` are private to row `r`; coordinate
`3(m + m²) + w` is the shared coordinate of vertex `w`. -/
def gcUniform : UniformProjection 2 where
  side := ![size + size * size, const 3 * (size + size * size) + size]
  reads := (const 1 - vertexRowT) * ltT pairUT pairVT
  src := pairUT
  dst := pairVT
  val₀ := vertexRowT * (privHitT + sharedT (var 0))
  val₁ := vertexRowT * (privHitT + sharedT (var 0)) +
    (const 1 - vertexRowT) * (privHitT + sharedT pairUT + sharedT pairVT)

/-- There are `m + m²` rows. -/
theorem gcUniform_sideAt_zero (m : ℕ) : gcUniform.sideAt m 0 = m + m * m := rfl
/-- There are `3 (m + m²) + m` columns. -/
theorem gcUniform_sideAt_one (m : ℕ) : gcUniform.sideAt m 1 = 3 * (m + m * m) + m := rfl

/-- The first component of `m·a + b` in base `m`. -/
theorem pair_div (m a b : ℕ) (hb : b < m) : (m * a + b) / m = a := by
  rw [Nat.add_comm, Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt hb, Nat.zero_add]

/-- The second component of `m·a + b` in base `m`. -/
theorem pair_mod (m a b : ℕ) (hb : b < m) : (m * a + b) % m = b := by
  rw [Nat.add_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hb]

/-- Base-`m` pairs are equal iff their components are. -/
theorem pair_eq_iff {m a b a' b' : ℕ} (hb : b < m) (hb' : b' < m) :
    m * a + b = m * a' + b' ↔ a = a' ∧ b = b' := by
  constructor
  · intro h
    exact ⟨by rw [← pair_div m a b hb, h, pair_div m a' b' hb'],
      by rw [← pair_mod m a b hb, h, pair_mod m a' b' hb']⟩
  · rintro ⟨rfl, rfl⟩; rfl

/-- On a vertex row the entry is `1` on the row's private and shared
coordinates. -/
theorem gcUniform_entry_vertex (m : ℕ) (adj : Fin m → Fin m → Bool) (r c : ℕ) (hr : r < m) :
    (gcUniform.entry m adj ![r, c] : ℕ) =
      if (c < 3 * (m + m * m) ∧ c / 3 = r) ∨ c = 3 * (m + m * m) + r then 1 else 0 := by
  have hpos : gcUniform.pos m ![r, c] = none := by
    unfold UniformProjection.pos
    refine dite_eq_right_iff.2 fun hc => absurd hc ?_
    simp [gcUniform, vertexRowT, hr]
  rw [UniformProjection.entry, hpos]
  by_cases h1 : c < 3 * (m + m * m) <;> by_cases h2 : c / 3 = r <;>
    by_cases h3 : c = 3 * (m + m * m) + r <;>
    simp [gcUniform, vertexRowT, privHitT, sharedT, rowsT, hr, h1, h2, h3]

/-- On the row of the pair `(a, b)` the entry is `1` on the row's private
coordinates and the shared coordinates of `a` and `b` when `a < b` and the
adjacency bit is set, and `0` otherwise. -/
theorem gcUniform_entry_pair (m : ℕ) (adj : Fin m → Fin m → Bool) (a b : Fin m) (c : ℕ) :
    (gcUniform.entry m adj ![m + m * a.val + b.val, c] : ℕ) =
      if a < b ∧ adj a b = true ∧ ((c < 3 * (m + m * m) ∧ c / 3 = m + m * a.val + b.val) ∨
          c = 3 * (m + m * m) + a.val ∨ c = 3 * (m + m * m) + b.val) then 1 else 0 := by
  have hb := b.isLt
  have hu : (m + m * a.val + b.val - m) / m = a.val := by
    rw [Nat.add_assoc, Nat.add_sub_cancel_left, pair_div m _ _ hb]
  have hv : (m + m * a.val + b.val - m) % m = b.val := by
    rw [Nat.add_assoc, Nat.add_sub_cancel_left, pair_mod m _ _ hb]
  have hnv : ¬ m + m * a.val + b.val < m := by omega
  by_cases hab : a < b
  · have hpos : gcUniform.pos m ![m + m * a.val + b.val, c] = some (a, b) := by
      unfold UniformProjection.pos
      split_ifs with hcond
      · simp [gcUniform, pairUT, pairVT, hu, hv]
      · refine absurd ?_ hcond
        simp [gcUniform, vertexRowT, pairUT, pairVT, hu, hv, hnv, Fin.lt_def.1 hab]
    rw [UniformProjection.entry, hpos]
    by_cases hadj : adj a b
    · have hab' := Fin.lt_def.1 hab
      simp only [Option.elim_some, hadj, ite_true]
      by_cases h1 : c < 3 * (m + m * m) <;> by_cases h2 : c / 3 = m + m * a.val + b.val <;>
        by_cases h3 : c = 3 * (m + m * m) + a.val <;> by_cases h4 : c = 3 * (m + m * m) + b.val <;>
        simp [gcUniform, vertexRowT, privHitT, sharedT, rowsT, pairUT, pairVT, hu, hv, hnv, hab,
          h1, h2, h3, h4] <;> omega
    · simp [hadj, hab, gcUniform, vertexRowT, hnv]
  · have hpos : gcUniform.pos m ![m + m * a.val + b.val, c] = none := by
      unfold UniformProjection.pos
      refine dite_eq_right_iff.2 fun hc => absurd hc ?_
      simp [gcUniform, vertexRowT, pairUT, pairVT, hu, hv, hnv, Fin.lt_def.not.1 hab]
    rw [UniformProjection.entry, hpos]
    simp [hab, gcUniform, vertexRowT, hnv]


/-- The uniform row of a generator: `v` for the vertex row of `v`, and
`m + m·a + b` for the edge row of the pair `{a, b}` with `a ≤ b`. -/
def rowNum : RowIndex m → ℕ
  | .inl v => v.val
  | .inr s => m + m * s.inf.val + s.sup.val

/-- The uniform coordinate of a coordinate of the graph code. -/
def coordNum : Coord m → ℕ
  | .inl (i, k) => 3 * rowNum i + k.val
  | .inr w => 3 * (m + m * m) + w.val

/-- A base-`m` pair is below `m²`. -/
theorem pair_lt_sq {a b : ℕ} (ha : a < m) (hb : b < m) : m * a + b < m * m :=
  calc m * a + b < m * a + m := by omega
    _ = m * (a + 1) := by rw [Nat.mul_succ]
    _ ≤ m * m := Nat.mul_le_mul_left _ ha

/-- Uniform row numbers are below `m + m²`. -/
theorem rowNum_lt (i : RowIndex m) : rowNum i < m + m * m := by
  rcases i with v | s
  · have := v.isLt; simp only [rowNum]; omega
  · have := pair_lt_sq s.inf.isLt s.sup.isLt
    simp only [rowNum]; omega

/-- Distinct generators have distinct uniform rows. -/
theorem rowNum_injective : Function.Injective (rowNum (m := m)) := by
  rintro (v | s) (v' | s') h <;> simp only [rowNum] at h
  · exact congrArg _ (Fin.ext h)
  · have := v.isLt; omega
  · have := v'.isLt; omega
  · rw [Nat.add_assoc, Nat.add_assoc, Nat.add_left_cancel_iff,
      pair_eq_iff s.sup.isLt s'.sup.isLt] at h
    exact congrArg _ (Sym2.inf_eq_inf_and_sup_eq_sup.1 ⟨Fin.ext h.1, Fin.ext h.2⟩)

/-- Uniform coordinate numbers are below `3 (m + m²) + m`. -/
theorem coordNum_lt (y : Coord m) : coordNum y < 3 * (m + m * m) + m := by
  rcases y with ⟨i, k⟩ | w
  · have := rowNum_lt i; have := k.isLt; simp only [coordNum]; omega
  · have := w.isLt; simp only [coordNum]; omega

/-- Distinct coordinates have distinct uniform numbers. -/
theorem coordNum_injective : Function.Injective (coordNum (m := m)) := by
  rintro (⟨i, k⟩ | w) (⟨i', k'⟩ | w') h <;> simp only [coordNum] at h
  · have hk := k.isLt; have hk' := k'.isLt
    have h1 : rowNum i = rowNum i' := by omega
    have h2 : k.val = k'.val := by omega
    rw [rowNum_injective h1, Fin.ext h2]
  · have := rowNum_lt i; have := k.isLt; omega
  · have := rowNum_lt i'; have := k'.isLt; omega
  · exact congrArg _ (Fin.ext (by omega))

/-- The coordinates of the graph code inside the uniform coordinates. -/
def coordEmb (m : ℕ) : Coord m ↪ Fin (gcUniform.sideAt m 1) :=
  ⟨fun y => ⟨coordNum y, coordNum_lt y⟩, fun _ _ h => coordNum_injective (Fin.ext_iff.1 h)⟩

/-- Casting an indicator. -/
theorem cast_ite_one_zero {S : Type*} [AddMonoidWithOne S] (p : Prop) [Decidable p] :
    ((if p then 1 else 0 : ℕ) : S) = if p then 1 else 0 := by
  split_ifs <;> simp

/-- A pair is the pair of its minimum and maximum. -/
theorem sym2_eq_mk_inf_sup (s : Sym2 (Fin m)) : s = s(Sym2.inf s, Sym2.sup s) :=
  (Sym2.sortEquiv.symm_apply_apply s).symm

/-- The members of a pair are its minimum and maximum. -/
theorem mem_iff_inf_or_sup (s : Sym2 (Fin m)) (w : Fin m) :
    w ∈ s ↔ w = Sym2.inf s ∨ w = Sym2.sup s := by
  conv_lhs => rw [sym2_eq_mk_inf_sup s]
  exact Sym2.mem_iff

/-- Entry `(rowNum i, coordNum y)` of the uniform matrix is entry `y` of the
generator `i`, for a generator used by `G`. -/
theorem gcUniform_entry_coordNum (F : Type*) [Field F] (G : SimpleGraph (Fin m))
    (i : RowIndex m) (hi : Active G i) (y : Coord m) :
    ((gcUniform.entry m (adjBool G) ![rowNum i, coordNum y] : ℕ) : F) = row i y := by
  rcases i with v | s
  · rw [show rowNum (.inl v) = v.val from rfl, gcUniform_entry_vertex m _ _ _ v.isLt,
      cast_ite_one_zero]
    rcases y with ⟨j, k⟩ | w
    · have hj := rowNum_lt j
      have hk := k.isLt
      have hiff : ((3 * rowNum j + k.val < 3 * (m + m * m) ∧ (3 * rowNum j + k.val) / 3 = v.val) ∨
          3 * rowNum j + k.val = 3 * (m + m * m) + v.val) ↔ j = .inl v := by
        rw [← rowNum_injective.eq_iff, show rowNum (.inl v) = v.val from rfl]
        omega
      simp only [coordNum, row_private]
      exact if_congr hiff rfl rfl
    · have hw := w.isLt
      simp only [coordNum, row_shared, touches]
      refine if_congr ?_ rfl rfl
      simp only [decide_eq_true_eq, Fin.ext_iff]
      omega
  · have hadj : adjBool G (Sym2.inf s) (Sym2.sup s) = true := by
      rw [adjBool_eq_true]
      have h := hi
      simp only [Active] at h
      rwa [sym2_eq_mk_inf_sup s, SimpleGraph.mem_edgeSet] at h
    have hlt : Sym2.inf s < Sym2.sup s := by
      refine lt_of_le_of_ne (Sym2.inf_le_sup s) fun h => ?_
      rw [adjBool_eq_true, h] at hadj
      exact G.irrefl hadj
    rw [show rowNum (.inr s) = m + m * (Sym2.inf s).val + (Sym2.sup s).val from rfl,
      gcUniform_entry_pair, cast_ite_one_zero]
    have hs := pair_lt_sq (Sym2.inf s).isLt (Sym2.sup s).isLt
    rcases y with ⟨j, k⟩ | w
    · have hj := rowNum_lt j
      have hk := k.isLt
      simp only [coordNum, row_private]
      refine if_congr ?_ rfl rfl
      rw [← rowNum_injective.eq_iff,
        show rowNum (.inr s) = m + m * (Sym2.inf s).val + (Sym2.sup s).val from rfl]
      simp only [hlt, hadj, true_and]
      omega
    · have hw := w.isLt
      simp only [coordNum, row_shared, touches, decide_eq_true_eq]
      refine if_congr ?_ rfl rfl
      rw [mem_iff_inf_or_sup, Fin.ext_iff, Fin.ext_iff]
      simp only [hlt, hadj, true_and]
      omega

/-- Off the numbered coordinates, the uniform rows of the generators vanish. -/
theorem gcUniform_entry_eq_zero (G : SimpleGraph (Fin m)) (i : RowIndex m) (c : ℕ)
    (hc : ∀ y : Coord m, coordNum y ≠ c) :
    gcUniform.entry m (adjBool G) ![rowNum i, c] = 0 := by
  have hc3 := Nat.mod_lt c (show 0 < 3 by decide)
  have hdiv := Nat.div_add_mod c 3
  rcases i with v | s
  · rw [show rowNum (.inl v) = v.val from rfl, gcUniform_entry_vertex m _ _ _ v.isLt]
    refine ite_eq_right_iff.2 fun h => absurd h ?_
    rintro (⟨-, h⟩ | h)
    · exact hc (.inl (.inl v, ⟨c % 3, hc3⟩)) (by simp only [coordNum, rowNum]; omega)
    · exact hc (.inr v) (by simp only [coordNum]; omega)
  · rw [show rowNum (.inr s) = m + m * (Sym2.inf s).val + (Sym2.sup s).val from rfl,
      gcUniform_entry_pair]
    refine ite_eq_right_iff.2 fun h => absurd h ?_
    rintro ⟨-, -, (⟨-, h⟩ | h | h)⟩
    · exact hc (.inl (.inr s, ⟨c % 3, hc3⟩)) (by simp only [coordNum, rowNum]; omega)
    · exact hc (.inr (Sym2.inf s)) (by simp only [coordNum]; omega)
    · exact hc (.inr (Sym2.sup s)) (by simp only [coordNum]; omega)

/-- The uniform row of a generator used by `G` is the padded generator. -/
theorem gcUniform_rows_rowNum (F : Type*) [Field F] (G : SimpleGraph (Fin m))
    (i : RowIndex m) (hi : Active G i) :
    gcUniform.rows F m (adjBool G) ⟨rowNum i, rowNum_lt i⟩ = padCode (coordEmb m) (row i) := by
  funext c
  by_cases hc : ∃ y, coordEmb m y = c
  · obtain ⟨y, rfl⟩ := hc
    rw [padCode_apply_image]
    exact gcUniform_entry_coordNum F G i hi y
  · rw [padCode_apply_of_notMem_range _ _ fun y hy => hc ⟨y, hy⟩]
    show ((gcUniform.entry m (adjBool G) ![rowNum i, c.val] : ℕ) : F) = 0
    rw [gcUniform_entry_eq_zero G i c.val fun y hy => hc ⟨y, Fin.ext hy⟩, Nat.cast_zero]

/-- Every uniform row is zero or the uniform row of a generator used by `G`. -/
theorem gcUniform_rows_eq_zero_or (F : Type*) [Field F] (G : SimpleGraph (Fin m))
    (r : Fin (gcUniform.sideAt m 0)) :
    gcUniform.rows F m (adjBool G) r = 0 ∨ ∃ i, Active G i ∧ rowNum i = r.val := by
  have hr : r.val < m + m * m := r.isLt
  by_cases hv : r.val < m
  · exact Or.inr ⟨.inl ⟨r.val, hv⟩, trivial, rfl⟩
  · have hm : 0 < m := by
      rcases Nat.eq_zero_or_pos m with h | h
      · subst h; simp at hr
      · exact h
    set a : Fin m := ⟨(r.val - m) / m, Nat.div_lt_of_lt_mul (by
      rw [Nat.mul_comm]; exact Nat.sub_lt_left_of_lt_add (by omega) hr)⟩
    set b : Fin m := ⟨(r.val - m) % m, Nat.mod_lt _ hm⟩
    have hrab : r.val = m + m * a.val + b.val := by
      have := Nat.div_add_mod (r.val - m) m
      simp only [a, b]; omega
    by_cases hab : a < b ∧ adjBool G a b = true
    · refine Or.inr ⟨.inr s(a, b), ?_, ?_⟩
      · show s(a, b) ∈ G.edgeSet
        rw [SimpleGraph.mem_edgeSet, ← adjBool_eq_true]; exact hab.2
      · rw [hrab]
        simp [rowNum, hab.1.le]
    · refine Or.inl (funext fun c => ?_)
      show ((gcUniform.entry m (adjBool G) ![r.val, c.val] : ℕ) : F) = 0
      rw [hrab, gcUniform_entry_pair, ite_eq_right_iff.2 fun h => absurd ⟨h.1, h.2.1⟩ hab, Nat.cast_zero]

/-- **The uniform rows span the padded graph code.** -/
theorem spanRows_gcUniform (F : Type*) [Field F] (G : SimpleGraph (Fin m)) :
    spanRows (gcUniform.rows F m (adjBool G)) = (code F G).map (padCode (coordEmb m)) := by
  rw [code, Submodule.map_span, spanRows]
  apply le_antisymm
  · refine Submodule.span_le.2 ?_
    rintro _ ⟨r, rfl⟩
    rcases gcUniform_rows_eq_zero_or F G r with h | ⟨i, hi, hri⟩
    · rw [h]; exact zero_mem _
    · have hr : r = ⟨rowNum i, rowNum_lt i⟩ := Fin.ext hri.symm
      rw [hr, gcUniform_rows_rowNum F G i hi]
      exact Submodule.subset_span ⟨row i, ⟨i, hi, rfl⟩, rfl⟩
  · refine Submodule.span_le.2 ?_
    rintro _ ⟨_, ⟨i, hi, rfl⟩, rfl⟩
    exact Submodule.subset_span ⟨⟨rowNum i, rowNum_lt i⟩, gcUniform_rows_rowNum F G i hi⟩

/-- **GI ≤ linear permutation code equivalence over every field**, by the
uniform projection `gcUniform`: `m + m²` generator rows of length
`3 (m + m²) + m`, spanning the graph code padded with zero coordinates. -/
theorem graphCode_reducesToLinearCE (F : Type*) [Field F] : GIReducesToLinearCE F :=
  ⟨gcUniform, fun _ G₁ G₂ => by
    rw [spanRows_gcUniform, spanRows_gcUniform, arePermEquivalentLinear_padCode_iff]
    exact code_iff G₁ G₂⟩

/-- **GI ≤ monomial code equivalence over every field**, by the same uniform
projection. Monomial equivalence is the code equivalence problem of LESS. -/
theorem graphCode_reducesToMonomialCE (F : Type*) [Field F] : GIReducesToMonomialCE F :=
  ⟨gcUniform, fun _ G₁ G₂ => by
    rw [spanRows_gcUniform, spanRows_gcUniform, areMonomialEquivalentLinear_padCode_iff]
    exact code_iff_monomial G₁ G₂⟩

end GraphCode
end Assay
