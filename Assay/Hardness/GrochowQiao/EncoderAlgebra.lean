/-
  Assay - machine-checked cryptographic reference specifications
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/hatter6822/Orbcrypt/blob/main/LICENSE
-/

module

public import Assay.Hardness.TensorIsotopy
public import Assay.Hardness.SquareZeroSplitting
public import Assay.Hardness.GrochowQiao.PathOnlyAlgebra

@[expose] public section

/-!
# The Grochow–Qiao encoder is a structure tensor

`grochowQiaoEncode m adj` is the structure tensor of the algebra
`ℚ[Q]/J² × ℚ^p`, where `ℚ[Q]/J²` is the radical-square-zero path algebra of
the quiver of `adj` and `p` is the number of padding slots
(`structureTensor_encoderBasis`). That algebra carries a
`SquareZeroSplitting` whose link relation is the adjacency relation of `adj`
on vertices and is empty on the padding factors.

Combining this with `nonempty_algEquiv_of_areTensorIsomorphic` (a tensor
isomorphism of structure tensors gives an algebra isomorphism) and
`SquareZeroSplitting.exists_equiv_linked_iff` (an algebra isomorphism
preserves the link relation) proves the reverse direction of the
Grochow–Qiao reduction, `grochowQiaoEncode_reverse`.

Isolated vertices and padding factors are indistinguishable to the link
relation; the graph isomorphism is read off the non-isolated vertices and
extended arbitrarily (`exists_perm_of_linked_equiv`).

## Main results

* `GrochowQiao.encoderAlgebra`, `GrochowQiao.encoderBasis`,
  `GrochowQiao.structureTensor_encoderBasis`.
* `GrochowQiao.encoderSplitting` and its link relation
  (`encoderSplitting_linked_inl_iff`, `not_encoderSplitting_linked_inr_left`,
  `not_encoderSplitting_linked_inr_right`).
* `GrochowQiao.grochowQiaoEncode_reverse`.
-/

namespace Assay
namespace GrochowQiao

open Assay Module

/-! ### The algebra and its basis -/

/-- Padding slots: arrow slots whose arrow is absent from `adj`. -/
abbrev PaddingSlot (m : ℕ) (adj : Fin m → Fin m → Bool) : Type :=
  {i : Fin (dimGQ m) // ¬ isPathAlgebraSlot m adj i = true}

/-- The algebra whose structure tensor is `grochowQiaoEncode m adj`: the
path-only (radical-square-zero) path algebra times one copy of `ℚ` per
padding slot. -/
abbrev encoderAlgebra (m : ℕ) (adj : Fin m → Fin m → Bool) : Type :=
  ↥(pathOnlyAlgebraSubalgebra m adj) × (PaddingSlot m adj → ℚ)

/-- The basis of the padding factor: `2` times the standard basis, so that
each basis vector `b` satisfies `b * b = 2 • b`, matching the encoder's
padding diagonal value `2`. -/
noncomputable def paddingBasis (m : ℕ) (adj : Fin m → Fin m → Bool) :
    Basis (PaddingSlot m adj) ℚ (PaddingSlot m adj → ℚ) :=
  (Pi.basisFun ℚ (PaddingSlot m adj)).unitsSMul fun _ => Units.mk0 (2 : ℚ) two_ne_zero

/-- Slots split into path-algebra slots (enumerated as in
`pathOnlyAlgebraBasis`) and padding slots. -/
noncomputable def slotSumEquiv (m : ℕ) (adj : Fin m → Fin m → Bool) :
    Fin (pathSlotIndices m adj).card ⊕ PaddingSlot m adj ≃ Fin (dimGQ m) :=
  (Equiv.sumCongr
      ((pathSlotIndices m adj).equivFin.symm.trans
        (Equiv.subtypeEquivRight fun i => by simp [pathSlotIndices]))
      (Equiv.refl _)).trans
    (Equiv.sumCompl fun i => isPathAlgebraSlot m adj i = true)

/-- A path-only basis index goes to its path-algebra slot. -/
@[simp] theorem slotSumEquiv_inl (m : ℕ) (adj : Fin m → Fin m → Bool)
    (a : Fin (pathSlotIndices m adj).card) :
    slotSumEquiv m adj (.inl a) = ((pathSlotIndices m adj).equivFin.symm a).val := rfl

/-- A padding index goes to its own slot. -/
@[simp] theorem slotSumEquiv_inr (m : ℕ) (adj : Fin m → Fin m → Bool)
    (p : PaddingSlot m adj) :
    slotSumEquiv m adj (.inr p) = p.val := rfl

/-- The basis of `encoderAlgebra m adj` indexed by the encoder's slots. -/
noncomputable def encoderBasis (m : ℕ) (adj : Fin m → Fin m → Bool) :
    Basis (Fin (dimGQ m)) ℚ (encoderAlgebra m adj) :=
  ((pathOnlyAlgebraBasis m adj).prod (paddingBasis m adj)).reindex (slotSumEquiv m adj)

/-- Off the all-path-slot block, the encoder is the padding pattern. -/
theorem grochowQiaoEncode_of_not_all_path (m : ℕ) (adj : Fin m → Fin m → Bool)
    {i j k : Fin (dimGQ m)}
    (h : ¬ (isPathAlgebraSlot m adj i = true ∧ isPathAlgebraSlot m adj j = true ∧
      isPathAlgebraSlot m adj k = true)) :
    grochowQiaoEncode m adj i j k = if i = j ∧ j = k then 2 else 0 := by
  unfold grochowQiaoEncode
  rw [ite_eq_right h]
  rfl

/-- The path-algebra slot of a path-only basis index is a path-algebra slot. -/
theorem isPathAlgebraSlot_equivFin_symm (m : ℕ) (adj : Fin m → Fin m → Bool)
    (a : Fin (pathSlotIndices m adj).card) :
    isPathAlgebraSlot m adj ((pathSlotIndices m adj).equivFin.symm a).val = true := by
  exact (Finset.mem_filter.mp ((pathSlotIndices m adj).equivFin.symm a).property).2

/-- The padding basis vectors square to twice themselves and are pairwise
orthogonal: coordinates of their products. -/
theorem paddingBasis_repr_mul (m : ℕ) (adj : Fin m → Fin m → Bool)
    (p q r : PaddingSlot m adj) :
    (paddingBasis m adj).repr (paddingBasis m adj p * paddingBasis m adj q) r =
      if p = q ∧ q = r then 2 else 0 := by
  simp only [paddingBasis, Basis.repr_unitsSMul, Basis.unitsSMul_apply, Pi.basisFun_apply,
    Pi.basisFun_repr, Units.smul_def, Units.val_mk0, Units.val_inv_eq_inv_val]
  by_cases hpq : p = q
  · subst hpq
    by_cases hqr : p = r
    · subst hqr
      simp
    · simp [Ne.symm hqr, hqr]
  · simp only [hpq, false_and, ↓reduceIte]
    simp
    by_contra h
    push Not at h
    exact hpq (h.1.symm.trans h.2)

/-- **The encoder is a structure tensor.** -/
theorem structureTensor_encoderBasis (m : ℕ) (adj : Fin m → Fin m → Bool) :
    Manin.structureTensor (encoderBasis m adj) = grochowQiaoEncode m adj := by
  funext i j k
  obtain ⟨s, rfl⟩ := (slotSumEquiv m adj).surjective i
  obtain ⟨t, rfl⟩ := (slotSumEquiv m adj).surjective j
  obtain ⟨u, rfl⟩ := (slotSumEquiv m adj).surjective k
  simp only [Manin.structureTensor_apply, encoderBasis, Basis.reindex_apply,
    Basis.repr_reindex_apply, Equiv.symm_apply_apply]
  have hpath := isPathAlgebraSlot_equivFin_symm m adj
  rcases s with a | p <;> rcases t with b | q <;> rcases u with c | r <;>
    simp only [Basis.prod_repr_inl, Basis.prod_repr_inr, Prod.fst_mul, Prod.snd_mul,
      Basis.prod_apply_inl_fst, Basis.prod_apply_inl_snd, Basis.prod_apply_inr_fst,
      Basis.prod_apply_inr_snd, mul_zero, zero_mul, map_zero, Finsupp.coe_zero,
      Pi.zero_apply, slotSumEquiv_inl, slotSumEquiv_inr]
  · exact congrFun (congrFun (congrFun
      (pathOnlyAlgebraBasis_structureTensor_eq_pathOnlyStructureTensor m adj) a) b) c
  · rw [grochowQiaoEncode_of_not_all_path m adj (fun h => r.2 h.2.2), ite_eq_right]
    rintro ⟨-, h⟩
    exact r.2 (h ▸ hpath b)
  · rw [grochowQiaoEncode_of_not_all_path m adj (fun h => q.2 h.2.1), ite_eq_right]
    rintro ⟨h, -⟩
    exact q.2 (h ▸ hpath a)
  · rw [grochowQiaoEncode_of_not_all_path m adj (fun h => q.2 h.2.1), ite_eq_right]
    rintro ⟨h, -⟩
    exact q.2 (h ▸ hpath a)
  · rw [grochowQiaoEncode_of_not_all_path m adj (fun h => p.2 h.1), ite_eq_right]
    rintro ⟨h, -⟩
    exact p.2 (h ▸ hpath b)
  · rw [grochowQiaoEncode_of_not_all_path m adj (fun h => p.2 h.1), ite_eq_right]
    rintro ⟨h, -⟩
    exact p.2 (h ▸ hpath b)
  · rw [grochowQiaoEncode_of_not_all_path m adj (fun h => p.2 h.1), ite_eq_right]
    rintro ⟨-, h⟩
    exact q.2 (h ▸ hpath c)
  · rw [paddingBasis_repr_mul, grochowQiaoEncode_of_not_all_path m adj (fun h => p.2 h.1)]
    simp only [Subtype.ext_iff]

/-! ### The square-zero splitting -/

/-- Multiplication in the path-only algebra is the path-algebra product. -/
theorem pathOnly_val_mul (m : ℕ) (adj : Fin m → Fin m → Bool)
    (x y : ↥(pathOnlyAlgebraSubalgebra m adj)) :
    (x * y).val = pathAlgebraMul m x.val y.val := rfl

/-- The arrow part of the path-only algebra: the elements whose vertex
coefficients vanish. -/
noncomputable def pathOnlyRadical (m : ℕ) (adj : Fin m → Fin m → Bool) :
    Submodule ℚ ↥(pathOnlyAlgebraSubalgebra m adj) where
  carrier := {x | ∀ v, x.val (.id v) = 0}
  add_mem' := by
    intro x y hx hy v
    show x.val (.id v) + y.val (.id v) = 0
    rw [hx v, hy v, add_zero]
  zero_mem' := fun _ => rfl
  smul_mem' := by
    intro c x hx v
    show c * x.val (.id v) = 0
    rw [hx v, mul_zero]

/-- Membership in the arrow part: all vertex coefficients vanish. -/
theorem mem_pathOnlyRadical_iff (m : ℕ) (adj : Fin m → Fin m → Bool)
    (x : ↥(pathOnlyAlgebraSubalgebra m adj)) :
    x ∈ pathOnlyRadical m adj ↔ ∀ v, x.val (.id v) = 0 := Iff.rfl

/-- The arrow part is a left ideal. -/
theorem pathOnlyRadical_mul_mem_left (m : ℕ) (adj : Fin m → Fin m → Bool)
    (a x : ↥(pathOnlyAlgebraSubalgebra m adj)) (hx : x ∈ pathOnlyRadical m adj) :
    a * x ∈ pathOnlyRadical m adj := by
  intro v
  rw [pathOnly_val_mul, pathAlgebraMul_apply_id, hx v, mul_zero]

/-- The arrow part is a right ideal. -/
theorem pathOnlyRadical_mul_mem_right (m : ℕ) (adj : Fin m → Fin m → Bool)
    (a x : ↥(pathOnlyAlgebraSubalgebra m adj)) (hx : x ∈ pathOnlyRadical m adj) :
    x * a ∈ pathOnlyRadical m adj := by
  intro v
  rw [pathOnly_val_mul, pathAlgebraMul_apply_id, hx v, zero_mul]

/-- The arrow part squares to zero (`J² = 0`). -/
theorem pathOnlyRadical_mul_eq_zero (m : ℕ) (adj : Fin m → Fin m → Bool)
    (x y : ↥(pathOnlyAlgebraSubalgebra m adj)) (hx : x ∈ pathOnlyRadical m adj)
    (hy : y ∈ pathOnlyRadical m adj) : x * y = 0 := by
  apply Subtype.ext
  funext c
  show pathAlgebraMul m x.val y.val c = 0
  cases c with
  | id v => rw [pathAlgebraMul_apply_id, hx v, zero_mul]
  | edge u v => rw [pathAlgebraMul_apply_edge, hx u, hy v, zero_mul, mul_zero, add_zero]

/-- Vertex coefficients of a combination of vertex idempotents. -/
theorem sum_smul_vertexIdempotentSubalgebra_apply_id (m : ℕ) (adj : Fin m → Fin m → Bool)
    (c : Fin m → ℚ) (w : Fin m) :
    (∑ v, c v • vertexIdempotentSubalgebra m adj v).val (.id w) = c w := by
  rw [AddSubmonoidClass.coe_finsetSum]
  refine (Finset.sum_apply (QuiverArrow.id w) Finset.univ
    (fun v => c v • vertexIdempotent m v)).trans ?_
  have hterm : ∀ v, (c v • vertexIdempotent m v) (.id w) = if v = w then c v else 0 := by
    intro v
    show c v * vertexIdempotent m v (.id w) = _
    rw [vertexIdempotent_apply_id]
    split_ifs <;> simp
  simp only [hterm, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

/-- The idempotents of the splitting: vertex idempotents of the path-only
factor and the unit vectors of the padding factor. -/
noncomputable def encoderIdempotent (m : ℕ) (adj : Fin m → Fin m → Bool) :
    Fin m ⊕ PaddingSlot m adj → encoderAlgebra m adj
  | .inl v => (vertexIdempotentSubalgebra m adj v, 0)
  | .inr p => (0, Pi.single p 1)

/-- The idempotents are pairwise orthogonal. -/
theorem encoderIdempotent_mul (m : ℕ) (adj : Fin m → Fin m → Bool)
    (i j : Fin m ⊕ PaddingSlot m adj) :
    encoderIdempotent m adj i * encoderIdempotent m adj j =
      if i = j then encoderIdempotent m adj i else 0 := by
  have hcoi := vertexIdempotentSubalgebra_completeOrthogonalIdempotents m adj
  rcases i with v | p <;> rcases j with w | q
  · by_cases h : v = w
    · subst h
      simp [encoderIdempotent, (hcoi.idem v).eq]
    · simp [encoderIdempotent, hcoi.ortho h, h]
  · simp [encoderIdempotent]
  · simp [encoderIdempotent]
  · by_cases h : p = q
    · subst h
      simp only [encoderIdempotent, ↓reduceIte, Prod.mk_mul_mk, mul_zero, Prod.mk.injEq,
        true_and]
      funext r
      by_cases hr : r = p <;> simp [hr]
    · simp only [encoderIdempotent, Prod.mk_mul_mk, mul_zero, Sum.inr.injEq, h, ↓reduceIte,
        Prod.mk_eq_zero, true_and]
      funext r
      by_cases hr : r = p <;> simp [Pi.single_apply, hr, h]

/-- The idempotents sum to `1`. -/
theorem sum_encoderIdempotent (m : ℕ) (adj : Fin m → Fin m → Bool) :
    ∑ i, encoderIdempotent m adj i = 1 := by
  have hcoi := vertexIdempotentSubalgebra_completeOrthogonalIdempotents m adj
  rw [Fintype.sum_sum_type]
  simp only [encoderIdempotent]
  ext1
  · simp [Prod.fst_sum, hcoi.complete]
  · simp only [Prod.snd_add, Prod.snd_sum, Finset.sum_const_zero, zero_add, Prod.snd_one]
    exact Finset.univ_sum_single (fun _ => (1 : ℚ))

/-- Every element is a combination of the idempotents modulo the arrow
part. -/
theorem encoderIdempotent_exists_coeff (m : ℕ) (adj : Fin m → Fin m → Bool)
    (a : encoderAlgebra m adj) :
    ∃ c : Fin m ⊕ PaddingSlot m adj → ℚ,
      a - ∑ i, c i • encoderIdempotent m adj i ∈ (pathOnlyRadical m adj).prod ⊥ := by
  refine ⟨Sum.elim (fun v => a.1.val (.id v)) a.2, ?_⟩
  rw [Fintype.sum_sum_type, Submodule.mem_prod, Submodule.mem_bot]
  simp only [encoderIdempotent, Sum.elim_inl, Sum.elim_inr]
  constructor
  · intro w
    simp only [Prod.fst_sub, Prod.fst_add, Prod.fst_sum, Prod.smul_fst, smul_zero,
      Finset.sum_const_zero, add_zero]
    show a.1.val (.id w) -
      (∑ v, a.1.val (.id v) • vertexIdempotentSubalgebra m adj v).val (.id w) = 0
    rw [sum_smul_vertexIdempotentSubalgebra_apply_id, sub_self]
  · simp only [Prod.snd_sub, Prod.snd_add, Prod.snd_sum, Prod.smul_snd, smul_zero,
      Finset.sum_const_zero, zero_add]
    funext p
    simp [Finset.sum_apply, Pi.single_apply]

/-- The splitting of `encoderAlgebra m adj` by the vertex and padding
idempotents over the arrow part. -/
noncomputable def encoderSplitting (m : ℕ) (adj : Fin m → Fin m → Bool) :
    SquareZeroSplitting ℚ (encoderAlgebra m adj) (Fin m ⊕ PaddingSlot m adj) where
  e := encoderIdempotent m adj
  J := (pathOnlyRadical m adj).prod ⊥
  mul_e := encoderIdempotent_mul m adj
  sum_e := sum_encoderIdempotent m adj
  e_ne_zero := by
    rintro (v | p) h
    · exact vertexIdempotentSubalgebra_ne_zero m adj v (congrArg Prod.fst h)
    · have := congrFun (congrArg Prod.snd h) p
      simp [encoderIdempotent] at this
  mul_mem_left := by
    intro a x hx
    rw [Submodule.mem_prod, Submodule.mem_bot] at hx ⊢
    exact ⟨pathOnlyRadical_mul_mem_left m adj _ _ hx.1, by rw [Prod.snd_mul, hx.2, mul_zero]⟩
  mul_mem_right := by
    intro a x hx
    rw [Submodule.mem_prod, Submodule.mem_bot] at hx ⊢
    exact ⟨pathOnlyRadical_mul_mem_right m adj _ _ hx.1, by rw [Prod.snd_mul, hx.2, zero_mul]⟩
  mul_eq_zero := by
    intro x y hx hy
    rw [Submodule.mem_prod, Submodule.mem_bot] at hx hy
    ext1
    · exact pathOnlyRadical_mul_eq_zero m adj _ _ hx.1 hy.1
    · rw [Prod.snd_mul, hx.2, zero_mul]
      rfl
  exists_coeff := encoderIdempotent_exists_coeff m adj

/-- The ideal of `encoderSplitting` is the arrow part of the path-only factor
times zero. -/
theorem mem_encoderSplitting_J (m : ℕ) (adj : Fin m → Fin m → Bool) (x : encoderAlgebra m adj) :
    x ∈ (encoderSplitting m adj).J ↔ x.1 ∈ pathOnlyRadical m adj ∧ x.2 = 0 := by
  show x ∈ (pathOnlyRadical m adj).prod ⊥ ↔ _
  rw [Submodule.mem_prod, Submodule.mem_bot]

/-- On vertices, the link relation is the adjacency relation. -/
theorem encoderSplitting_linked_inl_iff (m : ℕ) (adj : Fin m → Fin m → Bool) (u v : Fin m) :
    (encoderSplitting m adj).Linked (.inl u) (.inl v) ↔ adj u v = true := by
  constructor
  · rintro ⟨x, hx, hx0, hxe⟩
    obtain ⟨hx1, hx2⟩ := (mem_encoderSplitting_J m adj x).mp hx
    have hfst : vertexIdempotentSubalgebra m adj u * x.1 * vertexIdempotentSubalgebra m adj v =
        x.1 := congrArg Prod.fst hxe
    obtain ⟨a, ha⟩ : ∃ a, x.1.val a ≠ 0 := by
      by_contra hall
      push Not at hall
      exact hx0 (Prod.ext (Subtype.ext (funext hall)) hx2)
    cases a with
    | id w => exact absurd (hx1 w) ha
    | edge a b =>
      have hval := congrArg (fun y => y.val (.edge a b)) hfst
      simp only [pathOnly_val_mul, vertexIdempotentSubalgebra_val] at hval
      rw [mul_vertexIdempotent_apply_edge, vertexIdempotent_mul_apply_edge] at hval
      by_cases hvb : v = b
      · by_cases hua : u = a
        · subst hua hvb
          by_contra hadj
          have hnot : QuiverArrow.edge u v ∉ presentArrows m adj :=
            fun h => hadj ((mem_presentArrows_iff m adj u v).mp h)
          exact ha ((mem_pathOnlyAlgebraSubalgebra_iff m adj _).mp x.1.property _ hnot)
        · rw [ite_eq_left hvb, ite_eq_right hua] at hval
          exact absurd hval.symm ha
      · rw [ite_eq_right hvb] at hval
        exact absurd hval.symm ha
  · intro h
    refine ⟨(arrowElementSubalgebra m adj u v h, 0), ?_, ?_, ?_⟩
    · refine (mem_encoderSplitting_J m adj _).mpr ⟨fun w => ?_, rfl⟩
      simp [arrowElement_apply_id]
    · exact fun h0 => arrowElementSubalgebra_ne_zero m adj u v h (congrArg Prod.fst h0)
    · refine Prod.ext (Subtype.ext ?_) ?_
      · show pathAlgebraMul m (pathAlgebraMul m (vertexIdempotent m u) (arrowElement m u v))
          (vertexIdempotent m v) = arrowElement m u v
        rw [vertexIdempotent_mul_arrowElement, ite_eq_left rfl, arrowElement_mul_vertexIdempotent,
          ite_eq_left rfl]
      · show (0 : PaddingSlot m adj → ℚ) * 0 * 0 = 0
        simp

/-- Padding idempotents are linked to nothing on the left. -/
theorem not_encoderSplitting_linked_inr_left (m : ℕ) (adj : Fin m → Fin m → Bool)
    (p : PaddingSlot m adj) (j : Fin m ⊕ PaddingSlot m adj) :
    ¬ (encoderSplitting m adj).Linked (.inr p) j := by
  rintro ⟨x, hx, hx0, hxe⟩
  obtain ⟨-, hx2⟩ := (mem_encoderSplitting_J m adj x).mp hx
  have hzero : encoderIdempotent m adj (.inr p) * x = 0 := by
    ext1
    · show (0 : ↥(pathOnlyAlgebraSubalgebra m adj)) * x.1 = 0
      rw [zero_mul]
    · show Pi.single p 1 * x.2 = 0
      rw [hx2, mul_zero]
  apply hx0
  rw [← hxe]
  show encoderIdempotent m adj (.inr p) * x * encoderIdempotent m adj j = 0
  rw [hzero, zero_mul]

/-- Padding idempotents are linked to nothing on the right. -/
theorem not_encoderSplitting_linked_inr_right (m : ℕ) (adj : Fin m → Fin m → Bool)
    (i : Fin m ⊕ PaddingSlot m adj) (p : PaddingSlot m adj) :
    ¬ (encoderSplitting m adj).Linked i (.inr p) := by
  rintro ⟨x, hx, hx0, hxe⟩
  obtain ⟨-, hx2⟩ := (mem_encoderSplitting_J m adj x).mp hx
  have hzero : x * encoderIdempotent m adj (.inr p) = 0 := by
    ext1
    · show x.1 * (0 : ↥(pathOnlyAlgebraSubalgebra m adj)) = 0
      rw [mul_zero]
    · show x.2 * Pi.single p 1 = 0
      rw [hx2, zero_mul]
  apply hx0
  rw [← hxe]
  show encoderIdempotent m adj i * x * encoderIdempotent m adj (.inr p) = 0
  rw [mul_assoc, hzero, mul_zero]

/-! ### Reading off the graph isomorphism -/

section LinkedSupport

variable {m : ℕ} {adj : Fin m → Fin m → Bool} {P : Type*} {L : Fin m ⊕ P → Fin m ⊕ P → Prop}

/-- The points of `Fin m ⊕ P` that take part in `L`. -/
def LinkedSupport (L : Fin m ⊕ P → Fin m ⊕ P → Prop) (x : Fin m ⊕ P) : Prop :=
  ∃ y, L x y ∨ L y x

/-- The non-isolated vertices of `adj`. -/
def NonIsolated (adj : Fin m → Fin m → Bool) (u : Fin m) : Prop :=
  ∃ v, adj u v = true ∨ adj v u = true

/-- A vertex is in the support of `L` exactly when it is non-isolated. -/
theorem linkedSupport_inl_iff (h : ∀ u v, L (.inl u) (.inl v) ↔ adj u v = true)
    (hl : ∀ p j, ¬ L (.inr p) j) (hr : ∀ i p, ¬ L i (.inr p)) (u : Fin m) :
    LinkedSupport L (.inl u) ↔ NonIsolated adj u := by
  constructor
  · rintro ⟨y, hy | hy⟩ <;> rcases y with v | p
    · exact ⟨v, Or.inl ((h u v).mp hy)⟩
    · exact absurd hy (hr _ p)
    · exact ⟨v, Or.inr ((h v u).mp hy)⟩
    · exact absurd hy (hl p _)
  · rintro ⟨v, hv | hv⟩
    · exact ⟨.inl v, Or.inl ((h u v).mpr hv)⟩
    · exact ⟨.inl v, Or.inr ((h v u).mpr hv)⟩

/-- Extra points are never in the support of `L`. -/
theorem not_linkedSupport_inr (hl : ∀ p j, ¬ L (.inr p) j) (hr : ∀ i p, ¬ L i (.inr p))
    (p : P) : ¬ LinkedSupport L (.inr p) := by
  rintro ⟨y, hy | hy⟩
  · exact hl p y hy
  · exact hr y p hy

/-- Non-isolated vertices correspond to the support of `L`. -/
noncomputable def nonIsolatedEquivLinkedSupport
    (h : ∀ u v, L (.inl u) (.inl v) ↔ adj u v = true)
    (hl : ∀ p j, ¬ L (.inr p) j) (hr : ∀ i p, ¬ L i (.inr p)) :
    {u // NonIsolated adj u} ≃ {x // LinkedSupport L x} :=
  Equiv.ofBijective (fun u => ⟨.inl u.1, (linkedSupport_inl_iff h hl hr u.1).mpr u.2⟩) <| by
    constructor
    · intro u v huv
      exact Subtype.ext (Sum.inl_injective (congrArg Subtype.val huv))
    · rintro ⟨x | p, hx⟩
      · exact ⟨⟨x, (linkedSupport_inl_iff h hl hr x).mp hx⟩, rfl⟩
      · exact absurd hx (not_linkedSupport_inr hl hr p)

/-- `nonIsolatedEquivLinkedSupport` sends a vertex `u` to `Sum.inl u`. -/
theorem nonIsolatedEquivLinkedSupport_apply_val
    (h : ∀ u v, L (.inl u) (.inl v) ↔ adj u v = true)
    (hl : ∀ p j, ¬ L (.inr p) j) (hr : ∀ i p, ¬ L i (.inr p)) (u : {u // NonIsolated adj u}) :
    (nonIsolatedEquivLinkedSupport h hl hr u).val = .inl u.val := rfl

end LinkedSupport

/-- A bijection of `Fin m ⊕ P₁` with `Fin m ⊕ P₂` that preserves relations
restricting to `adj₁` and `adj₂` on vertices, and empty on the extra
points, yields a graph isomorphism. The vertex permutation is read off the
non-isolated vertices and extended arbitrarily to the isolated ones. -/
theorem exists_perm_of_linked_equiv {m : ℕ} {adj₁ adj₂ : Fin m → Fin m → Bool}
    {P₁ P₂ : Type*} {L₁ : Fin m ⊕ P₁ → Fin m ⊕ P₁ → Prop} {L₂ : Fin m ⊕ P₂ → Fin m ⊕ P₂ → Prop}
    (h₁ : ∀ u v, L₁ (.inl u) (.inl v) ↔ adj₁ u v = true)
    (h₁l : ∀ p j, ¬ L₁ (.inr p) j) (h₁r : ∀ i p, ¬ L₁ i (.inr p))
    (h₂ : ∀ u v, L₂ (.inl u) (.inl v) ↔ adj₂ u v = true)
    (h₂l : ∀ p j, ¬ L₂ (.inr p) j) (h₂r : ∀ i p, ¬ L₂ i (.inr p))
    (τ : Fin m ⊕ P₁ ≃ Fin m ⊕ P₂) (hτ : ∀ i j, L₁ i j ↔ L₂ (τ i) (τ j)) :
    ∃ σ : Equiv.Perm (Fin m), ∀ u v, adj₁ u v = adj₂ (σ u) (σ v) := by
  classical
  have hM : ∀ x, LinkedSupport L₁ x ↔ LinkedSupport L₂ (τ x) := by
    intro x
    constructor
    · rintro ⟨y, hy⟩
      exact ⟨τ y, by rwa [← hτ, ← hτ]⟩
    · rintro ⟨y, hy⟩
      refine ⟨τ.symm y, ?_⟩
      rw [hτ, hτ, τ.apply_symm_apply]
      exact hy
  let e₁ := nonIsolatedEquivLinkedSupport h₁ h₁l h₁r
  let e₂ := nonIsolatedEquivLinkedSupport h₂ h₂l h₂r
  let σ₀ : {u // NonIsolated adj₁ u} ≃ {u // NonIsolated adj₂ u} :=
    e₁.trans ((τ.subtypeEquiv hM).trans e₂.symm)
  have hτσ₀ : ∀ u, τ (.inl u.val) = .inl (σ₀ u).val := by
    intro u
    have : e₂ (σ₀ u) = τ.subtypeEquiv hM (e₁ u) := by simp [σ₀]
    exact (congrArg Subtype.val this).symm
  let σ : Equiv.Perm (Fin m) := σ₀.extendSubtype
  have hσ : ∀ u (hu : NonIsolated adj₁ u), σ u = (σ₀ ⟨u, hu⟩).val := fun u hu =>
    Equiv.extendSubtype_apply_of_mem σ₀ u hu
  have hσn : ∀ u, ¬ NonIsolated adj₁ u → ¬ NonIsolated adj₂ (σ u) := fun u hu =>
    Equiv.extendSubtype_not_mem σ₀ u hu
  refine ⟨σ, fun u v => ?_⟩
  by_cases hu : NonIsolated adj₁ u
  · by_cases hv : NonIsolated adj₁ v
    · rw [Bool.eq_iff_iff, ← h₁, hτ, hτσ₀ ⟨u, hu⟩, hτσ₀ ⟨v, hv⟩, h₂, ← hσ u hu, ← hσ v hv]
    · have h1 : adj₁ u v = false := by
        by_contra hc
        exact hv ⟨u, Or.inr (Bool.not_eq_false _ ▸ hc)⟩
      have h2 : adj₂ (σ u) (σ v) = false := by
        by_contra hc
        exact hσn v hv ⟨σ u, Or.inr (Bool.not_eq_false _ ▸ hc)⟩
      rw [h1, h2]
  · have h1 : adj₁ u v = false := by
      by_contra hc
      exact hu ⟨v, Or.inl (Bool.not_eq_false _ ▸ hc)⟩
    have h2 : adj₂ (σ u) (σ v) = false := by
      by_contra hc
      exact hσn u hu ⟨σ v, Or.inl (Bool.not_eq_false _ ▸ hc)⟩
    rw [h1, h2]

/-- **Reverse direction of the Grochow–Qiao reduction.** A tensor
isomorphism between the encodings of two graphs yields a graph
isomorphism. -/
theorem grochowQiaoEncode_reverse (m : ℕ) (adj₁ adj₂ : Fin m → Fin m → Bool)
    (h : AreTensorIsomorphic (grochowQiaoEncode m adj₁) (grochowQiaoEncode m adj₂)) :
    DigraphIso adj₁ adj₂ := by
  -- Strategy: encoder = structure tensor; tensor iso ⇒ algebra iso (Albert);
  -- algebra iso ⇒ link-preserving bijection; read off the graph iso.
  rw [← structureTensor_encoderBasis m adj₁, ← structureTensor_encoderBasis m adj₂] at h
  obtain ⟨φ⟩ := nonempty_algEquiv_of_areTensorIsomorphic (encoderBasis m adj₁)
    (encoderBasis m adj₂) h
  obtain ⟨τ, hτ⟩ := (encoderSplitting m adj₁).exists_equiv_linked_iff (encoderSplitting m adj₂) φ
  exact exists_perm_of_linked_equiv (encoderSplitting_linked_inl_iff m adj₁)
    (not_encoderSplitting_linked_inr_left m adj₁) (not_encoderSplitting_linked_inr_right m adj₁)
    (encoderSplitting_linked_inl_iff m adj₂)
    (not_encoderSplitting_linked_inr_left m adj₂) (not_encoderSplitting_linked_inr_right m adj₂)
    τ hτ

end GrochowQiao
end Assay
