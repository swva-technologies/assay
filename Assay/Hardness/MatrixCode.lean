/-
  Assay - machine-checked cryptographic reference specifications
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/hatter6822/Orbcrypt/blob/main/LICENSE
-/
module

public import Assay.Hardness.TensorAction
public import Mathlib.LinearAlgebra.LinearIndependent.Defs
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination

/-!
# Matrix codes and tensor isomorphism

A *matrix code* is a subspace of `n × n` matrices. Two matrix codes are *equivalent* when
`M ↦ A M Bᵀ` carries one onto the other for invertible `A` and `B`: the rank-metric code
equivalence problem behind MEDS-style signatures. A 3-tensor `T` gives the matrix code spanned
by its slices `j k ↦ T i j k`.

`areMatrixCodeEquivalent_iff_areTensorIsomorphic`: for tensors whose slices are linearly
independent (bases of their codes), the matrix codes are equivalent exactly when the tensors
are isomorphic under `GL³`. The first factor of `GL³` is the change of basis of the code; the
other two are `A` and `B`. Isomorphic tensors always give equivalent codes
(`areMatrixCodeEquivalent_of_areTensorIsomorphic`); the converse needs the bases.

This is the exact correspondence; the reductions of Hamming-metric code equivalence to matrix
code equivalence in the literature need further gadgets and are not formalised here.

## Main definitions

* `Assay.slice`, `Assay.matrixCode`, `Assay.sandwich`, `Assay.AreMatrixCodeEquivalent`.

## Main results

* `Assay.slice_smul`, `Assay.areMatrixCodeEquivalent_iff_areTensorIsomorphic`.
-/

@[expose] public section

namespace Assay

open Finset

variable {n : ℕ} {F : Type*} [Field F]

/-- Slice `i` of a 3-tensor: the matrix `j k ↦ T i j k`. -/
def slice (T : Tensor3 n F) (i : Fin n) : Matrix (Fin n) (Fin n) F :=
  Matrix.of fun j k => T i j k

/-- The matrix code of a 3-tensor: the span of its slices. -/
def matrixCode (T : Tensor3 n F) : Submodule F (Matrix (Fin n) (Fin n) F) :=
  Submodule.span F (Set.range (slice T))

/-- The linear map `M ↦ A M Bᵀ`. -/
def sandwich (A B : Matrix (Fin n) (Fin n) F) :
    Matrix (Fin n) (Fin n) F →ₗ[F] Matrix (Fin n) (Fin n) F where
  toFun M := A * M * B.transpose
  map_add' M N := by rw [Matrix.mul_add, Matrix.add_mul]
  map_smul' c M := by
    rw [Matrix.mul_smul, Matrix.smul_mul]
    rfl

/-- Matrix codes `C` and `C'` are equivalent when `M ↦ A M Bᵀ` carries `C` onto `C'` for some
invertible `A` and `B`. -/
def AreMatrixCodeEquivalent (C C' : Submodule F (Matrix (Fin n) (Fin n) F)) : Prop :=
  ∃ A B : GL (Fin n) F, C.map (sandwich (A : Matrix (Fin n) (Fin n) F) B) = C'

/-- The slices of `(L, A, B) • T` are the combinations, with coefficients from `L`, of the
slices of `T` sandwiched between `A` and `Bᵀ`. -/
theorem slice_smul (g : GL (Fin n) F × GL (Fin n) F × GL (Fin n) F) (T : Tensor3 n F)
    (i : Fin n) :
    slice (g • T) i = ∑ a, (g.1 : Matrix (Fin n) (Fin n) F) i a •
      sandwich (g.2.1 : Matrix (Fin n) (Fin n) F) g.2.2 (slice T a) := by
  ext j k
  show tensorContract (g.1 : Matrix (Fin n) (Fin n) F) g.2.1 g.2.2 T i j k = _
  simp only [tensorContract, matMulTensor1, matMulTensor2, matMulTensor3, sandwich,
    LinearMap.coe_mk, AddHom.coe_mk, slice, Matrix.sum_apply, Matrix.smul_apply,
    Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, smul_eq_mul]
  refine Finset.sum_congr rfl fun a _ => ?_
  congr 1
  simp only [Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun b _ => ?_
  ring

/-- Equivalent matrix codes: the relation is reflexive. -/
theorem areMatrixCodeEquivalent_refl (C : Submodule F (Matrix (Fin n) (Fin n) F)) :
    AreMatrixCodeEquivalent C C :=
  ⟨1, 1, by
    have : sandwich (n := n) (F := F) (1 : GL (Fin n) F) (1 : GL (Fin n) F) = LinearMap.id := by
      ext M : 1
      simp [sandwich]
    rw [this, Submodule.map_id]⟩

section combination

variable {V : Type*} [AddCommGroup V] [Module F V]

/-- Undoing a combination with an invertible matrix: `∑ i, M⁻¹ a i • ∑ b, M i b • v b = v a`. -/
theorem sum_inv_smul_sum_smul (M : GL (Fin n) F) (v : Fin n → V) (a : Fin n) :
    ∑ i, (↑M⁻¹ : Matrix (Fin n) (Fin n) F) a i • ∑ b, (M : Matrix (Fin n) (Fin n) F) i b • v b =
      v a := by
  simp only [Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  simp only [← Finset.sum_smul, ← Matrix.mul_apply]
  rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
  simp [Matrix.one_apply, ite_smul]

/-- Combinations with an invertible matrix have the same span. -/
theorem span_range_combination (M : GL (Fin n) F) (v : Fin n → V) :
    Submodule.span F (Set.range fun i => ∑ b, (M : Matrix (Fin n) (Fin n) F) i b • v b) =
      Submodule.span F (Set.range v) := by
  apply le_antisymm
  · rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    exact Submodule.sum_mem _ fun b _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨b, rfl⟩)
  · rw [Submodule.span_le]
    rintro _ ⟨a, rfl⟩
    rw [← sum_inv_smul_sum_smul M v a]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)

/-- Coefficients against a linearly independent family are unique. -/
theorem eq_of_sum_smul_eq {v : Fin n → V} (hv : LinearIndependent F v) {f g : Fin n → F}
    (h : ∑ b, f b • v b = ∑ b, g b • v b) : f = g := by
  funext b
  have := Fintype.linearIndependent_iff.mp hv (f - g)
    (by simp only [Pi.sub_apply, sub_smul, Finset.sum_sub_distrib, h, sub_self]) b
  exact sub_eq_zero.mp this

end combination

/-- **Isomorphic tensors give equivalent matrix codes.** -/
theorem areMatrixCodeEquivalent_of_areTensorIsomorphic {T T' : Tensor3 n F}
    (h : AreTensorIsomorphic T T') : AreMatrixCodeEquivalent (matrixCode T) (matrixCode T') := by
  obtain ⟨g, rfl⟩ := h
  refine ⟨g.2.1, g.2.2, ?_⟩
  have hslice : slice (g • T) = fun i => ∑ a, (g.1 : Matrix (Fin n) (Fin n) F) i a •
      sandwich (g.2.1 : Matrix (Fin n) (Fin n) F) g.2.2 (slice T a) := funext (slice_smul g T)
  rw [matrixCode, matrixCode, Submodule.map_span, ← Set.range_comp, hslice,
    span_range_combination]
  rfl

omit [Field F] in
/-- Tensors with the same slices are equal. -/
theorem slice_ext {T T' : Tensor3 n F} (h : ∀ i, slice T i = slice T' i) : T = T' := by
  funext i j k
  exact congrFun (congrFun (h i) j) k

/-- **Equivalent matrix codes come from isomorphic tensors**, when the slices of the second
tensor are linearly independent (a basis of its code). -/
theorem areTensorIsomorphic_of_areMatrixCodeEquivalent {T T' : Tensor3 n F}
    (hT' : LinearIndependent F (slice T'))
    (h : AreMatrixCodeEquivalent (matrixCode T) (matrixCode T')) : AreTensorIsomorphic T T' := by
  obtain ⟨A, B, hAB⟩ := h
  set φ := sandwich (A : Matrix (Fin n) (Fin n) F) B
  have hspan : Submodule.span F (Set.range (φ ∘ slice T)) = matrixCode T' := by
    rw [Set.range_comp, ← Submodule.map_span]
    exact hAB
  -- Coefficients of the slices of `T'` on the sandwiched slices of `T`, and back.
  have hN : ∀ i, ∃ c : Fin n → F, ∑ a, c a • φ (slice T a) = slice T' i := fun i => by
    have : slice T' i ∈ Submodule.span F (Set.range (φ ∘ slice T)) := by
      rw [hspan]
      exact Submodule.subset_span ⟨i, rfl⟩
    exact (Submodule.mem_span_range_iff_exists_fun F).mp this
  have hM : ∀ a, ∃ c : Fin n → F, ∑ b, c b • slice T' b = φ (slice T a) := fun a => by
    have : φ (slice T a) ∈ matrixCode T' := by
      rw [← hspan]
      exact Submodule.subset_span ⟨a, rfl⟩
    exact (Submodule.mem_span_range_iff_exists_fun F).mp this
  choose N hN using hN
  choose M hM using hM
  -- `N * M = 1`, as the slices of `T'` are independent.
  have hNM : Matrix.of N * Matrix.of M = 1 := by
    ext i b
    have hexp : ∑ b, (Matrix.of N * Matrix.of M) i b • slice T' b =
        ∑ b, (1 : Matrix (Fin n) (Fin n) F) i b • slice T' b := by
      calc ∑ b, (Matrix.of N * Matrix.of M) i b • slice T' b
          = ∑ a, N i a • ∑ b, M a b • slice T' b := by
            simp only [Matrix.mul_apply, Matrix.of_apply, Finset.sum_smul, Finset.smul_sum,
              smul_smul]
            exact Finset.sum_comm
        _ = slice T' i := by simp only [hM, hN]
        _ = ∑ b, (1 : Matrix (Fin n) (Fin n) F) i b • slice T' b := by
            simp [Matrix.one_apply, ite_smul]
    exact congrFun (eq_of_sum_smul_eq hT' hexp) b
  let L : GL (Fin n) F := ⟨Matrix.of N, Matrix.of M, hNM, mul_eq_one_comm.mp hNM⟩
  refine ⟨(L, A, B), slice_ext fun i => ?_⟩
  rw [slice_smul]
  exact hN i

/-- **Matrix code equivalence is tensor isomorphism** for tensors whose slices are bases of
their codes. -/
theorem areMatrixCodeEquivalent_iff_areTensorIsomorphic {T T' : Tensor3 n F}
    (hT' : LinearIndependent F (slice T')) :
    AreMatrixCodeEquivalent (matrixCode T) (matrixCode T') ↔ AreTensorIsomorphic T T' :=
  ⟨areTensorIsomorphic_of_areMatrixCodeEquivalent hT',
    areMatrixCodeEquivalent_of_areTensorIsomorphic⟩

end Assay
