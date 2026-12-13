/-
  Assay - machine-checked cryptographic reference specifications
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/hatter6822/Orbcrypt/blob/main/LICENSE
-/

module

public import Mathlib.LinearAlgebra.Basis.Bilinear
public import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
public import Assay.Hardness.Isotopy
public import Assay.Hardness.TensorAction
public import Assay.Hardness.GrochowQiao.Manin.StructureTensor

@[expose] public section

/-!
# Isomorphic structure tensors give isotopic algebras

Let `A₁`, `A₂` be `F`-algebras with bases `b₁`, `b₂` indexed by `Fin n`, and
let `T₁`, `T₂` be their structure tensors. If `(P, Q, R) • T₁ = T₂` for some
`(P, Q, R) ∈ GL(n, F)³`, then with `p, q : A₂ → A₁` given by `Pᵀ`, `Qᵀ` and
`ρ : A₁ → A₂` given by `R`,

`x * y = ρ (p x * q y)` for all `x y : A₂`,

so `(p⁻¹, q⁻¹, ρ)` is an isotopy from `A₁` to `A₂`. With
`nonempty_algEquiv_of_isotopy` this gives an algebra isomorphism when the
algebras are unital and associative.
-/

namespace Assay

open GrochowQiao.Manin Module

variable {F A₁ A₂ : Type*} [Field F] [Ring A₁] [Ring A₂] [Algebra F A₁] [Algebra F A₂]
variable {n : ℕ}

/-- The linear equivalence `A₂ ≃ₗ A₁` sending `b₂ i` to `∑ a, M i a • b₁ a`,
for a matrix `M` with unit determinant. -/
noncomputable def basisMatrixEquiv (b₂ : Basis (Fin n) F A₂) (b₁ : Basis (Fin n) F A₁)
    (M : Matrix (Fin n) (Fin n) F) (hM : IsUnit M.det) : A₂ ≃ₗ[F] A₁ :=
  (b₂.equiv b₁ (Equiv.refl _)).trans
    (Matrix.toLinearEquiv b₁ M.transpose (by rwa [Matrix.det_transpose]))

/-- `basisMatrixEquiv` on a basis vector. -/
theorem basisMatrixEquiv_apply_basis (b₂ : Basis (Fin n) F A₂) (b₁ : Basis (Fin n) F A₁)
    (M : Matrix (Fin n) (Fin n) F) (hM : IsUnit M.det) (i : Fin n) :
    basisMatrixEquiv b₂ b₁ M hM (b₂ i) = ∑ a, M i a • b₁ a := by
  simp [basisMatrixEquiv, Matrix.toLinearEquiv, Matrix.toLin_self]

/-- Coordinates of `basisMatrixEquiv` applied to any vector. -/
theorem repr_basisMatrixEquiv (b₂ : Basis (Fin n) F A₂) (b₁ : Basis (Fin n) F A₁)
    (M : Matrix (Fin n) (Fin n) F) (hM : IsUnit M.det) (z : A₂) (a : Fin n) :
    b₁.repr (basisMatrixEquiv b₂ b₁ M hM z) a = ∑ i, M i a * b₂.repr z i := by
  conv_lhs => rw [← b₂.sum_repr z]
  simp only [map_sum, map_smul, basisMatrixEquiv_apply_basis, Basis.repr_self,
    Finsupp.finsetSum_apply, Finsupp.smul_apply, Finsupp.single_apply, smul_eq_mul,
    mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  exact Finset.sum_congr rfl fun i _ => mul_comm _ _

/-- An invertible matrix has unit determinant. -/
theorem isUnit_det_GL (M : GL (Fin n) F) : IsUnit (M : Matrix (Fin n) (Fin n) F).det :=
  (Matrix.isUnit_iff_isUnit_det _).1 M.isUnit

/-- The transpose of an invertible matrix has unit determinant. -/
theorem isUnit_det_transpose_GL (M : GL (Fin n) F) :
    IsUnit (M : Matrix (Fin n) (Fin n) F).transpose.det := by
  rw [Matrix.det_transpose]; exact isUnit_det_GL M

/-- Coordinates of `b₂ i * b₂ j` after the change of basis. -/
theorem mul_basis_eq_of_smul_structureTensor (b₁ : Basis (Fin n) F A₁)
    (b₂ : Basis (Fin n) F A₂) (g : GL (Fin n) F × GL (Fin n) F × GL (Fin n) F)
    (hg : g • (show Tensor3 n F from structureTensor b₁) = structureTensor b₂) (i j : Fin n) :
    b₂ i * b₂ j =
      basisMatrixEquiv b₁ b₂ _ (isUnit_det_transpose_GL g.2.2)
        (basisMatrixEquiv b₂ b₁ _ (isUnit_det_GL g.1) (b₂ i) *
          basisMatrixEquiv b₂ b₁ _ (isUnit_det_GL g.2.1) (b₂ j)) := by
  apply b₂.ext_elem
  intro k
  have hk : (g • (show Tensor3 n F from structureTensor b₁)) i j k =
      structureTensor b₂ i j k := by rw [hg]
  rw [structureTensor_apply] at hk
  rw [← hk]
  show tensorContract (g.1 : Matrix (Fin n) (Fin n) F) (g.2.1 : Matrix (Fin n) (Fin n) F)
    (g.2.2 : Matrix (Fin n) (Fin n) F) (structureTensor b₁) i j k = _
  simp only [tensorContract, matMulTensor1, matMulTensor2, matMulTensor3,
    structureTensor_apply]
  simp only [basisMatrixEquiv_apply_basis, Finset.sum_mul, Finset.mul_sum,
    smul_mul_smul_comm, map_sum, map_smul]
  simp only [Finsupp.finsetSum_apply, Finsupp.smul_apply, repr_basisMatrixEquiv,
    Matrix.transpose_apply, smul_eq_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun c _ => by ring

/-- **Tensor isomorphism gives an isotopy.** If the structure tensors of `A₁`
and `A₂` (in bases indexed by `Fin n`) are `GL³`-isomorphic, the algebras are
isotopic. -/
theorem exists_isotopy_of_areTensorIsomorphic (b₁ : Basis (Fin n) F A₁)
    (b₂ : Basis (Fin n) F A₂)
    (hT : AreTensorIsomorphic (show Tensor3 n F from structureTensor b₁) (structureTensor b₂)) :
    ∃ f g h : A₁ ≃ₗ[F] A₂, IsIsotopy f g h := by
  -- Strategy: the basis identity `mul_basis_eq_of_smul_structureTensor`
  -- extends bilinearly to `x * y = ρ (p x * q y)`; invert `p` and `q`.
  obtain ⟨g, hg⟩ := hT
  set p := basisMatrixEquiv b₂ b₁ _ (isUnit_det_GL g.1)
  set q := basisMatrixEquiv b₂ b₁ _ (isUnit_det_GL g.2.1)
  set ρ := basisMatrixEquiv b₁ b₂ _ (isUnit_det_transpose_GL g.2.2)
  have hbil : LinearMap.mul F A₂ =
      ((LinearMap.mul F A₁).compl₁₂ p.toLinearMap q.toLinearMap).compr₂ ρ.toLinearMap := by
    refine LinearMap.ext_basis b₂ b₂ fun i j => ?_
    simpa using mul_basis_eq_of_smul_structureTensor b₁ b₂ g hg i j
  have hxy : ∀ x y : A₂, x * y = ρ (p x * q y) := fun x y => by
    simpa using LinearMap.congr_fun₂ hbil x y
  refine ⟨p.symm, q.symm, ρ, fun a b => ?_⟩
  simpa using hxy (p.symm a) (q.symm b)

/-- **Tensor isomorphism of structure tensors gives an algebra isomorphism**
(for unital associative algebras), by `exists_isotopy_of_areTensorIsomorphic`
and Albert's `nonempty_algEquiv_of_isotopy`. -/
theorem nonempty_algEquiv_of_areTensorIsomorphic (b₁ : Basis (Fin n) F A₁)
    (b₂ : Basis (Fin n) F A₂)
    (hT : AreTensorIsomorphic (show Tensor3 n F from structureTensor b₁) (structureTensor b₂)) :
    Nonempty (A₁ ≃ₐ[F] A₂) := by
  obtain ⟨f, g, h, hiso⟩ := exists_isotopy_of_areTensorIsomorphic b₁ b₂ hT
  exact nonempty_algEquiv_of_isotopy hiso

end Assay
