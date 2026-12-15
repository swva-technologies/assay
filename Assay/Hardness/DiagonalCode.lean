/-
  Assay - machine-checked cryptographic reference specifications
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/hatter6822/Orbcrypt/blob/main/LICENSE
-/

module
public import Assay.Hardness.MacWilliams
public import Assay.Hardness.MatrixCode
public import Assay.Hardness.GraphCode
public import Mathlib.LinearAlgebra.Matrix.Permutation
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs

/-!
# Hamming-metric code equivalence reduces to matrix code equivalence

A linear code `C ⊆ F^n` gives the matrix code `diagCode C` of the diagonal matrices
`diagonal c` for `c ∈ C`. The rank of `diagonal c` is the Hamming weight of `c`, so the rank
metric on `diagCode C` is the Hamming metric on `C`.

`areMatrixCodeEquivalent_diagCode_iff`: over a finite field, `diagCode C` and `diagCode C'`
are equivalent matrix codes exactly when `C` and `C'` are monomially equivalent. One direction
is a computation: the monomial map `x ↦ D P x` becomes `M ↦ (D P) M Pᵀ`
(`sandwich_diagonal_monoCode`), and it holds over every field. For the other, a sandwich
`M ↦ A M Bᵀ` carrying `diagCode C` onto `diagCode C'` gives a linear bijection `C → C'` that
preserves rank, hence Hamming weight, and the MacWilliams extension theorem
(`Assay.exists_monoCode_eq_of_hammingNorm_eq`) turns it into a monomial map.

So `C ↦ diagCode C` is a many-one reduction from monomial code equivalence (the problem of
LESS) to matrix code equivalence (the problem of MEDS), with no hypothesis on the codes. With
`Assay.GraphCode.graphCode_reducesToMonomialCE` it places graph isomorphism below matrix code
equivalence over every finite field. These are worst-case reductions; they say nothing about
the average-case hardness of either problem on a scheme's key distribution.

## Main definitions

* `Assay.diagCode` — the diagonal matrix code of a linear code.

## Main results

* `Assay.areMatrixCodeEquivalent_diagCode_of_areMonomialEquivalentLinear` — any field.
* `Assay.areMatrixCodeEquivalent_diagCode_iff` — finite fields.
* `Assay.graphIso_iff_areMatrixCodeEquivalent_diagCode` — graph isomorphism below matrix code
  equivalence over every finite field.
-/

@[expose] public section

namespace Assay

open Matrix

variable {F : Type*} [Field F] {n : ℕ}

/-- The diagonal matrix code of a linear code: the matrices `diagonal c` for `c ∈ C`. -/
def diagCode (C : Submodule F (Fin n → F)) : Submodule F (Matrix (Fin n) (Fin n) F) :=
  C.map (diagonalLinearMap (Fin n) F F)

/-- `diagonal x` lies in `diagCode C` exactly when `x ∈ C`. -/
theorem diagonal_mem_diagCode_iff (C : Submodule F (Fin n → F)) (x : Fin n → F) :
    diagonal x ∈ diagCode C ↔ x ∈ C := by
  constructor
  · rintro ⟨y, hy, hxy⟩
    rwa [← diagonal_injective hxy]
  · intro hx; exact ⟨x, hx, rfl⟩

/-- **A monomial map as a sandwich.** With `P` the permutation matrix of `π⁻¹` and `D` the
diagonal matrix of the scalars, `(D P) (diagonal x) Pᵀ = diagonal (monoCode π d x)`. -/
theorem sandwich_diagonal_monoCode (π : Equiv.Perm (Fin n)) (d : Fin n → Fˣ) (x : Fin n → F) :
    sandwich (diagonal (fun j => (d j : F)) * Equiv.Perm.permMatrix F π⁻¹)
      (Equiv.Perm.permMatrix F π⁻¹) (diagonal x) = diagonal (monoCode π d x) := by
  ext j k
  simp [sandwich, Matrix.mul_apply, PEquiv.toMatrix_apply, diagonal_apply, monoCode_apply,
    ← Equiv.eq_symm_apply]
  split_ifs <;> simp_all

/-- **Monomially equivalent codes have equivalent diagonal matrix codes**, over any field. -/
theorem areMatrixCodeEquivalent_diagCode_of_areMonomialEquivalentLinear
    {C C' : Submodule F (Fin n → F)} (h : AreMonomialEquivalentLinear C C') :
    AreMatrixCodeEquivalent (diagCode C) (diagCode C') := by
  obtain ⟨π, d, rfl⟩ := h
  have hP : (Equiv.Perm.permMatrix F π⁻¹).det ≠ 0 := by
    rw [det_permutation]
    rcases Int.units_eq_one_or (Equiv.Perm.sign π⁻¹) with h | h <;> simp [h]
  have hD : (diagonal (fun j => (d j : F))).det ≠ 0 := by
    rw [det_diagonal]; exact Finset.prod_ne_zero_iff.mpr fun j _ => (d j).ne_zero
  refine ⟨GeneralLinearGroup.mkOfDetNeZero _ (by rw [det_mul]; exact mul_ne_zero hD hP),
    GeneralLinearGroup.mkOfDetNeZero _ hP, ?_⟩
  ext M
  simp only [diagCode, Submodule.mem_map, diagonalLinearMap_apply]
  constructor
  · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    exact ⟨monoCode π d x, ⟨x, hx, rfl⟩, (sandwich_diagonal_monoCode π d x).symm⟩
  · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    exact ⟨diagonal x, ⟨x, hx, rfl⟩, sandwich_diagonal_monoCode π d x⟩

/-- **Hamming-metric code equivalence reduces to matrix code equivalence.** Over a finite
field, the diagonal matrix codes of `C` and `C'` are equivalent exactly when `C` and `C'` are
monomially equivalent. -/
theorem areMatrixCodeEquivalent_diagCode_iff [Fintype F] (C C' : Submodule F (Fin n → F)) :
    AreMatrixCodeEquivalent (diagCode C) (diagCode C') ↔ AreMonomialEquivalentLinear C C' := by
  classical
  refine ⟨fun h => ?_, areMatrixCodeEquivalent_diagCode_of_areMonomialEquivalentLinear⟩
  obtain ⟨A, B, hAB⟩ := h
  -- The sandwich, read on the diagonal, is a linear map `C → F^n`.
  let φ : C →ₗ[F] (Fin n → F) := diagLinearMap (Fin n) F F ∘ₗ
    sandwich (A : Matrix (Fin n) (Fin n) F) B ∘ₗ diagonalLinearMap (Fin n) F F ∘ₗ C.subtype
  -- It lands in the diagonal matrices of `C'`.
  have hmem : ∀ c : C, sandwich (A : Matrix (Fin n) (Fin n) F) B (diagonal c) ∈ diagCode C' :=
    fun c => hAB ▸ Submodule.mem_map_of_mem ((diagonal_mem_diagCode_iff C c).mpr c.2)
  have hdiag : ∀ c : C,
      sandwich (A : Matrix (Fin n) (Fin n) F) B (diagonal c) = diagonal (φ c) := by
    intro c
    obtain ⟨y, -, hy⟩ := hmem c
    simp only [diagonalLinearMap_apply] at hy
    simp [φ, ← hy]
  -- It preserves rank, hence Hamming weight.
  have hφ : ∀ c : C, hammingNorm (φ c) = hammingNorm (c : Fin n → F) := by
    intro c
    have hA : IsUnit (A : Matrix (Fin n) (Fin n) F).det :=
      (isUnit_iff_isUnit_det _).mp (Units.isUnit A)
    have hB : IsUnit (B : Matrix (Fin n) (Fin n) F).transpose.det := by
      rw [det_transpose]; exact (isUnit_iff_isUnit_det _).mp (Units.isUnit B)
    have hr := congrArg Matrix.rank (hdiag c)
    simp only [sandwich, LinearMap.coe_mk, AddHom.coe_mk, rank_mul_eq_left_of_isUnit_det _ _ hB,
      rank_mul_eq_right_of_isUnit_det _ _ hA, rank_diagonal] at hr
    simp only [hammingNorm, ← Fintype.card_subtype]
    exact hr.symm
  -- Its range is `C'`.
  have hrange : LinearMap.range φ = C' := by
    ext y
    constructor
    · rintro ⟨c, rfl⟩
      rw [← diagonal_mem_diagCode_iff, ← hdiag]; exact hmem c
    · intro hy
      rw [← diagonal_mem_diagCode_iff, ← hAB] at hy
      obtain ⟨M, hM, hMy⟩ := hy
      obtain ⟨x, hx, rfl⟩ := hM
      refine ⟨⟨x, hx⟩, diagonal_injective ?_⟩
      rw [← hdiag]; exact hMy
  exact (areMonomialEquivalentLinear_iff_exists_isometry C C').mpr ⟨φ, hφ, hrange⟩

/-- **GI ≤ matrix code equivalence over every finite field.** The uniform projection of the
graph-code encoder (`GraphCode.graphCode_reducesToMonomialCE`), followed by `diagCode`: two
simple graphs are isomorphic iff the diagonal matrix codes of their graph codes are equivalent.
The composite map is not stated as a uniform projection of matrix entries here. -/
theorem graphIso_iff_areMatrixCodeEquivalent_diagCode (F : Type*) [Field F] [Fintype F] :
    ∃ U : UniformProjection 2, ∀ (m : ℕ) (G₁ G₂ : SimpleGraph (Fin m)),
      Nonempty (G₁ ≃g G₂) ↔
        AreMatrixCodeEquivalent (diagCode (spanRows (U.rows F m (adjBool G₁))))
          (diagCode (spanRows (U.rows F m (adjBool G₂)))) := by
  obtain ⟨U, hU⟩ := GraphCode.graphCode_reducesToMonomialCE F
  exact ⟨U, fun m G₁ G₂ => (hU m G₁ G₂).trans (areMatrixCodeEquivalent_diagCode_iff _ _).symm⟩

end Assay
