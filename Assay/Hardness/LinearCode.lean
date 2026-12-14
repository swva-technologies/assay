/-
  Assay - machine-checked cryptographic reference specifications
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/hatter6822/Orbcrypt/blob/main/LICENSE
-/

module

public import Mathlib.Algebra.Module.Equiv.Basic
public import Mathlib.Combinatorics.SimpleGraph.Maps
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Set.Card
public import Mathlib.LinearAlgebra.Span.Basic
public import Assay.Hardness.Uniform

@[expose] public section

/-!
# Linear codes and permutation code equivalence

A linear code of length indexed by a finite type `ι` over a field `F` is a
`Submodule F (ι → F)`. Two codes are *permutation equivalent* when some
coordinate permutation carries one onto the other. This is the code
equivalence problem of the cryptographic literature (LESS uses its monomial
variant), as opposed to the codeword-set equivalence of
`Assay/Hardness/CodeEquivalence.lean`.

## Main definitions

* `Assay.permCode π` — the linear map `x ↦ x ∘ π⁻¹` permuting coordinates.
* `Assay.ArePermEquivalentLinear C₁ C₂` — `∃ π, C₁.map (permCode π) = C₂`.
* `Assay.spanRows M` — the code spanned by the rows of a generator matrix.
* `Assay.GIReducesToLinearCE F`, `Assay.GIReducesToMonomialCE F` —
  uniform projection reductions from simple-graph isomorphism to
  permutation and monomial equivalence of linear codes over `F`.

## Main results

* `arePermEquivalentLinear_refl`, `_symm`, `_trans`.
* `support_permCode`: permuting coordinates permutes the support
  (`Function.support`), so it preserves Hamming weight.
* `arePermEquivalentLinear_reindex_iff`: equivalence is invariant under
  relabelling coordinates by a bijection `ι ≃ κ`.
-/

namespace Assay

variable {F : Type*} [Field F] {ι κ : Type*}

/-- Permutation of coordinates as a linear map: `permCode π x = x ∘ π⁻¹`,
so the entry at coordinate `i` moves to coordinate `π i`. -/
def permCode (π : Equiv.Perm ι) : (ι → F) →ₗ[F] (ι → F) :=
  LinearMap.funLeft F F π.symm

/-- Coordinate `i` of `permCode π x` is coordinate `π⁻¹ i` of `x`. -/
@[simp] theorem permCode_apply (π : Equiv.Perm ι) (x : ι → F) (i : ι) :
    permCode π x i = x (π.symm i) := rfl

/-- `permCode` turns composition of permutations into composition of maps. -/
theorem permCode_mul (π₁ π₂ : Equiv.Perm ι) :
    (permCode (π₁ * π₂) : (ι → F) →ₗ[F] (ι → F)) = (permCode π₁).comp (permCode π₂) := by
  ext x i; simp [Equiv.Perm.mul_def]

/-- The identity permutation acts trivially. -/
theorem permCode_one : (permCode (1 : Equiv.Perm ι) : (ι → F) →ₗ[F] (ι → F)) = LinearMap.id := by
  ext x i; rfl

/-- `permCode π⁻¹` undoes `permCode π`. -/
@[simp] theorem permCode_inv_permCode (π : Equiv.Perm ι) (x : ι → F) :
    permCode π⁻¹ (permCode π x) = x := by
  ext i; simp [Equiv.Perm.inv_def]

/-- `permCode π` undoes `permCode π⁻¹`. -/
@[simp] theorem permCode_permCode_inv (π : Equiv.Perm ι) (x : ι → F) :
    permCode π (permCode π⁻¹ x) = x := by
  ext i; simp [Equiv.Perm.inv_def]

/-- Two linear codes are permutation equivalent when some coordinate
permutation maps the first onto the second. -/
def ArePermEquivalentLinear (C₁ C₂ : Submodule F (ι → F)) : Prop :=
  ∃ π : Equiv.Perm ι, C₁.map (permCode π) = C₂

/-- Every code is permutation equivalent to itself. -/
theorem arePermEquivalentLinear_refl (C : Submodule F (ι → F)) :
    ArePermEquivalentLinear C C :=
  ⟨1, by rw [permCode_one, Submodule.map_id]⟩

/-- Permutation equivalence is transitive. -/
theorem arePermEquivalentLinear_trans {C₁ C₂ C₃ : Submodule F (ι → F)}
    (h₁₂ : ArePermEquivalentLinear C₁ C₂) (h₂₃ : ArePermEquivalentLinear C₂ C₃) :
    ArePermEquivalentLinear C₁ C₃ := by
  obtain ⟨π₁, rfl⟩ := h₁₂
  obtain ⟨π₂, rfl⟩ := h₂₃
  exact ⟨π₂ * π₁, by rw [permCode_mul, Submodule.map_comp]⟩

/-- Permutation equivalence is symmetric. -/
theorem arePermEquivalentLinear_symm {C₁ C₂ : Submodule F (ι → F)}
    (h : ArePermEquivalentLinear C₁ C₂) : ArePermEquivalentLinear C₂ C₁ := by
  obtain ⟨π, rfl⟩ := h
  refine ⟨π⁻¹, ?_⟩
  rw [← Submodule.map_comp, ← permCode_mul, inv_mul_cancel, permCode_one, Submodule.map_id]

/-- Permuting coordinates permutes the support. -/
theorem support_permCode (π : Equiv.Perm ι) (x : ι → F) :
    Function.support (permCode π x) = π '' Function.support x := by
  ext i
  simp only [Function.mem_support, permCode_apply, ne_eq]
  constructor
  · intro h; exact ⟨π.symm i, h, by simp⟩
  · rintro ⟨j, hj, rfl⟩; simpa using hj

/-- Permuting coordinates preserves Hamming weight. -/
theorem ncard_support_permCode (π : Equiv.Perm ι) (x : ι → F) :
    (Function.support (permCode π x)).ncard = (Function.support x).ncard := by
  rw [support_permCode, Set.ncard_image_of_injective _ π.injective]

/-- Relabelling coordinates along a bijection `e : ι ≃ κ`:
`reindexCode e x = x ∘ e⁻¹`. -/
def reindexCode (e : ι ≃ κ) : (ι → F) →ₗ[F] (κ → F) :=
  LinearMap.funLeft F F e.symm

/-- Coordinate `k` of `reindexCode e x` is coordinate `e⁻¹ k` of `x`. -/
@[simp] theorem reindexCode_apply (e : ι ≃ κ) (x : ι → F) (k : κ) :
    reindexCode e x k = x (e.symm k) := rfl

/-- Relabelling there and back is the identity. -/
theorem reindexCode_symm_comp (e : ι ≃ κ) :
    (reindexCode e.symm).comp (reindexCode e) = (LinearMap.id : (ι → F) →ₗ[F] (ι → F)) := by
  ext x i; simp

/-- Conjugating a coordinate permutation by a relabelling. -/
theorem permCode_comp_reindexCode (e : ι ≃ κ) (π : Equiv.Perm ι) :
    (permCode (e.permCongr π)).comp (reindexCode e) =
      (reindexCode e).comp (permCode π : (ι → F) →ₗ[F] (ι → F)) := by
  ext x k
  show x (e.symm (e (π.symm (e.symm k)))) = x (π.symm (e.symm k))
  simp

/-- Permutation equivalence does not depend on how the coordinates are
labelled. -/
theorem arePermEquivalentLinear_reindex_iff (e : ι ≃ κ) (C₁ C₂ : Submodule F (ι → F)) :
    ArePermEquivalentLinear (C₁.map (reindexCode e)) (C₂.map (reindexCode e)) ↔
      ArePermEquivalentLinear C₁ C₂ := by
  constructor
  · rintro ⟨π, hπ⟩
    refine ⟨e.symm.permCongr π, ?_⟩
    have h := congrArg (Submodule.map (reindexCode e.symm)) hπ
    have hback : ∀ C : Submodule F (ι → F),
        (C.map (reindexCode e)).map (reindexCode e.symm) = C := fun C => by
      rw [← Submodule.map_comp, reindexCode_symm_comp, Submodule.map_id]
    rw [hback, ← Submodule.map_comp, ← Submodule.map_comp] at h
    rw [← h]
    congr 1
  · rintro ⟨π, rfl⟩
    exact ⟨e.permCongr π, by
      rw [← Submodule.map_comp, ← Submodule.map_comp, permCode_comp_reindexCode]⟩

-- ============================================================================
-- Monomial equivalence
-- ============================================================================

/-- A monomial map: permute coordinates by `π`, then scale coordinate `i` by
the unit `d i`. `monoCode π d x i = d i * x (π⁻¹ i)`. -/
def monoCode (π : Equiv.Perm ι) (d : ι → Fˣ) : (ι → F) →ₗ[F] (ι → F) where
  toFun x i := (d i : F) * x (π.symm i)
  map_add' x y := by ext i; simp [mul_add]
  map_smul' c x := by ext i; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; exact mul_left_comm _ _ _

/-- Coordinate `i` of `monoCode π d x` is `d i` times coordinate `π⁻¹ i` of `x`. -/
@[simp] theorem monoCode_apply (π : Equiv.Perm ι) (d : ι → Fˣ) (x : ι → F) (i : ι) :
    monoCode π d x i = (d i : F) * x (π.symm i) := rfl

/-- A permutation is the monomial map with all scalars `1`. -/
theorem permCode_eq_monoCode (π : Equiv.Perm ι) :
    (permCode π : (ι → F) →ₗ[F] (ι → F)) = monoCode π 1 := by
  ext x i; simp

/-- Monomial maps compose to a monomial map. -/
theorem monoCode_comp (π₁ π₂ : Equiv.Perm ι) (d₁ d₂ : ι → Fˣ) :
    (monoCode π₁ d₁).comp (monoCode π₂ d₂ : (ι → F) →ₗ[F] (ι → F)) =
      monoCode (π₁ * π₂) (fun i => d₁ i * d₂ (π₁.symm i)) := by
  ext x i; simp [Equiv.Perm.mul_def, mul_assoc]

/-- The monomial map undoing `monoCode π d`. -/
theorem monoCode_inv_comp (π : Equiv.Perm ι) (d : ι → Fˣ) :
    (monoCode π⁻¹ (fun i => (d (π i))⁻¹)).comp (monoCode π d : (ι → F) →ₗ[F] (ι → F)) =
      LinearMap.id := by
  ext x i
  simp only [LinearMap.comp_apply, monoCode_apply, LinearMap.id_coe, id_eq]
  have h : (π⁻¹ : Equiv.Perm ι).symm i = π i := rfl
  rw [h, Equiv.symm_apply_apply, ← mul_assoc, Units.inv_mul, one_mul]

/-- A monomial map moves supports by its permutation: scaling by units does
not change which coordinates are non-zero. -/
theorem support_monoCode (π : Equiv.Perm ι) (d : ι → Fˣ) (x : ι → F) :
    Function.support (monoCode π d x) = π '' Function.support x := by
  ext i
  simp only [Function.mem_support, monoCode_apply, ne_eq, mul_eq_zero, Units.ne_zero,
    false_or]
  constructor
  · intro h; exact ⟨π.symm i, h, by simp⟩
  · rintro ⟨j, hj, rfl⟩; simpa using hj

/-- Two linear codes are *monomially equivalent* (the code equivalence
problem of LESS) when some permutation of coordinates followed by scaling of
each coordinate by a unit maps the first onto the second. -/
def AreMonomialEquivalentLinear (C₁ C₂ : Submodule F (ι → F)) : Prop :=
  ∃ (π : Equiv.Perm ι) (d : ι → Fˣ), C₁.map (monoCode π d) = C₂

/-- Permutation-equivalent codes are monomially equivalent. -/
theorem ArePermEquivalentLinear.areMonomialEquivalentLinear {C₁ C₂ : Submodule F (ι → F)}
    (h : ArePermEquivalentLinear C₁ C₂) : AreMonomialEquivalentLinear C₁ C₂ := by
  obtain ⟨π, hπ⟩ := h
  exact ⟨π, 1, by rw [← permCode_eq_monoCode, hπ]⟩

/-- Monomial equivalence is symmetric. -/
theorem areMonomialEquivalentLinear_symm {C₁ C₂ : Submodule F (ι → F)}
    (h : AreMonomialEquivalentLinear C₁ C₂) : AreMonomialEquivalentLinear C₂ C₁ := by
  obtain ⟨π, d, rfl⟩ := h
  exact ⟨π⁻¹, fun i => (d (π i))⁻¹, by
    rw [← Submodule.map_comp, monoCode_inv_comp, Submodule.map_id]⟩

/-- Conjugating a monomial map by a relabelling. -/
theorem monoCode_comp_reindexCode (e : ι ≃ κ) (π : Equiv.Perm ι) (d : ι → Fˣ) :
    (monoCode (e.permCongr π) (d ∘ e.symm)).comp (reindexCode e) =
      (reindexCode e).comp (monoCode π d : (ι → F) →ₗ[F] (ι → F)) := by
  ext x k
  show (d (e.symm k) : F) * x (e.symm (e (π.symm (e.symm k)))) =
    (d (e.symm k) : F) * x (π.symm (e.symm k))
  simp

/-- Monomial equivalence does not depend on how the coordinates are
labelled. -/
theorem areMonomialEquivalentLinear_reindex_iff (e : ι ≃ κ) (C₁ C₂ : Submodule F (ι → F)) :
    AreMonomialEquivalentLinear (C₁.map (reindexCode e)) (C₂.map (reindexCode e)) ↔
      AreMonomialEquivalentLinear C₁ C₂ := by
  have hback : ∀ C : Submodule F (ι → F),
      (C.map (reindexCode e)).map (reindexCode e.symm) = C := fun C => by
    rw [← Submodule.map_comp, reindexCode_symm_comp, Submodule.map_id]
  constructor
  · rintro ⟨π, d, hπ⟩
    refine ⟨e.symm.permCongr π, d ∘ e, ?_⟩
    have h := congrArg (Submodule.map (reindexCode e.symm)) hπ
    rw [hback, ← Submodule.map_comp, ← Submodule.map_comp] at h
    rw [← h]
    congr 1
  · rintro ⟨π, d, rfl⟩
    exact ⟨e.permCongr π, d ∘ e.symm, by
      rw [← Submodule.map_comp, ← Submodule.map_comp, monoCode_comp_reindexCode]⟩

/-- The linear code spanned by the rows of a matrix: its generator-matrix
reading. -/
def spanRows {ρ : Type*} (M : ρ → ι → F) : Submodule F (ι → F) :=
  Submodule.span F (Set.range M)

/-- **Uniform projection reduction from simple-graph isomorphism to monomial
equivalence of linear codes over `F`** (the code equivalence problem behind
LESS).

There is a uniform projection `U` (`Assay.UniformProjection`): arithmetic
terms that give, for every number of vertices `m`, a generator matrix of
`U.sideAt m 0` rows and `U.sideAt m 1` columns, each entry a fixed function of
at most one adjacency bit whose position is a term in `m` and the entry's
position, such that two simple graphs are isomorphic iff the codes spanned by
the rows of their matrices are monomially equivalent. The sizes are
polynomial in `m` (`UniformProjection.polyBounded_sideAt`). The projection
constraint excludes encoders chosen on isomorphism classes
(`Assay.UniformProjection.not_iff_of_isoInvariant`). -/
def GIReducesToMonomialCE (F : Type*) [Field F] : Prop :=
  ∃ U : UniformProjection 2,
    ∀ (m : ℕ) (G₁ G₂ : SimpleGraph (Fin m)),
      Nonempty (G₁ ≃g G₂) ↔
        AreMonomialEquivalentLinear (spanRows (U.rows F m (adjBool G₁)))
          (spanRows (U.rows F m (adjBool G₂)))

/-- **Uniform projection reduction from simple-graph isomorphism to
permutation equivalence of linear codes over `F`.**

There is a uniform projection `U` (`Assay.UniformProjection`): arithmetic
terms that give, for every number of vertices `m`, a generator matrix of
`U.sideAt m 0` rows and `U.sideAt m 1` columns, each entry a fixed function of
at most one adjacency bit whose position is a term in `m` and the entry's
position, such that two simple graphs are isomorphic iff the codes spanned by
the rows of their matrices are permutation equivalent. The sizes are
polynomial in `m` (`UniformProjection.polyBounded_sideAt`).

Without the projection constraint the iff alone would be met by an encoder
chosen on isomorphism classes (`Assay.iff_comp_isoClassRep`); no projection
factors through isomorphism classes
(`Assay.UniformProjection.not_iff_of_isoInvariant`). -/
def GIReducesToLinearCE (F : Type*) [Field F] : Prop :=
  ∃ U : UniformProjection 2,
    ∀ (m : ℕ) (G₁ G₂ : SimpleGraph (Fin m)),
      Nonempty (G₁ ≃g G₂) ↔
        ArePermEquivalentLinear (spanRows (U.rows F m (adjBool G₁)))
          (spanRows (U.rows F m (adjBool G₂)))

end Assay
