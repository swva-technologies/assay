/-
  Assay - machine-checked cryptographic reference specifications
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/hatter6822/Orbcrypt/blob/main/LICENSE
-/

module

public import Mathlib.Logic.Equiv.Fintype
public import Assay.Hardness.LinearCode

@[expose] public section

/-!
# Padding codes with zero coordinates

`padCode f` lays a code out along an injection `f : ι ↪ κ` of coordinates:
coordinate `f i` carries coordinate `i`, every other coordinate is `0`.
Padding preserves and reflects permutation and monomial equivalence, so a
reduction may emit a code with coordinates that are always zero, such as
the private coordinates of the unused rows of a uniform layout.

## Main definitions

* `Assay.padCode f` — extension by zero along `f`, a linear map.
* `Assay.codeSupport C` — the coordinates on which some codeword is non-zero.

## Main results

* `arePermEquivalentLinear_padCode_iff`, `areMonomialEquivalentLinear_padCode_iff`.
* `exists_map_monoCode_of_padCode`: a monomial map between padded codes
  restricts to one between the codes, following the given permutation on
  the support of the first code.
-/

namespace Assay

variable {F : Type*} [Field F] {ι κ : Type*}

open Classical in
/-- Extension by zero along an injection: coordinate `f i` of `padCode f x`
is `x i`, the coordinates outside the range of `f` are `0`. -/
noncomputable def padCode (f : ι ↪ κ) : (ι → F) →ₗ[F] (κ → F) where
  toFun x := Function.extend f x 0
  map_add' x y := by
    ext k
    by_cases hk : ∃ i, f i = k
    · obtain ⟨i, rfl⟩ := hk
      simp [f.injective.extend_apply]
    · simp [Function.extend_apply' _ _ _ hk]
  map_smul' c x := by
    ext k
    by_cases hk : ∃ i, f i = k
    · obtain ⟨i, rfl⟩ := hk
      simp [f.injective.extend_apply]
    · simp [Function.extend_apply' _ _ _ hk]

/-- Coordinate `f i` of the padded word is coordinate `i`. -/
@[simp] theorem padCode_apply_image (f : ι ↪ κ) (x : ι → F) (i : ι) :
    padCode f x (f i) = x i :=
  f.injective.extend_apply _ _ _

/-- Coordinates outside the range of `f` are `0`. -/
theorem padCode_apply_of_notMem_range (f : ι ↪ κ) (x : ι → F) {k : κ}
    (hk : ∀ i, f i ≠ k) : padCode f x k = 0 :=
  Function.extend_apply' _ _ _ fun ⟨i, hi⟩ => hk i hi

/-- Padding loses nothing. -/
theorem padCode_injective (f : ι ↪ κ) : Function.Injective (padCode (F := F) f) := by
  intro x y h
  funext i
  simpa using congrFun h (f i)

/-- A monomial map of the padded coordinates that extends one of the original
coordinates commutes with padding. -/
theorem monoCode_viaFintypeEmbedding_comp_padCode [Fintype ι] [DecidableEq κ] (f : ι ↪ κ)
    (π : Equiv.Perm ι) (d : ι → Fˣ) :
    (monoCode (π.viaFintypeEmbedding f) (Function.extend f d 1)).comp (padCode f) =
      (padCode f).comp (monoCode π d : (ι → F) →ₗ[F] (ι → F)) := by
  ext x k
  simp only [LinearMap.comp_apply, monoCode_apply]
  by_cases hk : ∃ i, f i = k
  · obtain ⟨i, rfl⟩ := hk
    have h : (π.viaFintypeEmbedding f).symm (f i) = f (π.symm i) := by
      rw [Equiv.symm_apply_eq, Equiv.Perm.viaFintypeEmbedding_apply_image, Equiv.apply_symm_apply]
    rw [h, padCode_apply_image, padCode_apply_image, monoCode_apply, f.injective.extend_apply]
  · have hk' : ∀ i, f i ≠ k := fun i hi => hk ⟨i, hi⟩
    have h : (π.viaFintypeEmbedding f).symm k = k := by
      rw [Equiv.symm_apply_eq, Equiv.Perm.viaFintypeEmbedding_apply_notMem_range]
      rintro ⟨i, hi⟩; exact hk' i hi
    rw [h, padCode_apply_of_notMem_range f _ hk', padCode_apply_of_notMem_range f _ hk', mul_zero]

/-- Padding preserves monomial equivalence. -/
theorem AreMonomialEquivalentLinear.padCode [Fintype ι] (f : ι ↪ κ)
    {C₁ C₂ : Submodule F (ι → F)} (h : AreMonomialEquivalentLinear C₁ C₂) :
    AreMonomialEquivalentLinear (C₁.map (padCode f)) (C₂.map (padCode f)) := by
  classical
  obtain ⟨π, d, rfl⟩ := h
  refine ⟨π.viaFintypeEmbedding f, Function.extend f d 1, ?_⟩
  rw [← Submodule.map_comp, monoCode_viaFintypeEmbedding_comp_padCode, Submodule.map_comp]

/-- Padding preserves permutation equivalence. -/
theorem ArePermEquivalentLinear.padCode [Fintype ι] (f : ι ↪ κ)
    {C₁ C₂ : Submodule F (ι → F)} (h : ArePermEquivalentLinear C₁ C₂) :
    ArePermEquivalentLinear (C₁.map (padCode f)) (C₂.map (padCode f)) := by
  classical
  obtain ⟨π, rfl⟩ := h
  refine ⟨π.viaFintypeEmbedding f, ?_⟩
  have h1 : Function.extend f (1 : ι → Fˣ) 1 = 1 := by
    funext k
    by_cases hk : ∃ i, f i = k
    · obtain ⟨i, rfl⟩ := hk; simp [f.injective.extend_apply]
    · simp [Function.extend_apply' _ _ _ hk]
  rw [← Submodule.map_comp, permCode_eq_monoCode, permCode_eq_monoCode, ← h1,
    monoCode_viaFintypeEmbedding_comp_padCode, Submodule.map_comp]

/-- The coordinates on which some codeword of `C` is non-zero. -/
def codeSupport (C : Submodule F (ι → F)) : Set ι := {i | ∃ x ∈ C, x i ≠ 0}

/-- Codewords vanish outside the support of the code. -/
theorem eq_zero_of_notMem_codeSupport {C : Submodule F (ι → F)} {x : ι → F} (hx : x ∈ C)
    {i : ι} (hi : i ∉ codeSupport C) : x i = 0 := by
  by_contra h
  exact hi ⟨x, hx, h⟩

/-- **Padding reflects monomial maps.** If a monomial map of the padded
coordinates carries the padded `C₁` onto the padded `C₂`, some monomial map
of the original coordinates, with the same scalars, carries `C₁` onto `C₂`:
it follows the given permutation on the support of `C₁` and is arbitrary on
the rest. -/
theorem exists_map_monoCode_of_padCode [Finite ι] (f : ι ↪ κ) {C₁ C₂ : Submodule F (ι → F)}
    (π : Equiv.Perm κ) (d : κ → Fˣ)
    (h : (C₁.map (padCode f)).map (monoCode π d) = C₂.map (padCode f)) :
    ∃ σ : Equiv.Perm ι, C₁.map (monoCode σ (fun i => d (f i))) = C₂ := by
  classical
  set T := codeSupport C₁
  -- The permutation keeps the support of `C₁` inside the range of `f`.
  have hrange : ∀ i ∈ T, ∃ j, f j = π (f i) := by
    rintro i ⟨x, hx, hxi⟩
    have hy : monoCode π d (padCode f x) ∈ C₂.map (padCode f) :=
      h ▸ Submodule.mem_map_of_mem (Submodule.mem_map_of_mem hx)
    obtain ⟨z, -, hz⟩ := hy
    by_contra hne
    push Not at hne
    have h1 := congrFun hz (π (f i))
    rw [padCode_apply_of_notMem_range f z hne] at h1
    simp only [monoCode_apply, Equiv.symm_apply_apply, padCode_apply_image] at h1
    exact hxi ((mul_eq_zero.1 h1.symm).resolve_left (Units.ne_zero _))
  let g : T → ι := fun i => (hrange i.1 i.2).choose
  have hg : ∀ i, f (g i) = π (f i.1) := fun i => (hrange i.1 i.2).choose_spec
  have hginj : Function.Injective g := by
    intro a b hab
    have := hg a
    rw [hab, hg b] at this
    exact Subtype.ext (f.injective (π.injective this)).symm
  let e : {i // i ∈ T} ≃ {j // j ∈ Set.range g} := Equiv.ofInjective g hginj
  let σ : Equiv.Perm ι := e.extendSubtype
  have hσ : ∀ i (hi : i ∈ T), σ i = g ⟨i, hi⟩ := fun i hi =>
    (e.extendSubtype_apply_of_mem i hi).trans rfl
  have key : ∀ x ∈ C₁, padCode f (monoCode σ (fun i => d (f i)) x) =
      monoCode π d (padCode f x) := by
    intro x hx
    funext k
    by_cases hk : ∃ j, f j = k
    · obtain ⟨j, rfl⟩ := hk
      simp only [padCode_apply_image, monoCode_apply]
      congr 1
      by_cases hi : σ.symm j ∈ T
      · have h1 : f j = π (f (σ.symm j)) := by
          rw [← hg ⟨_, hi⟩, ← hσ _ hi, Equiv.apply_symm_apply]
        rw [h1, Equiv.symm_apply_apply, padCode_apply_image]
      · rw [eq_zero_of_notMem_codeSupport hx hi]
        by_cases hk : ∃ i, f i = π.symm (f j)
        · obtain ⟨i, hi'⟩ := hk
          rw [← hi', padCode_apply_image]
          by_contra hxi
          have hiT : i ∈ T := ⟨x, hx, Ne.symm hxi⟩
          have : f (g ⟨i, hiT⟩) = f j := by rw [hg, hi', Equiv.apply_symm_apply]
          have hgj := f.injective this
          rw [← hσ i hiT, ← Equiv.eq_symm_apply] at hgj
          exact hi (hgj ▸ hiT)
        · exact (padCode_apply_of_notMem_range f x fun i hi' => hk ⟨i, hi'⟩).symm
    · have hk' : ∀ j, f j ≠ k := fun j hj => hk ⟨j, hj⟩
      rw [padCode_apply_of_notMem_range f _ hk', monoCode_apply]
      by_cases hk2 : ∃ i, f i = π.symm k
      · obtain ⟨i, hi⟩ := hk2
        rw [← hi, padCode_apply_image]
        by_contra hxi
        have hiT : i ∈ T := ⟨x, hx, fun h0 => hxi (by rw [h0, mul_zero])⟩
        exact hk' _ ((hg ⟨i, hiT⟩).trans (by rw [hi, Equiv.apply_symm_apply]))
      · rw [padCode_apply_of_notMem_range f x fun i hi => hk2 ⟨i, hi⟩, mul_zero]
  refine ⟨σ, Submodule.map_injective_of_injective (padCode_injective f) ?_⟩
  rw [← h, ← Submodule.map_comp, ← Submodule.map_comp]
  ext y
  simp only [Submodule.mem_map, LinearMap.comp_apply]
  constructor
  · rintro ⟨x, hx, rfl⟩; exact ⟨x, hx, (key x hx).symm⟩
  · rintro ⟨x, hx, rfl⟩; exact ⟨x, hx, key x hx⟩

/-- Padding preserves and reflects monomial equivalence. -/
theorem areMonomialEquivalentLinear_padCode_iff [Fintype ι] (f : ι ↪ κ)
    (C₁ C₂ : Submodule F (ι → F)) :
    AreMonomialEquivalentLinear (C₁.map (padCode f)) (C₂.map (padCode f)) ↔
      AreMonomialEquivalentLinear C₁ C₂ := by
  refine ⟨fun ⟨π, d, h⟩ => ?_, fun h => h.padCode f⟩
  obtain ⟨σ, hσ⟩ := exists_map_monoCode_of_padCode f π d h
  exact ⟨σ, _, hσ⟩

/-- Padding preserves and reflects permutation equivalence. -/
theorem arePermEquivalentLinear_padCode_iff [Fintype ι] (f : ι ↪ κ)
    (C₁ C₂ : Submodule F (ι → F)) :
    ArePermEquivalentLinear (C₁.map (padCode f)) (C₂.map (padCode f)) ↔
      ArePermEquivalentLinear C₁ C₂ := by
  refine ⟨fun ⟨π, h⟩ => ?_, fun h => h.padCode f⟩
  rw [permCode_eq_monoCode] at h
  obtain ⟨σ, hσ⟩ := exists_map_monoCode_of_padCode f π 1 h
  exact ⟨σ, by rw [permCode_eq_monoCode]; exact hσ⟩

end Assay
