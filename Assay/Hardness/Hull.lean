/-
  Assay - machine-checked cryptographic reference specifications
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/hatter6822/Orbcrypt/blob/main/LICENSE
-/

module

public import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.LinearAlgebra.Projection
public import Assay.Hardness.LinearCode

/-!
# Weak keys for code equivalence: codes with a trivial hull

The *hull* of a linear code `C ⊆ F^ι` is `C ∩ C^⊥`, its intersection with its dual for the
standard dot product. When the hull is trivial, `C` and `C^⊥` are complementary, and the
projection `P_C` onto `C` along `C^⊥` depends only on the code. Coordinate permutations
preserve the dot product, so they carry `P_C` to `P_{π C} = π P_C π⁻¹`. Conversely the code is
the range of its projection. So for codes with trivial hulls, permutation equivalence is
exactly conjugacy of the projection matrices by a permutation (`hullProjection`,
`arePermEquivalentLinear_iff_of_hull_eq_bot`): an isomorphism problem for complete
edge-weighted digraphs on the coordinates, where invariant refinement (the idea behind
Sendrier's support-splitting algorithm) is effective in practice. Such codes are *weak keys*
for permutation code equivalence; random codes have a trivial hull with probability about
`1 - 1/q`.

The argument uses only that the map preserves the dot product (`IsDotIsometry`), so it covers
monomial maps whose scalars square to `1` (`isDotIsometry_monoCode`): signed permutations.
Monomial maps with other scalars do not preserve the hull, which is why monomial code
equivalence with uniformly random scalars (as in LESS) is not reduced by this argument.

The hull is trivial exactly when `G Gᵀ` is invertible for a generator matrix `G` with
independent rows (`hull_spanRows_eq_bot_iff`): a key check computable by elimination.

This is a worst-case statement about a subclass of instances. It says nothing about the
average-case hardness of code equivalence on any other key distribution.

## Main definitions

* `Assay.dualCode C`, `Assay.hull C` — the dual code and the hull.
* `Assay.IsDotIsometry f` — a linear equivalence preserving the dot product.
* `Assay.hullProjection C h` — the projection onto `C` along `C^⊥`, for a trivial hull.

## Main results

* `Assay.dualCode_map_of_isDotIsometry`, `hull_map_of_isDotIsometry` — isometries carry dual
  codes and hulls.
* `Assay.hullProjection_map` — `P_{f C} = f ∘ P_C ∘ f⁻¹`.
* `Assay.map_eq_iff_hullProjection` — for trivial-hull codes, an isometry carries `C` to `C'`
  exactly when it conjugates `P_C` to `P_{C'}`.
* `Assay.arePermEquivalentLinear_iff_of_hull_eq_bot` — permutation equivalence of trivial-hull
  codes is permutation conjugacy of the projection matrices.
* `Assay.hull_spanRows_eq_bot_iff` — the hull is trivial iff `G Gᵀ` is invertible.
-/

@[expose] public section

namespace Assay

open Matrix Submodule LinearMap

variable {F : Type*} [Field F] {ι : Type*} [Fintype ι]

/-- The dot product as a bilinear form on `F^ι`. -/
abbrev dotForm : LinearMap.BilinForm F (ι → F) := dotProductBilin F F

omit [Fintype ι] in
/-- The dot-product form evaluates to the dot product. -/
theorem dotForm_apply [Fintype ι] (x y : ι → F) : (dotForm : LinearMap.BilinForm F (ι → F)) x y = x ⬝ᵥ y :=
  rfl

/-- The dot product is reflexive: `x ⬝ᵥ y = 0` gives `y ⬝ᵥ x = 0`. -/
theorem isRefl_dotForm : (dotForm : LinearMap.BilinForm F (ι → F)).IsRefl := by
  intro x y h
  simpa [dotProduct_comm] using h

/-- The dual code: the vectors orthogonal to every codeword. -/
def dualCode (C : Submodule F (ι → F)) : Submodule F (ι → F) :=
  (dotForm : LinearMap.BilinForm F (ι → F)).orthogonal C

/-- A vector is in the dual code exactly when it is orthogonal to every codeword. -/
theorem mem_dualCode {C : Submodule F (ι → F)} {x : ι → F} :
    x ∈ dualCode C ↔ ∀ c ∈ C, c ⬝ᵥ x = 0 :=
  Iff.rfl

/-- The hull: the codewords orthogonal to the whole code. -/
def hull (C : Submodule F (ι → F)) : Submodule F (ι → F) := C ⊓ dualCode C

/-- A code with a trivial hull is complementary to its dual. -/
theorem isCompl_dualCode {C : Submodule F (ι → F)} (h : hull C = ⊥) : IsCompl C (dualCode C) :=
  (LinearMap.BilinForm.isCompl_orthogonal_iff_disjoint isRefl_dotForm).mpr
    (disjoint_iff.mpr h)

/-- A linear equivalence of `F^ι` preserving the dot product. -/
def IsDotIsometry (f : (ι → F) ≃ₗ[F] (ι → F)) : Prop := ∀ x y, f x ⬝ᵥ f y = x ⬝ᵥ y

/-- The inverse of an isometry is an isometry. -/
theorem IsDotIsometry.symm {f : (ι → F) ≃ₗ[F] (ι → F)} (hf : IsDotIsometry f) :
    IsDotIsometry f.symm := fun x y => by
  rw [← hf, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]

/-- **An isometry carries the dual code** of `C` to the dual code of its image. -/
theorem dualCode_map_of_isDotIsometry {f : (ι → F) ≃ₗ[F] (ι → F)} (hf : IsDotIsometry f)
    (C : Submodule F (ι → F)) :
    dualCode (C.map (f : (ι → F) →ₗ[F] (ι → F))) = (dualCode C).map (f : (ι → F) →ₗ[F] (ι → F)) := by
  -- `x ⊥ f C` iff `f⁻¹ x ⊥ C`, because `f c ⬝ x = c ⬝ f⁻¹ x`.
  ext x
  rw [Submodule.mem_map_equiv, mem_dualCode, mem_dualCode]
  constructor
  · intro h c hc
    rw [← hf, LinearEquiv.apply_symm_apply]
    exact h _ ⟨c, hc, rfl⟩
  · rintro h _ ⟨c, hc, rfl⟩
    rw [← h c hc, ← hf.symm]
    simp

/-- An isometry carries the hull of `C` to the hull of its image. -/
theorem hull_map_of_isDotIsometry {f : (ι → F) ≃ₗ[F] (ι → F)} (hf : IsDotIsometry f)
    (C : Submodule F (ι → F)) :
    hull (C.map (f : (ι → F) →ₗ[F] (ι → F))) = (hull C).map (f : (ι → F) →ₗ[F] (ι → F)) := by
  rw [hull, hull, dualCode_map_of_isDotIsometry hf, Submodule.map_inf _ f.injective]

/-- An isometry preserves triviality of the hull. -/
theorem hull_map_eq_bot_iff {f : (ι → F) ≃ₗ[F] (ι → F)} (hf : IsDotIsometry f)
    (C : Submodule F (ι → F)) :
    hull (C.map (f : (ι → F) →ₗ[F] (ι → F))) = ⊥ ↔ hull C = ⊥ := by
  rw [hull_map_of_isDotIsometry hf, Submodule.map_eq_bot_iff]

/-! ## The projection onto a code along its dual -/

omit [Fintype ι] in
/-- The projection onto `p` along `q` is the unique `y ∈ p` with `x - y ∈ q`. -/
theorem projection_eq_of_mem {p q : Submodule F (ι → F)} (hpq : IsCompl p q) {x y : ι → F}
    (hy : y ∈ p) (hxy : x - y ∈ q) : p.projection q hpq x = y := by
  have hx : x = y + (x - y) := by abel
  rw [hx, map_add, Submodule.projection_apply_of_mem_left hpq hy,
    Submodule.projection_apply_of_mem_right hpq hxy, add_zero]

omit [Fintype ι] in
/-- `x` minus its projection onto `p` along `q` lies in `q`. -/
theorem sub_projection_mem {p q : Submodule F (ι → F)} (hpq : IsCompl p q) (x : ι → F) :
    x - p.projection q hpq x ∈ q := by
  rw [← Submodule.projection_apply_eq_zero_iff hpq, map_sub,
    Submodule.projection_apply_of_mem_left hpq (Submodule.projection_apply_mem _ _), sub_self]

/-- **The hull projection**: for a code with a trivial hull, the projection onto `C` along its
dual `C^⊥`. It depends only on the code. -/
noncomputable def hullProjection (C : Submodule F (ι → F)) (h : hull C = ⊥) :
    (ι → F) →ₗ[F] (ι → F) :=
  C.projection (dualCode C) (isCompl_dualCode h)

/-- The code is the range of its hull projection. -/
theorem range_hullProjection (C : Submodule F (ι → F)) (h : hull C = ⊥) :
    LinearMap.range (hullProjection C h) = C :=
  Submodule.range_projection _

/-- **Isometries conjugate hull projections**: `P_{f C} = f ∘ P_C ∘ f⁻¹`. -/
theorem hullProjection_map {f : (ι → F) ≃ₗ[F] (ι → F)} (hf : IsDotIsometry f)
    {C : Submodule F (ι → F)} (h : hull C = ⊥) (h' : hull (C.map (f : (ι → F) →ₗ[F] (ι → F))) = ⊥)
    (x : ι → F) :
    hullProjection (C.map (f : (ι → F) →ₗ[F] (ι → F))) h' x =
      f (hullProjection C h (f.symm x)) := by
  -- `f (P_C (f⁻¹ x))` is in `f C`, and `x` minus it is `f` of a vector of `C^⊥`.
  refine projection_eq_of_mem _ (Submodule.mem_map_of_mem
    (Submodule.projection_apply_mem _ _)) ?_
  rw [dualCode_map_of_isDotIsometry hf]
  have hx : x - f (hullProjection C h (f.symm x)) =
      f (f.symm x - hullProjection C h (f.symm x)) := by
    rw [map_sub, LinearEquiv.apply_symm_apply]
  rw [hx]
  exact Submodule.mem_map_of_mem (sub_projection_mem _ _)

/-- **For trivial-hull codes, an isometry carries `C` onto `C'` exactly when it conjugates their
hull projections.** -/
theorem map_eq_iff_hullProjection {f : (ι → F) ≃ₗ[F] (ι → F)} (hf : IsDotIsometry f)
    {C C' : Submodule F (ι → F)} (h : hull C = ⊥) (h' : hull C' = ⊥) :
    C.map (f : (ι → F) →ₗ[F] (ι → F)) = C' ↔
      ∀ x, hullProjection C' h' x = f (hullProjection C h (f.symm x)) := by
  -- Forward: `hullProjection_map`. Backward: both codes are ranges of their projections.
  constructor
  · rintro rfl x
    exact hullProjection_map hf h h' x
  · intro hP
    have heq : hullProjection C' h' =
        (f : (ι → F) →ₗ[F] (ι → F)) ∘ₗ hullProjection C h ∘ₗ (f.symm : (ι → F) →ₗ[F] (ι → F)) :=
      LinearMap.ext hP
    rw [← range_hullProjection C' h', heq, LinearMap.range_comp,
      LinearMap.range_comp_of_range_eq_top _ (LinearEquiv.range f.symm), range_hullProjection]

/-! ## Permutations and signed permutations -/

/-- `permCode π` as a linear equivalence. -/
noncomputable def permEquiv (π : Equiv.Perm ι) : (ι → F) ≃ₗ[F] (ι → F) :=
  LinearEquiv.ofInjectiveEndo (permCode π) fun x y hxy => by
    simpa using congrArg (permCode π⁻¹) hxy

/-- As a linear map, `permEquiv π` is the coordinate permutation `permCode π`. -/
@[simp] theorem coe_permEquiv (π : Equiv.Perm ι) :
    ((permEquiv π : (ι → F) ≃ₗ[F] (ι → F)) : (ι → F) →ₗ[F] (ι → F)) = permCode π :=
  rfl

/-- `permEquiv π` applies the coordinate permutation `permCode π`. -/
@[simp] theorem permEquiv_apply (π : Equiv.Perm ι) (x : ι → F) :
    permEquiv π x = permCode π x :=
  rfl

/-- The inverse of `permEquiv π` is `permCode π⁻¹`. -/
theorem permEquiv_symm_apply (π : Equiv.Perm ι) (x : ι → F) :
    (permEquiv π).symm x = permCode π⁻¹ x := by
  rw [LinearEquiv.symm_apply_eq, permEquiv_apply, permCode_permCode_inv]

/-- **Coordinate permutations preserve the dot product.** -/
theorem isDotIsometry_permEquiv (π : Equiv.Perm ι) :
    IsDotIsometry (permEquiv π : (ι → F) ≃ₗ[F] (ι → F)) := fun x y => by
  simp only [permEquiv_apply, dotProduct, permCode_apply]
  exact Fintype.sum_equiv π.symm _ _ fun _ => rfl

/-- A monomial map whose scalars square to `1` (a signed permutation) as a linear
equivalence. -/
noncomputable def monoEquiv (π : Equiv.Perm ι) (d : ι → Fˣ) : (ι → F) ≃ₗ[F] (ι → F) :=
  LinearEquiv.ofInjectiveEndo (monoCode π d) fun x y hxy => by
    have h := congrArg (monoCode π⁻¹ (fun i => (d (π i))⁻¹)) hxy
    simpa only [← LinearMap.comp_apply, monoCode_inv_comp, LinearMap.id_apply] using h

/-- As a linear map, `monoEquiv π d` is the monomial map `monoCode π d`. -/
@[simp] theorem coe_monoEquiv (π : Equiv.Perm ι) (d : ι → Fˣ) :
    ((monoEquiv π d : (ι → F) ≃ₗ[F] (ι → F)) : (ι → F) →ₗ[F] (ι → F)) = monoCode π d :=
  rfl

/-- `monoEquiv π d` applies the monomial map `monoCode π d`. -/
@[simp] theorem monoEquiv_apply (π : Equiv.Perm ι) (d : ι → Fˣ) (x : ι → F) :
    monoEquiv π d x = monoCode π d x :=
  rfl

/-- **Signed permutations preserve the dot product**: a monomial map whose scalars all
square to `1`. -/
theorem isDotIsometry_monoEquiv (π : Equiv.Perm ι) {d : ι → Fˣ} (hd : ∀ i, d i * d i = 1) :
    IsDotIsometry (monoEquiv π d : (ι → F) ≃ₗ[F] (ι → F)) := fun x y => by
  simp only [monoEquiv_apply, dotProduct, monoCode_apply]
  refine Fintype.sum_equiv π.symm _ _ fun i => ?_
  have h : (d i : F) * d i = 1 := by rw [← Units.val_mul, hd i, Units.val_one]
  calc (d i : F) * x (π.symm i) * ((d i : F) * y (π.symm i))
      = ((d i : F) * d i) * (x (π.symm i) * y (π.symm i)) := by ring
    _ = x (π.symm i) * y (π.symm i) := by rw [h, one_mul]

variable [DecidableEq ι]

/-- **Permutation equivalence of trivial-hull codes is permutation conjugacy of their hull
projections.** Two codes with trivial hulls are permutation equivalent exactly when some
permutation `π` of the coordinates satisfies `P_{C'}[π i, π j] = P_C[i, j]` for the matrices
of their hull projections: an isomorphism of complete edge-weighted digraphs on the
coordinates. -/
theorem arePermEquivalentLinear_iff_of_hull_eq_bot {C C' : Submodule F (ι → F)}
    (h : hull C = ⊥) (h' : hull C' = ⊥) :
    ArePermEquivalentLinear C C' ↔ ∃ π : Equiv.Perm ι, ∀ i j,
      LinearMap.toMatrix' (hullProjection C' h') (π i) (π j) =
        LinearMap.toMatrix' (hullProjection C h) i j := by
  -- Each side is, for some `π`, the conjugacy `P_{C'} = π ∘ P_C ∘ π⁻¹`, read on the unit
  -- vectors `e_j`, which `π` moves to `e_{π j}`.
  have hsingle : ∀ (π : Equiv.Perm ι) (j : ι),
      permCode π⁻¹ (Pi.single (π j) (1 : F)) = Pi.single j 1 := fun π j => by
    ext k
    simp [Equiv.Perm.inv_def, Pi.single_apply, π.injective.eq_iff]
  refine exists_congr fun π => ?_
  rw [show C.map (permCode π) = C.map ((permEquiv π : (ι → F) ≃ₗ[F] (ι → F)) :
      (ι → F) →ₗ[F] (ι → F)) from rfl,
    map_eq_iff_hullProjection (isDotIsometry_permEquiv π) h h']
  simp only [permEquiv_symm_apply]
  constructor
  · intro hP i j
    rw [LinearMap.toMatrix'_apply, LinearMap.toMatrix'_apply, hP, hsingle, permEquiv_apply,
      permCode_apply, Equiv.symm_apply_apply]
  · intro hM
    have heq : hullProjection C' h' = (permCode π : (ι → F) →ₗ[F] (ι → F)) ∘ₗ
        hullProjection C h ∘ₗ (permCode π⁻¹ : (ι → F) →ₗ[F] (ι → F)) := by
      refine LinearMap.toMatrix'.injective (Matrix.ext fun i j => ?_)
      obtain ⟨i, rfl⟩ := π.surjective i
      obtain ⟨j, rfl⟩ := π.surjective j
      rw [hM, LinearMap.toMatrix'_apply, LinearMap.toMatrix'_apply]
      simp [hsingle]
    intro x
    rw [heq]
    rfl

/-! ## A key check: the hull is trivial iff `G Gᵀ` is invertible -/

omit [DecidableEq ι] in
/-- A vector is orthogonal to the row space of `M` exactly when `M x = 0`. -/
theorem mem_dualCode_spanRows {κ : Type*} (M : Matrix κ ι F) (x : ι → F) :
    x ∈ dualCode (spanRows M) ↔ M *ᵥ x = 0 := by
  unfold spanRows
  rw [mem_dualCode]
  constructor
  · intro h
    funext r
    exact h _ (Submodule.subset_span ⟨r, rfl⟩)
  · intro h c hc
    induction hc using Submodule.span_induction with
    | mem c hc =>
      obtain ⟨r, rfl⟩ := hc
      exact congrFun h r
    | zero => exact zero_dotProduct x
    | add a b _ _ ha hb => rw [add_dotProduct, ha, hb, add_zero]
    | smul a c _ hc => rw [smul_dotProduct, hc, smul_zero]

omit [DecidableEq ι] in
/-- **The key check.** For a generator matrix `G` with independent rows, the code it spans has
a trivial hull exactly when `G Gᵀ` is invertible. -/
theorem hull_spanRows_eq_bot_iff {κ : Type*} [Fintype κ] [DecidableEq κ] (G : Matrix κ ι F)
    (hG : LinearIndependent F G.row) :
    hull (spanRows G) = ⊥ ↔ IsUnit (G * Gᵀ).det := by
  -- A hull vector is `a ᵥ* G` with `G (a ᵥ* G) = (G Gᵀ) a = 0`; `a ↦ a ᵥ* G` is injective.
  have hinj : Function.Injective G.vecMul := Matrix.vecMul_injective_iff.mpr hG
  have hrow : ∀ x, x ∈ spanRows G ↔ ∃ a, a ᵥ* G = x := fun x => by
    unfold spanRows
    rw [show Set.range G = Set.range G.row from rfl, ← range_vecMulLinear]
    rfl
  have hGG : ∀ a : κ → F, G *ᵥ (a ᵥ* G) = (G * Gᵀ) *ᵥ a := fun a => by
    rw [← Matrix.mulVec_transpose, Matrix.mulVec_mulVec]
  rw [← Matrix.isUnit_iff_isUnit_det, ← Matrix.mulVec_injective_iff_isUnit,
    show Function.Injective (G * Gᵀ).mulVec ↔ ∀ a, (G * Gᵀ) *ᵥ a = 0 → a = 0 from
      injective_iff_map_eq_zero (G * Gᵀ).mulVecLin, Submodule.eq_bot_iff]
  constructor
  · intro h a ha
    have hmem : a ᵥ* G ∈ hull (spanRows G) :=
      ⟨(hrow _).mpr ⟨a, rfl⟩, (mem_dualCode_spanRows G _).mpr (by rw [hGG]; exact ha)⟩
    refine hinj ?_
    show a ᵥ* G = 0 ᵥ* G
    rw [h _ hmem, Matrix.zero_vecMul]
  · rintro h x ⟨hx, hxd⟩
    obtain ⟨a, rfl⟩ := (hrow x).mp hx
    have hxd' : G *ᵥ (a ᵥ* G) = 0 := (mem_dualCode_spanRows G _).mp hxd
    rw [hGG] at hxd'
    rw [h a hxd', Matrix.zero_vecMul]

/-! ## How rarely monomial scalars are signs -/

omit [Fintype ι] [DecidableEq ι] in
/-- A unit squaring to `1` is `1` or `-1`. -/
theorem units_mul_self_eq_one_iff {u : Fˣ} : u * u = 1 ↔ u = 1 ∨ u = -1 := by
  rw [Units.ext_iff, Units.ext_iff, Units.ext_iff, Units.val_mul, Units.val_one, Units.val_neg,
    Units.val_one, mul_self_eq_one_iff]

/-- **At most `2^n` scalar vectors are signs.** So a uniformly random monomial map on `n`
coordinates of `F_q` is a signed permutation (the case `isDotIsometry_monoEquiv` covers) with
probability at most `(2 / (q - 1))^n`. -/
theorem card_signScalars_le [Fintype F] [DecidableEq F] :
    Fintype.card {d : ι → Fˣ // ∀ i, d i * d i = 1} ≤ 2 ^ Fintype.card ι := by
  -- Coordinatewise: each coordinate is one of the at most two square roots of `1`.
  have hsign : Fintype.card {u : Fˣ // u * u = 1} ≤ 2 := by
    calc Fintype.card {u : Fˣ // u * u = 1}
        ≤ ({1, -1} : Finset Fˣ).card := by
          rw [Fintype.card_subtype]
          exact Finset.card_le_card fun u hu => by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu
            simpa using units_mul_self_eq_one_iff.mp hu
      _ ≤ 2 := Finset.card_le_two
  rw [Fintype.card_congr (Equiv.subtypePiEquivPi (β := fun _ : ι => Fˣ)
    (p := fun (_ : ι) (u : Fˣ) => u * u = 1)), Fintype.card_pi]
  calc ∏ _ : ι, Fintype.card {u : Fˣ // u * u = 1} ≤ ∏ _ : ι, 2 :=
        Finset.prod_le_prod fun _ _ => hsign
    _ = 2 ^ Fintype.card ι := by rw [Finset.prod_const, Finset.card_univ]

end Assay
