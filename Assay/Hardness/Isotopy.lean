/-
  Assay - machine-checked cryptographic reference specifications
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/hatter6822/Orbcrypt/blob/main/LICENSE
-/

module

public import Mathlib.Algebra.Algebra.Equiv

@[expose] public section

/-!
# Isotopic unital algebras are isomorphic

An *isotopy* between `K`-algebras `A` and `B` is a triple of linear
bijections `f g h : A ≃ₗ[K] B` with `f x * g y = h (x * y)` for all `x, y`.
For unital associative algebras an isotopy yields an algebra isomorphism
(Albert): with `u = f 1` and `v = g 1`, both units,
`φ x = u⁻¹ * h x * v⁻¹` is multiplicative and unital.

This is the algebraic core of the reverse direction of the Grochow–Qiao
reduction: a `GL³` isomorphism between structure tensors is an isotopy
between the underlying algebras (plan § 6.2,
`docs/planning/PLAN_2026-12_REDUCTIONS_AND_GA_SIGNATURES.md`).

## Main results

* `Assay.IsIsotopy` — the isotopy relation for a triple of linear
  equivalences.
* `Assay.IsIsotopy.algEquiv` — the algebra isomorphism it induces.
* `Assay.nonempty_algEquiv_of_isotopy`.

## References

* A. A. Albert, *Non-associative algebras I: fundamental concepts and
  isotopy*, Ann. of Math. 43 (1942).
-/

namespace Assay

variable {K A B : Type*} [CommSemiring K] [Ring A] [Ring B] [Algebra K A] [Algebra K B]

/-- `(f, g, h)` is an isotopy from `A` to `B`: `f x * g y = h (x * y)`. -/
def IsIsotopy (f g h : A ≃ₗ[K] B) : Prop :=
  ∀ x y, f x * g y = h (x * y)

namespace IsIsotopy

variable {f g h : A ≃ₗ[K] B} (hiso : IsIsotopy f g h)
include hiso

/-- Setting `y = 1`: `f x * g 1 = h x`. -/
theorem mul_right_one (x : A) : f x * g 1 = h x := by
  simpa using hiso x 1

/-- Setting `x = 1`: `f 1 * g y = h y`. -/
theorem mul_left_one (y : A) : f 1 * g y = h y := by
  simpa using hiso 1 y

/-- `g 1` is a unit of `B`. -/
theorem isUnit_right : IsUnit (g 1) := by
  -- Strategy: `w := f (h⁻¹ 1)` is a left inverse; right multiplication by
  -- `g 1` is injective (it is `h ∘ f⁻¹`), which upgrades it to a two-sided
  -- inverse.
  set v := g 1
  have hinj : ∀ a b : B, a * v = b * v → a = b := by
    intro a b hab
    rw [← f.apply_symm_apply a, ← f.apply_symm_apply b,
      hiso.mul_right_one, hiso.mul_right_one] at hab
    simpa using hab
  set w := f (h.symm 1)
  have hwv : w * v = 1 := by
    rw [hiso.mul_right_one, LinearEquiv.apply_symm_apply]
  have hvw : v * w = 1 := hinj _ _ (by rw [mul_assoc, hwv, mul_one, one_mul])
  exact ⟨⟨v, w, hvw, hwv⟩, rfl⟩

/-- `f 1` is a unit of `B`. -/
theorem isUnit_left : IsUnit (f 1) := by
  -- Symmetric to `isUnit_right`, with left multiplication `h ∘ g⁻¹`.
  set u := f 1
  have hinj : ∀ a b : B, u * a = u * b → a = b := by
    intro a b hab
    rw [← g.apply_symm_apply a, ← g.apply_symm_apply b,
      hiso.mul_left_one, hiso.mul_left_one] at hab
    simpa using hab
  set w := g (h.symm 1)
  have huw : u * w = 1 := by
    rw [hiso.mul_left_one, LinearEquiv.apply_symm_apply]
  have hwu : w * u = 1 := hinj _ _ (by rw [← mul_assoc, huw, mul_one, one_mul])
  exact ⟨⟨u, w, huw, hwu⟩, rfl⟩

/-- The algebra isomorphism induced by an isotopy:
`x ↦ (f 1)⁻¹ * h x * (g 1)⁻¹`. -/
noncomputable def algEquiv : A ≃ₐ[K] B :=
  let U := hiso.isUnit_left.unit
  let V := hiso.isUnit_right.unit
  let e : B ≃ₗ[K] B :=
    { toFun := fun b => ↑U⁻¹ * b * ↑V⁻¹
      invFun := fun b => ↑U * b * ↑V
      map_add' := fun a b => by simp [mul_add, add_mul]
      map_smul' := fun c b => by simp
      left_inv := fun b => by simp [mul_assoc]
      right_inv := fun b => by simp [mul_assoc] }
  AlgEquiv.ofLinearEquiv (h.trans e)
    (by
      -- `h 1 = f 1 * g 1 = U * V`.
      have h1 : h 1 = ↑U * ↑V := (hiso.mul_right_one 1).symm
      simp [e, h1, mul_assoc])
    (by
      -- `f x = h x * V⁻¹` and `g y = U⁻¹ * h y`.
      intro x y
      have hf : f x = h x * ↑V⁻¹ := by
        rw [← hiso.mul_right_one x, mul_assoc]
        simp [V]
      have hg : g y = ↑U⁻¹ * h y := by
        rw [← hiso.mul_left_one y, ← mul_assoc]
        simp [U]
      simp only [LinearEquiv.trans_apply, LinearEquiv.coe_mk, LinearMap.coe_mk,
        AddHom.coe_mk, e]
      rw [← hiso x y, hf, hg]
      simp only [mul_assoc])

/-- The formula for `algEquiv`. -/
theorem algEquiv_apply (x : A) :
    hiso.algEquiv x = ↑hiso.isUnit_left.unit⁻¹ * h x * ↑hiso.isUnit_right.unit⁻¹ :=
  rfl

end IsIsotopy

/-- **Albert.** Isotopic unital associative algebras are isomorphic. -/
theorem nonempty_algEquiv_of_isotopy {f g h : A ≃ₗ[K] B} (hiso : IsIsotopy f g h) :
    Nonempty (A ≃ₐ[K] B) :=
  ⟨hiso.algEquiv⟩

end Assay
