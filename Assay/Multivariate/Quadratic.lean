/-
  Assay - machine-checked cryptographic reference specifications
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/hatter6822/Orbcrypt/blob/main/LICENSE
-/

module

public import Mathlib.Data.Matrix.Mul
public import Mathlib.LinearAlgebra.Span.Defs
public import Mathlib.Algebra.CharP.Two
import Mathlib.Tactic.Ring

/-!
# Quadratic systems and oil spaces

A multivariate quadratic map `P : Fⁿ → Fᵐ` is given by one matrix per output coordinate,
`P(x)ₖ = xᵀ Aₖ x` (`QuadSystem`, `QuadSystem.eval`). Its polar form
`P'(x, y)ₖ = xᵀ (Aₖ + Aₖᵀ) y` is bilinear and measures how far `P` is from additive:
`P(x + y) = P(x) + P(y) + P'(x, y)` (`QuadSystem.eval_add`).

An *oil space* of `P` is a subspace on which `P` vanishes (`QuadSystem.VanishesOn`). Then the
polar form vanishes on pairs of oil vectors, and moving a point by an oil vector changes `P`
by a linear function of that vector (`QuadSystem.eval_add_of_mem`). This is the trapdoor of
the oil-and-vinegar schemes (UOV, MAYO, QR-UOV, SNOVA): to find a preimage of `t`, fix a
vinegar point `v` and solve the *linear* system `P'(v, o) = t - P(v)` for an oil vector `o`
(`QuadSystem.eval_add_of_polar`).

Only the coordinate-wise value of a quadratic form matters, so a matrix may be replaced by
its upper-triangular form (`upper`, `dotProduct_upper_mulVec`), which is how the references
store public keys.
-/

@[expose] public section

namespace Assay.Multivariate

open Matrix

variable {F : Type*} [CommRing F]

/-- A system of quadratic forms in the variables `n`, one matrix per output coordinate in
`m`: the map `x ↦ (xᵀ Aₖ x)ₖ`. -/
abbrev QuadSystem (F n m : Type*) := m → Matrix n n F

namespace QuadSystem

variable {n m : Type*} [Fintype n]

/-- The value of the system at `x`: `(xᵀ Aₖ x)ₖ`. -/
def eval (P : QuadSystem F n m) (x : n → F) : m → F := fun k => x ⬝ᵥ (P k *ᵥ x)

/-- The polar form of the system: `(xᵀ (Aₖ + Aₖᵀ) y)ₖ`. -/
def polar (P : QuadSystem F n m) (x y : n → F) : m → F :=
  fun k => x ⬝ᵥ ((P k + (P k)ᵀ) *ᵥ y)

/-- `P(x + y) = P(x) + P(y) + P'(x, y)`. -/
theorem eval_add (P : QuadSystem F n m) (x y : n → F) :
    P.eval (x + y) = P.eval x + P.eval y + P.polar x y := by
  -- Expand both sides bilinearly; the cross terms are `xᵀ A y + yᵀ A x = xᵀ (A + Aᵀ) y`.
  funext k
  simp only [eval, polar, Pi.add_apply, mulVec_add, dotProduct_add, add_dotProduct,
    add_mulVec, dotProduct_transpose_mulVec]
  ring

/-- The polar form is additive in its second argument. -/
theorem polar_add_right (P : QuadSystem F n m) (x y z : n → F) :
    P.polar x (y + z) = P.polar x y + P.polar x z := by
  funext k
  simp only [polar, mulVec_add, dotProduct_add, Pi.add_apply]

/-- The polar form is homogeneous in its second argument. -/
theorem polar_smul_right (P : QuadSystem F n m) (x y : n → F) (c : F) :
    P.polar x (c • y) = c • P.polar x y := by
  funext k
  simp only [polar, mulVec_smul, dotProduct_smul, Pi.smul_apply]

/-- The polar form is symmetric. -/
theorem polar_comm (P : QuadSystem F n m) (x y : n → F) : P.polar x y = P.polar y x := by
  funext k
  simp only [polar, add_mulVec, dotProduct_add, dotProduct_transpose_mulVec]
  ring

/-- The polar form as two bilinear terms: `(xᵀ Aₖ y + yᵀ Aₖ x)ₖ`. -/
theorem polar_eq_add (P : QuadSystem F n m) (x y : n → F) :
    P.polar x y = fun k => x ⬝ᵥ (P k *ᵥ y) + y ⬝ᵥ (P k *ᵥ x) := by
  funext k
  simp only [polar, add_mulVec, dotProduct_add, dotProduct_transpose_mulVec]

/-- The polar form as a linear map in its second argument. -/
def polarLinear (P : QuadSystem F n m) (x : n → F) : (n → F) →ₗ[F] (m → F) where
  toFun := P.polar x
  map_add' := P.polar_add_right x
  map_smul' c y := P.polar_smul_right x y c

/-- `polarLinear` applies as the polar form. -/
@[simp] theorem polarLinear_apply (P : QuadSystem F n m) (x y : n → F) :
    P.polarLinear x y = P.polar x y := rfl

/-- `P` vanishes on the subspace `O`: an oil space of `P`. -/
def VanishesOn (P : QuadSystem F n m) (O : Submodule F (n → F)) : Prop :=
  ∀ o ∈ O, P.eval o = 0

/-- On an oil space the polar form vanishes. -/
theorem polar_eq_zero_of_mem {P : QuadSystem F n m} {O : Submodule F (n → F)}
    (hP : P.VanishesOn O) {o o' : n → F} (ho : o ∈ O) (ho' : o' ∈ O) : P.polar o o' = 0 := by
  -- `0 = P(o + o') = P(o) + P(o') + P'(o, o') = P'(o, o')`.
  have h := P.eval_add o o'
  rw [hP _ (O.add_mem ho ho'), hP _ ho, hP _ ho', zero_add, zero_add] at h
  exact h.symm

/-- Moving a point by an oil vector changes `P` by the polar form: `P(x + o) = P(x) + P'(x, o)`. -/
theorem eval_add_of_mem {P : QuadSystem F n m} {O : Submodule F (n → F)} (hP : P.VanishesOn O)
    (x : n → F) {o : n → F} (ho : o ∈ O) : P.eval (x + o) = P.eval x + P.polar x o := by
  rw [P.eval_add, hP _ ho, add_zero]

/-- The oil-and-vinegar trapdoor: if the oil vector `o` solves the linear system
`P'(v, o) = t - P(v)`, then `v + o` is a preimage of `t`. -/
theorem eval_add_of_polar {P : QuadSystem F n m} {O : Submodule F (n → F)}
    (hP : P.VanishesOn O) (v : n → F) {o : n → F} (ho : o ∈ O) {t : m → F}
    (h : P.polar v o = t - P.eval v) : P.eval (v + o) = t := by
  rw [eval_add_of_mem hP v ho, h, add_sub_cancel]

end QuadSystem

/-! ## Upper-triangular forms -/

section Upper

variable {n : Type*} [Fintype n] [LinearOrder n]

/-- The upper-triangular matrix of the same quadratic form: `Aᵢⱼ + Aⱼᵢ` above the
diagonal, `Aᵢᵢ` on it, zero below. -/
def upper (A : Matrix n n F) : Matrix n n F :=
  fun i j => if i < j then A i j + A j i else if i = j then A i i else 0

/-- A matrix and its upper-triangular form define the same quadratic form. -/
theorem dotProduct_upper_mulVec (A : Matrix n n F) (x : n → F) :
    x ⬝ᵥ (upper A *ᵥ x) = x ⬝ᵥ (A *ᵥ x) := by
  -- Both sides are double sums. Write `f i j = xᵢ Aᵢⱼ xⱼ`: the left side is
  -- `Σ_{i<j} (f i j + f j i) + Σ_{i=j} f i j`; swapping the indices of `Σ_{i<j} f j i` gives
  -- `Σ_{j<i} f i j`, and the three parts make up `Σ f`.
  set f : n → n → F := fun i j => x i * (A i j * x j) with hf
  have lhs : x ⬝ᵥ (upper A *ᵥ x) = ∑ i, ∑ j, ((if i < j then f i j else 0) +
      (if i < j then f j i else 0) + (if i = j then f i j else 0)) := by
    simp only [dotProduct, mulVec, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    unfold upper
    rcases lt_trichotomy i j with h | h | h
    · simp only [h, ne_of_lt h, ite_true, ite_false, hf]; ring
    · subst h; simp [hf]
    · simp [not_lt_of_gt h, ne_of_gt h]
  have rhs : x ⬝ᵥ (A *ᵥ x) = ∑ i, ∑ j, ((if i < j then f i j else 0) +
      (if j < i then f i j else 0) + (if i = j then f i j else 0)) := by
    simp only [dotProduct, mulVec, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rcases lt_trichotomy i j with h | h | h
    · simp [h, not_lt_of_gt h, ne_of_lt h, hf]
    · subst h; simp [hf]
    · simp [h, not_lt_of_gt h, ne_of_gt h, hf]
  have swap : (∑ i, ∑ j, if i < j then f j i else 0) = ∑ i, ∑ j, if j < i then f i j else 0 :=
    Finset.sum_comm
  rw [lhs, rhs]
  simp only [Finset.sum_add_distrib, swap]

end Upper

end Assay.Multivariate
