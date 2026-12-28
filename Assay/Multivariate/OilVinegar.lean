/-
  Assay - machine-checked cryptographic reference specifications
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/hatter6822/Orbcrypt/blob/main/LICENSE
-/

module

public import Assay.Multivariate.Quadratic
public import Mathlib.Data.Matrix.Block
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Algebra.CharP.Two

/-!
# Oil-and-vinegar keys

The keys of UOV in the compact form the references use. The variables split into `v`
vinegar and `o` oil variables. The secret is a matrix `O : Matrix v o F`, whose oil space is
`{(O y, y)}` (`oilSpace`). The public key is, for each output coordinate, a block matrix
`[[P₁, P₂], [0, P₃]]` (`publicSystem`) with `P₁` and `P₂` free and
`P₃ = upper(Oᵀ P₁ O + Oᵀ P₂)`; in characteristic two this makes the public system vanish on
the oil space (`publicSystem_vanishesOn`), so it has a trapdoor.

Signing fixes a vinegar vector `x_v` and solves `(x_vᵀ Sₖ) y = tₖ - x_vᵀ P₁ₖ x_v` for `y`, with
`Sₖ = (P₁ₖ + P₁ₖᵀ) O + P₂ₖ` (`signMatrix`); the signature `(x_v + O y, y)` is a preimage of
`t` (`eval_signature`).
-/

@[expose] public section

namespace Assay.Multivariate

open Matrix

variable {F : Type*} [CommRing F] {v o m : Type*} [Fintype v] [Fintype o]

/-- The oil space of the secret `O : Matrix v o F`: the vectors `(O y, y)`. -/
def oilVector (O : Matrix v o F) (y : o → F) : v ⊕ o → F := Sum.elim (O *ᵥ y) y

/-- The oil space of the secret `O`, the range of `oilVector O`. -/
def oilSpace (O : Matrix v o F) : Submodule F (v ⊕ o → F) where
  carrier := Set.range (oilVector O)
  add_mem' := by
    rintro _ _ ⟨y, rfl⟩ ⟨z, rfl⟩
    exact ⟨y + z, by funext i; cases i <;> simp [oilVector, mulVec_add]⟩
  zero_mem' := ⟨0, by funext i; cases i <;> simp [oilVector]⟩
  smul_mem' c := by
    rintro _ ⟨y, rfl⟩
    exact ⟨c • y, by funext i; cases i <;> simp [oilVector, mulVec_smul]⟩

omit [Fintype v] in
/-- Every vector `(O y, y)` lies in the oil space of `O`. -/
theorem oilVector_mem (O : Matrix v o F) (y : o → F) : oilVector O y ∈ oilSpace O := ⟨y, rfl⟩

/-- The quadratic form of a block matrix at a vector `(a, b)`. -/
theorem dotProduct_fromBlocks_mulVec (A : Matrix v v F) (B : Matrix v o F) (D : Matrix o o F)
    (a : v → F) (b : o → F) :
    Sum.elim a b ⬝ᵥ (fromBlocks A B 0 D *ᵥ Sum.elim a b) =
      a ⬝ᵥ (A *ᵥ a) + a ⬝ᵥ (B *ᵥ b) + b ⬝ᵥ (D *ᵥ b) := by
  rw [fromBlocks_mulVec, sumElim_dotProduct_sumElim]
  simp only [Sum.elim_comp_inl, Sum.elim_comp_inr, zero_mulVec, zero_add, dotProduct_add,
    add_assoc]

variable [LinearOrder o]

/-- The block `P₃ = upper(Oᵀ P₁ O + Oᵀ P₂)` of the public key. -/
def publicP3 (O : Matrix v o F) (P1 : Matrix v v F) (P2 : Matrix v o F) : Matrix o o F :=
  upper (Oᵀ * P1 * O + Oᵀ * P2)

/-- The public system: `[[P₁ₖ, P₂ₖ], [0, P₃ₖ]]` for each output coordinate `k`. -/
def publicSystem (O : Matrix v o F) (P1 : m → Matrix v v F) (P2 : m → Matrix v o F) :
    QuadSystem F (v ⊕ o) m :=
  fun k => fromBlocks (P1 k) (P2 k) 0 (publicP3 O (P1 k) (P2 k))

/-- In characteristic two the public system vanishes on the oil space. -/
theorem publicSystem_vanishesOn [CharP F 2] (O : Matrix v o F) (P1 : m → Matrix v v F)
    (P2 : m → Matrix v o F) : (publicSystem O P1 P2).VanishesOn (oilSpace O) := by
  -- At `(O y, y)` the form is `(Oy)ᵀ P₁ (Oy) + (Oy)ᵀ P₂ y + yᵀ P₃ y`, and the last term equals
  -- the first two (`P₃` is the upper form of `Oᵀ P₁ O + Oᵀ P₂`): a sum `c + c = 0`.
  rintro _ ⟨y, rfl⟩
  funext k
  simp only [QuadSystem.eval, publicSystem, oilVector, dotProduct_fromBlocks_mulVec, publicP3,
    dotProduct_upper_mulVec, add_mulVec, dotProduct_add, Pi.zero_apply]
  have h1 : y ⬝ᵥ ((Oᵀ * P1 k * O) *ᵥ y) = (O *ᵥ y) ⬝ᵥ (P1 k *ᵥ (O *ᵥ y)) := by
    rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]
  have h2 : y ⬝ᵥ ((Oᵀ * P2 k) *ᵥ y) = (O *ᵥ y) ⬝ᵥ (P2 k *ᵥ y) := by
    rw [← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]
  rw [h1, h2]
  linear_combination CharTwo.add_self_eq_zero
    ((O *ᵥ y) ⬝ᵥ (P1 k *ᵥ (O *ᵥ y)) + (O *ᵥ y) ⬝ᵥ (P2 k *ᵥ y))

/-- The matrix `Sₖ = (P₁ₖ + P₁ₖᵀ) O + P₂ₖ` of the signing system. -/
def signMatrix (O : Matrix v o F) (P1 : m → Matrix v v F) (P2 : m → Matrix v o F) (k : m) :
    Matrix v o F :=
  (P1 k + (P1 k)ᵀ) * O + P2 k

/-- The signature `(x_v + O y, y)` of a vinegar vector `x_v` and an oil solution `y`. -/
def signature (O : Matrix v o F) (xv : v → F) (y : o → F) : v ⊕ o → F :=
  Sum.elim xv 0 + oilVector O y

/-- The value of the public system at a signature: the vinegar part's value plus the
linear system `(x_vᵀ Sₖ) y`. -/
theorem eval_signature [CharP F 2] (O : Matrix v o F) (P1 : m → Matrix v v F)
    (P2 : m → Matrix v o F) (xv : v → F) (y : o → F) :
    (publicSystem O P1 P2).eval (signature O xv y) =
      fun k => xv ⬝ᵥ (P1 k *ᵥ xv) + xv ⬝ᵥ (signMatrix O P1 P2 k *ᵥ y) := by
  -- Move by the oil vector (`eval_add_of_mem`); the vinegar point's value is `x_vᵀ P₁ x_v`,
  -- and the polar form at `((x_v, 0), (O y, y))` is `x_vᵀ ((P₁ + P₁ᵀ) O y + P₂ y)`.
  rw [signature, QuadSystem.eval_add_of_mem (publicSystem_vanishesOn O P1 P2) _
    (oilVector_mem O y)]
  funext k
  simp only [QuadSystem.eval, QuadSystem.polar, publicSystem, oilVector, Pi.add_apply,
    fromBlocks_transpose, fromBlocks_add, fromBlocks_mulVec, sumElim_dotProduct_sumElim,
    Sum.elim_comp_inl, Sum.elim_comp_inr, zero_mulVec, mulVec_zero, zero_dotProduct,
    add_zero, zero_add, signMatrix, add_mulVec, dotProduct_add, transpose_zero, ← mulVec_mulVec]

/-- The trapdoor in signing form: if `y` solves `(x_vᵀ Sₖ) y = tₖ - x_vᵀ P₁ₖ x_v` for every
`k`, the signature `(x_v + O y, y)` is a preimage of `t` under the public system. -/
theorem eval_signature_eq [CharP F 2] (O : Matrix v o F) (P1 : m → Matrix v v F)
    (P2 : m → Matrix v o F) (xv : v → F) (y : o → F) (t : m → F)
    (h : ∀ k, xv ⬝ᵥ (signMatrix O P1 P2 k *ᵥ y) = t k - xv ⬝ᵥ (P1 k *ᵥ xv)) :
    (publicSystem O P1 P2).eval (signature O xv y) = t := by
  rw [eval_signature]
  funext k
  rw [h k, add_sub_cancel]

/-- The trapdoor in signing form, block by block: if `y` solves
`(x_vᵀ Sₖ) y = x_vᵀ P₁ₖ x_v + tₖ` for every `k`, the blocks `[[P₁ₖ, P₂ₖ], [0, P₃ₖ]]` of the
public system at `(x_v + O y, y)` sum to `tₖ`. -/
theorem eval_signature_blocks_eq [CharP F 2] (O : Matrix v o F) (P1 : m → Matrix v v F)
    (P2 : m → Matrix v o F) (xv : v → F) (y : o → F) (t : m → F)
    (h : ∀ k, xv ⬝ᵥ (signMatrix O P1 P2 k *ᵥ y) = xv ⬝ᵥ (P1 k *ᵥ xv) + t k) (k : m) :
    (xv + O *ᵥ y) ⬝ᵥ (P1 k *ᵥ (xv + O *ᵥ y)) + (xv + O *ᵥ y) ⬝ᵥ (P2 k *ᵥ y) +
      y ⬝ᵥ (publicP3 O (P1 k) (P2 k) *ᵥ y) = t k := by
  -- In characteristic two `t - a = a + t`; the signature is `Sum.elim (x_v + O y) y`.
  have hsig := congrFun (eval_signature_eq O P1 P2 xv y t fun k => by
    rw [h k, CharTwo.sub_eq_add, add_comm]) k
  have helim : signature O xv y = Sum.elim (xv + O *ᵥ y) y := by
    funext i
    cases i <;> simp [signature, oilVector]
  rw [helim, QuadSystem.eval, publicSystem, dotProduct_fromBlocks_mulVec] at hsig
  exact hsig

end Assay.Multivariate
