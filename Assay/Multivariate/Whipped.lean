/-
  Assay - machine-checked cryptographic reference specifications
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/hatter6822/Orbcrypt/blob/main/LICENSE
-/

module

public import Assay.Multivariate.OilVinegar
import Mathlib.Tactic.Abel

/-!
# Whipped oil-and-vinegar maps

MAYO's public map evaluates an oil-and-vinegar system `P` at `k` points `s₀, …, s_{k-1}` and
mixes the values by linear maps `E i j` of the output space (multiplications by powers of `z`
in `F[z]/(f)` in MAYO): the whipped map

`P*(s) = Σ_{i ≤ j} E i j (u i j)`, with `u i i = P(sᵢ)` and `u i j = P'(sᵢ, sⱼ)` for `i < j`

(`whippedEval`), and round 3 adds a linear term `Σᵢ e i (Λ sᵢ)` (`linearTerm`).

At signature points `sᵢ = (vᵢ + O xᵢ, xᵢ)` the sum is the value at the vinegar points plus a
map linear in the oil parts `xᵢ` (`whippedEval_signature`, `linearTerm_signature`): the
oil-oil parts of
`P` and of `P'` vanish, and the vinegar-oil parts are `vᵢᵀ Sₖ xⱼ` with `signMatrix`. So signing
solves a linear system in `x`, and a solution is a preimage of the target
(`whippedEval_add_linearTerm_signature_eq`).
-/

@[expose] public section

namespace Assay.Multivariate

open Matrix

variable {F : Type*} [CommRing F] {n m ι : Type*} [Fintype n] [Fintype ι] [LinearOrder ι]

/-- The whipped map: `Σ_{i ≤ j} E i j (u i j)`, `u i i = P(sᵢ)`, `u i j = P'(sᵢ, sⱼ)` for
`i < j`. -/
def whippedEval (P : QuadSystem F n m) (E : ι → ι → (m → F) →ₗ[F] (m → F)) (s : ι → n → F) :
    m → F :=
  ∑ i, ∑ j, if i ≤ j then E i j (if i = j then P.eval (s i) else P.polar (s i) (s j)) else 0

/-- The linear term `Σᵢ e i (Λ sᵢ)`. -/
def linearTerm (e : ι → (m → F) →ₗ[F] (m → F)) (Λ : Matrix m n F) (s : ι → n → F) : m → F :=
  ∑ i, e i (Λ *ᵥ s i)

variable {v o : Type*} [Fintype v] [Fintype o]

omit [Fintype ι] in
/-- A sum over the pairs `i ≤ j`, the term of `i < j` taking `f i j + f j i`, is the sum over
all pairs. -/
theorem sum_sum_upper {M : Type*} [AddCommMonoid M] [Fintype ι] (f : ι → ι → M) :
    (∑ i, ∑ j, if i ≤ j then (if i = j then f i i else f i j + f j i) else 0) =
      ∑ i, ∑ j, f i j := by
  -- Split the full sum by `i < j`, `i = j`, `j < i`, and swap the indices of the last part.
  have hsplit : ∀ i j, f i j = (if i < j then f i j else 0) + (if i = j then f i i else 0) +
      (if j < i then f i j else 0) := by
    intro i j
    rcases lt_trichotomy i j with h | rfl | h
    · simp [h, h.ne, not_lt.mpr h.le]
    · simp
    · simp [h, h.ne', not_lt.mpr h.le]
  have hswap : (∑ i, ∑ j, if j < i then f i j else 0) = ∑ i, ∑ j, if i < j then f j i else 0 :=
    Finset.sum_comm
  have hlhs : ∀ i j, (if i ≤ j then (if i = j then f i i else f i j + f j i) else 0) =
      (if i < j then f i j else 0) + (if i = j then f i i else 0) +
        (if i < j then f j i else 0) := by
    intro i j
    rcases lt_trichotomy i j with h | rfl | h
    · simp [h, h.le, h.ne]
    · simp
    · simp [not_le.mpr h, not_lt.mpr h.le, h.ne']
  simp only [hlhs]
  conv_rhs => rw [Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => hsplit i j]
  simp only [Finset.sum_add_distrib, hswap]

/-- The vinegar point `(a, 0)`. -/
def vinegarVector (a : v → F) : v ⊕ o → F := Sum.elim a 0

omit [Fintype v] in
/-- A signature is its vinegar point plus its oil vector. -/
theorem signature_eq_add (O : Matrix v o F) (a : v → F) (y : o → F) :
    signature O a y = vinegarVector a + oilVector O y := rfl

variable [LinearOrder o]

/-- The polar form between a vinegar point and an oil vector: `(aᵀ Sₖ y)ₖ`. -/
theorem polar_vinegar_oil (O : Matrix v o F) (P1 : m → Matrix v v F) (P2 : m → Matrix v o F)
    (a : v → F) (y : o → F) :
    (publicSystem O P1 P2).polar (vinegarVector a) (oilVector O y) =
      fun k => a ⬝ᵥ (signMatrix O P1 P2 k *ᵥ y) := by
  funext k
  simp only [QuadSystem.polar, publicSystem, vinegarVector, oilVector, fromBlocks_transpose,
    fromBlocks_add, fromBlocks_mulVec, sumElim_dotProduct_sumElim, Sum.elim_comp_inl,
    Sum.elim_comp_inr, zero_dotProduct, add_zero, zero_add,
    signMatrix, add_mulVec, dotProduct_add, transpose_zero, ← mulVec_mulVec]

/-- The polar form between two signatures, in characteristic two: the vinegar points' polar
form plus `aᵀ Sₖ z + bᵀ Sₖ y` (the oil vectors' polar form vanishes). -/
theorem polar_signature [CharP F 2] (O : Matrix v o F) (P1 : m → Matrix v v F)
    (P2 : m → Matrix v o F) (a b : v → F) (y z : o → F) :
    (publicSystem O P1 P2).polar (signature O a y) (signature O b z) =
      (publicSystem O P1 P2).polar (vinegarVector a) (vinegarVector b) +
        (fun k => a ⬝ᵥ (signMatrix O P1 P2 k *ᵥ z)) +
        (fun k => b ⬝ᵥ (signMatrix O P1 P2 k *ᵥ y)) := by
  -- Expand bilinearly; `P'(O y, O z) = 0` on the oil space, and the polar form is symmetric.
  set P := publicSystem O P1 P2
  have hoo : P.polar (oilVector O y) (oilVector O z) = 0 :=
    QuadSystem.polar_eq_zero_of_mem (publicSystem_vanishesOn O P1 P2) (oilVector_mem O y)
      (oilVector_mem O z)
  have hl : ∀ x x' w : v ⊕ o → F, P.polar (x + x') w = P.polar x w + P.polar x' w := by
    intro x x' w
    rw [P.polar_comm, P.polar_add_right, P.polar_comm w, P.polar_comm w]
  rw [signature_eq_add, signature_eq_add, hl, P.polar_add_right, P.polar_add_right, hoo,
    polar_vinegar_oil, P.polar_comm (oilVector O y), polar_vinegar_oil]
  abel

/-- The public system at a vinegar point: `(aᵀ P₁ₖ a)ₖ`. -/
theorem eval_vinegarVector (O : Matrix v o F) (P1 : m → Matrix v v F) (P2 : m → Matrix v o F)
    (a : v → F) :
    (publicSystem O P1 P2).eval (vinegarVector a) = fun k => a ⬝ᵥ (P1 k *ᵥ a) := by
  funext k
  simp only [QuadSystem.eval, publicSystem, vinegarVector, fromBlocks_mulVec,
    sumElim_dotProduct_sumElim, Sum.elim_comp_inl, Sum.elim_comp_inr, mulVec_zero, add_zero,
    zero_dotProduct, Matrix.zero_mulVec]

/-- The polar form of the public system at two vinegar points: `(aᵀ P₁ₖ b + bᵀ P₁ₖ a)ₖ`. -/
theorem polar_vinegarVector (O : Matrix v o F) (P1 : m → Matrix v v F)
    (P2 : m → Matrix v o F) (a b : v → F) :
    (publicSystem O P1 P2).polar (vinegarVector a) (vinegarVector b) =
      fun k => a ⬝ᵥ (P1 k *ᵥ b) + b ⬝ᵥ (P1 k *ᵥ a) := by
  funext k
  simp only [QuadSystem.polar_eq_add, publicSystem, vinegarVector, fromBlocks_mulVec,
    sumElim_dotProduct_sumElim, Sum.elim_comp_inl, Sum.elim_comp_inr, mulVec_zero, add_zero,
    zero_dotProduct, Matrix.zero_mulVec]

/-- The value of the public system at a signature: the vinegar point's value plus
`(aᵀ Sₖ y)ₖ`. -/
theorem eval_signature_eq_add [CharP F 2] (O : Matrix v o F) (P1 : m → Matrix v v F)
    (P2 : m → Matrix v o F) (a : v → F) (y : o → F) :
    (publicSystem O P1 P2).eval (signature O a y) =
      (publicSystem O P1 P2).eval (vinegarVector a) +
        fun k => a ⬝ᵥ (signMatrix O P1 P2 k *ᵥ y) := by
  rw [signature_eq_add, QuadSystem.eval_add_of_mem (publicSystem_vanishesOn O P1 P2) _
    (oilVector_mem O y), polar_vinegar_oil]

/-- The part of the whipped map linear in the oil parts `y`:
`Σ_{i ≤ j} E i j (wᵢⱼ)` with `wᵢᵢ = (aᵢᵀ Sₖ yᵢ)ₖ` and `wᵢⱼ = (aᵢᵀ Sₖ yⱼ + aⱼᵀ Sₖ yᵢ)ₖ`. -/
def whippedOilPart (O : Matrix v o F) (P1 : m → Matrix v v F) (P2 : m → Matrix v o F)
    (E : ι → ι → (m → F) →ₗ[F] (m → F)) (a : ι → v → F) (y : ι → o → F) : m → F :=
  ∑ i, ∑ j, if i ≤ j then E i j (if i = j then (fun k => a i ⬝ᵥ (signMatrix O P1 P2 k *ᵥ y i))
    else (fun k => a i ⬝ᵥ (signMatrix O P1 P2 k *ᵥ y j)) +
      fun k => a j ⬝ᵥ (signMatrix O P1 P2 k *ᵥ y i)) else 0

omit [LinearOrder o] in
/-- For symmetric `E`, the oil part is the full double sum `Σᵢ Σⱼ E i j ((aⱼᵀ Sₖ yᵢ)ₖ)`: the
columns of block `i` of MAYO's linear system are `Σⱼ E i j Mⱼ` with `Mⱼ = aⱼᵀ S`. -/
theorem whippedOilPart_eq_sum (O : Matrix v o F) (P1 : m → Matrix v v F)
    (P2 : m → Matrix v o F) (E : ι → ι → (m → F) →ₗ[F] (m → F)) (hE : ∀ i j, E i j = E j i)
    (a : ι → v → F) (y : ι → o → F) :
    whippedOilPart O P1 P2 E a y =
      ∑ i, ∑ j, E i j (fun k => a j ⬝ᵥ (signMatrix O P1 P2 k *ᵥ y i)) := by
  rw [← sum_sum_upper]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  by_cases hij : i ≤ j
  · by_cases heq : i = j
    · subst heq; simp
    · simp only [hij, heq, ↓reduceIte, map_add, hE j i, add_comm]
  · simp [hij]

/-- The whipped map at signature points `sᵢ = (aᵢ + O yᵢ, yᵢ)`, in characteristic two: its
value at the vinegar points plus the part linear in the oil parts. -/
theorem whippedEval_signature [CharP F 2] (O : Matrix v o F) (P1 : m → Matrix v v F)
    (P2 : m → Matrix v o F) (E : ι → ι → (m → F) →ₗ[F] (m → F)) (a : ι → v → F)
    (y : ι → o → F) :
    whippedEval (publicSystem O P1 P2) E (fun i => signature O (a i) (y i)) =
      whippedEval (publicSystem O P1 P2) E (fun i => vinegarVector (a i)) +
        whippedOilPart O P1 P2 E a y := by
  -- Term by term: `eval_signature_eq_add` on the diagonal, `polar_signature` above it.
  simp only [whippedEval, whippedOilPart, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  by_cases hij : i ≤ j
  · by_cases heq : i = j
    · subst heq
      simp only [le_refl, ↓reduceIte, eval_signature_eq_add, map_add]
    · simp only [hij, heq, ↓reduceIte, polar_signature, map_add, add_assoc]
  · simp only [hij, ↓reduceIte, add_zero]

omit [LinearOrder ι] [LinearOrder o] in
/-- The linear term at signature points: its value at the vinegar points plus
`Σᵢ e i (Λ (O yᵢ, yᵢ))`. -/
theorem linearTerm_signature (O : Matrix v o F) (e : ι → (m → F) →ₗ[F] (m → F))
    (Λ : Matrix m (v ⊕ o) F) (a : ι → v → F) (y : ι → o → F) :
    linearTerm e Λ (fun i => signature O (a i) (y i)) =
      linearTerm e Λ (fun i => vinegarVector (a i)) + ∑ i, e i (Λ *ᵥ oilVector O (y i)) := by
  simp only [linearTerm, signature_eq_add, mulVec_add, map_add, Finset.sum_add_distrib]

/-- The MAYO trapdoor: if the oil parts `y` solve the linear system
`whippedOilPart y + Σᵢ e i (Λ (O yᵢ, yᵢ)) = t - P*(a) - Σᵢ e i (Λ (aᵢ, 0))`, the signature
points `(aᵢ + O yᵢ, yᵢ)` are a preimage of `t` under `P* + Σᵢ e i Λ`. -/
theorem whippedEval_add_linearTerm_signature_eq [CharP F 2] (O : Matrix v o F)
    (P1 : m → Matrix v v F) (P2 : m → Matrix v o F) (E : ι → ι → (m → F) →ₗ[F] (m → F))
    (e : ι → (m → F) →ₗ[F] (m → F)) (Λ : Matrix m (v ⊕ o) F) (a : ι → v → F)
    (y : ι → o → F) (t : m → F)
    (h : whippedOilPart O P1 P2 E a y + ∑ i, e i (Λ *ᵥ oilVector O (y i)) =
      t - (whippedEval (publicSystem O P1 P2) E (fun i => vinegarVector (a i)) +
        linearTerm e Λ (fun i => vinegarVector (a i)))) :
    whippedEval (publicSystem O P1 P2) E (fun i => signature O (a i) (y i)) +
      linearTerm e Λ (fun i => signature O (a i) (y i)) = t := by
  rw [whippedEval_signature, linearTerm_signature, ← sub_eq_iff_eq_add'.mpr h.symm]
  abel

end Assay.Multivariate
