/-
  Assay - machine-checked cryptographic reference specifications
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/hatter6822/Orbcrypt/blob/main/LICENSE
-/

module

public import Mathlib.InformationTheory.Hamming
public import Mathlib.GroupTheory.GroupAction.SubMulAction.Combination
public import Mathlib.Data.Set.PowersetCard
public import Mathlib.Logic.Equiv.Fin.Basic
public import Mathlib.SetTheory.Cardinal.Finite
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Assay.Hardness.LinearCode
import Mathlib.Tactic.Ring

/-!
# Syndrome decoding and regular syndrome decoding

The combinatorics of the syndrome decoding problem (SD) and of its regular variant (RSD).
Given a parity-check matrix `H` and a syndrome `y`, SD asks for `x` of Hamming weight `w` with
`H x = y`. In RSD the `n = w m` positions are split into `w` blocks of `m` consecutive
positions (block `i` holds the positions `finProdFinEquiv (i, j)`, `j < m`), and `x` must have
exactly one nonzero position in each block. A regular vector has weight `w`, so an RSD solution
is an SD solution; the converse reduction, from SD to RSD, permutes the columns at random, and a
weight-`w` support becomes regular with probability `m^w / (w m choose w)`. This file proves the
counting behind that reduction; the probabilistic statement is
`Assay.sdReduction_bound` (`Assay/Problem/SyndromeDecoding.lean`).

## Main definitions

* `Assay.regularSupport f`, `Assay.IsRegularSupport S`: the support with position `f i` in
  block `i`, and the supports of that form.
* `Assay.IsRegular x`: the support of `x` is regular.
* `Assay.permColumns H π`: `H` with its columns permuted, so that
  `permColumns H π *ᵥ x = H *ᵥ permCode π x` (`Assay.mulVec_permColumns`).

## Main results

* `card_regularSupports`: there are `m^w` regular supports.
* `card_perm_regular_mul_choose`: for a support `S` of `w` positions, the permutations `σ` with
  `σ • S` regular number `m^w (w m)! / (w m choose w)`.
* `card_regular_mul_choose`: over a finite field, the regular vectors are a fraction
  `m^w / (w m choose w)` of the vectors of weight `w`.
* `hammingNorm_of_isRegular`, `hammingNorm_permCode`, `isRegular_permCode_iff`.
-/

@[expose] public section

namespace Assay

open Finset Equiv Matrix
open scoped Pointwise

section supports

variable {w m : ℕ}

/-- The support with position `f i` in block `i`. -/
def regularSupport (f : Fin w → Fin m) : Finset (Fin (w * m)) :=
  univ.image fun i => finProdFinEquiv (i, f i)

/-- A set of positions is regular when it has exactly one position in each block: it is the
`regularSupport` of some choice of offsets. -/
def IsRegularSupport (S : Finset (Fin (w * m))) : Prop :=
  ∃ f : Fin w → Fin m, S = regularSupport f

instance (S : Finset (Fin (w * m))) : Decidable (IsRegularSupport S) := by
  unfold IsRegularSupport; infer_instance

/-- Different offsets give different supports. -/
theorem regularSupport_injective : Function.Injective (regularSupport (w := w) (m := m)) := by
  -- Position `(i, f i)` lies in the support of `f'` only at `(i, f' i)`.
  intro f f' h
  funext i
  have hmem : finProdFinEquiv (i, f i) ∈ regularSupport f' := by
    rw [← h]; exact mem_image_of_mem _ (mem_univ i)
  obtain ⟨i', -, hi'⟩ := mem_image.mp hmem
  have := finProdFinEquiv.injective hi'
  simp only [Prod.mk.injEq] at this
  obtain ⟨rfl, h'⟩ := this
  exact h'.symm

/-- A regular support has `w` positions. -/
theorem card_regularSupport (f : Fin w → Fin m) : (regularSupport f).card = w := by
  rw [regularSupport, card_image_of_injective _ fun i i' h => by
    simpa using congrArg Prod.fst (finProdFinEquiv.injective h), card_univ, Fintype.card_fin]

/-- A regular support has `w` positions. -/
theorem IsRegularSupport.card {S : Finset (Fin (w * m))} (h : IsRegularSupport S) :
    S.card = w := by
  obtain ⟨f, rfl⟩ := h; exact card_regularSupport f

/-- There are `m^w` regular supports. -/
theorem card_regularSupports :
    Nat.card {S : Finset (Fin (w * m)) // IsRegularSupport S} = m ^ w := by
  -- Regular supports are the range of the injective map `regularSupport`.
  have e : {S : Finset (Fin (w * m)) // IsRegularSupport S} ≃ (Fin w → Fin m) :=
    (Equiv.subtypeEquivRight fun S => by
      simp only [IsRegularSupport, Set.mem_range, eq_comm]).trans
      (Equiv.ofInjective _ regularSupport_injective).symm
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_fin,
    Fintype.card_fin]
theorem card_perm_regular_mul_choose (S : Finset (Fin (w * m))) (hS : S.card = w) :
    Nat.card {σ : Perm (Fin (w * m)) // IsRegularSupport (σ • S)} * (w * m).choose w =
      m ^ w * (w * m).factorial := by
  -- The map `σ ↦ σ • S` onto the `w`-subsets has fibres of one size `c`, because permutations
  -- act transitively on `w`-subsets: so `(w m)! = (w m choose w) · c`, and the `σ` that make
  -- `S` regular are the `m^w` fibres over regular supports.
  classical
  let P := Set.powersetCard (Fin (w * m)) w
  have : Fintype P := Fintype.ofFinite P
  let s0 : P := ⟨S, hS⟩
  let orb : Perm (Fin (w * m)) → P := fun σ => σ • s0
  let c := #{σ | orb σ = s0}
  have hfib : ∀ T : P, #{σ | orb σ = T} = c := by
    intro T
    have := Set.powersetCard.isPretransitive (α := Fin (w * m)) (n := w)
    obtain ⟨τ, hτ⟩ := MulAction.exists_smul_eq (Perm (Fin (w * m))) s0 T
    refine Finset.card_nbij' (τ⁻¹ * ·) (τ * ·) ?_ ?_ ?_ ?_
    · intro σ hσ
      simp only [coe_filter, Set.mem_ofPred_eq, mem_univ, true_and, orb] at hσ ⊢
      rw [mul_smul, hσ, ← hτ, inv_smul_smul]
    · intro σ hσ
      simp only [coe_filter, Set.mem_ofPred_eq, mem_univ, true_and, orb] at hσ ⊢
      rw [mul_smul, hσ, hτ]
    · intro σ _; simp
    · intro σ _; simp
  have hcardP : Fintype.card P = (w * m).choose w := by
    rw [← Nat.card_eq_fintype_card, Set.powersetCard.card, Nat.card_eq_fintype_card,
      Fintype.card_fin]
  have hall : (w * m).factorial = (w * m).choose w * c := by
    rw [← Fintype.card_fin (w * m), ← Fintype.card_perm, ← card_univ,
      card_eq_sum_card_fiberwise (f := orb) (t := univ) (fun _ _ => mem_coe.2 (mem_univ _))]
    simp only [hfib, sum_const, smul_eq_mul, card_univ, hcardP,
      Fintype.card_fin]
  -- The regular `w`-subsets are exactly the regular supports.
  let reg : Finset P := {T | IsRegularSupport T.1}
  have hreg : #reg = m ^ w := by
    rw [← card_regularSupports, Nat.card_eq_fintype_card, ← Fintype.card_coe]
    refine Fintype.card_congr
      { toFun := fun T => ⟨T.1.1, (mem_filter.1 T.2).2⟩
        invFun := fun S => ⟨⟨S.1, ?_⟩, mem_filter.2 ⟨mem_univ _, S.2⟩⟩
        left_inv := fun T => rfl
        right_inv := fun S => rfl }
    obtain ⟨f, hf⟩ := S.2
    show S.1.card = w
    rw [hf, card_regularSupport]
  have hcount : Nat.card {σ : Perm (Fin (w * m)) // IsRegularSupport (σ • S)} = #reg * c := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype,
      card_eq_sum_card_fiberwise (f := orb) (t := reg) fun σ hσ => ?_]
    · rw [← sum_const_nat fun T hT => ?_]
      rw [← hfib T]
      congr 1
      ext σ
      simp only [mem_filter, mem_univ, true_and, and_iff_right_iff_imp]
      intro h
      have hT' := (mem_filter.1 hT).2
      rw [← h] at hT'
      exact hT'
    · simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq, reg, orb] at hσ ⊢
      exact hσ
  rw [hcount, hreg, hall]
  ring


/-- The count of `card_perm_regular_mul_choose` as a probability: a uniformly random
permutation of the `w m` positions makes a fixed support of `w` positions regular with
probability `m^w / (w m choose w)`. -/
theorem card_perm_regular_div (S : Finset (Fin (w * m))) (hS : S.card = w) (hm : 0 < m) :
    (Nat.card {σ : Perm (Fin (w * m)) // IsRegularSupport (σ • S)} : ℚ) /
        (Nat.card (Perm (Fin (w * m))) : ℚ) =
      (m : ℚ) ^ w / ((w * m).choose w : ℚ) := by
  -- Divide the exact count by `(w m)!` and by `(w m choose w)`, both nonzero.
  have hchoose : ((w * m).choose w : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.2 (Nat.choose_pos (Nat.le_mul_of_pos_right w hm)).ne'
  have hfact : ((w * m).factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
  rw [Nat.card_eq_fintype_card (α := Perm _), Fintype.card_perm, Fintype.card_fin,
    div_eq_div_iff hfact hchoose]
  exact_mod_cast card_perm_regular_mul_choose S hS

end supports

section vectors

variable {F : Type*} [Field F] [DecidableEq F] {w m : ℕ}

/-- The positions where `x` is nonzero, as a `Finset`: `hammingNorm x` is its size. -/
def nonzeroSupport {ι : Type*} [Fintype ι] (x : ι → F) : Finset ι := univ.filter (x · ≠ 0)

/-- `i` is in the nonzero support of `x` when `x i ≠ 0`. -/
@[simp] theorem mem_nonzeroSupport {ι : Type*} [Fintype ι] {x : ι → F} {i : ι} :
    i ∈ nonzeroSupport x ↔ x i ≠ 0 := by
  simp [nonzeroSupport]

/-- The Hamming weight of `x` is the size of its nonzero support. -/
theorem hammingNorm_eq_card_nonzeroSupport {ι : Type*} [Fintype ι] (x : ι → F) :
    hammingNorm x = (nonzeroSupport x).card := rfl

/-- A vector is *regular* when its nonzero support is regular: exactly one nonzero position in
each block. -/
def IsRegular (x : Fin (w * m) → F) : Prop := IsRegularSupport (nonzeroSupport x)

instance (x : Fin (w * m) → F) : Decidable (IsRegular x) := by
  unfold IsRegular; infer_instance

/-- A regular vector has weight `w`: an RSD solution is an SD solution. -/
theorem hammingNorm_of_isRegular {x : Fin (w * m) → F} (h : IsRegular x) :
    hammingNorm x = w :=
  IsRegularSupport.card h

/-- Permuting coordinates moves the nonzero support by the permutation. -/
theorem nonzeroSupport_permCode {ι : Type*} [Fintype ι] [DecidableEq ι] (π : Perm ι)
    (x : ι → F) : nonzeroSupport (permCode π x) = π • nonzeroSupport x := by
  ext i
  rw [Finset.mem_smul_finset]
  simp only [mem_nonzeroSupport, permCode_apply, Perm.smul_def]
  constructor
  · intro h; exact ⟨π.symm i, h, by simp⟩
  · rintro ⟨j, hj, rfl⟩; simpa using hj

/-- Permuting coordinates preserves the Hamming weight. -/
theorem hammingNorm_permCode {ι : Type*} [Fintype ι] [DecidableEq ι] (π : Perm ι)
    (x : ι → F) : hammingNorm (permCode π x) = hammingNorm x := by
  rw [hammingNorm_eq_card_nonzeroSupport, hammingNorm_eq_card_nonzeroSupport,
    nonzeroSupport_permCode, Finset.card_smul_finset]

/-- `permCode π x` is regular exactly when `π` moves the support of `x` to a regular one. -/
theorem isRegular_permCode_iff (π : Perm (Fin (w * m))) (x : Fin (w * m) → F) :
    IsRegular (permCode π x) ↔ IsRegularSupport (π • nonzeroSupport x) := by
  rw [IsRegular, nonzeroSupport_permCode]

/-- A parity-check matrix with its columns permuted: column `j` of `permColumns H π` is
column `π j` of `H`. -/
def permColumns {ρ ι : Type*} (H : Matrix ρ ι F) (π : Perm ι) : Matrix ρ ι F :=
  H.submatrix id π

omit [DecidableEq F] in
/-- Permuting the columns of `H` is permuting the coordinates of its argument. -/
theorem mulVec_permColumns {ρ ι : Type*} [Fintype ι] (H : Matrix ρ ι F) (π : Perm ι)
    (x : ι → F) : permColumns H π *ᵥ x = H *ᵥ permCode π x := by
  -- Reindex the sum by `π`.
  ext r
  simp only [permColumns, Matrix.mulVec, dotProduct, Matrix.submatrix_apply, id_eq,
    permCode_apply]
  exact Fintype.sum_equiv π _ _ fun j => by simp

omit [Field F] [DecidableEq F] in
/-- Permuting columns twice composes the permutations. -/
theorem permColumns_permColumns {ρ ι : Type*} (H : Matrix ρ ι F) (π σ : Perm ι) :
    permColumns (permColumns H π) σ = permColumns H (π * σ) := by
  ext r j; rfl

omit [Field F] [DecidableEq F] in
/-- Undoing a column permutation. -/
theorem permColumns_inv {ρ ι : Type*} (H : Matrix ρ ι F) (π : Perm ι) :
    permColumns (permColumns H π) π⁻¹ = H := by
  rw [permColumns_permColumns, mul_inv_cancel]; ext r j; rfl

/-- **Regular vectors among the vectors of weight `w`.** Over a finite field, the regular
vectors number `m^w / (w m choose w)` times the vectors of weight `w`.

Double counting the pairs `(x, σ)` with `hammingNorm x = w` and `permCode σ x` regular: for each
`x` there are `m^w (w m)! / (w m choose w)` such `σ` (`card_perm_regular_mul_choose`), and for
each `σ` there are as many `x` as regular vectors, since `permCode σ` permutes the vectors of
weight `w`. -/
theorem card_regular_mul_choose [Fintype F] :
    (univ.filter fun x : Fin (w * m) → F => IsRegular x).card * (w * m).choose w =
      m ^ w * (univ.filter fun x : Fin (w * m) → F => hammingNorm x = w).card := by
  classical
  set W := univ.filter fun x : Fin (w * m) → F => hammingNorm x = w
  set R := univ.filter fun x : Fin (w * m) → F => IsRegular x
  -- Pairs counted by `x`: each `x ∈ W` contributes the permutations making its support regular.
  have hx : ∀ x ∈ W,
      (univ.filter fun σ : Perm (Fin (w * m)) => IsRegular (permCode σ x)).card *
      (w * m).choose w = m ^ w * (w * m).factorial := by
    intro x hx
    have hcard : (nonzeroSupport x).card = w := (mem_filter.1 hx).2
    rw [← card_perm_regular_mul_choose _ hcard, Nat.card_eq_fintype_card, Fintype.card_subtype]
    congr 2
    ext σ; simp [isRegular_permCode_iff]
  -- Pairs counted by `σ`: `permCode σ` maps `W` onto itself and the regular ones onto `R`.
  have hσ : ∀ σ : Perm (Fin (w * m)),
      (W.filter fun x => IsRegular (permCode σ x)).card = R.card := by
    intro σ
    refine Finset.card_nbij' (fun x => permCode σ x) (fun x => permCode σ⁻¹ x) ?_ ?_ ?_ ?_
    · intro x hx
      have hx : hammingNorm x = w ∧ IsRegular (permCode σ x) := by simpa [W] using hx
      simpa [R] using hx.2
    · intro x hx
      have hx : IsRegular x := by simpa [R] using hx
      have hx' : permCode σ (permCode σ⁻¹ x) = x := permCode_permCode_inv σ x
      have hw : hammingNorm (permCode σ⁻¹ x) = w := by
        rw [hammingNorm_permCode]; exact hammingNorm_of_isRegular hx
      simp only [W, coe_filter, mem_filter, mem_univ, true_and]
      exact ⟨hw, by rwa [hx']⟩
    · intro x _
      exact permCode_inv_permCode σ x
    · intro x _
      exact permCode_permCode_inv σ x
  -- Count the pairs both ways.
  have hpairs : ∑ x ∈ W, (univ.filter fun σ : Perm (Fin (w * m)) =>
      IsRegular (permCode σ x)).card = (w * m).factorial * R.card := by
    simp only [card_filter]
    rw [Finset.sum_comm]
    simp only [← card_filter, hσ, sum_const, card_univ, Fintype.card_perm, Fintype.card_fin,
      smul_eq_mul]
  have hfact : 0 < (w * m).factorial := Nat.factorial_pos _
  have key : (w * m).factorial * R.card * (w * m).choose w =
      (w * m).factorial * (m ^ w * W.card) := by
    rw [← hpairs, Finset.sum_mul, Finset.sum_congr rfl hx, sum_const, smul_eq_mul]
    ring
  rw [mul_assoc] at key
  exact Nat.eq_of_mul_eq_mul_left hfact key

end vectors

end Assay
