/-
  Assay - machine-checked cryptographic reference specifications
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/hatter6822/Orbcrypt/blob/main/LICENSE
-/

module

public import Assay.Problem.SyndromeDecoding
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Card

/-!
# Syndrome decoding with a systematic parity-check matrix

Schemes publish parity-check matrices in systematic form `H = [I | H']` (SDitH draws `H'`
uniformly), not uniform matrices. Such a distribution is not invariant under column
permutations, so `sdReduction_bound` does not apply to it directly. This file bridges the gap.

The columns are split by an equivalence `σ : Fin n ≃ Fin c ⊕ ρ` into a square left block
(`leftBlock`) and the rest (`rightBlock`). Multiplying an instance `(H, y)` on the left by an
invertible `A` keeps its solutions (`sdRel_mul_left`, `rsdRel_mul_left`). So when the left
block `L` of a uniform `H` is invertible, `(L⁻¹ H, L⁻¹ y)` is an instance with a systematic
matrix whose right block `L⁻¹ R` is again uniform, and the secret is unchanged
(`systematicReduction`). Hence

  `|GL_c(F)| / q^{c²} · Pr[adv solves RSD on systematic H] ≤ Pr[systematicReduction adv solves RSD on uniform H]`

(`rsdGenerable_systematic_bound`, and the same for SD). The factor is the probability that a
uniform `c × c` matrix is invertible: `∏_{i < c} (1 - q^{i - c})`, about `0.289` over `F₂`.
Composed with `sdReduction_bound` (uniform `H` is invariant under column permutations,
`permColumns_uniform`), SD with uniform `H` reduces to RSD with systematic `H`
(`sdReduction_systematic_bound`), which is the argument of Theorem 5.1 of the SDitH
specification for the matrices SDitH actually uses.

## Main definitions

* `Assay.leftBlock`, `rightBlock`, `assemble` — the column blocks of a matrix.
* `Assay.systematicMatrices σ` — `[I | H']` with `H'` uniform.
* `Assay.systematicReduction σ adv` — bring an instance to systematic form and run `adv`.

## Main results

* `Assay.sum_systematize` — the counting identity behind the bound.
* `Assay.rsdGenerable_systematic_bound`, `sdGenerable_systematic_bound`.
* `Assay.sdReduction_systematic_bound` — SD on uniform `H` reduces to RSD on systematic `H`.
-/

@[expose] public section

open OracleSpec OracleComp Matrix Equiv
open scoped ENNReal

namespace Assay

section Blocks

variable {F : Type} [Field F] {c n : ℕ} {ρ : Type} (σ : Fin n ≃ Fin c ⊕ ρ)

/-- The square block of the columns `σ` sends to `Fin c`. -/
def leftBlock (H : Matrix (Fin c) (Fin n) F) : Matrix (Fin c) (Fin c) F :=
  fun r j => H r (σ.symm (Sum.inl j))

/-- The block of the other columns. -/
def rightBlock (H : Matrix (Fin c) (Fin n) F) : Matrix (Fin c) ρ F :=
  fun r j => H r (σ.symm (Sum.inr j))

/-- The matrix with left block `L` and right block `R`. -/
def assemble (L : Matrix (Fin c) (Fin c) F) (R : Matrix (Fin c) ρ F) : Matrix (Fin c) (Fin n) F :=
  fun r j => Sum.elim (L r) (R r) (σ j)

/-- A matrix is the assembly of its blocks. -/
def blocksEquiv : Matrix (Fin c) (Fin n) F ≃ Matrix (Fin c) (Fin c) F × Matrix (Fin c) ρ F where
  toFun H := (leftBlock σ H, rightBlock σ H)
  invFun p := assemble σ p.1 p.2
  left_inv H := by
    funext r j
    show Sum.elim (fun a => H r (σ.symm (Sum.inl a))) (fun b => H r (σ.symm (Sum.inr b))) (σ j) =
      H r j
    rcases h : σ j with a | b <;> simp only [Sum.elim_inl, Sum.elim_inr] <;>
      rw [← h, σ.symm_apply_apply]
  right_inv p := by
    obtain ⟨L, R⟩ := p
    refine Prod.ext (funext fun r => funext fun a => ?_) (funext fun r => funext fun b => ?_)
    · show Sum.elim (L r) (R r) (σ (σ.symm (Sum.inl a))) = L r a
      rw [σ.apply_symm_apply]; rfl
    · show Sum.elim (L r) (R r) (σ (σ.symm (Sum.inr b))) = R r b
      rw [σ.apply_symm_apply]; rfl

variable [Fintype ρ]

omit [Fintype ρ] in
/-- Multiplying on the left multiplies both blocks: for an invertible `L`,
`L⁻¹ [L | R] = [I | L⁻¹ R]`. -/
theorem nonsing_inv_mul_assemble [DecidableEq F] (L : Matrix (Fin c) (Fin c) F)
    (R : Matrix (Fin c) ρ F) (hL : IsUnit L.det) :
    L⁻¹ * assemble σ L R = assemble σ 1 (L⁻¹ * R) := by
  funext r j
  simp only [Matrix.mul_apply, assemble]
  rcases h : σ j with a | b
  · simp only [Sum.elim_inl]
    rw [← Matrix.mul_apply, Matrix.nonsing_inv_mul L hL]
  · simp only [Sum.elim_inr]
    rfl

omit [Fintype ρ] [Field F] in
/-- The left block of `assemble σ L R` is `L`. -/
@[simp] theorem leftBlock_assemble (L : Matrix (Fin c) (Fin c) F) (R : Matrix (Fin c) ρ F) :
    leftBlock σ (assemble σ L R) = L :=
  congrArg Prod.fst ((blocksEquiv σ).apply_symm_apply (L, R))

/-- Left multiplication by an invertible matrix permutes the right blocks. -/
noncomputable def mulLeftEquiv [DecidableEq F] (L : Matrix (Fin c) (Fin c) F) (hL : IsUnit L.det) :
    Matrix (Fin c) ρ F ≃ Matrix (Fin c) ρ F where
  toFun R := L⁻¹ * R
  invFun R := L * R
  left_inv R := by
    show L * (L⁻¹ * R) = R
    exact Matrix.mul_nonsing_inv_cancel_left _ _ hL
  right_inv R := by
    show L⁻¹ * (L * R) = R
    exact Matrix.nonsing_inv_mul_cancel_left _ _ hL

/-- **The counting identity behind the systematic-form bound.** Summing, over all matrices
`H` with an invertible left block `L`, a function of the systematic form `L⁻¹ H` gives the
number of invertible `L` times the sum over the systematic matrices `[I | R]`. -/
theorem sum_systematize [Fintype F] [DecidableEq F] [DecidableEq ρ]
    (g : Matrix (Fin c) (Fin n) F → ℝ≥0∞) :
    ∑ H : Matrix (Fin c) (Fin n) F,
        (if IsUnit (leftBlock σ H).det then g ((leftBlock σ H)⁻¹ * H) else 0) =
      (Fintype.card {L : Matrix (Fin c) (Fin c) F // IsUnit L.det} : ℝ≥0∞) *
        ∑ R : Matrix (Fin c) ρ F, g (assemble σ 1 R) := by
  -- Sum over the blocks `(L, R)`; for invertible `L`, `R ↦ L⁻¹ R` is a bijection.
  rw [← (blocksEquiv σ).symm.sum_comp, Fintype.sum_prod_type]
  have hinner : ∀ L : Matrix (Fin c) (Fin c) F,
      ∑ R : Matrix (Fin c) ρ F, (if IsUnit (leftBlock σ (assemble σ L R)).det then
        g ((leftBlock σ (assemble σ L R))⁻¹ * assemble σ L R) else 0) =
      if IsUnit L.det then ∑ R : Matrix (Fin c) ρ F, g (assemble σ 1 R) else 0 := fun L => by
    simp only [leftBlock_assemble]
    split_ifs with hL
    · simp only [nonsing_inv_mul_assemble σ L _ hL]
      exact Fintype.sum_equiv (mulLeftEquiv L hL) _ _ fun _ => rfl
    · simp
  refine (Finset.sum_congr rfl fun L _ => hinner L).trans ?_
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul,
    Fintype.card_subtype]

end Blocks

section Probability

variable {F : Type} [Field F] [Fintype F] [DecidableEq F] [SampleableType F] {c n : ℕ}
  {ρ : Type} [FinEnum ρ] (σ : Fin n ≃ Fin c ⊕ ρ)

/-- Systematic parity-check matrices `[I | R]` with `R` uniform (columns arranged by `σ`). -/
noncomputable def systematicMatrices : ProbComp (Matrix (Fin c) (Fin n) F) := do
  let R ← $ᵗ (Matrix (Fin c) ρ F)
  return assemble σ 1 R

/-- **The systematic-form reduction**: when the left block `L` of `H` is invertible, run `adv`
on `(L⁻¹ H, L⁻¹ y)`, an instance with the same solutions and a systematic matrix; otherwise
give up. -/
noncomputable def systematicReduction
    (adv : Matrix (Fin c) (Fin n) F × (Fin c → F) → ProbComp (Fin n → F))
    (stmt : Matrix (Fin c) (Fin n) F × (Fin c → F)) : ProbComp (Fin n → F) :=
  if IsUnit (leftBlock σ stmt.1).det then
    adv ((leftBlock σ stmt.1)⁻¹ * stmt.1, (leftBlock σ stmt.1)⁻¹ *ᵥ stmt.2)
  else return 0

/-- The body of a syndrome-decoding experiment on the matrix `H`: draw the secret, run the
solver on `(H, H x)`, check its answer. -/
noncomputable def syndromeExperimentBody (S : ProbComp (Fin n → F))
    (r : Matrix (Fin c) (Fin n) F × (Fin c → F) → (Fin n → F) → Bool)
    (adv : Matrix (Fin c) (Fin n) F × (Fin c → F) → ProbComp (Fin n → F))
    (H : Matrix (Fin c) (Fin n) F) : ProbComp Bool := do
  let x ← S
  let x' ← adv (H, H *ᵥ x)
  return r (H, H *ᵥ x) x'

/-- **The systematic-form bound**, for any secret distribution and any relation that left
multiplication by invertible matrices preserves: with `p` the probability that a uniform
`c × c` matrix is invertible, `p · Pr[adv succeeds on systematic H] ≤ Pr[systematicReduction
adv succeeds on uniform H]`. -/
theorem prEvent_systematicReduction (S : ProbComp (Fin n → F))
    (r : Matrix (Fin c) (Fin n) F × (Fin c → F) → (Fin n → F) → Bool)
    (hr : ∀ A : Matrix (Fin c) (Fin c) F, IsUnit A.det → ∀ H y x, r (A * H, A *ᵥ y) x = r (H, y) x)
    (adv : Matrix (Fin c) (Fin n) F × (Fin c → F) → ProbComp (Fin n → F)) :
    (Fintype.card {L : Matrix (Fin c) (Fin c) F // IsUnit L.det} : ℝ≥0∞) /
        Fintype.card (Matrix (Fin c) (Fin c) F) *
      Pr{let b ← systematicMatrices σ >>= syndromeExperimentBody S r adv}[b = true] ≤
    Pr{let b ← ($ᵗ (Matrix (Fin c) (Fin n) F)) >>=
        syndromeExperimentBody S r (systematicReduction σ adv)}[b = true] := by
  -- Count: `|Mat| · Pr_uniform = Σ_H Pr[body at H]`, which is at least the sum over `H` with an
  -- invertible left block `L` of `Pr[body at L⁻¹ H]`, which `sum_systematize` turns into
  -- `#GL · Σ_R Pr[body at [I | R]] = #GL · |Mat_R| · Pr_systematic`.
  set NI := (Fintype.card {L : Matrix (Fin c) (Fin c) F // IsUnit L.det} : ℝ≥0∞)
  set NL := (Fintype.card (Matrix (Fin c) (Fin c) F) : ℝ≥0∞)
  set NR := (Fintype.card (Matrix (Fin c) ρ F) : ℝ≥0∞)
  set g := fun H => Pr{let b ← syndromeExperimentBody S r adv H}[b = true]
  have hN : (Fintype.card (Matrix (Fin c) (Fin n) F) : ℝ≥0∞) = NL * NR := by
    rw [Fintype.card_congr (blocksEquiv σ), Fintype.card_prod, Nat.cast_mul]
  have hsys : NR * Pr{let b ← systematicMatrices σ >>= syndromeExperimentBody S r adv}[b = true] =
      ∑ R : Matrix (Fin c) ρ F, g (assemble σ 1 R) := by
    rw [systematicMatrices, bind_assoc]
    simp only [pure_bind]
    exact SampleableType.natCast_card_mul_prEvent_uniformSample_bind _ _
  have hpoint : ∀ H : Matrix (Fin c) (Fin n) F,
      (if IsUnit (leftBlock σ H).det then g ((leftBlock σ H)⁻¹ * H) else 0) ≤
        Pr{let b ← syndromeExperimentBody S r (systematicReduction σ adv) H}[b = true] := by
    intro H
    split_ifs with hL
    · have hinv : IsUnit ((leftBlock σ H)⁻¹).det := Matrix.isUnit_nonsing_inv_det _ hL
      have hcomp : syndromeExperimentBody S r adv ((leftBlock σ H)⁻¹ * H) =
          syndromeExperimentBody S r (systematicReduction σ adv) H := by
        simp only [syndromeExperimentBody, systematicReduction, hL, ite_true,
          ← Matrix.mulVec_mulVec, hr _ hinv]
      show Pr{let b ← syndromeExperimentBody S r adv ((leftBlock σ H)⁻¹ * H)}[b = true] ≤ _
      rw [hcomp]
    · exact zero_le
  have hunif : NL * NR * Pr{let b ← ($ᵗ (Matrix (Fin c) (Fin n) F)) >>=
        syndromeExperimentBody S r (systematicReduction σ adv)}[b = true] =
      ∑ H : Matrix (Fin c) (Fin n) F,
        Pr{let b ← syndromeExperimentBody S r (systematicReduction σ adv) H}[b = true] := by
    rw [← hN]
    exact SampleableType.natCast_card_mul_prEvent_uniformSample_bind _ _
  have hmain : NI * (NR * Pr{let b ← systematicMatrices σ >>= syndromeExperimentBody S r adv}[b =
      true]) ≤ NL * NR * Pr{let b ← ($ᵗ (Matrix (Fin c) (Fin n) F)) >>=
        syndromeExperimentBody S r (systematicReduction σ adv)}[b = true] := by
    rw [hsys, hunif, ← sum_systematize σ g]
    exact Finset.sum_le_sum fun H _ => hpoint H
  have hNL : NL ≠ 0 := by simp [NL]
  have hNR : NR ≠ 0 := by simp [NR]
  have hNLt : NL ≠ ⊤ := ENNReal.natCast_ne_top _
  have hNRt : NR ≠ ⊤ := ENNReal.natCast_ne_top _
  calc NI / NL * Pr{let b ← systematicMatrices σ >>= syndromeExperimentBody S r adv}[b = true]
      = (NI * (NR * Pr{let b ← systematicMatrices σ >>= syndromeExperimentBody S r adv}[b =
          true])) / (NL * NR) := by
        rw [ENNReal.div_eq_inv_mul, ENNReal.div_eq_inv_mul, ENNReal.mul_inv (Or.inl hNL)
          (Or.inl hNLt)]
        calc NL⁻¹ * NI * Pr{let b ← systematicMatrices σ >>= syndromeExperimentBody S r adv}[b =
              true]
            = NL⁻¹ * NI * (NR⁻¹ * NR) *
                Pr{let b ← systematicMatrices σ >>= syndromeExperimentBody S r adv}[b = true] := by
              rw [ENNReal.inv_mul_cancel hNR hNRt, mul_one]
          _ = _ := by ring
    _ ≤ (NL * NR * Pr{let b ← ($ᵗ (Matrix (Fin c) (Fin n) F)) >>=
          syndromeExperimentBody S r (systematicReduction σ adv)}[b = true]) / (NL * NR) :=
        ENNReal.div_le_div_right hmain _
    _ = _ := by
        rw [mul_comm, ENNReal.mul_div_cancel_right (mul_ne_zero hNL hNR)
          (ENNReal.mul_ne_top hNLt hNRt)]

end Probability

/-- **The number of invertible `c × c` matrices** over `F_q` is `∏_{i < c} (q^c - q^i)`, so the
factor of the systematic-form bounds is `∏_{i < c} (1 - q^{i - c})`. -/
theorem card_isUnit_det (F : Type) [Field F] [Fintype F] [DecidableEq F] (c : ℕ) :
    Fintype.card {L : Matrix (Fin c) (Fin c) F // IsUnit L.det} =
      ∏ i : Fin c, (Fintype.card F ^ c - Fintype.card F ^ (i : ℕ)) := by
  -- Invertible matrices are the units of the matrix ring, `GL c F`.
  let e : {L : Matrix (Fin c) (Fin c) F // IsUnit L.det} ≃ GL (Fin c) F :=
    { toFun L := ((Matrix.isUnit_iff_isUnit_det _).mpr L.2).unit
      invFun U := ⟨U.1, (Matrix.isUnit_iff_isUnit_det _).mp U.isUnit⟩
      left_inv L := Subtype.ext rfl
      right_inv U := Units.ext rfl }
  rw [← Nat.card_eq_fintype_card, Nat.card_congr e, Matrix.card_GL_field]

section Syndrome

variable (F : Type) [Field F] [Fintype F] [DecidableEq F] (c w m : ℕ)

omit [Fintype F] in
/-- Multiplying an instance on the left by an invertible matrix keeps its SD solutions. -/
theorem sdRel_mul_left {A : Matrix (Fin c) (Fin c) F} (hA : IsUnit A.det)
    (H : Matrix (Fin c) (Fin (w * m)) F) (y : Fin c → F) (x : Fin (w * m) → F) :
    sdRel F c w m (A * H, A *ᵥ y) x = sdRel F c w m (H, y) x := by
  have hinj : Function.Injective A.mulVec :=
    Matrix.mulVec_injective_iff_isUnit.mpr ((Matrix.isUnit_iff_isUnit_det A).mpr hA)
  simp only [sdRel, ← Matrix.mulVec_mulVec, hinj.eq_iff]

omit [Fintype F] in
/-- Multiplying an instance on the left by an invertible matrix keeps its RSD solutions. -/
theorem rsdRel_mul_left {A : Matrix (Fin c) (Fin c) F} (hA : IsUnit A.det)
    (H : Matrix (Fin c) (Fin (w * m)) F) (y : Fin c → F) (x : Fin (w * m) → F) :
    rsdRel F c w m (A * H, A *ᵥ y) x = rsdRel F c w m (H, y) x := by
  have hinj : Function.Injective A.mulVec :=
    Matrix.mulVec_injective_iff_isUnit.mpr ((Matrix.isUnit_iff_isUnit_det A).mpr hA)
  simp only [rsdRel, ← Matrix.mulVec_mulVec, hinj.eq_iff]

variable [Nonempty (RegularVec F w m)]

/-- The RSD experiment as a draw of the matrix followed by the experiment body. -/
theorem hardRelationExperiment_rsdGenerable (μ : ProbComp (Matrix (Fin c) (Fin (w * m)) F))
    (adv : SyndromeInstance F c w m → ProbComp (Fin (w * m) → F)) :
    hardRelationExperiment (rsdGenerable F c w m μ) adv =
      μ >>= syndromeExperimentBody (Subtype.val <$> ($ᵗ (RegularVec F w m))) (rsdRel F c w m) adv := by
  simp only [hardRelationExperiment, rsdGenerable, bind_assoc, pure_bind]
  refine congrArg (μ >>= ·) (funext fun H => ?_)
  simp [syndromeExperimentBody]

/-- The SD experiment as a draw of the matrix followed by the experiment body. -/
theorem hardRelationExperiment_sdGenerable (μ : ProbComp (Matrix (Fin c) (Fin (w * m)) F))
    (adv : SyndromeInstance F c w m → ProbComp (Fin (w * m) → F)) :
    hardRelationExperiment (sdGenerable F c w m μ) adv =
      μ >>= syndromeExperimentBody (Subtype.val <$> ($ᵗ (WeightVec F w m))) (sdRel F c w m) adv := by
  simp only [hardRelationExperiment, sdGenerable, bind_assoc, pure_bind]
  refine congrArg (μ >>= ·) (funext fun H => ?_)
  simp [syndromeExperimentBody]

variable [SampleableType F] {ρ : Type} [FinEnum ρ] (σ : Fin (w * m) ≃ Fin c ⊕ ρ)

/-- **RSD with systematic `H` is at least as hard as RSD with uniform `H`**, up to the
probability `p` that a uniform `c × c` matrix is invertible: a solver for systematic matrices
gives one for uniform matrices that succeeds `p` times as often. -/
theorem rsdGenerable_systematic_bound (adv : SyndromeInstance F c w m → ProbComp (Fin (w * m) → F)) :
    (Fintype.card {L : Matrix (Fin c) (Fin c) F // IsUnit L.det} : ℝ≥0∞) /
        Fintype.card (Matrix (Fin c) (Fin c) F) *
      Pr{let b ← hardRelationExperiment (rsdGenerable F c w m (systematicMatrices σ)) adv}[b =
        true] ≤
    Pr{let b ← hardRelationExperiment (rsdGenerable F c w m ($ᵗ (Matrix (Fin c) (Fin (w * m)) F)))
        (systematicReduction σ adv)}[b = true] := by
  rw [hardRelationExperiment_rsdGenerable, hardRelationExperiment_rsdGenerable]
  exact prEvent_systematicReduction σ _ _ (fun _ hA H y x => rsdRel_mul_left F c w m hA H y x) adv

/-- **SD with systematic `H` is at least as hard as SD with uniform `H`**, up to the same
factor: a solver for systematic matrices gives one for uniform matrices. -/
theorem sdGenerable_systematic_bound (adv : SyndromeInstance F c w m → ProbComp (Fin (w * m) → F)) :
    (Fintype.card {L : Matrix (Fin c) (Fin c) F // IsUnit L.det} : ℝ≥0∞) /
        Fintype.card (Matrix (Fin c) (Fin c) F) *
      Pr{let b ← hardRelationExperiment (sdGenerable F c w m (systematicMatrices σ)) adv}[b =
        true] ≤
    Pr{let b ← hardRelationExperiment (sdGenerable F c w m ($ᵗ (Matrix (Fin c) (Fin (w * m)) F)))
        (systematicReduction σ adv)}[b = true] := by
  rw [hardRelationExperiment_sdGenerable, hardRelationExperiment_sdGenerable]
  exact prEvent_systematicReduction σ _ _ (fun _ hA H y x => sdRel_mul_left F c w m hA H y x) adv

omit [Field F] [Fintype F] [DecidableEq F] [Nonempty (RegularVec F w m)] in
/-- Uniform matrices are invariant under column permutations. -/
theorem permColumns_uniform (π : Perm (Fin (w * m))) :
    (fun H => permColumns H π) <$> ($ᵗ (Matrix (Fin c) (Fin (w * m)) F)) =ᵈ
      ($ᵗ (Matrix (Fin c) (Fin (w * m)) F)) :=
  SampleableType.map_uniformSample_evalDistEq_of_bijective
    (Function.bijective_iff_has_inverse.mpr ⟨fun H => permColumns H π⁻¹,
      fun H => permColumns_inv H π, fun H => by
        simpa using permColumns_inv H π⁻¹⟩)

/-- **SD with uniform `H` reduces to RSD with systematic `H`** (Theorem 5.1 of the SDitH
specification, for the matrices SDitH uses): an RSD solver `adv` for systematic matrices gives
the SD solver `sdReduction (systematicReduction σ adv)` for uniform matrices, losing the
factor `m^w / (w m choose w)` of `sdReduction_bound` and the probability that a uniform
`c × c` matrix is invertible. -/
theorem sdReduction_systematic_bound
    (adv : SyndromeInstance F c w m → ProbComp (Fin (w * m) → F)) :
    ((m ^ w : ℕ) : ℝ≥0∞) / ((w * m).choose w : ℕ) *
        ((Fintype.card {L : Matrix (Fin c) (Fin c) F // IsUnit L.det} : ℝ≥0∞) /
          Fintype.card (Matrix (Fin c) (Fin c) F) *
        Pr{let b ← hardRelationExperiment (rsdGenerable F c w m (systematicMatrices σ)) adv}[b =
          true]) ≤
      Pr{let b ← (hardRelationExperiment
        (sdGenerable F c w m ($ᵗ (Matrix (Fin c) (Fin (w * m)) F)))
        (sdReduction F c w m (systematicReduction σ adv)))}[b = true] :=
  (mul_le_mul_right (rsdGenerable_systematic_bound F c w m σ adv) _).trans
    (sdReduction_bound F c w m _ (permColumns_uniform F c w m) _)

end Syndrome

end Assay
