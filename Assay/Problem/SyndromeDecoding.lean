/-
  Assay - machine-checked cryptographic reference specifications
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/hatter6822/Orbcrypt/blob/main/LICENSE
-/

module

public import Assay.Hardness.SyndromeDecoding
public import Assay.MultiTarget

/-!
# Syndrome decoding problems and the reduction from SD to regular SD

The syndrome decoding problem (SD) and its regular variant (RSD) as `GenerableRelation`s, the
search problems of VCVio's `hardRelationExperiment`: a parity-check matrix `H` drawn from a
distribution `μ`, a secret `x` uniform among the vectors of weight `w` (SD) or among the regular
vectors (RSD), the instance `(H, H x)`, and the relation "`H x' = y` and `x'` has weight `w`"
(SD), respectively "`H x' = y` and `x'` is regular" (RSD).

`sdReduction adv` solves SD with an RSD solver `adv`: it permutes the columns of `H` at random,
runs `adv`, and permutes the answer back. When `μ` is invariant under column permutations (for
instance uniform `H`), the permuted secret is uniform of weight `w`, and it is regular with
probability `m^w / (w m choose w)`; then it is uniform among the regular vectors, so

  `m^w / (w m choose w) · Pr[adv solves RSD] ≤ Pr[sdReduction adv solves SD]`

(`sdReduction_bound`). This is the reduction behind Theorem 5.1 of the SDitH specification:
regular syndrome decoding is at least as hard as syndrome decoding, up to that factor, with
the same number of parity checks on both sides. The specification's version drops parity checks
on the RSD side; `Assay.Problem.Truncation` proves it with an additive collision term. Neither problem is assumed hard here: a security statement cites the experiment on its right.

## Main definitions

* `Assay.sdRel`, `Assay.rsdRel` — the two relations.
* `Assay.sdGenerable`, `Assay.rsdGenerable` — the instance distributions.
* `Assay.sdReduction` — the reduction.

## Main results

* `Assay.sdRel_of_rsdRel` — an RSD solution is an SD solution.
* `Assay.sdReduction_bound` — the reduction's bound.
-/

@[expose] public section

open OracleSpec OracleComp Matrix Equiv
open scoped ENNReal

namespace Assay

variable (F : Type) [Field F] [Fintype F] [DecidableEq F] (c w m : ℕ)

/-- An SD instance: a parity-check matrix with `c` rows and `w m` columns, and a syndrome. -/
abbrev SyndromeInstance := Matrix (Fin c) (Fin (w * m)) F × (Fin c → F)

/-- The SD relation: `x` has weight `w` and syndrome `y` under `H`. -/
def sdRel (stmt : SyndromeInstance F c w m) (x : Fin (w * m) → F) : Bool :=
  decide (stmt.1 *ᵥ x = stmt.2 ∧ hammingNorm x = w)

/-- The RSD relation: `x` is regular (one nonzero position in each of the `w` blocks of `m`
positions) and has syndrome `y` under `H`. -/
def rsdRel (stmt : SyndromeInstance F c w m) (x : Fin (w * m) → F) : Bool :=
  decide (stmt.1 *ᵥ x = stmt.2 ∧ IsRegular x)

omit [Fintype F] in
/-- An RSD solution is an SD solution. -/
theorem sdRel_of_rsdRel {stmt : SyndromeInstance F c w m} {x : Fin (w * m) → F}
    (h : rsdRel F c w m stmt x = true) : sdRel F c w m stmt x = true := by
  have h := of_decide_eq_true h
  exact decide_eq_true ⟨h.1, hammingNorm_of_isRegular h.2⟩

/-- The vectors of weight `w`. -/
abbrev WeightVec := {x : Fin (w * m) → F // hammingNorm x = w}

/-- The regular vectors. -/
abbrev RegularVec := {x : Fin (w * m) → F // IsRegular x}

variable [Nonempty (RegularVec F w m)]

instance : Nonempty (WeightVec F w m) :=
  let ⟨x⟩ := ‹Nonempty (RegularVec F w m)›
  ⟨⟨x.1, hammingNorm_of_isRegular x.2⟩⟩

/-- Uniform sampling of the vectors of weight `w`. -/
noncomputable instance : SampleableType (WeightVec F w m) := SampleableType.subtype _ _

/-- Uniform sampling of the regular vectors. -/
noncomputable instance : SampleableType (RegularVec F w m) := SampleableType.subtype _ _

/-- SD on the matrix distribution `μ`: `H ← μ`, `x` uniform of weight `w`, instance
`(H, H x)`. -/
noncomputable def sdGenerable (μ : ProbComp (Matrix (Fin c) (Fin (w * m)) F)) :
    GenerableRelation (SyndromeInstance F c w m) (Fin (w * m) → F) (sdRel F c w m) where
  gen := do
    let H ← μ
    let x ← $ᵗ (WeightVec F w m)
    return ((H, H *ᵥ x.1), x.1)
  gen_sound := by
    intro stmt x h
    simp only [mem_support_bind_iff, mem_support_pure_iff, Prod.mk.injEq] at h
    obtain ⟨H, -, x', -, rfl, rfl⟩ := h
    exact decide_eq_true ⟨rfl, x'.2⟩

/-- RSD on the matrix distribution `μ`: `H ← μ`, `x` uniform among the regular vectors,
instance `(H, H x)`. -/
noncomputable def rsdGenerable (μ : ProbComp (Matrix (Fin c) (Fin (w * m)) F)) :
    GenerableRelation (SyndromeInstance F c w m) (Fin (w * m) → F) (rsdRel F c w m) where
  gen := do
    let H ← μ
    let x ← $ᵗ (RegularVec F w m)
    return ((H, H *ᵥ x.1), x.1)
  gen_sound := by
    intro stmt x h
    simp only [mem_support_bind_iff, mem_support_pure_iff, Prod.mk.injEq] at h
    obtain ⟨H, -, x', -, rfl, rfl⟩ := h
    exact decide_eq_true ⟨rfl, x'.2⟩

/-- The reduction from SD to RSD: permute the columns of `H` by a uniform `π`, run the RSD
solver, and permute its answer back. -/
noncomputable def sdReduction (adv : SyndromeInstance F c w m → ProbComp (Fin (w * m) → F))
    (stmt : SyndromeInstance F c w m) : ProbComp (Fin (w * m) → F) := do
  let π ← $ᵗ Perm (Fin (w * m))
  let x ← adv (permColumns stmt.1 π, stmt.2)
  return permCode π x

omit [Fintype F] [Nonempty (RegularVec F w m)] in
/-- Some regular vector exists only if `w ≤ w m`, so `w m choose w ≠ 0`. -/
theorem choose_ne_zero_of_regular (x : RegularVec F w m) : (w * m).choose w ≠ 0 := by
  have hcard := hammingNorm_of_isRegular x.2
  have hle : w ≤ w * m := by
    have h := Finset.card_le_univ (nonzeroSupport x.1)
    rwa [Fintype.card_fin, ← hammingNorm_eq_card_nonzeroSupport, hcard] at h
  exact (Nat.choose_pos hle).ne'

/-- Averaging over the secret: the event after a uniform weight-`w` secret has probability at
least `m^w / (w m choose w)` times the event after a uniform regular secret, since the regular
vectors are that fraction of the weight-`w` vectors (`card_regular_mul_choose`). -/
theorem prEvent_weightVec_ge (f : (Fin (w * m) → F) → ProbComp Prop) :
    ((m ^ w : ℕ) : ℝ≥0∞) / ((w * m).choose w : ℕ) *
        prEvent ($ᵗ (RegularVec F w m) >>= fun x => f x.1) ≤
      prEvent ($ᵗ (WeightVec F w m) >>= fun x => f x.1) := by
  -- `card · Pr` is the sum over the secrets; the regular ones are among those of weight `w`.
  classical
  obtain ⟨x₀⟩ := ‹Nonempty (RegularVec F w m)›
  set PR := prEvent ($ᵗ (RegularVec F w m) >>= fun x => f x.1)
  set PW := prEvent ($ᵗ (WeightVec F w m) >>= fun x => f x.1)
  have hR := SampleableType.natCast_card_mul_prEvent_uniformSample_bind (α := RegularVec F w m)
    (fun x => f x.1) (fun P => P)
  have hW := SampleableType.natCast_card_mul_prEvent_uniformSample_bind (α := WeightVec F w m)
    (fun x => f x.1) (fun P => P)
  simp only [id_map'] at hR hW
  have hsub : ∑ x : RegularVec F w m, prEvent (f x.1) ≤
      ∑ x : WeightVec F w m, prEvent (f x.1) := by
    rw [← Finset.sum_subtype (Finset.univ.filter fun x : Fin (w * m) → F => IsRegular x)
        (by simp) (fun x => prEvent (f x)),
      ← Finset.sum_subtype (Finset.univ.filter fun x : Fin (w * m) → F => hammingNorm x = w)
        (by simp) (fun x => prEvent (f x))]
    refine Finset.sum_le_sum_of_subset fun x hx => ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
    exact hammingNorm_of_isRegular hx
  have hcount := card_regular_mul_choose (F := F) (w := w) (m := m)
  rw [← Fintype.card_subtype, ← Fintype.card_subtype] at hcount
  have hcount' : (Fintype.card (RegularVec F w m) : ℝ≥0∞) * ((w * m).choose w : ℕ) =
      ((m ^ w : ℕ) : ℝ≥0∞) * Fintype.card (WeightVec F w m) := by
    exact_mod_cast hcount
  have hC : (((w * m).choose w : ℕ) : ℝ≥0∞) ≠ 0 := by
    exact_mod_cast choose_ne_zero_of_regular F w m x₀
  have hW0 : (Fintype.card (WeightVec F w m) : ℝ≥0∞) ≠ 0 := by
    exact_mod_cast Fintype.card_ne_zero
  rw [mul_comm, ← mul_div_assoc]
  refine ENNReal.div_le_of_le_mul ?_
  refine (ENNReal.mul_le_mul_iff_right hW0 (by simp)).mp ?_
  calc (Fintype.card (WeightVec F w m) : ℝ≥0∞) * (PR * ((m ^ w : ℕ) : ℝ≥0∞))
      = (((w * m).choose w : ℕ) : ℝ≥0∞) * (Fintype.card (RegularVec F w m) * PR) := by
        calc _ = PR * (((m ^ w : ℕ) : ℝ≥0∞) * Fintype.card (WeightVec F w m)) := by ring
          _ = PR * ((Fintype.card (RegularVec F w m) : ℝ≥0∞) * ((w * m).choose w : ℕ)) := by
            rw [hcount']
          _ = _ := by ring
    _ ≤ (((w * m).choose w : ℕ) : ℝ≥0∞) * (Fintype.card (WeightVec F w m) * PW) := by
        rw [hR, hW]; gcongr
    _ = (Fintype.card (WeightVec F w m) : ℝ≥0∞) *
          (PW * (((w * m).choose w : ℕ) : ℝ≥0∞)) := by
        ring

/-- **Reduction from SD to RSD.** If the matrix distribution `μ` is invariant under column
permutations, the RSD solver `adv` succeeds with probability at most `(w m choose w) / m^w`
times the SD success probability of `sdReduction adv`. -/
theorem sdReduction_bound (μ : ProbComp (Matrix (Fin c) (Fin (w * m)) F))
    (hμ : ∀ π : Perm (Fin (w * m)), (fun H => permColumns H π) <$> μ =ᵈ μ)
    (adv : SyndromeInstance F c w m → ProbComp (Fin (w * m) → F)) :
    ((m ^ w : ℕ) : ℝ≥0∞) / ((w * m).choose w : ℕ) *
        Pr{let r ← hardRelationExperiment (rsdGenerable F c w m μ) adv}[r = true] ≤
      Pr{let r ← (hardRelationExperiment (sdGenerable F c w m μ)
        (sdReduction F c w m adv))}[r = true] := by
  classical
  -- `G st`: run `adv` on `st` and check its answer against RSD.
  let G : SyndromeInstance F c w m → ProbComp Prop := fun st => do
    let x' ← adv st
    pure (rsdRel F c w m st x' = true)
  let f : (Fin (w * m) → F) → ProbComp Prop := fun x => μ >>= fun H => G (H, H *ᵥ x)
  have hR : Pr{let r ← hardRelationExperiment (rsdGenerable F c w m μ) adv}[r = true] =
      prEvent ($ᵗ (RegularVec F w m) >>= fun x => f x.1) := by
    simp only [hardRelationExperiment, rsdGenerable, G, f, bind_assoc, pure_bind, map_bind,
      map_pure]
    exact prEvent_bind_bind_swap _ _ _
  have hS : prEvent ($ᵗ (WeightVec F w m) >>= fun x => f x.1) ≤
      Pr{let r ← (hardRelationExperiment (sdGenerable F c w m μ)
        (sdReduction F c w m adv))}[r = true] := by
    -- A regular answer for the permuted instance, permuted back, solves SD; and the permuted
    -- instance is distributed as `(H, H x)` with `x` uniform of weight `w`, whatever `π`.
    have hlow : prEvent (μ >>= fun H => $ᵗ (WeightVec F w m) >>= fun x =>
        $ᵗ Perm (Fin (w * m)) >>= fun π => G (permColumns H π, H *ᵥ x.1)) ≤
        Pr{let r ← (hardRelationExperiment (sdGenerable F c w m μ)
          (sdReduction F c w m adv))}[r = true] := by
      simp only [hardRelationExperiment, sdGenerable, sdReduction, G, bind_assoc, pure_bind,
        map_bind, map_pure]
      refine prEvent_bind_le _ _ _ fun H => prEvent_bind_le _ _ _ fun x =>
        prEvent_bind_le _ _ _ fun π => prEvent_bind_le _ _ _ fun x' => prEvent_pure_mono ?_
      intro h
      have h := of_decide_eq_true h
      refine decide_eq_true ⟨?_, ?_⟩
      · rw [← h.1, mulVec_permColumns]
      · rw [hammingNorm_permCode]; exact hammingNorm_of_isRegular h.2
    have hkey : ∀ π : Perm (Fin (w * m)), (μ >>= fun H => $ᵗ (WeightVec F w m) >>= fun x =>
        G (permColumns H π, H *ᵥ x.1)) =ᵈ ($ᵗ (WeightVec F w m) >>= fun x => f x.1) := by
      intro π
      -- Write `H x` as `permColumns H π` applied to the permuted secret.
      have hrw : (μ >>= fun H => $ᵗ (WeightVec F w m) >>= fun x =>
          G (permColumns H π, H *ᵥ x.1)) = (μ >>= fun H => $ᵗ (WeightVec F w m) >>= fun x =>
          G (permColumns H π, permColumns H π *ᵥ permCode π⁻¹ x.1)) := by
        simp only [mulVec_permColumns, permCode_permCode_inv]
      rw [hrw]
      -- The permuted secret is uniform of weight `w`.
      let e : WeightVec F w m → WeightVec F w m := fun x =>
        ⟨permCode π⁻¹ x.1, by rw [hammingNorm_permCode]; exact x.2⟩
      have he : Function.Bijective e := by
        refine Function.bijective_iff_has_inverse.mpr
          ⟨fun x => ⟨permCode π x.1, by rw [hammingNorm_permCode]; exact x.2⟩,
            fun x => ?_, fun x => ?_⟩
        · exact Subtype.ext (permCode_permCode_inv π x.1)
        · exact Subtype.ext (permCode_inv_permCode π x.1)
      have hsec : ∀ H : Matrix (Fin c) (Fin (w * m)) F,
          ($ᵗ (WeightVec F w m) >>= fun x =>
            G (permColumns H π, permColumns H π *ᵥ permCode π⁻¹ x.1)) =ᵈ
          ($ᵗ (WeightVec F w m) >>= fun x =>
            G (permColumns H π, permColumns H π *ᵥ x.1)) := by
        intro H
        have h := (SampleableType.map_uniformSample_evalDistEq_of_bijective he).bind_left
          (fun x => G (permColumns H π, permColumns H π *ᵥ x.1))
        rw [bind_map_left] at h
        exact h
      refine (EvalDistEq.bind_right μ hsec).trans ?_
      -- The permuted matrix is distributed as `H`.
      have hmat := (hμ π).bind_left (fun H => $ᵗ (WeightVec F w m) >>= fun x =>
        G (H, H *ᵥ x.1))
      rw [bind_map_left] at hmat
      exact hmat.trans (EvalDistEq.bind_bind_swap _ _ _)
    have hdist : (μ >>= fun H => $ᵗ (WeightVec F w m) >>= fun x =>
        $ᵗ Perm (Fin (w * m)) >>= fun π => G (permColumns H π, H *ᵥ x.1)) =ᵈ
        ($ᵗ (WeightVec F w m) >>= fun x => f x.1) := by
      refine (EvalDistEq.bind_right μ fun H => EvalDistEq.bind_bind_swap _ _ _).trans ?_
      refine (EvalDistEq.bind_bind_swap _ _ _).trans ?_
      refine (EvalDistEq.bind_right _ hkey).trans ?_
      exact EvalDistEq.bind_const _ _
    have heq := hdist.prEvent_eq id
    simp only [id_map] at heq
    rw [← heq]
    exact hlow
  rw [hR]
  exact (prEvent_weightVec_ge F w m f).trans hS

end Assay
