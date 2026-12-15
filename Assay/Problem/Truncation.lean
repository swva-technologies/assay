/-
  Assay - machine-checked cryptographic reference specifications
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/hatter6822/Orbcrypt/blob/main/LICENSE
-/

module
public import Assay.Problem.Systematic
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.LinearAlgebra.Quotient.Card

/-!
# Truncated instances: the reduction of the SDitH specification's Theorem 5.1

Theorem 5.1 of the SDitH specification reduces syndrome decoding with `c + r` parity checks
(near the Gilbert–Varshamov bound) to regular syndrome decoding with only `c` of them: permute
the columns at random, drop the last `r` rows, run the RSD solver, and keep its answer if it
satisfies the dropped rows too. The answer satisfies them when it is the planted secret. The
specification then argues that the RSD solution is unique with probability about `e^{-1/θ}`
and multiplies, a step it calls heuristic: a solver's success may depend on how many solutions
an instance has, so the two events need not be independent.

Here the reduction is `truncReduction`, with two bounds in its place.

* `truncReduction_planted_bound` (exact): `m^w / C(w m, w)` times the probability that the
  solver returns the planted secret is at most the SD success of the reduction.
* `prEvent_rsd_le_planted_add`: the RSD success is at most the planted success plus the
  probability `δ` that the planted secret has a regular companion with the same syndrome; for
  uniform matrices `δ ≤ (R - 1) / q^c` with `R` regular vectors (`prEvent_collision_uniform_le`).

Together (`truncReduction_bound`):

  `m^w / C(w m, w) · (Pr[RSD solved] - δ) ≤ Pr[SD solved]`,

an additive replacement for the factor `e^{-1/θ}`. It is meaningful only when the RSD success
exceeds `δ`. Neither problem is assumed hard here.

## Main definitions

* `Assay.topRows`, `Assay.topSyndrome`, `Assay.truncReduction`.
* `Assay.plantedExperiment`, `Assay.collisionExperiment`.

## Main results

* `Assay.truncReduction_planted_bound`, `Assay.prEvent_rsd_le_planted_add`,
  `Assay.prEvent_collision_uniform_le`, `Assay.truncReduction_bound`.
-/

@[expose] public section

open OracleSpec OracleComp Matrix Equiv
open scoped ENNReal

namespace Assay

section Rows

variable {F : Type*} [Field F] {c r : ℕ} {ι : Type*}

/-- The first `c` of `c + r` rows. -/
def topRows (H : Matrix (Fin (c + r)) ι F) : Matrix (Fin c) ι F :=
  H.submatrix (Fin.castAdd r) id

/-- The first `c` of `c + r` syndrome entries. -/
def topSyndrome (y : Fin (c + r) → F) : Fin c → F :=
  y ∘ Fin.castAdd r

omit [Field F] in
/-- Dropping rows commutes with permuting columns. -/
theorem topRows_permColumns (H : Matrix (Fin (c + r)) ι F) (π : Perm ι) :
    topRows (permColumns H π) = permColumns (topRows H) π := rfl

/-- The syndrome under the first rows is the first entries of the syndrome. -/
theorem topRows_mulVec [Fintype ι] (H : Matrix (Fin (c + r)) ι F) (x : ι → F) :
    topRows H *ᵥ x = topSyndrome (H *ᵥ x) := rfl

end Rows

variable (F : Type) [Field F] [Fintype F] [DecidableEq F] (c r w m : ℕ)
  [Nonempty (RegularVec F w m)]

/-- **The reduction of Theorem 5.1**: permute the columns of `H` by a uniform `π`, drop all but
the first `c` rows and syndrome entries, run the RSD solver, and permute its answer back. -/
noncomputable def truncReduction (adv : SyndromeInstance F c w m → ProbComp (Fin (w * m) → F))
    (stmt : SyndromeInstance F (c + r) w m) : ProbComp (Fin (w * m) → F) := do
  let π ← $ᵗ Perm (Fin (w * m))
  let x ← adv (topRows (permColumns stmt.1 π), topSyndrome stmt.2)
  return permCode π x

/-- The RSD experiment scored against the planted secret: `H ← μ`, `x` uniform regular, and
success when the solver returns `x` itself. -/
noncomputable def plantedExperiment (μ : ProbComp (Matrix (Fin c) (Fin (w * m)) F))
    (adv : SyndromeInstance F c w m → ProbComp (Fin (w * m) → F)) : ProbComp Prop := do
  let H ← μ
  let x ← $ᵗ (RegularVec F w m)
  let x' ← adv (H, H *ᵥ x.1)
  return x' = x.1

/-- The event that a uniform regular secret has another regular vector with the same syndrome
under `H ← μ`. -/
noncomputable def collisionExperiment (μ : ProbComp (Matrix (Fin c) (Fin (w * m)) F)) :
    ProbComp Prop := do
  let H ← μ
  let x ← $ᵗ (RegularVec F w m)
  return ∃ x' : RegularVec F w m, x' ≠ x ∧ H *ᵥ x'.1 = H *ᵥ x.1

/-- **The exact bound.** If the matrix distribution `μ` on `c + r` rows is invariant under
column permutations, `m^w / (w m choose w)` times the probability that the RSD solver `adv`
returns the planted secret on the first `c` rows is at most the SD success probability of
`truncReduction adv`. -/
theorem truncReduction_planted_bound (μ : ProbComp (Matrix (Fin (c + r)) (Fin (w * m)) F))
    (hμ : ∀ π : Perm (Fin (w * m)), (fun H => permColumns H π) <$> μ =ᵈ μ)
    (adv : SyndromeInstance F c w m → ProbComp (Fin (w * m) → F)) :
    ((m ^ w : ℕ) : ℝ≥0∞) / ((w * m).choose w : ℕ) *
        prEvent (plantedExperiment F c w m (topRows <$> μ) adv) ≤
      Pr{let b ← (hardRelationExperiment (sdGenerable F (c + r) w m μ)
        (truncReduction F c r w m adv))}[b = true] := by
  classical
  -- `G H x`: run `adv` on the first rows of `(H, H x)` and check that it returns `x`.
  let G : Matrix (Fin (c + r)) (Fin (w * m)) F → (Fin (w * m) → F) → ProbComp Prop :=
    fun H x => adv (topRows H, topRows H *ᵥ x) >>= fun x' => pure (x' = x)
  let f : (Fin (w * m) → F) → ProbComp Prop := fun x => μ >>= fun H => G H x
  have hR : prEvent (plantedExperiment F c w m (topRows <$> μ) adv) =
      prEvent ($ᵗ (RegularVec F w m) >>= fun x => f x.1) := by
    simp only [plantedExperiment, G, f, bind_map_left]
    exact prEvent_bind_bind_swap _ _ _
  have hS : prEvent ($ᵗ (WeightVec F w m) >>= fun x => f x.1) ≤
      Pr{let b ← (hardRelationExperiment (sdGenerable F (c + r) w m μ)
        (truncReduction F c r w m adv))}[b = true] := by
    -- Returning the permuted secret solves SD; and the permuted instance is distributed as
    -- `(H, H x)` with `x` uniform of weight `w`, whatever `π`.
    have hlow : prEvent (μ >>= fun H => $ᵗ (WeightVec F w m) >>= fun x =>
        $ᵗ Perm (Fin (w * m)) >>= fun π => G (permColumns H π) (permCode π⁻¹ x.1)) ≤
        Pr{let b ← (hardRelationExperiment (sdGenerable F (c + r) w m μ)
          (truncReduction F c r w m adv))}[b = true] := by
      simp only [hardRelationExperiment, sdGenerable, truncReduction, G, bind_assoc, pure_bind,
        map_bind, map_pure]
      refine prEvent_bind_le _ _ _ fun H => prEvent_bind_le _ _ _ fun x =>
        prEvent_bind_le _ _ _ fun π => ?_
      have hsyn : topRows (permColumns H π) *ᵥ permCode π⁻¹ x.1 = topSyndrome (H *ᵥ x.1) := by
        rw [topRows_mulVec, mulVec_permColumns, permCode_permCode_inv]
      rw [hsyn]
      refine prEvent_bind_le _ _ _ fun x' => prEvent_pure_mono ?_
      rintro rfl
      refine decide_eq_true ⟨?_, ?_⟩
      · rw [permCode_permCode_inv]
      · rw [permCode_permCode_inv]; exact x.2
    have hkey : ∀ π : Perm (Fin (w * m)), (μ >>= fun H => $ᵗ (WeightVec F w m) >>= fun x =>
        G (permColumns H π) (permCode π⁻¹ x.1)) =ᵈ
          ($ᵗ (WeightVec F w m) >>= fun x => f x.1) := by
      intro π
      -- The permuted secret is uniform of weight `w`.
      let e : WeightVec F w m → WeightVec F w m := fun x =>
        ⟨permCode π⁻¹ x.1, by rw [hammingNorm_permCode]; exact x.2⟩
      have he : Function.Bijective e := by
        refine Function.bijective_iff_has_inverse.mpr
          ⟨fun x => ⟨permCode π x.1, by rw [hammingNorm_permCode]; exact x.2⟩,
            fun x => ?_, fun x => ?_⟩
        · exact Subtype.ext (permCode_permCode_inv π x.1)
        · exact Subtype.ext (permCode_inv_permCode π x.1)
      have hsec : ∀ H : Matrix (Fin (c + r)) (Fin (w * m)) F,
          ($ᵗ (WeightVec F w m) >>= fun x => G (permColumns H π) (permCode π⁻¹ x.1)) =ᵈ
          ($ᵗ (WeightVec F w m) >>= fun x => G (permColumns H π) x.1) := by
        intro H
        have h := (SampleableType.map_uniformSample_evalDistEq_of_bijective he).bind_left
          (fun x => G (permColumns H π) x.1)
        rw [bind_map_left] at h
        exact h
      refine (EvalDistEq.bind_right μ hsec).trans ?_
      -- The permuted matrix is distributed as `H`.
      have hmat := (hμ π).bind_left (fun H => $ᵗ (WeightVec F w m) >>= fun x => G H x.1)
      rw [bind_map_left] at hmat
      exact hmat.trans (EvalDistEq.bind_bind_swap _ _ _)
    have hdist : (μ >>= fun H => $ᵗ (WeightVec F w m) >>= fun x =>
        $ᵗ Perm (Fin (w * m)) >>= fun π => G (permColumns H π) (permCode π⁻¹ x.1)) =ᵈ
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

/-- Pointwise `f ≤ g + h` survives a common first draw. -/
theorem prEvent_bind_le_add {α : Type} (mx : ProbComp α) (f g h : α → ProbComp Prop)
    (hle : ∀ a, prEvent (f a) ≤ prEvent (g a) + prEvent (h a)) :
    prEvent (mx >>= f) ≤ prEvent (mx >>= g) + prEvent (mx >>= h) := by
  let : MeasurableSpace α := ⊤
  rw [prEvent_bind_of_discrete, prEvent_bind_of_discrete, prEvent_bind_of_discrete,
    ← MeasureTheory.lintegral_add_left Measurable.of_discrete]
  exact MeasureTheory.lintegral_mono hle

/-- A bound on the event after every first draw bounds the event after a random one. -/
theorem prEvent_bind_le_of_forall {α : Type} (mx : ProbComp α) (f : α → ProbComp Prop)
    (ε : ℝ≥0∞) (h : ∀ a, prEvent (f a) ≤ ε) : prEvent (mx >>= f) ≤ ε := by
  have h' := prEvent_bind_le_mul mx f (fun _ => pure True) ε (fun a => by simpa using h a)
  exact h'.trans (by simp)

/-- **Solved is planted or collided.** An RSD solution on `(H, H x)` that is not the planted
`x` is a second regular vector with the same syndrome, so the RSD success is at most the
planted success plus the collision probability. -/
theorem prEvent_rsd_le_planted_add (μ : ProbComp (Matrix (Fin c) (Fin (w * m)) F))
    (adv : SyndromeInstance F c w m → ProbComp (Fin (w * m) → F)) :
    Pr{let b ← hardRelationExperiment (rsdGenerable F c w m μ) adv}[b = true] ≤
      prEvent (plantedExperiment F c w m μ adv) + prEvent (collisionExperiment F c w m μ) := by
  simp only [hardRelationExperiment, rsdGenerable, plantedExperiment, collisionExperiment,
    bind_assoc, pure_bind, map_bind, map_pure]
  refine prEvent_bind_le_add _ _ _ _ fun H => prEvent_bind_le_add _ _ _ _ fun x => ?_
  calc prEvent (adv (H, H *ᵥ x.1) >>= fun x' => pure (rsdRel F c w m (H, H *ᵥ x.1) x' = true))
      ≤ prEvent (adv (H, H *ᵥ x.1) >>= fun x' => pure (x' = x.1 ∨
          ∃ y : RegularVec F w m, y ≠ x ∧ H *ᵥ y.1 = H *ᵥ x.1)) := by
        refine prEvent_bind_le _ _ _ fun x' => prEvent_pure_mono fun h => ?_
        have h := of_decide_eq_true h
        by_cases hx : x' = x.1
        · exact Or.inl hx
        · exact Or.inr ⟨⟨x', h.2⟩, fun h' => hx (congrArg Subtype.val h'), h.1⟩
    _ ≤ _ := by
        have h := prEvent_or_le (adv (H, H *ᵥ x.1)) (fun x' => x' = x.1)
          (fun _ => ∃ y : RegularVec F w m, y ≠ x ∧ H *ᵥ y.1 = H *ᵥ x.1)
        simp only [map_eq_bind_pure_comp, Function.comp_def] at h
        refine h.trans (add_le_add le_rfl ?_)
        exact (OracleComp.prEvent_bind_const _ _).le

/-- **The union bound on collisions.** If every nonzero vector is in the kernel of `H ← μ` with
probability at most `δ`, a uniform regular secret has another regular vector with the same
syndrome with probability at most `(R - 1) δ`, for `R` the number of regular vectors. -/
theorem prEvent_collision_le (μ : ProbComp (Matrix (Fin c) (Fin (w * m)) F)) (δ : ℝ≥0∞)
    (hker : ∀ v : Fin (w * m) → F, v ≠ 0 → Pr{let H ← μ}[H *ᵥ v = 0] ≤ δ) :
    prEvent (collisionExperiment F c w m μ) ≤
      ((Fintype.card (RegularVec F w m) - 1 : ℕ) : ℝ≥0∞) * δ := by
  classical
  simp only [collisionExperiment]
  rw [prEvent_bind_bind_swap]
  refine prEvent_bind_le_of_forall _ _ _ fun x => ?_
  have hcard : ((Finset.univ.erase x).card : ℝ≥0∞) =
      ((Fintype.card (RegularVec F w m) - 1 : ℕ) : ℝ≥0∞) := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ x), Finset.card_univ]
  have h := prEvent_exists_finset_le_card_mul (Finset.univ.erase x) μ
    (fun y H => H *ᵥ y.1 = H *ᵥ x.1) (ε := δ) fun y hy => by
      have hne : y.1 - x.1 ≠ 0 := sub_ne_zero.mpr fun h => (Finset.ne_of_mem_erase hy)
        (Subtype.ext h)
      refine le_trans (le_of_eq ?_) (hker _ hne)
      congr 2; funext H
      simp only [Matrix.mulVec_sub, sub_eq_zero]
  simp only [map_eq_bind_pure_comp, Function.comp_def] at h
  rw [← hcard]
  refine le_trans (le_of_eq ?_) h
  congr 2; funext H; congr 1
  simp only [Finset.mem_erase, Finset.mem_univ, and_true, ne_eq]

/-- For a nonzero `v`, a uniform `c`-row matrix has `v` in its kernel with probability
exactly `q^{-c}`. -/
theorem prEvent_mulVec_eq_zero_uniform [SampleableType F] {n : ℕ} (v : Fin n → F) (hv : v ≠ 0) :
    Pr{let H ← $ᵗ (Matrix (Fin c) (Fin n) F)}[H *ᵥ v = 0] =
      ((Fintype.card F ^ c : ℕ) : ℝ≥0∞)⁻¹ := by
  classical
  -- `H ↦ H v` is linear and onto, so its kernel has index `q^c`.
  obtain ⟨j, hj⟩ := Function.ne_iff.mp hv
  have hj : v j ≠ 0 := hj
  let L : Matrix (Fin c) (Fin n) F →ₗ[F] (Fin c → F) :=
    { toFun := fun H => H *ᵥ v
      map_add' := fun H H' => Matrix.add_mulVec H H' v
      map_smul' := fun a H => Matrix.smul_mulVec a H v }
  have hsurj : Function.Surjective L := by
    intro y
    refine ⟨Matrix.of fun i k => if k = j then y i / v j else 0, funext fun i => ?_⟩
    simp [L, Matrix.mulVec, dotProduct, div_mul_cancel₀ _ hj]
  have hrange : LinearMap.range L = ⊤ := LinearMap.range_eq_top.mpr hsurj
  have hcard : Nat.card (Matrix (Fin c) (Fin n) F) =
      Nat.card (LinearMap.ker L) * Fintype.card F ^ c := by
    rw [Submodule.card_eq_card_quotient_mul_card (LinearMap.ker L), mul_comm,
      Nat.card_congr ((L.quotKerEquivRange).toEquiv.trans
        ((LinearEquiv.ofEq _ _ hrange).trans (LinearEquiv.ofTop ⊤ rfl)).toEquiv),
      Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_fin, mul_comm]
  have hfil : (Finset.univ.filter fun H : Matrix (Fin c) (Fin n) F => H *ᵥ v = 0).card =
      Nat.card (LinearMap.ker L) := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    congr 1; ext H; simp [L]
  rw [SampleableType.prEvent_uniformSample, hfil, ← Nat.card_eq_fintype_card, hcard, Nat.cast_mul]
  have h0 : (Nat.card (LinearMap.ker L) : ℝ≥0∞) ≠ 0 := by
    have : 0 < Nat.card (LinearMap.ker L) := Nat.card_pos
    exact_mod_cast this.ne'
  rw [ENNReal.div_eq_inv_mul, ENNReal.mul_inv (Or.inl h0) (Or.inl (by simp)),
    mul_comm, ← mul_assoc, ENNReal.mul_inv_cancel h0 (by simp), one_mul]

section Uniform

variable [SampleableType F] {ι : Type} [FinEnum ι]

/-- Stack `A` above `B`. -/
def stackRows (A : Matrix (Fin c) ι F) (B : Matrix (Fin r) ι F) :
    Matrix (Fin (c + r)) ι F :=
  Matrix.of fun i k => Fin.addCases (fun a => A a k) (fun b => B b k) i

omit [Field F] [Fintype F] [DecidableEq F] [Nonempty (RegularVec F w m)] [SampleableType F]
  [FinEnum ι] in
/-- Stacking is a bijection from pairs of blocks. -/
theorem stackRows_bijective :
    Function.Bijective (Function.uncurry (stackRows F c r (ι := ι))) := by
  refine Function.bijective_iff_has_inverse.mpr
    ⟨fun H => (topRows H, H.submatrix (Fin.natAdd c) id), fun p => ?_, fun H => ?_⟩
  · obtain ⟨A, B⟩ := p
    ext i k <;> simp [stackRows, topRows]
  · ext i k
    refine Fin.addCases (fun a => ?_) (fun b => ?_) i <;> simp [stackRows, topRows]

omit [Field F] [Fintype F] [DecidableEq F] [Nonempty (RegularVec F w m)] in
/-- The first `c` rows of a uniform `(c + r)`-row matrix are a uniform `c`-row matrix. -/
theorem topRows_uniform :
    topRows <$> ($ᵗ (Matrix (Fin (c + r)) ι F)) =ᵈ ($ᵗ (Matrix (Fin c) ι F)) := by
  have h := (SampleableType.evalDistEq_uniformSample_pair_of_bijective
    (stackRows_bijective F c r (ι := ι))).symm.bind_left (fun H => pure (topRows H))
  rw [map_eq_bind_pure_comp]
  refine h.trans ?_
  simp only [bind_assoc, pure_bind]
  have htop : ∀ (A : Matrix (Fin c) ι F) (B : Matrix (Fin r) ι F),
      topRows (stackRows F c r A B) = A := fun A B => by ext i k; simp [stackRows, topRows]
  simp only [htop]
  refine (EvalDistEq.bind_right _ fun A => EvalDistEq.bind_const _ _).trans ?_
  rw [bind_pure]

/-- **The reduction of Theorem 5.1, without the heuristic.** For uniform parity-check
matrices, an RSD solver `adv` on `c` rows gives the SD solver `truncReduction adv` on `c + r`
rows with

  `m^w / C(w m, w) · Pr[adv solves RSD] ≤ Pr[truncReduction adv solves SD]
      + m^w / C(w m, w) · (R - 1) / q^c`,

for `R` the number of regular vectors: the specification's factor `e^{-1/θ}` becomes the
additive term `(R - 1) / q^c`, the expected number of other regular vectors with the planted
secret's syndrome. -/
theorem truncReduction_bound
    (adv : SyndromeInstance F c w m → ProbComp (Fin (w * m) → F)) :
    ((m ^ w : ℕ) : ℝ≥0∞) / ((w * m).choose w : ℕ) *
        Pr{let b ← (hardRelationExperiment
          (rsdGenerable F c w m ($ᵗ (Matrix (Fin c) (Fin (w * m)) F))) adv)}[b = true] ≤
      Pr{let b ← (hardRelationExperiment
          (sdGenerable F (c + r) w m ($ᵗ (Matrix (Fin (c + r)) (Fin (w * m)) F)))
          (truncReduction F c r w m adv))}[b = true] +
        ((m ^ w : ℕ) : ℝ≥0∞) / ((w * m).choose w : ℕ) *
          (((Fintype.card (RegularVec F w m) - 1 : ℕ) : ℝ≥0∞) *
            ((Fintype.card F ^ c : ℕ) : ℝ≥0∞)⁻¹) := by
  set k := ((m ^ w : ℕ) : ℝ≥0∞) / ((w * m).choose w : ℕ)
  -- The planted experiment on the first rows of a uniform matrix is the one on a uniform matrix.
  have hplanted : prEvent (plantedExperiment F c w m
      (topRows <$> ($ᵗ (Matrix (Fin (c + r)) (Fin (w * m)) F))) adv) =
      prEvent (plantedExperiment F c w m ($ᵗ (Matrix (Fin c) (Fin (w * m)) F)) adv) := by
    have h := (topRows_uniform F c r (ι := Fin (w * m))).bind_left (fun H =>
      $ᵗ (RegularVec F w m) >>= fun x => adv (H, H *ᵥ x.1) >>= fun x' => pure (x' = x.1))
    have heq := h.prEvent_eq id
    simp only [id_map] at heq
    exact heq
  have hexact := truncReduction_planted_bound F c r w m _ (permColumns_uniform F (c + r) w m) adv
  rw [hplanted] at hexact
  have hcoll := prEvent_collision_le F c w m ($ᵗ (Matrix (Fin c) (Fin (w * m)) F)) _
    fun v hv => (prEvent_mulVec_eq_zero_uniform F c v hv).le
  calc k * Pr{let b ← (hardRelationExperiment
          (rsdGenerable F c w m ($ᵗ (Matrix (Fin c) (Fin (w * m)) F))) adv)}[b = true]
      ≤ k * (prEvent (plantedExperiment F c w m ($ᵗ (Matrix (Fin c) (Fin (w * m)) F)) adv) +
          prEvent (collisionExperiment F c w m ($ᵗ (Matrix (Fin c) (Fin (w * m)) F)))) :=
        mul_le_mul_right (prEvent_rsd_le_planted_add F c w m _ adv) k
    _ = k * prEvent (plantedExperiment F c w m ($ᵗ (Matrix (Fin c) (Fin (w * m)) F)) adv) +
          k * prEvent (collisionExperiment F c w m ($ᵗ (Matrix (Fin c) (Fin (w * m)) F))) :=
        mul_add _ _ _
    _ ≤ _ := add_le_add hexact (mul_le_mul_right hcoll k)

end Uniform

end Assay
