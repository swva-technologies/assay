/-
  Assay - machine-checked cryptographic reference specifications
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/hatter6822/Orbcrypt/blob/main/LICENSE
-/

module
public import Assay.Signature
public import Assay.Problem.Basic

/-!
# From the two-key problem to the multi-target problem

The multi-key signatures (`mkSignature_euf_cma_bound`) bound forgery by the
multi-target problem: given `s` keys `x_i = g_i • x₀`, find `i ≠ j` and an
element carrying `x_i` to `x_j` (`mkCollision`). This file reduces the
two-key problem of `gaGenerable` (given `(x₀, g • x₀)`, find `g'` with
`g' • x₀ = g • x₀`) to it, losing a factor `2`.

The reduction `mkSelfReduction adv` receives `(x₀, x₁)`, draws bits `b` and a
family `g`, and gives `adv` the keys `(g i * (g 0)⁻¹) • y_i`, where `y_i` is
`x₁` when `b i` holds and `i ≠ 0`, and `x₀` otherwise. Since `x₁` is in the
orbit of `x₀`, these keys are distributed exactly as `mkKeyGen`'s, whatever
the bits, so `adv`'s view is independent of `b`. A collision between keys `i`
and `j` with different flags yields a relation between `x₀` and `x₁`; the
reduction tries every ordered pair. For each `i ≠ j` the flags differ with
probability `1/2`.

## Main results

* `mkSelfReduction_bound` — the multi-target success probability of `adv`
  is at most twice the two-key success probability of `mkSelfReduction adv`.
-/

@[expose] public section

open OracleSpec OracleComp MeasureTheory
open ChallengeVerifyProtocol (parallelSpecialSim restrictTranscript)
open scoped ENNReal

namespace Assay

variable (G : Type) [Group G] [SampleableType G]
attribute [local instance] groupInhabited
variable (X : Type) [MulAction G X] [DecidableEq X]
variable (s : ℕ) [NeZero s]

/-- The flag of key `i`: whether it embeds `x₁`. Key `0` never does. -/
def mkFlag (b : Fin s → Bool) (i : Fin s) : Bool := b i && decide (i ≠ 0)

/-- The keys given to the multi-target adversary: `(g i * (g 0)⁻¹) • y_i`,
with `y_i = x₁` when the flag of `i` is set and `x₀` otherwise. -/
def mkEmbedKeys (x₀ x₁ : X) (b : Fin s → Bool) (g : Fin s → G) : Fin s → X :=
  fun i => (g i * (g 0)⁻¹) • (if mkFlag s b i then x₁ else x₀)

/-- The candidate element from a collision between keys `i` and `j`:
`(u_j)⁻¹ * (gs j * (gs i)⁻¹) * u_i` with `u_k := g k * (g 0)⁻¹`. -/
def mkCandidate (g gs : Fin s → G) (i j : Fin s) : G :=
  (g j * (g 0)⁻¹)⁻¹ * (gs j * (gs i)⁻¹) * (g i * (g 0)⁻¹)

/-- The candidates for every ordered pair of keys. -/
def mkCandidates (g gs : Fin s → G) : List G :=
  (List.finRange s).flatMap fun i => (List.finRange s).map fun j => mkCandidate G s g gs i j

/-- The random self-reduction: embed `(x₀, x₁)` into `s` keys with random
flags, run the multi-target adversary, and return the first candidate that
carries `x₀` to `x₁` (or `1` if none does). -/
def mkSelfReduction (adv : (Fin s → X) → ProbComp (Fin s → G)) (stmt : X × X) :
    ProbComp G := do
  let b ← $ᵗ (Fin s → Bool)
  let g ← $ᵗ (Fin s → G)
  let gs ← adv (mkEmbedKeys G X s stmt.1 stmt.2 b g)
  return ((mkCandidates G s g gs).find? fun c => decide (c • stmt.1 = stmt.2)).getD 1

omit [SampleableType G] in
/-- A collision between keys whose flags differ makes the reduction succeed. -/
theorem gaRel_mkSelfReduction_output {x₀ x₁ : X} {b : Fin s → Bool} {g gs : Fin s → G}
    {i j : Fin s} (hcol : (gs j * (gs i)⁻¹) • mkEmbedKeys G X s x₀ x₁ b g i =
      mkEmbedKeys G X s x₀ x₁ b g j)
    (hflag : mkFlag s b i ≠ mkFlag s b j) :
    gaRel G X (x₀, x₁)
      (((mkCandidates G s g gs).find? fun c => decide (c • x₀ = x₁)).getD 1) = true := by
  -- Some candidate carries `x₀` to `x₁`; `find?` then returns one that does.
  have hex : ∃ c ∈ mkCandidates G s g gs, c • x₀ = x₁ := by
    simp only [mkEmbedKeys] at hcol
    cases hi : mkFlag s b i <;> cases hj : mkFlag s b j <;> simp only [hi, hj] at hflag hcol
    · exact absurd rfl hflag
    · refine ⟨mkCandidate G s g gs i j, ?_, ?_⟩
      · simp [mkCandidates]
      · simp only [mkCandidate, Bool.false_eq_true, ite_false, ite_true] at hcol ⊢
        rw [mul_smul, mul_smul, hcol, inv_smul_smul]
    · refine ⟨mkCandidate G s g gs j i, ?_, ?_⟩
      · simp [mkCandidates]
      · simp only [mkCandidate, Bool.false_eq_true, ite_false, ite_true] at hcol ⊢
        rw [mul_smul, mul_smul, ← hcol, ← mul_smul, ← mul_smul]
        simp only [mul_assoc, mul_inv_rev, inv_inv, inv_mul_cancel_left]
        rw [smul_smul]
        simp [mul_assoc]
    · exact absurd rfl hflag
  obtain ⟨c, hc, hcx⟩ := hex
  have hsome : ((mkCandidates G s g gs).find? fun c => decide (c • x₀ = x₁)).isSome := by
    rw [List.find?_isSome]
    exact ⟨c, hc, decide_eq_true hcx⟩
  obtain ⟨c', hc'⟩ := Option.isSome_iff_exists.mp hsome
  have hp := List.find?_some hc'
  simp only [hc', Option.getD_some, gaRel]
  simpa using hp

/-- Shift a family `g` by offsets `c`: `g i * ((g 0)⁻¹ * c i * g 0)`. With `c 0 = 1`
it fixes `g 0` and is a bijection, so it preserves the uniform distribution. -/
def mkShift (c : Fin s → G) (g : Fin s → G) : Fin s → G :=
  fun i => g i * ((g 0)⁻¹ * c i * g 0)

omit [SampleableType G] in
/-- With `c 0 = 1` the shift fixes the first element. -/
theorem mkShift_zero {c : Fin s → G} (hc : c 0 = 1) (g : Fin s → G) :
    mkShift G s c g 0 = g 0 := by
  simp [mkShift, hc]

omit [SampleableType G] in
/-- With `c 0 = 1` the shift is a bijection of families. -/
theorem mkShift_bijective {c : Fin s → G} (hc : c 0 = 1) :
    Function.Bijective (mkShift G s c) := by
  refine Function.bijective_iff_has_inverse.mpr
    ⟨fun g i => g i * ((g 0)⁻¹ * c i * g 0)⁻¹, fun g => ?_, fun g => ?_⟩
  · funext i
    simp only [mkShift_zero G s hc]
    simp only [mkShift]
    group
  · have h0 : (g 0 * ((g 0)⁻¹ * c 0 * g 0)⁻¹) = g 0 := by simp [hc]
    funext i
    simp only [mkShift, h0]
    group

/-- The offset of key `i`: the secret `gsec` when its flag is set, `1` otherwise. -/
def mkOffset (gsec : G) (b : Fin s → Bool) : Fin s → G :=
  fun i => if mkFlag s b i then gsec else 1

omit [SampleableType G] in
/-- Key `0` has offset `1`. -/
theorem mkOffset_zero (gsec : G) (b : Fin s → Bool) : mkOffset G s gsec b 0 = 1 := by
  simp [mkOffset, mkFlag]

omit [SampleableType G] [DecidableEq X] in
/-- For `x₁ = gsec • x₀`, the embedded keys are `mkKeyGen`'s keys for the shifted family. -/
theorem mkEmbedKeys_eq (x₀ : X) (gsec : G) (b : Fin s → Bool) (g : Fin s → G) :
    mkEmbedKeys G X s x₀ (gsec • x₀) b g =
      fun i => (mkShift G s (mkOffset G s gsec b) g i *
        (mkShift G s (mkOffset G s gsec b) g 0)⁻¹) • x₀ := by
  funext i
  rw [mkShift_zero G s (mkOffset_zero G s gsec b)]
  simp only [mkEmbedKeys, mkShift, mkOffset]
  split_ifs <;> simp [mul_smul, mul_assoc]


omit [SampleableType G] in
/-- For `i ≠ j` the flags of `i` and `j` differ with probability `1/2`. -/
theorem one_le_two_mul_prEvent_mkFlag_ne {i j : Fin s} (hij : i ≠ j) :
    1 ≤ 2 * Pr{let b ← $ᵗ (Fin s → Bool)}[mkFlag s b i ≠ mkFlag s b j] := by
  -- Flipping the bit of `k ∈ {i, j}`, `k ≠ 0`, swaps the event and its complement.
  set k : Fin s := if j = 0 then i else j with hk
  have hk0 : k ≠ 0 := by
    by_cases hj : j = 0
    · rw [hk, ite_eq_left hj]; exact hj ▸ hij
    · rwa [hk, ite_eq_right hj]
  have hmem : (i = k ∧ j ≠ k) ∨ (j = k ∧ i ≠ k) := by
    by_cases hj : j = 0
    · rw [hk, ite_eq_left hj]; exact Or.inl ⟨rfl, hij.symm⟩
    · rw [hk, ite_eq_right hj]; exact Or.inr ⟨rfl, hij⟩
  let flip : (Fin s → Bool) → Fin s → Bool := fun b => Function.update b k (!b k)
  have hinv : Function.Involutive flip := fun b => by
    simp only [flip, Function.update_self, Bool.not_not, Function.update_idem,
      Function.update_eq_self]
  have hflag : ∀ b l, mkFlag s (flip b) l = if l = k then !mkFlag s b l else mkFlag s b l := by
    intro b l
    by_cases hl : l = k
    · subst hl; simp [flip, mkFlag, hk0]
    · simp [flip, mkFlag, hl]
  have hswap : ∀ b, (mkFlag s (flip b) i ≠ mkFlag s (flip b) j) ↔
      ¬ (mkFlag s b i ≠ mkFlag s b j) := by
    intro b
    rw [hflag, hflag]
    rcases hmem with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
      simp only [h1, h2, ite_true, ite_false] <;>
      cases mkFlag s b i <;> cases mkFlag s b j <;> simp
  have heq := (SampleableType.map_uniformSample_evalDistEq_of_bijective hinv.bijective).prEvent_eq
    (fun b => mkFlag s b i ≠ mkFlag s b j)
  rw [prEvent_map] at heq
  simp only [hswap] at heq
  have hsum := prEvent_add_prEvent_not_eq_prEvent_true ($ᵗ (Fin s → Bool))
    (fun b => mkFlag s b i ≠ mkFlag s b j)
  rw [prEvent_true_eq_one, heq, ← two_mul] at hsum
  exact hsum.ge


/-- A collision between two keys whose flags differ. -/
def mkFlagCollision (b : Fin s → Bool) (xs : Fin s → X) (gs : Fin s → G) : Prop :=
  ∃ i j, mkFlag s b i ≠ mkFlag s b j ∧ (gs j * (gs i)⁻¹) • xs i = xs j

omit [SampleableType G] in
/-- A collision is found by the flags with probability at least `1/2`. -/
theorem prEvent_mkCollision_le (xs : Fin s → X) (gs : Fin s → G) :
    prEvent (pure (mkCollision G X s xs gs = true) : ProbComp Prop) ≤
      2 * prEvent ($ᵗ (Fin s → Bool) >>= fun b => pure (mkFlagCollision G X s b xs gs)) := by
  by_cases h : mkCollision G X s xs gs = true
  · obtain ⟨i, j, hij, hcol⟩ := of_decide_eq_true h
    rw [prEvent_pure_prop, ite_eq_left h, bind_pure_comp]
    refine (one_le_two_mul_prEvent_mkFlag_ne s hij).trans ?_
    gcongr
    exact prEvent_mono _ _ _ fun b hb => ⟨i, j, hb, hcol⟩
  · rw [prEvent_pure_prop, ite_eq_right h]
    positivity

/-- **Random self-reduction.** The multi-target success probability of `adv` is at most
twice the two-key success probability of `mkSelfReduction adv`. -/
theorem mkSelfReduction_bound [Fact (1 < s)] (base : ProbComp X)
    (adv : (Fin s → X) → ProbComp (Fin s → G)) :
    Pr{let r ← hardRelationExperiment (mkGenerable G X s base) adv}[r = true] ≤
      2 * Pr{let r ← (hardRelationExperiment (gaGenerable G X base)
        (mkSelfReduction G X s adv))}[r = true] := by
  let keys : X → (Fin s → G) → Fin s → X := fun x₀ g i => (g i * (g 0)⁻¹) • x₀
  -- The two-key experiment succeeds whenever keys with different flags collide.
  have hlow : prEvent (do
      let x₀ ← base
      let gsec ← $ᵗ G
      let b ← $ᵗ (Fin s → Bool)
      let g ← $ᵗ (Fin s → G)
      let gs ← adv (mkEmbedKeys G X s x₀ (gsec • x₀) b g)
      pure (mkFlagCollision G X s b (mkEmbedKeys G X s x₀ (gsec • x₀) b g) gs)) ≤
      Pr{let r ← (hardRelationExperiment (gaGenerable G X base)
        (mkSelfReduction G X s adv))}[r = true] := by
    simp only [hardRelationExperiment, gaGenerable, mkSelfReduction, bind_assoc, pure_bind,
      map_bind, map_pure]
    refine prEvent_bind_le _ _ _ fun x₀ => prEvent_bind_le _ _ _ fun gsec =>
      prEvent_bind_le _ _ _ fun b => prEvent_bind_le _ _ _ fun g =>
      prEvent_bind_le _ _ _ fun gs => prEvent_pure_mono ?_
    rintro ⟨i, j, hflag, hcol⟩
    exact gaRel_mkSelfReduction_output G X s hcol hflag
  -- The keys are distributed as `mkKeyGen`'s whatever the flags, which are then independent.
  have hdist : (do
      let x₀ ← base
      let gsec ← $ᵗ G
      let b ← $ᵗ (Fin s → Bool)
      let g ← $ᵗ (Fin s → G)
      let gs ← adv (mkEmbedKeys G X s x₀ (gsec • x₀) b g)
      pure (mkFlagCollision G X s b (mkEmbedKeys G X s x₀ (gsec • x₀) b g) gs)) =ᵈ (do
      let x₀ ← base
      let g ← $ᵗ (Fin s → G)
      let gs ← adv (keys x₀ g)
      let b ← $ᵗ (Fin s → Bool)
      pure (mkFlagCollision G X s b (keys x₀ g) gs)) := by
    refine EvalDistEq.bind_right base fun x₀ => ?_
    let K : (Fin s → Bool) → (Fin s → G) → ProbComp Prop := fun b g => do
      let gs ← adv (keys x₀ g)
      pure (mkFlagCollision G X s b (keys x₀ g) gs)
    have hshift : ∀ (gsec : G) (b : Fin s → Bool), ($ᵗ (Fin s → G) >>= fun g => do
        let gs ← adv (mkEmbedKeys G X s x₀ (gsec • x₀) b g)
        pure (mkFlagCollision G X s b (mkEmbedKeys G X s x₀ (gsec • x₀) b g) gs)) =ᵈ
        ($ᵗ (Fin s → G) >>= K b) := by
      intro gsec b
      have h := (SampleableType.map_uniformSample_evalDistEq_of_bijective
        (mkShift_bijective G s (mkOffset_zero G s gsec b))).bind_left (K b)
      rw [bind_map_left] at h
      simpa only [mkEmbedKeys_eq] using h
    refine (EvalDistEq.bind_right _ fun gsec => EvalDistEq.bind_right _ fun b =>
      hshift gsec b).trans ?_
    refine (EvalDistEq.bind_const _ _).trans ?_
    refine (EvalDistEq.bind_bind_swap _ _ _).trans ?_
    exact EvalDistEq.bind_right _ fun g => EvalDistEq.bind_bind_swap _ _ _
  -- The multi-target experiment is bounded through the flags drawn last.
  have hup : Pr{let r ← hardRelationExperiment (mkGenerable G X s base) adv}[r = true] ≤
      2 * prEvent (do
        let x₀ ← base
        let g ← $ᵗ (Fin s → G)
        let gs ← adv (keys x₀ g)
        let b ← $ᵗ (Fin s → Bool)
        pure (mkFlagCollision G X s b (keys x₀ g) gs)) := by
    simp only [hardRelationExperiment, mkGenerable, mkKeyGen, bind_assoc, pure_bind,
      map_bind, map_pure]
    exact prEvent_bind_le_mul _ _ _ _ fun x₀ => prEvent_bind_le_mul _ _ _ _ fun g =>
      prEvent_bind_le_mul _ _ _ _ fun gs => prEvent_mkCollision_le G X s _ _
  have heq := hdist.prEvent_eq id
  simp only [id_map] at heq
  calc _ ≤ _ := hup
    _ = _ := by rw [← heq]
    _ ≤ _ := by gcongr

/-! ## Multi-key signatures from the two-key problem -/

/-- EUF-CMA of the `s`-key signature `mkSignature`, bounded by the two-key problem of
`gaGenerable`: the reduction is `mkSelfReduction` applied to the Fiat–Shamir witness
finder, and loses a factor `2` over `mkSignature_euf_cma_bound`. -/
theorem mkSignature_euf_cma_twoKey_bound [Fact (1 < s)] [Fintype G] (k : ℕ)
    (hk : ∀ x : X, Nat.card (MulAction.stabilizer G x) ≤ k)
    (base : ProbComp X) (M : Type) [DecidableEq M] (t : ℕ)
    (adv : SignatureAlg.UnforgeableAdversary (mkSignature G X s base M t))
    (qS qH : ℕ)
    (hQ : ∀ pk, FiatShamir.signHashQueryBound (M := M) (Commit := Fin t → X)
      (Chal := Fin t → Fin s) (S' := (Fin t → X) × (Fin t → G)) (oa := adv.main pk) qS qH) :
    let eps :=
      SignatureAlg.unforgeableAdvantage
          (FiatShamir.runtime (Commit := Fin t → X) (Chal := Fin t → Fin s) M) adv -
        (qS : ℝ≥0∞) * (qS + qH) * ((k : ℝ≥0∞) / Fintype.card G) ^ t
    eps * (eps / (qH + 1 : ℝ≥0∞) - ((s : ℝ≥0∞) ^ t)⁻¹) ≤
      2 * Pr{let b ← (hardRelationExperiment (gaGenerable G X base)
          (mkSelfReduction G X s
            (FiatShamir.cmaReduction (SigmaProtocol.parallel (mkSigma G X s) t)
              (mkGenerable G X s base) M
              (restrictTranscript (parallelSpecialSim (mkSpecialSim G X s) t) id)
              adv qH)))}[b = true] :=
  (mkSignature_euf_cma_bound G X s k hk base M t adv qS qH hQ).trans
    (mkSelfReduction_bound G X s base _)

/-- **The bound of `mkSignature_euf_cma_twoKey_bound`, additively**: solved for the
forger's advantage `ε` (`le_add_add_rpow_of_forking`), with no truncated subtraction,

  `ε ≤ qS · (qS + qH) · (k / |G|) ^ t + (qH + 1) · h + √((qH + 1) · p)`,

where `h` is the challenge term and `p` twice the two-key reduction's success. When the
collision loss exceeds `ε` this is still a true upper bound on `ε`, only a weak one. -/
theorem mkSignature_unforgeableAdvantage_le_twoKey [Fact (1 < s)] [Fintype G] (k : ℕ)
    (hk : ∀ x : X, Nat.card (MulAction.stabilizer G x) ≤ k)
    (base : ProbComp X) (M : Type) [DecidableEq M] (t : ℕ)
    (adv : SignatureAlg.UnforgeableAdversary (mkSignature G X s base M t))
    (qS qH : ℕ)
    (hQ : ∀ pk, FiatShamir.signHashQueryBound (M := M) (Commit := Fin t → X)
      (Chal := Fin t → Fin s) (S' := (Fin t → X) × (Fin t → G)) (oa := adv.main pk) qS qH) :
    SignatureAlg.unforgeableAdvantage
        (FiatShamir.runtime (Commit := Fin t → X) (Chal := Fin t → Fin s) M) adv ≤
      (qS : ℝ≥0∞) * (qS + qH) * ((k : ℝ≥0∞) / Fintype.card G) ^ t +
        (qH + 1 : ℝ≥0∞) * ((s : ℝ≥0∞) ^ t)⁻¹ +
        ((qH + 1 : ℝ≥0∞) *
      (2 * Pr{let b ← (hardRelationExperiment (gaGenerable G X base)
          (mkSelfReduction G X s
            (FiatShamir.cmaReduction (SigmaProtocol.parallel (mkSigma G X s) t)
              (mkGenerable G X s base) M
              (restrictTranscript (parallelSpecialSim (mkSpecialSim G X s) t) id)
              adv qH)))}[b = true])) ^ (1 / 2 : ℝ) :=
  le_add_add_rpow_of_forking (by positivity) (by simp)
    (mkSignature_euf_cma_twoKey_bound G X s k hk base M t adv qS qH hQ)

/-- EUF-CMA of the fixed-weight `(n + 1)`-key signature `mkSignatureSparse`, bounded by the
two-key problem of `gaGenerable` through `mkSelfReduction`, with a factor `2` over
`mkSignatureSparse_euf_cma_bound`. -/
theorem mkSignatureSparse_euf_cma_twoKey_bound (n : ℕ) [NeZero n] [Fintype G] (k : ℕ)
    (hk : ∀ x : X, Nat.card (MulAction.stabilizer G x) ≤ k)
    (base : ProbComp X) (M : Type) [DecidableEq M] (t w : ℕ) [Fact (w ≤ t)]
    (adv : SignatureAlg.UnforgeableAdversary (mkSignatureSparse G X n base M t w))
    (qS qH : ℕ)
    (hQ : ∀ pk, FiatShamir.signHashQueryBound (M := M) (Commit := Fin t → X)
      (Chal := SparseChallenge t w n) (S' := (Fin t → X) × (Fin t → G))
      (oa := adv.main pk) qS qH) :
    let eps :=
      SignatureAlg.unforgeableAdvantage
          (FiatShamir.runtime (Commit := Fin t → X) (Chal := SparseChallenge t w n) M) adv -
        (qS : ℝ≥0∞) * (qS + qH) * ((k : ℝ≥0∞) / Fintype.card G) ^ t
    eps * (eps / (qH + 1 : ℝ≥0∞) - ((t.choose w * n ^ w : ℕ) : ℝ≥0∞)⁻¹) ≤
      2 * Pr{let b ← (hardRelationExperiment (gaGenerable G X base)
          (mkSelfReduction G X (n + 1)
            (FiatShamir.cmaReduction
              ((SigmaProtocol.parallel (mkSigma G X (n + 1)) t).restrictChallenges
                (SparseChallenge.toDigits (t := t) (w := w) (n := n)))
              (mkGenerable G X (n + 1) base) M
              (restrictTranscript (parallelSpecialSim (mkSpecialSim G X (n + 1)) t)
                (SparseChallenge.toDigits (t := t) (w := w) (n := n)))
              adv qH)))}[b = true] :=
  (mkSignatureSparse_euf_cma_bound G X n k hk base M t w adv qS qH hQ).trans
    (mkSelfReduction_bound G X (n + 1) base _)

/-- **The bound of `mkSignatureSparse_euf_cma_twoKey_bound`, additively**: solved for the
forger's advantage `ε` (`le_add_add_rpow_of_forking`), with no truncated subtraction,

  `ε ≤ qS · (qS + qH) · (k / |G|) ^ t + (qH + 1) · h + √((qH + 1) · p)`,

where `h` is the challenge term and `p` twice the two-key reduction's success. When the
collision loss exceeds `ε` this is still a true upper bound on `ε`, only a weak one. -/
theorem mkSignatureSparse_unforgeableAdvantage_le_twoKey (n : ℕ) [NeZero n] [Fintype G] (k : ℕ)
    (hk : ∀ x : X, Nat.card (MulAction.stabilizer G x) ≤ k)
    (base : ProbComp X) (M : Type) [DecidableEq M] (t w : ℕ) [Fact (w ≤ t)]
    (adv : SignatureAlg.UnforgeableAdversary (mkSignatureSparse G X n base M t w))
    (qS qH : ℕ)
    (hQ : ∀ pk, FiatShamir.signHashQueryBound (M := M) (Commit := Fin t → X)
      (Chal := SparseChallenge t w n) (S' := (Fin t → X) × (Fin t → G))
      (oa := adv.main pk) qS qH) :
    SignatureAlg.unforgeableAdvantage
        (FiatShamir.runtime (Commit := Fin t → X) (Chal := SparseChallenge t w n) M) adv ≤
      (qS : ℝ≥0∞) * (qS + qH) * ((k : ℝ≥0∞) / Fintype.card G) ^ t +
        (qH + 1 : ℝ≥0∞) * ((t.choose w * n ^ w : ℕ) : ℝ≥0∞)⁻¹ +
        ((qH + 1 : ℝ≥0∞) *
      (2 * Pr{let b ← (hardRelationExperiment (gaGenerable G X base)
          (mkSelfReduction G X (n + 1)
            (FiatShamir.cmaReduction
              ((SigmaProtocol.parallel (mkSigma G X (n + 1)) t).restrictChallenges
                (SparseChallenge.toDigits (t := t) (w := w) (n := n)))
              (mkGenerable G X (n + 1) base) M
              (restrictTranscript (parallelSpecialSim (mkSpecialSim G X (n + 1)) t)
                (SparseChallenge.toDigits (t := t) (w := w) (n := n)))
              adv qH)))}[b = true])) ^ (1 / 2 : ℝ) :=
  le_add_add_rpow_of_forking (by positivity) (by simp)
    (mkSignatureSparse_euf_cma_twoKey_bound G X n k hk base M t w adv qS qH hQ)

end Assay
