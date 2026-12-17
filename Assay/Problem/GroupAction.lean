/-
  Assay - machine-checked cryptographic reference specifications
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/hatter6822/Orbcrypt/blob/main/LICENSE
-/

module

public import Assay.MultiTarget

/-!
# Random self-reducibility of group-action problems

Group-action problems are *randomly self-reducible within an orbit*: an instance `(x₀, x₁)`
with `x₁` in the orbit of `x₀` can be turned into a uniformly random instance with the same base
point, by acting on `x₁` with a uniform `h`, and a solution of the random instance gives one of
the original. So for a fixed base point, worst case and average case over the orbit coincide:
a solver that succeeds with probability `ε` on random instances succeeds with probability `ε` on
*every* instance of the orbit (`prEvent_gaRerandomise`). This is the one place where worst-case
and average-case hardness meet for these problems; it says nothing about the choice of the base
point, which is the scheme's key distribution.

The same holds modulo a second action `H` with a canonical form (`prEvent_canonRerandomise`),
the setting of LESS, where an instance is known only up to `H` and published as a canonical
form.

The multi-target problem modulo `H` (`s` canonical keys, find a relation between two of them)
reduces to the two-key problem modulo `H` with a loss of `2`, by the embedding of
`Assay.MultiTarget` applied to canonical forms (`mkCanonSelfReduction_bound`). With it the
multi-key canonical-form signature (the LESS shape) is bounded by the one-key problem of
`canonGenerable` (`mkCanonSignatureSparse_euf_cma_twoKey_bound`).

## Main definitions

* `Assay.gaRerandomise`, `Assay.canonRerandomise` — the rerandomising solvers.
* `Assay.mkCanonSelfReduction` — the multi-target to two-key reduction modulo `H`.

## Main results

* `Assay.prEvent_gaRerandomise`, `Assay.prEvent_canonRerandomise`.
* `Assay.mkCanonSelfReduction_bound`, `Assay.mkCanonSignatureSparse_euf_cma_twoKey_bound`.
-/

@[expose] public section

open OracleSpec OracleComp MeasureTheory
open ChallengeVerifyProtocol (parallelSpecialSim restrictTranscript)
open scoped ENNReal

namespace Assay

variable (G : Type) [Group G] [SampleableType G]
attribute [local instance] groupInhabited
variable (X : Type) [MulAction G X] [DecidableEq X]

/-! ## Rerandomisation within an orbit -/

/-- The rerandomised solver: act on `x₁` by a uniform `h`, solve `(x₀, h • x₁)` with `adv`,
and undo `h`. -/
def gaRerandomise (adv : X × X → ProbComp G) (stmt : X × X) : ProbComp G := do
  let h ← $ᵗ G
  let g ← adv (stmt.1, h • stmt.2)
  return h⁻¹ * g

omit [DecidableEq X] in
/-- **Worst case equals average case within an orbit.** On every instance `(x₀, g₁ • x₀)`
the rerandomised solver succeeds exactly as often as `adv` does on a uniformly random instance
`(x₀, h • x₀)` with the same base point. -/
theorem prEvent_gaRerandomise (adv : X × X → ProbComp G) (x₀ : X) (g₁ : G) :
    Pr{let g ← gaRerandomise G X adv (x₀, g₁ • x₀)}[g • x₀ = g₁ • x₀] =
      Pr{let h ← $ᵗ G; let g ← adv (x₀, h • x₀)}[g • x₀ = h • x₀] := by
  -- Substitute `h' = h * g₁`, uniform since right multiplication is a bijection.
  have hbij : Function.Bijective fun h : G => h * g₁ := (Equiv.mulRight g₁).bijective
  have h := (SampleableType.map_uniformSample_evalDistEq_of_bijective hbij).bind_left
    (fun h => adv (x₀, h • x₀) >>= fun g => pure (g • x₀ = h • x₀))
  rw [bind_map_left] at h
  have heq := h.prEvent_eq id
  simp only [id_map] at heq
  have hiff : ∀ a g : G, ((a⁻¹ * g) • x₀ = g₁ • x₀) = (g • x₀ = a • g₁ • x₀) := fun a g =>
    propext (by rw [mul_smul, inv_smul_eq_iff])
  simp only [prEvent_norm, mul_smul] at heq
  simp only [gaRerandomise, prEvent_norm, hiff]
  exact heq

/-! ## Modulo a second action -/

section canonical

variable {H : Type} [Group H] [MulAction H X] [SMulCommClass G H X]
variable (cf : CanonicalForm H X)

/-- The rerandomised solver modulo `H`: act on `x₁` by a uniform `h`, publish the canonical
form, solve with `adv`, and undo `h`. -/
def canonRerandomise (adv : X × X → ProbComp G) (stmt : X × X) : ProbComp G := do
  let h ← $ᵗ G
  let g ← adv (stmt.1, cf.canon (h • stmt.2))
  return h⁻¹ * g

omit [DecidableEq X] in
/-- **Worst case equals average case within an orbit, modulo `H`.** On every instance
`(x₀, x₁)` with `x₁` in the `H`-orbit of some `g₁ • x₀`, in whatever form `x₁` is given,
the rerandomised solver finds `g` with `g • x₀` in the `H`-orbit of `x₁` exactly as often as `adv`
does on the random instance `(x₀, cf.canon (h • x₀))` of `canonGenerable` with base point
`x₀`. -/
theorem prEvent_canonRerandomise (adv : X × X → ProbComp G) (x₀ x₁ : X) (g₁ : G)
    (hx₁ : cf.canon x₁ = cf.canon (g₁ • x₀)) :
    Pr{let g ← canonRerandomise G X cf adv (x₀, x₁)}[cf.canon (g • x₀) = cf.canon x₁] =
      Pr{let h ← $ᵗ G; let g ← adv (x₀, cf.canon (h • x₀))}[
        cf.canon (g • x₀) = cf.canon (h • x₀)] := by
  -- Only the `H`-orbit of `x₁` matters; then substitute `h' = h * g₁` as for `gaRerandomise`.
  have hbij : Function.Bijective fun h : G => h * g₁ := (Equiv.mulRight g₁).bijective
  have h := (SampleableType.map_uniformSample_evalDistEq_of_bijective hbij).bind_left
    (fun h => adv (x₀, cf.canon (h • x₀)) >>= fun g =>
      pure (cf.canon (g • x₀) = cf.canon (h • x₀)))
  rw [bind_map_left] at h
  have heq := h.prEvent_eq id
  simp only [id_map] at heq
  have hcan : ∀ a : G, cf.canon (a • x₁) = cf.canon (a • g₁ • x₀) := fun a =>
    (canon_smul_eq_canon_smul_iff G X cf a _ _).mpr hx₁
  have hiff : ∀ a g : G, (cf.canon ((a⁻¹ * g) • x₀) = cf.canon x₁) =
      (cf.canon (g • x₀) = cf.canon (a • g₁ • x₀)) := fun a g => propext (by
    rw [hx₁, ← canon_smul_eq_canon_smul_iff G X cf a, smul_smul, mul_inv_cancel_left])
  simp only [prEvent_norm, mul_smul] at heq
  simp only [canonRerandomise, prEvent_norm, hiff, hcan]
  exact heq

/-! ## Multi-target to two-key, modulo `H` -/

variable (s : ℕ) [NeZero s]

/-- The keys given to the multi-target adversary modulo `H`: the canonical forms of the keys of
`mkEmbedKeys`. -/
def mkCanonEmbedKeys (x₀ x₁ : X) (b : Fin s → Bool) (g : Fin s → G) : Fin s → X :=
  fun i => cf.canon (mkEmbedKeys G X s x₀ x₁ b g i)

/-- The multi-target to two-key reduction modulo `H`: embed `(x₀, x₁)` into `s` canonical keys
with random flags, run the multi-target adversary, and return the first candidate that carries
`x₀` into the `H`-orbit of `x₁` (or `1` if none does). -/
def mkCanonSelfReduction (adv : (Fin s → X) → ProbComp (Fin s → G)) (stmt : X × X) :
    ProbComp G := do
  let b ← $ᵗ (Fin s → Bool)
  let g ← $ᵗ (Fin s → G)
  let gs ← adv (mkCanonEmbedKeys G X cf s stmt.1 stmt.2 b g)
  return ((mkCandidates G s g gs).find? fun c =>
    decide (cf.canon (c • stmt.1) = cf.canon stmt.2)).getD 1

omit [SampleableType G] in
/-- A collision modulo `H` between keys whose flags differ makes the reduction succeed. -/
theorem canonRel_mkCanonSelfReduction_output {x₀ x₁ : X} {b : Fin s → Bool}
    {g gs : Fin s → G} {i j : Fin s}
    (hcol : cf.canon ((gs j * (gs i)⁻¹) • mkCanonEmbedKeys G X cf s x₀ x₁ b g i) =
      cf.canon (mkCanonEmbedKeys G X cf s x₀ x₁ b g j))
    (hflag : mkFlag s b i ≠ mkFlag s b j) :
    canonRel G X cf (x₀, x₁)
      (((mkCandidates G s g gs).find? fun c =>
        decide (cf.canon (c • x₀) = cf.canon x₁)).getD 1) = true := by
  -- Some candidate carries `x₀` into the `H`-orbit of `x₁`; `find?` returns one that does.
  have hex : ∃ c ∈ mkCandidates G s g gs, cf.canon (c • x₀) = cf.canon x₁ := by
    simp only [mkCanonEmbedKeys, canon_smul_canon G X cf, canon_idem, mkEmbedKeys] at hcol
    cases hi : mkFlag s b i <;> cases hj : mkFlag s b j <;> simp only [hi, hj] at hflag hcol
    · exact absurd rfl hflag
    · refine ⟨mkCandidate G s g gs i j, by simp [mkCandidates], ?_⟩
      simp only [Bool.false_eq_true, ite_false, ite_true, smul_smul] at hcol
      have h := canon_inv_mul_smul_eq G X cf hcol
      convert h using 3
      simp only [mkCandidate, mul_assoc]
    · refine ⟨mkCandidate G s g gs j i, by simp [mkCandidates], ?_⟩
      simp only [Bool.false_eq_true, ite_false, ite_true, smul_smul] at hcol
      have h := canon_inv_mul_smul_eq G X cf hcol.symm
      convert h using 3
      simp only [mkCandidate]
      group
    · exact absurd rfl hflag
  obtain ⟨c, hc, hcx⟩ := hex
  have hsome : ((mkCandidates G s g gs).find? fun c =>
      decide (cf.canon (c • x₀) = cf.canon x₁)).isSome := by
    rw [List.find?_isSome]
    exact ⟨c, hc, decide_eq_true hcx⟩
  obtain ⟨c', hc'⟩ := Option.isSome_iff_exists.mp hsome
  have hp := List.find?_some hc'
  simp only [hc', Option.getD_some, canonRel]
  simpa using hp


omit [SampleableType G] [DecidableEq X] in
/-- For `x₁ = cf.canon (gsec • x₀)`, the embedded keys are `mkCanonKeyGen`'s keys for the
shifted family. -/
theorem mkCanonEmbedKeys_eq (x₀ : X) (gsec : G) (b : Fin s → Bool) (g : Fin s → G) :
    mkCanonEmbedKeys G X cf s x₀ (cf.canon (gsec • x₀)) b g =
      fun i => cf.canon ((mkShift G s (mkOffset G s gsec b) g i *
        (mkShift G s (mkOffset G s gsec b) g 0)⁻¹) • x₀) := by
  funext i
  have h := congrFun (mkEmbedKeys_eq G X s x₀ gsec b g) i
  rw [← h]
  simp only [mkCanonEmbedKeys, mkEmbedKeys]
  split_ifs <;> simp [canon_smul_canon G X cf]


/-- A collision modulo `H` between two keys whose flags differ. -/
def mkCanonFlagCollision (b : Fin s → Bool) (xs : Fin s → X) (gs : Fin s → G) : Prop :=
  ∃ i j, mkFlag s b i ≠ mkFlag s b j ∧
    cf.canon ((gs j * (gs i)⁻¹) • xs i) = cf.canon (xs j)

omit [SampleableType G] [SMulCommClass G H X] in
/-- A collision is found by the flags with probability at least `1/2`. -/
theorem prEvent_mkCanonCollision_le (xs : Fin s → X) (gs : Fin s → G) :
    prEvent (pure (mkCanonCollision G X cf s xs gs = true) : ProbComp Prop) ≤
      2 * prEvent ($ᵗ (Fin s → Bool) >>= fun b =>
        pure (mkCanonFlagCollision G X cf s b xs gs)) := by
  by_cases h : mkCanonCollision G X cf s xs gs = true
  · obtain ⟨i, j, hij, hcol⟩ := of_decide_eq_true h
    rw [prEvent_pure_prop, ite_eq_left h, bind_pure_comp]
    refine (one_le_two_mul_prEvent_mkFlag_ne s hij).trans ?_
    gcongr
    exact prEvent_mono _ _ _ fun b hb => ⟨i, j, hb, hcol⟩
  · rw [prEvent_pure_prop, ite_eq_right h]
    positivity

/-- **Random self-reduction modulo `H`.** The multi-target success probability of `adv` against
`s` canonical keys is at most twice the two-key success probability of
`mkCanonSelfReduction adv` against `canonGenerable`. -/
theorem mkCanonSelfReduction_bound [Fact (1 < s)] (base : ProbComp X)
    (adv : (Fin s → X) → ProbComp (Fin s → G)) :
    Pr{let r ← hardRelationExperiment (mkCanonGenerable G X cf s base) adv}[r = true] ≤
      2 * Pr{let r ← (hardRelationExperiment (canonGenerable G X cf base)
        (mkCanonSelfReduction G X cf s adv))}[r = true] := by
  let keys : X → (Fin s → G) → Fin s → X := fun x₀ g i =>
    cf.canon ((g i * (g 0)⁻¹) • x₀)
  -- The two-key experiment succeeds whenever keys with different flags collide.
  have hlow : prEvent (do
      let x₀ ← base
      let gsec ← $ᵗ G
      let b ← $ᵗ (Fin s → Bool)
      let g ← $ᵗ (Fin s → G)
      let gs ← adv (mkCanonEmbedKeys G X cf s x₀ (cf.canon (gsec • x₀)) b g)
      pure (mkCanonFlagCollision G X cf s b
        (mkCanonEmbedKeys G X cf s x₀ (cf.canon (gsec • x₀)) b g) gs)) ≤
      Pr{let r ← (hardRelationExperiment (canonGenerable G X cf base)
        (mkCanonSelfReduction G X cf s adv))}[r = true] := by
    simp only [hardRelationExperiment, canonGenerable, mkCanonSelfReduction, bind_assoc, pure_bind,
      map_bind, map_pure]
    refine prEvent_bind_le _ _ _ fun x₀ => prEvent_bind_le _ _ _ fun gsec =>
      prEvent_bind_le _ _ _ fun b => prEvent_bind_le _ _ _ fun g =>
      prEvent_bind_le _ _ _ fun gs => prEvent_pure_mono ?_
    rintro ⟨i, j, hflag, hcol⟩
    exact canonRel_mkCanonSelfReduction_output G X cf s hcol hflag
  -- The keys are distributed as `mkCanonKeyGen`'s whatever the flags, which are then independent.
  have hdist : (do
      let x₀ ← base
      let gsec ← $ᵗ G
      let b ← $ᵗ (Fin s → Bool)
      let g ← $ᵗ (Fin s → G)
      let gs ← adv (mkCanonEmbedKeys G X cf s x₀ (cf.canon (gsec • x₀)) b g)
      pure (mkCanonFlagCollision G X cf s b
        (mkCanonEmbedKeys G X cf s x₀ (cf.canon (gsec • x₀)) b g) gs)) =ᵈ (do
      let x₀ ← base
      let g ← $ᵗ (Fin s → G)
      let gs ← adv (keys x₀ g)
      let b ← $ᵗ (Fin s → Bool)
      pure (mkCanonFlagCollision G X cf s b (keys x₀ g) gs)) := by
    refine EvalDistEq.bind_right base fun x₀ => ?_
    let K : (Fin s → Bool) → (Fin s → G) → ProbComp Prop := fun b g => do
      let gs ← adv (keys x₀ g)
      pure (mkCanonFlagCollision G X cf s b (keys x₀ g) gs)
    have hshift : ∀ (gsec : G) (b : Fin s → Bool), ($ᵗ (Fin s → G) >>= fun g => do
        let gs ← adv (mkCanonEmbedKeys G X cf s x₀ (cf.canon (gsec • x₀)) b g)
        pure (mkCanonFlagCollision G X cf s b
          (mkCanonEmbedKeys G X cf s x₀ (cf.canon (gsec • x₀)) b g) gs)) =ᵈ
        ($ᵗ (Fin s → G) >>= K b) := by
      intro gsec b
      have h := (SampleableType.map_uniformSample_evalDistEq_of_bijective
        (mkShift_bijective G s (mkOffset_zero G s gsec b))).bind_left (K b)
      rw [bind_map_left] at h
      simpa only [mkCanonEmbedKeys_eq] using h
    refine (EvalDistEq.bind_right _ fun gsec => EvalDistEq.bind_right _ fun b =>
      hshift gsec b).trans ?_
    refine (EvalDistEq.bind_const _ _).trans ?_
    refine (EvalDistEq.bind_bind_swap _ _ _).trans ?_
    exact EvalDistEq.bind_right _ fun g => EvalDistEq.bind_bind_swap _ _ _
  -- The multi-target experiment is bounded through the flags drawn last.
  have hup : Pr{let r ← hardRelationExperiment (mkCanonGenerable G X cf s base) adv}[r = true] ≤
      2 * prEvent (do
        let x₀ ← base
        let g ← $ᵗ (Fin s → G)
        let gs ← adv (keys x₀ g)
        let b ← $ᵗ (Fin s → Bool)
        pure (mkCanonFlagCollision G X cf s b (keys x₀ g) gs)) := by
    simp only [hardRelationExperiment, mkCanonGenerable, mkCanonKeyGen, bind_assoc, pure_bind,
      map_bind, map_pure]
    exact prEvent_bind_le_mul _ _ _ _ fun x₀ => prEvent_bind_le_mul _ _ _ _ fun g =>
      prEvent_bind_le_mul _ _ _ _ fun gs => prEvent_mkCanonCollision_le G X cf s _ _
  have heq := hdist.prEvent_eq id
  simp only [id_map] at heq
  calc _ ≤ _ := hup
    _ = _ := by rw [← heq]
    _ ≤ _ := by gcongr

/-! ## Multi-key signatures from the two-key problem -/


/-! ## The LESS-shaped signature from the two-key problem modulo `H` -/

/-- EUF-CMA of the LESS-shaped signature `mkCanonSignatureSparse` (`n + 1` canonical keys,
weight-`w` challenges), bounded by the one-key problem of `canonGenerable` through
`mkCanonSelfReduction`, with a factor `2` over `mkCanonSignatureSparse_euf_cma_bound`. For LESS
the right-hand side is monomial code equivalence on the scheme's key distribution. -/
theorem mkCanonSignatureSparse_euf_cma_twoKey_bound (n : ℕ) [NeZero n] [Fintype G] (k : ℕ)
    (hk : ∀ x : X, Nat.card {g : G // g • x ∈ MulAction.orbit H x} ≤ k)
    (base : ProbComp X) (M : Type) [DecidableEq M] (t w : ℕ) [Fact (w ≤ t)]
    (adv : SignatureAlg.UnforgeableAdversary (mkCanonSignatureSparse G X cf n base M t w))
    (qS qH : ℕ)
    (hQ : ∀ pk, FiatShamir.signHashQueryBound (M := M) (Commit := Fin t → X)
      (Chal := SparseChallenge t w n) (S' := (Fin t → X) × (Fin t → G))
      (oa := adv.main pk) qS qH) :
    let eps :=
      SignatureAlg.unforgeableAdvantage
          (FiatShamir.runtime (Commit := Fin t → X) (Chal := SparseChallenge t w n) M) adv -
        (qS : ℝ≥0∞) * (qS + qH) * ((k : ℝ≥0∞) / Fintype.card G) ^ t
    eps * (eps / (qH + 1 : ℝ≥0∞) - ((t.choose w * n ^ w : ℕ) : ℝ≥0∞)⁻¹) ≤
      2 * Pr{let b ← (hardRelationExperiment (canonGenerable G X cf base)
          (mkCanonSelfReduction G X cf (n + 1)
            (FiatShamir.cmaReduction
              ((SigmaProtocol.parallel (mkCanonSigma G X cf (n + 1)) t).restrictChallenges
                (SparseChallenge.toDigits (t := t) (w := w) (n := n)))
              (mkCanonGenerable G X cf (n + 1) base) M
              (restrictTranscript (parallelSpecialSim (mkCanonSpecialSim G X cf (n + 1)) t)
                (SparseChallenge.toDigits (t := t) (w := w) (n := n)))
              adv qH)))}[b = true] :=
  (mkCanonSignatureSparse_euf_cma_bound G X cf n k hk base M t w adv qS qH hQ).trans
    (mkCanonSelfReduction_bound G X cf (n + 1) base _)

/-- **The bound of `mkCanonSignatureSparse_euf_cma_twoKey_bound`, additively**: solved for the
forger's advantage `ε` (`le_add_add_rpow_of_forking`), with no truncated subtraction,

  `ε ≤ qS · (qS + qH) · (k / |G|) ^ t + (qH + 1) · h + √((qH + 1) · p)`,

where `h` is the challenge term and `p` twice the two-key reduction's success. When the
collision loss exceeds `ε` this is still a true upper bound on `ε`, only a weak one. -/
theorem mkCanonSignatureSparse_unforgeableAdvantage_le_twoKey (n : ℕ) [NeZero n] [Fintype G]
    (k : ℕ)
    (hk : ∀ x : X, Nat.card {g : G // g • x ∈ MulAction.orbit H x} ≤ k)
    (base : ProbComp X) (M : Type) [DecidableEq M] (t w : ℕ) [Fact (w ≤ t)]
    (adv : SignatureAlg.UnforgeableAdversary (mkCanonSignatureSparse G X cf n base M t w))
    (qS qH : ℕ)
    (hQ : ∀ pk, FiatShamir.signHashQueryBound (M := M) (Commit := Fin t → X)
      (Chal := SparseChallenge t w n) (S' := (Fin t → X) × (Fin t → G))
      (oa := adv.main pk) qS qH) :
    SignatureAlg.unforgeableAdvantage
        (FiatShamir.runtime (Commit := Fin t → X) (Chal := SparseChallenge t w n) M) adv ≤
      (qS : ℝ≥0∞) * (qS + qH) * ((k : ℝ≥0∞) / Fintype.card G) ^ t +
        (qH + 1 : ℝ≥0∞) * ((t.choose w * n ^ w : ℕ) : ℝ≥0∞)⁻¹ +
        ((qH + 1 : ℝ≥0∞) *
      (2 * Pr{let b ← (hardRelationExperiment (canonGenerable G X cf base)
          (mkCanonSelfReduction G X cf (n + 1)
            (FiatShamir.cmaReduction
              ((SigmaProtocol.parallel (mkCanonSigma G X cf (n + 1)) t).restrictChallenges
                (SparseChallenge.toDigits (t := t) (w := w) (n := n)))
              (mkCanonGenerable G X cf (n + 1) base) M
              (restrictTranscript (parallelSpecialSim (mkCanonSpecialSim G X cf (n + 1)) t)
                (SparseChallenge.toDigits (t := t) (w := w) (n := n)))
              adv qH)))}[b = true])) ^ (1 / 2 : ℝ) :=
  le_add_add_rpow_of_forking (by positivity) (by simp)
    (mkCanonSignatureSparse_euf_cma_twoKey_bound G X cf n k hk base M t w adv qS qH hQ)

end canonical

end Assay
