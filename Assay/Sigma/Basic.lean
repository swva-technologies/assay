/-
  Assay - machine-checked cryptographic reference specifications
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/hatter6822/Orbcrypt/blob/main/LICENSE
-/

module
public import VCVio.CryptoFoundations.SigmaProtocol
public import VCVio.EvalDist.Monad.Branch
public import VCVio.OracleComp.Constructions.SampleableType.Measure
public import VCVio.ProgramLogic.Tactics.Unary
public import VCVio.ProgramLogic.Tactics.Relational
public import VCVio.CryptoFoundations.SigmaProtocol.SpecialHVZK

/-!
# The group-action Σ-protocol

A finite group `G` acts on a set `X`. A statement is a pair `(x₀, x₁)` and a
witness is a group element `g` with `g • x₀ = x₁`. This is the identification
protocol behind LESS (monomial action on linear codes), MEDS (matrix-code
action) and CSI-FiSh (class-group action), stated once for every action.

1. **Commit**: sample `h ← G`, send `y := h • x₀`.
2. **Challenge**: a bit `c`.
3. **Respond**: `h` if `c = false`, `h * g⁻¹` if `c = true`.
4. **Verify**: `r • x_c = y`.

## Main results

* `gaSigma_perfectlyComplete` — perfect completeness.
* `gaSigma_speciallySound` — the extractor `r₂⁻¹ * r₁` (or `r₁⁻¹ * r₂`) returns
  a witness from two accepting transcripts with different challenges.
* `gaSigma_perfectHVZK` — the simulator `c ← Bool; r ← G; (r • x_c, c, r)`
  produces exactly the honest transcript distribution.
* `gaSigma_simCommitPredictability` — if every stabiliser has at most `k`
  elements, no commitment has probability above `k / |G|`. For a free action
  (`k = 1`) the bound is `1 / |G|`.

These are the three hypotheses of VCVio's Fiat–Shamir theorem
`FiatShamir.euf_cma_bound`; `Assay.Signature` applies it.

The challenge space here is a single bit, so one run has soundness error `1/2`.
Parallel repetition and fixed-weight challenges, as LESS uses them, are
separate modules.
-/

@[expose] public section

open OracleSpec OracleComp SigmaProtocol
open ChallengeVerifyProtocol (honestCommitResponse SpecialHVZK)
open scoped ENNReal

namespace Assay

variable (G : Type) [Group G] [SampleableType G]
variable (X : Type) [MulAction G X] [DecidableEq X]

/-- The relation of the group-action Σ-protocol: `g` carries `x₀` to `x₁`. -/
def gaRel (stmt : X × X) (g : G) : Bool := decide (g • stmt.1 = stmt.2)

/-- The group-action Σ-protocol with a one-bit challenge. The statement is
`(x₀, x₁)`; challenge `false` opens the commitment against `x₀`, challenge
`true` against `x₁`. The `sim` field is the commitment of the honest prover
without the witness; HVZK uses the full transcript simulator `gaSimTranscript`. -/
def gaSigma : SigmaProtocol ProbComp (X × X) G X G Bool G (gaRel G X) where
  commit stmt _g := do
    let h ← $ᵗ G
    return (h • stmt.1, h)
  respond _stmt g h c := pure (if c then h * g⁻¹ else h)
  verify stmt y c r := decide (r • (if c then stmt.2 else stmt.1) = y)
  sim stmt := do
    let h ← $ᵗ G
    return h • stmt.1
  extract c₁ r₁ _c₂ r₂ := pure (if c₁ then r₁⁻¹ * r₂ else r₂⁻¹ * r₁)

/-- Perfect completeness: with `g • x₀ = x₁`, the response `h * g⁻¹` maps
`x₁` to `h • x₀`. -/
theorem gaSigma_perfectlyComplete : (gaSigma G X).PerfectlyComplete := by
  intro stmt g hg c
  rw [← prEvent_eq_evalDist_singleton]
  have hg' : g • stmt.1 = stmt.2 := of_decide_eq_true hg
  have hverify : ∀ h : G,
      (if c then h * g⁻¹ else h) • (if c then stmt.2 else stmt.1) = h • stmt.1 := by
    intro h
    cases c
    · rfl
    · simp only [ite_true, ← hg', mul_smul, inv_smul_smul]
  simp only [gaSigma, monad_norm]
  simp [hverify]

/-- Special soundness: two accepting transcripts `(y, c₁, r₁)` and
`(y, c₂, r₂)` with `c₁ ≠ c₂` open `y` against both `x₀` and `x₁`, so
`r₂⁻¹ * r₁` (when `c₁ = false`) carries `x₀` to `x₁`. -/
theorem gaSigma_speciallySound : SpeciallySound (gaSigma G X) := by
  intro stmt y c₁ c₂ r₁ r₂ hne hv₁ hv₂ w hw
  dsimp [gaSigma] at *
  simp only [support_pure, Set.mem_singleton_iff] at hw
  subst hw
  simp only [decide_eq_true_eq] at hv₁ hv₂
  simp only [gaRel, decide_eq_true_eq]
  cases c₁ <;> cases c₂
  · exact absurd rfl hne
  · simp only [Bool.false_eq_true, ite_false, ite_true] at hv₁ hv₂ ⊢
    rw [mul_smul, hv₁, ← hv₂, inv_smul_smul]
  · simp only [Bool.false_eq_true, ite_false, ite_true] at hv₁ hv₂ ⊢
    rw [mul_smul, hv₂, ← hv₁, inv_smul_smul]
  · exact absurd rfl hne

/-- The transcript simulator: draw the challenge `c` and the response `r`
first, and set the commitment to `r • x_c`. It uses the statement only. -/
def gaSimTranscript (stmt : X × X) : ProbComp (X × Bool × G) := do
  let c ← $ᵗ Bool
  let r ← $ᵗ G
  return (r • (if c then stmt.2 else stmt.1), c, r)

/-- Closed form of the honest transcript: nonce, then challenge, then the
response determined by both. -/
private lemma realTranscript_eq (stmt : X × X) (g : G) :
    (gaSigma G X).realTranscript stmt g =
      (do
        let h ← $ᵗ G
        let c ← $ᵗ Bool
        pure ((h • stmt.1, c, if c then h * g⁻¹ else h) : X × Bool × G)) := by
  simp only [ChallengeVerifyProtocol.realTranscript_probComp, gaSigma, monad_norm]

open OracleComp.ProgramLogic OracleComp.ProgramLogic.Relational in
/-- Perfect honest-verifier zero-knowledge. After drawing the challenge first,
the response `r = h * g⁻¹` (for `c = true`) is a bijective reindexing of the
nonce `h`, and `r • x₁ = h • x₀`. -/
theorem gaSigma_perfectHVZK :
    (gaSigma G X).PerfectHVZK (gaSimTranscript G X) := by
  intro stmt g hg
  have hg' : g • stmt.1 = stmt.2 := of_decide_eq_true hg
  let : MeasurableSpace (X × Bool × G) := ⊤
  refine EvalDistEq.of_evalDist_eq ?_
  calc 𝒟[(gaSigma G X).realTranscript stmt g]
      = 𝒟[do
          let c ← $ᵗ Bool
          let h ← $ᵗ G
          pure ((h • stmt.1, c, if c then h * g⁻¹ else h) : X × Bool × G)] := by
        rw [realTranscript_eq, OracleComp.evalDist_bind_bind_swap]
    _ = 𝒟[gaSimTranscript G X stmt] := by
        unfold gaSimTranscript
        refine evalDist_eq_of_relTriple_eqRel (spec₁ := unifSpec) (spec₂ := unifSpec) ?_
        rvcstep
        intro c _ hc
        subst hc
        cases c
        · rvcstep using id
          exact Function.bijective_id
        · rvcstep using (· * g⁻¹)
          · refine relTriple_pure_pure ?_
            simp only [EqRel, ite_true, ← hg', mul_smul, inv_smul_smul]
          · exact (Equiv.mulRight g⁻¹).bijective

omit [SampleableType G] in
/-- The elements of `G` carrying `x` to `y` are a coset of the stabiliser of
`x` or empty, so there are at most `|Stab(x)|` of them. -/
theorem card_filter_smul_eq_le [Fintype G] (x y : X) :
    (Finset.univ.filter fun r : G => r • x = y).card ≤ Nat.card (MulAction.stabilizer G x) := by
  classical
  by_cases hy : ∃ r₀ : G, r₀ • x = y
  · obtain ⟨r₀, rfl⟩ := hy
    let e : {r : G // r • x = r₀ • x} ≃ MulAction.stabilizer G x :=
      { toFun := fun r => ⟨r₀⁻¹ * r.1, by
          rw [MulAction.mem_stabilizer_iff, mul_smul, r.2, inv_smul_smul]⟩
        invFun := fun s => ⟨r₀ * s.1, by
          rw [mul_smul, MulAction.mem_stabilizer_iff.mp s.2]⟩
        left_inv := fun r => by simp
        right_inv := fun s => by simp }
    rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card, Nat.card_congr e]
  · have hempty : (Finset.univ.filter fun r : G => r • x = y) = ∅ := by
      ext r
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
      exact fun h => hy ⟨r, h⟩
    simp [hempty]

/-- Commitment predictability of the simulator: if every stabiliser has at
most `k` elements, the simulated commitment `r • x_c` takes any given value
with probability at most `k / |G|`. This is the `β` of
`FiatShamir.euf_cma_bound`; for a free action `k = 1`. The bound holds for
every statement, including those outside the relation, because the
stabiliser bound is assumed for every point. -/
theorem gaSigma_simCommitPredictability [Fintype G] (k : ℕ)
    (hk : ∀ x : X, Nat.card (MulAction.stabilizer G x) ≤ k) :
    (gaSigma G X).simCommitPredictability (gaSimTranscript G X)
      ((k : ℝ≥0∞) / Fintype.card G) := by
  classical
  intro stmt y
  unfold gaSimTranscript
  refine prEvent_bind_le_of_forall_le ($ᵗ Bool) _ (fun t : X × Bool × G => t.1 = y)
    fun c => ?_
  have hinner : Pr{let r ← $ᵗ G}[r • (if c then stmt.2 else stmt.1) = y] ≤
      (k : ℝ≥0∞) / Fintype.card G := by
    rw [SampleableType.prEvent_uniformSample]
    gcongr
    exact_mod_cast (card_filter_smul_eq_le G X _ y).trans (hk _)
  simpa only [prEvent_norm] using hinner

/-- The special simulator of `gaSigma`: given the challenge `c`, draw `r ← G`
and commit to `r • x_c`. -/
def gaSpecialSim (stmt : X × X) (c : Bool) : ProbComp (X × G) := do
  let r ← $ᵗ G
  pure (r • (if c then stmt.2 else stmt.1), r)

open OracleComp.ProgramLogic OracleComp.ProgramLogic.Relational in
/-- Special HVZK of `gaSigma`: for challenge `false` the honest pair is
`(h • x₀, h)`; for `true` it is `(h • x₀, h * g⁻¹)`, and `r = h * g⁻¹` is a
bijective reindexing of the nonce with `r • x₁ = h • x₀`. -/
theorem gaSigma_specialHVZK :
    SpecialHVZK (gaSigma G X).toChallengeVerifyProtocol (gaSpecialSim G X) := by
  intro stmt g hg c
  have hg' : g • stmt.1 = stmt.2 := of_decide_eq_true hg
  let : MeasurableSpace (X × G) := ⊤
  refine EvalDistEq.of_evalDist_eq ?_
  simp only [honestCommitResponse, gaSigma, gaSpecialSim, bind_assoc, pure_bind]
  refine evalDist_eq_of_relTriple_eqRel (spec₁ := unifSpec) (spec₂ := unifSpec) ?_
  cases c
  · exact relTriple_bind_uniformSample_bij (f := id)
      (fun h => relTriple_pure_pure (by simp [EqRel])) Function.bijective_id
  · exact relTriple_bind_uniformSample_bij (f := (· * g⁻¹))
      (fun h => relTriple_pure_pure (by simp [EqRel, ← hg', mul_smul]))
      (Equiv.mulRight g⁻¹).bijective

/-- Special predictability of `gaSigma`: whatever the challenge, the simulated
commitment `r • x_c` takes a given value with probability at most `k / |G|`
when every stabiliser has at most `k` elements. -/
theorem gaSpecialSim_specialPredictability [Fintype G] (k : ℕ)
    (hk : ∀ x : X, Nat.card (MulAction.stabilizer G x) ≤ k) :
    (gaSigma G X).toChallengeVerifyProtocol.specialSimCommitPredictability (gaSpecialSim G X)
      ((k : ℝ≥0∞) / Fintype.card G) := by
  classical
  intro stmt c y
  have hinner : Pr{let r ← $ᵗ G}[r • (if c then stmt.2 else stmt.1) = y] ≤
      (k : ℝ≥0∞) / Fintype.card G := by
    rw [SampleableType.prEvent_uniformSample]
    gcongr
    exact_mod_cast (card_filter_smul_eq_le G X _ y).trans (hk _)
  unfold gaSpecialSim
  simpa only [prEvent_norm] using hinner

end Assay
