/-
  Assay - machine-checked cryptographic reference specifications
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/hatter6822/Orbcrypt/blob/main/LICENSE
-/

module
public import Assay.Sigma.Basic
public import Assay.GroupAction.Canonical

/-!
# The group-action Σ-protocol modulo a second action

LESS commits to a code up to a change of basis: the group `G` (monomial
matrices) acts on generator matrices `X`, a second group `H` (invertible
matrices) acts on `X` too, the two actions commute, and the prover sends the
canonical form of its commitment under `H` (the reduced row echelon form).
This file states that protocol for any commuting actions and any canonical
form `cf : CanonicalForm H X`.

A statement is a pair `(x₀, x₁)` and a witness is `g` with `g • x₀` in the
`H`-orbit of `x₁`, that is `cf.canon (g • x₀) = cf.canon x₁` (`canonRel`).

1. **Commit**: sample `h ← G`, send `y := cf.canon (h • x₀)`.
2. **Challenge**: a bit `c`.
3. **Respond**: `h` if `c = false`, `h * g⁻¹` if `c = true`.
4. **Verify**: `cf.canon (r • x_c) = y`.

Every step reduces to `canon_smul_eq_canon_smul_iff`: since the actions
commute, `G` permutes the `H`-orbits, so `cf.canon (g • x) = cf.canon (g • y)`
exactly when `cf.canon x = cf.canon y`.

## Main results

* `canonSigma_perfectlyComplete`, `canonSigma_speciallySound` (extractor
  `r₂⁻¹ * r₁`), `canonSigma_perfectHVZK` (simulator
  `c ← Bool; r ← G; (cf.canon (r • x_c), c, r)`).
* `canonSigma_simCommitPredictability` — if for every `x` at most `k`
  elements `g` keep `g • x` in the `H`-orbit of `x` (for LESS: the
  automorphism group of the code), no commitment has probability above
  `k / |G|`.
* `canonSigma_specialHVZK`, `canonSpecialSim_specialPredictability` — the
  special-simulator versions, for restricted challenge sets.
-/

@[expose] public section

open OracleSpec OracleComp SigmaProtocol Assay
open ChallengeVerifyProtocol (honestCommitResponse SpecialHVZK)
open scoped ENNReal

namespace Assay

variable (G : Type) [Group G] [SampleableType G]
variable {H : Type} [Group H]
variable (X : Type) [MulAction G X] [MulAction H X] [SMulCommClass G H X] [DecidableEq X]
variable (cf : CanonicalForm H X)

omit [SampleableType G] [DecidableEq X] in
/-- `G` permutes the `H`-orbits: translating both points by `g` does not change
whether their canonical forms agree. -/
theorem canon_smul_eq_canon_smul_iff (g : G) (x y : X) :
    cf.canon (g • x) = cf.canon (g • y) ↔ cf.canon x = cf.canon y := by
  rw [cf.orbit_iff, cf.orbit_iff, MulAction.orbit_eq_iff, MulAction.orbit_eq_iff,
    MulAction.mem_orbit_iff, MulAction.mem_orbit_iff]
  refine exists_congr fun h => ?_
  rw [← smul_comm g h y, smul_left_cancel_iff]

omit [SampleableType G] [DecidableEq X] in
/-- The canonical forms of `x` and `y` agree exactly when `x` is in the
`H`-orbit of `y`. -/
theorem canon_eq_canon_iff_mem_orbit (x y : X) :
    cf.canon x = cf.canon y ↔ x ∈ MulAction.orbit H y := by
  rw [cf.orbit_iff, MulAction.orbit_eq_iff]

/-- The relation of the canonical-form protocol: `g` carries `x₀` into the
`H`-orbit of `x₁`. -/
def canonRel (stmt : X × X) (g : G) : Bool :=
  decide (cf.canon (g • stmt.1) = cf.canon stmt.2)

/-- The group-action Σ-protocol modulo `H`: commitments are canonical forms.
The `sim` field is the commitment of the honest prover without the witness;
HVZK uses the full transcript simulator `canonSimTranscript`. -/
def canonSigma : SigmaProtocol ProbComp (X × X) G X G Bool G (canonRel G X cf) where
  commit stmt _g := do
    let h ← $ᵗ G
    return (cf.canon (h • stmt.1), h)
  respond _stmt g h c := pure (if c then h * g⁻¹ else h)
  verify stmt y c r := decide (cf.canon (r • (if c then stmt.2 else stmt.1)) = y)
  sim stmt := do
    let h ← $ᵗ G
    return cf.canon (h • stmt.1)
  extract c₁ r₁ _c₂ r₂ := pure (if c₁ then r₁⁻¹ * r₂ else r₂⁻¹ * r₁)

omit [SampleableType G] [DecidableEq X] in
/-- The honest response to challenge `true` opens the commitment against `x₁`:
`cf.canon ((h * g⁻¹) • x₁) = cf.canon (h • x₀)` when `g` is a witness. -/
theorem canon_respond_eq {x₀ x₁ : X} {g : G} (hg : cf.canon (g • x₀) = cf.canon x₁) (h : G) :
    cf.canon ((h * g⁻¹) • x₁) = cf.canon (h • x₀) := by
  have hx : h • x₀ = (h * g⁻¹) • (g • x₀) := by rw [smul_smul, inv_mul_cancel_right]
  rw [hx, canon_smul_eq_canon_smul_iff G X cf, hg]

/-- Perfect completeness, from `canon_respond_eq`. -/
theorem canonSigma_perfectlyComplete : (canonSigma G X cf).PerfectlyComplete := by
  intro stmt g hg c
  rw [← prEvent_eq_evalDist_singleton]
  have hg' : cf.canon (g • stmt.1) = cf.canon stmt.2 := of_decide_eq_true hg
  simp only [canonSigma, monad_norm]
  cases c
  · simp
  · simp [canon_respond_eq G X cf hg']

/-- Special soundness: `cf.canon (r₁ • x₀) = cf.canon (r₂ • x₁)` gives
`cf.canon ((r₂⁻¹ * r₁) • x₀) = cf.canon x₁` after translating by `r₂⁻¹`. -/
theorem canonSigma_speciallySound : SpeciallySound (canonSigma G X cf) := by
  intro stmt y c₁ c₂ r₁ r₂ hne hv₁ hv₂ w hw
  dsimp [canonSigma] at *
  simp only [support_pure, Set.mem_singleton_iff] at hw
  subst hw
  simp only [decide_eq_true_eq] at hv₁ hv₂
  simp only [canonRel, decide_eq_true_eq]
  have key : ∀ a b : G, cf.canon (a • stmt.1) = cf.canon (b • stmt.2) →
      cf.canon ((b⁻¹ * a) • stmt.1) = cf.canon stmt.2 := by
    intro a b hab
    rw [← canon_smul_eq_canon_smul_iff G X cf b, smul_smul, mul_inv_cancel_left, hab]
  cases c₁ <;> cases c₂
  · exact absurd rfl hne
  · simp only [Bool.false_eq_true, ite_false, ite_true] at hv₁ hv₂ ⊢
    exact key _ _ (hv₁.trans hv₂.symm)
  · simp only [Bool.false_eq_true, ite_false, ite_true] at hv₁ hv₂ ⊢
    exact key _ _ (hv₂.trans hv₁.symm)
  · exact absurd rfl hne

/-- The transcript simulator: draw the challenge `c` and the response `r`
first, and set the commitment to `cf.canon (r • x_c)`. -/
def canonSimTranscript (stmt : X × X) : ProbComp (X × Bool × G) := do
  let c ← $ᵗ Bool
  let r ← $ᵗ G
  return (cf.canon (r • (if c then stmt.2 else stmt.1)), c, r)

omit [SMulCommClass G H X] in
/-- Closed form of the honest transcript: nonce, then challenge, then the
response determined by both. -/
private lemma canonRealTranscript_eq (stmt : X × X) (g : G) :
    (canonSigma G X cf).realTranscript stmt g =
      (do
        let h ← $ᵗ G
        let c ← $ᵗ Bool
        pure ((cf.canon (h • stmt.1), c, if c then h * g⁻¹ else h) : X × Bool × G)) := by
  simp only [ChallengeVerifyProtocol.realTranscript_probComp, canonSigma, monad_norm]

open OracleComp.ProgramLogic OracleComp.ProgramLogic.Relational in
/-- Perfect honest-verifier zero-knowledge. After drawing the challenge first,
the response `r = h * g⁻¹` (for `c = true`) is a bijective reindexing of the
nonce `h`, and `cf.canon (r • x₁) = cf.canon (h • x₀)`. -/
theorem canonSigma_perfectHVZK :
    (canonSigma G X cf).PerfectHVZK (canonSimTranscript G X cf) := by
  intro stmt g hg
  have hg' : cf.canon (g • stmt.1) = cf.canon stmt.2 := of_decide_eq_true hg
  let : MeasurableSpace (X × Bool × G) := ⊤
  refine EvalDistEq.of_evalDist_eq ?_
  calc 𝒟[(canonSigma G X cf).realTranscript stmt g]
      = 𝒟[do
          let c ← $ᵗ Bool
          let h ← $ᵗ G
          pure ((cf.canon (h • stmt.1), c, if c then h * g⁻¹ else h) : X × Bool × G)] := by
        rw [canonRealTranscript_eq, OracleComp.evalDist_bind_bind_swap]
    _ = 𝒟[canonSimTranscript G X cf stmt] := by
        unfold canonSimTranscript
        refine evalDist_eq_of_relTriple_eqRel (spec₁ := unifSpec) (spec₂ := unifSpec) ?_
        rvcstep
        intro c _ hc
        subst hc
        cases c
        · rvcstep using id
          exact Function.bijective_id
        · rvcstep using (· * g⁻¹)
          · refine relTriple_pure_pure ?_
            simp only [EqRel, ite_true, canon_respond_eq G X cf hg']
          · exact (Equiv.mulRight g⁻¹).bijective

omit [SampleableType G] in
/-- The elements of `G` whose translate of `x` has canonical form `y` are a
coset of `{g | g • x ∈ H • x}` or empty. -/
theorem card_filter_canon_smul_eq_le [Fintype G] (x y : X) :
    (Finset.univ.filter fun r : G => cf.canon (r • x) = y).card ≤
      Nat.card {g : G // g • x ∈ MulAction.orbit H x} := by
  classical
  by_cases hy : ∃ r₀ : G, cf.canon (r₀ • x) = y
  · obtain ⟨r₀, rfl⟩ := hy
    have hiff : ∀ r : G, cf.canon (r • x) = cf.canon (r₀ • x) ↔
        (r₀⁻¹ * r) • x ∈ MulAction.orbit H x := by
      intro r
      rw [← canon_eq_canon_iff_mem_orbit X cf, ← canon_smul_eq_canon_smul_iff G X cf r₀⁻¹,
        smul_smul, smul_smul, inv_mul_cancel, one_smul]
    let e : {r : G // cf.canon (r • x) = cf.canon (r₀ • x)} ≃
        {g : G // g • x ∈ MulAction.orbit H x} :=
      { toFun := fun r => ⟨r₀⁻¹ * r.1, (hiff r.1).mp r.2⟩
        invFun := fun g => ⟨r₀ * g.1, (hiff _).mpr (by simpa using g.2)⟩
        left_inv := fun r => by simp
        right_inv := fun g => by simp }
    rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card, Nat.card_congr e]
  · have hempty : (Finset.univ.filter fun r : G => cf.canon (r • x) = y) = ∅ := by
      ext r
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
      exact fun h => hy ⟨r, h⟩
    simp [hempty]

/-- Commitment predictability of the simulator: if for every `x` at most `k`
elements `g` keep `g • x` in the `H`-orbit of `x`, the simulated commitment
takes any given value with probability at most `k / |G|`. -/
theorem canonSigma_simCommitPredictability [Fintype G] (k : ℕ)
    (hk : ∀ x : X, Nat.card {g : G // g • x ∈ MulAction.orbit H x} ≤ k) :
    (canonSigma G X cf).simCommitPredictability (canonSimTranscript G X cf)
      ((k : ℝ≥0∞) / Fintype.card G) := by
  classical
  intro stmt y
  unfold canonSimTranscript
  refine prEvent_bind_le_of_forall_le ($ᵗ Bool) _ (fun t : X × Bool × G => t.1 = y)
    fun c => ?_
  have hinner : Pr{let r ← $ᵗ G}[cf.canon (r • (if c then stmt.2 else stmt.1)) = y] ≤
      (k : ℝ≥0∞) / Fintype.card G := by
    rw [SampleableType.prEvent_uniformSample]
    gcongr
    exact_mod_cast (card_filter_canon_smul_eq_le G X cf _ y).trans (hk _)
  simpa only [prEvent_norm] using hinner

/-- The special simulator of `canonSigma`: given the challenge `c`, draw
`r ← G` and commit to `cf.canon (r • x_c)`. -/
def canonSpecialSim (stmt : X × X) (c : Bool) : ProbComp (X × G) := do
  let r ← $ᵗ G
  pure (cf.canon (r • (if c then stmt.2 else stmt.1)), r)

open OracleComp.ProgramLogic OracleComp.ProgramLogic.Relational in
/-- Special HVZK of `canonSigma`: for challenge `true` the response
`r = h * g⁻¹` is a bijective reindexing of the nonce, with
`cf.canon (r • x₁) = cf.canon (h • x₀)`. -/
theorem canonSigma_specialHVZK :
    SpecialHVZK (canonSigma G X cf).toChallengeVerifyProtocol (canonSpecialSim G X cf) := by
  intro stmt g hg c
  have hg' : cf.canon (g • stmt.1) = cf.canon stmt.2 := of_decide_eq_true hg
  let : MeasurableSpace (X × G) := ⊤
  refine EvalDistEq.of_evalDist_eq ?_
  simp only [honestCommitResponse, canonSigma, canonSpecialSim, bind_assoc, pure_bind]
  refine evalDist_eq_of_relTriple_eqRel (spec₁ := unifSpec) (spec₂ := unifSpec) ?_
  cases c
  · exact relTriple_bind_uniformSample_bij (f := id)
      (fun h => relTriple_pure_pure (by simp [EqRel])) Function.bijective_id
  · exact relTriple_bind_uniformSample_bij (f := (· * g⁻¹))
      (fun h => relTriple_pure_pure (by simp [EqRel, canon_respond_eq G X cf hg']))
      (Equiv.mulRight g⁻¹).bijective

/-- Special predictability of `canonSigma`, with the same bound as
`canonSigma_simCommitPredictability`. -/
theorem canonSpecialSim_specialPredictability [Fintype G] (k : ℕ)
    (hk : ∀ x : X, Nat.card {g : G // g • x ∈ MulAction.orbit H x} ≤ k) :
    (canonSigma G X cf).toChallengeVerifyProtocol.specialSimCommitPredictability
      (canonSpecialSim G X cf) ((k : ℝ≥0∞) / Fintype.card G) := by
  classical
  intro stmt c y
  have hinner : Pr{let r ← $ᵗ G}[cf.canon (r • (if c then stmt.2 else stmt.1)) = y] ≤
      (k : ℝ≥0∞) / Fintype.card G := by
    rw [SampleableType.prEvent_uniformSample]
    gcongr
    exact_mod_cast (card_filter_canon_smul_eq_le G X cf _ y).trans (hk _)
  unfold canonSpecialSim
  simpa only [prEvent_norm] using hinner

end Assay
