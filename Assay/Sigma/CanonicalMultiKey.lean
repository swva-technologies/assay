/-
  Assay - machine-checked cryptographic reference specifications
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/hatter6822/Orbcrypt/blob/main/LICENSE
-/

module
public import Assay.Sigma.MultiKey
public import Assay.Sigma.Canonical

/-!
# The multi-key Σ-protocol modulo a second action

This is the shape of LESS: `s` public keys, commitments sent as canonical
forms under a second, commuting action `H`, and an index challenge. It
combines `Assay.mkSigma` (several keys) with `Assay.canonSigma`
(canonical commitments).

The public keys are canonical forms `x_i = cf.canon (g_i • x₀)` with `g₀ = 1`.

1. **Commit**: sample `h ← G`, send `y := cf.canon (h • x₀)`.
2. **Challenge**: an index `c ∈ Fin s`.
3. **Respond**: `r := h * g_c⁻¹`.
4. **Verify**: `cf.canon (r • x_c) = y`.

As for `mkSigma` there are two relations:

* `mkCanonHonest` — `g_i • x₀` is in the `H`-orbit of `x_i` for every `i`.
  Completeness and special HVZK hold here, and generated keys satisfy it.
* `mkCanonCollision` — for some `i ≠ j`, `g_j * g_i⁻¹` carries `x_i` into
  the `H`-orbit of `x_j`. Special soundness extracts this; for LESS it is the
  multi-target monomial code equivalence problem.

## Main results

* `mkCanonSigma_perfectlyComplete`, `mkCanonSigma_speciallySound`,
  `mkCanonSigma_specialHVZK`.
* `mkCanonSpecialSim_specialPredictability` — the bound `k / |G|`, with `k`
  bounding `{g | g • x ∈ H • x}` as in `canonSigma_simCommitPredictability`.
* `mkCanonGenerable`, `mkCanonHonest_of_supportRel` — key generation, and
  generated keys are honest.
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
variable (s : ℕ) [NeZero s]

/-- The honest relation: `gs i • x₀` is in the `H`-orbit of `x_i` for every
`i`. -/
def mkCanonHonest (xs : Fin s → X) (gs : Fin s → G) : Bool :=
  decide (∀ i, cf.canon (gs i • xs 0) = cf.canon (xs i))

/-- The multi-target relation modulo `H`: for some `i ≠ j`, the element
`gs j * (gs i)⁻¹` carries `x_i` into the `H`-orbit of `x_j`. -/
def mkCanonCollision (xs : Fin s → X) (gs : Fin s → G) : Bool :=
  decide (∃ i j : Fin s, i ≠ j ∧ cf.canon ((gs j * (gs i)⁻¹) • xs i) = cf.canon (xs j))

omit [SampleableType G] [DecidableEq X] in
/-- If `a • x` and `b • y` have the same canonical form, `b⁻¹ * a` carries `x`
into the `H`-orbit of `y`. -/
theorem canon_inv_mul_smul_eq {a b : G} {x y : X}
    (h : cf.canon (a • x) = cf.canon (b • y)) : cf.canon ((b⁻¹ * a) • x) = cf.canon y := by
  rw [← canon_smul_eq_canon_smul_iff G X cf b, smul_smul, mul_inv_cancel_left, h]

omit [SampleableType G] in
/-- With at least two keys, an honest witness gives a collision between the
keys `0` and `1`. -/
theorem mkCanonCollision_of_mkCanonHonest (hs : 1 < s) {xs : Fin s → X} {gs : Fin s → G}
    (h : mkCanonHonest G X cf s xs gs = true) : mkCanonCollision G X cf s xs gs = true := by
  have h' : ∀ i, cf.canon (gs i • xs 0) = cf.canon (xs i) := of_decide_eq_true h
  refine decide_eq_true ⟨0, ⟨1, hs⟩, ?_, ?_⟩
  · intro h01
    have := congrArg Fin.val h01
    simp at this
  · have h0 : cf.canon ((gs 0)⁻¹ • xs 0) = cf.canon (xs 0) := by
      have := (canon_smul_eq_canon_smul_iff G X cf (gs 0)⁻¹ (xs 0) (gs 0 • xs 0)).mpr
        (h' 0).symm
      rwa [inv_smul_smul] at this
    rw [← h' ⟨1, hs⟩, mul_smul, canon_smul_eq_canon_smul_iff G X cf, h0]

/-- The multi-key Σ-protocol modulo `H`, as a protocol for `mkCanonCollision`.
The extractor is that of `mkSigma`: the family that is `r₂⁻¹ * r₁` at `c₂`
and `1` elsewhere. -/
def mkCanonSigma : SigmaProtocol ProbComp (Fin s → X) (Fin s → G) X G (Fin s) G
    (mkCanonCollision G X cf s) where
  commit xs _gs := do
    let h ← $ᵗ G
    return (cf.canon (h • xs 0), h)
  respond _xs gs h c := pure (h * (gs c)⁻¹)
  verify xs y c r := decide (cf.canon (r • xs c) = y)
  sim xs := do
    let h ← $ᵗ G
    return cf.canon (h • xs 0)
  extract _c₁ r₁ c₂ r₂ := pure fun k => if k = c₂ then r₂⁻¹ * r₁ else 1

/-- Completeness on honest witnesses, from `canon_respond_eq`. -/
theorem mkCanonSigma_perfectlyComplete :
    (sigmaRelabel (mkCanonSigma G X cf s) (mkCanonHonest G X cf s)).PerfectlyComplete := by
  intro xs gs hgs c
  rw [← prEvent_eq_evalDist_singleton]
  have h' : ∀ i, cf.canon (gs i • xs 0) = cf.canon (xs i) := of_decide_eq_true hgs
  simp only [sigmaRelabel, mkCanonSigma, monad_norm]
  simp [canon_respond_eq G X cf (h' c)]

/-- Special soundness for `mkCanonCollision`: from
`cf.canon (r₁ • x_{c₁}) = cf.canon (r₂ • x_{c₂})`, the element `r₂⁻¹ * r₁`
carries `x_{c₁}` into the `H`-orbit of `x_{c₂}`. -/
theorem mkCanonSigma_speciallySound : SpeciallySound (mkCanonSigma G X cf s) := by
  intro xs y c₁ c₂ r₁ r₂ hne hv₁ hv₂ w hw
  dsimp [mkCanonSigma] at *
  simp only [support_pure, Set.mem_singleton_iff] at hw
  subst hw
  simp only [decide_eq_true_eq] at hv₁ hv₂
  refine decide_eq_true ⟨c₁, c₂, hne, ?_⟩
  simp only [ite_true, hne, ite_false, inv_one, mul_one]
  exact canon_inv_mul_smul_eq G X cf (hv₁.trans hv₂.symm)

/-- The special simulator: for a fixed challenge `c`, draw `r` and commit to
`cf.canon (r • x_c)`. -/
def mkCanonSpecialSim (xs : Fin s → X) (c : Fin s) : ProbComp (X × G) := do
  let r ← $ᵗ G
  return (cf.canon (r • xs c), r)

open OracleComp.ProgramLogic OracleComp.ProgramLogic.Relational in
/-- Special HVZK on honest witnesses: the response `h * g_c⁻¹` is a bijective
reindexing of the nonce `h`, and `cf.canon ((h * g_c⁻¹) • x_c) =
cf.canon (h • x₀)`. -/
theorem mkCanonSigma_specialHVZK :
    SpecialHVZK
      (sigmaRelabel (mkCanonSigma G X cf s) (mkCanonHonest G X cf s)).toChallengeVerifyProtocol
      (mkCanonSpecialSim G X cf s) := by
  intro xs gs hgs c
  have h' : ∀ i, cf.canon (gs i • xs 0) = cf.canon (xs i) := of_decide_eq_true hgs
  let : MeasurableSpace (X × G) := ⊤
  refine EvalDistEq.of_evalDist_eq ?_
  simp only [honestCommitResponse, sigmaRelabel, mkCanonSigma, mkCanonSpecialSim, bind_assoc,
    pure_bind]
  refine evalDist_eq_of_relTriple_eqRel (spec₁ := unifSpec) (spec₂ := unifSpec) ?_
  exact relTriple_bind_uniformSample_bij (f := (· * (gs c)⁻¹))
    (fun h => relTriple_pure_pure (by simp [EqRel, canon_respond_eq G X cf (h' c)]))
    (Equiv.mulRight (gs c)⁻¹).bijective

/-- Special predictability: if for every `x` at most `k` elements `g` keep
`g • x` in the `H`-orbit of `x`, the simulated commitment takes any value with
probability at most `k / |G|`. -/
theorem mkCanonSpecialSim_specialPredictability [Fintype G] (k : ℕ)
    (hk : ∀ x : X, Nat.card {g : G // g • x ∈ MulAction.orbit H x} ≤ k) :
    (mkCanonSigma G X cf s).toChallengeVerifyProtocol.specialSimCommitPredictability
      (mkCanonSpecialSim G X cf s) ((k : ℝ≥0∞) / Fintype.card G) := by
  classical
  intro xs c y
  unfold mkCanonSpecialSim
  have hinner :
      Pr{let r ← $ᵗ G}[cf.canon (r • xs c) = y] ≤ (k : ℝ≥0∞) / Fintype.card G := by
    rw [SampleableType.prEvent_uniformSample]
    gcongr
    exact_mod_cast (card_filter_canon_smul_eq_le G X cf _ y).trans (hk _)
  simpa only [prEvent_norm] using hinner

/-! ## Key generation -/

/-- Key generation: draw `x₀` from `base` and a family `g`, normalise it to
`gs i := g i * (g 0)⁻¹` (so `gs 0 = 1`), and publish the canonical forms
`cf.canon (gs i • x₀)`, as LESS publishes generator matrices in systematic
form. -/
def mkCanonKeyGen (base : ProbComp X) : ProbComp ((Fin s → X) × (Fin s → G)) := do
  let x₀ ← base
  let g ← $ᵗ (Fin s → G)
  return (fun i => cf.canon ((g i * (g 0)⁻¹) • x₀), fun i => g i * (g 0)⁻¹)

omit [SampleableType G] [DecidableEq X] in
/-- `cf.canon (g • cf.canon x) = cf.canon (g • x)`: `cf.canon x` is in the
`H`-orbit of `x`. -/
theorem canon_smul_canon (g : G) (x : X) : cf.canon (g • cf.canon x) = cf.canon (g • x) := by
  rw [canon_smul_eq_canon_smul_iff G X cf, canon_idem]

/-- Generated keys satisfy the honest relation. -/
theorem mkCanonHonest_of_mem_support_mkCanonKeyGen (base : ProbComp X) {xs : Fin s → X}
    {gs : Fin s → G} (h : (xs, gs) ∈ support (mkCanonKeyGen G X cf s base)) :
    mkCanonHonest G X cf s xs gs = true := by
  simp only [mkCanonKeyGen, mem_support_bind_iff, mem_support_pure_iff, Prod.mk.injEq] at h
  obtain ⟨x₀, -, g, -, rfl, rfl⟩ := h
  refine decide_eq_true fun i => ?_
  simp only [mul_inv_cancel, one_smul, canon_smul_canon G X cf, canon_idem]

/-- The key generator as a `GenerableRelation` for `mkCanonCollision`, for at
least two keys. -/
def mkCanonGenerable (base : ProbComp X) [Fact (1 < s)] :
    GenerableRelation (Fin s → X) (Fin s → G) (mkCanonCollision G X cf s) where
  gen := mkCanonKeyGen G X cf s base
  gen_sound _ _ h := mkCanonCollision_of_mkCanonHonest G X cf s Fact.out
    (mkCanonHonest_of_mem_support_mkCanonKeyGen G X cf s base h)

/-- Every generated pair is honest. -/
theorem mkCanonHonest_of_supportRel (base : ProbComp X) [Fact (1 < s)] {xs : Fin s → X}
    {gs : Fin s → G} (h : (mkCanonGenerable G X cf s base).supportRel xs gs = true) :
    mkCanonHonest G X cf s xs gs = true :=
  mkCanonHonest_of_mem_support_mkCanonKeyGen G X cf s base
    (((mkCanonGenerable G X cf s base).supportRel_eq_true_iff xs gs).mp h)

end Assay
