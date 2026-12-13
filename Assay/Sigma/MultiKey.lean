/-
  Assay - machine-checked cryptographic reference specifications
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/hatter6822/Orbcrypt/blob/main/LICENSE
-/

module
public import Assay.Sigma.Basic
public import Assay.Sigma.Parallel
public import VCVio.CryptoFoundations.HardnessAssumptions.HardRelation

/-!
# The multi-key group-action Σ-protocol

LESS and MEDS publish `s` keys `x₀, x₁, …, x_{s-1}` with `x_i = g_i • x₀`
(and `g₀ = 1`), and challenge with an index `c ∈ Fin s`:

1. **Commit**: sample `h ← G`, send `y := h • x₀`.
2. **Challenge**: an index `c ∈ Fin s`.
3. **Respond**: `r := h * g_c⁻¹`.
4. **Verify**: `r • x_c = y`.

One run has soundness error `1/s` instead of `1/2`. The price is that two
accepting transcripts with challenges `c₁ ≠ c₂` give only an element carrying
`x_{c₁}` to `x_{c₂}`, not the whole secret family. So the protocol has two
relations:

* `mkHonest` — the witness `gs` satisfies `gs i • x₀ = x_i` for every `i`.
  The honest prover needs this, and the key generator outputs it.
* `mkCollision` — the witness `gs` encodes an element `gs j * (gs i)⁻¹` that
  carries `x_i` to `x_j` for some `i ≠ j`. Special soundness extracts this,
  and it is the hard relation of the Fiat–Shamir bound (the multi-target
  problem).

`mkSigma` is a `SigmaProtocol` for `mkCollision` (`mkSigma_speciallySound`).
Completeness and special HVZK hold on `mkHonest`: they are stated for
`sigmaRelabel (mkSigma G X s) (mkHonest G X s)` (`mkSigma_perfectlyComplete`,
`mkSigma_specialHVZK`). VCVio's `FiatShamir.euf_cma_bound_of_hvzkOn` needs
them only on generated keys, which satisfy `mkHonest`
(`mkHonest_of_supportRel`); `Assay.Signature` applies it.

## Relabelling

A `SigmaProtocol`'s relation is a type index only: no field mentions it.
`sigmaRelabel σ R` is the same protocol regarded as one for `R`. It commutes
with `SigmaProtocol.parallel` and with challenge restriction, so VCVio's results on
parallel repetition and special HVZK (`Assay.Sigma.Parallel`), stated
for a single relation, apply to completeness and HVZK on `mkHonest`.
-/

@[expose] public section

open OracleSpec OracleComp SigmaProtocol
open ChallengeVerifyProtocol (honestCommitResponse SpecialHVZK)
open scoped ENNReal

namespace Assay

/-! ## Relabelling the relation -/

section relabel

variable {Stmt Wit Commit PrvState Chal Resp : Type} {rel : Stmt → Wit → Bool}

/-- The same Σ-protocol regarded as a protocol for the relation `R`. -/
def sigmaRelabel (σ : SigmaProtocol ProbComp Stmt Wit Commit PrvState Chal Resp rel)
    (R : Stmt → Wit → Bool) : SigmaProtocol ProbComp Stmt Wit Commit PrvState Chal Resp R where
  commit := σ.commit
  respond := σ.respond
  verify := σ.verify
  sim := σ.sim
  extract := σ.extract

variable {σ : SigmaProtocol ProbComp Stmt Wit Commit PrvState Chal Resp rel}
  {R : Stmt → Wit → Bool}

/-- Perfect completeness of the relabelled protocol is completeness on `R`. -/
theorem perfectlyCompleteOn_of_sigmaRelabel (h : (sigmaRelabel σ R).PerfectlyComplete) :
    σ.PerfectlyCompleteOn R :=
  fun x w hxw ω => h x w hxw ω

/-- Perfect HVZK of the relabelled protocol is HVZK on `R` with error `0`. -/
theorem hvzkOn_of_sigmaRelabel [SampleableType Chal] {S : Stmt → ProbComp (Commit × Chal × Resp)}
    (h : (sigmaRelabel σ R).PerfectHVZK S) : σ.HVZKOn R S 0 := by
  intro x w hxw
  have hx := h x w hxw
  simp only [evalDistEq_iff_evalDist_eq] at hx
  simp only [nonpos_iff_eq_zero, measureETVDist_eq_zero_iff]
  exact hx

/-- `PerfectlyCompleteOn` is monotone in the relation. -/
theorem perfectlyCompleteOn_mono {R' : Stmt → Wit → Bool} (h : σ.PerfectlyCompleteOn R)
    (hR : ∀ x w, R' x w = true → R x w = true) : σ.PerfectlyCompleteOn R' :=
  fun x w hxw ω => h x w (hR x w hxw) ω

/-- `HVZKOn` is monotone in the relation. -/
theorem hvzkOn_mono [SampleableType Chal] {R' : Stmt → Wit → Bool} {S : Stmt → ProbComp (Commit × Chal × Resp)}
    {ζ : ℝ≥0∞} (h : σ.HVZKOn R S ζ) (hR : ∀ x w, R' x w = true → R x w = true) :
    σ.HVZKOn R' S ζ :=
  fun x w hxw => h x w (hR x w hxw)

/-- Relabelling commutes with challenge restriction of the interaction. -/
theorem sigmaRelabel_restrictChallenges {C : Type} (encode : C → Chal) :
    (sigmaRelabel σ R).toChallengeVerifyProtocol.restrictChallenges encode =
      (sigmaRelabel (σ.restrictChallenges encode) R).toChallengeVerifyProtocol := rfl

/-- Relabelling commutes with parallel repetition. -/
theorem parallel_sigmaRelabel [Inhabited Wit] [DecidableEq Chal] (t : ℕ) :
    SigmaProtocol.parallel (sigmaRelabel σ R) t = sigmaRelabel (SigmaProtocol.parallel σ t) R := by
  induction t with
  | zero => rfl
  | succ t ih =>
    simp only [SigmaProtocol.parallel, ih]
    rfl

end relabel

/-- A group is inhabited by its identity. `SigmaProtocol.parallel` needs a
default witness for its zero-copy case, whose extractor is never run on two
distinct challenges. -/
abbrev groupInhabited (G : Type) [Group G] : Inhabited G := ⟨1⟩


/-! ## The protocol -/

variable (G : Type) [Group G] [SampleableType G]
variable (X : Type) [MulAction G X] [DecidableEq X]
variable (s : ℕ) [NeZero s]

/-- The honest relation: `gs i` carries `x₀` to `x_i` for every `i`. -/
def mkHonest (xs : Fin s → X) (gs : Fin s → G) : Bool := decide (∀ i, gs i • xs 0 = xs i)

/-- The multi-target relation: for some `i ≠ j`, the element `gs j * (gs i)⁻¹`
carries `x_i` to `x_j`. -/
def mkCollision (xs : Fin s → X) (gs : Fin s → G) : Bool :=
  decide (∃ i j : Fin s, i ≠ j ∧ (gs j * (gs i)⁻¹) • xs i = xs j)

omit [SampleableType G] in
/-- With at least two keys, an honest witness gives a collision between the
keys `0` and `1`. -/
theorem mkCollision_of_mkHonest (hs : 1 < s) {xs : Fin s → X} {gs : Fin s → G}
    (h : mkHonest G X s xs gs = true) : mkCollision G X s xs gs = true := by
  have h' : ∀ i, gs i • xs 0 = xs i := of_decide_eq_true h
  refine decide_eq_true ⟨0, ⟨1, hs⟩, ?_, ?_⟩
  · intro h01
    have := congrArg Fin.val h01
    simp at this
  · rw [mul_smul, ← h' 0, inv_smul_smul, h']

/-- The multi-key group-action Σ-protocol, as a protocol for `mkCollision`.
The extractor returns the family that is `r₂⁻¹ * r₁` at `c₂` and `1`
elsewhere, which encodes the element carrying `x_{c₁}` to `x_{c₂}`. -/
def mkSigma : SigmaProtocol ProbComp (Fin s → X) (Fin s → G) X G (Fin s) G
    (mkCollision G X s) where
  commit xs _gs := do
    let h ← $ᵗ G
    return (h • xs 0, h)
  respond _xs gs h c := pure (h * (gs c)⁻¹)
  verify xs y c r := decide (r • xs c = y)
  sim xs := do
    let h ← $ᵗ G
    return h • xs 0
  extract _c₁ r₁ c₂ r₂ := pure fun k => if k = c₂ then r₂⁻¹ * r₁ else 1

/-- Completeness on honest witnesses: `(h * g_c⁻¹) • x_c = h • x₀`. -/
theorem mkSigma_perfectlyComplete :
    (sigmaRelabel (mkSigma G X s) (mkHonest G X s)).PerfectlyComplete := by
  intro xs gs hgs c
  rw [← prEvent_eq_evalDist_singleton]
  have h' : ∀ i, gs i • xs 0 = xs i := of_decide_eq_true hgs
  have hverify : ∀ h : G, (h * (gs c)⁻¹) • xs c = h • xs 0 := by
    intro h
    rw [← h' c, mul_smul, inv_smul_smul]
  simp only [sigmaRelabel, mkSigma, monad_norm]
  simp [hverify]

/-- Special soundness for `mkCollision`: `r₁ • x_{c₁} = y = r₂ • x_{c₂}`, so
`r₂⁻¹ * r₁` carries `x_{c₁}` to `x_{c₂}`. -/
theorem mkSigma_speciallySound : SpeciallySound (mkSigma G X s) := by
  intro xs y c₁ c₂ r₁ r₂ hne hv₁ hv₂ w hw
  dsimp [mkSigma] at *
  simp only [support_pure, Set.mem_singleton_iff] at hw
  subst hw
  simp only [decide_eq_true_eq] at hv₁ hv₂
  refine decide_eq_true ⟨c₁, c₂, hne, ?_⟩
  simp only [ite_true, hne, ite_false, inv_one, mul_one]
  rw [mul_smul, hv₁, ← hv₂, inv_smul_smul]

/-- The special simulator: for a fixed challenge `c`, draw `r` and commit to
`r • x_c`. -/
def mkSpecialSim (xs : Fin s → X) (c : Fin s) : ProbComp (X × G) := do
  let r ← $ᵗ G
  return (r • xs c, r)

open OracleComp.ProgramLogic OracleComp.ProgramLogic.Relational in
/-- Special HVZK on honest witnesses: for a fixed challenge `c`, the response
`h * g_c⁻¹` is a bijective reindexing of the nonce `h`, and
`(h * g_c⁻¹) • x_c = h • x₀`. -/
theorem mkSigma_specialHVZK :
    SpecialHVZK (sigmaRelabel (mkSigma G X s) (mkHonest G X s)).toChallengeVerifyProtocol
      (mkSpecialSim G X s) := by
  intro xs gs hgs c
  have h' : ∀ i, gs i • xs 0 = xs i := of_decide_eq_true hgs
  let : MeasurableSpace (X × G) := ⊤
  refine EvalDistEq.of_evalDist_eq ?_
  simp only [honestCommitResponse, sigmaRelabel, mkSigma, mkSpecialSim, bind_assoc, pure_bind]
  refine evalDist_eq_of_relTriple_eqRel (spec₁ := unifSpec) (spec₂ := unifSpec) ?_
  exact relTriple_bind_uniformSample_bij (f := (· * (gs c)⁻¹))
    (fun h => relTriple_pure_pure (by simp [EqRel, ← h' c, mul_smul]))
    (Equiv.mulRight (gs c)⁻¹).bijective

/-- Special predictability: if every stabiliser has at most `k` elements, the
simulated commitment `r • x_c` takes any value with probability at most
`k / |G|`. -/
theorem mkSpecialSim_specialPredictability [Fintype G] (k : ℕ)
    (hk : ∀ x : X, Nat.card (MulAction.stabilizer G x) ≤ k) :
    (mkSigma G X s).toChallengeVerifyProtocol.specialSimCommitPredictability
      (mkSpecialSim G X s) ((k : ℝ≥0∞) / Fintype.card G) := by
  classical
  intro xs c y
  unfold mkSpecialSim
  have hinner : Pr{let r ← $ᵗ G}[r • xs c = y] ≤ (k : ℝ≥0∞) / Fintype.card G := by
    rw [SampleableType.prEvent_uniformSample]
    gcongr
    exact_mod_cast (card_filter_smul_eq_le G X _ y).trans (hk _)
  simpa only [prEvent_norm] using hinner

/-! ## Key generation -/

/-- Key generation: draw `x₀` from `base` and a family `g`, and normalise it to
`gs i := g i * (g 0)⁻¹`, so that `gs 0 = 1`. The public keys are `gs i • x₀`;
key `0` is `x₀` itself. -/
def mkKeyGen (base : ProbComp X) : ProbComp ((Fin s → X) × (Fin s → G)) := do
  let x₀ ← base
  let g ← $ᵗ (Fin s → G)
  return (fun i => (g i * (g 0)⁻¹) • x₀, fun i => g i * (g 0)⁻¹)

/-- Generated keys satisfy the honest relation. -/
theorem mkHonest_of_mem_support_mkKeyGen (base : ProbComp X) {xs : Fin s → X}
    {gs : Fin s → G} (h : (xs, gs) ∈ support (mkKeyGen G X s base)) :
    mkHonest G X s xs gs = true := by
  simp only [mkKeyGen, mem_support_bind_iff, mem_support_pure_iff, Prod.mk.injEq] at h
  obtain ⟨x₀, -, g, -, rfl, rfl⟩ := h
  refine decide_eq_true fun i => ?_
  simp only [mul_inv_cancel, one_smul]

/-- The multi-key key generator as a `GenerableRelation` for the multi-target
relation `mkCollision`, for at least two keys. -/
def mkGenerable (base : ProbComp X) [Fact (1 < s)] :
    GenerableRelation (Fin s → X) (Fin s → G) (mkCollision G X s) where
  gen := mkKeyGen G X s base
  gen_sound _ _ h :=
    mkCollision_of_mkHonest G X s Fact.out (mkHonest_of_mem_support_mkKeyGen G X s base h)

/-- Every generated pair is honest: `supportRel` of `mkGenerable` is contained
in `mkHonest`. -/
theorem mkHonest_of_supportRel (base : ProbComp X) [Fact (1 < s)] {xs : Fin s → X}
    {gs : Fin s → G} (h : (mkGenerable G X s base).supportRel xs gs = true) :
    mkHonest G X s xs gs = true :=
  mkHonest_of_mem_support_mkKeyGen G X s base
    (((mkGenerable G X s base).supportRel_eq_true_iff xs gs).mp h)

end Assay
