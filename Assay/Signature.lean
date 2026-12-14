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
public import Assay.Sigma.FixedWeight
public import Assay.Sigma.MultiKey
public import Assay.Sigma.Canonical
public import Assay.Sigma.CanonicalMultiKey
public import VCVio.CryptoFoundations.FiatShamir.Sigma.Security

/-!
# The group-action Fiat–Shamir signature

Key generation draws a base point `x₀` from a sampler `base`, a secret
`g ← G`, and publishes `(x₀, g • x₀)`. Signing and verification are VCVio's
Fiat–Shamir transform (`FiatShamir.inROM`) of `t` parallel copies of
`Assay.gaSigma` (`Assay.sigmaParallel`), with the `t` challenge bits
read from a random oracle.

## Main results

* `gaSignature_perfectlyComplete` — honest signatures verify.
* `gaSignature_euf_cma_bound` — VCVio's Pointcheval–Stern bound
  `FiatShamir.euf_cma_bound`, instantiated with perfect HVZK (`ζ_zk = 0`),
  `β = (k / |G|) ^ t` where `k` bounds the size of every stabiliser, and
  challenge term `2⁻ᵗ`. The right-hand side is the success probability of an
  explicit algorithm that, given `(x₀, x₁)` from key generation, finds `g`
  with `g • x₀ = x₁`.
* `gaSignatureFixedWeight_euf_cma_bound` — the same for the LESS-style
  scheme whose challenge is a weight-`w` subset of the `t` rounds
  (`FixedWeight t w`), with challenge term `1 / C(t, w)`. Its HVZK comes from
  special HVZK (`ChallengeVerifyProtocol.SpecialHVZK.restrictChallenges`).
* `mkSignature_euf_cma_bound` — `s` public keys (`mkSigma`, challenges
  `Fin t → Fin s`), challenge term `s⁻ᵗ`. The reduction solves the
  multi-target problem `mkCollision`: find `i ≠ j` and an element carrying
  `x_i` to `x_j`. It uses `FiatShamir.euf_cma_bound_of_hvzkOn`, since HVZK
  holds only on generated (honest) keys.
* `mkSignatureSparse_euf_cma_bound` — the LESS shape: `n + 1` keys and
  challenges in `SparseChallenge t w n` (`w` rounds, each opened against a
  nonzero key), challenge term `1 / (C(t, w) · n ^ w)`.
* `canonSignature_euf_cma_bound`, `canonSignatureFixedWeight_euf_cma_bound` —
  the same two bounds as for `gaSignature` when commitments are canonical
  forms under a second, commuting action `H` (`canonSigma`, as LESS commits
  to codes up to a change of basis). Key recovery is then: find `g` with
  `g • x₀` in the `H`-orbit of `x₁`.
* `mkCanonSignature_euf_cma_bound`, `mkCanonSignatureSparse_euf_cma_bound` —
  the multi-key bounds for `mkCanonSigma`, whose public keys and commitments
  are canonical forms: the full LESS shape. The reduction finds `i ≠ j` and
  `g` with `g • x_i` in the `H`-orbit of `x_j`.

**Status.** The bounds are proved. Reading them as *security* of the schemes
needs the assumption that key recovery (for `s` keys, the multi-target
problem) is hard for the key distribution; nothing here says that any
concrete group action is hard, and the worst-case reductions in `Assay`
are not evidence for it.
-/

@[expose] public section

open OracleSpec OracleComp
open ChallengeVerifyProtocol (parallelTranscript parallelSpecialSim restrictTranscript)
open scoped ENNReal

namespace Assay

variable (G : Type) [Group G] [SampleableType G]
attribute [local instance] groupInhabited
variable (X : Type) [MulAction G X] [DecidableEq X]

/-- Key generation for the group-action relation: draw `x₀` from `base` and
a secret `g ← G`; the public key is `(x₀, g • x₀)`. -/
def gaGenerable (base : ProbComp X) : GenerableRelation (X × X) G (gaRel G X) where
  gen := do
    let x₀ ← base
    let g ← $ᵗ G
    return ((x₀, g • x₀), g)
  gen_sound := by
    intro stmt g h
    simp only [mem_support_bind_iff, mem_support_pure_iff, Prod.mk.injEq] at h
    obtain ⟨x₀, -, g', -, rfl, rfl⟩ := h
    simp [gaRel]

/-- The group-action signature scheme with `t` rounds: Fiat–Shamir applied to
`t` parallel copies of `gaSigma`, with key generation `gaGenerable base`,
signing messages in `M`. -/
abbrev gaSignature (base : ProbComp X) (M : Type) (t : ℕ) :=
  FiatShamir.inROM (SigmaProtocol.parallel (gaSigma G X) t) (gaGenerable G X base) M

/-- Honest signatures verify, from `gaSigma_perfectlyComplete` and VCVio's
Fiat–Shamir completeness theorem. -/
theorem gaSignature_perfectlyComplete (base : ProbComp X) (M : Type) (t : ℕ) :
    SignatureAlg.PerfectlyComplete (gaSignature G X base M t)
      (FiatShamir.runtime (Commit := Fin t → X) (Chal := Fin t → Bool) M) :=
  FiatShamir.perfectlyCorrect _ _ M
    (parallel_perfectlyComplete (gaSigma_perfectlyComplete G X) t)

/-- The challenge term for `t` independent bits is `2⁻ᵗ`. -/
theorem challengeSpaceInv_fin_bool (t : ℕ) :
    FiatShamir.challengeSpaceInv (Fin t → Bool) = ((2 : ℝ≥0∞) ^ t)⁻¹ := by
  simp [FiatShamir.challengeSpaceInv]

/-- **EUF-CMA bound for the `t`-round group-action signature.** For an
adversary with at most `qS` signing and `qH` hash queries and advantage `ε`,
set `ε' := ε - qS · (qS + qH) · (k / |G|) ^ t`. Then

  `ε' · (ε' / (qH + 1) - 2⁻ᵗ) ≤ Pr[the reduction finds g with g • x₀ = x₁]`,

where `k` bounds every stabiliser and the reduction is VCVio's
`FiatShamir.cmaReduction` run with `parallelTranscript`. Proof: special
soundness, perfect HVZK and predictability of `gaSigma`, carried through
`SigmaProtocol.parallel`, fed into `FiatShamir.euf_cma_bound`. -/
theorem gaSignature_euf_cma_bound [Fintype G] (k : ℕ)
    (hk : ∀ x : X, Nat.card (MulAction.stabilizer G x) ≤ k)
    (base : ProbComp X) (M : Type) [DecidableEq M] (t : ℕ)
    (adv : SignatureAlg.UnforgeableAdversary (gaSignature G X base M t))
    (qS qH : ℕ)
    (hQ : ∀ pk, FiatShamir.signHashQueryBound (M := M) (Commit := Fin t → X)
      (Chal := Fin t → Bool) (S' := (Fin t → X) × (Fin t → G)) (oa := adv.main pk) qS qH) :
    let eps :=
      SignatureAlg.unforgeableAdvantage
          (FiatShamir.runtime (Commit := Fin t → X) (Chal := Fin t → Bool) M) adv -
        (qS : ℝ≥0∞) * (qS + qH) * ((k : ℝ≥0∞) / Fintype.card G) ^ t
    eps * (eps / (qH + 1 : ℝ≥0∞) - ((2 : ℝ≥0∞) ^ t)⁻¹) ≤
      Pr{let b ← hardRelationExperiment (gaGenerable G X base)
          (FiatShamir.cmaReduction (SigmaProtocol.parallel (gaSigma G X) t) (gaGenerable G X base) M
            (parallelTranscript (gaSimTranscript G X) t) adv qH)}[b = true] := by
  have hred := FiatShamir.euf_cma_bound
    (SigmaProtocol.parallel (gaSigma G X) t) (gaGenerable G X base) M
    (SigmaProtocol.SpeciallySound.parallel (gaSigma_speciallySound G X) t)
    (parallelTranscript (gaSimTranscript G X) t)
    (ζ_zk := 0)
    ((ChallengeVerifyProtocol.perfectHVZK_iff_hvzk_zero _ _).mp
      (parallel_perfectHVZK (gaSigma_perfectHVZK G X) t))
    (β := ((k : ℝ≥0∞) / Fintype.card G) ^ t)
    (parallel_simCommitPredictability (gaSigma_simCommitPredictability G X k hk) t)
    adv qS qH hQ
  simpa only [mul_zero, zero_add, challengeSpaceInv_fin_bool] using hred

/-- The LESS-style group-action signature: `t` parallel rounds of `gaSigma`,
with the challenge restricted to weight-`w` subsets of the rounds
(`FixedWeight t w`). -/
abbrev gaSignatureFixedWeight (base : ProbComp X) (M : Type) (t w : ℕ) [Fact (w ≤ t)] :=
  FiatShamir.inROM
    ((SigmaProtocol.parallel (gaSigma G X) t).restrictChallenges
      (FixedWeight.toBits (t := t) (w := w)))
    (gaGenerable G X base) M

/-- Honest fixed-weight signatures verify. -/
theorem gaSignatureFixedWeight_perfectlyComplete (base : ProbComp X) (M : Type) (t w : ℕ)
    [Fact (w ≤ t)] :
    SignatureAlg.PerfectlyComplete (gaSignatureFixedWeight G X base M t w)
      (FiatShamir.runtime (Commit := Fin t → X) (Chal := FixedWeight t w) M) :=
  FiatShamir.perfectlyCorrect _ _ M
    ((parallel_perfectlyComplete (gaSigma_perfectlyComplete G X) t).restrictChallenges _)

/-- The challenge term for weight-`w` subsets of `t` rounds is `1 / C(t, w)`. -/
theorem challengeSpaceInv_fixedWeight (t w : ℕ) :
    FiatShamir.challengeSpaceInv (FixedWeight t w) = ((t.choose w : ℕ) : ℝ≥0∞)⁻¹ := by
  simp only [FiatShamir.challengeSpaceInv, FixedWeight.card]

/-- **EUF-CMA bound for the fixed-weight group-action signature.** As
`gaSignature_euf_cma_bound`, with the challenge drawn from the weight-`w`
subsets of the `t` rounds: the challenge term is `1 / C(t, w)` and the
collision term is still `qS · (qS + qH) · (k / |G|) ^ t`. The simulator is
`restrictTranscript` applied to `t` parallel runs of the special simulator
`gaSpecialSim`; perfect HVZK comes from special HVZK
(`ChallengeVerifyProtocol.SpecialHVZK.restrictChallenges`), and special soundness survives the
restriction because `FixedWeight.toBits` is injective. -/
theorem gaSignatureFixedWeight_euf_cma_bound [Fintype G] (k : ℕ)
    (hk : ∀ x : X, Nat.card (MulAction.stabilizer G x) ≤ k)
    (base : ProbComp X) (M : Type) [DecidableEq M] (t w : ℕ) [Fact (w ≤ t)]
    (adv : SignatureAlg.UnforgeableAdversary (gaSignatureFixedWeight G X base M t w))
    (qS qH : ℕ)
    (hQ : ∀ pk, FiatShamir.signHashQueryBound (M := M) (Commit := Fin t → X)
      (Chal := FixedWeight t w) (S' := (Fin t → X) × (Fin t → G)) (oa := adv.main pk) qS qH) :
    let eps :=
      SignatureAlg.unforgeableAdvantage
          (FiatShamir.runtime (Commit := Fin t → X) (Chal := FixedWeight t w) M) adv -
        (qS : ℝ≥0∞) * (qS + qH) * ((k : ℝ≥0∞) / Fintype.card G) ^ t
    eps * (eps / (qH + 1 : ℝ≥0∞) - ((t.choose w : ℕ) : ℝ≥0∞)⁻¹) ≤
      Pr{let b ← hardRelationExperiment (gaGenerable G X base)
          (FiatShamir.cmaReduction
            ((SigmaProtocol.parallel (gaSigma G X) t).restrictChallenges
              (FixedWeight.toBits (t := t) (w := w)))
            (gaGenerable G X base) M
            (restrictTranscript (parallelSpecialSim (gaSpecialSim G X) t)
              (FixedWeight.toBits (t := t) (w := w)))
            adv qH)}[b = true] := by
  have : Inhabited (FixedWeight t w) := Classical.inhabited_of_nonempty inferInstance
  have hred := FiatShamir.euf_cma_bound
    ((SigmaProtocol.parallel (gaSigma G X) t).restrictChallenges
      (FixedWeight.toBits (t := t) (w := w)))
    (gaGenerable G X base) M
    ((SigmaProtocol.SpeciallySound.parallel (gaSigma_speciallySound G X) t).restrictChallenges
      _ (FixedWeight.toBits_injective (t := t) (w := w)))
    (restrictTranscript (parallelSpecialSim (gaSpecialSim G X) t)
              (FixedWeight.toBits (t := t) (w := w)))
    (ζ_zk := 0)
    ((ChallengeVerifyProtocol.perfectHVZK_iff_hvzk_zero _ _).mp
      (ChallengeVerifyProtocol.SpecialHVZK.restrictChallenges
        (parallel_specialHVZK (gaSigma_specialHVZK G X) t) _))
    (β := ((k : ℝ≥0∞) / Fintype.card G) ^ t)
    (ChallengeVerifyProtocol.simCommitPredictability_restrictChallenges
      (parallel_specialSimCommitPredictability (gaSpecialSim_specialPredictability G X k hk) t)
      _)
    adv qS qH hQ
  simpa only [mul_zero, zero_add, challengeSpaceInv_fixedWeight] using hred

/-! ## Multi-key signatures -/

section multiKey

variable (s : ℕ) [NeZero s] [Fact (1 < s)]

/-- The multi-key group-action signature with `t` rounds: Fiat–Shamir applied
to `t` parallel copies of `mkSigma` (challenges `Fin t → Fin s`), with `s`
public keys from `mkGenerable base`. -/
abbrev mkSignature (base : ProbComp X) (M : Type) (t : ℕ) :=
  FiatShamir.inROM (SigmaProtocol.parallel (mkSigma G X s) t) (mkGenerable G X s base) M

/-- Honest multi-key signatures verify. The protocol is complete on honest
witnesses (`mkSigma_perfectlyComplete`), and generated keys are honest. -/
theorem mkSignature_perfectlyComplete (base : ProbComp X) (M : Type) (t : ℕ) :
    SignatureAlg.PerfectlyComplete (mkSignature G X s base M t)
      (FiatShamir.runtime (Commit := Fin t → X) (Chal := Fin t → Fin s) M) := by
  have hc := parallel_perfectlyComplete (mkSigma_perfectlyComplete G X s) t
  rw [parallel_sigmaRelabel] at hc
  exact FiatShamir.perfectlyCorrect_of_perfectlyCompleteOn _ _ M
    (perfectlyCompleteOn_mono (perfectlyCompleteOn_of_sigmaRelabel hc)
      fun _ _ h => mkHonest_of_supportRel G X s base h)

omit [NeZero s] [Fact (1 < s)] in
/-- The challenge term for `t` independent indices in `Fin s` is `s⁻ᵗ`. -/
theorem challengeSpaceInv_fin_fin (t : ℕ) :
    FiatShamir.challengeSpaceInv (Fin t → Fin s) = ((s : ℝ≥0∞) ^ t)⁻¹ := by
  simp [FiatShamir.challengeSpaceInv]

/-- **EUF-CMA bound for the `t`-round multi-key group-action signature.** For
an adversary with at most `qS` signing and `qH` hash queries and advantage
`ε`, set `ε' := ε - qS · (qS + qH) · (k / |G|) ^ t`. Then

  `ε' · (ε' / (qH + 1) - s⁻ᵗ) ≤ Pr[the reduction finds i ≠ j and an element
  carrying x_i to x_j]`,

the multi-target problem for the `s` generated keys. Special soundness gives
`mkCollision`; HVZK holds on generated keys only, which is what
`FiatShamir.euf_cma_bound_of_hvzkOn` asks for. -/
theorem mkSignature_euf_cma_bound [Fintype G] (k : ℕ)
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
      Pr{let b ← hardRelationExperiment (mkGenerable G X s base)
          (FiatShamir.cmaReduction (SigmaProtocol.parallel (mkSigma G X s) t)
            (mkGenerable G X s base) M
            (restrictTranscript (parallelSpecialSim (mkSpecialSim G X s) t) id)
            adv qH)}[b = true] := by
  have hzk := ChallengeVerifyProtocol.SpecialHVZK.restrictChallenges
    (parallel_specialHVZK (mkSigma_specialHVZK G X s) t) (id : (Fin t → Fin s) → _)
  rw [parallel_sigmaRelabel, sigmaRelabel_restrictChallenges] at hzk
  have hred := FiatShamir.euf_cma_bound_of_hvzkOn
    (SigmaProtocol.parallel (mkSigma G X s) t) (mkGenerable G X s base) M
    (SigmaProtocol.SpeciallySound.parallel (mkSigma_speciallySound G X s) t)
    (restrictTranscript (parallelSpecialSim (mkSpecialSim G X s) t) id)
    (ζ_zk := 0)
    (hvzkOn_mono (hvzkOn_of_sigmaRelabel hzk) fun _ _ h => mkHonest_of_supportRel G X s base h)
    (β := ((k : ℝ≥0∞) / Fintype.card G) ^ t)
    (ChallengeVerifyProtocol.simCommitPredictability_restrictChallenges
      (σ := (SigmaProtocol.parallel (mkSigma G X s) t).toChallengeVerifyProtocol)
      (parallel_specialSimCommitPredictability
        (mkSpecialSim_specialPredictability G X s k hk) t) id)
    adv qS qH hQ
  simpa only [mul_zero, zero_add, challengeSpaceInv_fin_fin] using hred

end multiKey

/-! ## LESS-style signatures: several keys and fixed-weight challenges -/

section sparse

/-- `n + 1` keys with `n ≠ 0` are at least two. -/
instance fact_one_lt_succ (n : ℕ) [NeZero n] : Fact (1 < n + 1) :=
  ⟨Nat.succ_lt_succ (Nat.pos_of_neZero n)⟩

variable (n : ℕ) [NeZero n]

/-- The LESS-style signature with `n + 1` public keys: `t` parallel rounds of
`mkSigma`, with the challenge restricted to `SparseChallenge t w n` (a
weight-`w` set of rounds, each opened against a nonzero key). -/
abbrev mkSignatureSparse (base : ProbComp X) (M : Type) (t w : ℕ) [Fact (w ≤ t)] :=
  FiatShamir.inROM
    ((SigmaProtocol.parallel (mkSigma G X (n + 1)) t).restrictChallenges
      (SparseChallenge.toDigits (t := t) (w := w) (n := n)))
    (mkGenerable G X (n + 1) base) M

/-- Honest LESS-style signatures verify. -/
theorem mkSignatureSparse_perfectlyComplete (base : ProbComp X) (M : Type) (t w : ℕ)
    [Fact (w ≤ t)] :
    SignatureAlg.PerfectlyComplete (mkSignatureSparse G X n base M t w)
      (FiatShamir.runtime (Commit := Fin t → X) (Chal := SparseChallenge t w n) M) := by
  have hc := (parallel_perfectlyComplete (mkSigma_perfectlyComplete G X (n + 1))
    t).restrictChallenges (SparseChallenge.toDigits (t := t) (w := w) (n := n))
  rw [parallel_sigmaRelabel] at hc
  have hc' : ((SigmaProtocol.parallel (mkSigma G X (n + 1)) t).restrictChallenges
      (SparseChallenge.toDigits (t := t) (w := w) (n := n))).PerfectlyCompleteOn
        (mkHonest G X (n + 1)) := fun x w hxw ω => hc x w hxw ω
  exact FiatShamir.perfectlyCorrect_of_perfectlyCompleteOn _ _ M
    (perfectlyCompleteOn_mono hc' fun _ _ h => mkHonest_of_supportRel G X (n + 1) base h)

omit [NeZero n] in
/-- The challenge term for sparse challenges is `1 / (C(t, w) · n ^ w)`. -/
theorem challengeSpaceInv_sparseChallenge (t w : ℕ) :
    FiatShamir.challengeSpaceInv (SparseChallenge t w n) =
      ((t.choose w * n ^ w : ℕ) : ℝ≥0∞)⁻¹ := by
  simp only [FiatShamir.challengeSpaceInv, SparseChallenge.card]

/-- **EUF-CMA bound for the LESS-style signature** (`n + 1` keys, weight-`w`
challenges over `t` rounds). With `ε' := ε - qS · (qS + qH) · (k / |G|) ^ t`,

  `ε' · (ε' / (qH + 1) - 1 / (C(t, w) · n ^ w)) ≤ Pr[the reduction solves
  the multi-target problem for the n + 1 keys]`. -/
theorem mkSignatureSparse_euf_cma_bound [Fintype G] (k : ℕ)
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
      Pr{let b ← hardRelationExperiment (mkGenerable G X (n + 1) base)
          (FiatShamir.cmaReduction
            ((SigmaProtocol.parallel (mkSigma G X (n + 1)) t).restrictChallenges
              (SparseChallenge.toDigits (t := t) (w := w) (n := n)))
            (mkGenerable G X (n + 1) base) M
            (restrictTranscript (parallelSpecialSim (mkSpecialSim G X (n + 1)) t)
              (SparseChallenge.toDigits (t := t) (w := w) (n := n)))
            adv qH)}[b = true] := by
  have : Inhabited (SparseChallenge t w n) := Classical.inhabited_of_nonempty inferInstance
  have hzk := ChallengeVerifyProtocol.SpecialHVZK.restrictChallenges
    (parallel_specialHVZK (mkSigma_specialHVZK G X (n + 1)) t)
    (SparseChallenge.toDigits (t := t) (w := w) (n := n))
  rw [parallel_sigmaRelabel, sigmaRelabel_restrictChallenges] at hzk
  have hred := FiatShamir.euf_cma_bound_of_hvzkOn
    ((SigmaProtocol.parallel (mkSigma G X (n + 1)) t).restrictChallenges
      (SparseChallenge.toDigits (t := t) (w := w) (n := n)))
    (mkGenerable G X (n + 1) base) M
    ((SigmaProtocol.SpeciallySound.parallel (mkSigma_speciallySound G X (n + 1)) t
      ).restrictChallenges
      _ (SparseChallenge.toDigits_injective (t := t) (w := w) (n := n)))
    (restrictTranscript (parallelSpecialSim (mkSpecialSim G X (n + 1)) t)
      (SparseChallenge.toDigits (t := t) (w := w) (n := n)))
    (ζ_zk := 0)
    (hvzkOn_mono (hvzkOn_of_sigmaRelabel hzk)
      fun _ _ h => mkHonest_of_supportRel G X (n + 1) base h)
    (β := ((k : ℝ≥0∞) / Fintype.card G) ^ t)
    (ChallengeVerifyProtocol.simCommitPredictability_restrictChallenges
      (σ := (SigmaProtocol.parallel (mkSigma G X (n + 1)) t).toChallengeVerifyProtocol)
      (parallel_specialSimCommitPredictability
        (mkSpecialSim_specialPredictability G X (n + 1) k hk) t) _)
    adv qS qH hQ
  simpa only [mul_zero, zero_add, challengeSpaceInv_sparseChallenge] using hred

end sparse

/-! ## Signatures modulo a second action -/

section canonical

variable {H : Type} [Group H] [MulAction H X] [SMulCommClass G H X]
variable (cf : Assay.CanonicalForm H X)

/-- Key generation for the canonical-form protocol: base point `x₀ ← base`,
secret `g ← G`, public key `(x₀, cf.canon (g • x₀))`. Finding a key means finding `g'`
with `g' • x₀` in the `H`-orbit of `g • x₀`.

The public key is the canonical form of `g • x₀`, not `g • x₀` itself, as LESS publishes a
generator matrix in systematic form: for some actions `g • x₀` reveals `g` (for monomial maps
on generator matrices, comparing columns with those of `x₀` gives the map), and only its
`H`-orbit is meant to be public. -/
def canonGenerable (base : ProbComp X) : GenerableRelation (X × X) G (canonRel G X cf) where
  gen := do
    let x₀ ← base
    let g ← $ᵗ G
    return ((x₀, cf.canon (g • x₀)), g)
  gen_sound := by
    intro stmt g h
    simp only [mem_support_bind_iff, mem_support_pure_iff, Prod.mk.injEq] at h
    obtain ⟨x₀, -, g', -, rfl, rfl⟩ := h
    simp [canonRel, canon_idem]

/-- The canonical-form signature with `t` rounds: Fiat–Shamir applied to `t`
parallel copies of `canonSigma`, whose commitments are canonical forms
under `H`. -/
abbrev canonSignature (base : ProbComp X) (M : Type) (t : ℕ) :=
  FiatShamir.inROM (SigmaProtocol.parallel (canonSigma G X cf) t) (canonGenerable G X cf base) M

/-- Honest canonical-form signatures verify. -/
theorem canonSignature_perfectlyComplete (base : ProbComp X) (M : Type) (t : ℕ) :
    SignatureAlg.PerfectlyComplete (canonSignature G X cf base M t)
      (FiatShamir.runtime (Commit := Fin t → X) (Chal := Fin t → Bool) M) :=
  FiatShamir.perfectlyCorrect _ _ M
    (parallel_perfectlyComplete (canonSigma_perfectlyComplete G X cf) t)

/-- **EUF-CMA bound for the canonical-form signature.** As
`gaSignature_euf_cma_bound`, with `k` bounding, for every `x`, the number of
`g` that keep `g • x` in the `H`-orbit of `x`; the right-hand side is the
success of an explicit algorithm that, given `(x₀, x₁)`, finds `g` with
`g • x₀` in the `H`-orbit of `x₁`. -/
theorem canonSignature_euf_cma_bound [Fintype G] (k : ℕ)
    (hk : ∀ x : X, Nat.card {g : G // g • x ∈ MulAction.orbit H x} ≤ k)
    (base : ProbComp X) (M : Type) [DecidableEq M] (t : ℕ)
    (adv : SignatureAlg.UnforgeableAdversary (canonSignature G X cf base M t))
    (qS qH : ℕ)
    (hQ : ∀ pk, FiatShamir.signHashQueryBound (M := M) (Commit := Fin t → X)
      (Chal := Fin t → Bool) (S' := (Fin t → X) × (Fin t → G)) (oa := adv.main pk) qS qH) :
    let eps :=
      SignatureAlg.unforgeableAdvantage
          (FiatShamir.runtime (Commit := Fin t → X) (Chal := Fin t → Bool) M) adv -
        (qS : ℝ≥0∞) * (qS + qH) * ((k : ℝ≥0∞) / Fintype.card G) ^ t
    eps * (eps / (qH + 1 : ℝ≥0∞) - ((2 : ℝ≥0∞) ^ t)⁻¹) ≤
      Pr{let b ← hardRelationExperiment (canonGenerable G X cf base)
          (FiatShamir.cmaReduction (SigmaProtocol.parallel (canonSigma G X cf) t)
            (canonGenerable G X cf base) M
            (parallelTranscript (canonSimTranscript G X cf) t) adv qH)}[b = true] := by
  have hred := FiatShamir.euf_cma_bound
    (SigmaProtocol.parallel (canonSigma G X cf) t) (canonGenerable G X cf base) M
    (SigmaProtocol.SpeciallySound.parallel (canonSigma_speciallySound G X cf) t)
    (parallelTranscript (canonSimTranscript G X cf) t)
    (ζ_zk := 0)
    ((ChallengeVerifyProtocol.perfectHVZK_iff_hvzk_zero _ _).mp
      (parallel_perfectHVZK (canonSigma_perfectHVZK G X cf) t))
    (β := ((k : ℝ≥0∞) / Fintype.card G) ^ t)
    (parallel_simCommitPredictability (canonSigma_simCommitPredictability G X cf k hk) t)
    adv qS qH hQ
  simpa only [mul_zero, zero_add, challengeSpaceInv_fin_bool] using hred

/-- The fixed-weight canonical-form signature: `t` parallel rounds of
`canonSigma`, with the challenge restricted to weight-`w` subsets of the
rounds. -/
abbrev canonSignatureFixedWeight (base : ProbComp X) (M : Type) (t w : ℕ) [Fact (w ≤ t)] :=
  FiatShamir.inROM
    ((SigmaProtocol.parallel (canonSigma G X cf) t).restrictChallenges
      (FixedWeight.toBits (t := t) (w := w)))
    (canonGenerable G X cf base) M

/-- Honest fixed-weight canonical-form signatures verify. -/
theorem canonSignatureFixedWeight_perfectlyComplete (base : ProbComp X) (M : Type) (t w : ℕ)
    [Fact (w ≤ t)] :
    SignatureAlg.PerfectlyComplete (canonSignatureFixedWeight G X cf base M t w)
      (FiatShamir.runtime (Commit := Fin t → X) (Chal := FixedWeight t w) M) :=
  FiatShamir.perfectlyCorrect _ _ M
    ((parallel_perfectlyComplete (canonSigma_perfectlyComplete G X cf) t).restrictChallenges
      _)

/-- **EUF-CMA bound for the fixed-weight canonical-form signature**, with
challenge term `1 / C(t, w)`; HVZK comes from `canonSigma_specialHVZK`. -/
theorem canonSignatureFixedWeight_euf_cma_bound [Fintype G] (k : ℕ)
    (hk : ∀ x : X, Nat.card {g : G // g • x ∈ MulAction.orbit H x} ≤ k)
    (base : ProbComp X) (M : Type) [DecidableEq M] (t w : ℕ) [Fact (w ≤ t)]
    (adv : SignatureAlg.UnforgeableAdversary (canonSignatureFixedWeight G X cf base M t w))
    (qS qH : ℕ)
    (hQ : ∀ pk, FiatShamir.signHashQueryBound (M := M) (Commit := Fin t → X)
      (Chal := FixedWeight t w) (S' := (Fin t → X) × (Fin t → G)) (oa := adv.main pk) qS qH) :
    let eps :=
      SignatureAlg.unforgeableAdvantage
          (FiatShamir.runtime (Commit := Fin t → X) (Chal := FixedWeight t w) M) adv -
        (qS : ℝ≥0∞) * (qS + qH) * ((k : ℝ≥0∞) / Fintype.card G) ^ t
    eps * (eps / (qH + 1 : ℝ≥0∞) - ((t.choose w : ℕ) : ℝ≥0∞)⁻¹) ≤
      Pr{let b ← hardRelationExperiment (canonGenerable G X cf base)
          (FiatShamir.cmaReduction
            ((SigmaProtocol.parallel (canonSigma G X cf) t).restrictChallenges
              (FixedWeight.toBits (t := t) (w := w)))
            (canonGenerable G X cf base) M
            (restrictTranscript (parallelSpecialSim (canonSpecialSim G X cf) t)
              (FixedWeight.toBits (t := t) (w := w)))
            adv qH)}[b = true] := by
  have : Inhabited (FixedWeight t w) := Classical.inhabited_of_nonempty inferInstance
  have hred := FiatShamir.euf_cma_bound
    ((SigmaProtocol.parallel (canonSigma G X cf) t).restrictChallenges
      (FixedWeight.toBits (t := t) (w := w)))
    (canonGenerable G X cf base) M
    ((SigmaProtocol.SpeciallySound.parallel (canonSigma_speciallySound G X cf) t).restrictChallenges
      _ (FixedWeight.toBits_injective (t := t) (w := w)))
    (restrictTranscript (parallelSpecialSim (canonSpecialSim G X cf) t)
              (FixedWeight.toBits (t := t) (w := w)))
    (ζ_zk := 0)
    ((ChallengeVerifyProtocol.perfectHVZK_iff_hvzk_zero _ _).mp
      (ChallengeVerifyProtocol.SpecialHVZK.restrictChallenges
        (parallel_specialHVZK (canonSigma_specialHVZK G X cf) t) _))
    (β := ((k : ℝ≥0∞) / Fintype.card G) ^ t)
    (ChallengeVerifyProtocol.simCommitPredictability_restrictChallenges
      (parallel_specialSimCommitPredictability
        (canonSpecialSim_specialPredictability G X cf k hk) t) _)
    adv qS qH hQ
  simpa only [mul_zero, zero_add, challengeSpaceInv_fixedWeight] using hred

end canonical

/-! ## Multi-key signatures modulo a second action (the LESS shape) -/

section canonicalMultiKey

variable {H : Type} [Group H] [MulAction H X] [SMulCommClass G H X]
variable (cf : Assay.CanonicalForm H X)

section indices

variable (s : ℕ) [NeZero s] [Fact (1 < s)]

/-- The multi-key canonical-form signature with `t` rounds: Fiat–Shamir
applied to `t` parallel copies of `mkCanonSigma` (challenges `Fin t → Fin s`),
with `s` public keys from `mkCanonGenerable base`. -/
abbrev mkCanonSignature (base : ProbComp X) (M : Type) (t : ℕ) :=
  FiatShamir.inROM (SigmaProtocol.parallel (mkCanonSigma G X cf s) t)
    (mkCanonGenerable G X cf s base) M

/-- Honest multi-key canonical-form signatures verify. -/
theorem mkCanonSignature_perfectlyComplete (base : ProbComp X) (M : Type) (t : ℕ) :
    SignatureAlg.PerfectlyComplete (mkCanonSignature G X cf s base M t)
      (FiatShamir.runtime (Commit := Fin t → X) (Chal := Fin t → Fin s) M) := by
  have hc := parallel_perfectlyComplete (mkCanonSigma_perfectlyComplete G X cf s) t
  rw [parallel_sigmaRelabel] at hc
  exact FiatShamir.perfectlyCorrect_of_perfectlyCompleteOn _ _ M
    (perfectlyCompleteOn_mono (perfectlyCompleteOn_of_sigmaRelabel hc)
      fun _ _ h => mkCanonHonest_of_supportRel G X cf s base h)

/-- **EUF-CMA bound for the multi-key canonical-form signature.** As
`mkSignature_euf_cma_bound`, with `k` bounding, for every `x`, the number of
`g` that keep `g • x` in the `H`-orbit of `x`. The right-hand side solves the
multi-target problem modulo `H`: find `i ≠ j` and an element carrying `x_i`
into the `H`-orbit of `x_j`. -/
theorem mkCanonSignature_euf_cma_bound [Fintype G] (k : ℕ)
    (hk : ∀ x : X, Nat.card {g : G // g • x ∈ MulAction.orbit H x} ≤ k)
    (base : ProbComp X) (M : Type) [DecidableEq M] (t : ℕ)
    (adv : SignatureAlg.UnforgeableAdversary (mkCanonSignature G X cf s base M t))
    (qS qH : ℕ)
    (hQ : ∀ pk, FiatShamir.signHashQueryBound (M := M) (Commit := Fin t → X)
      (Chal := Fin t → Fin s) (S' := (Fin t → X) × (Fin t → G)) (oa := adv.main pk) qS qH) :
    let eps :=
      SignatureAlg.unforgeableAdvantage
          (FiatShamir.runtime (Commit := Fin t → X) (Chal := Fin t → Fin s) M) adv -
        (qS : ℝ≥0∞) * (qS + qH) * ((k : ℝ≥0∞) / Fintype.card G) ^ t
    eps * (eps / (qH + 1 : ℝ≥0∞) - ((s : ℝ≥0∞) ^ t)⁻¹) ≤
      Pr{let b ← hardRelationExperiment (mkCanonGenerable G X cf s base)
          (FiatShamir.cmaReduction (SigmaProtocol.parallel (mkCanonSigma G X cf s) t)
            (mkCanonGenerable G X cf s base) M
            (restrictTranscript (parallelSpecialSim (mkCanonSpecialSim G X cf s) t) id)
            adv qH)}[b = true] := by
  have hzk := ChallengeVerifyProtocol.SpecialHVZK.restrictChallenges
    (parallel_specialHVZK (mkCanonSigma_specialHVZK G X cf s) t)
    (id : (Fin t → Fin s) → _)
  rw [parallel_sigmaRelabel, sigmaRelabel_restrictChallenges] at hzk
  have hred := FiatShamir.euf_cma_bound_of_hvzkOn
    (SigmaProtocol.parallel (mkCanonSigma G X cf s) t) (mkCanonGenerable G X cf s base) M
    (SigmaProtocol.SpeciallySound.parallel (mkCanonSigma_speciallySound G X cf s) t)
    (restrictTranscript (parallelSpecialSim (mkCanonSpecialSim G X cf s) t) id)
    (ζ_zk := 0)
    (hvzkOn_mono (hvzkOn_of_sigmaRelabel hzk)
      fun _ _ h => mkCanonHonest_of_supportRel G X cf s base h)
    (β := ((k : ℝ≥0∞) / Fintype.card G) ^ t)
    (ChallengeVerifyProtocol.simCommitPredictability_restrictChallenges
      (σ := (SigmaProtocol.parallel (mkCanonSigma G X cf s) t).toChallengeVerifyProtocol)
      (parallel_specialSimCommitPredictability
        (mkCanonSpecialSim_specialPredictability G X cf s k hk) t) id)
    adv qS qH hQ
  simpa only [mul_zero, zero_add, challengeSpaceInv_fin_fin] using hred

end indices

variable (n : ℕ) [NeZero n]

/-- The LESS-shaped signature: `n + 1` public keys given as canonical forms,
`t` parallel rounds of `mkCanonSigma`, and challenges in
`SparseChallenge t w n` (a weight-`w` set of rounds, each opened against a
nonzero key). -/
abbrev mkCanonSignatureSparse (base : ProbComp X) (M : Type) (t w : ℕ) [Fact (w ≤ t)] :=
  FiatShamir.inROM
    ((SigmaProtocol.parallel (mkCanonSigma G X cf (n + 1)) t).restrictChallenges
      (SparseChallenge.toDigits (t := t) (w := w) (n := n)))
    (mkCanonGenerable G X cf (n + 1) base) M

/-- Honest LESS-shaped signatures verify. -/
theorem mkCanonSignatureSparse_perfectlyComplete (base : ProbComp X) (M : Type) (t w : ℕ)
    [Fact (w ≤ t)] :
    SignatureAlg.PerfectlyComplete (mkCanonSignatureSparse G X cf n base M t w)
      (FiatShamir.runtime (Commit := Fin t → X) (Chal := SparseChallenge t w n) M) := by
  have hc := (parallel_perfectlyComplete (mkCanonSigma_perfectlyComplete G X cf (n + 1))
    t).restrictChallenges (SparseChallenge.toDigits (t := t) (w := w) (n := n))
  rw [parallel_sigmaRelabel] at hc
  have hc' : ((SigmaProtocol.parallel (mkCanonSigma G X cf (n + 1)) t).restrictChallenges
      (SparseChallenge.toDigits (t := t) (w := w) (n := n))).PerfectlyCompleteOn
        (mkCanonHonest G X cf (n + 1)) := fun x w hxw ω => hc x w hxw ω
  exact FiatShamir.perfectlyCorrect_of_perfectlyCompleteOn _ _ M
    (perfectlyCompleteOn_mono hc' fun _ _ h => mkCanonHonest_of_supportRel G X cf (n + 1) base h)

/-- **EUF-CMA bound for the LESS-shaped signature** (`n + 1` canonical keys,
weight-`w` challenges over `t` rounds, canonical commitments). With
`ε' := ε - qS · (qS + qH) · (k / |G|) ^ t`,

  `ε' · (ε' / (qH + 1) - 1 / (C(t, w) · n ^ w)) ≤ Pr[the reduction solves
  the multi-target problem modulo H for the n + 1 keys]`. -/
theorem mkCanonSignatureSparse_euf_cma_bound [Fintype G] (k : ℕ)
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
      Pr{let b ← hardRelationExperiment (mkCanonGenerable G X cf (n + 1) base)
          (FiatShamir.cmaReduction
            ((SigmaProtocol.parallel (mkCanonSigma G X cf (n + 1)) t).restrictChallenges
              (SparseChallenge.toDigits (t := t) (w := w) (n := n)))
            (mkCanonGenerable G X cf (n + 1) base) M
            (restrictTranscript (parallelSpecialSim (mkCanonSpecialSim G X cf (n + 1)) t)
              (SparseChallenge.toDigits (t := t) (w := w) (n := n)))
            adv qH)}[b = true] := by
  have : Inhabited (SparseChallenge t w n) := Classical.inhabited_of_nonempty inferInstance
  have hzk := ChallengeVerifyProtocol.SpecialHVZK.restrictChallenges
    (parallel_specialHVZK (mkCanonSigma_specialHVZK G X cf (n + 1)) t)
    (SparseChallenge.toDigits (t := t) (w := w) (n := n))
  rw [parallel_sigmaRelabel, sigmaRelabel_restrictChallenges] at hzk
  have hred := FiatShamir.euf_cma_bound_of_hvzkOn
    ((SigmaProtocol.parallel (mkCanonSigma G X cf (n + 1)) t).restrictChallenges
      (SparseChallenge.toDigits (t := t) (w := w) (n := n)))
    (mkCanonGenerable G X cf (n + 1) base) M
    ((SigmaProtocol.SpeciallySound.parallel (mkCanonSigma_speciallySound G X cf (n + 1)) t
      ).restrictChallenges _ (SparseChallenge.toDigits_injective (t := t) (w := w) (n := n)))
    (restrictTranscript (parallelSpecialSim (mkCanonSpecialSim G X cf (n + 1)) t)
      (SparseChallenge.toDigits (t := t) (w := w) (n := n)))
    (ζ_zk := 0)
    (hvzkOn_mono (hvzkOn_of_sigmaRelabel hzk)
      fun _ _ h => mkCanonHonest_of_supportRel G X cf (n + 1) base h)
    (β := ((k : ℝ≥0∞) / Fintype.card G) ^ t)
    (ChallengeVerifyProtocol.simCommitPredictability_restrictChallenges
      (σ := (SigmaProtocol.parallel (mkCanonSigma G X cf (n + 1)) t).toChallengeVerifyProtocol)
      (parallel_specialSimCommitPredictability
        (mkCanonSpecialSim_specialPredictability G X cf (n + 1) k hk) t) _)
    adv qS qH hQ
  simpa only [mul_zero, zero_add, challengeSpaceInv_sparseChallenge] using hred

end canonicalMultiKey

end Assay
