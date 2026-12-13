/-
  Assay - machine-checked cryptographic reference specifications
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/hatter6822/Orbcrypt/blob/main/LICENSE
-/

module
public import VCVio.CryptoFoundations.SigmaProtocol.SpecialHVZK

/-!
# Parallel repetition of Σ-protocols, stated on the Σ-protocol

VCVio (`VCVio.CryptoFoundations.SigmaProtocol.Parallel` and `.SpecialHVZK`)
proves that `t`-fold parallel repetition preserves perfect completeness,
perfect HVZK, special HVZK and the predictability bounds, for the interaction
`ChallengeVerifyProtocol.parallel`. The Fiat–Shamir theorems take the
Σ-protocol `SigmaProtocol.parallel σ t`, whose interaction is that one only up
to `SigmaProtocol.toChallengeVerifyProtocol_parallel` (an induction on `t`).
This file restates the five results for `SigmaProtocol.parallel σ t`.
-/

@[expose] public section

open OracleSpec OracleComp
open ChallengeVerifyProtocol (parallelTranscript parallelSpecialSim)
open scoped ENNReal

namespace Assay

variable {Stmt Wit C P Ch R : Type} {rel : Stmt → Wit → Bool} [Inhabited Wit] [DecidableEq Ch]
  {σ : SigmaProtocol ProbComp Stmt Wit C P Ch R rel}

/-- `t` copies of a perfectly complete Σ-protocol are perfectly complete. -/
theorem parallel_perfectlyComplete (h : σ.PerfectlyComplete) (t : ℕ) :
    (σ.parallel t).PerfectlyComplete := by
  rw [SigmaProtocol.toChallengeVerifyProtocol_parallel]
  exact h.parallel t

/-- `t` copies of a perfectly HVZK Σ-protocol are perfectly HVZK, with `t` runs of
the simulator. -/
theorem parallel_perfectHVZK [SampleableType Ch] {S : Stmt → ProbComp (C × Ch × R)}
    (h : σ.PerfectHVZK S) (t : ℕ) :
    (σ.parallel t).PerfectHVZK (parallelTranscript S t) := by
  rw [SigmaProtocol.toChallengeVerifyProtocol_parallel]
  exact h.parallel t

/-- `t` copies of a Σ-protocol with commitment predictability `β` have
predictability `β ^ t`. -/
theorem parallel_simCommitPredictability {S : Stmt → ProbComp (C × Ch × R)} {β : ℝ≥0∞}
    (h : σ.simCommitPredictability S β) (t : ℕ) :
    (σ.parallel t).simCommitPredictability
      (parallelTranscript S t) (β ^ t) := by
  rw [SigmaProtocol.toChallengeVerifyProtocol_parallel]
  exact ChallengeVerifyProtocol.simCommitPredictability_parallel h t

/-- `t` copies of a Σ-protocol with special HVZK have special HVZK. -/
theorem parallel_specialHVZK {S : Stmt → Ch → ProbComp (C × R)}
    (h : σ.SpecialHVZK S) (t : ℕ) :
    (σ.parallel t).SpecialHVZK (parallelSpecialSim S t) := by
  rw [SigmaProtocol.toChallengeVerifyProtocol_parallel]
  exact h.parallel t

/-- `t` copies of a special simulator with predictability `β` have
predictability `β ^ t`. -/
theorem parallel_specialSimCommitPredictability {S : Stmt → Ch → ProbComp (C × R)}
    {β : ℝ≥0∞} (h : σ.specialSimCommitPredictability S β) (t : ℕ) :
    (σ.parallel t).specialSimCommitPredictability
      (parallelSpecialSim S t) (β ^ t) := by
  rw [SigmaProtocol.toChallengeVerifyProtocol_parallel]
  exact ChallengeVerifyProtocol.specialSimCommitPredictability_parallel h t

end Assay
