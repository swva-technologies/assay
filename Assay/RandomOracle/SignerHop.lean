/-
  Assay - machine-checked cryptographic reference specifications
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/hatter6822/Orbcrypt/blob/main/LICENSE
-/

module

public import Assay.RandomOracle.ChosenMessage

/-!
# Swapping the signer of the chosen-message game

Two signers whose runs from a cache `c` are within `ζ + R c · β` in total variation give
chosen-message experiments within `qS · ζ + (qS · qH + C(qS, 2) · g) · β`, against an adversary
making at most `qS` signing and `qH` hash queries. Here `R` measures the cache: it is `0` on the
empty cache, grows by at most one when an entry is written, and by at most `g` in a signing. The
number of entries, or of entries of some kind, is such a measure. This is the signer swap of a game
on a stateful handler (`Assay.RandomOracle.measureETVDist_cmaExperimentOn_le`) for the handler
`hs.romImpl`: a fresh hash query writes one entry, a cached one and a uniform draw none.

## Main statements

* `Assay.RandomOracle.cmaExperiment_le_of_signer_close` — the bound on the experiments.
-/

@[expose] public section

open OracleComp OracleSpec MeasureTheory ENNReal
open OracleComp.ProgramLogic OracleComp.ProgramLogic.Relational

namespace Assay.RandomOracle

variable {ι : Type} [DecidableEq ι] {hs : OracleSpec ι} [∀ t, SampleableType (hs.Range t)]
  {M PK SK S : Type}

/-- A hash query of the random oracle grows a measure of the cache by at most one when writing an
entry does. -/
theorem le_add_one_of_mem_support_romImpl_inr (R : hs.QueryCache → ℝ≥0∞)
    (hRgrow : ∀ c t u, R (c.cacheQuery t u) ≤ R c + 1) (t : ι) (c : hs.QueryCache)
    (z) (hz : z ∈ support ((hs.romImpl (.inr t)).run c)) : R z.2 ≤ R c + 1 := by
  simp only [OracleSpec.romImpl_apply_inr, randomOracle.run_eq] at hz
  rcases hq : c t with _ | v
  · rw [hq] at hz
    simp only [support_bind, support_pure, Set.mem_iUnion, Set.mem_singleton_iff] at hz
    obtain ⟨u, -, rfl⟩ := hz
    exact hRgrow c t u
  · rw [hq] at hz
    rw [(by simpa using hz : z = (v, c))]
    exact le_self_add

/-- A uniform draw of the random-oracle handler keeps the cache. -/
theorem le_of_mem_support_romImpl_inl (R : hs.QueryCache → ℝ≥0∞) (n : unifSpec.Domain)
    (c : hs.QueryCache) (z) (hz : z ∈ support ((hs.romImpl (.inl n)).run c)) : R z.2 ≤ R c := by
  simp only [OracleSpec.romImpl, unifFwdImpl, QueryImpl.add_apply_inl,
    QueryImpl.liftTarget_apply_run, support_map] at hz
  obtain ⟨_, -, rfl⟩ := hz
  exact le_rfl

/-- **Swapping the signer, on runs.** Against an adversary making at most `qS` signing and `qH`
hash queries, the runs of the chosen-message game with `signer₁` and `signer₂` are within
`qS · ζ + (qS · qH + C(qS, 2) · g) · β`, when the signers' runs from any cache `c` are within
`ζ + R c · β` and `signer₁` grows the measure `R` of the cache by at most `g`. -/
theorem measureETVDist_run_cmaImpl_le
    (signer₁ signer₂ : M → hs.QueryCache → ProbComp (S × hs.QueryCache)) {ζ β g : ℝ≥0∞}
    (R : hs.QueryCache → ℝ≥0∞) (hR0 : R ∅ = 0)
    (hRgrow : ∀ c t u, R (c.cacheQuery t u) ≤ R c + 1)
    (hclose : ∀ msg c, letI : MeasurableSpace (S × hs.QueryCache) := ⊤;
      measureETVDist (signer₁ msg c) (signer₂ msg c) ≤ ζ + R c * β)
    (hgrow : ∀ msg c, ∀ z ∈ support (signer₁ msg c), R z.2 ≤ R c + g)
    {α : Type} (oa : OracleComp ((unifSpec + hs) + (M →ₒ S)) α) {qS qH : ℕ}
    (hS : oa.IsQueryBoundP (fun t => cmaSignQuery hs M S t = true) qS)
    (hH : oa.IsQueryBoundP (fun t => cmaHashQuery hs M S t = true) qH) :
    letI : MeasurableSpace (α × CmaState hs M S) := ⊤;
    measureETVDist ((simulateQ (cmaImpl signer₁) oa).run (∅, []))
      ((simulateQ (cmaImpl signer₂) oa).run (∅, [])) ≤
      qS * ζ + (qS * qH + qS.choose 2 * g) * β :=
  measureETVDist_run_cmaImplOn_le hs.romImpl ∅ signer₁ signer₂ R hR0
    (le_add_one_of_mem_support_romImpl_inr R hRgrow) (le_of_mem_support_romImpl_inl R) hclose
    hgrow oa hS hH

/-- **Swapping the signer.** Against an adversary making at most `qS` signing and `qH` hash
queries, the chosen-message experiments with `signer₁` and `signer₂` are within
`qS · ζ + (qS · qH + C(qS, 2) · g) · β` in total variation, when on every generated key the
signers' runs from any cache `c` are within `ζ + R c · β` and `signer₁` grows `R` by at most `g`.
-/
theorem measureETVDist_cmaExperiment_le (keygen : ProbComp (PK × SK))
    (verify : PK → M → S → OracleComp (unifSpec + hs) Bool)
    (signer₁ signer₂ : PK → SK → M → hs.QueryCache → ProbComp (S × hs.QueryCache))
    {ζ β g : ℝ≥0∞} (R : hs.QueryCache → ℝ≥0∞) (hR0 : R ∅ = 0)
    (hRgrow : ∀ c t u, R (c.cacheQuery t u) ≤ R c + 1)
    (hclose : ∀ pk sk, (pk, sk) ∈ support keygen → ∀ msg c,
      letI : MeasurableSpace (S × hs.QueryCache) := ⊤;
      measureETVDist (signer₁ pk sk msg c) (signer₂ pk sk msg c) ≤ ζ + R c * β)
    (hgrow : ∀ pk sk, (pk, sk) ∈ support keygen → ∀ msg c,
      ∀ z ∈ support (signer₁ pk sk msg c), R z.2 ≤ R c + g)
    (main : PK → OracleComp ((unifSpec + hs) + (M →ₒ S)) (M × S)) {qS qH : ℕ}
    (hS : ∀ pk, (main pk).IsQueryBoundP (fun t => cmaSignQuery hs M S t = true) qS)
    (hH : ∀ pk, (main pk).IsQueryBoundP (fun t => cmaHashQuery hs M S t = true) qH) :
    measureETVDist (cmaExperiment keygen verify signer₁ main)
      (cmaExperiment keygen verify signer₂ main) ≤
      qS * ζ + (qS * qH + qS.choose 2 * g) * β :=
  measureETVDist_cmaExperimentOn_le hs.romImpl ∅ keygen verify signer₁ signer₂ R hR0
    (le_add_one_of_mem_support_romImpl_inr R hRgrow) (le_of_mem_support_romImpl_inl R) hclose
    hgrow main hS hH

/-- **Swapping the signer**, on the winning probability: the hypotheses of
`measureETVDist_cmaExperiment_le` bound the success with `signer₂` by the success with
`signer₁` plus `qS · ζ + (qS · qH + C(qS, 2) · g) · β`, and conversely. -/
theorem cmaExperiment_le_of_signer_close (keygen : ProbComp (PK × SK))
    (verify : PK → M → S → OracleComp (unifSpec + hs) Bool)
    (signer₁ signer₂ : PK → SK → M → hs.QueryCache → ProbComp (S × hs.QueryCache))
    {ζ β g : ℝ≥0∞} (R : hs.QueryCache → ℝ≥0∞) (hR0 : R ∅ = 0)
    (hRgrow : ∀ c t u, R (c.cacheQuery t u) ≤ R c + 1)
    (hclose : ∀ pk sk, (pk, sk) ∈ support keygen → ∀ msg c,
      letI : MeasurableSpace (S × hs.QueryCache) := ⊤;
      measureETVDist (signer₁ pk sk msg c) (signer₂ pk sk msg c) ≤ ζ + R c * β)
    (hgrow : ∀ pk sk, (pk, sk) ∈ support keygen → ∀ msg c,
      ∀ z ∈ support (signer₁ pk sk msg c), R z.2 ≤ R c + g)
    (main : PK → OracleComp ((unifSpec + hs) + (M →ₒ S)) (M × S)) {qS qH : ℕ}
    (hS : ∀ pk, (main pk).IsQueryBoundP (fun t => cmaSignQuery hs M S t = true) qS)
    (hH : ∀ pk, (main pk).IsQueryBoundP (fun t => cmaHashQuery hs M S t = true) qH) :
    𝒟[cmaExperiment keygen verify signer₂ main] {true} ≤
        𝒟[cmaExperiment keygen verify signer₁ main] {true} +
          (qS * ζ + (qS * qH + qS.choose 2 * g) * β) ∧
      𝒟[cmaExperiment keygen verify signer₁ main] {true} ≤
        𝒟[cmaExperiment keygen verify signer₂ main] {true} +
          (qS * ζ + (qS * qH + qS.choose 2 * g) * β) :=
  cmaExperimentOn_le_of_signer_close hs.romImpl ∅ keygen verify signer₁ signer₂ R hR0
    (le_add_one_of_mem_support_romImpl_inr R hRgrow) (le_of_mem_support_romImpl_inl R) hclose
    hgrow main hS hH

end Assay.RandomOracle
