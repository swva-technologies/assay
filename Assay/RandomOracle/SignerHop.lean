/-
  Assay - machine-checked cryptographic reference specifications
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/hatter6822/Orbcrypt/blob/main/LICENSE
-/

module
public import Assay.RandomOracle.ChosenMessage
public import VCVio.ProgramLogic.Relational.SimulateQ.StateDependent

/-!
# Swapping the signer of the chosen-message game

Two signers whose runs from a cache `c` are within `ζ + R c · β` in total variation give
chosen-message experiments within `qS · ζ + (qS · qH + C(qS, 2) · g) · β`, against an adversary
making at most `qS` signing and `qH` hash queries. Here `R` measures the cache: it is `0` on the
empty cache, grows by at most one when an entry is written, and by at most `g` in a signing. The
number of entries, or of entries of some kind, is such a measure. This is VCVio's state-dependent query-slack argument
(`OracleComp.ProgramLogic.Relational.expectedQuerySlack_expected_resource_le`) on
`Assay.RandomOracle.cmaImpl`.

## Main statements

* `Assay.RandomOracle.cmaExperiment_le_of_signer_close` — the bound on the experiments.
-/

@[expose] public section

open OracleComp OracleSpec MeasureTheory ENNReal
open OracleComp.ProgramLogic OracleComp.ProgramLogic.Relational

namespace Assay.RandomOracle

variable {ι : Type} [DecidableEq ι] {hs : OracleSpec ι} [∀ t, SampleableType (hs.Range t)]
  {M PK SK S : Type}

variable (hs M S) in
/-- A signing query of the chosen-message game. -/
def cmaSignQuery : ((unifSpec + hs) + (M →ₒ S)).Domain → Bool
  | .inr _ => true
  | .inl _ => false

variable (hs M S) in
/-- A hash query of the chosen-message game. -/
def cmaHashQuery : ((unifSpec + hs) + (M →ₒ S)).Domain → Bool
  | .inl (.inr _) => true
  | _ => false

/-- `cmaImpl` with a flag carried along unchanged, the shape of VCVio's slack argument. -/
def flagCmaImpl (signer : M → hs.QueryCache → ProbComp (S × hs.QueryCache)) :
    QueryImpl ((unifSpec + hs) + (M →ₒ S)) (StateT (CmaState hs M S × Bool) ProbComp) :=
  ⟨fun t => StateT.mk fun s => (fun z => (z.1, (z.2, s.2))) <$> ((cmaImpl signer) t).run s.1⟩

/-- Forgetting the flag, the flagged run is the chosen-message run. -/
theorem map_run_simulateQ_flagCmaImpl (signer : M → hs.QueryCache → ProbComp (S × hs.QueryCache))
    {α : Type} (oa : OracleComp ((unifSpec + hs) + (M →ₒ S)) α) (s : CmaState hs M S)
    (b : Bool) :
    Prod.map id Prod.fst <$> (simulateQ (flagCmaImpl signer) oa).run (s, b) =
      (simulateQ (cmaImpl signer) oa).run s :=
  OracleComp.map_run_simulateQ_eq_of_query_map_eq _ _ Prod.fst
    (fun t s => by simp [flagCmaImpl, Functor.map_map]) oa (s, b)

/-- A signing query is the only query a flagged step answers with the signer; every step keeps
the flag. -/
theorem flag_eq_of_mem_support_flagCmaImpl
    (signer : M → hs.QueryCache → ProbComp (S × hs.QueryCache))
    (t : ((unifSpec + hs) + (M →ₒ S)).Domain) (p : CmaState hs M S × Bool)
    (z) (hz : z ∈ support (((flagCmaImpl signer) t).run p)) : z.2.2 = p.2 := by
  simp only [flagCmaImpl, StateT.run_mk, support_map] at hz
  obtain ⟨_, -, rfl⟩ := hz
  rfl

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
      qS * ζ + (qS * qH + qS.choose 2 * g) * β := by
  let : MeasurableSpace (α × CmaState hs M S) := ⊤
  let : MeasurableSpace (α × CmaState hs M S × Bool) := ⊤
  set impl₁ := flagCmaImpl (hs := hs) signer₁
  set impl₂ := flagCmaImpl (hs := hs) signer₂
  let R' : CmaState hs M S → ℝ≥0∞ := fun s => R s.1
  have h_charged_tv : ∀ (t : ((unifSpec + hs) + (M →ₒ S)).Domain),
      cmaSignQuery hs M S t = true → ∀ s : CmaState hs M S,
      letI : MeasurableSpace (((unifSpec + hs) + (M →ₒ S)).Range t × CmaState hs M S × Bool) :=
        ⊤
      measureETVDist ((impl₁ t).run (s, false)) ((impl₂ t).run (s, false)) ≤ ζ + R' s * β := by
    rintro (t | msg) hmsg s
    · simp [cmaSignQuery] at hmsg
    · let : MeasurableSpace (((unifSpec + hs) + (M →ₒ S)).Range (.inr msg) ×
          CmaState hs M S × Bool) := ⊤
      let : MeasurableSpace (S × hs.QueryCache) := ⊤
      simp only [impl₁, impl₂, flagCmaImpl, cmaImpl, cmaSignImpl, QueryImpl.add_apply_inr,
        StateT.run_mk, Functor.map_map]
      exact (measureETVDist_map_le _ _ _ Measurable.of_discrete).trans (hclose msg s.1)
  have h_uncharged : ∀ (t : ((unifSpec + hs) + (M →ₒ S)).Domain),
      ¬ cmaSignQuery hs M S t = true → ∀ s : CmaState hs M S,
      (impl₁ t).run (s, false) = (impl₂ t).run (s, false) := by
    rintro (t | msg) ht s
    · rfl
    · simp [cmaSignQuery] at ht
  have h_mono : ∀ (t : ((unifSpec + hs) + (M →ₒ S)).Domain)
      (p : CmaState hs M S × Bool), p.2 = true →
      ∀ z ∈ support ((impl₁ t).run p), z.2.2 = true := fun t p hp z hz =>
    (flag_eq_of_mem_support_flagCmaImpl _ t p z hz).trans hp
  have h_charged : ∀ (t : ((unifSpec + hs) + (M →ₒ S)).Domain)
      (p : CmaState hs M S × Bool), p.2 = false → cmaSignQuery hs M S t = true →
      (wp ((impl₁ t).run p) fun z => R' z.2.1) ≤ R' p.1 + g := by
    rintro (t | msg) ⟨⟨c, l⟩, b⟩ - hmsg
    · simp [cmaSignQuery] at hmsg
    · refine wp_le_const_of_support _ fun z hz => ?_
      simp only [impl₁, flagCmaImpl, cmaImpl, cmaSignImpl, QueryImpl.add_apply_inr,
        StateT.run_mk, support_map] at hz
      obtain ⟨_, ⟨w, hw, rfl⟩, rfl⟩ := hz
      exact hgrow msg c w hw
  have h_growth : ∀ (t : ((unifSpec + hs) + (M →ₒ S)).Domain)
      (p : CmaState hs M S × Bool), p.2 = false →
      ¬ cmaSignQuery hs M S t = true → cmaHashQuery hs M S t = true →
      ∀ z ∈ support ((impl₁ t).run p), R' z.2.1 ≤ R' p.1 + 1 := by
    rintro ((n | q) | msg) ⟨⟨c, l⟩, b⟩ - hnc hg z hz
    · simp [cmaHashQuery] at hg
    · simp only [impl₁, flagCmaImpl, cmaImpl, cmaOracleImpl, QueryImpl.add_apply_inl,
        StateT.run_mk, support_map, OracleSpec.romImpl_apply_inr, randomOracle.run_eq] at hz
      obtain ⟨_, ⟨y, hy, rfl⟩, rfl⟩ := hz
      simp only [R']
      rcases hq : c q with _ | v
      · rw [hq] at hy
        simp only [support_bind, support_pure, Set.mem_iUnion, Set.mem_singleton_iff] at hy
        obtain ⟨u, -, rfl⟩ := hy
        exact hRgrow c q u
      · rw [hq] at hy
        rw [(by simpa using hy : y = (v, c))]
        exact le_self_add
    · simp [cmaSignQuery] at hnc
  have h_free : ∀ (t : ((unifSpec + hs) + (M →ₒ S)).Domain)
      (p : CmaState hs M S × Bool), p.2 = false →
      ¬ cmaSignQuery hs M S t = true → ¬ cmaHashQuery hs M S t = true →
      ∀ z ∈ support ((impl₁ t).run p), R' z.2.1 ≤ R' p.1 := by
    rintro ((n | q) | msg) ⟨⟨c, l⟩, b⟩ - hnc hng z hz
    · simp only [impl₁, flagCmaImpl, cmaImpl, cmaOracleImpl, QueryImpl.add_apply_inl,
        StateT.run_mk, support_map, OracleSpec.romImpl, unifFwdImpl,
        QueryImpl.liftTarget_apply_run] at hz
      obtain ⟨_, ⟨_, ⟨_, -, rfl⟩, rfl⟩, rfl⟩ := hz
      exact le_rfl
    · simp [cmaHashQuery] at hng
    · simp [cmaSignQuery] at hnc
  have h_bridge := measureETVDist_simulateQ_run_le_expectedQuerySlack_add_prEvent_bad
    impl₁ impl₂ (fun t => cmaSignQuery hs M S t = true) (fun s => ζ + R' s * β)
    h_charged_tv h_uncharged h_mono oa hS ((∅, []), false)
  have h_bad : Pr{let z ← (simulateQ impl₁ oa).run ((∅, []), false)}[z.2.2 = true] = 0 := by
    refine prEvent_eq_zero_of_forall_mem_support _ _ fun z hz hbad => ?_
    have hinv := OracleComp.simulateQ_run_preserves_inv_of_query impl₁
      (fun s : CmaState hs M S × Bool => s.2 = false)
      (fun t s hs y hy => (flag_eq_of_mem_support_flagCmaImpl _ t s y hy).trans hs) oa
      ((∅, []), false) rfl z hz
    simp [hinv] at hbad
  have h_slack := expectedQuerySlack_expected_resource_le impl₁ (fun t => cmaSignQuery hs M S t = true)
    (fun t => cmaHashQuery hs M S t = true) R' ζ β g h_charged h_growth h_free oa hS hH
    ((∅, []) : CmaState hs M S)
  have hR0' : R' ((∅, []) : CmaState hs M S) = 0 := hR0
  rw [← map_run_simulateQ_flagCmaImpl signer₁ oa _ false,
    ← map_run_simulateQ_flagCmaImpl signer₂ oa _ false]
  refine (measureETVDist_map_le _ _ _ Measurable.of_discrete).trans (h_bridge.trans ?_)
  rw [h_bad, add_zero]
  refine h_slack.trans_eq ?_
  rw [hR0', mul_zero, zero_add]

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
      qS * ζ + (qS * qH + qS.choose 2 * g) * β := by
  set slack : ℝ≥0∞ := qS * ζ + (qS * qH + qS.choose 2 * g) * β
  refine (measureETVDist_bind_left_le_tsum keygen _ _).trans ?_
  calc _ ≤ ∑' x : PK × SK, Pr{let y ← keygen}[y = x] * slack := by
        refine tsum_le_tsum fun ⟨pk, sk⟩ => ?_
        by_cases hx : (pk, sk) ∈ support keygen
        · gcongr
          let : MeasurableSpace ((M × S) × CmaState hs M S) := ⊤
          exact (OracleComp.measureETVDist_bind_right_le _ _ _).trans
            (measureETVDist_run_cmaImpl_le _ _ R hR0 hRgrow (hclose pk sk hx) (hgrow pk sk hx) (main pk)
              (hS pk) (hH pk))
        · rw [prEvent_eq_zero_of_not_mem_support _ hx]
          simp
    _ = slack := by rw [ENNReal.tsum_mul_right, tsum_prEvent_eq_one, one_mul]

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
          (qS * ζ + (qS * qH + qS.choose 2 * g) * β) := by
  have h_tv := measureETVDist_cmaExperiment_le keygen verify signer₁ signer₂ R hR0 hRgrow hclose hgrow main
    hS hH
  have key : ∀ e₁ e₂ : ProbComp Bool, measureETVDist e₁ e₂ ≤
      qS * ζ + (qS * qH + qS.choose 2 * g) * β →
      𝒟[e₁] {true} ≤ 𝒟[e₂] {true} + (qS * ζ + (qS * qH + qS.choose 2 * g) * β) := by
    intro e₁ e₂ h
    have h' := prEvent_le_prEvent_add_measureETVDist e₁ e₂ (· = true) Measurable.of_discrete
    rw [prEvent_eq_evalDist _ _ Measurable.of_discrete,
      prEvent_eq_evalDist _ _ Measurable.of_discrete] at h'
    simp only [Set.ofPred_eq_eq_singleton] at h'
    exact h'.trans (add_le_add le_rfl h)
  exact ⟨key _ _ ((measureETVDist_comm _ _).trans_le h_tv), key _ _ h_tv⟩

end Assay.RandomOracle
