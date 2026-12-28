/-
  Assay - machine-checked cryptographic reference specifications
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/hatter6822/Orbcrypt/blob/main/LICENSE
-/

module

public import VCVio.CryptoFoundations.SignatureAlg
public import VCVio.ProgramLogic.Relational.SimulateQ.StateDependent

/-!
# The chosen-message game on a stateful oracle handler

The chosen-message game of `Assay.RandomOracle.cmaImpl` answers hash queries from a lazy random
oracle. Some schemes are proved against a handler with more state than one cache: SDitH's tree
cipher is an ideal cipher, whose table sits beside the hash caches. Here the oracles of the
game are any stateful handler `impl` for `unifSpec + hs` on a state `σ`: `cmaImplOn impl signer`
answers the oracle queries by `impl` and each signing query by `signer` from the handler's
state, logging the message and its signature, and `cmaExperimentOn` runs an adversary against it
from a start state and verifies its forgery against the final state.

The signer swap carries over unchanged. A measure `R` of the state that starts at `0`, grows by at
most one on a hash query and not at all on a uniform-sampling query, and by at most `g` in a
signing, turns signers within `ζ + R s · β` in total variation into experiments within
`qS · ζ + (qS · qH + C(qS, 2) · g) · β` (`measureETVDist_cmaExperimentOn_le`). The random-oracle
game is the instance `impl = hs.romImpl` (`Assay.RandomOracle.cmaImpl_eq_cmaImplOn`).

## Main definitions

* `Assay.RandomOracle.cmaImplOn` — the chosen-message game's oracles on a stateful handler.
* `Assay.RandomOracle.cmaExperimentOn` — the chosen-message experiment on that handler.
* `Assay.RandomOracle.realSignerOn` — a scheme's signing algorithm against that handler.

## Main statements

* `Assay.RandomOracle.measureETVDist_cmaExperimentOn_le` — swapping the signer.
* `Assay.RandomOracle.cmaExperimentOn_le_of_signer_close` — the same, on winning probabilities.
-/

@[expose] public section

open OracleComp OracleSpec MeasureTheory ENNReal
open OracleComp.ProgramLogic OracleComp.ProgramLogic.Relational

namespace Assay.RandomOracle

variable {ι : Type} {hs : OracleSpec ι} {σ M PK SK S : Type}

/-! ## The game -/

variable (σ M S) in
/-- The state of the chosen-message game on a handler with state `σ`: the handler's state and the
log of signing queries. -/
abbrev CmaStateOn : Type := σ × QueryLog (M →ₒ S)

variable (M S) in
/-- The oracle queries of the chosen-message game, answered by `impl` on the first component of
the state. -/
def cmaOracleImplOn (impl : QueryImpl (unifSpec + hs) (StateT σ ProbComp)) :
    QueryImpl (unifSpec + hs) (StateT (CmaStateOn σ M S) ProbComp) :=
  ⟨fun t => StateT.mk fun s => (fun z => (z.1, (z.2, s.2))) <$> (impl t).run s.1⟩

/-- Signing queries answered by a computation `signer` from the handler's state, and logged. -/
def cmaSignImplOn (signer : M → σ → ProbComp (S × σ)) :
    QueryImpl (M →ₒ S) (StateT (CmaStateOn σ M S) ProbComp) :=
  ⟨fun msg => StateT.mk fun s =>
    (fun z => (z.1, (z.2, s.2 ++ [⟨msg, z.1⟩]))) <$> signer msg s.1⟩

/-- The chosen-message game's oracles on the handler `impl`, signing by `signer`. -/
def cmaImplOn (impl : QueryImpl (unifSpec + hs) (StateT σ ProbComp))
    (signer : M → σ → ProbComp (S × σ)) :
    QueryImpl ((unifSpec + hs) + (M →ₒ S)) (StateT (CmaStateOn σ M S) ProbComp) :=
  cmaOracleImplOn M S impl + cmaSignImplOn signer

open scoped Classical in
/-- **The chosen-message experiment on a handler**: keys from `keygen`, the adversary `main`
against `impl` and the signer from the state `init`, then the verifier on its forgery against
the final state. It returns whether the forgery verifies on a message never signed. -/
noncomputable def cmaExperimentOn (impl : QueryImpl (unifSpec + hs) (StateT σ ProbComp))
    (init : σ) (keygen : ProbComp (PK × SK))
    (verify : PK → M → S → OracleComp (unifSpec + hs) Bool)
    (signer : PK → SK → M → σ → ProbComp (S × σ))
    (main : PK → OracleComp ((unifSpec + hs) + (M →ₒ S)) (M × S)) : ProbComp Bool := do
  let (pk, sk) ← keygen
  let z ← (simulateQ (cmaImplOn impl (signer pk sk)) (main pk)).run (init, [])
  let verified ← (simulateQ impl (verify pk z.1.1 z.1.2)).run' z.2.1
  return (!z.2.2.wasQueried z.1.1 && verified)

/-- A scheme's signing algorithm, run against the handler `impl` from a state. -/
def realSignerOn (impl : QueryImpl (unifSpec + hs) (StateT σ ProbComp))
    (sign : PK → SK → M → OracleComp (unifSpec + hs) S) (pk : PK) (sk : SK) (msg : M) (s : σ) :
    ProbComp (S × σ) :=
  (simulateQ impl (sign pk sk msg)).run s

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

/-! ## Swapping the signer -/

/-- `cmaImplOn` with a flag carried along unchanged, the shape of VCVio's slack argument. -/
def flagCmaImplOn (impl : QueryImpl (unifSpec + hs) (StateT σ ProbComp))
    (signer : M → σ → ProbComp (S × σ)) :
    QueryImpl ((unifSpec + hs) + (M →ₒ S)) (StateT (CmaStateOn σ M S × Bool) ProbComp) :=
  ⟨fun t => StateT.mk fun s =>
    (fun z => (z.1, (z.2, s.2))) <$> ((cmaImplOn impl signer) t).run s.1⟩

/-- Forgetting the flag, the flagged run is the chosen-message run. -/
theorem map_run_simulateQ_flagCmaImplOn (impl : QueryImpl (unifSpec + hs) (StateT σ ProbComp))
    (signer : M → σ → ProbComp (S × σ)) {α : Type}
    (oa : OracleComp ((unifSpec + hs) + (M →ₒ S)) α) (s : CmaStateOn σ M S) (b : Bool) :
    Prod.map id Prod.fst <$> (simulateQ (flagCmaImplOn impl signer) oa).run (s, b) =
      (simulateQ (cmaImplOn impl signer) oa).run s :=
  OracleComp.map_run_simulateQ_eq_of_query_map_eq _ _ Prod.fst
    (fun t s => by simp [flagCmaImplOn, Functor.map_map]) oa (s, b)

/-- Every flagged step keeps the flag. -/
theorem flag_eq_of_mem_support_flagCmaImplOn
    (impl : QueryImpl (unifSpec + hs) (StateT σ ProbComp)) (signer : M → σ → ProbComp (S × σ))
    (t : ((unifSpec + hs) + (M →ₒ S)).Domain) (p : CmaStateOn σ M S × Bool)
    (z) (hz : z ∈ support (((flagCmaImplOn impl signer) t).run p)) : z.2.2 = p.2 := by
  simp only [flagCmaImplOn, StateT.run_mk, support_map] at hz
  obtain ⟨_, -, rfl⟩ := hz
  rfl

/-- **Swapping the signer, on runs.** Against an adversary making at most `qS` signing and `qH`
hash queries, the runs of the chosen-message game on `impl` with `signer₁` and `signer₂` from
`init` are within `qS · ζ + (qS · qH + C(qS, 2) · g) · β`, when the signers' runs from any state
`s` are within `ζ + R s · β`, `signer₁` grows the measure `R` by at most `g`, a hash query by at
most one, and a uniform-sampling query not at all. -/
theorem measureETVDist_run_cmaImplOn_le (impl : QueryImpl (unifSpec + hs) (StateT σ ProbComp))
    (init : σ) (signer₁ signer₂ : M → σ → ProbComp (S × σ)) {ζ β g : ℝ≥0∞}
    (R : σ → ℝ≥0∞) (hR0 : R init = 0)
    (hRhash : ∀ t s, ∀ z ∈ support ((impl (.inr t)).run s), R z.2 ≤ R s + 1)
    (hRunif : ∀ n s, ∀ z ∈ support ((impl (.inl n)).run s), R z.2 ≤ R s)
    (hclose : ∀ msg s, letI : MeasurableSpace (S × σ) := ⊤;
      measureETVDist (signer₁ msg s) (signer₂ msg s) ≤ ζ + R s * β)
    (hgrow : ∀ msg s, ∀ z ∈ support (signer₁ msg s), R z.2 ≤ R s + g)
    {α : Type} (oa : OracleComp ((unifSpec + hs) + (M →ₒ S)) α) {qS qH : ℕ}
    (hS : oa.IsQueryBoundP (fun t => cmaSignQuery hs M S t = true) qS)
    (hH : oa.IsQueryBoundP (fun t => cmaHashQuery hs M S t = true) qH) :
    letI : MeasurableSpace (α × CmaStateOn σ M S) := ⊤;
    measureETVDist ((simulateQ (cmaImplOn impl signer₁) oa).run (init, []))
      ((simulateQ (cmaImplOn impl signer₂) oa).run (init, [])) ≤
      qS * ζ + (qS * qH + qS.choose 2 * g) * β := by
  let : MeasurableSpace (α × CmaStateOn σ M S) := ⊤
  let : MeasurableSpace (α × CmaStateOn σ M S × Bool) := ⊤
  set impl₁ := flagCmaImplOn impl signer₁
  set impl₂ := flagCmaImplOn impl signer₂
  let R' : CmaStateOn σ M S → ℝ≥0∞ := fun s => R s.1
  have h_charged_tv : ∀ (t : ((unifSpec + hs) + (M →ₒ S)).Domain),
      cmaSignQuery hs M S t = true → ∀ s : CmaStateOn σ M S,
      letI : MeasurableSpace (((unifSpec + hs) + (M →ₒ S)).Range t × CmaStateOn σ M S × Bool) :=
        ⊤
      measureETVDist ((impl₁ t).run (s, false)) ((impl₂ t).run (s, false)) ≤ ζ + R' s * β := by
    rintro (t | msg) hmsg s
    · simp [cmaSignQuery] at hmsg
    · let : MeasurableSpace (((unifSpec + hs) + (M →ₒ S)).Range (.inr msg) ×
          CmaStateOn σ M S × Bool) := ⊤
      let : MeasurableSpace (S × σ) := ⊤
      simp only [impl₁, impl₂, flagCmaImplOn, cmaImplOn, cmaSignImplOn, QueryImpl.add_apply_inr,
        StateT.run_mk, Functor.map_map]
      exact (measureETVDist_map_le _ _ _ Measurable.of_discrete).trans (hclose msg s.1)
  have h_uncharged : ∀ (t : ((unifSpec + hs) + (M →ₒ S)).Domain),
      ¬ cmaSignQuery hs M S t = true → ∀ s : CmaStateOn σ M S,
      (impl₁ t).run (s, false) = (impl₂ t).run (s, false) := by
    rintro (t | msg) ht s
    · rfl
    · simp [cmaSignQuery] at ht
  have h_mono : ∀ (t : ((unifSpec + hs) + (M →ₒ S)).Domain)
      (p : CmaStateOn σ M S × Bool), p.2 = true →
      ∀ z ∈ support ((impl₁ t).run p), z.2.2 = true := fun t p hp z hz =>
    (flag_eq_of_mem_support_flagCmaImplOn _ _ t p z hz).trans hp
  have h_charged : ∀ (t : ((unifSpec + hs) + (M →ₒ S)).Domain)
      (p : CmaStateOn σ M S × Bool), p.2 = false → cmaSignQuery hs M S t = true →
      (wp ((impl₁ t).run p) fun z => R' z.2.1) ≤ R' p.1 + g := by
    rintro (t | msg) ⟨⟨c, l⟩, b⟩ - hmsg
    · simp [cmaSignQuery] at hmsg
    · refine wp_le_const_of_support _ fun z hz => ?_
      simp only [impl₁, flagCmaImplOn, cmaImplOn, cmaSignImplOn, QueryImpl.add_apply_inr,
        StateT.run_mk, support_map] at hz
      obtain ⟨_, ⟨w, hw, rfl⟩, rfl⟩ := hz
      exact hgrow msg c w hw
  have h_growth : ∀ (t : ((unifSpec + hs) + (M →ₒ S)).Domain)
      (p : CmaStateOn σ M S × Bool), p.2 = false →
      ¬ cmaSignQuery hs M S t = true → cmaHashQuery hs M S t = true →
      ∀ z ∈ support ((impl₁ t).run p), R' z.2.1 ≤ R' p.1 + 1 := by
    rintro ((n | q) | msg) ⟨⟨c, l⟩, b⟩ - hnc hg z hz
    · simp [cmaHashQuery] at hg
    · simp only [impl₁, flagCmaImplOn, cmaImplOn, cmaOracleImplOn, QueryImpl.add_apply_inl,
        StateT.run_mk, support_map] at hz
      obtain ⟨_, ⟨y, hy, rfl⟩, rfl⟩ := hz
      exact hRhash q c y hy
    · simp [cmaSignQuery] at hnc
  have h_free : ∀ (t : ((unifSpec + hs) + (M →ₒ S)).Domain)
      (p : CmaStateOn σ M S × Bool), p.2 = false →
      ¬ cmaSignQuery hs M S t = true → ¬ cmaHashQuery hs M S t = true →
      ∀ z ∈ support ((impl₁ t).run p), R' z.2.1 ≤ R' p.1 := by
    rintro ((n | q) | msg) ⟨⟨c, l⟩, b⟩ - hnc hng z hz
    · simp only [impl₁, flagCmaImplOn, cmaImplOn, cmaOracleImplOn, QueryImpl.add_apply_inl,
        StateT.run_mk, support_map] at hz
      obtain ⟨_, ⟨y, hy, rfl⟩, rfl⟩ := hz
      exact hRunif n c y hy
    · simp [cmaHashQuery] at hng
    · simp [cmaSignQuery] at hnc
  have h_bridge := measureETVDist_simulateQ_run_le_expectedQuerySlack_add_prEvent_bad
    impl₁ impl₂ (fun t => cmaSignQuery hs M S t = true) (fun s => ζ + R' s * β)
    h_charged_tv h_uncharged h_mono oa hS ((init, []), false)
  have h_bad : Pr{let z ← (simulateQ impl₁ oa).run ((init, []), false)}[z.2.2 = true] = 0 := by
    refine prEvent_eq_zero_of_forall_mem_support _ _ fun z hz hbad => ?_
    have hinv := OracleComp.simulateQ_run_preserves_inv_of_query impl₁
      (fun s : CmaStateOn σ M S × Bool => s.2 = false)
      (fun t s hs y hy => (flag_eq_of_mem_support_flagCmaImplOn _ _ t s y hy).trans hs) oa
      ((init, []), false) rfl z hz
    simp [hinv] at hbad
  have h_slack := expectedQuerySlack_expected_resource_le impl₁
    (fun t => cmaSignQuery hs M S t = true) (fun t => cmaHashQuery hs M S t = true) R' ζ β g
    h_charged h_growth h_free oa hS hH ((init, []) : CmaStateOn σ M S)
  have hR0' : R' ((init, []) : CmaStateOn σ M S) = 0 := hR0
  rw [← map_run_simulateQ_flagCmaImplOn impl signer₁ oa _ false,
    ← map_run_simulateQ_flagCmaImplOn impl signer₂ oa _ false]
  refine (measureETVDist_map_le _ _ _ Measurable.of_discrete).trans (h_bridge.trans ?_)
  rw [h_bad, add_zero]
  refine h_slack.trans_eq ?_
  rw [hR0', mul_zero, zero_add]

/-- **Swapping the signer.** Against an adversary making at most `qS` signing and `qH` hash
queries, the chosen-message experiments on `impl` with `signer₁` and `signer₂` are within
`qS · ζ + (qS · qH + C(qS, 2) · g) · β` in total variation, under the hypotheses of
`measureETVDist_run_cmaImplOn_le` on every generated key. -/
theorem measureETVDist_cmaExperimentOn_le
    (impl : QueryImpl (unifSpec + hs) (StateT σ ProbComp)) (init : σ)
    (keygen : ProbComp (PK × SK)) (verify : PK → M → S → OracleComp (unifSpec + hs) Bool)
    (signer₁ signer₂ : PK → SK → M → σ → ProbComp (S × σ))
    {ζ β g : ℝ≥0∞} (R : σ → ℝ≥0∞) (hR0 : R init = 0)
    (hRhash : ∀ t s, ∀ z ∈ support ((impl (.inr t)).run s), R z.2 ≤ R s + 1)
    (hRunif : ∀ n s, ∀ z ∈ support ((impl (.inl n)).run s), R z.2 ≤ R s)
    (hclose : ∀ pk sk, (pk, sk) ∈ support keygen → ∀ msg s,
      letI : MeasurableSpace (S × σ) := ⊤;
      measureETVDist (signer₁ pk sk msg s) (signer₂ pk sk msg s) ≤ ζ + R s * β)
    (hgrow : ∀ pk sk, (pk, sk) ∈ support keygen → ∀ msg s,
      ∀ z ∈ support (signer₁ pk sk msg s), R z.2 ≤ R s + g)
    (main : PK → OracleComp ((unifSpec + hs) + (M →ₒ S)) (M × S)) {qS qH : ℕ}
    (hS : ∀ pk, (main pk).IsQueryBoundP (fun t => cmaSignQuery hs M S t = true) qS)
    (hH : ∀ pk, (main pk).IsQueryBoundP (fun t => cmaHashQuery hs M S t = true) qH) :
    measureETVDist (cmaExperimentOn impl init keygen verify signer₁ main)
      (cmaExperimentOn impl init keygen verify signer₂ main) ≤
      qS * ζ + (qS * qH + qS.choose 2 * g) * β := by
  set slack : ℝ≥0∞ := qS * ζ + (qS * qH + qS.choose 2 * g) * β
  refine (measureETVDist_bind_left_le_tsum keygen _ _).trans ?_
  calc _ ≤ ∑' x : PK × SK, Pr{let y ← keygen}[y = x] * slack := by
        refine tsum_le_tsum fun ⟨pk, sk⟩ => ?_
        by_cases hx : (pk, sk) ∈ support keygen
        · gcongr
          let : MeasurableSpace ((M × S) × CmaStateOn σ M S) := ⊤
          exact (OracleComp.measureETVDist_bind_right_le _ _ _).trans
            (measureETVDist_run_cmaImplOn_le impl init _ _ R hR0 hRhash hRunif
              (hclose pk sk hx) (hgrow pk sk hx) (main pk) (hS pk) (hH pk))
        · rw [prEvent_eq_zero_of_not_mem_support _ hx]
          simp
    _ = slack := by rw [ENNReal.tsum_mul_right, tsum_prEvent_eq_one, one_mul]

/-- **Swapping the signer**, on the winning probability: the hypotheses of
`measureETVDist_cmaExperimentOn_le` bound the success with `signer₂` by the success with
`signer₁` plus `qS · ζ + (qS · qH + C(qS, 2) · g) · β`, and conversely. -/
theorem cmaExperimentOn_le_of_signer_close
    (impl : QueryImpl (unifSpec + hs) (StateT σ ProbComp)) (init : σ)
    (keygen : ProbComp (PK × SK)) (verify : PK → M → S → OracleComp (unifSpec + hs) Bool)
    (signer₁ signer₂ : PK → SK → M → σ → ProbComp (S × σ))
    {ζ β g : ℝ≥0∞} (R : σ → ℝ≥0∞) (hR0 : R init = 0)
    (hRhash : ∀ t s, ∀ z ∈ support ((impl (.inr t)).run s), R z.2 ≤ R s + 1)
    (hRunif : ∀ n s, ∀ z ∈ support ((impl (.inl n)).run s), R z.2 ≤ R s)
    (hclose : ∀ pk sk, (pk, sk) ∈ support keygen → ∀ msg s,
      letI : MeasurableSpace (S × σ) := ⊤;
      measureETVDist (signer₁ pk sk msg s) (signer₂ pk sk msg s) ≤ ζ + R s * β)
    (hgrow : ∀ pk sk, (pk, sk) ∈ support keygen → ∀ msg s,
      ∀ z ∈ support (signer₁ pk sk msg s), R z.2 ≤ R s + g)
    (main : PK → OracleComp ((unifSpec + hs) + (M →ₒ S)) (M × S)) {qS qH : ℕ}
    (hS : ∀ pk, (main pk).IsQueryBoundP (fun t => cmaSignQuery hs M S t = true) qS)
    (hH : ∀ pk, (main pk).IsQueryBoundP (fun t => cmaHashQuery hs M S t = true) qH) :
    𝒟[cmaExperimentOn impl init keygen verify signer₂ main] {true} ≤
        𝒟[cmaExperimentOn impl init keygen verify signer₁ main] {true} +
          (qS * ζ + (qS * qH + qS.choose 2 * g) * β) ∧
      𝒟[cmaExperimentOn impl init keygen verify signer₁ main] {true} ≤
        𝒟[cmaExperimentOn impl init keygen verify signer₂ main] {true} +
          (qS * ζ + (qS * qH + qS.choose 2 * g) * β) := by
  have h_tv := measureETVDist_cmaExperimentOn_le impl init keygen verify signer₁ signer₂ R hR0
    hRhash hRunif hclose hgrow main hS hH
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
