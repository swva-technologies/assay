/-
  Assay - machine-checked cryptographic reference specifications
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/hatter6822/Orbcrypt/blob/main/LICENSE
-/

module
public import Assay.RandomOracle.TableOracle
public import Assay.RandomOracle.FreshDerivations
public import VCVio.ProgramLogic.Relational.SimulateQ.StateDependent
public import Assay.RandomOracle.CacheCollision

/-!
# A repeated derivation in the signer-swap game

A flag that a run raises with a state-dependent probability at each charged query is raised with
probability at most the expected accumulated slack of VCVio's state-dependent query argument
(`OracleComp.ProgramLogic.Relational.expectedQuerySlack`). In the signer-swap game of the
derivation world (`worldRun` against `idealRepeatImpl`), only signing raises the repeat flag:
the adversary's other queries and the judge go through `withDerivationsLift`, which derives
nothing. So a signer that repeats a derivation with probability at most `ζ + R · β`, for a
resource `R` of the game's cache and the derived table, gives the bound
`qS · ζ + (qS · R₀ + qS · qH + C(qS, 2) · g) · β`.

## Main statements

* `Assay.RandomOracle.prEvent_simulateQ_run_flag_le_expectedQuerySlack` — the flag's probability
  is at most the expected slack.
* `Assay.RandomOracle.simulateQ_worldJudgeImpl_keeps` — the judge keeps the derived table and the
  repeat flag.
* `Assay.RandomOracle.prEvent_worldRun_repeat_le` — the repeat flag in the signer-swap game.
* `Assay.RandomOracle.mem_support_idealRepeatImpl_derive` — a derivation raises the flag exactly
  at a drawn input.
* `Assay.RandomOracle.prEvent_uniformSample_apply_mem_set_le` — an injective image of a uniform
  sample lies in a set `W` with probability at most `|W|` over the sample space's size.
-/

@[expose] public section

open OracleComp OracleSpec ENNReal
open OracleComp.ProgramLogic OracleComp.ProgramLogic.Relational

namespace Assay.RandomOracle

variable {ι : Type} {spec : OracleSpec ι} {σ : Type}

/-- **A flag raised with a state-dependent probability**: if, from every state with the flag
down, a charged query raises the flag with probability at most `ε s` and an uncharged query never
raises it, then a run with at most `qS` charged queries raises it with probability at most the
expected accumulated slack `expectedQuerySlack impl S ε`. -/
theorem prEvent_simulateQ_run_flag_le_expectedQuerySlack
    (impl : QueryImpl spec (StateT (σ × Bool) ProbComp))
    (S : spec.Domain → Prop) [DecidablePred S] (ε : σ → ℝ≥0∞)
    (h_charged : ∀ t, S t → ∀ s, Pr{let z ← (impl t).run (s, false)}[z.2.2 = true] ≤ ε s)
    (h_free : ∀ t, ¬ S t → ∀ s, ∀ z ∈ support ((impl t).run (s, false)), z.2.2 = false)
    {α : Type} (oa : OracleComp spec α) {qS : ℕ} (hS : oa.IsQueryBoundP S qS) (s : σ) :
    Pr{let z ← (simulateQ impl oa).run (s, false)}[z.2.2 = true] ≤
      expectedQuerySlack impl S ε oa qS (s, false) := by
  classical
  induction oa using OracleComp.inductionOn generalizing qS s with
  | pure x => simp
  | query_bind t cont ih =>
    rw [isQueryBoundP_query_bind_iff] at hS
    obtain ⟨hcan, hcont⟩ := hS
    set q' := if S t then qS - 1 else qS
    rw [expectedQuerySlack_query_bind]
    simp only [simulateQ_bind, simulateQ_query, OracleQuery.input_query,
      OracleQuery.cont_query, id_map, StateT.run_bind]
    rw [prEvent_eq_wp_indicator, wp_bind]
    simp only [← prEvent_eq_wp_indicator]
    -- the continuation: at most `1` from a raised flag, at most its slack otherwise
    have hpt : ∀ z : spec.Range t × σ × Bool,
        Pr{let y ← (simulateQ impl (cont z.1)).run z.2}[y.2.2 = true] ≤
          (if z.2.2 = true then 1 else 0) + expectedQuerySlack impl S ε (cont z.1) q' z.2 := by
      rintro ⟨u, s', b⟩
      cases b with
      | true => exact (prEvent_le_one _).trans le_self_add
      | false => simpa using ih u (hcont u) s'
    have hstep : wp ((impl t).run (s, false)) (fun z =>
        Pr{let y ← (simulateQ impl (cont z.1)).run z.2}[y.2.2 = true]) ≤
        Pr{let z ← (impl t).run (s, false)}[z.2.2 = true] +
          wp ((impl t).run (s, false)) fun z => expectedQuerySlack impl S ε (cont z.1) q' z.2 := by
      refine (wp_mono _ hpt).trans ?_
      rw [wp_add, prEvent_eq_wp_indicator]
    by_cases hSt : S t
    · have hq : 0 < qS := hcan.resolve_left (· hSt)
      simp only [expectedQuerySlackStep, Bool.false_eq_true, ↓reduceIte, hSt, hq]
      simp only [q', hSt, ↓reduceIte] at hstep
      exact hstep.trans (add_le_add (h_charged t hSt s) le_rfl)
    · simp only [expectedQuerySlackStep, Bool.false_eq_true, ↓reduceIte, hSt]
      simp only [q', hSt, ↓reduceIte] at hstep
      refine hstep.trans (le_of_eq ?_)
      rw [prEvent_eq_zero_of_forall_mem_support _ _ fun z hz h => by
        simp [h_free t hSt s z hz] at h, zero_add]

section World

open SecretEncoding

variable {κ : Type} [DecidableEq κ] {hs : OracleSpec κ} [∀ t, SampleableType (hs.Range t)]
  {M S D X R : Type} [DecidableEq D] [DecidableEq X] [SampleableType R]

/-- A query forwarded into the derivation world keeps the derived table and the repeat flag. -/
theorem simulateQ_withDerivationsLift_keeps {β : Type}
    (oa : OracleComp (unifSpec + (D →ₒ R)) β) (st : SplitCache (D →ₒ R) X R) (b : Bool) :
    ∀ z ∈ support ((simulateQ (idealRepeatImpl (D →ₒ R) X R)
      (simulateQ ((D →ₒ R).withDerivationsLift X R) oa)).run (st, b)),
      z.2.1.2 = st.2 ∧ z.2.2 = b := by
  induction oa using OracleComp.inductionOn generalizing st b with
  | pure x => intro z hz; simp_all
  | query_bind t k ih =>
    intro z hz
    simp only [simulateQ_bind, simulateQ_query, OracleQuery.input_query, OracleQuery.cont_query,
      id_map, StateT.run_bind, support_bind, Set.mem_iUnion] at hz
    obtain ⟨y, hy, hz⟩ := hz
    have hy' : y.2.1.2 = st.2 ∧ y.2.2 = b := by
      rcases t with n | t
      · simp [OracleSpec.withDerivationsLift_apply, idealRepeatImpl, idealImpl_apply,
          QueryImpl.extendState_apply, repeatQuery] at hy
        obtain ⟨_, _, rfl⟩ := hy
        simp
      · simp [OracleSpec.withDerivationsLift_apply, idealRepeatImpl, idealImpl_apply,
          QueryImpl.extendState_apply, repeatQuery] at hy
        obtain ⟨_, _, -, rfl⟩ := hy
        simp
    obtain ⟨h1, h2⟩ := ih _ _ _ z hz
    exact ⟨h1.trans hy'.1, h2.trans hy'.2⟩

/-- Uniform sampling forwarded into the derivation world keeps the whole state. -/
theorem simulateQ_worldUnif_keeps {β : Type} (oa : ProbComp β)
    (s : SplitCache (D →ₒ R) X R × Bool) :
    ∀ z ∈ support ((simulateQ (idealRepeatImpl (D →ₒ R) X R)
      (simulateQ (worldUnif ((D →ₒ R).withDerivationsLift X R)) oa)).run s),
      z.2 = s ∧ z.1 ∈ support oa := by
  induction oa using OracleComp.inductionOn generalizing s with
  | pure x => intro z hz; simp_all
  | query_bind n k ih =>
    intro z hz
    simp only [simulateQ_bind, simulateQ_query, OracleQuery.input_query, OracleQuery.cont_query,
      id_map, StateT.run_bind, support_bind, Set.mem_iUnion] at hz
    obtain ⟨y, hy, hz⟩ := hz
    have hy' : y.2 = s := by
      simp [worldUnif, OracleSpec.withDerivationsLift_apply, idealRepeatImpl, idealImpl_apply,
        QueryImpl.extendState_apply, repeatQuery] at hy
      obtain ⟨_, _, rfl⟩ := hy
      simp
    obtain ⟨h1, h2⟩ := ih _ _ z hz
    refine ⟨h1.trans hy', ?_⟩
    simp only [support_bind, Set.mem_iUnion]
    exact ⟨y.1, by simp, h2⟩

/-- Whether a query of the judge's oracles is a query of the game's random oracle `hs`. -/
def IsJudgeHashQuery : (unifSpec + (hs + (D →ₒ R))).Domain → Prop
  | .inr (.inl _) => True
  | _ => False

/-- **A judge's step in the derivation world** keeps the derived table and the repeat flag; it
keeps the game's cache, except that a query of `hs` may write one entry. -/
theorem worldJudgeImpl_step_keeps (t : (unifSpec + (hs + (D →ₒ R))).Domain)
    (c : hs.QueryCache) (st : SplitCache (D →ₒ R) X R) (b : Bool) :
    ∀ z ∈ support ((simulateQ (idealRepeatImpl (D →ₒ R) X R)
      ((worldJudgeImpl hs ((D →ₒ R).withDerivationsLift X R) t).run c)).run (st, b)),
      z.2.1.2 = st.2 ∧ z.2.2 = b ∧
        (z.1.2 = c ∨ (IsJudgeHashQuery (hs := hs) (D := D) (R := R) t ∧
          ∃ t' u, z.1.2 = c.cacheQuery t' u)) := by
  intro z hz
  rcases t with n | t | x
  · simp [worldJudgeImpl, OracleSpec.withDerivationsLift_apply, idealRepeatImpl, idealImpl_apply,
      QueryImpl.extendState_apply, repeatQuery] at hz
    obtain ⟨_, rfl⟩ := hz
    simp
  · simp only [worldJudgeImpl, StateT.run_mk] at hz
    obtain ⟨h1, h2⟩ := simulateQ_worldUnif_keeps _ _ z hz
    refine ⟨by rw [h1], by rw [h1], ?_⟩
    rcases hq : c t with _ | v
    · simp [hq] at h2
      obtain ⟨u, hu⟩ := h2
      exact .inr ⟨trivial, t, u, by rw [← hu]⟩
    · simp [hq] at h2
      exact .inl (by rw [h2])
  · simp [worldJudgeImpl, OracleSpec.withDerivationsLift_apply, idealRepeatImpl, idealImpl_apply,
      QueryImpl.extendState_apply, repeatQuery] at hz
    obtain ⟨_, _, -, rfl⟩ := hz
    simp

/-- **A judge's run in the derivation world** keeps the derived table and the repeat flag. -/
theorem simulateQ_worldJudgeImpl_keeps {β : Type}
    (oa : OracleComp (unifSpec + (hs + (D →ₒ R))) β) (c : hs.QueryCache)
    (st : SplitCache (D →ₒ R) X R) (b : Bool) :
    ∀ z ∈ support ((simulateQ (idealRepeatImpl (D →ₒ R) X R)
      ((simulateQ (worldJudgeImpl hs ((D →ₒ R).withDerivationsLift X R)) oa).run c)).run (st, b)),
      z.2.1.2 = st.2 ∧ z.2.2 = b := by
  induction oa using OracleComp.inductionOn generalizing c st b with
  | pure x => intro z hz; simp_all
  | query_bind t k ih =>
    intro z hz
    simp only [simulateQ_bind, simulateQ_query, OracleQuery.input_query, OracleQuery.cont_query,
      id_map, StateT.run_bind, support_bind, Set.mem_iUnion] at hz
    obtain ⟨y, hy, hz⟩ := hz
    obtain ⟨h1, h2, -⟩ := worldJudgeImpl_step_keeps t c st b y hy
    obtain ⟨h3, h4⟩ := ih _ _ _ _ z hz
    exact ⟨h3.trans h1, h4.trans h2⟩

variable (hs M S D R) in
/-- Whether a query of the chosen-message game's oracles is a query of the game's random oracle
`hs`. -/
def IsWorldHashQuery : ((unifSpec + (hs + (D →ₒ R))) + (M →ₒ S)).Domain → Prop
  | .inl (.inr (.inl _)) => True
  | _ => False

instance : DecidablePred (IsWorldHashQuery hs M S D R) := fun
  | .inl (.inr (.inl _)) => isTrue trivial
  | .inl (.inl _) => isFalse fun h => h
  | .inl (.inr (.inr _)) => isFalse fun h => h
  | .inr _ => isFalse fun h => h

variable (hs M S X) in
/-- The chosen-message game's oracles in the derivation world, flattened onto one state: the
game's state, the split cache, and the repeat flag. -/
noncomputable def worldRepeatImpl
    (signer : M → hs.QueryCache → OracleComp ((D →ₒ R).withDerivations X R) (S × hs.QueryCache)) :
    QueryImpl ((unifSpec + (hs + (D →ₒ R))) + (M →ₒ S))
      (StateT ((CmaState hs M S × SplitCache (D →ₒ R) X R) × Bool) ProbComp) :=
  ⟨fun t => StateT.mk fun p =>
    (fun r => (r.1.1, ((r.1.2, r.2.1), r.2.2))) <$>
      (simulateQ (idealRepeatImpl (D →ₒ R) X R)
        ((worldImpl hs M S ((D →ₒ R).withDerivationsLift X R) signer t).run p.1.1)).run
        (p.1.2, p.2)⟩

/-- The adversary's part of the signer-swap game in the derivation world is one simulation on
the flattened state. -/
theorem run_simulateQ_worldImpl_eq_worldRepeatImpl
    (signer : M → hs.QueryCache → OracleComp ((D →ₒ R).withDerivations X R) (S × hs.QueryCache))
    {α : Type} (oa : OracleComp ((unifSpec + (hs + (D →ₒ R))) + (M →ₒ S)) α)
    (s : CmaState hs M S) (st : SplitCache (D →ₒ R) X R) (b : Bool) :
    (simulateQ (idealRepeatImpl (D →ₒ R) X R)
      ((simulateQ (worldImpl hs M S ((D →ₒ R).withDerivationsLift X R) signer) oa).run s)).run
      (st, b) =
    (fun r => ((r.1, r.2.1.1), (r.2.1.2, r.2.2))) <$>
      (simulateQ (worldRepeatImpl hs M S X signer) oa).run ((s, st), b) := by
  induction oa using OracleComp.inductionOn generalizing s st b with
  | pure x => simp
  | query_bind t k ih =>
    simp only [simulateQ_bind, StateT.run_bind, simulateQ_spec_query, worldRepeatImpl,
      StateT.run_mk, bind_map_left, map_bind]
    exact bind_congr fun r => ih r.1.1 r.1.2 r.2.1 r.2.2

/-- A step of the flattened game at a query of the judge's oracles keeps the derived table and
the repeat flag, and the game's cache unless it is a query of `hs`, which writes one entry. -/
theorem mem_support_worldRepeatImpl_inl
    (signer : M → hs.QueryCache → OracleComp ((D →ₒ R).withDerivations X R) (S × hs.QueryCache))
    (t : (unifSpec + (hs + (D →ₒ R))).Domain) (s : CmaState hs M S)
    (st : SplitCache (D →ₒ R) X R) (b : Bool)
    (z) (hz : z ∈ support ((worldRepeatImpl hs M S X signer (.inl t)).run ((s, st), b))) :
    z.2.1.2.2 = st.2 ∧ z.2.2 = b ∧ (z.2.1.1.1 = s.1 ∨
      (IsJudgeHashQuery (hs := hs) (D := D) (R := R) t ∧ ∃ t' u, z.2.1.1.1 = s.1.cacheQuery t' u)) := by
  simp only [worldRepeatImpl, worldImpl, StateT.run_mk, simulateQ_map, StateT.run_map,
    Functor.map_map, support_map, Set.mem_image] at hz
  obtain ⟨y, hy, rfl⟩ := hz
  exact worldJudgeImpl_step_keeps t s.1 st b y hy

/-- **A repeated derivation in the signer-swap game.** In the derivation world's ideal game, the
repeat flag is raised only by signing. If a signing from the game's cache `c` and the split cache
`st` raises it with probability at most `ζ + (ρ c + κ st.2) · β`, where `ρ` grows by at most one
per cache entry and the signer grows `ρ c + κ st.2` by at most `g`, then against an adversary
making at most `qS` signing and `qH` hash queries the flag is raised with probability at most
`qS · ζ + (qS · (ρ ∅ + κ st₀.2) + qS · qH + C(qS, 2) · g) · β`. -/
theorem prEvent_worldRun_repeat_le
    (signer : M → hs.QueryCache → OracleComp ((D →ₒ R).withDerivations X R) (S × hs.QueryCache))
    {α : Type} (main : OracleComp ((unifSpec + (hs + (D →ₒ R))) + (M →ₒ S)) α)
    (judge : α → QueryLog (M →ₒ S) → OracleComp (unifSpec + (hs + (D →ₒ R))) Bool)
    (ρ : hs.QueryCache → ℝ≥0∞) (κ : (X →ₒ R).QueryCache → ℝ≥0∞) {ζ β g : ℝ≥0∞}
    (hρ : ∀ c t u, ρ (c.cacheQuery t u) ≤ ρ c + 1)
    (hsign : ∀ msg c st,
      Pr{let z ← (simulateQ (idealRepeatImpl (D →ₒ R) X R) (signer msg c)).run (st, false)}[
        z.2.2 = true] ≤ ζ + (ρ c + κ st.2) * β)
    (hgrow : ∀ msg c st, ∀ z ∈ support ((simulateQ (idealRepeatImpl (D →ₒ R) X R)
      (signer msg c)).run (st, false)), ρ z.1.2 + κ z.2.1.2 ≤ ρ c + κ st.2 + g)
    {qS qH : ℕ} (hS : main.IsQueryBoundP (IsWorldSignQuery hs M S D R) qS)
    (hH : main.IsQueryBoundP (IsWorldHashQuery hs M S D R) qH) (st₀ : SplitCache (D →ₒ R) X R) :
    Pr{let z ← (simulateQ (idealRepeatImpl (D →ₒ R) X R)
          (worldRun ((D →ₒ R).withDerivationsLift X R) signer main judge)).run (st₀, false)}[
        z.2.2 = true] ≤
      qS * ζ + (qS * (ρ ∅ + κ st₀.2) + qS * qH + qS.choose 2 * g) * β := by
  classical
  -- Strategy: the judge keeps the flag, so the flag is the adversary's part's; that part is one
  -- simulation on the flattened state, where the flag rises only at signing queries.
  set impl := worldRepeatImpl hs M S X signer
  let R' : CmaState hs M S × SplitCache (D →ₒ R) X R → ℝ≥0∞ := fun s => ρ s.1.1 + κ s.2.2
  have hjudge :
      Pr{let z ← (simulateQ (idealRepeatImpl (D →ₒ R) X R)
          (worldRun ((D →ₒ R).withDerivationsLift X R) signer main judge)).run (st₀, false)}[
        z.2.2 = true] ≤
      Pr{let z ← (simulateQ impl main).run (((∅, []), st₀), false)}[z.2.2 = true] := by
    unfold worldRun
    simp only [simulateQ_bind, StateT.run_bind]
    rw [run_simulateQ_worldImpl_eq_worldRepeatImpl, bind_map_left, prEvent_eq_wp_indicator,
      wp_bind, prEvent_eq_wp_indicator]
    refine wp_mono _ fun r => ?_
    rcases hb : r.2.2 with _ | _
    · rw [← prEvent_eq_wp_indicator]
      refine le_of_eq (prEvent_eq_zero_of_forall_mem_support _ _ fun z hz h => ?_)
      simp only [StateT.run'] at hz
      simp only [simulateQ_map, StateT.run_map, support_map, Set.mem_image] at hz
      obtain ⟨y, hy, rfl⟩ := hz
      have := (simulateQ_worldJudgeImpl_keeps _ _ _ _ y hy).2
      simp_all
    · simp only [ite_true]
      exact (wp_le_const_of_support _ fun z _ => by split_ifs <;> simp)
  refine hjudge.trans ?_
  have h_charged : ∀ t, IsWorldSignQuery hs M S D R t → ∀ s,
      Pr{let z ← (impl t).run (s, false)}[z.2.2 = true] ≤ ζ + R' s * β := by
    rintro (t | msg) h s
    · exact h.elim
    simp only [impl, worldRepeatImpl, worldImpl, StateT.run_mk, simulateQ_map, StateT.run_map,
      Functor.map_map]
    exact hsign msg s.1.1 s.2
  have h_free : ∀ t, ¬ IsWorldSignQuery hs M S D R t → ∀ s,
      ∀ z ∈ support ((impl t).run (s, false)), z.2.2 = false := by
    rintro (t | msg) h s z hz
    · exact (mem_support_worldRepeatImpl_inl signer t s.1 s.2 false z hz).2.1
    · exact (h trivial).elim
  have hfl := prEvent_simulateQ_run_flag_le_expectedQuerySlack impl (IsWorldSignQuery hs M S D R)
    (fun s => ζ + R' s * β) h_charged h_free main hS ((∅, []), st₀)
  have hc : ∀ t (p : (CmaState hs M S × SplitCache (D →ₒ R) X R) × Bool), p.2 = false →
      IsWorldSignQuery hs M S D R t → (wp ((impl t).run p) fun z => R' z.2.1) ≤ R' p.1 + g := by
    rintro (t | msg) ⟨⟨s, st⟩, b⟩ hb h
    · exact h.elim
    simp only at hb
    subst hb
    refine wp_le_const_of_support _ fun z hz => ?_
    simp only [impl, worldRepeatImpl, worldImpl, StateT.run_mk, simulateQ_map, StateT.run_map,
      Functor.map_map, support_map, Set.mem_image] at hz
    obtain ⟨y, hy, rfl⟩ := hz
    exact hgrow msg s.1 st y hy
  have hg : ∀ t (p : (CmaState hs M S × SplitCache (D →ₒ R) X R) × Bool), p.2 = false →
      ¬ IsWorldSignQuery hs M S D R t → IsWorldHashQuery hs M S D R t →
      ∀ z ∈ support ((impl t).run p), R' z.2.1 ≤ R' p.1 + 1 := by
    rintro (t | msg) ⟨⟨s, st⟩, b⟩ - hns - z hz
    · obtain ⟨h1, -, h3⟩ := mem_support_worldRepeatImpl_inl signer t s st b z hz
      simp only [R', h1]
      rcases h3 with h | ⟨-, t', u, h⟩
      · rw [h]; exact le_self_add
      · rw [h, add_right_comm]; exact add_le_add (hρ _ _ _) le_rfl
    · exact (hns trivial).elim
  have hf : ∀ t (p : (CmaState hs M S × SplitCache (D →ₒ R) X R) × Bool), p.2 = false →
      ¬ IsWorldSignQuery hs M S D R t → ¬ IsWorldHashQuery hs M S D R t →
      ∀ z ∈ support ((impl t).run p), R' z.2.1 ≤ R' p.1 := by
    rintro (t | msg) ⟨⟨s, st⟩, b⟩ - hns hnh z hz
    · obtain ⟨h1, -, h3⟩ := mem_support_worldRepeatImpl_inl signer t s st b z hz
      simp only [R', h1]
      rcases h3 with h | ⟨hj, -⟩
      · rw [h]
      · rcases t with n | t | x
        · exact hj.elim
        · exact (hnh trivial).elim
        · exact hj.elim
    · exact (hns trivial).elim
  exact hfl.trans (expectedQuerySlack_expected_resource_le impl (IsWorldSignQuery hs M S D R)
    (IsWorldHashQuery hs M S D R) R' ζ β g hc hg hf main hS hH ((∅, []), st₀))

end World

/-! ## Steps of the ideal game -/

section Steps

open SecretEncoding

variable {ι : Type} [DecidableEq ι] {pub : OracleSpec ι} [∀ t, SampleableType (pub.Range t)]
  {X R : Type} [DecidableEq X] [SampleableType R]

/-- A lifted sampling computation leaves the ideal game's state and its repeat flag. -/
theorem run_simulateQ_idealRepeatImpl_liftM {α : Type} (oa : ProbComp α)
    (st : SplitCache pub X R × Bool) :
    (simulateQ (idealRepeatImpl pub X R) (liftM oa : OracleComp (pub.withDerivations X R) α)).run st =
      (fun a => (a, st)) <$> oa := by
  rw [QueryImpl.simulateQ_liftM_eq_of_query _
    (⟨fun n => liftM (unifSpec.query n)⟩ :
      QueryImpl unifSpec (StateT (SplitCache pub X R × Bool) ProbComp))
    fun n => by
      ext st'
      change (idealRepeatImpl pub X R (.inl (.inl n))).run st' = _
      simp [idealRepeatImpl, QueryImpl.extendState_apply, idealImpl_apply, repeatQuery]]
  induction oa using OracleComp.inductionOn generalizing st with
  | pure x => simp
  | query_bind n oa ih =>
    simp [ih]

/-- A public query of the ideal game keeps the derived table and the repeat flag. -/
theorem mem_support_idealRepeatImpl_pub (t : ι) (st : SplitCache pub X R) (f : Bool) (z)
    (hz : z ∈ support ((idealRepeatImpl pub X R (.inl (.inr t))).run (st, f))) :
    z.2.1.2 = st.2 ∧ z.2.2 = f := by
  simp [idealRepeatImpl, QueryImpl.extendState_apply, idealImpl_apply, repeatQuery] at hz
  obtain ⟨_, _, -, rfl⟩ := hz
  simp

/-- A derivation of the ideal game raises the repeat flag exactly at a drawn input, and adds at
most that input to the derived table. -/
theorem mem_support_idealRepeatImpl_derive (x : X) (st : SplitCache pub X R) (f : Bool) (z)
    (hz : z ∈ support ((idealRepeatImpl pub X R (.inr x)).run (st, f))) :
    z.2.2 = (f || (st.2 x).isSome) ∧ ∀ y, (z.2.1.2 y).isSome → (st.2 y).isSome ∨ y = x := by
  rcases hx : st.2 x with _ | v
  · simp only [idealRepeatImpl, QueryImpl.extendState_apply, support_bind,
      support_pure, Set.mem_iUnion, Set.mem_singleton_iff] at hz
    obtain ⟨y, hy, rfl⟩ := hz
    rw [idealImpl_run_derive_none hx] at hy
    simp only [support_map, Set.mem_image] at hy
    obtain ⟨u, -, rfl⟩ := hy
    refine ⟨by simp [repeatQuery, hx], fun y hy => ?_⟩
    by_cases h : y = x
    · exact .inr h
    · left; simpa [QueryCache.cacheQuery_of_ne _ _ h] using hy
  · simp only [idealRepeatImpl, QueryImpl.extendState_apply, support_bind,
      support_pure, Set.mem_iUnion, Set.mem_singleton_iff] at hz
    obtain ⟨y, hy, rfl⟩ := hz
    rw [idealImpl_run_derive_some hx] at hy
    simp only [support_pure, Set.mem_singleton_iff] at hy
    subst hy
    exact ⟨by simp [repeatQuery, hx], fun y hy => .inl hy⟩

/-- **An injective image of a uniform sample lies in a set `W`** with probability at most
`|W|` over the cardinality of the sample space. -/
theorem prEvent_uniformSample_apply_mem_set_le {α β : Type} [SampleableType α] [Fintype α]
    {f : α → β} (hf : Function.Injective f) (W : Set β) :
    Pr{let x ← ($ᵗ α : ProbComp α)}[f x ∈ W] ≤ W.encard * (Nat.card α : ℝ≥0∞)⁻¹ := by
  classical
  have h := prEvent_uniformSample_apply_mem_le (α := α) Function.injective_id (f ⁻¹' W).toFinset
  simp only [id, Set.mem_toFinset, Set.mem_preimage] at h
  refine h.trans (mul_le_mul_left ?_ _)
  have h1 : (((f ⁻¹' W).toFinset.card : ℕ) : ℕ∞) ≤ W.encard := by
    rw [← Set.encard_coe_eq_coe_finsetCard, Set.coe_toFinset]
    calc (f ⁻¹' W).encard = (f '' (f ⁻¹' W)).encard := (hf.encard_image _).symm
      _ ≤ W.encard := Set.encard_le_encard (Set.image_preimage_subset f W)
  have h2 := ENat.toENNReal_le.2 h1
  simpa using h2

end Steps

end Assay.RandomOracle
