/-
  Assay - machine-checked cryptographic reference specifications
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/hatter6822/Orbcrypt/blob/main/LICENSE
-/

module
public import VCVio.OracleComp.QueryTracking.RandomOracle.Commute
public import VCVio.OracleComp.QueryTracking.RandomOracle.Simulation

/-!
# Handlers whose queries commute

A stateful handler **commutes** when two of its queries, run one after the other, give their
answers and the final state the same joint law in either order. The lazily sampled random
oracle commutes, and so does the lazily sampled ideal cipher (in
`Assay.RandomOracle.IdealCipherCommutes`). For such a handler a query commutes with every
computation, two computations commute, and computations run beside it can be given extra
queries, whose answers they ignore, without changing the law of their output. A reduction uses
this to fix, at a moment of its choosing, values that its adversary would only fix later.

## Main definitions

* `Assay.RandomOracle.Commutes` — two queries commute.
* `Assay.RandomOracle.withExtraState` — the handler that, before each query, runs an extra
  computation that reads and updates a state of its own.

## Main results

* `Assay.RandomOracle.Commutes.simulateQ_run_bind_simulateQ_run_swap` — two computations commute.
* `Assay.RandomOracle.Commutes.evalDist_run'_simulateQ_withExtraState` — extra computations do not
  change the law of the output.
* `Assay.RandomOracle.isQueryBoundP_simulateQ_withExtraState_run` — the extra computations' query
  cost.
* `Assay.RandomOracle.commutes_randomOracle`, `Assay.RandomOracle.Commutes.addUnif`,
  `Assay.RandomOracle.Commutes.parallelStateT` — the random oracle commutes, and commuting stays
  commuting beside uniform sampling and beside another commuting handler.
* `Assay.RandomOracle.Carries.run'_simulateQ` — a map of states that carries one handler's queries
  to another's gives every computation the same output.
-/

@[expose] public section

open OracleComp OracleSpec MeasureTheory

namespace Assay.RandomOracle

variable {ι σ : Type} {spec : OracleSpec.{0, 0} ι}

/-- A handler's queries **commute**: two queries, in either order, give their answers and the
final state the same joint law. -/
def Commutes (impl : QueryImpl spec (StateT σ ProbComp)) : Prop :=
  ∀ (t t' : spec.Domain) (s : σ) {γ : Type} [MeasurableSpace γ]
    (f : spec.Range t → spec.Range t' → σ → ProbComp γ),
    𝒟[(impl t).run s >>= fun z ↦ (impl t').run z.2 >>= fun y ↦ f z.1 y.1 y.2] =
      𝒟[(impl t').run s >>= fun y ↦ (impl t).run y.2 >>= fun z ↦ f z.1 y.1 z.2]

variable {impl : QueryImpl spec (StateT σ ProbComp)}

/-- **A query commutes with every computation** run against a commuting handler: the answer, the
computation's output and the final state have the same joint law in either order. -/
theorem Commutes.run_bind_simulateQ_run_swap (h : Commutes impl) {α γ : Type}
    [MeasurableSpace γ] (t : spec.Domain) (oa : OracleComp spec α) (s : σ)
    (f : spec.Range t → α → σ → ProbComp γ) :
    𝒟[(impl t).run s >>= fun z ↦ (simulateQ impl oa).run z.2 >>= fun w ↦ f z.1 w.1 w.2] =
      𝒟[(simulateQ impl oa).run s >>= fun w ↦ (impl t).run w.2 >>= fun z ↦ f z.1 w.1 z.2] := by
  -- Move the query past the computation's queries one at a time.
  induction oa using OracleComp.inductionOn generalizing s with
  | pure a => simp only [simulateQ_pure, StateT.run_pure, pure_bind]
  | query_bind t' k ih =>
    simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind, bind_assoc]
    rw [h t t' s fun u u' c ↦ (simulateQ impl (k u')).run c >>= fun w ↦ f u w.1 w.2]
    exact evalDist_bind_congr_of_support _ _ _ fun y _ ↦ ih y.1 y.2

/-- **Two computations commute** when run against a commuting handler: their outputs and the
final state have the same joint law in either order. -/
theorem Commutes.simulateQ_run_bind_simulateQ_run_swap (h : Commutes impl) {α β γ : Type}
    [MeasurableSpace γ] (oa : OracleComp spec α) (ob : OracleComp spec β) (s : σ)
    (f : α → β → σ → ProbComp γ) :
    𝒟[(simulateQ impl oa).run s >>= fun w ↦ (simulateQ impl ob).run w.2 >>= fun v ↦
        f w.1 v.1 v.2] =
      𝒟[(simulateQ impl ob).run s >>= fun v ↦ (simulateQ impl oa).run v.2 >>= fun w ↦
        f w.1 v.1 w.2] := by
  induction oa using OracleComp.inductionOn generalizing s with
  | pure a => simp only [simulateQ_pure, StateT.run_pure, pure_bind]
  | query_bind t k ih =>
    simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind, bind_assoc]
    rw [← h.run_bind_simulateQ_run_swap t ob s fun u b c ↦
      (simulateQ impl (k u)).run c >>= fun w ↦ f w.1 b w.2]
    exact evalDist_bind_congr_of_support _ _ _ fun z _ ↦ ih z.1 z.2

/-- The handler that answers each query `t` from state `r` by first running the extra
computation `extra r t`, which gives a new state `r'`, then making the query, and keeps
`record r' t u` for its answer `u`. -/
def withExtraState {τ : Type} (extra : τ → (t : spec.Domain) → OracleComp spec τ)
    (record : τ → (t : spec.Domain) → spec.Range t → τ) :
    QueryImpl spec (StateT τ (OracleComp spec)) :=
  ⟨fun t ↦ StateT.mk fun r ↦ do
    let r' ← extra r t
    let u ← query t
    pure (u, record r' t u)⟩

/-- **The extra computations' cost**: if the extra computation before each query satisfying `P`
makes at most `k` queries satisfying `P`, and before any other query none, a computation making at
most `n` such queries makes at most `(k + 1) n` once each query runs its extra computation
first. -/
theorem isQueryBoundP_simulateQ_withExtraState_run {τ : Type} {P : ι → Prop} [DecidablePred P]
    {k : ℕ} (extra : τ → (t : spec.Domain) → OracleComp spec τ)
    (record : τ → (t : spec.Domain) → spec.Range t → τ)
    (hextra : ∀ r t, IsQueryBoundP (extra r t) P (if P t then k else 0)) {α : Type}
    (oa : OracleComp spec α) {n : ℕ} (h : IsQueryBoundP oa P n) (r : τ) :
    IsQueryBoundP ((simulateQ (withExtraState extra record) oa).run r) P ((k + 1) * n) := by
  -- Induction on the program; a query satisfying `P` costs its extra computation and itself.
  induction oa using OracleComp.inductionOn generalizing r n with
  | pure a => trivial
  | query_bind t f ih =>
    rw [isQueryBoundP_query_bind_iff] at h
    rw [simulateQ_query_bind, StateT.run_bind]
    change IsQueryBoundP ((do
      let r' ← extra r t
      let u ← query t
      pure (u, record r' t u)) >>= fun p => (simulateQ (withExtraState extra record) (f p.1)).run
        p.2) P _
    simp only [bind_assoc, pure_bind]
    by_cases ht : P t
    · have hn : 0 < n := h.1.resolve_left (not_not.2 ht)
      have hrest := fun u r => ih u (by simpa [ht] using h.2 u) r
      refine isQueryBoundP_bind_le (n := k) (m := 1 + (k + 1) * (n - 1))
        (by simpa [ht] using hextra r t)
        (fun _ _ => isQueryBoundP_bind_le (n := 1) (m := (k + 1) * (n - 1))
          ((isQueryBoundP_query_iff _ _ _).2 fun _ => Nat.one_pos) (fun u _ => hrest u _)
            le_rfl) ?_
      obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_lt hn
      simp only [zero_add, Nat.add_sub_cancel]
      ring_nf
      omega
    · have hrest := fun u r => ih u (by simpa [ht] using h.2 u) r
      refine isQueryBoundP_bind_le (n := 0) (m := (k + 1) * n) (by simpa [ht] using hextra r t)
        (fun _ _ => isQueryBoundP_bind_le (n := 0) (m := (k + 1) * n)
          ((isQueryBoundP_query_iff _ _ _).2 fun h' => absurd h' ht) (fun u _ => hrest u _)
            (by omega)) (by omega)

/-- **Extra computations are invisible**: running each query of a computation after an extra
computation, against a commuting handler, leaves the law of the output unchanged. -/
theorem Commutes.evalDist_run'_simulateQ_withExtraState (h : Commutes impl) {α τ : Type}
    [MeasurableSpace α] (extra : τ → (t : spec.Domain) → OracleComp spec τ)
    (record : τ → (t : spec.Domain) → spec.Range t → τ) (oa : OracleComp spec α) (r : τ)
    (s : σ) :
    𝒟[(simulateQ impl ((simulateQ (withExtraState extra record) oa).run' r)).run' s] =
      𝒟[(simulateQ impl oa).run' s] := by
  -- At a query: by induction the rest of the run has the law of the plain run, and the extra
  -- computation commutes past the query and the rest, where its result is dropped.
  induction oa using OracleComp.inductionOn generalizing r s with
  | pure a => simp
  | query_bind t k ih =>
    let : MeasurableSpace (spec.Range t × σ) := ⊤
    have hW : ((withExtraState extra record) t).run r = (do
        let r' ← extra r t
        let u ← query t
        pure (u, record r' t u)) := rfl
    simp only [simulateQ_bind, simulateQ_spec_query, StateT.run'_eq, StateT.run_bind, hW,
      bind_assoc, pure_bind, map_bind]
    -- The rest of the run: the plain run, by induction.
    rw [evalDist_bind_congr_of_support _ _ _ fun a _ => evalDist_bind_congr_of_support _ _ _
      fun b _ => by simpa only [StateT.run'_eq] using ih b.1 (record a.1 t b.1) b.2]
    -- The extra computation, then the query and the rest, is the rest after it, without it.
    have hswap := h.simulateQ_run_bind_simulateQ_run_swap (extra r t)
      ((liftM (spec.query t) : OracleComp spec _) >>= k) s fun _ b _ => (pure b : ProbComp α)
    simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind, bind_assoc] at hswap
    simp only [map_eq_bind_pure_comp, Function.comp_def, simulateQ_HasQuery_query]
    rw [hswap]
    exact evalDist_bind_congr_of_support _ _ _ fun a _ =>
      evalDist_bind_congr_of_support _ _ _ fun b _ => evalDist_bind_const _ _

/-! ## Commuting handlers -/

/-- **The lazy random oracle commutes.** -/
theorem commutes_randomOracle {ι₀ : Type} [DecidableEq ι₀] {spec₀ : OracleSpec.{0, 0} ι₀}
    [∀ t : spec₀.Domain, SampleableType (spec₀.Range t)] : Commutes spec₀.randomOracle :=
  fun t t' cache _ _ f ↦ randomOracle.evalDist_run_bind_run_swap t t' cache f

/-- **Uniform sampling beside a commuting handler commutes**: a draw leaves the state alone, so
it commutes with every query. -/
theorem Commutes.addUnif (h : Commutes impl) :
    Commutes ((QueryImpl.ofLift unifSpec ProbComp).liftTarget (StateT σ ProbComp) + impl) := by
  rintro (n | t) (n' | t') s γ _ f
  all_goals
    simp only [QueryImpl.add_apply_inl, QueryImpl.add_apply_inr, QueryImpl.liftTarget_apply,
      StateT.run_monadLift, QueryImpl.ofLift_apply, monadLift_self, bind_assoc,
      pure_bind]
  · exact evalDist_bind_bind_swap _ _ _
  · exact evalDist_bind_bind_swap _ _ _
  · exact evalDist_bind_bind_swap _ _ _
  · exact h t t' s f

/-- **Two commuting handlers side by side commute**: queries to one summand commute by its own
law, and queries to different summands change different components. -/
theorem Commutes.parallelStateT {ι' σ' : Type} {spec' : OracleSpec.{0, 0} ι'}
    {impl' : QueryImpl spec' (StateT σ' ProbComp)} (h : Commutes impl) (h' : Commutes impl') :
    Commutes (impl.parallelStateT impl') := by
  rintro (t | t) (t' | t') ⟨s, s'⟩ γ _ f
  all_goals simp only [QueryImpl.parallelStateT_apply, StateT.run_mk, bind_map_left,
    Prod.map_fst, Prod.map_snd, id_eq]
  · exact h t t' s fun u u' c ↦ f u u' (c, s')
  · exact evalDist_bind_bind_swap _ _ _
  · exact evalDist_bind_bind_swap _ _ _
  · exact h' t t' s' fun u u' c ↦ f u u' (s, c)

/-! ## Maps of states -/

/-- A map of states `φ` **carries** one handler to another when every query, read through `φ`,
is the other handler's query from the image state. -/
def Carries {σ' : Type} (impl : QueryImpl spec (StateT σ ProbComp))
    (impl' : QueryImpl spec (StateT σ' ProbComp)) (φ : σ → σ') : Prop :=
  ∀ t s, Prod.map id φ <$> (impl t).run s = (impl' t).run (φ s)

/-- **A map of states that carries the queries carries every computation.** -/
theorem Carries.map_run_simulateQ {σ' α : Type} {impl' : QueryImpl spec (StateT σ' ProbComp)}
    {φ : σ → σ'} (h : Carries impl impl' φ) (oa : OracleComp spec α) (s : σ) :
    Prod.map id φ <$> (simulateQ impl oa).run s = (simulateQ impl' oa).run (φ s) := by
  induction oa using OracleComp.inductionOn generalizing s with
  | pure a => simp
  | query_bind t k ih =>
    simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind, map_bind, ← h t s,
      bind_map_left]
    exact bind_congr fun z ↦ ih z.1 z.2

/-- A map of states that carries the queries leaves every computation's output unchanged. -/
theorem Carries.run'_simulateQ {σ' α : Type} {impl' : QueryImpl spec (StateT σ' ProbComp)}
    {φ : σ → σ'} (h : Carries impl impl' φ) (oa : OracleComp spec α) (s : σ) :
    (simulateQ impl oa).run' s = (simulateQ impl' oa).run' (φ s) := by
  simp only [StateT.run'_eq, ← h.map_run_simulateQ oa s, Functor.map_map, Prod.map_fst, id_eq]

/-- A map of states that carries a handler carries it beside uniform sampling. -/
theorem Carries.addUnif {σ' : Type} {impl' : QueryImpl spec (StateT σ' ProbComp)} {φ : σ → σ'}
    (h : Carries impl impl' φ) :
    Carries ((QueryImpl.ofLift unifSpec ProbComp).liftTarget (StateT σ ProbComp) + impl)
      ((QueryImpl.ofLift unifSpec ProbComp).liftTarget (StateT σ' ProbComp) + impl') φ := by
  rintro (n | t) s
  · simp [QueryImpl.liftTarget_apply, StateT.run_monadLift]
  · exact h t s

/-- A map of states that carries the second of two handlers side by side carries the pair, with
the first state kept. -/
theorem Carries.parallelStateT_right {ι₁ σ₁ σ' : Type} {spec₁ : OracleSpec.{0, 0} ι₁}
    (impl₁ : QueryImpl spec₁ (StateT σ₁ ProbComp)) {impl' : QueryImpl spec (StateT σ' ProbComp)}
    {φ : σ → σ'} (h : Carries impl impl' φ) :
    Carries (impl₁.parallelStateT impl) (impl₁.parallelStateT impl') (Prod.map id φ) := by
  rintro (t | t) ⟨s₁, s⟩
  · simp only [QueryImpl.parallelStateT_apply, StateT.run_mk, Prod.map_apply, id_eq,
      Functor.map_map]
    rfl
  · simp only [QueryImpl.parallelStateT_apply, StateT.run_mk, Prod.map_apply, id_eq, ← h t s,
      Functor.map_map]
    rfl

end Assay.RandomOracle
