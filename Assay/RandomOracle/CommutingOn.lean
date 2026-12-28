/-
  Assay - machine-checked cryptographic reference specifications
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/hatter6822/Orbcrypt/blob/main/LICENSE
-/

module

public import Assay.RandomOracle.Commuting

/-!
# Queries that commute in pairs

Some handlers commute only for some pairs of queries: a random oracle whose answers at a few
points are sampled afresh and written over its cache commutes for two queries at different
points, or at an unprogrammed point, but not for two programmed queries at one point. A relation
`C` on queries says which pairs commute (`CommutesOn`). If every query of one computation is in
`P`, every query of another is in `Q`, and `C` holds on `P × Q`, the two computations commute
(`CommutesOn.simulateQ_run_bind_simulateQ_run_swap`).

A map of states `φ` carries the queries in `P` when running such a query and then applying `φ`
is running it from the mapped state (`CarriesOn`); it then carries every computation asking only
those queries (`CarriesOn.map_run_simulateQ`). Writing a value over a cache entry carries every
query away from that entry, so a cache write moves across such a computation.

## Main definitions

* `Assay.RandomOracle.CommutesOn` — the pairs of queries in `C` commute.
* `Assay.RandomOracle.CarriesOn` — a map of states carries the queries in `P`.
* `Assay.RandomOracle.resampleOracle` — the random oracle with some points answered by fresh draws
  written over the cache.

## Main statements

* `Assay.RandomOracle.CommutesOn.run_bind_simulateQ_run_swap` — a query commutes with a
  computation all of whose queries commute with it.
* `Assay.RandomOracle.CommutesOn.simulateQ_run_bind_simulateQ_run_swap` — two computations
  commute.
* `Assay.RandomOracle.Commutes.commutesOn` — a commuting handler commutes on every relation.
* `Assay.RandomOracle.CommutesOn.addUnif`, `CommutesOn.parallelStateT` — uniform draws beside a
  handler, and two handlers side by side.
* `Assay.RandomOracle.CarriesOn.map_run_simulateQ` — a map carrying the queries in `P` carries a
  computation asking only them; `CarriesOn.addUnif`, `CarriesOn.parallelStateT_left`.
* `Assay.RandomOracle.commutesOn_resampleOracle` — resampled queries commute at different points
  or at two unresampled points.
* `Assay.RandomOracle.carriesOn_resampleOracle_cacheQuery` — a cache write carries the queries
  away from its entry.
* `Assay.RandomOracle.evalDist_run_bind_liftM_swap` — a draw that ignores the state moves to the
  front of a stateful run, in distribution; `evalDist_run_bind_congr`.
-/

@[expose] public section

open OracleComp OracleSpec MeasureTheory

namespace Assay.RandomOracle

variable {ι σ : Type} {spec : OracleSpec.{0, 0} ι}

/-- A handler's queries **commute on** `C`: two queries `t`, `t'` with `C t t'`, in either order,
give their answers and the final state the same joint law. -/
def CommutesOn (impl : QueryImpl spec (StateT σ ProbComp)) (C : ι → ι → Prop) : Prop :=
  ∀ (t t' : spec.Domain), C t t' → ∀ (s : σ) {γ : Type} [MeasurableSpace γ]
    (f : spec.Range t → spec.Range t' → σ → ProbComp γ),
    𝒟[(impl t).run s >>= fun z ↦ (impl t').run z.2 >>= fun y ↦ f z.1 y.1 y.2] =
      𝒟[(impl t').run s >>= fun y ↦ (impl t).run y.2 >>= fun z ↦ f z.1 y.1 z.2]

variable {impl : QueryImpl spec (StateT σ ProbComp)} {C : ι → ι → Prop}

/-- A commuting handler commutes on every relation. -/
theorem Commutes.commutesOn (h : Commutes impl) (C : ι → ι → Prop) : CommutesOn impl C :=
  fun t t' _ s _ _ f ↦ h t t' s f

/-- A computation's queries are all in `P`: it makes no query outside `P`. -/
theorem isQueryBoundP_query_bind_of_not_zero {P : ι → Prop} [DecidablePred P] {α : Type}
    {t : ι} {k : spec.Range t → OracleComp spec α}
    (h : IsQueryBoundP (liftM (spec.query t) >>= k) (fun t ↦ ¬P t) 0) :
    P t ∧ ∀ u, IsQueryBoundP (k u) (fun t ↦ ¬P t) 0 := by
  rw [isQueryBoundP_query_bind_iff] at h
  refine ⟨by simpa using h.1, fun u ↦ by simpa using h.2 u⟩

/-- **A query commutes with a computation** whose queries all commute with it: if `C t t'` for
every `t'` in `Q` and the computation asks only queries in `Q`, the answer, the output and the
final state have the same joint law in either order. -/
theorem CommutesOn.run_bind_simulateQ_run_swap (h : CommutesOn impl C) {α γ : Type}
    [MeasurableSpace γ] (t : spec.Domain) {Q : ι → Prop} [DecidablePred Q]
    (hQ : ∀ t', Q t' → C t t') (oa : OracleComp spec α)
    (hoa : IsQueryBoundP oa (fun t ↦ ¬Q t) 0) (s : σ)
    (f : spec.Range t → α → σ → ProbComp γ) :
    𝒟[(impl t).run s >>= fun z ↦ (simulateQ impl oa).run z.2 >>= fun w ↦ f z.1 w.1 w.2] =
      𝒟[(simulateQ impl oa).run s >>= fun w ↦ (impl t).run w.2 >>= fun z ↦ f z.1 w.1 z.2] := by
  -- Move the query past the computation's queries one at a time.
  induction oa using OracleComp.inductionOn generalizing s with
  | pure a => simp only [simulateQ_pure, StateT.run_pure, pure_bind]
  | query_bind t' k ih =>
    obtain ⟨ht', hk⟩ := isQueryBoundP_query_bind_of_not_zero hoa
    simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind, bind_assoc]
    rw [h t t' (hQ t' ht') s fun u u' c ↦ (simulateQ impl (k u')).run c >>= fun w ↦ f u w.1 w.2]
    exact evalDist_bind_congr_of_support _ _ _ fun y _ ↦ ih y.1 (hk y.1) y.2

/-- **Two computations commute** when each query of the first (in `P`) commutes with each query
of the second (in `Q`): their outputs and the final state have the same joint law in either
order. -/
theorem CommutesOn.simulateQ_run_bind_simulateQ_run_swap (h : CommutesOn impl C)
    {α β γ : Type} [MeasurableSpace γ] {P Q : ι → Prop} [DecidablePred P] [DecidablePred Q]
    (hPQ : ∀ t t', P t → Q t' → C t t') (oa : OracleComp spec α) (ob : OracleComp spec β)
    (hoa : IsQueryBoundP oa (fun t ↦ ¬P t) 0) (hob : IsQueryBoundP ob (fun t ↦ ¬Q t) 0) (s : σ)
    (f : α → β → σ → ProbComp γ) :
    𝒟[(simulateQ impl oa).run s >>= fun w ↦ (simulateQ impl ob).run w.2 >>= fun v ↦
        f w.1 v.1 v.2] =
      𝒟[(simulateQ impl ob).run s >>= fun v ↦ (simulateQ impl oa).run v.2 >>= fun w ↦
        f w.1 v.1 w.2] := by
  -- Move the first computation's queries past the second one at a time.
  induction oa using OracleComp.inductionOn generalizing s with
  | pure a => simp only [simulateQ_pure, StateT.run_pure, pure_bind]
  | query_bind t k ih =>
    obtain ⟨ht, hk⟩ := isQueryBoundP_query_bind_of_not_zero hoa
    simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind, bind_assoc]
    rw [← h.run_bind_simulateQ_run_swap t (fun t' ht' ↦ hPQ t t' ht ht') ob hob s
      fun u b c ↦ (simulateQ impl (k u)).run c >>= fun w ↦ f w.1 b w.2]
    exact evalDist_bind_congr_of_support _ _ _ fun z _ ↦ ih z.1 (hk z.1) z.2

/-! ## Composite handlers -/

/-- The relation on the queries of `unifSpec + spec` that relates every pair with a uniform
draw, and two queries to `spec` by `C`. -/
def liftUnifRel (C : ι → ι → Prop) : ℕ ⊕ ι → ℕ ⊕ ι → Prop
  | .inr t, .inr t' => C t t'
  | _, _ => True

/-- **Uniform sampling beside a handler commuting on `C`** commutes on `liftUnifRel C`: a draw
leaves the state alone, so it commutes with every query. -/
theorem CommutesOn.addUnif (h : CommutesOn impl C) :
    CommutesOn ((QueryImpl.ofLift unifSpec ProbComp).liftTarget (StateT σ ProbComp) + impl)
      (liftUnifRel C) := by
  rintro (n | t) (n' | t') hC s γ _ f
  all_goals
    simp only [QueryImpl.add_apply_inl, QueryImpl.add_apply_inr, QueryImpl.liftTarget_apply,
      StateT.run_monadLift, QueryImpl.ofLift_apply, monadLift_self, bind_assoc,
      pure_bind]
  · exact evalDist_bind_bind_swap _ _ _
  · exact evalDist_bind_bind_swap _ _ _
  · exact evalDist_bind_bind_swap _ _ _
  · exact h t t' hC s f

/-- The relation on the queries of `spec + spec'` given by `C` on `spec`, by `C'` on `spec'`,
and relating every query of one with every query of the other. -/
def sumRel {ι' : Type} (C : ι → ι → Prop) (C' : ι' → ι' → Prop) : ι ⊕ ι' → ι ⊕ ι' → Prop
  | .inl t, .inl t' => C t t'
  | .inr t, .inr t' => C' t t'
  | _, _ => True

/-- **Two handlers side by side**, commuting on `C` and on `C'`, commute on `sumRel C C'`:
queries to different summands change different components. -/
theorem CommutesOn.parallelStateT {ι' σ' : Type} {spec' : OracleSpec.{0, 0} ι'}
    {impl' : QueryImpl spec' (StateT σ' ProbComp)} {C' : ι' → ι' → Prop} (h : CommutesOn impl C)
    (h' : CommutesOn impl' C') : CommutesOn (impl.parallelStateT impl') (sumRel C C') := by
  rintro (t | t) (t' | t') hC ⟨s, s'⟩ γ _ f
  all_goals simp only [QueryImpl.parallelStateT_apply, StateT.run_mk, bind_map_left,
    Prod.map_fst, Prod.map_snd, id_eq]
  · exact h t t' hC s fun u u' c ↦ f u u' (c, s')
  · exact evalDist_bind_bind_swap _ _ _
  · exact evalDist_bind_bind_swap _ _ _
  · exact h' t t' hC s' fun u u' c ↦ f u u' (s, c)

/-- Every handler commutes on the empty relation. -/
theorem commutesOn_bot (impl : QueryImpl spec (StateT σ ProbComp)) :
    CommutesOn impl fun _ _ => False :=
  fun _ _ h => h.elim

/-! ## Maps of states that carry some queries -/

/-- A map of states `φ` **carries** the queries in `P` from one handler to another: each such
query, read through `φ`, is the other handler's query from the image state. -/
def CarriesOn {σ' : Type} (impl : QueryImpl spec (StateT σ ProbComp))
    (impl' : QueryImpl spec (StateT σ' ProbComp)) (φ : σ → σ') (P : ι → Prop) : Prop :=
  ∀ t, P t → ∀ s, Prod.map id φ <$> (impl t).run s = (impl' t).run (φ s)

/-- **A map of states that carries the queries in `P`** carries every computation whose queries
are all in `P`. -/
theorem CarriesOn.map_run_simulateQ {σ' α : Type} {impl' : QueryImpl spec (StateT σ' ProbComp)}
    {φ : σ → σ'} {P : ι → Prop} [DecidablePred P] (h : CarriesOn impl impl' φ P)
    (oa : OracleComp spec α) (hoa : IsQueryBoundP oa (fun t ↦ ¬P t) 0) (s : σ) :
    Prod.map id φ <$> (simulateQ impl oa).run s = (simulateQ impl' oa).run (φ s) := by
  -- One query at a time, each in `P`.
  induction oa using OracleComp.inductionOn generalizing s with
  | pure a => simp
  | query_bind t k ih =>
    obtain ⟨ht, hk⟩ := isQueryBoundP_query_bind_of_not_zero hoa
    simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind, map_bind, ← h t ht s,
      bind_map_left]
    exact bind_congr fun z ↦ ih z.1 (hk z.1) z.2

/-- A map of states that carries some queries of a handler carries them beside uniform
sampling, together with every draw. -/
theorem CarriesOn.addUnif {σ' : Type} {impl' : QueryImpl spec (StateT σ' ProbComp)}
    {φ : σ → σ'} {P : ι → Prop} (h : CarriesOn impl impl' φ P) :
    CarriesOn ((QueryImpl.ofLift unifSpec ProbComp).liftTarget (StateT σ ProbComp) + impl)
      ((QueryImpl.ofLift unifSpec ProbComp).liftTarget (StateT σ' ProbComp) + impl') φ
      (Sum.elim (fun _ ↦ True) P) := by
  rintro (n | t) ht s
  · simp [QueryImpl.liftTarget_apply, StateT.run_monadLift]
  · exact h t ht s

/-- A map of states that carries some queries of the first of two handlers side by side carries
them, together with every query of the second, with the second state kept. -/
theorem CarriesOn.parallelStateT_left {ι₁ σ₁ σ' : Type} {spec₁ : OracleSpec.{0, 0} ι₁}
    (impl₁ : QueryImpl spec₁ (StateT σ₁ ProbComp)) {impl' : QueryImpl spec (StateT σ' ProbComp)}
    {φ : σ → σ'} {P : ι → Prop} (h : CarriesOn impl impl' φ P) :
    CarriesOn (impl.parallelStateT impl₁) (impl'.parallelStateT impl₁) (Prod.map φ id)
      (Sum.elim P fun _ ↦ True) := by
  rintro (t | t) ht ⟨s, s₁⟩
  · simp only [QueryImpl.parallelStateT_apply, StateT.run_mk, Prod.map_apply, id_eq, ← h t ht s,
      Functor.map_map]
    rfl
  · simp only [QueryImpl.parallelStateT_apply, StateT.run_mk, Prod.map_apply, id_eq,
      Functor.map_map]
    rfl

/-! ## A random oracle with resampled points -/

section Resample

variable {ι₀ : Type} [DecidableEq ι₀] {spec₀ : OracleSpec.{0, 0} ι₀}
  [∀ t : spec₀.Domain, SampleableType (spec₀.Range t)]

/-- **The random oracle with the points of `prog` resampled**: a query at such a point is
answered with a fresh uniform value written over the cache, whatever it held there; the others are
the lazy random oracle. -/
noncomputable def resampleOracle (prog : ι₀ → Bool) :
    QueryImpl spec₀ (StateT spec₀.QueryCache ProbComp) where
  toFun t := if prog t then
      StateT.mk fun c => (fun u => (u, c.cacheQuery t u)) <$> ($ᵗ spec₀.Range t)
    else spec₀.randomOracle t

/-- A resampled query draws a fresh value and writes it over the cache. -/
theorem resampleOracle_apply_of_true {prog : ι₀ → Bool} {t : ι₀}
    (ht : prog t = true) (c : spec₀.QueryCache) :
    (resampleOracle prog t).run c = (fun u => (u, c.cacheQuery t u)) <$> ($ᵗ spec₀.Range t) := by
  simp [resampleOracle, ht]

/-- An unresampled query is the random oracle's. -/
theorem resampleOracle_apply_of_false {prog : ι₀ → Bool} {t : ι₀} (ht : prog t = false) :
    resampleOracle prog t = spec₀.randomOracle t := by
  simp [resampleOracle, ht]

/-- A resampled query and a random-oracle query at another point commute. -/
theorem resample_randomOracle_swap {γ : Type} [MeasurableSpace γ] {t t' : ι₀} (htt : t ≠ t')
    (c : spec₀.QueryCache) (f : spec₀.Range t → spec₀.Range t' → spec₀.QueryCache → ProbComp γ) :
    𝒟[($ᵗ spec₀.Range t) >>= fun a ↦
        (spec₀.randomOracle t').run (c.cacheQuery t a) >>= fun y ↦ f a y.1 y.2] =
      𝒟[(spec₀.randomOracle t').run c >>= fun y ↦
        ($ᵗ spec₀.Range t) >>= fun a ↦ f a y.1 (y.2.cacheQuery t a)] := by
  -- The resampled point is not `t'`, so the random oracle reads the same cache entry.
  cases ht' : c t' with
  | some v =>
    have h' : ∀ a, (c.cacheQuery t a) t' = some v := fun a ↦
      (QueryCache.cacheQuery_of_ne _ _ (Ne.symm htt)).trans ht'
    simp only [QueryImpl.withCaching_run_some _ (h' _), QueryImpl.withCaching_run_some _ ht',
      pure_bind]
  | none =>
    have h' : ∀ a, (c.cacheQuery t a) t' = none := fun a ↦
      (QueryCache.cacheQuery_of_ne _ _ (Ne.symm htt)).trans ht'
    simp only [QueryImpl.withCaching_run_none _ (h' _), QueryImpl.withCaching_run_none _ ht',
      bind_map_left, uniformSampleImpl_apply]
    rw [OracleComp.evalDist_bind_bind_swap]
    simp only [QueryCache.cacheQuery_comm _ htt]

/-- **The resampling oracle commutes** for two queries at different points, and for two
unresampled queries. -/
theorem commutesOn_resampleOracle (prog : ι₀ → Bool) :
    CommutesOn (resampleOracle (spec₀ := spec₀) prog)
      (fun t t' => t ≠ t' ∨ (prog t = false ∧ prog t' = false)) := by
  intro t t' hC s γ _ f
  cases hp : prog t <;> cases hp' : prog t'
  · rw [resampleOracle_apply_of_false hp, resampleOracle_apply_of_false hp']
    exact randomOracle.evalDist_run_bind_run_swap t t' s f
  · have htt : t ≠ t' := by rcases hC with h | h; exacts [h, by simp_all]
    simp only [resampleOracle_apply_of_false hp, resampleOracle_apply_of_true hp', bind_map_left]
    exact (resample_randomOracle_swap (Ne.symm htt) s fun a y c ↦ f y a c).symm
  · have htt : t ≠ t' := by rcases hC with h | h; exacts [h, by simp_all]
    simp only [resampleOracle_apply_of_true hp, resampleOracle_apply_of_false hp', bind_map_left]
    exact resample_randomOracle_swap htt s f
  · have htt : t ≠ t' := by rcases hC with h | h; exacts [h, by simp_all]
    simp only [resampleOracle_apply_of_true hp, resampleOracle_apply_of_true hp', bind_map_left]
    rw [OracleComp.evalDist_bind_bind_swap]
    simp only [QueryCache.cacheQuery_comm _ htt]

/-- **A cache write commutes with the resampling oracle's queries elsewhere**: writing `a` at
`q` carries every query at another point. -/
theorem carriesOn_resampleOracle_cacheQuery (prog : ι₀ → Bool) (q : ι₀) (a : spec₀.Range q) :
    CarriesOn (resampleOracle (spec₀ := spec₀) prog) (resampleOracle prog)
      (fun c ↦ c.cacheQuery q a) (· ≠ q) := by
  intro t ht c
  cases hp : prog t
  · simp only [resampleOracle_apply_of_false hp]
    cases hc : c t with
    | some v =>
      have hc' : (c.cacheQuery q a) t = some v := (QueryCache.cacheQuery_of_ne _ _ ht).trans hc
      rw [QueryImpl.withCaching_run_some _ hc, QueryImpl.withCaching_run_some _ hc']
      simp
    | none =>
      have hc' : (c.cacheQuery q a) t = none := (QueryCache.cacheQuery_of_ne _ _ ht).trans hc
      simp only [QueryImpl.withCaching_run_none _ hc, QueryImpl.withCaching_run_none _ hc',
        Functor.map_map, uniformSampleImpl_apply]
      congr 1
      funext u
      simp [QueryCache.cacheQuery_comm _ ht]
  · simp only [resampleOracle_apply_of_true hp, Functor.map_map]
    congr 1
    funext u
    simp [QueryCache.cacheQuery_comm _ ht]

end Resample

/-! ## Runs of computations with a state, in distribution -/

section StateRuns

variable {α β γ : Type}

/-- **Congruence of the continuation, in distribution**: continuations with equal laws at every
intermediate value and state give runs with equal laws. -/
theorem evalDist_run_bind_congr [MeasurableSpace (β × σ)] (m : StateT σ ProbComp α)
    {k k' : α → StateT σ ProbComp β} (h : ∀ a s, 𝒟[(k a).run s] = 𝒟[(k' a).run s]) (s : σ) :
    𝒟[(m >>= k).run s] = 𝒟[(m >>= k').run s] := by
  simp only [StateT.run_bind]
  exact evalDist_bind_congr_of_support _ _ _ fun z _ ↦ h z.1 z.2

/-- **A draw that ignores the state moves to the front, in distribution**: drawing `s₀` after a
computation with a state, or before it, gives runs with the same law. -/
theorem evalDist_run_bind_liftM_swap [MeasurableSpace (γ × σ)] (m : StateT σ ProbComp α)
    (s₀ : ProbComp β) (k : α → β → StateT σ ProbComp γ) (s : σ) :
    𝒟[(m >>= fun x ↦ (liftM s₀ : StateT σ ProbComp β) >>= fun b ↦ k x b).run s] =
      𝒟[((liftM s₀ : StateT σ ProbComp β) >>= fun b ↦ m >>= fun x ↦ k x b).run s] := by
  -- The draw and the run are independent computations of `ProbComp`.
  simp only [StateT.run_bind, liftM, StateT.run_monadLift, monadLift_self, bind_assoc, pure_bind]
  exact OracleComp.evalDist_bind_bind_swap _ _ _

end StateRuns

end Assay.RandomOracle
