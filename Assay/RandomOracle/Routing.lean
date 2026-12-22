/-
  Assay - machine-checked cryptographic reference specifications
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/hatter6822/Orbcrypt/blob/main/LICENSE
-/

module
public import VCVio.OracleComp.QueryTracking.RandomOracle.Simulation
public import VCVio.OracleComp.QueryTracking.RandomOracle.GraphGameTrace
public import VCVio.OracleComp.SimSemantics.StateT.Measure
public import VCVio.OracleComp.Constructions.SampleableType.Measure

/-!
# Random oracles answered through a stateful router

A reduction that turns an adversary against some random oracles `hs` into one against other
random oracles `ht` answers each query of the adversary itself: it keeps a mirror of the answers
it gave (a cache of `hs`) and private data `τ`, and at a query `t` not answered yet it either
draws the answer itself or asks `ht` at a point `t'` chosen from its state, and reads the answer
back through a bijection. A Fiat–Shamir reduction with an online extractor works so: the point
`t'` holds what the extractor read from the queries made so far.

`routeImpl route record` is that reduction's handler. If each target point determines the query
it was asked for (`decode t' = t`), no target point is asked twice, so every forwarded answer is
fresh, and the run is a random-oracle run of `hs`: the output and the mirror have the joint law
of the adversary's run against `hs` (`evalDist_routeImpl_run`).

## Main definitions

* `Assay.RandomOracle.routeImpl` — the router's handler.
* `Assay.RandomOracle.RouteInv` — the invariant: every cached target point decodes to a
  mirrored query.

## Main results

* `Assay.RandomOracle.evalDist_routeImpl_run` — the router's run, read back through its mirror,
  is a random-oracle run.
* `Assay.RandomOracle.mem_support_routedImpl_run_inr` — one step of the router at a query.
* `Assay.RandomOracle.isQueryBoundP_simulateQ_routeImpl_run` — the router asks the target at
  most as often as the computation asks `hs`.
-/

@[expose] public section

open OracleComp OracleSpec MeasureTheory

namespace Assay.RandomOracle

variable {ι ι' τ : Type} [DecidableEq ι] [DecidableEq ι'] {hs : OracleSpec.{0, 0} ι}
  {ht : OracleSpec.{0, 0} ι'} [∀ t, SampleableType (hs.Range t)]
  [∀ t, SampleableType (ht.Range t)]

variable (hs) in
/-- The router's mirror: the answers it gave, as a cache and as a trace of the fresh queries,
newest first (the state of VCVio's `tracedOracleImpl`). -/
abbrev Mirror : Type := hs.QueryCache × List ((t : ι) × hs.Range t)

/-- **The router's handler.** A uniform-sampling query is passed through. A query `t` of `hs`
already answered is answered from the mirror; otherwise, if `route` names a target point `t'`
with a bijection of answers, the answer is `ht`'s at `t'` read through the bijection, and the
private data becomes `record s t t'`; if not, the answer is drawn uniformly. The answer is
mirrored. -/
noncomputable def routeImpl
    (route : Mirror hs × τ → (t : ι) → Option (Σ t' : ι', ht.Range t' ≃ hs.Range t))
    (record : Mirror hs × τ → ι → ι' → τ) :
    QueryImpl (unifSpec + hs) (StateT (Mirror hs × τ) (OracleComp (unifSpec + ht))) where
  toFun
  | .inl n => liftM (liftM ((unifSpec + ht).query (.inl n)) : OracleComp (unifSpec + ht) _)
  | .inr t => StateT.mk fun s =>
      match s.1.1 t with
      | some u => pure (u, s)
      | none =>
        match route s t with
        | some ⟨t', e⟩ =>
          (fun u' => (e u', ((s.1.1.cacheQuery t (e u'), ⟨t, e u'⟩ :: s.1.2), record s t t'))) <$>
            (liftM ((unifSpec + ht).query (.inr t')) : OracleComp (unifSpec + ht) _)
        | none =>
          (fun u => (u, ((s.1.1.cacheQuery t u, ⟨t, u⟩ :: s.1.2), s.2))) <$>
            (liftComp ($ᵗ hs.Range t : ProbComp _) (unifSpec + ht))

/-- The router's invariant: every cached target point decodes to a query with a mirrored
answer. -/
def RouteInv (decode : ι' → ι) (s : (Mirror hs × τ) × ht.QueryCache) : Prop :=
  ∀ t', (s.2 t').isSome → (s.1.1.1 (decode t')).isSome

variable (route : Mirror hs × τ → (t : ι) → Option (Σ t' : ι', ht.Range t' ≃ hs.Range t))
  (record : Mirror hs × τ → ι → ι' → τ) (decode : ι' → ι)

/-- The router and the target's random oracle, as one handler on the pair of states. -/
noncomputable abbrev routedImpl :
    QueryImpl (unifSpec + hs) (StateT ((Mirror hs × τ) × ht.QueryCache) ProbComp) :=
  (ht.romImpl.mapStateTBase (routeImpl route record)).flattenStateT

theorem routedImpl_run (t : (unifSpec + hs).Domain) (s : (Mirror hs × τ) × ht.QueryCache) :
    ((routedImpl route record) t).run s =
      (fun y => (y.1.1, (y.1.2, y.2))) <$>
        (simulateQ ht.romImpl (((routeImpl route record) t).run s.1)).run s.2 :=
  rfl

/-- One step of the router, read back through its mirror, is a step of `hs`'s traced random
oracle. -/
theorem routedImpl_step
    (hdec : ∀ s t t' e, route s t = some ⟨t', e⟩ → decode t' = t)
    (t : (unifSpec + hs).Domain) (s : (Mirror hs × τ) × ht.QueryCache)
    (hs₀ : RouteInv decode s) :
    ((routedImpl route record) t).run s >>= (fun z => (pure z.2.1.1 : ProbComp _) >>=
        fun s' => pure (z.1, s')) =ᵈ
      (pure s.1.1 : ProbComp _) >>= fun s' => (tracedOracleImpl hs t).run s' := by
  obtain ⟨⟨⟨c, tr⟩, x⟩, tc⟩ := s
  simp only [pure_bind, routedImpl_run, bind_map_left]
  rcases t with n | t
  · -- Uniform sampling passes through and changes no state.
    simp only [routeImpl, tracedOracleImpl_run_inl]
    simp [StateT.run_monadLift, unifFwdImpl, Functor.map_map]
  · simp only [routeImpl, StateT.run_mk, tracedOracleImpl_run_inr]
    cases hc : c t with
    | some u =>
      simp
    | none =>
      cases hr : route ((c, tr), x) t with
      | none =>
        simp [OracleSpec.simulateQ_romImpl_liftM_run, Functor.map_map]
      | some r =>
        obtain ⟨t', e⟩ := r
        have hfresh : tc t' = none := by
          cases h : tc t' with
          | none => rfl
          | some _ =>
            have := hs₀ t' (by simp [h])
            rw [hdec _ _ _ _ hr, hc] at this
            simp at this
        simp
        simp [hfresh, Functor.map_map]
        have hu := SampleableType.map_uniformSample_evalDistEq_of_bijective e.bijective
        simpa [Functor.map_map] using
          hu.map_congr fun a => (a, (c.cacheQuery t a, (⟨t, a⟩ : (t : ι) × hs.Range t) :: tr))

/-- The router keeps its invariant. -/
theorem preservesInv_routedImpl
    (hdec : ∀ s t t' e, route s t = some ⟨t', e⟩ → decode t' = t) :
    QueryImpl.PreservesInv (routedImpl route record) (RouteInv decode) := by
  intro t s hs₀ z hz
  obtain ⟨⟨⟨c, tr⟩, x⟩, tc⟩ := s
  rw [routedImpl_run, support_map] at hz
  obtain ⟨y, hy, rfl⟩ := hz
  rcases t with n | t
  · simp only [routeImpl, StateT.run_monadLift] at hy
    simp [unifFwdImpl] at hy
    obtain ⟨a, rfl⟩ := hy
    exact hs₀
  · simp only [routeImpl, StateT.run_mk] at hy
    cases hc : c t with
    | some u =>
      simp [hc] at hy
      subst hy
      exact hs₀
    | none =>
      cases hr : route ((c, tr), x) t with
      | none =>
        simp [hc, hr, OracleSpec.simulateQ_romImpl_liftM_run] at hy
        obtain ⟨u, rfl⟩ := hy
        intro q hq
        exact (QueryCache.isSome_cacheQuery_apply_iff _ _).2 (Or.inr (hs₀ q hq))
      | some r =>
        obtain ⟨t', e⟩ := r
        have hfresh : tc t' = none := by
          cases h : tc t' with
          | none => rfl
          | some _ =>
            have := hs₀ t' (by simp [h])
            rw [hdec _ _ _ _ hr, hc] at this
            simp at this
        simp [hc, hr, hfresh] at hy
        obtain ⟨a, rfl⟩ := hy
        intro q hq
        refine (QueryCache.isSome_cacheQuery_apply_iff _ _).2 ?_
        rcases (QueryCache.isSome_cacheQuery_apply_iff _ _).1 hq with rfl | hq
        · exact Or.inl (hdec _ _ _ _ hr)
        · exact Or.inr (hs₀ q hq)

/-- A uniform-sampling step of the router changes no state. -/
theorem mem_support_routedImpl_run_inl (n : unifSpec.Domain)
    (s : (Mirror hs × τ) × ht.QueryCache) {z : unifSpec.Range n × ((Mirror hs × τ) × ht.QueryCache)}
    (hz : z ∈ support (((routedImpl route record) (.inl n)).run s)) : z.2 = s := by
  obtain ⟨⟨⟨c, tr⟩, x⟩, tc⟩ := s
  rw [routedImpl_run, support_map] at hz
  obtain ⟨y, hy, rfl⟩ := hz
  simp only [routeImpl, StateT.run_monadLift] at hy
  simp [unifFwdImpl] at hy
  obtain ⟨a, rfl⟩ := hy
  rfl

omit [∀ t, SampleableType (hs.Range t)] in
/-- A trace that holds exactly the cached queries keeps doing so when an uncached query is cached
and traced. -/
theorem mem_cons_iff_cacheQuery {c : hs.QueryCache} {tr : List ((t : ι) × hs.Range t)}
    (h : ∀ t (y : hs.Range t), (⟨t, y⟩ : (t : ι) × hs.Range t) ∈ tr ↔ c t = some y) {t : ι}
    (hc : c t = none) (u : hs.Range t) (t' : ι) (y : hs.Range t') :
    (⟨t', y⟩ : (t : ι) × hs.Range t) ∈ (⟨t, u⟩ :: tr) ↔ c.cacheQuery t u t' = some y := by
  by_cases ht : t' = t
  · subst ht
    simp only [List.mem_cons, Sigma.mk.injEq, heq_eq_eq, true_and, QueryCache.cacheQuery_self,
      Option.some.injEq, h, hc, reduceCtorEq, or_false]
    exact eq_comm
  · rw [QueryCache.cacheQuery_of_ne _ _ ht, List.mem_cons, h]
    simp [ht]

/-- **The router caches its answers in its mirror**: after a query of `hs`, its answer is
mirrored, and every mirrored answer stays. -/
theorem mem_support_routedImpl_run_inr_mirror (t : ι) (s : (Mirror hs × τ) × ht.QueryCache)
    {z : hs.Range t × ((Mirror hs × τ) × ht.QueryCache)}
    (hz : z ∈ support (((routedImpl route record) (.inr t)).run s)) :
    z.2.1.1.1 t = some z.1 ∧
      ∀ t' (y : hs.Range t'), s.1.1.1 t' = some y → z.2.1.1.1 t' = some y := by
  obtain ⟨⟨⟨c, tr⟩, x⟩, tc⟩ := s
  rw [routedImpl_run, support_map] at hz
  obtain ⟨y, hy, rfl⟩ := hz
  simp only [routeImpl, StateT.run_mk] at hy
  have hext : ∀ (u : hs.Range t), c t = none → ∀ t' (y' : hs.Range t'), c t' = some y' →
      c.cacheQuery t u t' = some y' := fun u hc t' y' h' => by
    by_cases ht : t' = t
    · subst ht; rw [hc] at h'; cases h'
    · rw [QueryCache.cacheQuery_of_ne _ _ ht]; exact h'
  cases hc : c t with
  | some u =>
    simp [hc] at hy
    subst hy
    exact ⟨hc, fun _ _ h => h⟩
  | none =>
    cases hr : route ((c, tr), x) t with
    | none =>
      simp only [hc, hr] at hy
      simp only [simulateQ_map, StateT.run_map, support_map, Set.mem_image] at hy
      obtain ⟨⟨u, c'⟩, -, rfl⟩ := hy
      exact ⟨by simp, hext u hc⟩
    | some r =>
      obtain ⟨t', e⟩ := r
      simp only [hc, hr] at hy
      simp only [simulateQ_map, StateT.run_map, support_map, Set.mem_image] at hy
      obtain ⟨⟨u, c'⟩, -, rfl⟩ := hy
      exact ⟨by simp, hext (e u) hc⟩

/-- A run of the router only adds to its mirror. -/
theorem mirror_le_of_mem_support_routedImpl {α : Type} (oa : OracleComp (unifSpec + hs) α)
    (s : (Mirror hs × τ) × ht.QueryCache) {z : α × ((Mirror hs × τ) × ht.QueryCache)}
    (hz : z ∈ support ((simulateQ (routedImpl route record) oa).run s)) :
    ∀ t' (y : hs.Range t'), s.1.1.1 t' = some y → z.2.1.1.1 t' = some y := by
  refine simulateQ_run_preservesInv _
    (fun s' : (Mirror hs × τ) × ht.QueryCache =>
      ∀ t' (y : hs.Range t'), s.1.1.1 t' = some y → s'.1.1.1 t' = some y) ?_ oa s
    (fun _ _ h => h) z hz
  rintro (n | t) s' hs' w hw
  · rw [mem_support_routedImpl_run_inl route record n s' hw]
    exact hs'
  · exact fun t' y h => (mem_support_routedImpl_run_inr_mirror route record t s' hw).2 t' y
      (hs' t' y h)

/-- **One step of the router at a query of `hs`**: the mirrored answer, if there is one, with the
state unchanged; otherwise the answer is mirrored and, if the query is routed to a target point,
cached there through the bijection (a fresh point, under the invariant) and recorded. -/
theorem mem_support_routedImpl_run_inr
    (hdec : ∀ s t t' e, route s t = some ⟨t', e⟩ → decode t' = t) (t : ι)
    (s : (Mirror hs × τ) × ht.QueryCache) (hs₀ : RouteInv decode s)
    {z : hs.Range t × ((Mirror hs × τ) × ht.QueryCache)}
    (hz : z ∈ support (((routedImpl route record) (.inr t)).run s)) :
    (s.1.1.1 t = some z.1 ∧ z.2 = s) ∨
      (s.1.1.1 t = none ∧ ∃ t' e, route s.1 t = some ⟨t', e⟩ ∧ s.2 t' = none ∧
        z.2 = (((s.1.1.1.cacheQuery t z.1, ⟨t, z.1⟩ :: s.1.1.2), record s.1 t t'),
          s.2.cacheQuery t' (e.symm z.1))) ∨
      (s.1.1.1 t = none ∧ route s.1 t = none ∧
        z.2 = (((s.1.1.1.cacheQuery t z.1, ⟨t, z.1⟩ :: s.1.1.2), s.1.2), s.2)) := by
  obtain ⟨⟨⟨c, tr⟩, x⟩, tc⟩ := s
  rw [routedImpl_run, support_map] at hz
  obtain ⟨y, hy, rfl⟩ := hz
  simp only [routeImpl, StateT.run_mk] at hy
  cases hc : c t with
  | some u =>
    simp [hc] at hy
    subst hy
    exact Or.inl ⟨rfl, rfl⟩
  | none =>
    cases hr : route ((c, tr), x) t with
    | none =>
      simp [hc, hr, OracleSpec.simulateQ_romImpl_liftM_run] at hy
      obtain ⟨u, rfl⟩ := hy
      exact Or.inr (Or.inr ⟨rfl, rfl, rfl⟩)
    | some r =>
      obtain ⟨t', e⟩ := r
      have hfresh : tc t' = none := by
        cases h : tc t' with
        | none => rfl
        | some _ =>
          have := hs₀ t' (by simp [h])
          rw [hdec _ _ _ _ hr, hc] at this
          simp at this
      simp [hc, hr, hfresh] at hy
      obtain ⟨a, rfl⟩ := hy
      exact Or.inr (Or.inl ⟨rfl, t', e, rfl, hfresh, by simp⟩)

/-- **A router whose target points decode to their queries is a random oracle.** Run against
`ht`'s random oracle from a state satisfying the invariant, the router's output and mirror have
the joint law of the computation's run against `hs`'s traced random oracle from the mirror. -/
theorem evalDist_routeImpl_run
    (hdec : ∀ s t t' e, route s t = some ⟨t', e⟩ → decode t' = t) {α : Type}
    (oa : OracleComp (unifSpec + hs) α) (s₀ : Mirror hs × τ) (c₀ : ht.QueryCache)
    (h₀ : RouteInv decode (s₀, c₀)) :
    (fun z => (z.1.1, z.1.2.1)) <$>
        (simulateQ ht.romImpl ((simulateQ (routeImpl route record) oa).run s₀)).run c₀ =ᵈ
      (simulateQ (tracedOracleImpl hs) oa).run s₀.1 := by
  -- Flatten the two states, then intertwine the router with `hs`'s random oracle through the
  -- mirror, step by step (`routedImpl_step`).
  let : MeasurableSpace (α × Mirror hs) := ⊤
  rw [OracleComp.simulateQ_mapStateTBase_run_eq_map_flattenStateT, Functor.map_map]
  have hstep : QueryImpl.IntertwinesOn (RouteInv decode)
      (fun s => (pure s.1.1 : ProbComp (Mirror hs))) (routedImpl route record)
        (tracedOracleImpl hs) :=
    QueryImpl.IntertwinesOn.of_evalDistEq fun t s hs₀ =>
      routedImpl_step route record decode hdec t s hs₀
  have := hstep.evalDist_simulateQ_run (preservesInv_routedImpl route record decode hdec) oa
    (s₀, c₀) h₀ fun a s => (pure (a, s) : ProbComp _)
  simp only [pure_bind, Prod.mk.eta, bind_pure] at this
  refine EvalDistEq.of_evalDist_eq ?_
  rw [map_eq_bind_pure_comp]
  exact this

omit [DecidableEq ι'] [∀ t, SampleableType (ht.Range t)] in
/-- **The router asks the target at most once per query**: a step at a query of `hs` makes at
most one query to `ht`, and a uniform draw none. -/
theorem isQueryBoundP_routeImpl_run (t : (unifSpec + hs).Domain) (s : Mirror hs × τ) :
    IsQueryBoundP (((routeImpl route record) t).run s) (fun t => t.isRight = true)
      (if t.isRight = true then 1 else 0) := by
  rcases t with n | t
  · simp only [routeImpl, StateT.run_monadLift, Sum.isRight_inl, Bool.false_eq_true,
      ↓reduceIte]
    simp
  · simp only [routeImpl, StateT.run_mk, Sum.isRight_inr, ↓reduceIte]
    split
    · trivial
    · split
      · rw [isQueryBoundP_map_iff]
        exact (isQueryBoundP_query_iff _ _ _).2 fun _ => Nat.one_pos
      · rw [isQueryBoundP_map_iff]
        exact (isQueryBoundP_liftM_isRight _).mono (Nat.zero_le _)

omit [DecidableEq ι'] [∀ t, SampleableType (ht.Range t)] in
/-- A run through the router makes at most as many queries to `ht` as the computation makes to
`hs`. -/
theorem isQueryBoundP_simulateQ_routeImpl_run {α : Type} {oa : OracleComp (unifSpec + hs) α}
    {n : ℕ} (h : IsQueryBoundP oa (fun t => t.isRight = true) n) (s : Mirror hs × τ) :
    IsQueryBoundP ((simulateQ (routeImpl route record) oa).run s) (fun t => t.isRight = true) n :=
  IsQueryBoundP.simulateQ_run_StateT_of_step h
    (fun t s => isQueryBoundP_routeImpl_run route record t s) s

end Assay.RandomOracle
