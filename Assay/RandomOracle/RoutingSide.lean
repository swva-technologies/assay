/-
  Assay - machine-checked cryptographic reference specifications
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/hatter6822/Orbcrypt/blob/main/LICENSE
-/

module

public import Assay.RandomOracle.Routing

/-!
# A router beside a stateful side oracle

`Assay.RandomOracle.routeImpl` answers random oracles `hs` through other random oracles `ht`. A
scheme can ask more than random oracles: an ideal cipher, for instance, keeps a table of the
permutations it has fixed, and an online extractor may need to read that table, and the order in
which the answers were given, at the moment it routes a query. `routeSideImpl` is the router of
`routeImpl` beside a third family of oracles `hc` answered by a stateful handler `side` on a
state `σ`. The router's state is its mirror, the side state and private data `ρ`; an observer
`obs` writes each fresh answer of `hs` into the side state, so that `σ` can hold one trace of the
answers of both families.

If each target point decodes to the query it was asked for, the router's run, read back through
its mirror and the side state, has the law of the reference handler `sideOracleImpl`: lazily
sampled random oracles `hs`, traced and observed, beside `side` (`evalDist_routeSideImpl_run`).

## Main definitions

* `Assay.RandomOracle.sideOracleImpl` — random oracles `hs` with a mirror and an observer, beside
  the side handler.
* `Assay.RandomOracle.routeSideImpl` — the router beside the side handler.

## Main results

* `Assay.RandomOracle.evalDist_routeSideImpl_run` — the router's run, read back through its
  mirror and side state, is a run of `sideOracleImpl`.
* `Assay.RandomOracle.mem_support_routedSideImpl_run_inr_inl` — one step of the router at a query
  of `hs`.
* `Assay.RandomOracle.isQueryBoundP_simulateQ_routeSideImpl_run` — the router asks the target at
  most as often as the computation asks `hs + hc`.
-/

@[expose] public section

open OracleComp OracleSpec MeasureTheory

namespace Assay.RandomOracle

variable {ι ι' ιc σ ρ : Type} [DecidableEq ι] [DecidableEq ι'] {hs : OracleSpec.{0, 0} ι}
  {ht : OracleSpec.{0, 0} ι'} {hc : OracleSpec.{0, 0} ιc} [∀ t, SampleableType (hs.Range t)]
  [∀ t, SampleableType (ht.Range t)]

variable (side : (t : ιc) → σ → ProbComp (hc.Range t × σ)) (obs : σ → (t : ι) → hs.Range t → σ)

/-- **The reference handler.** A uniform-sampling query is passed through; a query of `hs` is
answered from the mirror, or by a fresh uniform answer that is mirrored and observed into the
side state; a query of `hc` is answered by `side` on the side state. -/
noncomputable def sideOracleImpl :
    QueryImpl (unifSpec + (hs + hc)) (StateT (Mirror hs × σ) ProbComp) where
  toFun
  | .inl n => StateT.mk fun s =>
      (fun u => (u, s)) <$> (liftM (OracleSpec.query n) : ProbComp (unifSpec.Range n))
  | .inr (.inl t) => StateT.mk fun s =>
      match s.1.1 t with
      | some u => pure (u, s)
      | none => (fun u => (u, ((s.1.1.cacheQuery t u, ⟨t, u⟩ :: s.1.2), obs s.2 t u))) <$>
          ($ᵗ hs.Range t : ProbComp (hs.Range t))
  | .inr (.inr t) => StateT.mk fun s => (fun z => (z.1, (s.1, z.2))) <$> side t s.2

variable (route : Mirror hs × σ × ρ → (t : ι) → Option (Σ t' : ι', ht.Range t' ≃ hs.Range t))
  (record : Mirror hs × σ × ρ → ι → ι' → ρ)

/-- **The router beside the side handler.** Uniform sampling is passed through. A query of `hs`
is answered as by `routeImpl`, and each fresh answer is also observed into the side state; a query
of `hc` is answered by `side` on the side state, its draws asked as uniform sampling. -/
noncomputable def routeSideImpl :
    QueryImpl (unifSpec + (hs + hc)) (StateT (Mirror hs × σ × ρ) (OracleComp (unifSpec + ht)))
    where
  toFun
  | .inl n => liftM (liftM ((unifSpec + ht).query (.inl n)) : OracleComp (unifSpec + ht) _)
  | .inr (.inl t) => StateT.mk fun s =>
      match s.1.1 t with
      | some u => pure (u, s)
      | none =>
        match route s t with
        | some ⟨t', e⟩ =>
          (fun u' => (e u', ((s.1.1.cacheQuery t (e u'), ⟨t, e u'⟩ :: s.1.2),
              obs s.2.1 t (e u'), record s t t'))) <$>
            (liftM ((unifSpec + ht).query (.inr t')) : OracleComp (unifSpec + ht) _)
        | none =>
          (fun u => (u, ((s.1.1.cacheQuery t u, ⟨t, u⟩ :: s.1.2), obs s.2.1 t u, s.2.2))) <$>
            (liftComp ($ᵗ hs.Range t : ProbComp _) (unifSpec + ht))
  | .inr (.inr t) => StateT.mk fun s =>
      (fun z => (z.1, (s.1, z.2, s.2.2))) <$> liftComp (side t s.2.1) (unifSpec + ht)

/-- The router and the target's random oracle, as one handler on the pair of states. -/
noncomputable abbrev routedSideImpl :
    QueryImpl (unifSpec + (hs + hc)) (StateT ((Mirror hs × σ × ρ) × ht.QueryCache) ProbComp) :=
  (ht.romImpl.mapStateTBase (routeSideImpl side obs route record)).flattenStateT

theorem routedSideImpl_run (t : (unifSpec + (hs + hc)).Domain)
    (s : (Mirror hs × σ × ρ) × ht.QueryCache) :
    ((routedSideImpl side obs route record) t).run s =
      (fun y => (y.1.1, (y.1.2, y.2))) <$>
        (simulateQ ht.romImpl (((routeSideImpl side obs route record) t).run s.1)).run s.2 :=
  rfl

variable (decode : ι' → ι)

/-- **One step of the router beside the side handler**, read back through its mirror and side
state, is a step of the reference handler. -/
theorem routedSideImpl_step
    (hdec : ∀ s t t' e, route s t = some ⟨t', e⟩ → decode t' = t)
    (t : (unifSpec + (hs + hc)).Domain) (s : (Mirror hs × σ × ρ) × ht.QueryCache)
    (hs₀ : RouteInv decode s) :
    ((routedSideImpl side obs route record) t).run s >>= (fun z =>
        (pure (z.2.1.1, z.2.1.2.1) : ProbComp _) >>= fun s' => pure (z.1, s')) =ᵈ
      (pure (s.1.1, s.1.2.1) : ProbComp _) >>= fun s' => (sideOracleImpl side obs t).run s' := by
  obtain ⟨⟨⟨c, tr⟩, x, r⟩, tc⟩ := s
  simp only [pure_bind, routedSideImpl_run, bind_map_left]
  rcases t with n | t | t
  · -- Uniform sampling passes through and changes no state.
    simp only [routeSideImpl, sideOracleImpl, StateT.run_mk]
    simp [StateT.run_monadLift, unifFwdImpl, Functor.map_map]
  · simp only [routeSideImpl, sideOracleImpl, StateT.run_mk]
    cases hc : c t with
    | some u =>
      simp
    | none =>
      cases hr : route ((c, tr), x, r) t with
      | none =>
        simp [OracleSpec.simulateQ_romImpl_liftM_run, Functor.map_map]
      | some w =>
        obtain ⟨t', e⟩ := w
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
          hu.map_congr fun a => (a, ((c.cacheQuery t a, (⟨t, a⟩ : (t : ι) × hs.Range t) :: tr),
            obs x t a))
  · -- The side handler runs on the side state; its draws do not touch the target's cache.
    simp only [routeSideImpl, sideOracleImpl, StateT.run_mk]
    simp [OracleSpec.simulateQ_romImpl_liftM_run, Functor.map_map]

/-- The router beside the side handler keeps the routing invariant. -/
theorem preservesInv_routedSideImpl
    (hdec : ∀ s t t' e, route s t = some ⟨t', e⟩ → decode t' = t) :
    QueryImpl.PreservesInv (routedSideImpl side obs route record) (RouteInv decode) := by
  intro t s hs₀ z hz
  obtain ⟨⟨⟨c, tr⟩, x, r⟩, tc⟩ := s
  rw [routedSideImpl_run, support_map] at hz
  obtain ⟨y, hy, rfl⟩ := hz
  rcases t with n | t | t
  · simp only [routeSideImpl, StateT.run_monadLift] at hy
    simp [unifFwdImpl] at hy
    obtain ⟨a, rfl⟩ := hy
    exact hs₀
  · simp only [routeSideImpl, StateT.run_mk] at hy
    cases hc : c t with
    | some u =>
      simp [hc] at hy
      subst hy
      exact hs₀
    | none =>
      cases hr : route ((c, tr), x, r) t with
      | none =>
        simp [hc, hr, OracleSpec.simulateQ_romImpl_liftM_run] at hy
        obtain ⟨u, rfl⟩ := hy
        intro q hq
        exact (QueryCache.isSome_cacheQuery_apply_iff _ _).2 (Or.inr (hs₀ q hq))
      | some w =>
        obtain ⟨t', e⟩ := w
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
  · simp only [routeSideImpl, StateT.run_mk] at hy
    simp [OracleSpec.simulateQ_romImpl_liftM_run] at hy
    obtain ⟨a, b, -, rfl⟩ := hy
    exact hs₀

/-- **A router beside a side handler, whose target points decode to their queries, is the
reference handler.** Run against `ht`'s random oracle from a state satisfying the invariant, the
router's output, mirror and side state have the joint law of the run of `sideOracleImpl` from
its mirror and side state. -/
theorem evalDist_routeSideImpl_run
    (hdec : ∀ s t t' e, route s t = some ⟨t', e⟩ → decode t' = t) {α : Type}
    (oa : OracleComp (unifSpec + (hs + hc)) α) (s₀ : Mirror hs × σ × ρ) (c₀ : ht.QueryCache)
    (h₀ : RouteInv decode (s₀, c₀)) :
    (fun z => (z.1.1, z.1.2.1, z.1.2.2.1)) <$>
        (simulateQ ht.romImpl ((simulateQ (routeSideImpl side obs route record) oa).run s₀)).run
          c₀ =ᵈ
      (simulateQ (sideOracleImpl side obs) oa).run (s₀.1, s₀.2.1) := by
  -- Flatten the two states, then intertwine the router with the reference handler through the
  -- mirror and the side state, step by step (`routedSideImpl_step`).
  let : MeasurableSpace (α × (Mirror hs × σ)) := ⊤
  rw [OracleComp.simulateQ_mapStateTBase_run_eq_map_flattenStateT, Functor.map_map]
  have hstep : QueryImpl.IntertwinesOn (RouteInv decode)
      (fun s => (pure (s.1.1, s.1.2.1) : ProbComp (Mirror hs × σ)))
        (routedSideImpl side obs route record) (sideOracleImpl side obs) :=
    QueryImpl.IntertwinesOn.of_evalDistEq fun t s hs₀ =>
      routedSideImpl_step side obs route record decode hdec t s hs₀
  have := hstep.evalDist_simulateQ_run
    (preservesInv_routedSideImpl side obs route record decode hdec) oa (s₀, c₀) h₀
      fun a s => (pure (a, s) : ProbComp _)
  simp only [pure_bind, Prod.mk.eta, bind_pure] at this
  refine EvalDistEq.of_evalDist_eq ?_
  rw [map_eq_bind_pure_comp]
  exact this

omit [DecidableEq ι'] [∀ t, SampleableType (ht.Range t)] in
/-- **The router beside the side handler asks the target at most once per query**: a step at a
query of `hs` makes at most one query to `ht`, and a uniform draw or a side query none. -/
theorem isQueryBoundP_routeSideImpl_run (t : (unifSpec + (hs + hc)).Domain)
    (s : Mirror hs × σ × ρ) :
    IsQueryBoundP (((routeSideImpl side obs route record) t).run s)
      (fun t => t.isRight = true) (if t.isRight = true then 1 else 0) := by
  rcases t with n | t | t
  · simp only [routeSideImpl, StateT.run_monadLift, Sum.isRight_inl, Bool.false_eq_true,
      ↓reduceIte]
    simp
  · simp only [routeSideImpl, StateT.run_mk, Sum.isRight_inr, ↓reduceIte]
    split
    · trivial
    · split
      · rw [isQueryBoundP_map_iff]
        exact (isQueryBoundP_query_iff _ _ _).2 fun _ => Nat.one_pos
      · rw [isQueryBoundP_map_iff]
        exact (isQueryBoundP_liftM_isRight _).mono (Nat.zero_le _)
  · simp only [routeSideImpl, StateT.run_mk, Sum.isRight_inr, ↓reduceIte]
    rw [isQueryBoundP_map_iff]
    exact (isQueryBoundP_liftM_isRight _).mono (Nat.zero_le _)

omit [DecidableEq ι'] [∀ t, SampleableType (ht.Range t)] in
/-- A run through the router beside the side handler makes at most as many queries to `ht` as
the computation makes to `hs + hc`. -/
theorem isQueryBoundP_simulateQ_routeSideImpl_run {α : Type}
    {oa : OracleComp (unifSpec + (hs + hc)) α} {n : ℕ}
    (h : IsQueryBoundP oa (fun t => t.isRight = true) n) (s : Mirror hs × σ × ρ) :
    IsQueryBoundP ((simulateQ (routeSideImpl side obs route record) oa).run s)
      (fun t => t.isRight = true) n :=
  IsQueryBoundP.simulateQ_run_StateT_of_step h
    (fun t s => isQueryBoundP_routeSideImpl_run side obs route record t s) s

end Assay.RandomOracle
