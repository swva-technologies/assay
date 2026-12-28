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
public import VCVio.OracleComp.QueryTracking.Iter

/-!
# Extra queries to a lazy random oracle are invisible

A reduction often has to query the random oracle at points its adversary did not ask, to fix
values it reads later: an extractor that looks up the openings of a commitment needs the hash
values the commitment was computed from, at the moment the commitment is made. With a lazily
sampled random oracle, such extra queries change the cache, but not the law of anything the
adversary computes: an extra query at a fresh point draws a value the adversary would have drawn
on its first query there, and one at a cached point changes nothing.

This file shows it in the random-oracle model with uniform sampling (`OracleSpec.romImpl`).
Queries to the lazy oracle commute with each other and with uniform sampling
(`romImpl_run_bind_run_swap`), hence with every computation
(`romImpl_run_bind_simulateQ_run_swap`, `simulateQ_romImpl_run_bind_simulateQ_run_swap`), and
answering every query `t` of a computation by first running an extra computation `extra t` and
then querying `t` leaves the law of its output unchanged
(`evalDist_run'_simulateQ_withExtra`).

## Main definitions

* `Assay.RandomOracle.withExtra` — the handler that runs `extra t` before each query `t`.

## Main results

* `Assay.RandomOracle.romImpl_run_bind_run_swap` — two queries commute.
* `Assay.RandomOracle.simulateQ_romImpl_run_bind_simulateQ_run_swap` — two computations commute.
* `Assay.RandomOracle.evalDist_run'_simulateQ_withExtra` — extra queries do not change the law
  of the output.
* `Assay.RandomOracle.isQueryBoundP_simulateQ_withExtra` — with at most `k` extra queries per
  query, a computation making `n` queries makes at most `(k + 1) n`.
* `Assay.RandomOracle.isQueryBoundP_liftComp_isRight` — a computation lifted beside uniform
  sampling makes as many queries to the right summand.
* `Assay.RandomOracle.isQueryBoundP_listFoldlM_const` — a fold makes at most its steps' bound per
  element.
-/

@[expose] public section

open OracleComp OracleSpec MeasureTheory

namespace Assay.RandomOracle

variable {ι : Type} [DecidableEq ι] {spec : OracleSpec.{0, 0} ι}
  [∀ t : spec.Domain, SampleableType (spec.Range t)]

/-- A uniform-sampling query leaves the cache unchanged. -/
theorem romImpl_run_inl (n : ℕ) (cache : spec.QueryCache) :
    (spec.romImpl (.inl n)).run cache =
      (fun u => (u, cache)) <$> (unifSpec.query n : ProbComp (Fin (n + 1))) :=
  roSim.run_apply_inl _ n cache

/-- **Two queries of the random-oracle model commute**: their answers and the final cache have
the same joint law in either order. -/
theorem romImpl_run_bind_run_swap {γ : Type} [MeasurableSpace γ]
    (t t' : (unifSpec + spec).Domain) (cache : spec.QueryCache)
    (f : (unifSpec + spec).Range t → (unifSpec + spec).Range t' → spec.QueryCache →
      ProbComp γ) :
    𝒟[(spec.romImpl t).run cache >>= fun z ↦
        (spec.romImpl t').run z.2 >>= fun y ↦ f z.1 y.1 y.2] =
      𝒟[(spec.romImpl t').run cache >>= fun y ↦
        (spec.romImpl t).run y.2 >>= fun z ↦ f z.1 y.1 z.2] := by
  -- Uniform sampling does not touch the cache, so it commutes with anything; two lazy-oracle
  -- queries commute by `randomOracle.evalDist_run_bind_run_swap`.
  rcases t with n | t <;> rcases t' with n' | t'
  · simp only [romImpl_run_inl, bind_map_left]
    exact OracleComp.evalDist_bind_bind_swap _ _ _
  · simp only [romImpl_run_inl, bind_map_left]
    exact OracleComp.evalDist_bind_bind_swap _ _ _
  · simp only [romImpl_run_inl, bind_map_left]
    exact OracleComp.evalDist_bind_bind_swap _ _ _
  · exact randomOracle.evalDist_run_bind_run_swap t t' cache f

/-- **A query commutes with every computation** in the random-oracle model: the answer, the
computation's output and the final cache have the same joint law in either order. -/
theorem romImpl_run_bind_simulateQ_run_swap {α γ : Type} [MeasurableSpace γ]
    (t : (unifSpec + spec).Domain) (oa : OracleComp (unifSpec + spec) α)
    (cache : spec.QueryCache)
    (f : (unifSpec + spec).Range t → α → spec.QueryCache → ProbComp γ) :
    𝒟[(spec.romImpl t).run cache >>= fun z ↦
        (simulateQ spec.romImpl oa).run z.2 >>= fun w ↦ f z.1 w.1 w.2] =
      𝒟[(simulateQ spec.romImpl oa).run cache >>= fun w ↦
        (spec.romImpl t).run w.2 >>= fun z ↦ f z.1 w.1 z.2] := by
  -- Move the query past the computation's queries one at a time.
  induction oa using OracleComp.inductionOn generalizing cache with
  | pure a => simp only [simulateQ_pure, StateT.run_pure, pure_bind]
  | query_bind t' k ih =>
    simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind, bind_assoc]
    rw [romImpl_run_bind_run_swap t t' cache fun u u' c ↦
      (simulateQ spec.romImpl (k u')).run c >>= fun w ↦ f u w.1 w.2]
    exact evalDist_bind_congr_of_support _ _ _ fun y _ ↦ ih y.1 y.2

/-- **Two computations commute** in the random-oracle model: their outputs and the final cache
have the same joint law in either order. -/
theorem simulateQ_romImpl_run_bind_simulateQ_run_swap {α β γ : Type} [MeasurableSpace γ]
    (oa : OracleComp (unifSpec + spec) α) (ob : OracleComp (unifSpec + spec) β)
    (cache : spec.QueryCache) (f : α → β → spec.QueryCache → ProbComp γ) :
    𝒟[(simulateQ spec.romImpl oa).run cache >>= fun w ↦
        (simulateQ spec.romImpl ob).run w.2 >>= fun v ↦ f w.1 v.1 v.2] =
      𝒟[(simulateQ spec.romImpl ob).run cache >>= fun v ↦
        (simulateQ spec.romImpl oa).run v.2 >>= fun w ↦ f w.1 v.1 w.2] := by
  induction oa using OracleComp.inductionOn generalizing cache with
  | pure a => simp only [simulateQ_pure, StateT.run_pure, pure_bind]
  | query_bind t k ih =>
    simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind, bind_assoc]
    rw [← romImpl_run_bind_simulateQ_run_swap t ob cache fun u b c ↦
      (simulateQ spec.romImpl (k u)).run c >>= fun w ↦ f w.1 b w.2]
    exact evalDist_bind_congr_of_support _ _ _ fun z _ ↦ ih z.1 z.2

/-- The handler that answers each query `t` by first running the extra computation `extra t`,
then making the query. -/
def withExtra (extra : (t : (unifSpec + spec).Domain) → OracleComp (unifSpec + spec) Unit) :
    QueryImpl (unifSpec + spec) (OracleComp (unifSpec + spec)) where
  toFun t := do
    extra t
    query t

/-- A query whose answer is cached is answered from the cache, which stays. -/
theorem simulateQ_romImpl_run_query_bind_of_some {α : Type} {t : ι} {u : spec.Range t}
    {cache : spec.QueryCache} (h : cache t = some u)
    (k : spec.Range t → OracleComp (unifSpec + spec) α) :
    (simulateQ spec.romImpl (query (spec := unifSpec + spec) (.inr t) >>= k)).run cache =
      (simulateQ spec.romImpl (k u)).run cache := by
  rw [simulateQ_bind, StateT.run_bind]
  have hq : (simulateQ spec.romImpl (query (spec := unifSpec + spec) (.inr t))).run cache =
      pure (u, cache) := by
    rw [simulateQ_HasQuery_query, OracleSpec.romImpl_apply_inr]
    exact QueryImpl.withCaching_run_some _ h
  rw [hq, pure_bind]

omit [DecidableEq ι] [∀ t : spec.Domain, SampleableType (spec.Range t)] in
/-- A query runs its extra computation, then is asked. -/
theorem withExtra_apply
    (extra : (t : (unifSpec + spec).Domain) → OracleComp (unifSpec + spec) Unit)
    (t : (unifSpec + spec).Domain) :
    withExtra extra t = (do extra t; query t) :=
  rfl

/-- **Extra queries are invisible**: running each query `t` of a computation after an extra
computation `extra t`, in the random-oracle model from any cache, leaves the law of the output
unchanged. -/
theorem evalDist_run'_simulateQ_withExtra {α : Type} [MeasurableSpace α]
    (extra : (t : (unifSpec + spec).Domain) → OracleComp (unifSpec + spec) Unit)
    (oa : OracleComp (unifSpec + spec) α) (cache : spec.QueryCache) :
    𝒟[(simulateQ spec.romImpl (simulateQ (withExtra extra) oa)).run' cache] =
      𝒟[(simulateQ spec.romImpl oa).run' cache] := by
  -- At a query `t`: by induction the rest of the run has the law of the plain run, and the
  -- extra computation commutes past the query and the rest, where its result is dropped.
  induction oa using OracleComp.inductionOn generalizing cache with
  | pure a => simp
  | query_bind t k ih =>
    let : MeasurableSpace ((unifSpec + spec).Range t × spec.QueryCache) := ⊤
    simp only [simulateQ_bind, simulateQ_spec_query, StateT.run'_eq, StateT.run_bind,
      map_bind]
    -- The rest of the run: the plain run, by induction.
    have hrest : 𝒟[(simulateQ spec.romImpl ((withExtra extra) t)).run cache >>= fun a =>
          (fun x => x.1) <$> (simulateQ spec.romImpl (simulateQ (withExtra extra) (k a.1))).run
            a.2] =
        𝒟[(simulateQ spec.romImpl ((withExtra extra) t)).run cache >>= fun a =>
          (fun x => x.1) <$> (simulateQ spec.romImpl (k a.1)).run a.2] :=
      evalDist_bind_congr_of_support _ _ _ fun a _ => by
        simpa only [StateT.run'_eq] using ih a.1 a.2
    rw [hrest]
    -- The extra computation, then the query and the rest, is the rest after it, without it.
    have hswap := simulateQ_romImpl_run_bind_simulateQ_run_swap (extra t)
      ((liftM ((unifSpec + spec).query t) : OracleComp (unifSpec + spec) _) >>= k) cache
      fun _ b _ => (pure b : ProbComp α)
    simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind, bind_assoc] at hswap
    simp only [withExtra, simulateQ_bind, simulateQ_HasQuery_query, StateT.run_bind, bind_assoc,
      map_eq_bind_pure_comp, Function.comp_def]
    rw [hswap]
    exact evalDist_bind_congr_of_support _ _ _ fun a _ =>
      evalDist_bind_congr_of_support _ _ _ fun b _ => evalDist_bind_const _ _

omit [DecidableEq ι] [∀ t : spec.Domain, SampleableType (spec.Range t)] in
/-- **The extra queries' cost**: if the extra computation of each query of `spec` makes at most
`k` queries to `spec`, and of each uniform draw none, a computation making at most `n` queries
to `spec` makes at most `(k + 1) n` once each query runs its extra computation first. -/
theorem isQueryBoundP_simulateQ_withExtra {k : ℕ}
    (extra : (t : (unifSpec + spec).Domain) → OracleComp (unifSpec + spec) Unit)
    (hextra : ∀ t, IsQueryBoundP (extra t) (fun t => t.isRight = true)
      (if t.isRight = true then k else 0)) :
    ∀ {α : Type} (oa : OracleComp (unifSpec + spec) α) {n : ℕ},
      IsQueryBoundP oa (fun t => t.isRight = true) n →
        IsQueryBoundP (simulateQ (withExtra extra) oa) (fun t => t.isRight = true)
          ((k + 1) * n) := by
  intro α oa
  induction oa using OracleComp.inductionOn with
  | pure a => intro n _; trivial
  | query_bind t f ih =>
    intro n h
    rw [isQueryBoundP_query_bind_iff] at h
    simp only [simulateQ_bind, simulateQ_spec_query, withExtra_apply, bind_assoc]
    by_cases ht : t.isRight = true
    · have hn : 0 < n := h.1.resolve_left (by simpa using ht)
      have hrest := fun u => ih u (by simpa [ht] using h.2 u)
      refine isQueryBoundP_bind_le (n := k) (m := 1 + (k + 1) * (n - 1))
        (by simpa [ht] using hextra t)
        (fun _ _ => isQueryBoundP_bind_le (n := 1) (m := (k + 1) * (n - 1))
          ((isQueryBoundP_query_iff _ _ _).2 fun _ => Nat.one_pos) (fun u _ => hrest u) le_rfl) ?_
      obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_lt hn
      simp only [zero_add, Nat.add_sub_cancel]
      ring_nf
      omega
    · have hrest := fun u => ih u (by simpa [ht] using h.2 u)
      refine isQueryBoundP_bind_le (n := 0) (m := (k + 1) * n) (by simpa [ht] using hextra t)
        (fun _ _ => isQueryBoundP_bind_le (n := 0) (m := (k + 1) * n)
          ((isQueryBoundP_query_iff _ _ _).2 fun h' => absurd h' ht) (fun u _ => hrest u)
            (by omega)) (by omega)

omit [DecidableEq ι] [∀ t : spec.Domain, SampleableType (spec.Range t)] in
/-- Lifting a computation beside uniform sampling keeps its number of queries, counted as the
queries to the right. -/
theorem isQueryBoundP_liftComp_isRight {α : Type} (oa : OracleComp spec α) {n : ℕ}
    (h : IsQueryBoundP oa (fun _ => True) n) :
    IsQueryBoundP (liftComp oa (unifSpec + spec)) (fun t => t.isRight = true) n := by
  -- Induction on the program; a query of `spec` is a query to the right.
  induction oa using OracleComp.inductionOn generalizing n with
  | pure a => simp
  | query_bind t k ih =>
    rw [isQueryBoundP_query_bind_iff] at h
    rw [liftComp_bind, liftComp_query, bind_map_left]
    refine (isQueryBoundP_query_bind_iff _ _ _ _).2 ⟨?_, fun u => ?_⟩
    · simpa using h.1
    · have := ih u (by simpa using h.2 u)
      simp only [Sum.isRight_inr, ↓reduceIte]
      exact this

omit [DecidableEq ι] [∀ t : spec.Domain, SampleableType (spec.Range t)] in
/-- Lifting a computation beside uniform sampling keeps its query bound for any predicate, read on
the queries to the right. -/
theorem isQueryBoundP_liftComp_inr {α : Type} (oa : OracleComp spec α) {P : ι → Bool} {n : ℕ}
    (h : IsQueryBoundP oa (fun t => P t = true) n) :
    IsQueryBoundP (liftComp oa (unifSpec + spec))
      (fun t => Sum.elim (fun _ => false) P t = true) n := by
  -- Induction on the program; a query of `spec` is read on the right.
  induction oa using OracleComp.inductionOn generalizing n with
  | pure a => simp
  | query_bind t k ih =>
    rw [isQueryBoundP_query_bind_iff] at h
    rw [liftComp_bind, liftComp_query, bind_map_left]
    refine (isQueryBoundP_query_bind_iff _ _ _ _).2 ⟨?_, fun u => ?_⟩
    · simpa using h.1
    · have := ih u (h.2 u)
      simp only [Sum.elim_inr]
      exact this

omit [DecidableEq ι] [∀ t : spec.Domain, SampleableType (spec.Range t)] in
/-- A fold whose steps make at most `k` queries satisfying `p` makes at most `k` per element. -/
theorem isQueryBoundP_listFoldlM_const {β γ : Type} {f : β → γ → OracleComp spec β}
    {p : ι → Prop} [DecidablePred p] {k : ℕ} (h : ∀ b x, IsQueryBoundP (f b x) p k) (b₀ : β)
    (xs : List γ) : IsQueryBoundP (xs.foldlM f b₀) p (xs.length * k) := by
  have := isQueryBoundP_listFoldlM h b₀ xs
  rwa [show (xs.map fun _ => k).sum = xs.length * k by
    rw [List.map_const', List.sum_replicate, smul_eq_mul]] at this

omit [DecidableEq ι] [∀ t : spec.Domain, SampleableType (spec.Range t)] in
/-- A fold of steps that each make no query satisfying `p` makes none. -/
theorem isQueryBoundP_listFoldlM_zero {β γ : Type} {f : β → γ → OracleComp spec β}
    {p : ι → Prop} [DecidablePred p] (h : ∀ b x, IsQueryBoundP (f b x) p 0) (b₀ : β)
    (xs : List γ) : IsQueryBoundP (xs.foldlM f b₀) p 0 := by
  simpa using isQueryBoundP_listFoldlM_const h b₀ xs

end Assay.RandomOracle
