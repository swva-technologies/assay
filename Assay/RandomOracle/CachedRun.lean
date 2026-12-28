/-
  Assay - machine-checked cryptographic reference specifications
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/hatter6822/Orbcrypt/blob/main/LICENSE
-/

module
public import VCVio.OracleComp.QueryTracking.RandomOracle.Basic
public import VCVio.OracleComp.QueryTracking.RunLog

/-!
# Runs against a caching handler, replayed from the final cache

A handler with state `σ` **caches** its answers in a cache read from the state
(`Assay.RandomOracle.Caches`) when every answer is cached at its query and nothing cached
before changes. The lazily sampled random oracle caches its answers (`caches_randomOracle`).

Every run of a program against a caching handler is the run with fixed answers that agree with
the final cache (`evalWithAnswerFn_eq_of_mem_support_run`), and every query of that run is cached
with its answer (`cache_eq_of_mem_runLog_of_mem_support_run`). A verifier written once with its
hash calls as queries is thus, on an accepting run in the random oracle model, an accepting run of
the deterministic verifier on the hash functions read from the final cache, which caches every
query it makes.

## Main definitions

* `Assay.RandomOracle.Caches` — a handler caches its answers.
* `Assay.RandomOracle.cacheAnswers` — the answers read from a cache, with defaults.

## Main statements

* `Assay.RandomOracle.evalWithAnswerFn_eq_of_mem_support_run` — a run is replayed by answers
  agreeing with its final cache.
* `Assay.RandomOracle.cache_eq_of_mem_runLog_of_mem_support_run` — the replay's queries are
  cached.
* `Assay.RandomOracle.caches_randomOracle` — the random oracle caches its answers.
* `Assay.RandomOracle.Caches.parallelStateT` — two caching handlers side by side cache their
  answers.
-/

@[expose] public section

open OracleSpec OracleComp

namespace Assay.RandomOracle

variable {ι σ : Type} {spec : OracleSpec ι}

/-- A handler **caches** its answers in the cache `cacheOf` reads from its state: after a query,
the answer is cached at the query, and nothing cached before changes. -/
def Caches (impl : QueryImpl spec (StateT σ ProbComp)) (cacheOf : σ → spec.QueryCache) : Prop :=
  ∀ (t : spec.Domain) (s : σ) z, z ∈ support ((impl t).run s) →
    cacheOf z.2 t = some z.1 ∧ cacheOf s ≤ cacheOf z.2

/-- The answers read from a cache, with `dflt` where nothing is cached. -/
def cacheAnswers (c : spec.QueryCache) (dflt : (t : spec.Domain) → spec.Range t) :
    QueryImpl spec Id :=
  ⟨fun t => (c t).getD (dflt t)⟩

/-- The answers read from a cache agree with it. -/
theorem cacheAnswers_of_eq {c : spec.QueryCache} (dflt : (t : spec.Domain) → spec.Range t)
    {t : spec.Domain} {u : spec.Range t} (h : c t = some u) : cacheAnswers c dflt t = u := by
  simp [cacheAnswers, h]

variable {impl : QueryImpl spec (StateT σ ProbComp)} {cacheOf : σ → spec.QueryCache}

/-- **A run against a caching handler, replayed.** For answers `ans` agreeing with the final
cache, the run with `ans` returns the run's output, its queries are cached with their answers, and
the cache only grew. -/
theorem replay_of_mem_support_run (himpl : Caches impl cacheOf) {α : Type} (oa : OracleComp spec α)
    (s : σ) {z : α × σ} (hz : z ∈ support ((simulateQ impl oa).run s)) (ans : QueryImpl spec Id)
    (hans : ∀ t u, cacheOf z.2 t = some u → ans t = u) :
    evalWithAnswerFn ans oa = z.1 ∧ (∀ e ∈ runLog ans oa, cacheOf z.2 e.1 = some e.2) ∧
      cacheOf s ≤ cacheOf z.2 := by
  -- Induction on the program: each query's answer is cached at the end, so `ans` gives it.
  induction oa using OracleComp.inductionOn generalizing s z with
  | pure a =>
    simp only [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hz
    subst hz
    exact ⟨rfl, by simp, le_rfl⟩
  | query_bind t k ih =>
    rw [simulateQ_query_bind, StateT.run_bind, mem_support_bind_iff] at hz
    obtain ⟨⟨u, s₁⟩, h₁, hz⟩ := hz
    have h₁' : (u, s₁) ∈ support ((impl t).run s) := by
      exact h₁
    obtain ⟨hc₁, hle₁⟩ := himpl t s _ h₁'
    obtain ⟨heval, hlog, hle⟩ := ih u s₁ hz hans
    have hu : ans t = u := hans t u (hle hc₁)
    refine ⟨?_, ?_, hle₁.trans hle⟩
    · rw [evalWithAnswerFn_bind, evalWithAnswerFn_liftM_query, hu, heval]
    · rw [runLog_query_bind, hu]
      intro e he
      rcases List.mem_cons.1 he with rfl | he
      · exact hle hc₁
      · exact hlog e he

/-- A run against a caching handler is the run with any answers agreeing with its final cache. -/
theorem evalWithAnswerFn_eq_of_mem_support_run (himpl : Caches impl cacheOf) {α : Type}
    (oa : OracleComp spec α) (s : σ) {z : α × σ} (hz : z ∈ support ((simulateQ impl oa).run s))
    (ans : QueryImpl spec Id) (hans : ∀ t u, cacheOf z.2 t = some u → ans t = u) :
    evalWithAnswerFn ans oa = z.1 :=
  (replay_of_mem_support_run himpl oa s hz ans hans).1

/-- Every query of the replayed run is cached with its answer. -/
theorem cache_eq_of_mem_runLog_of_mem_support_run (himpl : Caches impl cacheOf) {α : Type}
    (oa : OracleComp spec α) (s : σ) {z : α × σ} (hz : z ∈ support ((simulateQ impl oa).run s))
    (ans : QueryImpl spec Id) (hans : ∀ t u, cacheOf z.2 t = some u → ans t = u)
    {e : (t : spec.Domain) × spec.Range t} (he : e ∈ runLog ans oa) :
    cacheOf z.2 e.1 = some e.2 :=
  (replay_of_mem_support_run himpl oa s hz ans hans).2.1 e he

/-- **The lazily sampled random oracle caches its answers** in its state. -/
theorem caches_randomOracle [DecidableEq ι] [∀ t : spec.Domain, SampleableType (spec.Range t)] :
    Caches (spec.randomOracle) id :=
  fun t s z hz => ⟨QueryImpl.withCaching_run_caches _ t s z hz,
    QueryImpl.withCaching_cache_le _ t s z hz⟩

/-- **Two caching handlers side by side cache their answers** in the pair of their caches: a
query to either summand is cached by its own handler, and the other cache does not change. -/
theorem Caches.parallelStateT {ι' σ' : Type} {spec' : OracleSpec ι'}
    {impl' : QueryImpl spec' (StateT σ' ProbComp)} {cacheOf' : σ' → spec'.QueryCache}
    (himpl : Caches impl cacheOf) (himpl' : Caches impl' cacheOf') :
    Caches (impl.parallelStateT impl')
      fun s => QueryCache.addEquiv spec spec' (cacheOf s.1, cacheOf' s.2) := by
  -- Each summand's query changes only its own component.
  rintro (t | t) ⟨s, s'⟩ z hz
  · simp only [QueryImpl.parallelStateT_apply, StateT.run_mk, support_map,
      Set.mem_image] at hz
    obtain ⟨y, hy, rfl⟩ := hz
    obtain ⟨h₁, h₂⟩ := himpl t s y hy
    refine ⟨h₁, ?_⟩
    rintro (t' | t') u hu
    · exact h₂ hu
    · exact hu
  · simp only [QueryImpl.parallelStateT_apply, StateT.run_mk, support_map,
      Set.mem_image] at hz
    obtain ⟨y, hy, rfl⟩ := hz
    obtain ⟨h₁, h₂⟩ := himpl' t s' y hy
    refine ⟨h₁, ?_⟩
    rintro (t' | t') u hu
    · exact hu
    · exact h₂ hu

end Assay.RandomOracle
