/-
  Assay - machine-checked cryptographic reference specifications
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/hatter6822/Orbcrypt/blob/main/LICENSE
-/

module
public import Assay.RandomOracle.CachedRun
public import VCVio.OracleComp.QueryTracking.RandomOracle.FreshAnswer

/-!
# Stateful handlers with a trace of their queries

`Assay.RandomOracle.traced impl rec` answers like the stateful handler `impl` and records the
queries that `rec` selects, with their answers, newest first, beside `impl`'s state: typically the
fresh queries of a caching handler, leaving out cached repeats and private coins. Dropping the
trace gives `impl`'s run (`map_run_traced`), a caching handler stays caching (`caches_traced`),
and every recorded entry is cached at the end (`cache_eq_of_mem_trace`).

The trace keeps the order of the queries, so a statement can name the moment a value was
committed to. `Assay.RandomOracle.NodeFlag` reads a trace as a graph game: each recorded query
has a finite set of nodes, such as the blocks of its input, and an answer may have a node, such as
a digest; the game is won when an answer's node was already a node when it was drawn, or is one of
its own query's nodes. With at most `k ≥ 1` nodes per query, if a recorded answer lands in a set
`W` of nodes with probability at most `|W| · ε` while fewer than `q` queries are recorded, a run
records at most `q` queries and wins with probability at most `k q² ε`
(`prEvent_nodeFlag_le`). The hypothesis is stated on the handler's own state, through an
invariant, so it covers handlers whose answers are not uniform, such as an ideal cipher.

## Main definitions

* `Assay.RandomOracle.traced` — a handler with a trace.
* `Assay.RandomOracle.nodesOf`, `Assay.RandomOracle.NodeFlag` — the graph game on a trace.

## Main statements

* `Assay.RandomOracle.map_run_traced` — the traced run, without the trace, is the run.
* `Assay.RandomOracle.length_trace_le_of_isQueryBoundP` — a traced run records at most as many
  queries as the program's query bound.
* `Assay.RandomOracle.caches_traced` — tracing keeps a handler caching.
* `Assay.RandomOracle.cache_eq_of_mem_trace` — every recorded entry is cached at the end with
  its answer.
* `Assay.RandomOracle.nodeOut_not_mem_of_not_nodeFlag` — without a win, no answer recorded after
  a prefix of the trace lands on that prefix's nodes.
* `Assay.RandomOracle.prEvent_nodeFlag_le` — the graph game is won with probability at most
  `k q² ε`.
-/

@[expose] public section

open OracleSpec OracleComp
open scoped ENNReal

namespace Assay.RandomOracle

variable {ι σ : Type} {spec : OracleSpec ι}

variable (spec) in
/-- A trace of queries with their answers, newest first. -/
abbrev Trace : Type := List ((t : spec.Domain) × spec.Range t)

/-- **A handler with a trace**: `impl`'s answer, with the query and its answer added to the front
of the trace when `rec` selects the query at the current state. -/
def traced (impl : QueryImpl spec (StateT σ ProbComp)) (rec : spec.Domain → σ → Bool) :
    QueryImpl spec (StateT (σ × Trace spec) ProbComp) :=
  ⟨fun t => StateT.mk fun st =>
    (fun z => (z.1, z.2, if rec t st.1 then
      (⟨t, z.1⟩ : (t : spec.Domain) × spec.Range t) :: st.2 else st.2)) <$>
      (impl t).run st.1⟩

variable {impl : QueryImpl spec (StateT σ ProbComp)} {rec : spec.Domain → σ → Bool}

/-- A step of the traced handler. -/
theorem traced_run (t : spec.Domain) (st : σ × Trace spec) :
    (traced impl rec t).run st =
      (fun z => (z.1, z.2, if rec t st.1 then
        (⟨t, z.1⟩ : (t : spec.Domain) × spec.Range t) :: st.2 else st.2)) <$>
        (impl t).run st.1 :=
  rfl

/-- **The traced run without its trace is the run.** -/
theorem map_run_traced {α : Type} (oa : OracleComp spec α) (s : σ) (tr : Trace spec) :
    (fun z => (z.1, z.2.1)) <$> (simulateQ (traced impl rec) oa).run (s, tr) =
      (simulateQ impl oa).run s := by
  -- Induction on the program; a step maps the inner step.
  induction oa using OracleComp.inductionOn generalizing s tr with
  | pure a => simp
  | query_bind t k ih =>
    simp only [simulateQ_query_bind, StateT.run_bind, map_bind]
    erw [traced_run]
    simp only [bind_map_left]
    refine bind_congr fun z => ?_
    exact ih z.1 z.2 _

/-- **A traced run records at most as many queries as the program makes** among those the
recorder can select: with at most `q` queries at indices satisfying `P` on every path, and `rec`
selecting only such queries, the trace grows by at most `q`. -/
theorem length_trace_le_of_isQueryBoundP (P : spec.Domain → Prop) [DecidablePred P]
    (hrec : ∀ t s, rec t s = true → P t) {α : Type} (oa : OracleComp spec α) {q : ℕ}
    (hq : IsQueryBoundP oa P q) (s : σ) (tr : Trace spec) :
    ∀ z ∈ support ((simulateQ (traced impl rec) oa).run (s, tr)),
      z.2.2.length ≤ tr.length + q := by
  -- Induction on the program; a recorded query uses one unit of the budget.
  induction oa using OracleComp.inductionOn generalizing s tr q with
  | pure a =>
    intro z hz
    simp only [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hz
    subst hz
    exact Nat.le_add_right _ _
  | query_bind t k ih =>
    intro z hz
    rw [isQueryBoundP_query_bind_iff] at hq
    simp only [simulateQ_query_bind, StateT.run_bind, mem_support_bind_iff] at hz
    obtain ⟨y, hy, hz⟩ := hz
    erw [traced_run, support_map] at hy
    obtain ⟨y', -, rfl⟩ := hy
    have h := ih y'.1 (hq.2 y'.1) _ _ z hz
    simp only [OracleQuery.input_query] at h
    by_cases hr : rec t s = true
    · have hP := hrec t s hr
      have hpos : 0 < q := hq.1.resolve_left (not_not.2 hP)
      simp only [hr, ↓reduceIte, List.length_cons, hP] at h
      omega
    · simp only [hr, Bool.false_eq_true, ↓reduceIte] at h
      split_ifs at h <;> omega

/-- **Tracing keeps a handler caching**, in the cache of the inner state. -/
theorem caches_traced {cacheOf : σ → spec.QueryCache} (himpl : Caches impl cacheOf) :
    Caches (traced impl rec) (fun st => cacheOf st.1) := by
  -- A traced step's state is the inner step's, with the trace.
  intro t st z hz
  rw [traced_run, support_map] at hz
  obtain ⟨z', hz', rfl⟩ := hz
  exact himpl t st.1 z' hz'

/-- A run against a handler whose steps never shrink the cache only grows the cache. -/
theorem le_cacheOf_of_mem_support_run {cacheOf : σ → spec.QueryCache}
    (hmono : ∀ (t : spec.Domain) (s : σ), ∀ z ∈ support ((impl t).run s), cacheOf s ≤ cacheOf z.2)
    {α : Type} (oa : OracleComp spec α) (s : σ) {z : α × σ}
    (hz : z ∈ support ((simulateQ impl oa).run s)) : cacheOf s ≤ cacheOf z.2 := by
  -- Induction on the program; each step only grows the cache.
  induction oa using OracleComp.inductionOn generalizing s z with
  | pure a =>
    simp only [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hz
    subst hz
    exact le_rfl
  | query_bind t k ih =>
    rw [simulateQ_query_bind, StateT.run_bind, mem_support_bind_iff] at hz
    obtain ⟨⟨u, s₁⟩, h₁, hz⟩ := hz
    exact (hmono t s _ h₁).trans (ih u s₁ hz)

/-- **Every recorded entry is cached at the end** with its answer, and the trace only grows at
its front, when the handler's steps never shrink the cache and cache the queries `rec`
selects. -/
theorem cache_eq_of_mem_trace {cacheOf : σ → spec.QueryCache}
    (himpl : ∀ (t : spec.Domain) (s : σ), ∀ z ∈ support ((impl t).run s),
      (rec t s = true → cacheOf z.2 t = some z.1) ∧ cacheOf s ≤ cacheOf z.2)
    {α : Type} (oa : OracleComp spec α) (s : σ) (tr : Trace spec)
    {z : α × σ × Trace spec} (hz : z ∈ support ((simulateQ (traced impl rec) oa).run (s, tr))) :
    ∃ new, z.2.2 = new ++ tr ∧ ∀ e ∈ new, cacheOf z.2.1 e.1 = some e.2 := by
  -- Induction on the program: a recorded entry is cached at its step and stays cached.
  have hmono : ∀ (t : spec.Domain) (st : σ × Trace spec),
      ∀ z ∈ support ((traced impl rec t).run st), cacheOf st.1 ≤ cacheOf z.2.1 := by
    intro t st z hz
    rw [traced_run, support_map] at hz
    obtain ⟨z', hz', rfl⟩ := hz
    exact (himpl t st.1 z' hz').2
  induction oa using OracleComp.inductionOn generalizing s tr z with
  | pure a =>
    simp only [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hz
    subst hz
    exact ⟨[], rfl, by simp⟩
  | query_bind t k ih =>
    rw [simulateQ_query_bind, StateT.run_bind, mem_support_bind_iff] at hz
    obtain ⟨⟨u, s₁, tr₁⟩, h₁, hz⟩ := hz
    have h₁' : (u, s₁, tr₁) ∈ support ((traced impl rec t).run (s, tr)) := h₁
    rw [traced_run, support_map] at h₁'
    obtain ⟨z', hu, he⟩ := h₁'
    cases he
    obtain ⟨new, hnew, hall⟩ := ih z'.1 z'.2 _ hz
    have hle := le_cacheOf_of_mem_support_run (cacheOf := fun st => cacheOf st.1) hmono (k z'.1)
      (z'.2, _) hz
    by_cases hr : rec t s = true
    · refine ⟨new ++ [⟨t, z'.1⟩], by simp [hnew, hr], fun e he => ?_⟩
      rcases List.mem_append.1 he with he | he
      · exact hall e he
      · rw [List.mem_singleton] at he
        subst he
        exact hle ((himpl t s z' hu).1 hr)
    · exact ⟨new, by simp [hnew, hr], hall⟩

/-- **Every new cache entry comes from a recorded entry**: if a step only caches new answers at
a recorded query, related to the recorded entry by `R`, then every answer cached at the end of a
run and not at its start is related to an entry the run recorded. -/
theorem exists_mem_trace_of_cache_eq {cacheOf : σ → spec.QueryCache}
    (R : ((t : spec.Domain) × spec.Range t) → (t : spec.Domain) → spec.Range t → Prop)
    (himpl : ∀ (t : spec.Domain) (s : σ), ∀ z ∈ support ((impl t).run s),
      ∀ t' u, cacheOf z.2 t' = some u → cacheOf s t' = some u ∨ (rec t s = true ∧ R ⟨t, z.1⟩ t' u))
    {α : Type} (oa : OracleComp spec α) (s : σ) (tr : Trace spec)
    {z : α × σ × Trace spec} (hz : z ∈ support ((simulateQ (traced impl rec) oa).run (s, tr))) :
    ∃ new, z.2.2 = new ++ tr ∧ ∀ t' u, cacheOf z.2.1 t' = some u →
      cacheOf s t' = some u ∨ ∃ e ∈ new, R e t' u := by
  -- Induction on the program: a new entry was cached at a recorded step or later.
  induction oa using OracleComp.inductionOn generalizing s tr z with
  | pure a =>
    simp only [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hz
    subst hz
    exact ⟨[], rfl, fun t' u h => Or.inl h⟩
  | query_bind t k ih =>
    rw [simulateQ_query_bind, StateT.run_bind, mem_support_bind_iff] at hz
    obtain ⟨⟨u, s₁, tr₁⟩, h₁, hz⟩ := hz
    have h₁' : (u, s₁, tr₁) ∈ support ((traced impl rec t).run (s, tr)) := h₁
    rw [traced_run, support_map] at h₁'
    obtain ⟨z', hu, he⟩ := h₁'
    cases he
    obtain ⟨new, hnew, hall⟩ := ih z'.1 z'.2 _ hz
    by_cases hr : rec t s = true
    · refine ⟨new ++ [⟨t, z'.1⟩], by simp [hnew, hr], fun t' v hv => ?_⟩
      rcases hall t' v hv with h | ⟨e, he, hR⟩
      · rcases himpl t s z' hu t' v h with h | ⟨-, hR⟩
        · exact Or.inl h
        · exact Or.inr ⟨_, by simp, hR⟩
      · exact Or.inr ⟨e, List.mem_append_left _ he, hR⟩
    · refine ⟨new, by simp [hnew, hr], fun t' v hv => ?_⟩
      rcases hall t' v hv with h | h
      · rcases himpl t s z' hu t' v h with h | ⟨hr', -⟩
        · exact Or.inl h
        · exact absurd hr' hr
      · exact Or.inr h

/-! ## The graph game on a trace -/

section NodeFlag

variable {N : Type} [DecidableEq N] (nodeIn : spec.Domain → Finset N)
  (nodeOut : (t : spec.Domain) → spec.Range t → Option N)

/-- The nodes of a trace: each entry's query nodes and its answer's node, if any. -/
def nodesOf : Trace spec → Finset N
  | [] => ∅
  | e :: l => nodeIn e.1 ∪ (nodeOut e.1 e.2).toFinset ∪ nodesOf l

/-- **The graph game's win** on a trace, newest first: some answer's node was already a node when
it was drawn, or is one of its own query's nodes. -/
def NodeFlag : Trace spec → Prop
  | [] => False
  | e :: l => NodeFlag l ∨ ∃ n ∈ nodeOut e.1 e.2, n ∈ nodeIn e.1 ∪ nodesOf nodeIn nodeOut l

/-- A trace of `n` entries, each with at most `k` query nodes, has at most `(k + 1) n` nodes. -/
theorem card_nodesOf_le {k : ℕ} (hk : ∀ t, (nodeIn t).card ≤ k) :
    ∀ l : Trace spec, (nodesOf nodeIn nodeOut l).card ≤ (k + 1) * l.length
  | [] => by simp [nodesOf]
  | e :: l => by
    have h₁ := Finset.card_union_le (nodeIn e.1 ∪ (nodeOut e.1 e.2).toFinset)
      (nodesOf nodeIn nodeOut l)
    have h₂ := Finset.card_union_le (nodeIn e.1) (nodeOut e.1 e.2).toFinset
    have h₃ : (nodeOut e.1 e.2).toFinset.card ≤ 1 := by
      cases nodeOut e.1 e.2 <;> simp
    have := card_nodesOf_le hk l
    have := hk e.1
    simp only [nodesOf, List.length_cons]
    nlinarith

/-- The nodes of a trace are those of its parts. -/
theorem nodesOf_append (l₂ l₁ : Trace spec) :
    nodesOf nodeIn nodeOut (l₂ ++ l₁) = nodesOf nodeIn nodeOut l₂ ∪ nodesOf nodeIn nodeOut l₁ := by
  induction l₂ with
  | nil => simp [nodesOf]
  | cons e l ih => simp only [List.cons_append, nodesOf, ih, Finset.union_assoc]

/-- A win in a prefix of the trace is a win. -/
theorem nodeFlag_append_of_nodeFlag (l₂ : Trace spec) {l₁ : Trace spec}
    (h : NodeFlag nodeIn nodeOut l₁) : NodeFlag nodeIn nodeOut (l₂ ++ l₁) := by
  induction l₂ with
  | nil => exact h
  | cons e l ih => exact Or.inl ih

/-- **Without a win, later answers miss earlier nodes**: no answer recorded after the entries
`l₁` has a node among `l₁`'s nodes. -/
theorem nodeOut_not_mem_of_not_nodeFlag {l₂ l₁ : Trace spec}
    (h : ¬ NodeFlag nodeIn nodeOut (l₂ ++ l₁)) {e} (he : e ∈ l₂) {n : N}
    (hn : nodeOut e.1 e.2 = some n) : n ∉ nodesOf nodeIn nodeOut l₁ := by
  -- The entry's answer was drawn when the nodes of `l₁` were already nodes.
  induction l₂ with
  | nil => simp at he
  | cons e' l ih =>
    simp only [List.cons_append, NodeFlag, not_or] at h
    rcases List.mem_cons.1 he with rfl | he
    · intro hmem
      refine h.2 ⟨n, by simp [hn], Finset.mem_union_right _ ?_⟩
      rw [nodesOf_append]
      exact Finset.mem_union_right _ hmem
    · exact ih h.1 he

/-- **Without a win, the answers' nodes are distinct** and miss their own queries' nodes. -/
theorem nodeOut_not_mem_nodeIn_of_not_nodeFlag {l : Trace spec}
    (h : ¬ NodeFlag nodeIn nodeOut l) {e} (he : e ∈ l) {n : N} (hn : nodeOut e.1 e.2 = some n) :
    n ∉ nodeIn e.1 := by
  induction l with
  | nil => simp at he
  | cons e' l ih =>
    simp only [NodeFlag, not_or] at h
    rcases List.mem_cons.1 he with rfl | he
    · exact fun hmem => h.2 ⟨n, by simp [hn], Finset.mem_union_left _ hmem⟩
    · exact ih h.1 he

/-- **Without a win, a later answer's node is neither an earlier query's node nor an earlier
answer's node**: the trace, newest first, is pairwise related so. -/
theorem pairwise_of_not_nodeFlag {l : Trace spec} (h : ¬ NodeFlag nodeIn nodeOut l) :
    l.Pairwise fun e' e => ∀ n, nodeOut e'.1 e'.2 = some n →
      n ∉ nodeIn e.1 ∧ nodeOut e.1 e.2 ≠ some n := by
  induction l with
  | nil => exact List.Pairwise.nil
  | cons e' l ih =>
    simp only [NodeFlag, not_or] at h
    refine List.Pairwise.cons (fun e he n hn => ?_) (ih h.1)
    have hmem := nodeOut_not_mem_of_not_nodeFlag nodeIn nodeOut
      (l₂ := [e']) (l₁ := l) (by simpa [NodeFlag] using h) (List.mem_singleton_self _) hn
    have hsub : nodeIn e.1 ∪ (nodeOut e.1 e.2).toFinset ⊆ nodesOf nodeIn nodeOut l := by
      obtain ⟨l₁, l₂, rfl⟩ := List.append_of_mem he
      rw [nodesOf_append]
      refine Finset.Subset.trans ?_ Finset.subset_union_right
      simp only [nodesOf]
      exact Finset.subset_union_left
    refine ⟨fun hin => hmem (hsub (by simp [hin])), fun hout => hmem (hsub (by simp [hout]))⟩

/-- Two distinct entries of a list that is pairwise related are related one way or the other. -/
theorem _root_.List.Pairwise.rel_or_rel_of_ne {α : Type} {R : α → α → Prop} {l : List α}
    (hl : l.Pairwise R) {a b : α} (ha : a ∈ l) (hb : b ∈ l) (hab : a ≠ b) : R a b ∨ R b a := by
  induction l with
  | nil => simp at ha
  | cons c l ih =>
    rw [List.pairwise_cons] at hl
    rcases List.mem_cons.1 ha with ha' | ha'
    · rcases List.mem_cons.1 hb with hb' | hb'
      · exact absurd (ha'.trans hb'.symm) hab
      · exact Or.inl (ha' ▸ hl.1 b hb')
    · rcases List.mem_cons.1 hb with hb' | hb'
      · exact Or.inr (hb' ▸ hl.1 a ha')
      · exact ih hl.2 ha' hb'

end NodeFlag

/-! ## The bound on the graph game -/

section Bound

variable {N : Type} [DecidableEq N] (nodeIn : spec.Domain → Finset N)
  (nodeOut : (t : spec.Domain) → spec.Range t → Option N)

/-- The potential of the graph game bound: `k n² ε` while at most `q` queries are recorded,
`⊤` past it. -/
noncomputable def nodePotential (k q : ℕ) (ε : ℝ≥0∞) (n : ℕ) : ℝ≥0∞ :=
  if n ≤ q then k * (n : ℝ≥0∞) ^ 2 * ε else ⊤

theorem nodePotential_mono (k q : ℕ) (ε : ℝ≥0∞) {n m : ℕ} (h : n ≤ m) :
    nodePotential k q ε n ≤ nodePotential k q ε m := by
  unfold nodePotential
  split_ifs with h₁ h₂
  · gcongr
  · exact le_top
  · omega
  · exact le_rfl

/-- **The graph game on a traced handler.** The recorded queries have at most `k ≥ 1` nodes
each. An invariant `Inv s n` of the handler's state `s` and the number `n` of recorded queries
holds at the start. A step from such a state either is not recorded and leaves the state alone,
or is recorded, draws its answer `u` from `samp`, moves to a state `upd u` where the invariant
holds with `n + 1`, and, while `n < q`, gives the answer a node in any set `W` of nodes with
probability at most `|W| · ε`. Then a run records at most `q` queries and wins with probability
at most `k q² ε`. -/
theorem prEvent_nodeFlag_le (Inv : σ → ℕ → Prop) {k : ℕ} (hk1 : 1 ≤ k)
    (hk : ∀ t, (nodeIn t).card ≤ k) (ε : ℝ≥0∞) (hε : ε ≠ ⊤) (q : ℕ)
    (hstep : ∀ (t : spec.Domain) (s : σ) (n : ℕ), Inv s n →
      (rec t s = false ∧ ∃ samp : ProbComp (spec.Range t),
        (impl t).run s = (fun u => (u, s)) <$> samp) ∨
      (rec t s = true ∧ ∃ (samp : ProbComp (spec.Range t)) (upd : spec.Range t → σ),
        (impl t).run s = (fun u => (u, upd u)) <$> samp ∧ (∀ u, Inv (upd u) (n + 1)) ∧
        (n < q → ∀ W : Finset N,
          Pr{let u ← samp}[∃ m ∈ nodeOut t u, m ∈ W] ≤ W.card * ε)))
    {α : Type} (oa : OracleComp spec α) (s₀ : σ) (hs₀ : Inv s₀ 0) :
    Pr{let z ← (simulateQ (traced impl rec) oa).run (s₀, [])}[
      NodeFlag nodeIn nodeOut z.2.2 ∧ z.2.2.length ≤ q] ≤ k * (q : ℝ≥0∞) ^ 2 * ε := by
  classical
  -- The potential `k n² ε` on the number `n` of recorded queries: a recorded answer lands on one
  -- of at most `(k + 1) n + k ≤ k (2n + 1)` nodes, the potential's increment.
  let P : σ × Trace spec → Prop := fun st => NodeFlag nodeIn nodeOut st.2 ∨ ¬ Inv st.1 st.2.length
  let Φ : σ × Trace spec → ℝ≥0∞ := fun st => nodePotential k q ε st.2.length
  have hmono : ∀ (t : spec.Domain) (st : σ × Trace spec),
      ∀ z ∈ support ((traced impl rec t).run st), Φ st ≤ Φ z.2 := by
    intro t st z hz
    rw [traced_run, support_map] at hz
    obtain ⟨z', -, rfl⟩ := hz
    refine nodePotential_mono k q ε ?_
    split_ifs <;> simp
  have hstep' : ∀ (t : spec.Domain) (st : σ × Trace spec), ¬ P st →
      (∃ a st', (traced impl rec t).run st = pure (a, st') ∧ ¬ P st') ∨
      (∃ (samp : ProbComp (spec.Range t)) (upd : spec.Range t → σ × Trace spec) (w : ℝ≥0∞),
        (traced impl rec t).run st = (fun u => (u, upd u)) <$> samp ∧
        Pr{let u ← samp}[P (upd u)] ≤ w ∧ ∀ u, w + Φ st ≤ Φ (upd u)) := by
    rintro t ⟨s, tr⟩ hst
    simp only [P, not_or, not_not] at hst
    rcases hstep t s tr.length hst.2 with ⟨hr, samp, hrun⟩ | ⟨hr, samp, upd, hrun, hinv, hspread⟩
    · -- Not recorded: the state stays where `P` fails.
      refine Or.inr ⟨samp, fun _ => (s, tr), 0, ?_, ?_, fun _ => by simp⟩
      · rw [traced_run, hrun]
        simp [hr]
      · rw [prEvent_eq_zero_of_forall_not _ _ fun _ h => ?_]
        simp only [P] at h
        exact h.elim hst.1 fun h' => h' hst.2
    · by_cases hn : tr.length < q
      · -- Recorded, within the budget: the potential grows from `k n² ε` to `k (n + 1)² ε`.
        refine Or.inr ⟨samp, fun u => (upd u, ⟨t, u⟩ :: tr),
          k * (2 * tr.length + 1) * ε, ?_, ?_, fun u => ?_⟩
        · rw [traced_run, hrun]
          simp [hr]
        · calc Pr{let u ← samp}[P (upd u, ⟨t, u⟩ :: tr)]
              ≤ Pr{let u ← samp}[∃ m ∈ nodeOut t u, m ∈ nodeIn t ∪ nodesOf nodeIn nodeOut tr] :=
                prEvent_mono _ _ _ fun u hu => by
                  simp only [P, NodeFlag, List.length_cons] at hu
                  rcases hu with (h | h) | h
                  · exact absurd h hst.1
                  · exact h
                  · exact absurd (hinv u) h
            _ ≤ ((nodeIn t ∪ nodesOf nodeIn nodeOut tr).card : ℝ≥0∞) * ε := hspread hn _
            _ ≤ k * (2 * tr.length + 1) * ε := by
                gcongr
                have := Finset.card_union_le (nodeIn t) (nodesOf nodeIn nodeOut tr)
                have := card_nodesOf_le nodeIn nodeOut hk tr
                have := hk t
                have : (k + 1) * tr.length ≤ k * (2 * tr.length) := by nlinarith
                exact_mod_cast (by rw [Nat.mul_succ]; omega)
        · simp only [Φ, nodePotential, List.length_cons]
          have h₁ : tr.length ≤ q := by omega
          have h₂ : tr.length + 1 ≤ q := by omega
          simp only [h₁, h₂, ↓reduceIte]
          rw [← add_mul, ← mul_add]
          gcongr
          push_cast
          exact le_of_eq (by ring)
      · -- Recorded past the budget: the potential is `⊤`.
        refine Or.inr ⟨samp, fun u => (upd u, ⟨t, u⟩ :: tr), ⊤, ?_, le_top, fun u => ?_⟩
        · rw [traced_run, hrun]
          simp [hr]
        · have hq : ¬ tr.length + 1 ≤ q := by omega
          simp [Φ, nodePotential, hq]
  have key := prEvent_and_le_of_potential (traced impl rec) P Φ hmono hstep' oa
    (k * (q : ℝ≥0∞) ^ 2 * ε) (ENNReal.mul_ne_top (ENNReal.mul_ne_top (by simp) (by simp)) hε)
    (s₀, []) (by simp [P, NodeFlag, hs₀])
  have h0 : Φ (s₀, []) = 0 := by simp [Φ, nodePotential]
  rw [h0, tsub_zero] at key
  refine le_trans (prEvent_mono _ _ _ fun z hz => ⟨Or.inl hz.1, ?_⟩) key
  simp only [Φ, nodePotential, hz.2, ↓reduceIte]
  gcongr
  exact_mod_cast hz.2

end Bound
