/-
  Assay - machine-checked cryptographic reference specifications
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/hatter6822/Orbcrypt/blob/main/LICENSE
-/

module

public import VCVio.OracleComp.QueryTracking.RandomOracle.Simulation
public import VCVio.OracleComp.Constructions.SampleableType.Measure

/-!
# Embedding a target at a guessed random-oracle query

A forger in the random-oracle model outputs a point `x` and a value `b` that wins against the
oracle's answer at `x` (for a hash-and-sign signature: a message and salt, and a preimage of their
digest). A reduction that receives a target `y` guesses which fresh query first reaches `x`,
answers that query by `y`, and uses `b` against `y`. This file proves that it loses exactly the
factor `q + 1`.

## Main definitions

* `embedImpl i y`: the lazy random oracle that numbers its fresh points and answers fresh point
  number `i` by `y` (when given).
* `withFinal A`: `A` followed by a query at its output point.
* `embedReduction q A y`, `embedGame q A`: the reduction on target `y`, and the experiment with a
  uniform target.

## Main results

* `evalDist_bind_run_simulateQ_embedImpl`: drawing the embedded answer in advance has the law of
  the lazy oracle.
* `map_run_simulateQ_embedImpl_none`: without embedding, and without the numbers, the oracle is
  VCVio's lazy random oracle `romImpl`.
* `prEvent_romImpl_withFinal_eq`: the forger's winning probability is `q + 1` times the
  reduction's.
-/

@[expose] public section

open OracleComp OracleSpec MeasureTheory

namespace Assay.RandomOracle

variable {D R : Type} [DecidableEq D] [SampleableType R]

/-- The state of an indexed lazy random oracle: each queried point's answer, with the number of
fresh points queried before it, and the number of fresh points queried so far. -/
abbrev IndexedCache (D R : Type) := (D → Option (R × ℕ)) × ℕ

/-- The empty indexed cache. -/
def IndexedCache.empty : IndexedCache D R := (fun _ => none, 0)

/-- The answer at fresh point number `n`: `y` when `n = i` and `y` is given, otherwise a uniform
draw. -/
def freshAnswer (i : ℕ) (y : Option R) (n : ℕ) : ProbComp R :=
  match y with
  | some y => if n = i then pure y else $ᵗ R
  | none => $ᵗ R

/-- The indexed lazy random oracle that answers fresh point number `i` by `y` (when given), with
uniform sampling forwarded. With `y = none` it is the lazy random oracle. -/
def embedImpl (i : ℕ) (y : Option R) :
    QueryImpl (unifSpec + (D →ₒ R)) (StateT (IndexedCache D R) ProbComp) :=
  ⟨fun t => match t with
    | .inl n => liftM (unifSpec.query n : ProbComp (Fin (n + 1)))
    | .inr x => fun st => match st.1 x with
      | some (v, _) => pure (v, st)
      | none => do
        let v ← freshAnswer i y st.2
        pure (v, (Function.update st.1 x (some (v, st.2)), st.2 + 1))⟩

/-- A uniform-sampling query is forwarded and leaves the state unchanged. -/
theorem embedImpl_run_inl (i : ℕ) (y : Option R) (n : ℕ) (st : IndexedCache D R) :
    ((embedImpl i y (.inl n)).run st : ProbComp _) =
      (fun u => (u, st)) <$> (unifSpec.query n : ProbComp (Fin (n + 1))) := by
  rfl

/-- A random-oracle query returns a cached answer, or a fresh answer numbered by the count. -/
theorem embedImpl_run_inr (i : ℕ) (y : Option R) (x : D) (st : IndexedCache D R) :
    ((embedImpl i y (.inr x)).run st : ProbComp _) = match st.1 x with
      | some (v, _) => pure (v, st)
      | none => (fun v => (v, (Function.update st.1 x (some (v, st.2)), st.2 + 1))) <$>
          freshAnswer i y st.2 := by
  simp only [embedImpl, StateT.run]
  split <;> simp_all [map_eq_bind_pure_comp]

/-- Past fresh point number `i`, embedding `y` changes nothing: from a state that has already
queried more than `i` fresh points, the run answers as the lazy random oracle. -/
theorem run_simulateQ_embedImpl_some_of_lt (i : ℕ) (y : R) {α : Type}
    (oa : OracleComp (unifSpec + (D →ₒ R)) α) (st : IndexedCache D R) (h : i < st.2) :
    (simulateQ (embedImpl i (some y)) oa).run st = (simulateQ (embedImpl i none) oa).run st := by
  -- Induction on the computation; a fresh answer at number `st.2 ≠ i` is a uniform draw.
  induction oa using OracleComp.inductionOn generalizing st with
  | pure x => rfl
  | query_bind t k ih =>
    simp only [simulateQ_bind, simulateQ_query, OracleQuery.input_query,
      OracleQuery.cont_query, id_map, StateT.run_bind]
    rcases t with n | x
    · rw [embedImpl_run_inl, embedImpl_run_inl, bind_map_left, bind_map_left]
      exact bind_congr fun u => ih u st h
    · rw [embedImpl_run_inr, embedImpl_run_inr]
      rcases hx : st.1 x with _ | ⟨v, j⟩
      · simp only [freshAnswer, show st.2 ≠ i by omega, ite_false, bind_map_left]
        exact bind_congr fun v => ih v _ (by simp only; omega)
      · simp only [pure_bind]
        exact ih v st h

/-- **Drawing the embedded answer in advance changes nothing.** Before fresh point number `i`,
running with `y` drawn uniformly up front has the law of the lazy random oracle: `y` is used only
as the answer at fresh point number `i`, where the lazy oracle draws a uniform value too. -/
theorem evalDist_bind_run_simulateQ_embedImpl (i : ℕ) {α γ : Type} [MeasurableSpace γ]
    (oa : OracleComp (unifSpec + (D →ₒ R)) α) (st : IndexedCache D R) (h : st.2 ≤ i)
    (f : α × IndexedCache D R → ProbComp γ) :
    𝒟[($ᵗ R : ProbComp R) >>= fun y => (simulateQ (embedImpl i (some y)) oa).run st >>= f] =
      𝒟[(simulateQ (embedImpl i none) oa).run st >>= f] := by
  -- Induction on the computation. Each query step commutes with the draw of `y`; at fresh point
  -- number `i` the drawn `y` is the fresh answer, and afterwards the runs agree.
  induction oa using OracleComp.inductionOn generalizing st with
  | pure x =>
    simp only [simulateQ_pure, StateT.run_pure, pure_bind]
    exact evalDist_bind_const _ _
  | query_bind t k ih =>
    simp only [simulateQ_bind, simulateQ_query, OracleQuery.input_query,
      OracleQuery.cont_query, id_map, StateT.run_bind, bind_assoc]
    rcases t with n | x
    · simp only [embedImpl_run_inl, bind_map_left]
      rw [OracleComp.evalDist_bind_bind_swap]
      exact evalDist_bind_congr_of_support _ _ _ fun u _ => ih u st h
    · simp only [embedImpl_run_inr]
      rcases hx : st.1 x with _ | ⟨v, j⟩
      · rcases Nat.lt_or_eq_of_le h with hlt | heq
        · simp only [freshAnswer, show st.2 ≠ i by omega, ite_false, bind_map_left]
          rw [OracleComp.evalDist_bind_bind_swap]
          exact evalDist_bind_congr_of_support _ _ _ fun v _ => ih v _ (by simp only; omega)
        · simp only [freshAnswer, heq, ite_true, bind_map_left, pure_bind]
          refine evalDist_bind_congr_of_support _ _ _ fun v _ => ?_
          rw [run_simulateQ_embedImpl_some_of_lt i v _ _ (by simp only; omega)]
      · simp only [pure_bind]
        exact ih v st h

/-- The answers of an indexed cache, without their numbers. -/
def IndexedCache.answers (st : IndexedCache D R) : (D →ₒ R).QueryCache :=
  QueryCache.ofFn fun x => (st.1 x).map Prod.fst

/-- One query of `embedImpl i none`, with the numbers forgotten, is one query of the random-oracle
model. -/
theorem map_run_embedImpl_none (i : ℕ) (t : (unifSpec + (D →ₒ R)).Domain)
    (st : IndexedCache D R) :
    Prod.map id IndexedCache.answers <$> (embedImpl i none t).run st =
      ((D →ₒ R).romImpl t).run st.answers := by
  rcases t with n | x
  · rw [embedImpl_run_inl, roSim.run_apply_inl]
    simp [Functor.map_map]
  · rw [embedImpl_run_inr]
    change _ = ((D →ₒ R).randomOracle x).run st.answers
    rw [randomOracle.run_eq]
    have hx : st.answers x = (st.1 x).map Prod.fst := rfl
    rcases h : st.1 x with _ | ⟨v, j⟩
    · simp only [hx, h, Option.map_none, freshAnswer, Functor.map_map]
      rw [map_eq_bind_pure_comp]
      refine bind_congr fun v => ?_
      simp only [Function.comp_apply, Prod.map, id_eq]
      congr 2
      ext x' : 1
      by_cases hx' : x' = x
      · subst hx'; simp [IndexedCache.answers]
      · simp [IndexedCache.answers, hx', QueryCache.cacheQuery]
    · simp [hx, h]

/-- A run of `embedImpl i none`, with the numbers forgotten, is a run in the random-oracle model.
-/
theorem map_run_simulateQ_embedImpl_none (i : ℕ) {α : Type}
    (oa : OracleComp (unifSpec + (D →ₒ R)) α) (st : IndexedCache D R) :
    Prod.map id IndexedCache.answers <$> (simulateQ (embedImpl i none) oa).run st =
      (simulateQ (D →ₒ R).romImpl oa).run st.answers :=
  map_run_simulateQ_eq_of_query_map_eq _ _ _ (map_run_embedImpl_none i) oa st

/-- The invariant of an indexed cache: every entry is numbered below the count, and the entry
numbered `i` holds `y` when `y` is given. -/
def IndexedCache.Valid (i : ℕ) (y : Option R) (st : IndexedCache D R) : Prop :=
  ∀ x v k, st.1 x = some (v, k) → k < st.2 ∧ (k = i → ∀ w, y = some w → v = w)

omit [DecidableEq D] [SampleableType R] in
/-- The empty cache satisfies the invariant. -/
theorem IndexedCache.valid_empty (i : ℕ) (y : Option R) :
    IndexedCache.empty.Valid (D := D) i y := by
  intro x v k h; simp [IndexedCache.empty] at h

/-- One query keeps the invariant, never lowers the count and raises it by at most one, and
only for a random-oracle query. -/
theorem mem_support_embedImpl_run (i : ℕ) (y : Option R) (t : (unifSpec + (D →ₒ R)).Domain)
    {st : IndexedCache D R} (hst : st.Valid i y) {z}
    (hz : z ∈ support ((embedImpl i y t).run st)) :
    z.2.Valid i y ∧ st.2 ≤ z.2.2 ∧ z.2.2 ≤ st.2 + (if t.isRight then 1 else 0) ∧
      ∀ x v k, st.1 x = some (v, k) → z.2.1 x = some (v, k) := by
  rcases t with n | x
  · rw [embedImpl_run_inl, support_map] at hz
    obtain ⟨u, _, rfl⟩ := hz
    exact ⟨hst, le_rfl, by simp, fun _ _ _ h => h⟩
  · rw [embedImpl_run_inr] at hz
    rcases hx : st.1 x with _ | ⟨v, j⟩ <;> rw [hx] at hz
    · rw [support_map] at hz
      obtain ⟨v, hv, rfl⟩ := hz
      refine ⟨fun x' v' k h => ?_, by simp, by simp, fun x' v' k h => ?_⟩
      · dsimp only at h ⊢
        by_cases hx' : x' = x
        · subst hx'
          simp only [Function.update_self, Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          refine ⟨by simp, fun hk w hw => ?_⟩
          subst hw
          simpa [freshAnswer, hk] using hv
        · rw [Function.update_of_ne hx'] at h
          exact ⟨by have := (hst x' v' k h).1; omega, (hst x' v' k h).2⟩
      · have hx' : x' ≠ x := by rintro rfl; simp [hx] at h
        dsimp only
        rw [Function.update_of_ne hx']; exact h
    · simp only [support_pure, Set.mem_singleton_iff] at hz
      subst hz
      exact ⟨hst, le_rfl, by simp, fun _ _ _ h => h⟩

/-- Along a run of a computation making at most `n` random-oracle queries, the invariant holds,
the count grows by at most `n`, and entries persist. -/
theorem mem_support_run_simulateQ_embedImpl (i : ℕ) (y : Option R) {α : Type}
    (oa : OracleComp (unifSpec + (D →ₒ R)) α) (n : ℕ)
    (hn : oa.IsQueryBoundP (fun t => t.isRight = true) n) {st : IndexedCache D R}
    (hst : st.Valid i y)
    {z} (hz : z ∈ support ((simulateQ (embedImpl i y) oa).run st)) :
    z.2.Valid i y ∧ z.2.2 ≤ st.2 + n ∧
      ∀ x v k, st.1 x = some (v, k) → z.2.1 x = some (v, k) := by
  induction oa using OracleComp.inductionOn generalizing st n with
  | pure a =>
    simp only [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hz
    subst hz
    exact ⟨hst, by simp, fun _ _ _ h => h⟩
  | query_bind t k ih =>
    rw [isQueryBoundP_query_bind_iff] at hn
    simp only [simulateQ_bind, simulateQ_query, OracleQuery.input_query,
      OracleQuery.cont_query, id_map, StateT.run_bind, mem_support_bind_iff] at hz
    obtain ⟨w, hw, hz⟩ := hz
    obtain ⟨hv, hle, hcount, hpers⟩ := mem_support_embedImpl_run i y t hst hw
    obtain ⟨hv', hcount', hpers'⟩ := ih w.1 _ (hn.2 w.1) hv hz
    refine ⟨hv', ?_, fun x v k h => hpers' x v k (hpers x v k h)⟩
    rcases t with m | x
    · simp at hcount hcount'
      omega
    · simp at hn hcount hcount'
      omega

/-- After a random-oracle query at `x`, the cache holds the answer at `x`. -/
theorem mem_support_embedImpl_run_inr (i : ℕ) (y : Option R) (x : D) (st : IndexedCache D R)
    {z} (hz : z ∈ support ((embedImpl i y (.inr x)).run st)) :
    ∃ k, z.2.1 x = some (z.1, k) := by
  rw [embedImpl_run_inr] at hz
  rcases hx : st.1 x with _ | ⟨v, j⟩ <;> rw [hx] at hz
  · rw [support_map] at hz
    obtain ⟨v, _, rfl⟩ := hz
    exact ⟨st.2, by simp⟩
  · simp only [support_pure, Set.mem_singleton_iff] at hz
    subst hz
    exact ⟨j, hx⟩

/-- A computation that outputs a point, followed by a random-oracle query at that point. -/
def withFinal {β : Type} (A : OracleComp (unifSpec + (D →ₒ R)) (D × β)) :
    OracleComp (unifSpec + (D →ₒ R)) (D × β × R) :=
  A >>= fun z => (liftM ((unifSpec + (D →ₒ R)).query (.inr z.1)) : OracleComp _ R) >>= fun h =>
    pure (z.1, z.2, h)

omit [DecidableEq D] [SampleableType R] in
/-- The final query adds one random-oracle query. -/
theorem isQueryBoundP_withFinal {β : Type} (A : OracleComp (unifSpec + (D →ₒ R)) (D × β))
    (q : ℕ) (hA : A.IsQueryBoundP (fun t => t.isRight = true) q) :
    (withFinal A).IsQueryBoundP (fun t => t.isRight = true) (q + 1) :=
  isQueryBoundP_bind hA fun _ _ =>
    isQueryBoundP_bind_le (n := 1) (m := 0) (by simp) (fun _ _ => by simp) (by omega)

/-- At the end of a run of `withFinal A`, the cache holds the final answer at the output point.
-/
theorem mem_support_run_withFinal (i : ℕ) (y : Option R) {β : Type}
    (A : OracleComp (unifSpec + (D →ₒ R)) (D × β)) (st : IndexedCache D R)
    {z} (hz : z ∈ support ((simulateQ (embedImpl i y) (withFinal A)).run st)) :
    ∃ k, z.2.1 z.1.1 = some (z.1.2.2, k) := by
  simp only [withFinal, simulateQ_bind, simulateQ_query, OracleQuery.input_query,
    OracleQuery.cont_query, id_map, simulateQ_pure, StateT.run_bind, StateT.run_pure,
    mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hz
  obtain ⟨w, _, u, hu, rfl⟩ := hz
  exact mem_support_embedImpl_run_inr i y _ _ hu

/-- A run of `withFinal A` from the empty indexed cache. -/
def embedRun (i : ℕ) (y : Option R) {β : Type}
    (A : OracleComp (unifSpec + (D →ₒ R)) (D × β)) :
    ProbComp ((D × β × R) × IndexedCache D R) :=
  (simulateQ (embedImpl i y) (withFinal A)).run IndexedCache.empty

/-- **The reduction that embeds a target.** Given a target `y`, guess the number `i` of the fresh
random-oracle query that the output point first reaches, answer that query by `y`, and report
the forger's output with whether the guess was right. -/
def embedReduction {β : Type} (q : ℕ) (A : OracleComp (unifSpec + (D →ₒ R)) (D × β))
    (y : R) : ProbComp (β × Bool) := do
  let i ← $ᵗ Fin (q + 1)
  let z ← embedRun i.val (some y) A
  pure (z.1.2.1, decide ((z.2.1 z.1.1).map Prod.snd = some i.val))

/-- The embedding experiment: a uniform target, and the reduction run on it. -/
def embedGame {β : Type} (q : ℕ) (A : OracleComp (unifSpec + (D →ₒ R)) (D × β)) :
    ProbComp (R × β × Bool) := do
  let y ← $ᵗ R
  let r ← embedReduction q A y
  pure (y, r)

omit [DecidableEq D] [SampleableType R] in
/-- The empty indexed cache has no answers. -/
theorem IndexedCache.answers_empty : (IndexedCache.empty : IndexedCache D R).answers = ∅ := by
  rfl

/-- **Guessing the query that a forgery uses.** For `A` making at most `q` random-oracle queries,
the probability that its output `(x, b)` wins against the random-oracle value at `x` is `q + 1`
times the probability that the embedding reduction, run on a uniform target `y`, guesses right and
`b` wins against `y`. No hypothesis on `win`: the guess is right with probability `1 / (q + 1)`, and
on a right guess the oracle's value at `x` is `y`. -/
theorem prEvent_romImpl_withFinal_eq {β : Type} (q : ℕ)
    (A : OracleComp (unifSpec + (D →ₒ R)) (D × β))
    (hA : A.IsQueryBoundP (fun t => t.isRight = true) q) (win : β → R → Prop) :
    Pr{let z ← (simulateQ (D →ₒ R).romImpl (withFinal A)).run' ∅}[win z.2.1 z.2.2] =
      (q + 1) * Pr{let r ← embedGame q A}[r.2.2 = true ∧ win r.2.1 r.1] := by
  -- Forgetting the numbers, the lazy oracle is `embedImpl _ none`. Split the event by the
  -- number of the output point's entry; at number `k`, draw the target first and embed it at `k`
  -- (same law), where the final answer is the target. The reduction averages over `k`.
  have h1 : (simulateQ (D →ₒ R).romImpl (withFinal A)).run' ∅ =
      Prod.fst <$> embedRun 0 none A := by
    rw [StateT.run'_eq, ← IndexedCache.answers_empty, ← map_run_simulateQ_embedImpl_none 0,
      Functor.map_map]
    rfl
  have hval : ∀ i y z, z ∈ support (embedRun i y A) → z.2.Valid i y ∧ z.2.2 ≤ q + 1 :=
    fun i y z hz => by
      obtain ⟨hv, hc, -⟩ := mem_support_run_simulateQ_embedImpl i y _ (q + 1)
        (isQueryBoundP_withFinal A q hA) (IndexedCache.valid_empty i y) hz
      exact ⟨hv, by simpa [IndexedCache.empty] using hc⟩
  have hsplit : Pr{let z ← embedRun 0 none A}[win z.1.2.1 z.1.2.2] =
      ∑ k ∈ Finset.range (q + 1), Pr{let z ← embedRun 0 none A}[win z.1.2.1 z.1.2.2 ∧
        (z.2.1 z.1.1).map Prod.snd = some k] := by
    refine prEvent_eq_sum_of_support _ _ _ _
      (fun z hz => ⟨fun hw => ?_, fun ⟨k, _, hk⟩ => hk.1⟩) ?_
    · obtain ⟨k, hk⟩ := mem_support_run_withFinal 0 none A _ hz
      obtain ⟨hv, hc⟩ := hval 0 none z hz
      exact ⟨k, Finset.mem_range.2 (by have := (hv _ _ _ hk).1; omega), hw, by simp [hk]⟩
    · intro z _ i _ j _ hi hj
      exact Option.some_injective _ (hi.2.symm.trans hj.2)
  have hterm : ∀ k ∈ Finset.range (q + 1),
      Pr{let z ← embedRun 0 none A}[win z.1.2.1 z.1.2.2 ∧ (z.2.1 z.1.1).map Prod.snd = some k] =
      prEvent (($ᵗ R : ProbComp R) >>= fun y => embedRun k (some y) A >>= fun z =>
        pure ((z.2.1 z.1.1).map Prod.snd = some k ∧ win z.1.2.1 y)) := by
    intro k hk
    have hnone : embedRun 0 none A = embedRun k none A := rfl
    rw [hnone, ← bind_pure_comp]
    trans prEvent (($ᵗ R : ProbComp R) >>= fun y => embedRun k (some y) A >>= fun z =>
        pure (win z.1.2.1 z.1.2.2 ∧ (z.2.1 z.1.1).map Prod.snd = some k))
    · rw [prEvent_def, prEvent_def]
      exact congrArg (· {True}) (evalDist_bind_run_simulateQ_embedImpl (D := D) (R := R) k
        (γ := Prop) (withFinal A) IndexedCache.empty (Nat.zero_le k) _).symm
    · refine prEvent_bind_congr_of_support _ _ _ fun y _ => ?_
      refine prEvent_bind_congr_of_support _ _ _ fun z hz => ?_
      obtain ⟨j, hj⟩ := mem_support_run_withFinal k (some y) A _ hz
      have hy := (hval k (some y) z hz).1 _ _ _ hj
      congr 2
      apply propext
      constructor
      · rintro ⟨hw, hk'⟩
        simp only [hj, Option.map_some, Option.some.injEq] at hk'
        rw [← hy.2 hk' y rfl]
        exact ⟨by simp [hj, hk'], hw⟩
      · rintro ⟨hk', hw⟩
        simp only [hj, Option.map_some, Option.some.injEq] at hk'
        rw [hy.2 hk' y rfl]
        exact ⟨hw, by simp [hj, hk']⟩
  rw [h1, Functor.map_map]
  change Pr{let z ← embedRun 0 none A}[win z.1.2.1 z.1.2.2] = _
  rw [hsplit, Finset.sum_congr rfl hterm]
  have hgame : Pr{let r ← embedGame q A}[r.2.2 = true ∧ win r.2.1 r.1] =
      prEvent (($ᵗ Fin (q + 1) : ProbComp _) >>= fun i => ($ᵗ R : ProbComp R) >>= fun y =>
        embedRun i.val (some y) A >>= fun z =>
          pure ((z.2.1 z.1.1).map Prod.snd = some i.val ∧ win z.1.2.1 y)) := by
    simp only [embedGame, embedReduction, map_bind, bind_assoc, pure_bind, map_pure,
      decide_eq_true_eq]
    exact prEvent_bind_bind_swap_of_uniform _ _ _
  have havg := SampleableType.natCast_card_mul_prEvent_uniformSample_bind (α := Fin (q + 1))
    (fun i => ($ᵗ R : ProbComp R) >>= fun y => embedRun i.val (some y) A >>= fun z =>
      pure ((z.2.1 z.1.1).map Prod.snd = some i.val ∧ win z.1.2.1 y)) (fun P => P)
  simp only [Fintype.card_fin, Nat.cast_add, Nat.cast_one, show (fun P : Prop => P) = id from rfl,
    id_map] at havg
  rw [hgame, havg]
  exact (Fin.sum_univ_eq_sum_range (fun k => prEvent (($ᵗ R : ProbComp R) >>= fun y =>
    embedRun k (some y) A >>= fun z =>
      pure ((z.2.1 z.1.1).map Prod.snd = some k ∧ win z.1.2.1 y))) (q + 1)).symm

end Assay.RandomOracle
