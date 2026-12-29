/-
Copyright (c) 2026 Adam Hall. All rights reserved.
Released under the GNU General Public License v3.0 or later; see LICENSE.
Authors: Adam Hall
-/

module

public import Assay.RandomOracle.Sampling
public import VCVio.OracleComp.SimSemantics.StateT.Basic
public import VCVio.OracleComp.QueryTracking.QueryBound.Basic

/-!
# Draws that are recorded and never read

A handler whose state carries a record of draws: each query runs a step `base` on the rest of
the state, which also names some labels, and then draws a value for each label from `D` and
appends it to the record (`recordDrawsImpl`). Nothing reads the record, so the draws can be made
after the whole run: the run has the law of the run that only records the labels (`countImpl`),
followed by the draws (`run_simulateQ_recordDrawsImpl_evalDistEq`). Events of the draws are then
bounded with the run fixed: a draw in a given set (`prEvent_mapM_exists_mem_le`) or two equal
draws (`prEvent_mapM_not_nodup_le`).

## Main definitions

* `Assay.RandomOracle.countImpl` — the handler that records the labels.
* `Assay.RandomOracle.recordDrawsImpl` — the handler that records a draw for each label.

## Main statements

* `Assay.RandomOracle.run_simulateQ_recordDrawsImpl_evalDistEq` — the draws can be made last; also
  beside another handler (`run_simulateQ_parallelStateT_recordDrawsImpl_evalDistEq`).
* `Assay.RandomOracle.le_add_of_mem_support_simulateQ_run` — a measure of the state that grows by
  one per counted query grows by at most the query bound.
* `Assay.RandomOracle.prEvent_mapM_exists_mem_le` — some draw lies in a given set.
* `Assay.RandomOracle.prEvent_mapM_not_nodup_le` — two draws are equal.
-/

@[expose] public section

open OracleSpec OracleComp
open scoped ENNReal

namespace Assay.RandomOracle

variable {ι : Type} {spec : OracleSpec ι} {σ κ K : Type}

/-- The handler that runs `base` and appends the labels it names to the record. -/
def countImpl (base : (t : spec.Domain) → σ → ProbComp (spec.Range t × σ × List κ)) :
    QueryImpl spec (StateT (σ × List κ) ProbComp) where
  toFun t := StateT.mk fun s => (fun z => (z.1, z.2.1, s.2 ++ z.2.2)) <$> base t s.1

/-- The handler that runs `base` and appends a draw from `D` for each label it names. -/
def recordDrawsImpl (base : (t : spec.Domain) → σ → ProbComp (spec.Range t × σ × List κ))
    (D : κ → ProbComp K) : QueryImpl spec (StateT (σ × List K) ProbComp) where
  toFun t := StateT.mk fun s => do
    let z ← base t s.1
    let ks ← z.2.2.mapM D
    pure (z.1, z.2.1, s.2 ++ ks)

variable (base : (t : spec.Domain) → σ → ProbComp (spec.Range t × σ × List κ))

/-- One query of `countImpl`: run `base` and append its labels to the record. -/
theorem countImpl_run (t : spec.Domain) (s : σ × List κ) :
    (countImpl base t).run s = (fun z => (z.1, z.2.1, s.2 ++ z.2.2)) <$> base t s.1 := rfl

/-- One query of `recordDrawsImpl`: run `base`, draw a value for each label and append the
draws to the record. -/
theorem recordDrawsImpl_run (D : κ → ProbComp K) (t : spec.Domain) (s : σ × List K) :
    (recordDrawsImpl base D t).run s = (do
      let z ← base t s.1
      let ks ← z.2.2.mapM D
      pure (z.1, z.2.1, s.2 ++ ks)) := rfl

/-- The counting run from a nonempty record appends to it. -/
theorem run_simulateQ_countImpl {α : Type} (oa : OracleComp spec α) (s : σ) (c : List κ) :
    (simulateQ (countImpl base) oa).run (s, c) =
      (fun z => (z.1, z.2.1, c ++ z.2.2)) <$> (simulateQ (countImpl base) oa).run (s, []) := by
  induction oa using OracleComp.inductionOn generalizing s c with
  | pure a => simp
  | query_bind t k ih =>
    simp only [simulateQ_bind, simulateQ_query, StateT.run_bind, OracleQuery.cont_query,
      OracleQuery.input_query, id_map]
    simp only [countImpl_run, bind_map_left, map_bind]
    refine bind_congr fun z => ?_
    rw [ih z.1 z.2.1 (c ++ z.2.2), ih z.1 z.2.1 ([] ++ z.2.2)]
    simp [Functor.map_map, List.append_assoc]

/-- **Draws that nothing reads can be made last**: the run that appends a draw for each label has
the law of the run that records the labels, followed by their draws. -/
theorem run_simulateQ_recordDrawsImpl_evalDistEq (D : κ → ProbComp K) {α : Type}
    (oa : OracleComp spec α) (s : σ) (l : List K) :
    (simulateQ (recordDrawsImpl base D) oa).run (s, l) =ᵈ (do
      let z ← (simulateQ (countImpl base) oa).run (s, [])
      let ks ← z.2.2.mapM D
      pure (z.1, z.2.1, l ++ ks)) := by
  induction oa using OracleComp.inductionOn generalizing s l with
  | pure a => simp
  | query_bind t k ih =>
    simp only [simulateQ_bind, simulateQ_query, StateT.run_bind, OracleQuery.cont_query,
      OracleQuery.input_query, id_map, recordDrawsImpl_run, countImpl_run, bind_assoc, pure_bind,
      bind_map_left]
    refine EvalDistEq.bind_right _ fun z => ?_
    rw [run_simulateQ_countImpl base (k z.1) z.2.1 ([] ++ z.2.2)]
    simp only [bind_map_left, List.nil_append, List.mapM_append, bind_assoc, pure_bind]
    refine (EvalDistEq.bind_right _ fun ks => ih z.1 z.2.1 (l ++ ks)).trans ?_
    refine (EvalDistEq.bind_bind_swap _ _ _).trans ?_
    refine EvalDistEq.bind_right _ fun w => EvalDistEq.bind_right _ fun a => ?_
    simp [List.append_assoc]

/-- Beside another handler, the counting run from a nonempty record appends to it. -/
theorem run_simulateQ_parallelStateT_countImpl {ι₀ A : Type} {spec₀ : OracleSpec ι₀}
    (O : QueryImpl spec₀ (StateT A ProbComp)) {α : Type} (oa : OracleComp (spec₀ + spec) α)
    (a : A) (s : σ) (c : List κ) :
    (simulateQ (O.parallelStateT (countImpl base)) oa).run (a, s, c) =
      (fun z => (z.1, z.2.1, z.2.2.1, c ++ z.2.2.2)) <$>
        (simulateQ (O.parallelStateT (countImpl base)) oa).run (a, s, []) := by
  induction oa using OracleComp.inductionOn generalizing a s c with
  | pure a => simp
  | query_bind t k ih =>
    simp only [simulateQ_bind, simulateQ_query, StateT.run_bind, OracleQuery.cont_query,
      OracleQuery.input_query, id_map]
    rcases t with t | t
    · rw [show ((O.parallelStateT (countImpl base)) (.inl t)).run (a, s, c) =
          (fun y => (y.1, (y.2, (s, c)))) <$> (O t).run a from rfl,
        show ((O.parallelStateT (countImpl base)) (.inl t)).run (a, s, []) =
          (fun y => (y.1, (y.2, (s, [])))) <$> (O t).run a from rfl]
      simp only [bind_map_left, map_bind]
      refine bind_congr fun z => ?_
      rw [ih z.1 z.2 s c]
    · rw [show ((O.parallelStateT (countImpl base)) (.inr t)).run (a, s, c) =
          (fun y => (y.1, (a, y.2))) <$> (countImpl base t).run (s, c) from rfl,
        show ((O.parallelStateT (countImpl base)) (.inr t)).run (a, s, []) =
          (fun y => (y.1, (a, y.2))) <$> (countImpl base t).run (s, []) from rfl]
      simp only [countImpl_run, Functor.map_map, bind_map_left, map_bind]
      refine bind_congr fun z => ?_
      rw [ih z.1 a z.2.1 (c ++ z.2.2), ih z.1 a z.2.1 ([] ++ z.2.2)]
      simp [Functor.map_map, List.append_assoc]

/-- **Draws that nothing reads can be made last, beside another handler**: as
`run_simulateQ_recordDrawsImpl_evalDistEq`, with the queries of another handler on its own state. -/
theorem run_simulateQ_parallelStateT_recordDrawsImpl_evalDistEq {ι₀ A : Type}
    {spec₀ : OracleSpec ι₀}
    (O : QueryImpl spec₀ (StateT A ProbComp)) (D : κ → ProbComp K) {α : Type}
    (oa : OracleComp (spec₀ + spec) α) (a : A) (s : σ) (l : List K) :
    (simulateQ (O.parallelStateT (recordDrawsImpl base D)) oa).run (a, s, l) =ᵈ (do
      let z ← (simulateQ (O.parallelStateT (countImpl base)) oa).run (a, s, [])
      let ks ← z.2.2.2.mapM D
      pure (z.1, z.2.1, z.2.2.1, l ++ ks)) := by
  induction oa using OracleComp.inductionOn generalizing a s l with
  | pure a => simp
  | query_bind t k ih =>
    simp only [simulateQ_bind, simulateQ_query, StateT.run_bind, OracleQuery.cont_query,
      OracleQuery.input_query, id_map]
    rcases t with t | t
    · rw [show ((O.parallelStateT (recordDrawsImpl base D)) (.inl t)).run (a, s, l) =
          (fun y => (y.1, (y.2, (s, l)))) <$> (O t).run a from rfl,
        show ((O.parallelStateT (countImpl base)) (.inl t)).run (a, s, []) =
          (fun y => (y.1, (y.2, (s, [])))) <$> (O t).run a from rfl]
      simp only [bind_map_left, bind_assoc]
      exact EvalDistEq.bind_right _ fun z => ih z.1 z.2 s l
    · rw [show ((O.parallelStateT (recordDrawsImpl base D)) (.inr t)).run (a, s, l) =
          (fun y => (y.1, (a, y.2))) <$> (recordDrawsImpl base D t).run (s, l) from rfl,
        show ((O.parallelStateT (countImpl base)) (.inr t)).run (a, s, []) =
          (fun y => (y.1, (a, y.2))) <$> (countImpl base t).run (s, []) from rfl]
      simp only [recordDrawsImpl_run, countImpl_run, bind_assoc, pure_bind, bind_map_left, map_bind,
        Functor.map_map]
      refine EvalDistEq.bind_right _ fun z => ?_
      rw [run_simulateQ_parallelStateT_countImpl base O (k z.1) a z.2.1 ([] ++ z.2.2)]
      simp only [bind_map_left, List.nil_append, List.mapM_append, bind_assoc, pure_bind]
      refine (EvalDistEq.bind_right _ fun ks => ih z.1 a z.2.1 (l ++ ks)).trans ?_
      refine (EvalDistEq.bind_bind_swap _ _ _).trans ?_
      refine EvalDistEq.bind_right _ fun w => EvalDistEq.bind_right _ fun a => ?_
      simp [List.append_assoc]

/-- **A quantity of the state grows by at most the number of counted queries**: if each counted
step adds at most one and every other step adds nothing, a run with at most `q` counted queries
ends at most `q` above its start. -/
theorem le_add_of_mem_support_simulateQ_run {ι' τ : Type} {spec' : OracleSpec ι'}
    (impl : QueryImpl spec' (StateT τ ProbComp)) (P : spec'.Domain → Prop) [DecidablePred P]
    (μ : τ → ℕ)
    (hstep : ∀ t s z, z ∈ support ((impl t).run s) → μ z.2 ≤ μ s + if P t then 1 else 0) :
    ∀ {α : Type} (oa : OracleComp spec' α) {q : ℕ}, IsQueryBoundP oa P q →
      ∀ s {z}, z ∈ support ((simulateQ impl oa).run s) → μ z.2 ≤ μ s + q := by
  intro α oa
  induction oa using OracleComp.inductionOn with
  | pure a =>
    intro q _ s z hz
    simp only [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hz
    subst hz; dsimp only; omega
  | query_bind t k ih =>
    intro q hq s z hz
    rw [isQueryBoundP_query_bind_iff] at hq
    simp only [simulateQ_bind, simulateQ_query, StateT.run_bind, OracleQuery.cont_query,
      OracleQuery.input_query, id_map, support_bind, Set.mem_iUnion] at hz
    obtain ⟨y, hy, hz⟩ := hz
    have h1 := hstep t s y hy
    have h2 := ih y.1 (hq.2 y.1) y.2 hz
    by_cases hp : P t
    · have := hq.1.resolve_left (not_not.2 hp)
      simp only [hp, ↓reduceIte] at h1 h2; omega
    · simp only [hp, ↓reduceIte] at h1 h2; omega

/-! ## Events of the draws -/

/-- An event of a draw paired with an independent draw is at most its probability alone. -/
theorem prEvent_bind_fst_le {α β : Type} (mx : ProbComp α) (my : ProbComp β) (P : α → Prop) :
    Pr{let x ← mx; let _y ← my}[P x] ≤ Pr{let x ← mx}[P x] := by
  classical
  have h := prEvent_bind_mono_of_forall_le mx (fun x => (fun _ => x) <$> my) pure P P fun x => by
    by_cases hx : P x
    · simp [hx]
    · simp [hx]
  simpa using h

/-- **Some draw lies in a set**: at most the number of draws times a bound on each. -/
theorem prEvent_mapM_exists_mem_le (D : κ → ProbComp K) (S : K → Prop) {ε : ℝ≥0∞}
    (h : ∀ i, Pr{let k ← D i}[S k] ≤ ε) (L : List κ) :
    Pr{let ks ← L.mapM D}[∃ k ∈ ks, S k] ≤ L.length * ε := by
  induction L with
  | nil => simp
  | cons i L ih =>
    have hor : Pr{let ks ← (i :: L).mapM D}[∃ k ∈ ks, S k] =
        Pr{let k ← D i; let ks ← L.mapM D}[S k ∨ ∃ x ∈ ks, S x] := by
      simp [List.mapM_cons]
    rw [hor]
    refine (prEvent_bind_bind_or_le _ _ _ _).trans ?_
    have h2 : Pr{let k ← D i; let ks ← L.mapM D}[∃ x ∈ ks, S x] ≤ L.length * ε := by
      have := prEvent_bind_le_of_forall_le (D i) (fun _ => L.mapM D)
        (fun ks => ∃ x ∈ ks, S x) fun _ => ih
      simpa using this
    calc _ ≤ ε + L.length * ε :=
          add_le_add ((prEvent_bind_fst_le (D i) (L.mapM D) S).trans (h i)) h2
      _ = (i :: L).length * ε := by push_cast [List.length_cons]; ring

/-- A draw lies in a list with probability at most its length times a bound on each value. -/
theorem prEvent_mem_list_le (mx : ProbComp K) {δ : ℝ≥0∞} (h : ∀ y, Pr{let k ← mx}[k = y] ≤ δ)
    (ks : List K) : Pr{let k ← mx}[k ∈ ks] ≤ ks.length * δ := by
  induction ks with
  | nil =>
    refine (prEvent_mono_of_support mx _ (fun _ => False) fun _ _ hk => by simp at hk).trans ?_
    simp
  | cons y ks ih =>
    calc Pr{let k ← mx}[k ∈ y :: ks] ≤ Pr{let k ← mx}[k = y ∨ k ∈ ks] :=
          prEvent_mono_of_support mx _ _ fun k _ hk => List.mem_cons.1 hk
      _ ≤ δ + ks.length * δ := (prEvent_or_le _ _ _).trans (add_le_add (h y) ih)
      _ = (y :: ks).length * δ := by push_cast [List.length_cons]; ring

/-- **Two draws are equal** with probability at most the number of pairs times a bound on each
value of a draw. -/
theorem prEvent_mapM_not_nodup_le (D : κ → ProbComp K) {δ : ℝ≥0∞}
    (h : ∀ i y, Pr{let k ← D i}[k = y] ≤ δ) (L : List κ) :
    Pr{let ks ← L.mapM D}[¬ ks.Nodup] ≤ L.length.choose 2 * δ := by
  induction L with
  | nil => simp
  | cons i L ih =>
    have hor : Pr{let ks ← (i :: L).mapM D}[¬ ks.Nodup] =
        Pr{let k ← D i; let ks ← L.mapM D}[k ∈ ks ∨ ¬ ks.Nodup] := by
      simp [List.mapM_cons, List.nodup_cons, or_iff_not_imp_left]
    rw [hor]
    refine (prEvent_bind_bind_or_le _ _ _ _).trans ?_
    have h1 : Pr{let k ← D i; let ks ← L.mapM D}[k ∈ ks] ≤ L.length * δ := by
      rw [prEvent_bind_map_swap]
      have := prEvent_bind_le_of_forall_le_of_support (L.mapM D)
        (fun ks => (fun k => (k, ks)) <$> D i) (fun z => z.1 ∈ z.2) fun ks hks => by
          have hlen := (length_forall_of_mem_support_mapM D (fun _ => True)
            (fun _ _ _ => trivial) L ks hks).1
          simpa [hlen] using prEvent_mem_list_le (D i) (h i) ks
      simpa using this
    have h2 : Pr{let k ← D i; let ks ← L.mapM D}[¬ ks.Nodup] ≤ L.length.choose 2 * δ := by
      have := prEvent_bind_le_of_forall_le (D i) (fun _ => L.mapM D)
        (fun ks => ¬ ks.Nodup) fun _ => ih
      simpa using this
    calc _ ≤ L.length * δ + L.length.choose 2 * δ := add_le_add h1 h2
      _ = (i :: L).length.choose 2 * δ := by
        rw [List.length_cons, Nat.choose_succ_succ, Nat.choose_one_right]; push_cast; ring

end Assay.RandomOracle
