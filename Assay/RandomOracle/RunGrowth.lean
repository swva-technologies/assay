/-
  Assay - machine-checked cryptographic reference specifications
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/hatter6822/Orbcrypt/blob/main/LICENSE
-/

module

public import Assay.RandomOracle.CachedRun

/-!
# How a stateful run changes its state, from a query bound

A program run against a stateful handler `impl` changes the state only through its queries. If
each query that satisfies `P` raises a measure `R` of the state by at most one, and every other
query leaves it no larger, then a run of a program making at most `q` queries that satisfy `P`
raises `R` by at most `q` (`le_add_of_mem_support_run_of_isQueryBoundP`). Likewise, a property of
the state that every query outside `P` keeps holds after a run that makes no query in `P`
(`of_mem_support_run_of_isQueryBoundP_zero`).

Typical uses bound the cache entries a signer adds under some call sites, or show that a phase of
a computation leaves the cache unchanged outside the call sites it asks.

## Main statements

* `Assay.RandomOracle.le_add_of_mem_support_run_of_isQueryBoundP` — a measure of the state grows
  by at most the query bound.
* `Assay.RandomOracle.of_mem_support_run_of_isQueryBoundP_zero` — a property kept by every query
  outside `P` survives a run with no query in `P`.
-/

@[expose] public section

open OracleSpec OracleComp
open scoped ENNReal

namespace Assay.RandomOracle

variable {ι σ : Type} {spec : OracleSpec ι}

/-- **A measure of the state grows by at most the query bound.** If each query satisfying `P`
raises `R` by at most one and every other query does not raise it, a run of a program with at
most `q` queries satisfying `P` raises `R` by at most `q`. -/
theorem le_add_of_mem_support_run_of_isQueryBoundP (impl : QueryImpl spec (StateT σ ProbComp))
    (R : σ → ℝ≥0∞) (P : ι → Prop) [DecidablePred P]
    (hP : ∀ t s, ∀ z ∈ support ((impl t).run s), R z.2 ≤ R s + if P t then 1 else 0)
    {α : Type} (oa : OracleComp spec α) {q : ℕ} (hq : IsQueryBoundP oa P q) (s : σ) :
    ∀ z ∈ support ((simulateQ impl oa).run s), R z.2 ≤ R s + q := by
  -- Induction on the program; a query in `P` spends one unit of the budget.
  induction oa using OracleComp.inductionOn generalizing s q with
  | pure a =>
    intro z hz
    simp only [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hz
    subst hz
    exact le_self_add
  | query_bind t k ih =>
    intro z hz
    rw [isQueryBoundP_query_bind_iff] at hq
    simp only [simulateQ_query_bind, StateT.run_bind, mem_support_bind_iff] at hz
    obtain ⟨y, hy, hz⟩ := hz
    have hstep := hP t s y hy
    by_cases hPt : P t
    · have hpos : 0 < q := hq.1.resolve_left (not_not.2 hPt)
      have h := ih y.1 (hq.2 y.1) y.2 z hz
      simp only [hPt, ↓reduceIte] at h hstep
      calc R z.2 ≤ R y.2 + ↑(q - 1) := h
        _ ≤ R s + 1 + ↑(q - 1) := add_le_add hstep le_rfl
        _ = R s + q := by
          rw [add_assoc]
          congr 1
          rw [← Nat.cast_one, ← Nat.cast_add]
          congr 1
          omega
    · have h := ih y.1 (hq.2 y.1) y.2 z hz
      simp only [hPt, ↓reduceIte, add_zero] at h hstep
      exact h.trans (add_le_add hstep le_rfl)

/-- **A property kept by every query outside `P` survives a run with no query in `P`.** -/
theorem of_mem_support_run_of_isQueryBoundP_zero (impl : QueryImpl spec (StateT σ ProbComp))
    (Q : σ → Prop) (P : ι → Prop) [DecidablePred P]
    (hQ : ∀ t, ¬P t → ∀ s, Q s → ∀ z ∈ support ((impl t).run s), Q z.2)
    {α : Type} (oa : OracleComp spec α) (hq : IsQueryBoundP oa P 0) (s : σ) (hs : Q s) :
    ∀ z ∈ support ((simulateQ impl oa).run s), Q z.2 := by
  -- Induction on the program; no query of the run lies in `P`.
  induction oa using OracleComp.inductionOn generalizing s with
  | pure a =>
    intro z hz
    simp only [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hz
    exact hz ▸ hs
  | query_bind t k ih =>
    intro z hz
    rw [isQueryBoundP_query_bind_iff] at hq
    simp only [simulateQ_query_bind, StateT.run_bind, mem_support_bind_iff] at hz
    obtain ⟨y, hy, hz⟩ := hz
    have hPt : ¬P t := fun h => absurd (hq.1.resolve_left (not_not.2 h)) (lt_irrefl 0)
    exact ih y.1 (by simpa [hPt] using hq.2 y.1) y.2 (hQ t hPt s hs y hy) z hz

end Assay.RandomOracle
