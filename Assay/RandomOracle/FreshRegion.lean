/-
Copyright (c) 2026 Adam Hall. All rights reserved.
Released under the GNU General Public License v3.0 or later; see LICENSE.
Authors: Adam Hall
-/

module

public import VCVio.OracleComp.QueryTracking.RandomOracle.Basic
public import VCVio.OracleComp.QueryTracking.QueryBound.Simulation

/-!
# A lazy random oracle on a region nobody has asked

A program whose queries all lie in a region `P` of the inputs, run against the lazy random oracle
from a cache with no entry in `P`, runs as it would from the empty cache: its output and the
entries it adds are those of the run from `∅`, and the final cache is the initial cache with those
entries added (`run_simulateQ_randomOracle_eq_map_empty`). So the answers it gets are a fresh
random function on `P`, independent of everything cached before. The same holds beside any other
stateful handler, for a program whose queries to the random oracle lie in `P`
(`run_simulateQ_parallelStateT_randomOracle_eq_map_empty`).

## Main statements

* `Assay.RandomOracle.run_simulateQ_randomOracle_eq_map_empty` — a run on a fresh region is the
  run from the empty cache, its entries added to the initial cache.
* `Assay.RandomOracle.run_simulateQ_parallelStateT_randomOracle_eq_map_empty` — the same beside
  another stateful handler.
-/

@[expose] public section

open OracleComp OracleSpec

namespace Assay.RandomOracle

variable {ι : Type} [DecidableEq ι] {spec : OracleSpec ι}
  [∀ t : spec.Domain, SampleableType (spec.Range t)]

/-- The cache `c` on the region `P` and `base` elsewhere. -/
def overRegion (P : ι → Prop) [DecidablePred P] (base c : spec.QueryCache) : spec.QueryCache :=
  QueryCache.ofFn fun t => if P t then c t else base t

omit [DecidableEq ι] [∀ t : spec.Domain, SampleableType (spec.Range t)] in
/-- Off the region, `overRegion` reads the base cache; on it, the other cache. -/
@[simp] theorem overRegion_apply (P : ι → Prop) [DecidablePred P] (base c : spec.QueryCache)
    (t : ι) : overRegion P base c t = if P t then c t else base t := by
  simp [overRegion]

omit [DecidableEq ι] [∀ t : spec.Domain, SampleableType (spec.Range t)] in
/-- A cache with no entry in the region is itself over the region on the empty cache. -/
theorem overRegion_empty (P : ι → Prop) [DecidablePred P] (base : spec.QueryCache)
    (h : ∀ t, P t → base t = none) : overRegion P base ∅ = base :=
  QueryCache.ext fun t => by by_cases ht : P t <;> simp [ht, h t]

/-- **A run on a fresh region is a run from the empty cache.** If every query of `oa` lies in
`P` and `cache` has no entry in `P`, the run from `cache` is the run from `∅`, with the final
cache read on `P` and `cache` elsewhere. -/
theorem run_simulateQ_randomOracle_eq_map_empty {α : Type} (P : ι → Prop) [DecidablePred P]
    {oa : OracleComp spec α} (h : oa.AllQueriesSatisfy P) (cache : spec.QueryCache)
    (hfresh : ∀ t, P t → cache t = none) :
    (simulateQ spec.randomOracle oa).run cache =
      Prod.map id (overRegion P cache) <$> (simulateQ spec.randomOracle oa).run ∅ := by
  -- Replacing every entry outside `P` by `cache`'s commutes with each step in `P`.
  rw [h.map_run_simulateQ_eq_of_query_map_eq (overRegion P cache)
    (fun t ht c => QueryImpl.map_withCaching_run_ofFn_ite uniformSampleImpl cache ht c) ∅,
    overRegion_empty P cache hfresh]

/-- **A fresh region beside another handler.** If every random-oracle query of `oa` lies in `P`
and `cache` has no entry in `P`, the run from `(a, cache)` beside `O` is the run from `(a, ∅)`,
with the final cache read on `P` and `cache` elsewhere. -/
theorem run_simulateQ_parallelStateT_randomOracle_eq_map_empty {ι₀ σ α : Type}
    {spec₀ : OracleSpec ι₀} (O : QueryImpl spec₀ (StateT σ ProbComp)) (P : ι → Prop)
    [DecidablePred P] {oa : OracleComp (spec₀ + spec) α}
    (h : oa.AllQueriesSatisfy (Sum.elim (fun _ => True) P)) (a : σ) (cache : spec.QueryCache)
    (hfresh : ∀ t, P t → cache t = none) :
    (simulateQ (O.parallelStateT spec.randomOracle) oa).run (a, cache) =
      Prod.map id (Prod.map id (overRegion P cache)) <$>
        (simulateQ (O.parallelStateT spec.randomOracle) oa).run (a, ∅) := by
  -- The same state map on the second component commutes with each step: the other handler's
  -- steps leave the cache alone.
  have hstep : ∀ t, Sum.elim (fun _ => True) P t → ∀ s : σ × spec.QueryCache,
      Prod.map id (Prod.map id (overRegion P cache)) <$>
          ((O.parallelStateT spec.randomOracle) t).run s =
        ((O.parallelStateT spec.randomOracle) t).run (Prod.map id (overRegion P cache) s) := by
    rintro (t | t) ht ⟨b, c⟩
    · simp [QueryImpl.parallelStateT_apply, Functor.map_map]
      rfl
    · have := QueryImpl.map_withCaching_run_ofFn_ite uniformSampleImpl cache (P := P) ht c
      simp only [QueryImpl.parallelStateT_apply, StateT.run_mk, Prod.map_apply, id_eq,
        Functor.map_map]
      change (fun z => (z.1, (b, overRegion P cache z.2))) <$> (randomOracle t).run c =
        (fun z => (z.1, (b, z.2))) <$> (randomOracle t).run (overRegion P cache c)
      have h' : Prod.map id (overRegion P cache) <$> (spec.randomOracle t).run c =
          (spec.randomOracle t).run (overRegion P cache c) := this
      rw [← h', Functor.map_map]
      rfl
  rw [h.map_run_simulateQ_eq_of_query_map_eq _ hstep (a, ∅)]
  simp [overRegion_empty P cache hfresh]

end Assay.RandomOracle
