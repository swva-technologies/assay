/-
  Assay - machine-checked cryptographic reference specifications
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/hatter6822/Orbcrypt/blob/main/LICENSE
-/

module

public import Assay.RandomOracle.IdealCipherSplit
public import Assay.RandomOracle.IdealCipherSwitch
public import VCVio.OracleComp.QueryTracking.QueryBound.Hazard

/-!
# The ideal cipher's split and switch beside another handler

A scheme's experiment answers the ideal cipher beside other oracles (random oracles, uniform
sampling), all of them stateful handlers. The split by keys (`IdealCipherSplit`) and the switch
of forward queries to a random function (`IdealCipherSwitch`) hold beside any such handler `O`,
combined with the cipher by `QueryImpl.parallelStateT`: `O`'s queries are answered alike on both
sides and leave the cipher's state alone. The random function's collisions are bounded with
VCVio's hazard bound, since `O` may run between its queries.

## Main definitions

* `Assay.IdealCipher.fwdOnlyImpl` — the ideal cipher asked forward queries only.
* `Assay.IdealCipher.cachedSet` — the queries a random function's cache answers.

## Main statements

* `Assay.IdealCipher.prEvent_beside_sharedImpl_le_splitImpl` — the split by keys beside `O`, up
  to an overlap of the two tables.
* `Assay.IdealCipher.prEvent_beside_fwdOnlyImpl_le_randomOracle` — forward queries of a fresh
  cipher against a random function beside `O`, up to a collision.
* `Assay.IdealCipher.prEvent_beside_fwdCollision_le` — a collision has probability at most
  `q² / |B|` for `q` forward queries.
* `Assay.IdealCipher.prEvent_beside_fwdOnlyImpl_le` — the two combined.
-/

@[expose] public section

open OracleComp OracleSpec OracleComp.ProgramLogic.Relational
open scoped ENNReal

namespace Assay.IdealCipher

variable {ι : Type} {spec' : OracleSpec ι} {σ K B : Type} [DecidableEq K] [DecidableEq B]
  [Fintype B]

/-- One query beside another handler: the other handler's queries keep the tables, and the
cipher's are coupled as in `relTriple_splitImpl_sharedImpl`. -/
theorem relTriple_beside_splitImpl_sharedImpl (O : QueryImpl spec' (StateT σ ProbComp))
    (t : (spec' + (spec K B + spec K B)).Domain) (s : σ × Table K B × Table K B)
    (hs : ¬s.2.1.Overlap s.2.2) :
    RelTriple (((O.parallelStateT (splitImpl K B)) t).run s)
      (((O.parallelStateT (sharedImpl K B)) t).run (s.1, s.2.1.merge s.2.2))
      (fun p₁ p₂ => p₁.2.2.1.Overlap p₁.2.2.2 ∨
        (p₁.1 = p₂.1 ∧ p₂.2 = (p₁.2.1, p₁.2.2.1.merge p₁.2.2.2))) := by
  obtain ⟨a, sh, pr⟩ := s
  rcases t with q | q
  · simp only [QueryImpl.parallelStateT, StateT.run_mk]
    exact relTriple_map (relTriple_refl_of_mem_support _ fun _ _ => Or.inr ⟨rfl, rfl⟩)
  · simp only [QueryImpl.parallelStateT, StateT.run_mk]
    refine relTriple_map (relTriple_post_mono (relTriple_splitImpl_sharedImpl q (sh, pr) hs) ?_)
    rintro z w (h | ⟨h₁, h₂⟩)
    · exact Or.inl h
    · exact Or.inr ⟨h₁, by simp [h₂]⟩

/-- Overlapping tables keep overlapping beside another handler. -/
theorem overlap_of_mem_support_beside_splitImpl (O : QueryImpl spec' (StateT σ ProbComp))
    (t : (spec' + (spec K B + spec K B)).Domain) (s : σ × Table K B × Table K B)
    (hs : s.2.1.Overlap s.2.2) {z}
    (hz : z ∈ support (((O.parallelStateT (splitImpl K B)) t).run s)) :
    z.2.2.1.Overlap z.2.2.2 := by
  obtain ⟨a, sh, pr⟩ := s
  rcases t with q | q
  · simp only [QueryImpl.parallelStateT, StateT.run_mk, support_map, Set.mem_image] at hz
    obtain ⟨w, -, rfl⟩ := hz
    exact hs
  · simp only [QueryImpl.parallelStateT, StateT.run_mk, support_map, Set.mem_image] at hz
    obtain ⟨w, hw, rfl⟩ := hz
    exact overlap_of_mem_support_splitImpl q (sh, pr) hs hw

/-- **The ideal cipher split by keys, beside another handler.** An event of a run whose cipher
queries share one table has at most its probability in the run with the two groups of cipher
queries on two tables, plus the probability that the tables overlap; the other handler's queries
are answered alike. -/
theorem prEvent_beside_sharedImpl_le_splitImpl (O : QueryImpl spec' (StateT σ ProbComp))
    {α : Type} (oa : OracleComp (spec' + (spec K B + spec K B)) α) (a : σ) (sh pr : Table K B)
    (E : α → Prop) :
    Pr{let z ← (simulateQ (O.parallelStateT (sharedImpl K B)) oa).run (a, sh.merge pr)}[E z.1] ≤
      Pr{let z ← (simulateQ (O.parallelStateT (splitImpl K B)) oa).run (a, sh, pr)}[E z.1] +
        Pr{let z ← (simulateQ (O.parallelStateT (splitImpl K B)) oa).run (a, sh, pr)}[
          z.2.2.1.Overlap z.2.2.2] :=
  prEvent_simulateQ_run_right_le_add_prEvent_bad (O.parallelStateT (splitImpl K B))
    (O.parallelStateT (sharedImpl K B)) (fun s t => t = (s.1, s.2.1.merge s.2.2))
    (fun s => s.2.1.Overlap s.2.2) oa
    (fun t s _ hR hb => by subst hR; exact relTriple_beside_splitImpl_sharedImpl O t s hb)
    (fun t s hb z hz => overlap_of_mem_support_beside_splitImpl O t s hb hz) (a, sh, pr) _
    (Or.inr rfl) E

/-! ## Forward queries against a random function, beside another handler -/

variable [SampleableType B]

variable (K B) in
/-- **The ideal cipher asked forward queries only.** -/
noncomputable def fwdOnlyImpl : QueryImpl (fwdSpec K B) (StateT (Table K B) ProbComp) :=
  ⟨fun q => impl K B (q.1, .inl q.2)⟩

/-- One query beside another handler: the other handler's queries keep the cache and the table,
and forward queries are coupled as in `relTriple_romImpl_fwdImpl`. -/
theorem relTriple_beside_randomOracle_fwdOnlyImpl (O : QueryImpl spec' (StateT σ ProbComp))
    (t : (spec' + fwdSpec K B).Domain) (s : σ × (fwdSpec K B).QueryCache) (u : σ × Table K B)
    (h : u.1 = s.1 ∧ FwdAgree s.2 u.2) :
    RelTriple (((O.parallelStateT (fwdSpec K B).randomOracle) t).run s)
      (((O.parallelStateT (fwdOnlyImpl K B)) t).run u)
      (fun p₁ p₂ => FwdCollision p₁.2.2 ∨
        (p₁.1 = p₂.1 ∧ p₂.2.1 = p₁.2.1 ∧ FwdAgree p₁.2.2 p₂.2.2)) := by
  obtain ⟨a, c⟩ := s
  obtain ⟨b, tb⟩ := u
  obtain ⟨rfl, hag⟩ := h
  rcases t with q | q
  · simp only [QueryImpl.parallelStateT, StateT.run_mk]
    exact relTriple_map (relTriple_refl_of_mem_support _ fun _ _ => Or.inr ⟨rfl, rfl, hag⟩)
  · simp only [QueryImpl.parallelStateT, StateT.run_mk]
    refine relTriple_map (relTriple_post_mono (relTriple_romImpl_fwdImpl (.inr q) c tb hag) ?_)
    rintro z w (h | ⟨h₁, h₂⟩)
    · exact Or.inl h
    · exact Or.inr ⟨h₁, rfl, h₂⟩

omit [Fintype B] in
/-- A collision stays beside another handler. -/
theorem fwdCollision_of_mem_support_beside_randomOracle (O : QueryImpl spec' (StateT σ ProbComp))
    (t : (spec' + fwdSpec K B).Domain) (s : σ × (fwdSpec K B).QueryCache)
    (hs : FwdCollision s.2) {z}
    (hz : z ∈ support (((O.parallelStateT (fwdSpec K B).randomOracle) t).run s)) :
    FwdCollision z.2.2 := by
  obtain ⟨a, c⟩ := s
  rcases t with q | q
  · simp only [QueryImpl.parallelStateT, StateT.run_mk, support_map, Set.mem_image] at hz
    obtain ⟨w, -, rfl⟩ := hz
    exact hs
  · simp only [QueryImpl.parallelStateT, StateT.run_mk, support_map, Set.mem_image] at hz
    obtain ⟨w, hw, rfl⟩ := hz
    exact fwdCollision_of_mem_support_romImpl (.inr q) c hs hw

/-- **Forward queries of the ideal cipher against a random function, beside another handler.**
An event of the run with a fresh cipher table has at most its probability with a random function
in its place, plus the probability that the random function answers two plaintexts at one key
alike. -/
theorem prEvent_beside_fwdOnlyImpl_le_randomOracle (O : QueryImpl spec' (StateT σ ProbComp))
    {α : Type} (oa : OracleComp (spec' + fwdSpec K B) α) (a : σ) (E : α → Prop) :
    Pr{let z ← (simulateQ (O.parallelStateT (fwdOnlyImpl K B)) oa).run (a, Table.empty)}[
        E z.1] ≤
      Pr{let z ← (simulateQ (O.parallelStateT (fwdSpec K B).randomOracle) oa).run (a, ∅)}[
          E z.1] +
        Pr{let z ← (simulateQ (O.parallelStateT (fwdSpec K B).randomOracle) oa).run (a, ∅)}[
          FwdCollision z.2.2] :=
  prEvent_simulateQ_run_right_le_add_prEvent_bad (O.parallelStateT (fwdSpec K B).randomOracle)
    (O.parallelStateT (fwdOnlyImpl K B)) (fun s u => u.1 = s.1 ∧ FwdAgree s.2 u.2)
    (fun s => FwdCollision s.2) oa
    (fun t s u hR _ => relTriple_beside_randomOracle_fwdOnlyImpl O t s u hR)
    (fun t s hb z hz => fwdCollision_of_mem_support_beside_randomOracle O t s hb hz) (a, ∅)
    (a, Table.empty) (Or.inr ⟨rfl, fun _ _ => by simp [Table.empty, lookupFwd]⟩) E

/-! ## Collisions of the random function, beside another handler -/

/-- The queries a random function's cache answers. -/
def cachedSet (c : (fwdSpec K B).QueryCache) : Set (K × B) := {t | (c t).isSome}

omit [Fintype B] [SampleableType B] in
/-- Caching an answer adds its query. -/
theorem cachedSet_cacheQuery (c : (fwdSpec K B).QueryCache) (q : K × B) (u : B) :
    cachedSet (c.cacheQuery q u) = insert q (cachedSet c) := by
  ext t
  by_cases ht : t = q
  · subst ht
    simp [cachedSet]
  · simp [cachedSet, ht]

omit [Fintype B] in
/-- A step of the random function returns a cached answer, or caches a fresh one. -/
theorem mem_support_randomOracle_run {q : K × B} {c : (fwdSpec K B).QueryCache} {z : B × _}
    (hz : z ∈ support (((fwdSpec K B).randomOracle q).run c)) :
    (c q = some z.1 ∧ z.2 = c) ∨ (c q = none ∧ z.2 = c.cacheQuery q z.1) := by
  rw [randomOracle.run_eq] at hz
  split at hz
  · next v hv =>
    simp only [support_pure, Set.mem_singleton_iff] at hz
    subst hz
    exact Or.inl ⟨hv, rfl⟩
  · next hv =>
    simp only [support_bind, support_pure, Set.mem_iUnion, Set.mem_singleton_iff] at hz
    obtain ⟨u, -, rfl⟩ := hz
    exact Or.inr ⟨hv, rfl⟩

omit [Fintype B] [SampleableType B] in
/-- A fresh answer that makes a collision repeats an answer of the cache. -/
theorem exists_eq_some_of_fwdCollision_cacheQuery {c : (fwdSpec K B).QueryCache} {q : K × B}
    {u : B} (hc : ¬FwdCollision c) (h : FwdCollision (c.cacheQuery q u)) :
    ∃ t ∈ cachedSet c, c t = some u := by
  obtain ⟨t₁, t₂, y₁, y₂, hne, -, -, h₁, h₂, he⟩ := h
  simp only [Prod.mk.injEq] at he
  by_cases e₁ : t₁ = q
  · subst e₁
    have e₂ : t₂ ≠ t₁ := Ne.symm hne
    rw [QueryCache.cacheQuery_self] at h₁
    rw [QueryCache.cacheQuery_of_ne _ _ e₂] at h₂
    cases h₁
    exact ⟨t₂, by simp [cachedSet, h₂], by rw [h₂, ← he.2]⟩
  · by_cases e₂ : t₂ = q
    · subst e₂
      rw [QueryCache.cacheQuery_self] at h₂
      rw [QueryCache.cacheQuery_of_ne _ _ e₁] at h₁
      cases h₂
      exact ⟨t₁, by simp [cachedSet, h₁], by rw [h₁, he.2]⟩
    · rw [QueryCache.cacheQuery_of_ne _ _ e₁] at h₁
      rw [QueryCache.cacheQuery_of_ne _ _ e₂] at h₂
      exact absurd ⟨t₁, t₂, y₁, y₂, hne, rfl, rfl, h₁, h₂, by simp [he]⟩ hc

/-- **Collisions of a random function beside another handler**: a run with at most `q` forward
queries answers two plaintexts at one key alike with probability at most `q² / |B|`. -/
theorem prEvent_beside_fwdCollision_le (O : QueryImpl spec' (StateT σ ProbComp)) {α : Type}
    (oa : OracleComp (spec' + fwdSpec K B) α) {q : ℕ}
    (hq : IsQueryBoundP oa (fun t => t.isRight = true) q) (a : σ) :
    Pr{let z ← (simulateQ (O.parallelStateT (fwdSpec K B).randomOracle) oa).run (a, ∅)}[
        FwdCollision z.2.2] ≤ (q : ℝ≥0∞) ^ 2 * (Fintype.card B : ℝ≥0∞)⁻¹ := by
  -- The hazard bound: the `i`-th fresh answer repeats one of at most `i` cached answers.
  set ε := (Fintype.card B : ℝ≥0∞)⁻¹
  have hsupp : ∀ (t : (spec' + fwdSpec K B).Domain) (s : σ × (fwdSpec K B).QueryCache) z,
      z ∈ support (((O.parallelStateT (fwdSpec K B).randomOracle) t).run s) →
        z.2.2 = s.2 ∨ (∃ q' u, t = .inr q' ∧ s.2 q' = none ∧ z.2.2 = s.2.cacheQuery q' u) := by
    rintro (q' | q') ⟨a, c⟩ z hz <;>
      simp only [QueryImpl.parallelStateT, StateT.run_mk, support_map, Set.mem_image] at hz <;>
      obtain ⟨w, hw, rfl⟩ := hz
    · exact Or.inl rfl
    · rcases mem_support_randomOracle_run hw with ⟨-, h⟩ | ⟨h₁, h₂⟩
      · exact Or.inl h
      · exact Or.inr ⟨q', _, rfl, h₁, h₂⟩
  have h := prEvent_simulateQ_run_le_sum_of_isQueryBoundP
    (O.parallelStateT (fwdSpec K B).randomOracle) (fun t => t.isRight = true)
    (fun s => (cachedSet s.2).ncard) (fun s => (cachedSet s.2).Finite) (fun s => FwdCollision s.2)
    (fun n => n * ε) (fun m n hmn => by dsimp only; gcongr)
    (fun t s hs z hz => by
      rcases hsupp t s z hz with h | ⟨q', u, -, -, h⟩
      · rw [h]; exact hs
      · rw [h, cachedSet_cacheQuery]; exact hs.insert q')
    (fun t s ht _ hb z hz => by
      rcases hsupp t s z hz with h | ⟨q', u, rfl, -, -⟩
      · rw [h]; exact ⟨rfl, hb⟩
      · simp at ht)
    (fun t s _ _ _ z hz => by
      rcases hsupp t s z hz with h | ⟨q', u, -, -, h⟩
      · rw [h]; omega
      · rw [h, cachedSet_cacheQuery]; exact Set.ncard_insert_le _ _)
    ?_ oa hq (a, ∅) (by simp [cachedSet]) (fun ⟨_, _, _, _, _, _, _, h, _⟩ => by simp at h)
  · refine h.trans ?_
    simp only [cachedSet, QueryCache.empty_apply, Option.isSome_none, Bool.false_eq_true,
      Set.ofPred_false, Set.ncard_empty, zero_add]
    calc ∑ i ∈ Finset.range q, (i : ℝ≥0∞) * ε ≤ ∑ _i ∈ Finset.range q, (q : ℝ≥0∞) * ε :=
          Finset.sum_le_sum fun i hi => by gcongr; exact_mod_cast (Finset.mem_range.1 hi).le
      _ = (q : ℝ≥0∞) ^ 2 * ε := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
  · rintro (q' | q') ⟨a, c⟩ ht hfin hc
    · simp at ht
    simp only [QueryImpl.parallelStateT, StateT.run_mk, prEvent_map,
      Prod.map_snd]
    rw [randomOracle.run_eq]
    split
    · simp [hc]
    · rw [bind_pure_comp, prEvent_map]
      calc Pr{let u ← ($ᵗ (fwdSpec K B).Range q' : ProbComp B)}[
              ((fun u => (u, c.cacheQuery q' u)) u).2 |> FwdCollision] ≤
            Pr{let u ← ($ᵗ B : ProbComp B)}[∃ t ∈ hfin.toFinset, c t = some u] :=
            prEvent_mono _ _ _ fun u h => by
              obtain ⟨t, ht, e⟩ := exists_eq_some_of_fwdCollision_cacheQuery hc h
              exact ⟨t, by simpa using ht, e⟩
        _ ≤ hfin.toFinset.card * ε := prEvent_exists_finset_le_card_mul _ _ _ fun t _ => by
            cases h : c t with
            | none => simp
            | some v =>
              simp only [Option.some.injEq]
              exact (SampleableType.prEvent_uniformSample_eq_singleton' v).le
        _ = (cachedSet c).ncard * ε := by rw [Set.ncard_eq_toFinset_card _ hfin]

/-- **Forward queries of the ideal cipher are a random function up to `q² / |B|`, beside another
handler**, for a run with at most `q` forward queries. -/
theorem prEvent_beside_fwdOnlyImpl_le (O : QueryImpl spec' (StateT σ ProbComp)) {α : Type}
    (oa : OracleComp (spec' + fwdSpec K B) α) (a : σ) (E : α → Prop) {q : ℕ}
    (hq : IsQueryBoundP oa (fun t => t.isRight = true) q) :
    Pr{let z ← (simulateQ (O.parallelStateT (fwdOnlyImpl K B)) oa).run (a, Table.empty)}[
        E z.1] ≤
      Pr{let z ← (simulateQ (O.parallelStateT (fwdSpec K B).randomOracle) oa).run (a, ∅)}[
          E z.1] + (q : ℝ≥0∞) ^ 2 * (Fintype.card B : ℝ≥0∞)⁻¹ :=
  (prEvent_beside_fwdOnlyImpl_le_randomOracle O oa a E).trans
    (add_le_add_right (prEvent_beside_fwdCollision_le O oa hq a) _)

end Assay.IdealCipher
