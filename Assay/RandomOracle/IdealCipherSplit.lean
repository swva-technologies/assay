/-
  Assay - machine-checked cryptographic reference specifications
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/hatter6822/Orbcrypt/blob/main/LICENSE
-/

module

public import Assay.RandomOracle.IdealCipher
public import VCVio.ProgramLogic.Relational.SimulateQ.UntilBadCoupling

/-!
# The ideal cipher split by keys

A query of the ideal cipher reads and writes the edges of its own key only
(`step_eq_edgeStep`). So a program whose queries are split into public and private ones can
answer the private queries from a second table of its own; the two tables, merged key by key, are
the one table of the ideal cipher, until some key has edges in both.

## Main definitions

* `Assay.IdealCipher.sharedImpl` — two copies of the cipher's queries, answered from one table.
* `Assay.IdealCipher.splitImpl` — the same queries, each copy answered from its own table.
* `Assay.IdealCipher.Table.merge`, `Table.Overlap` — two tables merged key by key; some key with
  edges in both.

## Main statements

* `Assay.IdealCipher.step_eq_edgeStep` — a query reads and writes its own key's edges only.
* `Assay.IdealCipher.relTriple_splitImpl_sharedImpl` — one query, coupled up to an overlap.
* `Assay.IdealCipher.prEvent_sharedImpl_le_splitImpl` — an event of the shared run has at most
  its probability in the split run, plus the probability that the split tables overlap.
-/

@[expose] public section

open OracleSpec OracleComp

namespace Assay.IdealCipher

variable {K B : Type} [DecidableEq K]

/-- The table with the edges of key `k` replaced by `l`. -/
def Table.setKey (t : Table K B) (k : K) (l : {l : List (B × B) // Consistent l}) : Table K B :=
  ⟨Function.update t.1 k l.1, fun k' => by
    by_cases hk : k' = k
    · subst hk
      simpa using l.2
    · rw [Function.update_of_ne hk]
      exact t.2 k'⟩

/-- The edges of one key, consistent. -/
abbrev KeyEdges (B : Type) : Type := {l : List (B × B) // Consistent l}

/-- The edges of key `k` in a table. -/
def Table.edgesAt (t : Table K B) (k : K) : KeyEdges B := ⟨t.1 k, t.2 k⟩

@[simp] theorem Table.setKey_edgesAt (t : Table K B) (k : K) : t.setKey k (t.edgesAt k) = t :=
  Subtype.ext (Function.update_eq_self k t.1)

variable [DecidableEq B] [Fintype B]

/-- **One query of the ideal cipher on the edges of its key**: a cached query returns its answer;
a fresh one draws an unused block and adds the edge. -/
noncomputable def edgeStep (l : KeyEdges B) : (d : B ⊕ B) → ProbComp (B × KeyEdges B)
  | .inl x =>
    match h : lookupFwd l.1 x with
    | some y => pure (y, l)
    | none =>
      have hx := (lookupFwd_eq_none_iff _ _).1 h
      (fun y => (y.1, ⟨(x, y.1) :: l.1, List.nodup_cons.2 ⟨hx, l.2.1⟩,
          List.nodup_cons.2 ⟨mem_unusedOut.1 y.2, l.2.2⟩⟩)) <$>
        uniformIn (unusedOut l.1) (unusedOut_nonempty l.2 hx)
  | .inr y =>
    match h : lookupInv l.1 y with
    | some x => pure (x, l)
    | none =>
      have hy := (lookupInv_eq_none_iff _ _).1 h
      (fun x => (x.1, ⟨(x.1, y) :: l.1, List.nodup_cons.2 ⟨mem_unusedIn.1 x.2, l.2.1⟩,
          List.nodup_cons.2 ⟨hy, l.2.2⟩⟩)) <$>
        uniformIn (unusedIn l.1) (unusedIn_nonempty l.2 hy)

/-- **A query reads and writes its own key only.** -/
theorem step_eq_edgeStep (t : Table K B) (k : K) (d : B ⊕ B) :
    step t (k, d) = (fun z => (z.1, t.setKey k z.2)) <$> edgeStep (t.edgesAt k) d := by
  rcases d with x | y <;> simp only [step, edgeStep, Table.edgesAt] <;> split <;> split
  all_goals first
    | (simp only [Functor.map_map]; rfl)
    | (simp_all; done)
    | (simp_all; exact (t.setKey_edgesAt k).symm)

/-- A query leaves its key with at least one edge. -/
theorem ne_nil_of_mem_support_edgeStep (l : KeyEdges B) (d : B ⊕ B) {z : B × KeyEdges B}
    (hz : z ∈ support (edgeStep l d)) : z.2.1 ≠ [] := by
  rcases d with x | y <;> simp only [edgeStep] at hz <;> split at hz
  all_goals simp only [support_pure, Set.mem_singleton_iff, support_map, Set.mem_image] at hz
  · next y' h =>
    subst hz
    intro hl
    simp only at hl
    simp [lookupFwd, hl] at h
  · obtain ⟨_, _, rfl⟩ := hz
    exact List.cons_ne_nil _ _
  · next x' h =>
    subst hz
    intro hl
    simp only at hl
    simp [lookupInv, hl] at h
  · obtain ⟨_, _, rfl⟩ := hz
    exact List.cons_ne_nil _ _

/-! ## Two tables merged key by key -/

/-- **Two tables merged key by key**: a key with private edges reads them, every other key the
public table. -/
def Table.merge (sh pr : Table K B) : Table K B :=
  ⟨fun k => if pr.1 k = [] then sh.1 k else pr.1 k, fun k => by
    dsimp only
    split
    · exact sh.2 k
    · exact pr.2 k⟩

/-- **The tables overlap**: some key has edges in both. -/
def Table.Overlap (sh pr : Table K B) : Prop := ∃ k, sh.1 k ≠ [] ∧ pr.1 k ≠ []

omit [DecidableEq B] [Fintype B] in
/-- Writing a public key that has no private edges writes the merged table there. -/
theorem Table.merge_setKey_left (sh pr : Table K B) {k : K} (hk : pr.1 k = []) (l : KeyEdges B) :
    (sh.setKey k l).merge pr = (sh.merge pr).setKey k l := by
  refine Subtype.ext (funext fun k' => ?_)
  by_cases h : k' = k
  · subst h
    simp [Table.merge, Table.setKey, hk]
  · simp [Table.merge, Table.setKey, Function.update_of_ne h]

omit [DecidableEq B] [Fintype B] in
/-- Writing edges at a private key writes the merged table there. -/
theorem Table.merge_setKey_right (sh pr : Table K B) {k : K} (l : KeyEdges B) (hl : l.1 ≠ []) :
    sh.merge (pr.setKey k l) = (sh.merge pr).setKey k l := by
  refine Subtype.ext (funext fun k' => ?_)
  by_cases h : k' = k
  · subst h
    simp [Table.merge, Table.setKey, hl]
  · simp [Table.merge, Table.setKey, Function.update_of_ne h]

omit [DecidableEq K] [DecidableEq B] [Fintype B] in
/-- The merged edges of a key without private edges are the public ones. -/
theorem Table.edgesAt_merge_of_right (sh pr : Table K B) {k : K} (hk : pr.1 k = []) :
    (sh.merge pr).edgesAt k = sh.edgesAt k :=
  Subtype.ext (by simp [Table.merge, Table.edgesAt, hk])

omit [DecidableEq K] [DecidableEq B] [Fintype B] in
/-- The merged edges of a key without public edges are the private ones. -/
theorem Table.edgesAt_merge_of_left (sh pr : Table K B) {k : K} (hk : sh.1 k = []) :
    (sh.merge pr).edgesAt k = pr.edgesAt k :=
  Subtype.ext (by by_cases h : pr.1 k = [] <;> simp [Table.merge, Table.edgesAt, hk, h])

omit [DecidableEq B] [Fintype B] in
/-- A key written with edges keeps them; the other keys are unchanged. -/
theorem Table.setKey_ne_nil (t : Table K B) {k : K} (l : KeyEdges B) (hl : l.1 ≠ []) (k' : K)
    (h : t.1 k' ≠ [] ∨ k' = k) : (t.setKey k l).1 k' ≠ [] := by
  by_cases hk : k' = k
  · subst hk
    simpa [Table.setKey] using hl
  · simpa [Table.setKey, Function.update_of_ne hk] using h.resolve_right hk

/-! ## Public and private queries -/

variable (K B) in
/-- **Public and private queries answered by one ideal cipher.** -/
noncomputable abbrev sharedImpl :
    QueryImpl (spec K B + spec K B) (StateT (Table K B) ProbComp) :=
  impl K B + impl K B

variable (K B) in
/-- **Public queries answered by one table, private queries by another.** -/
noncomputable abbrev splitImpl :
    QueryImpl (spec K B + spec K B) (StateT (Table K B × Table K B) ProbComp) :=
  (impl K B).parallelStateT (impl K B)

open OracleComp.ProgramLogic.Relational in
/-- **One query, coupled up to an overlap**: from split tables that do not overlap, a query to
the split tables and the same query to their merge give the same answer and merged tables, or
the split tables overlap afterwards. -/
theorem relTriple_splitImpl_sharedImpl (t : (spec K B + spec K B).Domain)
    (s : Table K B × Table K B) (hs : ¬s.1.Overlap s.2) :
    RelTriple ((splitImpl K B t).run s) ((sharedImpl K B t).run (s.1.merge s.2))
      (fun p₁ p₂ => p₁.2.1.Overlap p₁.2.2 ∨ (p₁.1 = p₂.1 ∧ p₂.2 = p₁.2.1.merge p₁.2.2)) := by
  -- A query to a key with edges on one side only reads them in the merge; a query to the other
  -- side's key makes the tables overlap.
  obtain ⟨sh, pr⟩ := s
  have hbad : ∀ {α : Type} (m : ProbComp α) (f : α → B × Table K B × Table K B)
      (ob : ProbComp (B × Table K B)), (∀ z ∈ support m, (f z).2.1.Overlap (f z).2.2) →
      RelTriple (f <$> m) ob
        (fun p₁ p₂ => p₁.2.1.Overlap p₁.2.2 ∨ (p₁.1 = p₂.1 ∧ p₂.2 = p₁.2.1.merge p₁.2.2)) :=
    fun m f ob h => relTriple_post_mono (relTriple_prod (P := fun p => p.2.1.Overlap p.2.2)
      (Q := fun _ => True) (fun p hp => by
        rw [support_map] at hp
        obtain ⟨z, hz, rfl⟩ := hp
        exact h z hz) fun _ _ => trivial) fun _ _ h => Or.inl h.1
  have hsame : ∀ (m : ProbComp (B × KeyEdges B)) (f : B × KeyEdges B → B × Table K B × Table K B)
      (g : B × KeyEdges B → B × Table K B),
      (∀ z ∈ support m, (f z).1 = (g z).1 ∧ (g z).2 = (f z).2.1.merge (f z).2.2) →
      RelTriple (f <$> m) (g <$> m)
        (fun p₁ p₂ => p₁.2.1.Overlap p₁.2.2 ∨ (p₁.1 = p₂.1 ∧ p₂.2 = p₁.2.1.merge p₁.2.2)) :=
    fun m f g h => relTriple_map (relTriple_refl_of_mem_support m fun z hz => Or.inr (h z hz))
  rcases t with ⟨k, d⟩ | ⟨k, d⟩
  · simp only [QueryImpl.parallelStateT_apply, QueryImpl.add_apply_inl, impl, StateT.run_mk,
      step_eq_edgeStep, Functor.map_map]
    by_cases hp : pr.1 k = []
    · rw [Table.edgesAt_merge_of_right sh pr hp]
      exact hsame _ _ _ fun z _ => ⟨rfl, (Table.merge_setKey_left sh pr hp z.2).symm⟩
    · refine hbad _ _ _ fun z hz => ⟨k, ?_, hp⟩
      exact Table.setKey_ne_nil _ _ (ne_nil_of_mem_support_edgeStep _ _ hz) k (Or.inr rfl)
  · simp only [QueryImpl.parallelStateT_apply, QueryImpl.add_apply_inr, impl, StateT.run_mk,
      step_eq_edgeStep, Functor.map_map]
    by_cases hsk : sh.1 k = []
    · rw [Table.edgesAt_merge_of_left sh pr hsk]
      exact hsame _ _ _ fun z hz => ⟨rfl, (Table.merge_setKey_right sh pr z.2
        (ne_nil_of_mem_support_edgeStep _ _ hz)).symm⟩
    · refine hbad _ _ _ fun z hz => ⟨k, hsk, ?_⟩
      exact Table.setKey_ne_nil _ _ (ne_nil_of_mem_support_edgeStep _ _ hz) k (Or.inr rfl)

/-- **Overlapping tables keep overlapping**: a query only adds edges. -/
theorem overlap_of_mem_support_splitImpl (t : (spec K B + spec K B).Domain)
    (s : Table K B × Table K B) (hs : s.1.Overlap s.2) {z}
    (hz : z ∈ support ((splitImpl K B t).run s)) : z.2.1.Overlap z.2.2 := by
  obtain ⟨sh, pr⟩ := s
  obtain ⟨k', h₁, h₂⟩ := hs
  rcases t with ⟨k, d⟩ | ⟨k, d⟩
  · simp only [QueryImpl.parallelStateT_apply, impl, StateT.run_mk, step_eq_edgeStep,
      Functor.map_map, support_map, Set.mem_image] at hz
    obtain ⟨w, hw, rfl⟩ := hz
    exact ⟨k', Table.setKey_ne_nil _ _ (ne_nil_of_mem_support_edgeStep _ _ hw) k' (Or.inl h₁), h₂⟩
  · simp only [QueryImpl.parallelStateT_apply, impl, StateT.run_mk, step_eq_edgeStep,
      Functor.map_map, support_map, Set.mem_image] at hz
    obtain ⟨w, hw, rfl⟩ := hz
    exact ⟨k', h₁, Table.setKey_ne_nil _ _ (ne_nil_of_mem_support_edgeStep _ _ hw) k' (Or.inl h₂)⟩

open OracleComp.ProgramLogic.Relational in
/-- **Private queries on a table of their own, up to an overlap**: an event of a run against one
ideal cipher, from the merge of two tables, is at most the event for the run
with the private queries answered by the second table, plus the chance that the two tables end
up overlapping. -/
theorem prEvent_sharedImpl_le_splitImpl {α : Type} (oa : OracleComp (spec K B + spec K B) α)
    (sh pr : Table K B) (E : α → Prop) :
    Pr{let z ← (simulateQ (sharedImpl K B) oa).run (sh.merge pr)}[E z.1] ≤
      Pr{let z ← (simulateQ (splitImpl K B) oa).run (sh, pr)}[E z.1] +
        Pr{let z ← (simulateQ (splitImpl K B) oa).run (sh, pr)}[z.2.1.Overlap z.2.2] :=
  prEvent_simulateQ_run_right_le_add_prEvent_bad (splitImpl K B) (sharedImpl K B)
    (fun s t => t = s.1.merge s.2) (fun s => s.1.Overlap s.2) oa
    (fun t s _ hR hb => by subst hR; exact relTriple_splitImpl_sharedImpl t s hb)
    (fun t s hb z hz => overlap_of_mem_support_splitImpl t s hb hz) (sh, pr) _ (Or.inr rfl) E

end Assay.IdealCipher
