/-
  Assay - machine-checked cryptographic reference specifications
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/hatter6822/Orbcrypt/blob/main/LICENSE
-/

module
public import VCVio.OracleComp.QueryTracking.RandomOracle.GraphGameTrace
public import VCVio.OracleComp.Constructions.SampleableType.Measure

/-!
# Collisions among selected queries of a random oracle

A lazy random oracle's cache has a collision among the queries selected by `graph` when two
distinct selected inputs have answers with the same node `nodeOut`. Ordering the two by the time
they were asked, the later answer landed on the node of the earlier one: a win of VCVio's graph
game with no query nodes. So a run making at most `q` selected queries ends with such a
collision with probability at most `q² ε`, when a fresh answer lands in a set `W` of nodes with
probability at most `|W| ε`.

## Main definitions

* `Assay.RandomOracle.NodeCollision` — two distinct selected inputs of a cache whose answers have
  the same node.

## Main statements

* `Assay.RandomOracle.graphFlag_of_mem` — two distinct entries of a trace with the same node win
  the graph game.
* `Assay.RandomOracle.prEvent_nodeCollision_le` — the collision has probability at most `q² ε`.
* `Assay.RandomOracle.prEvent_uniformSample_apply_mem_le` — the spread `|W| / |α|` of an
  injective image of a uniform sample.
-/

@[expose] public section

open OracleComp OracleSpec
open scoped ENNReal

namespace Assay.RandomOracle

variable {ι N : Type} {spec : OracleSpec ι} [DecidableEq N]

/-- **A collision among the selected queries of a cache**: two distinct inputs satisfying
`graph`, both cached, whose answers have the same node. -/
def NodeCollision (graph : ι → Bool) (nodeOut : (t : ι) → spec.Range t → N)
    (c : spec.QueryCache) : Prop :=
  ∃ (t₁ t₂ : ι) (y₁ : spec.Range t₁) (y₂ : spec.Range t₂), t₁ ≠ t₂ ∧ graph t₁ = true ∧
    graph t₂ = true ∧ c t₁ = some y₁ ∧ c t₂ = some y₂ ∧ nodeOut t₁ y₁ = nodeOut t₂ y₂

/-- The node of a selected entry of a trace is a node of the trace. -/
theorem mem_graphNodes_of_mem (graph : ι → Bool) (nodeIn : ι → Finset N)
    (nodeOut : (t : ι) → spec.Range t → N) {e : (t : ι) × spec.Range t} (hg : graph e.1 = true) :
    ∀ {l : List ((t : ι) × spec.Range t)}, e ∈ l →
      nodeOut e.1 e.2 ∈ graphNodes graph nodeIn nodeOut l
  | e' :: l, h => by
    rcases List.mem_cons.1 h with rfl | h
    · simp [graphNodes, hg]
    · have := mem_graphNodes_of_mem graph nodeIn nodeOut hg h
      simp only [graphNodes]
      split_ifs
      · exact Finset.mem_insert_of_mem (Finset.mem_union_right _ this)
      · exact this

/-- **Two distinct selected entries of a trace with the same node win the graph game** with no
query nodes: the later answer landed on the earlier one's node. -/
theorem graphFlag_of_mem (graph : ι → Bool) (nodeOut : (t : ι) → spec.Range t → N) :
    ∀ {l : List ((t : ι) × spec.Range t)} {e₁ e₂ : (t : ι) × spec.Range t}, e₁ ∈ l → e₂ ∈ l →
      e₁ ≠ e₂ → graph e₁.1 = true → graph e₂.1 = true → nodeOut e₁.1 e₁.2 = nodeOut e₂.1 e₂.2 →
      GraphFlag graph (fun _ => ∅) nodeOut l
  | e :: l, e₁, e₂, h₁, h₂, hne, g₁, g₂, heq => by
    simp only [GraphFlag]
    rcases List.mem_cons.1 h₁ with rfl | t₁ <;> rcases List.mem_cons.1 h₂ with rfl | t₂
    · exact absurd rfl hne
    · refine .inr ⟨g₁, ?_⟩
      rw [heq, Finset.empty_union]
      exact mem_graphNodes_of_mem graph _ nodeOut g₂ t₂
    · refine .inr ⟨g₂, ?_⟩
      rw [← heq, Finset.empty_union]
      exact mem_graphNodes_of_mem graph _ nodeOut g₁ t₁
    · exact .inl (graphFlag_of_mem graph nodeOut t₁ t₂ hne g₁ g₂ heq)

variable [DecidableEq ι] [∀ t, SampleableType (spec.Range t)]

/-- **A collision among the selected queries of a lazy random oracle**: a run making at most `q`
selected queries ends with two distinct selected inputs whose answers have the same node with
probability at most `q² ε`, if a fresh selected answer lands in a set `W` of nodes with
probability at most `|W| ε`. -/
theorem prEvent_nodeCollision_le (graph : ι → Bool) (nodeOut : (t : ι) → spec.Range t → N)
    (ε : ℝ≥0∞) (hε : ε ≠ ⊤)
    (hspread : ∀ t, graph t = true → ∀ W : Finset N,
      Pr{let y ← ($ᵗ spec.Range t : ProbComp (spec.Range t))}[nodeOut t y ∈ W] ≤ W.card * ε)
    {α : Type} (oa : OracleComp (unifSpec + spec) α) {q : ℕ}
    (hq : IsQueryBoundP oa (fun t => Sum.elim (fun _ => false) graph t = true) q) :
    Pr{let z ← (simulateQ spec.romImpl oa).run ∅}[NodeCollision graph nodeOut z.2] ≤
      (q : ℝ≥0∞) ^ 2 * ε := by
  -- The traced run: the collision's two entries are in the trace, a graph-game win.
  rw [← tracedOracleImpl_run_proj_eq oa ∅ [], prEvent_map]
  calc Pr{let z ← (simulateQ (tracedOracleImpl spec) oa).run (∅, [])}[
        NodeCollision graph nodeOut (Prod.map id Prod.fst z).2]
      ≤ Pr{let z ← (simulateQ (tracedOracleImpl spec) oa).run (∅, [])}[
          GraphFlag graph (fun _ => ∅) nodeOut z.2.2 ∧ graphCount graph z.2.2 ≤ q] := by
        refine prEvent_mono_of_support _ _ _ fun z hz ⟨t₁, t₂, y₁, y₂, hne, g₁, g₂, c₁, c₂, heq⟩ =>
          ⟨?_, ?_⟩
        · have m₁ := (mem_trace_iff_of_mem_support_tracedOracleImpl oa hz y₁).2 c₁
          have m₂ := (mem_trace_iff_of_mem_support_tracedOracleImpl oa hz y₂).2 c₂
          exact graphFlag_of_mem graph nodeOut m₁ m₂ (fun h => hne (congrArg Sigma.fst h)) g₁ g₂
            heq
        · simpa [graphCount] using graphCount_le_of_mem_support_tracedOracleImpl graph hq _ hz
    _ ≤ (q : ℝ≥0∞) ^ 2 * ε := by
        simpa using prEvent_graphFlag_le graph (fun _ => ∅) nodeOut le_rfl (fun _ _ => by simp) ε
          hε hspread oa q

/-- **An injective image of a uniform sample lies in a finite set `W`** with probability at most
`|W|` over the cardinality of the sample space: the spread hypothesis of
`prEvent_nodeCollision_le` for an injective node map. -/
theorem prEvent_uniformSample_apply_mem_le {α β : Type} [SampleableType α] {f : α → β}
    (hf : Function.Injective f) (W : Finset β) :
    Pr{let x ← ($ᵗ α : ProbComp α)}[f x ∈ W] ≤ W.card * (Nat.card α : ℝ≥0∞)⁻¹ :=
  -- A union bound over the points of `W`.
  (prEvent_mono _ _ _ fun x hx => ⟨f x, hx, rfl⟩).trans
    (prEvent_exists_finset_le_card_mul W ($ᵗ α) (fun w x => f x = w)
      fun w _ => SampleableType.prEvent_uniformSample_apply_eq_le hf w)

end Assay.RandomOracle
