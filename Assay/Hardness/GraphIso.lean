/-
  Assay - machine-checked cryptographic reference specifications
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/hatter6822/Orbcrypt/blob/main/LICENSE
-/

module

public import Mathlib.Combinatorics.SimpleGraph.Maps

@[expose] public section

/-!
# Graph isomorphism vocabulary

The two notions of graph isomorphism the reductions use, and the bridge
between them.

* `Assay.DigraphIso adj₁ adj₂`: isomorphism of directed graphs with
  self-loops, given as Boolean adjacency matrices on `Fin m`. The tensor
  reduction works at this generality.
* Mathlib's `G₁ ≃g G₂` for `SimpleGraph (Fin m)`, the standard statement
  of graph isomorphism.

`Assay.adjBool G` is the Boolean adjacency matrix of a simple graph, and
`Assay.digraphIso_adjBool_iff` says that simple graphs are isomorphic
exactly when their adjacency matrices are isomorphic as digraphs.
-/

namespace Assay

/-- Isomorphism of directed graphs with self-loops on `Fin m`, given as
Boolean adjacency matrices: some vertex permutation `σ` satisfies
`adj₁ i j = adj₂ (σ i) (σ j)` for all `i j`. -/
def DigraphIso {m : ℕ} (adj₁ adj₂ : Fin m → Fin m → Bool) : Prop :=
  ∃ σ : Equiv.Perm (Fin m), ∀ i j, adj₁ i j = adj₂ (σ i) (σ j)

/-- The adjacency relation of a simple graph as a Boolean matrix. -/
noncomputable def adjBool {m : ℕ} (G : SimpleGraph (Fin m)) :
    Fin m → Fin m → Bool :=
  fun i j => @decide (G.Adj i j) (Classical.dec _)

/-- `adjBool G i j` is `true` exactly when `i` and `j` are adjacent in `G`. -/
@[simp] theorem adjBool_eq_true {m : ℕ} (G : SimpleGraph (Fin m)) (i j : Fin m) :
    adjBool G i j = true ↔ G.Adj i j := by
  simp [adjBool]

/-- Two simple graphs on `Fin m` are isomorphic iff their Boolean adjacency
matrices are isomorphic as digraphs. -/
theorem digraphIso_adjBool_iff {m : ℕ} (G₁ G₂ : SimpleGraph (Fin m)) :
    DigraphIso (adjBool G₁) (adjBool G₂) ↔ Nonempty (G₁ ≃g G₂) := by
  constructor
  · rintro ⟨σ, hσ⟩
    exact ⟨{ toEquiv := σ,
             map_rel_iff' := fun {a b} => (decide_eq_decide.1 (hσ a b)).symm }⟩
  · rintro ⟨e⟩
    exact ⟨e.toEquiv, fun i j => decide_eq_decide.2 (e.map_adj_iff).symm⟩

end Assay
