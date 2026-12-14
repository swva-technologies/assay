/-
  Assay - machine-checked cryptographic reference specifications
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/hatter6822/Orbcrypt/blob/main/LICENSE
-/

module

public import Assay.Hardness.GraphIso

@[expose] public section

/-!
# Projection reductions from graph isomorphism

The reduction statements of `Assay.Hardness` ask for an encoder that is a
*projection* of the input adjacency matrix in the sense of Skyum and Valiant:
every entry of the output (a codeword bit, a generator-matrix entry, a tensor
coefficient) is a fixed function of at most one adjacency bit, and the output
has polynomially many entries. Projections are the finest of the usual
reduction notions: each output entry is a constant, an input bit or a fixed
function of one input bit, so any uniform family of them is computable in
logarithmic space, in `AC⁰` and in polynomial time.

An existence statement without such a constraint says little. With
classical choice, an encoder can send each isomorphism class to its own
object (for example the output of a known reduction on a chosen
representative), and the iff then holds by construction. This file proves
that no projection does that: a projection whose output depends only on the
isomorphism class of a simple graph on at least three vertices is constant
(`AdjProjection.eval_adjBool_eq_of_isoInvariant`), so it cannot separate
the empty graph from the complete graph (`AdjProjection.not_iff_of_isoInvariant`),
whereas the choice encoder meets the bare iff (`iff_comp_isoClassRep`).

## Main definitions

* `Assay.AdjProjection m ι α` — a projection from adjacency matrices on
  `Fin m` to `ι`-indexed data in `α`: the bit each entry reads (or none) and
  the value it takes on that bit.
* `Assay.AdjProjection.eval` — the output on an adjacency matrix.
* `Assay.AdjProjection.ofLocal` — the projection of a family whose entries
  each depend on one designated bit.
* `Assay.PolyBounded` — a size function bounded by a polynomial.
* `Assay.isoClassRep` — a representative of the isomorphism class, chosen
  by `Quotient.out`.

## Main results

* `AdjProjection.eval_ofLocal`.
* `AdjProjection.eval_adjBool_eq_of_isoInvariant`,
  `AdjProjection.not_iff_of_isoInvariant`: sanity lemmas.
* `iff_comp_isoClassRep`: precomposing an encoder with the class
  representative keeps its iff, so the iff alone does not exclude encoders
  that factor through isomorphism classes.

## References

* S. Skyum, L. G. Valiant, *A complexity theory based on Boolean algebra*,
  J. ACM 32(2) (1985), 484–502 (projections and p-projections).
-/

namespace Assay

/-- A size function is *polynomially bounded* when `f m ≤ c · (m + 1) ^ k`
for some constants `c` and `k`. -/
def PolyBounded (f : ℕ → ℕ) : Prop :=
  ∃ c k : ℕ, ∀ m, f m ≤ c * (m + 1) ^ k

/-- A *projection* from adjacency matrices on `Fin m` to `ι`-indexed data with
values in `α`. Entry `x` reads the adjacency bit at `pos x` (no bit when
`pos x = none`) and takes the value `val x b` on that bit `b`. -/
structure AdjProjection (m : ℕ) (ι : Type*) (α : Type*) where
  /-- The adjacency bit entry `x` reads, if any. -/
  pos : ι → Option (Fin m × Fin m)
  /-- The value of entry `x` as a function of the bit it reads. -/
  val : ι → Bool → α

namespace AdjProjection

variable {m : ℕ} {ι α : Type*}

/-- The bit entry `x` reads from `adj`: `adj u v` when `pos x = some (u, v)`,
and `false` when it reads none. -/
def bit (p : AdjProjection m ι α) (adj : Fin m → Fin m → Bool) (x : ι) : Bool :=
  (p.pos x).elim false fun q => adj q.1 q.2

/-- The output of a projection on an adjacency matrix. -/
def eval (p : AdjProjection m ι α) (adj : Fin m → Fin m → Bool) : ι → α :=
  fun x => p.val x (p.bit adj x)

/-- The output of a projection indexed by pairs, read as a matrix: row `i`
is the family `j ↦ eval adj (i, j)`. -/
def matrix {κ : Type*} (p : AdjProjection m (ι × κ) α) (adj : Fin m → Fin m → Bool) :
    ι → κ → α :=
  fun i j => p.eval adj (i, j)

/-- The projection of `f`, whose entry `x` depends on `adj` only through the
bit at `pos x`: the value of entry `x` on a bit `b` is `f x` at the constant
matrix `b`. -/
def ofLocal (pos : ι → Option (Fin m × Fin m))
    (f : ι → (Fin m → Fin m → Bool) → α) : AdjProjection m ι α where
  pos := pos
  val x b := f x fun _ _ => b

/-- If entry `x` of `f` depends on `adj` only through the bit at `pos x`, the
projection `ofLocal pos f` computes `f`. -/
theorem eval_ofLocal {pos : ι → Option (Fin m × Fin m)}
    {f : ι → (Fin m → Fin m → Bool) → α}
    (hf : ∀ x adj adj', (∀ q, pos x = some q → adj q.1 q.2 = adj' q.1 q.2) →
      f x adj = f x adj')
    (adj : Fin m → Fin m → Bool) : (ofLocal pos f).eval adj = fun x => f x adj := by
  funext x
  simp only [eval, bit, ofLocal]
  cases h : pos x with
  | none => exact hf x _ _ (fun q hq => by simp [h] at hq)
  | some q =>
    refine hf x _ _ (fun q' hq' => ?_)
    rw [h, Option.some.injEq] at hq'
    subst hq'
    rfl

end AdjProjection

-- ============================================================================
-- Sanity lemmas: projections cannot factor through isomorphism classes
-- ============================================================================

section IsoInvariance

variable {m : ℕ}

/-- The simple graph on `Fin m` whose only edge is `s(u, v)` (no edge when
`u = v`). -/
def singleEdge (u v : Fin m) : SimpleGraph (Fin m) :=
  SimpleGraph.fromEdgeSet {s(u, v)}

/-- Moving the far end of a single edge gives an isomorphic graph: the
transposition of `v` and `w` carries the edge `s(u, v)` to `s(u, w)`. -/
def singleEdgeIso (u v w : Fin m) (hv : v ≠ u) (hw : w ≠ u) :
    singleEdge u v ≃g singleEdge u w where
  toEquiv := Equiv.swap v w
  map_rel_iff' := by
    intro a b
    have hu : Equiv.swap v w u = u := Equiv.swap_apply_of_ne_of_ne hv.symm hw.symm
    simp only [singleEdge, SimpleGraph.fromEdgeSet_adj, Set.mem_singleton_iff,
      ne_eq, (Equiv.swap v w).injective.eq_iff]
    have key : s(Equiv.swap v w a, Equiv.swap v w b) = s(u, w) ↔ s(a, b) = s(u, v) := by
      have hmap : s(u, w) = Sym2.map (Equiv.swap v w) s(u, v) := by
        rw [Sym2.map_mk, hu, Equiv.swap_apply_left]
      rw [hmap, ← Sym2.map_mk]
      exact (Sym2.map.injective (Equiv.swap v w).injective).eq_iff
    rw [key]

/-- **Sanity lemma.** A projection whose output depends only on the
isomorphism class of a simple graph on at least three vertices is constant.

Entry `x` reads at most one bit. If it reads the pair `s(u, v)` with `u ≠ v`,
the single-edge graphs on `s(u, v)` and `s(u, w)` are isomorphic, and the
entry sees the bit `true` on the first and `false` on the second, so its
value does not depend on the bit. A diagonal bit is `false` on every simple
graph. -/
theorem AdjProjection.eval_adjBool_eq_of_isoInvariant {ι α : Type*}
    (p : AdjProjection m ι α) (hm : 3 ≤ m)
    (hp : ∀ G₁ G₂ : SimpleGraph (Fin m), Nonempty (G₁ ≃g G₂) →
      p.eval (adjBool G₁) = p.eval (adjBool G₂))
    (G : SimpleGraph (Fin m)) : p.eval (adjBool G) = p.eval (adjBool ⊥) := by
  funext x
  simp only [AdjProjection.eval, AdjProjection.bit]
  cases h : p.pos x with
  | none => rfl
  | some q =>
    obtain ⟨u, v⟩ := q
    have hbot : adjBool (⊥ : SimpleGraph (Fin m)) u v = false := by simp [adjBool]
    simp only [Option.elim, hbot]
    cases hG : adjBool G u v with
    | false => rfl
    | true =>
      have huv : v ≠ u := fun e => by
        subst e; exact G.irrefl ((adjBool_eq_true G _ _).1 hG)
      obtain ⟨w, hwu, hwv⟩ : ∃ w : Fin m, w ≠ u ∧ w ≠ v := by
        by_contra hne
        push Not at hne
        have h0 := hne ⟨0, by omega⟩
        have h1 := hne ⟨1, by omega⟩
        have h2 := hne ⟨2, by omega⟩
        simp only [ne_eq, Fin.ext_iff] at h0 h1 h2
        omega
      have hx := congrFun (hp _ _ ⟨singleEdgeIso u v w huv hwu⟩) x
      simp only [AdjProjection.eval, AdjProjection.bit, h, Option.elim] at hx
      have h1 : adjBool (singleEdge u v) u v = true := by
        rw [adjBool_eq_true]
        simp [singleEdge, SimpleGraph.fromEdgeSet_adj, huv.symm]
      have h2 : adjBool (singleEdge u w) u v = false := by
        have : ¬ (singleEdge u w).Adj u v := by
          simp only [singleEdge, SimpleGraph.fromEdgeSet_adj, Set.mem_singleton_iff,
            Sym2.eq_iff]
          rintro ⟨h | h, -⟩
          · exact hwv h.2.symm
          · exact hwu h.1.symm
        simpa [adjBool] using this
      rw [h1, h2] at hx
      exact hx

/-- **Sanity lemma.** No projection whose output depends only on the
isomorphism class satisfies a reduction iff into a reflexive relation, on
simple graphs with at least three vertices: the empty and complete graphs
are not isomorphic, yet their outputs are equal and hence related. -/
theorem AdjProjection.not_iff_of_isoInvariant {ι α : Type*}
    (p : AdjProjection m ι α) (hm : 3 ≤ m)
    (hp : ∀ G₁ G₂ : SimpleGraph (Fin m), Nonempty (G₁ ≃g G₂) →
      p.eval (adjBool G₁) = p.eval (adjBool G₂))
    (R : (ι → α) → (ι → α) → Prop) (hR : ∀ y, R y y) :
    ¬ ∀ G₁ G₂ : SimpleGraph (Fin m),
      Nonempty (G₁ ≃g G₂) ↔ R (p.eval (adjBool G₁)) (p.eval (adjBool G₂)) := by
  intro h
  have hrel : R (p.eval (adjBool ⊤)) (p.eval (adjBool ⊥)) := by
    rw [p.eval_adjBool_eq_of_isoInvariant hm hp ⊤]; exact hR _
  obtain ⟨e⟩ := (h ⊤ ⊥).2 hrel
  have h01 : (⊤ : SimpleGraph (Fin m)).Adj ⟨0, by omega⟩ ⟨1, by omega⟩ := by
    simp [Fin.ext_iff]
  exact (e.map_adj_iff.2 h01 : (⊥ : SimpleGraph (Fin m)).Adj _ _)

/-- **Sanity lemma, directed form.** A projection of digraph adjacency
matrices whose output is invariant under digraph isomorphism satisfies no
reduction iff into a reflexive relation, on at least three vertices. -/
theorem AdjProjection.not_iff_digraphIso_of_isoInvariant {ι α : Type*}
    (p : AdjProjection m ι α) (hm : 3 ≤ m)
    (hp : ∀ adj₁ adj₂ : Fin m → Fin m → Bool, DigraphIso adj₁ adj₂ →
      p.eval adj₁ = p.eval adj₂)
    (R : (ι → α) → (ι → α) → Prop) (hR : ∀ y, R y y) :
    ¬ ∀ adj₁ adj₂ : Fin m → Fin m → Bool,
      DigraphIso adj₁ adj₂ ↔ R (p.eval adj₁) (p.eval adj₂) := by
  intro h
  refine p.not_iff_of_isoInvariant hm
    (fun G₁ G₂ hG => hp _ _ ((digraphIso_adjBool_iff G₁ G₂).2 hG)) R hR ?_
  intro G₁ G₂
  rw [← digraphIso_adjBool_iff]
  exact h _ _

/-- Isomorphism of simple graphs on `Fin m`, as a setoid. -/
def isoSetoid (m : ℕ) : Setoid (SimpleGraph (Fin m)) where
  r G₁ G₂ := Nonempty (G₁ ≃g G₂)
  iseqv := ⟨fun _ => ⟨SimpleGraph.Iso.refl⟩, fun ⟨e⟩ => ⟨e.symm⟩,
    fun ⟨e⟩ ⟨f⟩ => ⟨f.comp e⟩⟩

/-- A representative of the isomorphism class of `G`, chosen by
`Quotient.out`. -/
noncomputable def isoClassRep (G : SimpleGraph (Fin m)) : SimpleGraph (Fin m) :=
  (Quotient.mk (isoSetoid m) G).out

/-- The representative is isomorphic to the graph. -/
theorem isoClassRep_iso (G : SimpleGraph (Fin m)) : Nonempty (isoClassRep G ≃g G) :=
  Quotient.mk_out (s := isoSetoid m) G

/-- Isomorphic graphs have the same representative. -/
theorem isoClassRep_eq_of_iso {G₁ G₂ : SimpleGraph (Fin m)} (h : Nonempty (G₁ ≃g G₂)) :
    isoClassRep G₁ = isoClassRep G₂ :=
  congrArg Quotient.out (Quotient.sound (s := isoSetoid m) h)

/-- **What the bare iff allows.** Precomposing an encoder with the class
representative keeps its iff. The resulting encoder factors through
isomorphism classes, so by `AdjProjection.not_iff_of_isoInvariant` it is not
a projection on three or more vertices; an iff without the projection
constraint does not exclude it. -/
theorem iff_comp_isoClassRep {β : Type*} (e : SimpleGraph (Fin m) → β) (R : β → β → Prop)
    (h : ∀ G₁ G₂ : SimpleGraph (Fin m), Nonempty (G₁ ≃g G₂) ↔ R (e G₁) (e G₂))
    (G₁ G₂ : SimpleGraph (Fin m)) :
    Nonempty (G₁ ≃g G₂) ↔ R (e (isoClassRep G₁)) (e (isoClassRep G₂)) := by
  rw [← h]
  obtain ⟨r₁⟩ := isoClassRep_iso G₁
  obtain ⟨r₂⟩ := isoClassRep_iso G₂
  exact ⟨fun ⟨f⟩ => ⟨r₂.symm.comp (f.comp r₁)⟩, fun ⟨f⟩ => ⟨r₂.comp (f.comp r₁.symm)⟩⟩

end IsoInvariance

end Assay
