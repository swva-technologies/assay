/-
  Assay - machine-checked cryptographic reference specifications
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/hatter6822/Orbcrypt/blob/main/LICENSE
-/

module

public import Assay.GroupAction.Basic
public import Assay.GroupAction.Canonical

@[expose] public section

/-!
# Assay.GroupAction.Invariant

G-invariant functions and their properties: `IsGInvariant`, `IsSeparating`,
the orbit constancy lemma, and proof that canonical forms are G-invariant.

A function is G-invariant if it is unchanged by the group action. A
G-invariant function that takes different values on two points proves that
they lie in different orbits; this is the basic obstruction to hiding which
orbit an element came from (see `docs/CIPHER_RETROSPECTIVE.md`).

## Main definitions and results

* `Assay.IsGInvariant` — `f(g • x) = f(x)` for all `g ∈ G, x ∈ X`
* `Assay.IsGInvariant.comp` — composition preserves G-invariance
* `Assay.isGInvariant_const` — constant functions are G-invariant
* `Assay.invariant_const_on_orbit` — G-invariant functions are constant on orbits
* `Assay.IsSeparating` — invariant function that distinguishes two points
* `Assay.separating_implies_distinct_orbits` — separation implies distinct orbits
* `Assay.canonical_isGInvariant` — canonical form is G-invariant
* `Assay.canon_indicator_isGInvariant` — Boolean indicator
  `fun x => decide (can.canon x = c)` is G-invariant, so a canonical form
  yields a G-invariant Boolean separator for any two distinct orbits.

## References

* docs/CIPHER_RETROSPECTIVE.md — invariants as distinguishers, and why the
  original cipher fails to them.
-/

namespace Assay

variable {G : Type*} {X : Type*} {Y : Type*}

-- ============================================================================
-- Work Unit 2.8: G-Invariant Function Definition
-- ============================================================================

section GInvariant

variable [Group G] [MulAction G X]

/--
A function `f : X → Y` is G-invariant if it is unchanged by the group action:
`f(g • x) = f(x)` for all `g ∈ G` and `x ∈ X`.

Equivalently, `f` is constant on each orbit of `G`. This is the central
concept in the invariant attack theorem (docs/DEVELOPMENT.md §4.4).
-/
def IsGInvariant (f : X → Y) : Prop :=
  ∀ (g : G) (x : X), f (g • x) = f x

/-- Composition with any function preserves G-invariance.
    If `f` is G-invariant, then `h ∘ f` is G-invariant for any `h`. -/
theorem IsGInvariant.comp {f : X → Y} (hf : IsGInvariant (G := G) f)
    {Z : Type*} (h : Y → Z) :
    IsGInvariant (G := G) (h ∘ f) := by
  intro g x
  simp only [Function.comp]
  rw [hf g x]

/-- A constant function is G-invariant. -/
theorem isGInvariant_const (c : Y) :
    IsGInvariant (G := G) (fun (_ : X) => c) := by
  intro _ _; rfl

end GInvariant

-- ============================================================================
-- Work Unit 2.9: Invariant-Orbit Lemma
-- ============================================================================

section InvariantOrbit

variable [Group G] [MulAction G X]

/--
A G-invariant function takes the same value on all elements of an orbit.
If `f` is invariant and `y = g • x`, then `f(y) = f(x)`.

**Proof:** `y ∈ orbit G x` gives `∃ g, g • x = y`. Then
`f(y) = f(g • x) = f(x)` by G-invariance.
-/
theorem invariant_const_on_orbit {f : X → Y}
    (hf : IsGInvariant (G := G) f) {x y : X}
    (hy : y ∈ MulAction.orbit G x) :
    f y = f x := by
  obtain ⟨g, rfl⟩ := MulAction.mem_orbit_iff.mp hy
  exact hf g x

end InvariantOrbit

-- ============================================================================
-- Work Unit 2.10: Separating Invariant Definition
-- ============================================================================

section Separating

variable [Group G] [MulAction G X]

/--
A function `f` separates two points `x₀` and `x₁` under a group action if:
1. `f` is G-invariant, and
2. `f(x₀) ≠ f(x₁)`.

A separating function proves that `x₀` and `x₁` lie in different orbits
(`separating_implies_distinct_orbits`).
-/
def IsSeparating (f : X → Y) (x₀ x₁ : X) : Prop :=
  IsGInvariant (G := G) f ∧ f x₀ ≠ f x₁

/-- A separating invariant implies that its arguments lie in distinct orbits.

    **Proof (by contradiction):** If the orbits were equal, then `x₁ ∈ orbit G x₀`,
    so by `invariant_const_on_orbit` we'd have `f(x₁) = f(x₀)`, contradicting
    the separation condition `f(x₀) ≠ f(x₁)`. -/
theorem separating_implies_distinct_orbits {f : X → Y} {x₀ x₁ : X}
    (h : IsSeparating (G := G) f x₀ x₁) :
    MulAction.orbit G x₀ ≠ MulAction.orbit G x₁ := by
  intro heq
  apply h.2
  -- x₁ ∈ orbit G x₁ = orbit G x₀, so f(x₁) = f(x₀) by invariance
  have hx₁_mem : x₁ ∈ MulAction.orbit G x₀ :=
    heq ▸ MulAction.mem_orbit_self x₁
  exact (invariant_const_on_orbit h.1 hx₁_mem).symm

end Separating

-- ============================================================================
-- Work Unit 2.11: Canonical Form Is G-Invariant
-- ============================================================================

section CanonicalInvariant

variable [Group G] [MulAction G X]

/--
The canonical form function is G-invariant: `canon(g • x) = canon(x)`.
This connects canonical forms to the invariant framework. The proof uses that the group action
preserves orbits (`MulAction.orbit_smul`) together with the canonical form's
orbit characterization property.
-/
theorem canonical_isGInvariant (can : CanonicalForm G X) :
    IsGInvariant (G := G) can.canon := by
  intro g x
  -- orbit G (g • x) = orbit G x by MulAction.orbit_smul
  -- Then can.orbit_iff gives canon (g • x) = canon x
  exact (can.orbit_iff (g • x) x).mpr (MulAction.orbit_smul g x)

/--
**Canonical-form indicator is G-invariant.**

For any canonical form `can : CanonicalForm G X` and any fixed point
`c : X`, the Boolean indicator `fun x => decide (can.canon x = c)` is
G-invariant. The proof composes `decide (· = c)` with the G-invariant
`can.canon` via `canonical_isGInvariant`.

Exposed as a free-standing lemma so users can build G-invariant Boolean
tests without re-deriving the canonical-form invariance argument.
-/
theorem canon_indicator_isGInvariant [DecidableEq X]
    (can : CanonicalForm G X) (c : X) :
    IsGInvariant (G := G) (fun x => decide (can.canon x = c)) := by
  intro g x
  -- Goal: decide (can.canon (g • x) = c) = decide (can.canon x = c).
  -- `canonical_isGInvariant can g x : can.canon (g • x) = can.canon x`
  -- rewrites the LHS to match the RHS exactly.
  show decide (can.canon (g • x) = c) = decide (can.canon x = c)
  rw [canonical_isGInvariant can g x]

end CanonicalInvariant

end Assay
