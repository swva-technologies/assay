/-
  Assay - machine-checked cryptographic reference specifications
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/hatter6822/Orbcrypt/blob/main/LICENSE
-/
module

public import Assay.Problem.Basic
public import Assay.Problem.CodeEquivalence
public import Assay.Signature

/-!
# What a public key reveals: orbit invariants and leaky publications

A key generator for a group-action problem modulo a second action `H` draws a base point
`x₀` and a secret `g`, and publishes something about `g • x₀`. Only the `H`-orbit of `g • x₀`
is meant to be public. This file proves both sides of that statement.

* **Invariant publications reveal nothing beyond the orbit.** If the key generator publishes
  `f (g • x₀)` for a function `f` that is constant on `H`-orbits and separates them (a complete
  invariant), then key recovery for it is exactly as hard as for the canonical form
  (`canonGenerable`): a solver for the published invariant translates into a solver for the
  canonical form with the same success probability (`invariantGenerable_le_canonGenerable`).
  So a scheme may publish any complete invariant (a systematic form, a sorted list, a hash of
  the canonical form, ...) without weakening its key-recovery problem.
* **Publishing a point of the orbit can reveal the secret.** For monomial maps acting on
  generator matrices, the matrix `monoRows g M₀` determines `g` as soon as the columns of `M₀`
  are nonzero and pairwise non-proportional (`monoRows_injective`): the columns of
  `monoRows g M₀` are those of `M₀`, permuted and scaled. That is why the LESS-shaped key
  generators publish a canonical form under `GL_k` and not `g • x₀` itself. The statement is
  information-theoretic: it says the published matrix fixes `g`, not how fast `g` is found.

## Main definitions

* `Assay.invariantRel`, `Assay.invariantGenerable` — key recovery when `f (g • x₀)` is published.
* `Assay.IsCompleteInvariant` — `f` is constant on `H`-orbits and separates them.
* `Assay.ColumnsSeparated` — nonzero, pairwise non-proportional columns.

## Main results

* `Assay.invariantGenerable_le_canonGenerable`.
* `Assay.monoRows_injective`.
-/

@[expose] public section

open OracleSpec OracleComp

namespace Assay

/-! ## Publishing a complete invariant -/

section invariant

variable (G : Type) [Group G] [SampleableType G]
variable (X : Type) [MulAction G X] [DecidableEq X]
variable {H : Type} [Group H] [MulAction H X]
variable (cf : CanonicalForm H X)
variable {Y : Type} [DecidableEq Y]

/-- `f` is a complete invariant of the `H`-orbits: two points have the same value exactly when
they lie in the same orbit, that is, when their canonical forms agree. -/
def IsCompleteInvariant (f : X → Y) : Prop :=
  ∀ x y, f x = f y ↔ cf.canon x = cf.canon y

variable {X cf}

omit [DecidableEq X] [DecidableEq Y] in
/-- A complete invariant takes the same value on a point and on its canonical form. -/
theorem IsCompleteInvariant.apply_canon {f : X → Y} (hf : IsCompleteInvariant X cf f) (x : X) :
    f (cf.canon x) = f x :=
  (hf _ _).mpr (canon_idem cf x)

omit [DecidableEq X] [DecidableEq Y] in
/-- The canonical form is a complete invariant. -/
theorem isCompleteInvariant_canon : IsCompleteInvariant X cf cf.canon :=
  fun _ _ => Iff.rfl

variable (X)

/-- The relation of key recovery when `f (g • x₀)` is published: `g'` is a key when
`f (g' • x₀)` is the published value. -/
def invariantRel (f : X → Y) (stmt : X × Y) (g : G) : Bool :=
  decide (f (g • stmt.1) = stmt.2)

/-- Key generation that publishes `(x₀, f (g • x₀))` for a base point `x₀ ← base` and a uniform
secret `g`. -/
def invariantGenerable (f : X → Y) (base : ProbComp X) :
    GenerableRelation (X × Y) G (invariantRel G X f) where
  gen := do
    let x₀ ← base
    let g ← $ᵗ G
    return ((x₀, f (g • x₀)), g)
  gen_sound := by
    intro stmt g h
    simp only [mem_support_bind_iff, mem_support_pure_iff, Prod.mk.injEq] at h
    obtain ⟨x₀, -, g', -, rfl, rfl⟩ := h
    simp [invariantRel]

/-- **A complete invariant reveals nothing beyond the orbit.** Publishing `f (g • x₀)` for a
complete invariant `f` of the `H`-orbits gives a key-recovery problem no easier than publishing
the canonical form: a solver `adv` for it, run on `(x₀, f c)` for the published canonical form
`c`, recovers a key of `canonGenerable` exactly as often. -/
theorem invariantGenerable_le_canonGenerable (f : X → Y) (hf : IsCompleteInvariant X cf f)
    (base : ProbComp X) (adv : X × Y → ProbComp G) :
    Pr{let b ← hardRelationExperiment (invariantGenerable G X f base) adv}[b = true] ≤
      Pr{let b ← (hardRelationExperiment (canonGenerable G X cf base)
        (translateSolver (fun stmt => (stmt.1, f stmt.2)) (fun _ w => w) adv))}[b = true] := by
  refine hardRelationExperiment_le_translateSolver _ _ _ _ ?_ ?_ adv
  · -- The translated statements are the published invariants: `f (canon x) = f x`.
    simp only [invariantGenerable, canonGenerable, map_bind, map_pure, hf.apply_canon]
    exact EvalDistEq.rfl
  · intro p hp w hw
    simp only [canonGenerable, mem_support_bind_iff, mem_support_pure_iff] at hp
    obtain ⟨x₀, -, g, -, rfl⟩ := hp
    simp only [invariantRel, decide_eq_true_eq] at hw
    simp only [canonRel, decide_eq_true_eq]
    exact (hf _ _).mp hw

end invariant

/-! ## Publishing a point of the orbit -/

section monomial

variable {F : Type} [Field F] {k n : ℕ}

/-- Column `j` of a matrix with rows indexed by `Fin k`. -/
def column (M : Matrix (Fin k) (Fin n) F) (j : Fin n) : Fin k → F :=
  fun r => M r j

/-- The columns of `M` are nonzero and pairwise non-proportional. -/
def ColumnsSeparated (M : Matrix (Fin k) (Fin n) F) : Prop :=
  (∀ j, column M j ≠ 0) ∧ ∀ i j (a : F), column M i = a • column M j → i = j

/-- Column `i` of `monoRows g M` is column `π⁻¹ i` of `M` scaled by `d i`. -/
theorem column_monoRows (g : MonomialMap F n) (M : Matrix (Fin k) (Fin n) F) (i : Fin n) :
    column (monoRows g M) i = (g.2 i : F) • column M (g.1.symm i) := by
  ext r
  simp [column, monoRows, monoCode_apply]

/-- **A point of the orbit can reveal the secret.** When the columns of `M` are nonzero and
pairwise non-proportional, the generator matrix `monoRows g M` determines the monomial map `g`. -/
theorem monoRows_injective {M : Matrix (Fin k) (Fin n) F} (hM : ColumnsSeparated M) :
    Function.Injective fun g : MonomialMap F n => monoRows g M := by
  intro g g' h
  have hcol : ∀ i, (g.2 i : F) • column M (g.1.symm i) =
      (g'.2 i : F) • column M (g'.1.symm i) := fun i => by
    rw [← column_monoRows, ← column_monoRows]
    exact congrArg (column · i) h
  -- The permutations agree: otherwise two columns of `M` would be proportional.
  have hperm : ∀ i, g.1.symm i = g'.1.symm i := fun i => by
    refine hM.2 _ _ ((g.2 i : F)⁻¹ * g'.2 i) ?_
    rw [mul_smul, ← hcol i, smul_smul, inv_mul_cancel₀ (g.2 i).ne_zero, one_smul]
  -- Then the scalars agree, as the columns are nonzero.
  have hscal : ∀ i, g.2 i = g'.2 i := fun i => by
    have h' := hcol i
    rw [hperm i] at h'
    exact Units.ext (smul_left_injective F (hM.1 _) h')
  obtain ⟨π, d⟩ := g
  obtain ⟨π', d'⟩ := g'
  have hπ : π = π' := by
    simpa using congrArg Equiv.symm (Equiv.ext hperm : π.symm = π'.symm)
  exact Prod.ext hπ (funext hscal)

end monomial

end Assay
