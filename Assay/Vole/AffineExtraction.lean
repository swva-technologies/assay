/-
Copyright (c) 2026 swva-technologies. All rights reserved.
Released under MIT license as described in the file LICENSE.
-/
module

public import Assay.Vole.Protocol
import Mathlib.Tactic.LinearCombination

/-!
# Affine extraction from the VOLE hash

The VOLE consistency check of FAEST is the KOS check: the verifier hashes its opened keys `q`
with a hash `A` chosen after the commitment and accepts when `A q = ṽ + Δ ũ` for the prover's
hashed values `ũ, ṽ`. Here the commitment is arbitrary: a finite set `S` of possible openings
`(Δ, q)`, at most one per `Δ` (the graph of a partial response function). For a hash `A` under
which no three openings of `S` that are not collinear have collinear images (`HashCollinear`),
every `(ũ, ṽ)` determines a line `q = v + Δ u` through all the openings of `S` that pass the
check (`exists_line_of_not_hashCollinear`); and if the hash family catches nonzero vectors with
`n` exceptions, at most `|S|³ · n` keys are bad (`card_hashCollinear_le`).

So a committed response that is an arbitrary function of `Δ` behaves, after the check, as a
VOLE correlation `q = v + Δ u`, except for a `|S|³ n / |C|` share of hash keys.

## Main definitions

* `Assay.Vole.HashCollinear` — three openings, not collinear, with collinear hash images.

## Main results

* `Assay.Vole.exists_line_of_not_hashCollinear` — extraction of the line.
* `Assay.Vole.card_hashCollinear_le` — the bad hash keys are at most `|S|³ · n`.
-/

@[expose] public section

namespace Assay.Vole

open Finset

variable {F : Type*} [Field F] {L m : ℕ}

/-- The hash of a difference. -/
theorem hashF_sub (A : Fin m → Fin L → F) (v w : Fin L → F) :
    hashF A (v - w) = hashF A v - hashF A w := by
  funext r
  simp [hashF, mul_sub, Finset.sum_sub_distrib]

/-- The hash of a multiple. -/
theorem hashF_smul (A : Fin m → Fin L → F) (a : F) (v : Fin L → F) :
    hashF A (a • v) = a • hashF A v := by
  funext r
  simp [hashF, Finset.mul_sum, mul_left_comm]

/-- Vectors over `F` read in `F` are themselves. -/
theorem liftBits_self (w : Fin L → F) : liftBits (K := F) (F := F) w = w :=
  funext fun _ => rfl

/-- The vector `(Δ₁ - Δ₀) (q₂ - q₀) - (Δ₂ - Δ₀) (q₁ - q₀)`, zero exactly when the openings
`(Δ₀, q₀)`, `(Δ₁, q₁)`, `(Δ₂, q₂)` are collinear (for `Δ₀ ≠ Δ₁`). -/
def collinearDefect (p₀ p₁ p₂ : F × (Fin L → F)) : Fin L → F :=
  (p₁.1 - p₀.1) • (p₂.2 - p₀.2) - (p₂.1 - p₀.1) • (p₁.2 - p₀.2)

/-- The bad event of the check for the hash `A`: three openings of `S` that are not collinear
have collinear hash images. -/
def HashCollinear (A : Fin m → Fin L → F) (S : Finset (F × (Fin L → F))) : Prop :=
  ∃ p₀ ∈ S, ∃ p₁ ∈ S, ∃ p₂ ∈ S, collinearDefect p₀ p₁ p₂ ≠ 0 ∧
    hashF A (collinearDefect p₀ p₁ p₂) = 0

/-- **Affine extraction.** If `S` has at most one opening per `Δ` and the hash `A` has no bad
triple in `S`, then for all hashed values `ũ, ṽ` there is a line `(u, v)` through every opening
of `S` that passes the check `A q = ṽ + Δ ũ`. -/
theorem exists_line_of_not_hashCollinear {A : Fin m → Fin L → F} {S : Finset (F × (Fin L → F))}
    (hS : ∀ p ∈ S, ∀ p' ∈ S, p.1 = p'.1 → p = p') (hA : ¬ HashCollinear A S)
    (ut vt : Fin m → F) :
    ∃ u v : Fin L → F, ∀ p ∈ S, hashF A p.2 = vt + p.1 • ut → p.2 = v + p.1 • u := by
  -- Two passing openings with different `Δ` give the line; a third passing opening has a
  -- hashed defect of zero, so (no bad triple) a zero defect: it is on the line.
  by_cases hP : ∃ p₀ ∈ S, ∃ p₁ ∈ S, p₀.1 ≠ p₁.1 ∧ hashF A p₀.2 = vt + p₀.1 • ut ∧
      hashF A p₁.2 = vt + p₁.1 • ut
  · obtain ⟨p₀, h₀, p₁, h₁, hne, hp₀, hp₁⟩ := hP
    have hd : p₁.1 - p₀.1 ≠ 0 := sub_ne_zero.mpr (Ne.symm hne)
    refine ⟨(p₁.1 - p₀.1)⁻¹ • (p₁.2 - p₀.2), p₀.2 - p₀.1 • ((p₁.1 - p₀.1)⁻¹ • (p₁.2 - p₀.2)),
      fun p hp hpass => ?_⟩
    have hzero : hashF A (collinearDefect p₀ p₁ p) = 0 := by
      simp only [collinearDefect, hashF_sub, hashF_smul, hpass, hp₀, hp₁]
      funext r
      simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
      ring
    have hdef : collinearDefect p₀ p₁ p = 0 := by
      by_contra hne'
      exact hA ⟨p₀, h₀, p₁, h₁, p, hp, hne', hzero⟩
    funext i
    have hi := congrFun hdef i
    simp only [collinearDefect, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hi
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    have key : p.2 i - p₀.2 i = (p.1 - p₀.1) * (p₁.1 - p₀.1)⁻¹ * (p₁.2 i - p₀.2 i) := by
      rw [eq_comm, mul_comm (p.1 - p₀.1), mul_assoc, inv_mul_eq_iff_eq_mul₀ hd]
      linear_combination -hi
    linear_combination key
  · -- At most one `Δ` passes, so at most one opening: a constant line through it.
    push Not at hP
    by_cases hE : ∃ p₀ ∈ S, hashF A p₀.2 = vt + p₀.1 • ut
    · obtain ⟨p₀, h₀, hp₀⟩ := hE
      refine ⟨0, p₀.2, fun p hp hpass => ?_⟩
      by_cases he : p₀.1 = p.1
      · rw [hS p₀ h₀ p hp he]; simp
      · exact absurd hpass (hP p₀ h₀ p hp he hp₀)
    · push Not at hE
      exact ⟨0, 0, fun p hp hpass => absurd hpass (hE p hp)⟩

open Classical in
/-- **The bad hash keys are few.** If the family `hash` catches nonzero vectors with `n`
exceptions, at most `|S|³ · n` keys have a bad triple in `S`. -/
theorem card_hashCollinear_le {C : Type*} [Fintype C] [DecidableEq F]
    {hash : C → Fin m → Fin L → F} {n : ℕ} (hH : CatchesNonzero F hash n)
    (S : Finset (F × (Fin L → F))) :
    (univ.filter fun h => HashCollinear (hash h) S).card ≤ S.card ^ 3 * n := by
  -- A union over the triples of `S` of the keys that send that triple's nonzero defect to zero.
  calc (univ.filter fun h => HashCollinear (hash h) S).card
      ≤ ((S ×ˢ S ×ˢ S).biUnion fun t => univ.filter fun h =>
          collinearDefect t.1 t.2.1 t.2.2 ≠ 0 ∧
            hashF (hash h) (collinearDefect t.1 t.2.1 t.2.2) = 0).card := by
        refine card_le_card fun h hh => ?_
        simp only [mem_filter, mem_univ, true_and] at hh
        obtain ⟨p₀, h₀, p₁, h₁, p₂, h₂, hc⟩ := hh
        exact mem_biUnion.mpr ⟨(p₀, p₁, p₂), by simp [h₀, h₁, h₂], by simpa using hc⟩
    _ ≤ ∑ t ∈ S ×ˢ S ×ˢ S, (univ.filter fun h =>
          collinearDefect t.1 t.2.1 t.2.2 ≠ 0 ∧
            hashF (hash h) (collinearDefect t.1 t.2.1 t.2.2) = 0).card := card_biUnion_le
    _ ≤ ∑ _t ∈ S ×ˢ S ×ˢ S, n := by
        refine sum_le_sum fun t _ => ?_
        by_cases hw : collinearDefect t.1 t.2.1 t.2.2 = 0
        · simp [hw]
        · refine (card_le_card fun h hh => ?_).trans (hH _ hw)
          simp only [mem_filter, mem_univ, true_and] at hh ⊢
          rw [liftBits_self]
          exact hh.2
    _ = S.card ^ 3 * n := by rw [sum_const, card_product, card_product, smul_eq_mul]; ring

end Assay.Vole
