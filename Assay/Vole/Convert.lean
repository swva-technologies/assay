/-
  Assay - machine-checked cryptographic reference specifications
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/hatter6822/Orbcrypt/blob/main/LICENSE
-/

module
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Module.Defs
public import Mathlib.Algebra.BigOperators.GroupWithZero.Action
public import Mathlib.Data.Fintype.BigOperators

/-!
# VOLE from seeds

VOLE-in-the-head signatures (FAEST, SDitH round 3) commit to a witness with a vector
oblivious linear evaluation built from the leaves of a GGM tree. The prover expands each of
the `N` leaf seeds of a repetition into a string `r x` and combines them: `u` is the sum of
all the strings, and the `j`-th row `v j` is the sum of the strings whose leaf label has bit
`j` set. The verifier learns every leaf seed except the one at a hidden leaf `δ`, which the
Fiat–Shamir challenge picks, and computes its own rows `q j` from the strings it can expand.

This file proves the identity behind it, for strings in any additive group and any labelling
of the leaves by bit vectors: the verifier's row is `q j = v j - [bit j of δ] • u`, and it
does not depend on the hidden string `r δ`. Over a group of characteristic two (strings of
bits, XOR) the coefficient of `r x` in `q j` is `1` exactly when the labels of `x` and `δ`
differ in bit `j`, which is how the references compute it.

The labelling is a parameter because the references order their leaves differently: FAEST
labels leaf `x` by the bits of `x`; SDitH walks the leaves in Gray-code order.

## Main definitions

* `Assay.Vole.voleU`, `Assay.Vole.voleV` — the prover's `u` and rows `v j`.
* `Assay.Vole.voleQ` — the verifier's row `q j` for a hidden leaf `δ`.

## Main results

* `Assay.Vole.voleQ_eq` — `q j = v j - [bit j of δ] • u`.
* `Assay.Vole.voleQ_congr` — `q j` depends only on the strings at leaves other than `δ`.
* `Assay.Vole.voleQ_eq_sum_ne` — in characteristic two, `q j` is the sum of the strings at
  the leaves whose label differs from `δ`'s in bit `j`.
-/

@[expose] public section

namespace Assay.Vole

open Finset

variable {N κ : ℕ} {M : Type*} [AddCommGroup M]

/-- A bit as an integer coefficient. -/
def bitCoeff (b : Bool) : ℤ := if b then 1 else 0

/-- The prover's `u`: the sum of the leaf strings. -/
def voleU (r : Fin N → M) : M := ∑ x, r x

/-- The prover's row `v j`: the sum of the leaf strings whose label has bit `j` set. -/
def voleV (label : Fin N → Fin κ → Bool) (r : Fin N → M) (j : Fin κ) : M :=
  ∑ x, bitCoeff (label x j) • r x

/-- The verifier's row `q j` for the hidden leaf `δ`: each leaf string weighted by the
difference of its label bit and `δ`'s. The weight of `r δ` is zero, so the verifier computes
it without the hidden seed (`voleQ_congr`). -/
def voleQ (label : Fin N → Fin κ → Bool) (r : Fin N → M) (δ : Fin N) (j : Fin κ) : M :=
  ∑ x, (bitCoeff (label x j) - bitCoeff (label δ j)) • r x

/-- The VOLE identity: the verifier's row is the prover's row minus `u` where `δ`'s label has
bit `j` set. -/
theorem voleQ_eq (label : Fin N → Fin κ → Bool) (r : Fin N → M) (δ : Fin N) (j : Fin κ) :
    voleQ label r δ j = voleV label r j - bitCoeff (label δ j) • voleU r := by
  -- Distribute the difference of coefficients over the sum.
  unfold voleQ voleV voleU
  rw [Finset.smul_sum, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun x _ => sub_smul _ _ _

/-- The verifier's row does not depend on the string at the hidden leaf. -/
theorem voleQ_congr (label : Fin N → Fin κ → Bool) {r r' : Fin N → M} (δ : Fin N)
    (h : ∀ x, x ≠ δ → r x = r' x) (j : Fin κ) : voleQ label r δ j = voleQ label r' δ j := by
  -- Term by term: at `δ` the coefficient is zero, elsewhere the strings agree.
  refine Finset.sum_congr rfl fun x _ => ?_
  by_cases hx : x = δ
  · subst hx; simp
  · rw [h x hx]

/-- In characteristic two, the verifier's row is the sum of the strings at the leaves whose
label differs from `δ`'s in bit `j`. -/
theorem voleQ_eq_sum_ne (h2 : ∀ m : M, m + m = 0) (label : Fin N → Fin κ → Bool)
    (r : Fin N → M) (δ : Fin N) (j : Fin κ) :
    voleQ label r δ j = ∑ x, if label x j ≠ label δ j then r x else 0 := by
  -- Each coefficient is `0`, `1` or `-1`, and `-m = m` in characteristic two.
  have hneg : ∀ m : M, -m = m := fun m => neg_eq_of_add_eq_zero_left (h2 m)
  refine Finset.sum_congr rfl fun x _ => ?_
  cases label x j <;> cases label δ j <;> simp [bitCoeff, hneg]

end Assay.Vole
