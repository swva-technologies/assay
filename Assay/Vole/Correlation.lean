/-
  Assay - machine-checked cryptographic reference specifications
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/hatter6822/Orbcrypt/blob/main/LICENSE
-/

module
public import Assay.Vole.Convert
public import Mathlib.Algebra.Algebra.Basic

/-!
# The VOLE correlation

`Assay.Vole.Convert` gives, row by row, the identity `q j = v j - [bit j of δ] • u` between
the verifier's and the prover's rows. VOLE-in-the-head schemes read the `κ` rows column by
column, as elements of an extension field: position `i` of the rows, weighted by a family
`β` of field elements (a basis of `F_{2^κ}` over `F₂` in the references), gives the prover's
tag `V i`, the verifier's key `Q i` and the global key `Δ`, the hidden leaf's label read the
same way. This file proves the VOLE correlation `Q i = V i - u i • Δ`: the prover holds the
bit `u i` and its tag `V i`, the verifier the key `Q i` and `Δ`. In characteristic two this
is the references' `Q = V + u Δ`.

The strings are vectors over a commutative ring `A` (the bits `ZMod 2` in the references)
and the tags lie in an `A`-algebra `F`, with any family `β`.

## Main definitions

* `Assay.Vole.tag` — the prover's tag `V i`.
* `Assay.Vole.key` — the verifier's key `Q i`.
* `Assay.Vole.globalKey` — `Δ`, the hidden leaf's label as an element of `F`.

## Main results

* `Assay.Vole.key_eq` — the VOLE correlation `Q i = V i - u i • Δ`.
* `Assay.Vole.key_congr` — the keys do not depend on the hidden leaf's string.
-/

@[expose] public section

namespace Assay.Vole

open Finset

variable {N κ ℓ : ℕ} {A F : Type*} [CommRing A] [CommRing F] [Algebra A F]

/-- A vector of `κ` coordinates read as an element of `F` through the family `β`. -/
def combine (β : Fin κ → F) (c : Fin κ → A) : F := ∑ j, c j • β j

/-- The prover's tag at position `i`: the rows `v j` at `i`, read through `β`. -/
def tag (β : Fin κ → F) (label : Fin N → Fin κ → Bool) (r : Fin N → Fin ℓ → A) (i : Fin ℓ) :
    F :=
  combine β fun j => voleV label r j i

/-- The global key: the hidden leaf's label, read through `β`. -/
def globalKey (β : Fin κ → F) (label : Fin N → Fin κ → Bool) (δ : Fin N) : F :=
  ∑ j, bitCoeff (label δ j) • β j

/-- The verifier's key at position `i`: the rows `q j` at `i`, read through `β`. -/
def key (β : Fin κ → F) (label : Fin N → Fin κ → Bool) (r : Fin N → Fin ℓ → A) (δ : Fin N)
    (i : Fin ℓ) : F :=
  combine β fun j => voleQ label r δ j i

/-- The VOLE correlation: the verifier's key is the prover's tag minus the prover's bit
times the global key. -/
theorem key_eq (β : Fin κ → F) (label : Fin N → Fin κ → Bool) (r : Fin N → Fin ℓ → A)
    (δ : Fin N) (i : Fin ℓ) :
    key β label r δ i = tag β label r i - voleU r i • globalKey β label δ := by
  -- Rewrite each row with `voleQ_eq` at position `i`, then pull the sums apart.
  have hrow : ∀ j, voleQ label r δ j i =
      voleV label r j i - bitCoeff (label δ j) • voleU r i := by
    intro j
    rw [voleQ_eq, Pi.sub_apply, Pi.smul_apply]
  have hterm : ∀ j, (bitCoeff (label δ j) • voleU r i) • β j =
      voleU r i • (bitCoeff (label δ j) • β j) := by
    intro j
    rw [smul_assoc, smul_comm]
  simp only [key, tag, globalKey, combine, hrow, sub_smul, Finset.sum_sub_distrib, hterm,
    Finset.smul_sum]

/-- The verifier's keys do not depend on the string at the hidden leaf. -/
theorem key_congr (β : Fin κ → F) (label : Fin N → Fin κ → Bool) {r r' : Fin N → Fin ℓ → A}
    (δ : Fin N) (h : ∀ x, x ≠ δ → r x = r' x) (i : Fin ℓ) :
    key β label r δ i = key β label r' δ i := by
  -- Each row agrees by `voleQ_congr`.
  simp only [key, voleQ_congr label δ h]

end Assay.Vole
