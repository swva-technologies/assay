/-
  Assay - machine-checked cryptographic reference specifications
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/hatter6822/Orbcrypt/blob/main/LICENSE
-/

module
public import Assay.Vole.Correlation
public import Mathlib.Algebra.Module.BigOperators

/-!
# Linear maps of VOLE correlations

The VOLE consistency check of FAEST and SDitH hashes the prover's bits and tags with a
matrix `H` over the bits, drawn by Fiat–Shamir, and the verifier hashes its keys with the
same matrix. The check works because the correlation `Q i = V i - u i • Δ` is linear: the
hashed keys are the hashed tags minus the hashed bits times `Δ`. This file proves that, for
any matrix over `A`, and the same for any `A`-linear combination of the positions, which is
how the schemes open a linear function of the committed bits.

## Main definitions

* `Assay.Vole.hashBits`, `Assay.Vole.hashTags` — a matrix applied to bits and to tags.

## Main results

* `Assay.Vole.hashTags_key` — hashed keys are hashed tags minus hashed bits times `Δ`.
-/

@[expose] public section

namespace Assay.Vole

open Finset

variable {ℓ m : ℕ} {A F : Type*} [CommRing A] [CommRing F] [Algebra A F]

/-- The matrix `H` applied to the bits: row `r` is `∑ i, H r i * u i`. -/
def hashBits (H : Fin m → Fin ℓ → A) (u : Fin ℓ → A) (r : Fin m) : A :=
  ∑ i, H r i * u i

/-- The matrix `H` applied to tags or keys: row `r` is `∑ i, H r i • V i`. -/
def hashTags (H : Fin m → Fin ℓ → A) (V : Fin ℓ → F) (r : Fin m) : F :=
  ∑ i, H r i • V i

/-- A VOLE correlation survives a linear map: if `Q i = V i - u i • Δ` at every position,
then the hashed keys are the hashed tags minus the hashed bits times `Δ`. -/
theorem hashTags_key (H : Fin m → Fin ℓ → A) {u : Fin ℓ → A} {V Q : Fin ℓ → F} {Δ : F}
    (hQ : ∀ i, Q i = V i - u i • Δ) (r : Fin m) :
    hashTags H Q r = hashTags H V r - hashBits H u r • Δ := by
  -- Expand both sides position by position and collect the `Δ` terms.
  simp only [hashTags, hashBits, hQ, smul_sub, Finset.sum_sub_distrib, Finset.sum_smul,
    smul_smul]

/-- The VOLE of `Assay.Vole.Correlation`, hashed: the verifier's hashed keys are the prover's
hashed tags minus its hashed bits times the global key. -/
theorem hashTags_key_eq {N κ : ℕ} (H : Fin m → Fin ℓ → A) (β : Fin κ → F)
    (label : Fin N → Fin κ → Bool) (rs : Fin N → Fin ℓ → A) (δ : Fin N) (r : Fin m) :
    hashTags H (key β label rs δ) r =
      hashTags H (tag β label rs) r - hashBits H (voleU rs) r • globalKey β label δ :=
  hashTags_key H (key_eq β label rs δ) r

end Assay.Vole
