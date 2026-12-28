/-
  Assay - machine-checked cryptographic reference specifications
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/hatter6822/Orbcrypt/blob/main/LICENSE
-/

module

public import Assay.Multivariate.Quadratic
public import Assay.Multivariate.OilVinegar
public import Assay.Multivariate.Whipped

/-!
# Multivariate quadratic signatures

Import file of the oil-and-vinegar layer, shared by the models of UOV and MAYO. It imports
only Mathlib.

* `Assay.Multivariate.Quadratic` — quadratic systems `x ↦ (xᵀ Aₖ x)ₖ`, their polar form, oil
  spaces and the trapdoor (a preimage from one linear system), and upper-triangular forms.
* `Assay.Multivariate.OilVinegar` — UOV's compact keys: the oil space `{(O y, y)}`, the public
  system `[[P₁, P₂], [0, upper(Oᵀ P₁ O + Oᵀ P₂)]]` vanishing on it in characteristic two, and
  the signing identity.
-/
