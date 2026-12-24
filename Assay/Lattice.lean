/-
  Assay - machine-checked cryptographic reference specifications
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/hatter6822/Orbcrypt/blob/main/LICENSE
-/

module

public import Assay.Lattice.Gadget
public import Assay.Lattice.Lwe
public import Assay.Lattice.Modulus
public import Assay.Lattice.Rgsw
public import Assay.Lattice.Rlwe
public import Assay.Lattice.Switching

/-!
# Lattice-based encryption

Import file of the generic layer for LWE-based encryption, the noise theory that FHEW/TFHE,
BGV, BFV and CKKS share. It imports only Mathlib.

* `Assay.Lattice.Gadget` — signed gadget decomposition by the excess-`H` construction:
  exact recomposition, and the approximate one without the lowest digit, whose error is that
  digit.
* `Assay.Lattice.Lwe` — LWE ciphertexts, their phase under a secret (linear in the
  ciphertext), slot encoding with the truncated pitch `⌊q/p⌋`, rounding decryption and its
  noise threshold, and the phase of sums, scalar multiples and the NOT gate.
* `Assay.Lattice.Modulus` — NTT-friendly prime moduli as a search returns them
  (`IsLastPrime`), and digit counts of decompositions (`digitCount`).
* `Assay.Lattice.Rgsw` — RGSW ciphertexts, the external product with its exact noise, CMUX, and
  coefficient-wise digits recomposing a ring element.
* `Assay.Lattice.Rlwe` — RLWE ciphertexts in `R[X]/(X^n + 1)` (definitionally VCVio's
  `NegacyclicQuotient`): coefficients and the negacyclic product rule, the phase, monomial
  rotation, and sample extraction to an LWE ciphertext.
* `Assay.Lattice.Switching` — modulus switching (the phase moves by at most half a step per
  rounded coordinate) and key switching with base-`B` digits (the phase loses the selected
  key errors).
-/
