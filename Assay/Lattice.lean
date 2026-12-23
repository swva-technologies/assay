/-
  Assay - machine-checked cryptographic reference specifications
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/hatter6822/Orbcrypt/blob/main/LICENSE
-/

module

public import Assay.Lattice.Lwe
public import Assay.Lattice.Modulus

/-!
# Lattice-based encryption

Import file of the generic layer for LWE-based encryption, the noise theory that FHEW/TFHE,
BGV, BFV and CKKS share. It imports only Mathlib.

* `Assay.Lattice.Lwe` — LWE ciphertexts, their phase under a secret (linear in the
  ciphertext), slot encoding with the truncated pitch `⌊q/p⌋`, rounding decryption and its
  noise threshold, and the phase of sums, scalar multiples and the NOT gate.
* `Assay.Lattice.Modulus` — NTT-friendly prime moduli as a search returns them
  (`IsLastPrime`), and digit counts of decompositions (`digitCount`).
-/
