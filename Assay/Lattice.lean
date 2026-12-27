/-
  Assay - machine-checked cryptographic reference specifications
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/hatter6822/Orbcrypt/blob/main/LICENSE
-/

module

public import Assay.Lattice.Automorphism
public import Assay.Lattice.Bfv
public import Assay.Lattice.Bgv
public import Assay.Lattice.BlindRotation
public import Assay.Lattice.Ckks
public import Assay.Lattice.CoeffBound
public import Assay.Lattice.Gadget
public import Assay.Lattice.Lwe
public import Assay.Lattice.Modulus
public import Assay.Lattice.Rgsw
public import Assay.Lattice.Rlwe
public import Assay.Lattice.Rns
public import Assay.Lattice.Switching

/-!
# Lattice-based encryption

Import file of the generic layer for LWE-based encryption, the noise theory that FHEW/TFHE,
BGV, BFV and CKKS share. It imports only Mathlib.

* `Assay.Lattice.Automorphism` — the maps `X ↦ X^g` (`g` odd) of the negacyclic ring:
  their action on powers of `X` and on coefficients (they keep coefficient bounds for `g` coprime
  to `n`), on ciphertexts (the phase moves to `aut g s`), and key switching back to the original
  secret with the phase and noise of the switched ciphertext; the map depends only on `g` modulo
  `2n`, and every odd residue modulo `2^(k+2)` is `±5^j`.
* `Assay.Lattice.Bfv` — BFV: scale-and-round decryption of `⌊Q m / t⌋ + e` to `m mod t`, and
  its RNS form after Halevi, Polyakov and Shoup, an integer sum plus the rounding of a
  fractional sum over the residues.
* `Assay.Lattice.Bgv` — BGV: decoding a phase coefficient `m + t e` to `m mod t`, the tensor
  product of two ciphertexts (its degree-2 phase is the product of the phases) and
  relinearization by a key switch from `s²`.
* `Assay.Lattice.BlindRotation` — integer powers of `X`, the ternary blind-rotation step and its
  phase `X^(x s)` times the accumulator's, chains of steps rotating by `X^(∑ x_k s_k)`, the
  constant coefficient of a rotated test polynomial, and gate correctness of the extracted sample
  under a noise threshold.
* `Assay.Lattice.Ckks` — CKKS: slots as evaluations at roots of `X^n + 1` (ring homomorphisms to
  `ℂ`), the encoding error (`n / 2` per slot before scaling) and the error a bounded phase error
  puts in a slot, and rescaling, whose rounded division moves each phase coefficient by at most
  `(1 + ∑ |sᵢ|) / 2`.
* `Assay.Lattice.CoeffBound` — centred coefficient bounds in the negacyclic ring: sums, scalar
  multiples, rotations (which keep them) and products (at most `n` times the bounds); bounds on
  the external product's, the ternary step's and the blind rotation's noise.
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
* `Assay.Lattice.Rns` — residue number systems: reconstruction from the residues modulo
  pairwise coprime moduli, fast basis extension with its overshoot `[x]_Q + u Q`, `u < k`, and
  rescaling by the last modulus, which gives the residues of `⌊x / q_k⌋`, and BGV's modulus
  reduction, which gives those of the exact quotient `(x + t δ) / q_k`.
* `Assay.Lattice.Switching` — modulus switching (the phase moves by at most half a step per
  rounded coordinate) and key switching with base-`B` digits (the phase loses the selected
  key errors).
-/
