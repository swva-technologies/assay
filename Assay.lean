/-
  Assay - machine-checked cryptographic reference specifications
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/hatter6822/Orbcrypt/blob/main/LICENSE
-/

module

public import Assay.Reductions
public import Assay.Signatures
public import Assay.Problems
public import Assay.Kat
public import Assay.Vole
public import Assay.BinaryField
public import Assay.Multivariate
public import Assay.Lattice
public import Assay.SecurityLevel

/-!
# Assay

Root import file. Assay is a framework for machine-checking cryptographic reference
specifications: executable models of schemes checked against their known-answer tests, with
theorems on the same definitions. The library has these parts so far:

* `Assay.Reductions` — finite group actions, canonical forms, and the isomorphism reductions
  (graph isomorphism to code equivalence and to tensor isomorphism), without VCVio.
* `Assay.Signatures` — group-action Σ-protocols and their Fiat–Shamir signatures on VCVio,
  with EUF-CMA bounds, and the GGM seed tree.
* `Assay.Problems` — the problem library: each scheme's hardness assumption as a search
  problem on its key distribution (monomial code equivalence, syndrome decoding and its regular
  variant), with reductions between them and random self-reducibility within an orbit.
* `Assay.Kat` — the known-answer-test harness: `.rsp` parsing, the NIST generator, the
  scheme interface and the runner, without Mathlib.
* `Assay.Vole` — the generic VOLE-in-the-head layer: VOLE from seed-tree leaves, the VOLE
  correlation, linear hashing and the QuickSilver degree check, on Mathlib alone.
* `Assay.BinaryField` — binary fields `F_2[x] / (modulus)`: executable arithmetic on natural
  numbers, proved to be `GaloisField 2 bits` for the moduli of AES, FAEST, SDitH and UOV.
* `Assay.Multivariate` — multivariate quadratic systems, oil spaces and the oil-and-vinegar
  trapdoor, with UOV's compact keys, on Mathlib alone.
* `Assay.Lattice` — LWE-based encryption: ciphertexts, their phase and noise, slot encoding
  and rounding decryption with its noise threshold, on Mathlib alone.
* `Assay.SecurityLevel` — the NIST categories and a bound written as a sum of terms
  `count / space`, with a kernel-decidable check that the whole bound is at most `2^-λ`.

Schemes are modelled in separate `assay-<scheme>` repositories that pin this one.
-/
