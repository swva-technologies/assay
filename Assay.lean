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
public import Assay.Kat
public import Assay.Vole

/-!
# Assay

Root import file. Assay is a framework for machine-checking cryptographic reference
specifications: executable models of schemes checked against their known-answer tests, with
theorems on the same definitions. The library has four parts so far:

* `Assay.Reductions` — finite group actions, canonical forms, and the isomorphism reductions
  (graph isomorphism to code equivalence and to tensor isomorphism), without VCVio.
* `Assay.Signatures` — group-action Σ-protocols and their Fiat–Shamir signatures on VCVio,
  with EUF-CMA bounds, and the GGM seed tree.
* `Assay.Kat` — the known-answer-test harness: `.rsp` parsing, the NIST generator, the
  scheme interface and the runner, without Mathlib.
* `Assay.Vole` — the generic VOLE-in-the-head layer: VOLE from seed-tree leaves, the VOLE
  correlation, linear hashing and the QuickSilver degree check, on Mathlib alone.

Schemes are modelled in separate `assay-<scheme>` repositories that pin this one.
-/
