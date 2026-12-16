/-
  Assay - machine-checked cryptographic reference specifications
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/hatter6822/Orbcrypt/blob/main/LICENSE
-/

module

public import Assay.BinaryField.Basic
public import Assay.BinaryField.Algebra
public import Assay.BinaryField.Moduli
public import Assay.BinaryField.Words
public import Assay.BinaryField.Horner
public import Assay.BinaryField.Bytes

/-!
# Binary fields

Import file of the binary-field layer: executable arithmetic in `F_2[x] / (modulus)` on natural
numbers (`Assay.BinaryField.Basic`, no Mathlib), its identification with polynomial arithmetic
and with `GaloisField 2 bits` (`Assay.BinaryField.Algebra`), and the fields in use with their
moduli proved irreducible (`Assay.BinaryField.Moduli`), lemmas about the words and arrays of
executable bit code (`Assay.BinaryField.Words`), Horner's rule in several lanes
(`Assay.BinaryField.Horner`), and what the little-endian byte encodings compute
(`Assay.BinaryField.Bytes`).
-/
