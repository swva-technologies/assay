/-
  Assay - machine-checked cryptographic reference specifications
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/hatter6822/Orbcrypt/blob/main/LICENSE
-/

module

public import Assay.Kat.Hex
public import Assay.Kat.Bytes
public import Assay.Kat.Rsp
public import Assay.Kat.Harness
public import Assay.Kat.Scheme
public import Assay.Kat.Runner
public import Assay.Kat.Acvp
public import Assay.Kat.Differential
public import Assay.Kat.Lines

/-!
# The known-answer-test harness

Checks an executable signature scheme against the `.rsp` files of the NIST
`PQCgenKAT_sign` harness: hexadecimal and `.rsp` parsing (`Assay.Kat.Hex`,
`Assay.Kat.Rsp`), lemmas for reading fields back out of byte encodings
(`Assay.Kat.Bytes`), the harness's AES-256 counter-mode generator and per-test
randomness (`Assay.Kat.Harness`), the interface a scheme implements
(`Assay.Kat.SignatureScheme`), and the runner that replays key generation,
signing, verification and rejection cases (`Assay.Kat.Runner`), and the
runner of NIST ACVP vector sets (`Assay.Kat.Acvp`), and the differential
runner that compares the scheme with its C reference on fresh and modified
inputs (`Assay.Kat.Differential`), and the line runner that compares
deterministic operations of a library with the model, line by line, on inputs
both draw from one counter stream (`Assay.Kat.Lines`). It imports no
Mathlib, so a scheme's test executable stays small; `lake build Assay.Kat`
builds it alone.
-/
