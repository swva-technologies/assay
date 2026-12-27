#!/usr/bin/env bash
#
# Assay - machine-checked cryptographic reference specifications
# Copyright (C) 2026  Adam Hall
# This program comes with ABSOLUTELY NO WARRANTY.
# This is free software, and you are welcome to redistribute it
# under certain conditions. See: https://github.com/hatter6822/Orbcrypt/blob/main/LICENSE
#
# The layering of the library, checked on direct imports (which makes it
# transitive, since each part may import only itself and the layers listed):
#
# * the reductions (Assay/GroupAction/, Assay/Hardness/, Assay/Reductions.lean)
#   import only Mathlib and each other, so they build without VCVio;
# * the known-answer-test harness (Assay/Kat/, Assay/Kat.lean) imports only
#   Lean's core, Lean's JSON parser (for ACVP vector sets), VCVio's pure
#   algorithms and itself, so a scheme's test executable does not link Mathlib;
# * the VOLE-in-the-head layer (Assay/Vole/, Assay/Vole.lean) imports only
#   Mathlib and itself, so it builds without VCVio;
# * the binary-field layer (Assay/BinaryField/, Assay/BinaryField.lean) imports
#   only Mathlib and itself, and its executable arithmetic
#   (Assay/BinaryField/Basic.lean) only Lean's core;
# * the lattice layer (Assay/Lattice/, Assay/Lattice.lean) imports only Mathlib
#   and itself;
# * the multivariate layer (Assay/Multivariate/, Assay/Multivariate.lean) imports
#   only Mathlib and itself;
# * the security-level check (Assay/SecurityLevel.lean) imports only Mathlib.
#
# Usage (from the repository root): scripts/check_layering.sh
set -euo pipefail

fail=0
check() {
  local what="$1" allowed="$2"
  shift 2
  local bad
  bad="$(grep -rnE '^(public )?(meta )?import ' "$@" | grep -vE "import ($allowed)" || true)"
  if [ -n "$bad" ]; then
    echo "ERROR: $what import something outside their layer:"
    printf '%s\n' "$bad"
    fail=1
  else
    echo "OK: $what"
  fi
}

check "the reductions" 'Mathlib(\.|$)|Assay\.(GroupAction|Hardness)\.' \
  Assay/GroupAction Assay/Hardness Assay/Reductions.lean
check "the known-answer-test harness" '(Init|Std)(\.|$)|Lean\.Data\.Json(\.|$)|VCVio\.Algorithms\.|Assay\.Kat\.' \
  Assay/Kat Assay/Kat.lean
check "the VOLE-in-the-head layer" 'Mathlib(\.|$)|Assay\.Vole\.' \
  Assay/Vole Assay/Vole.lean
check "the binary-field arithmetic" '(Init|Std)(\.|$)' Assay/BinaryField/Basic.lean
check "the binary-field layer" 'Mathlib(\.|$)|Assay\.BinaryField\.' \
  Assay/BinaryField Assay/BinaryField.lean
check "the lattice layer" 'Mathlib(\.|$)|Assay\.Lattice\.' \
  Assay/Lattice Assay/Lattice.lean
check "the multivariate layer" 'Mathlib(\.|$)|Assay\.Multivariate\.' \
  Assay/Multivariate Assay/Multivariate.lean
check "the security-level check" 'Mathlib(\.|$)' Assay/SecurityLevel.lean
exit "$fail"
