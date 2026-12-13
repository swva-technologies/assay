#!/usr/bin/env bash
#
# Assay - machine-checked cryptographic reference specifications
# Copyright (C) 2026  Adam Hall
# This program comes with ABSOLUTELY NO WARRANTY.
# This is free software, and you are welcome to redistribute it
# under certain conditions. See: https://github.com/hatter6822/Orbcrypt/blob/main/LICENSE
#
# Axiom audit: every constant defined in a module under one of the given roots
# may depend only on `propext`, `Classical.choice` and `Quot.sound`. A `sorry`
# anywhere in a dependency chain shows up as `sorryAx`, and `native_decide` as
# a `._native` axiom, so both fail the audit.
#
# Usage (from the repository root, after `lake build`):
#   gates/axiom_audit.sh Root [Root ...]
set -euo pipefail

if [ "$#" -eq 0 ]; then
  echo "usage: axiom_audit.sh Root [Root ...]" >&2
  exit 2
fi
for root in "$@"; do
  if ! [[ "$root" =~ ^[A-Z][A-Za-z0-9_]*$ ]]; then
    echo "error: not a module root: $root" >&2
    exit 2
  fi
done

file="$(mktemp --suffix=.lean)"
trap 'rm -f "$file"' EXIT
{
  echo "import Lean"
  for root in "$@"; do echo "import $root"; done
  echo
  echo "open Lean Elab Command"
  echo
  echo "run_cmd do"
  echo "  let roots : List Name := [$(printf '`%s, ' "$@" | sed 's/, $//')]"
  cat <<'LEAN'
  let env ← getEnv
  let allowed : NameSet :=
    NameSet.empty |>.insert ``propext |>.insert ``Classical.choice |>.insert ``Quot.sound
  let modNames := env.allImportedModuleNames
  let ours : Array Name := env.constants.map₁.fold (init := #[]) fun acc c _ =>
    match env.getModuleIdxFor? c with
    | some idx =>
      let m := modNames[idx.toNat]!
      if roots.any (·.isPrefixOf m) then acc.push c else acc
    | none => acc
  let mut bad : Array (Name × Array Name) := #[]
  for c in ours do
    let axs ← collectAxioms c
    let unexpected := axs.filter (fun a => !allowed.contains a)
    unless unexpected.isEmpty do
      bad := bad.push (c, unexpected)
  if ours.isEmpty then
    logError m!"axiom audit: no constants found under {roots}; the import is broken"
  else if bad.isEmpty then
    logInfo m!"axiom audit: {ours.size} constants under {roots} checked; all depend only on propext, Classical.choice, Quot.sound"
  else
    for (c, axs) in bad do
      logError m!"axiom audit: {c} depends on {axs}"
LEAN
} > "$file"
lake env lean "$file"
