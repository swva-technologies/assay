/-
  Assay - machine-checked cryptographic reference specifications
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/hatter6822/Orbcrypt/blob/main/LICENSE
-/

import Assay

/-!
# Axiom audit

Walks every constant defined in a module under `Assay` and checks that the
axioms it depends on are among `propext`, `Classical.choice` and `Quot.sound`.
A `sorry` anywhere in a dependency chain shows up as `sorryAx` and fails the
audit. No hand-maintained list of declarations is involved, so new
declarations are covered automatically.

Run with `lake env lean scripts/AxiomAudit.lean`; the command exits non-zero
on failure because `logError` makes the file fail to elaborate.
-/

open Lean Elab Command

run_cmd do
  let env ← getEnv
  let allowed : NameSet :=
    NameSet.empty |>.insert ``propext |>.insert ``Classical.choice |>.insert ``Quot.sound
  let modNames := env.allImportedModuleNames
  let ours : Array Name := env.constants.map₁.fold (init := #[]) fun acc c _ =>
    match env.getModuleIdxFor? c with
    | some idx =>
      let m := modNames[idx.toNat]!
      if (`Assay).isPrefixOf m then acc.push c else acc
    | none => acc
  let mut bad : Array (Name × Array Name) := #[]
  for c in ours do
    let axs ← collectAxioms c
    let unexpected := axs.filter (fun a => !allowed.contains a)
    unless unexpected.isEmpty do
      bad := bad.push (c, unexpected)
  if ours.isEmpty then
    logError "axiom audit: no constants found under `Assay`; the import is broken"
  else if bad.isEmpty then
    logInfo m!"axiom audit: {ours.size} constants checked; all depend only on propext, Classical.choice, Quot.sound"
  else
    for (c, axs) in bad do
      logError m!"axiom audit: {c} depends on {axs}"
