/-
  Assay - machine-checked cryptographic reference specifications
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/hatter6822/Orbcrypt/blob/main/LICENSE
-/

module

public import Assay.Kat.Hex
public import Lean.Data.Json.Parser
public import Lean.Data.Json.FromToJson.Basic

/-!
# NIST ACVP test vectors

The NIST Automated Cryptographic Validation Protocol publishes, for each algorithm and mode,
a vector set in `gen-val/json-files/<name>/` of the ACVP-Server repository. Its
`internalProjection.json` holds the header (`algorithm`, `mode`, `revision`) and the test
groups; each group carries attributes shared by its tests (a parameter set, an interface, a
public key) and a list of tests, each with a `tcId` and the inputs and expected outputs as
fields. Byte strings are upper-case hexadecimal.

`Assay.Kat.Acvp.run` replays such vector sets against an executable model:

* A scheme describes each vector set it answers by an `Assay.Kat.Acvp.Check`: the directory,
  the expected header, the number of tests, the name of a test's parameter set, and a
  procedure that raises an error on a mismatch.
* `Assay.Kat.Acvp.Test` reads a field from the test and, when the test lacks it, from its
  group, so a check reads `parameterSet` or `publicKey` the same way at either level. A
  missing field or one of the wrong type raises an error naming the vector set, the group, the
  test and the field.
* `Assay.Kat.Acvp.Config.fromEnv` reads `ACVP_TESTS` (tests per group), `ACVP_FIRST` (the
  first test of each group) and `ACVP_SETS` (a comma-separated list of parameter-set names)
  from the environment, to bound or split a run.

The header and test count are checked on every run, so a vector set fetched at another
revision fails before any test runs.
-/

@[expose] public section

namespace Assay.Kat.Acvp

open Lean

/-- One test of a vector set, with the attributes of its group. -/
structure Test where
  /-- The vector set's directory name, such as `SLH-DSA-sigGen-FIPS205`. -/
  file : String
  /-- The group's `tgId`. -/
  tgId : Nat
  /-- The group object, whose fields hold for each of its tests. -/
  group : Json
  /-- The test object. -/
  test : Json

namespace Test

/-- The test's `tcId`, or `0` if it has none (the loader refuses such a test). -/
def tcId (t : Test) : Nat :=
  ((t.test.getObjValAs? Nat "tcId").toOption).getD 0

/-- Where a test is, for error messages. -/
def label (t : Test) : String :=
  s!"{t.file} tgId {t.tgId} tcId {t.tcId}"

/-- A field of the test, or of its group when the test does not have it. -/
def field? (t : Test) (key : String) : Option Json :=
  match t.test.getObjVal? key with
  | .ok v => some v
  | .error _ => (t.group.getObjVal? key).toOption

/-- Whether the test or its group has the field. -/
def has (t : Test) (key : String) : Bool :=
  (t.field? key).isSome

/-- A field of a given type, read from the test or its group. -/
def get (t : Test) (α : Type) [FromJson α] (key : String) : IO α := do
  let some v := t.field? key
    | throw (IO.userError s!"{t.label}: field {key} is missing")
  match fromJson? v with
  | .ok a => pure a
  | .error e => throw (IO.userError s!"{t.label}: field {key}: {e}")

/-- A string field. -/
def str (t : Test) (key : String) : IO String :=
  t.get String key

/-- A natural-number field. -/
def nat (t : Test) (key : String) : IO Nat :=
  t.get Nat key

/-- A Boolean field. -/
def bool (t : Test) (key : String) : IO Bool :=
  t.get Bool key

/-- A byte-string field, written in hexadecimal. -/
def bytes (t : Test) (key : String) : IO ByteArray := do
  match Hex.ofHex (← t.str key) with
  | .ok b => pure b
  | .error e => throw (IO.userError s!"{t.label}: field {key}: {e}")

end Test

/-- A vector set as loaded: its header and its tests, in file order. -/
structure VectorSet where
  /-- The directory name. -/
  file : String
  /-- The header's `algorithm`. -/
  algorithm : String
  /-- The header's `mode`. -/
  mode : String
  /-- The header's `revision`. -/
  revision : String
  /-- The tests of every group, in file order. -/
  tests : Array Test

/-- Fail with `msg` unless `ok`. -/
def check (ok : Bool) (msg : String) : IO Unit :=
  unless ok do throw (IO.userError msg)

/-- A string field of a JSON object, or an error naming `what`. -/
def strField (what : String) (j : Json) (key : String) : IO String :=
  match j.getObjValAs? String key with
  | .ok s => pure s
  | .error _ => throw (IO.userError s!"{what}: field {key} is missing or not a string")

/-- Parse a vector set's `internalProjection.json` (`text`), named `file`. -/
def VectorSet.parse (file : String) (text : String) : IO VectorSet := do
  let root ← match Json.parse text with
    | .ok j => pure j
    | .error e => throw (IO.userError s!"{file}: not JSON: {e}")
  let algorithm ← strField file root "algorithm"
  let mode ← strField file root "mode"
  let revision ← strField file root "revision"
  let groups ← match root.getObjValAs? (Array Json) "testGroups" with
    | .ok gs => pure gs
    | .error _ => throw (IO.userError s!"{file}: field testGroups is missing or not a list")
  let mut tests : Array Test := #[]
  for g in groups do
    let tgId ← match g.getObjValAs? Nat "tgId" with
      | .ok n => pure n
      | .error _ => throw (IO.userError s!"{file}: a group has no tgId")
    let ts ← match g.getObjValAs? (Array Json) "tests" with
      | .ok ts => pure ts
      | .error _ => throw (IO.userError s!"{file} tgId {tgId}: field tests is missing")
    let attrs := match g with
      | .obj kvs => Json.obj (kvs.erase "tests")
      | j => j
    for t in ts do
      check (t.getObjValAs? Nat "tcId").toBool s!"{file} tgId {tgId}: a test has no tcId"
      tests := tests.push { file, tgId, group := attrs, test := t }
  return { file, algorithm, mode, revision, tests }

/-- Load `dir/file/internalProjection.json`. -/
def VectorSet.load (dir : System.FilePath) (file : String) : IO VectorSet := do
  let path := dir / file / "internalProjection.json"
  check (← path.pathExists) s!"{file}: missing {path}"
  VectorSet.parse file (← IO.FS.readFile path)

/-- How a scheme answers one vector set. -/
structure Check where
  /-- The vector set's directory name. -/
  file : String
  /-- The expected header `algorithm`. -/
  algorithm : String
  /-- The expected header `mode`. -/
  mode : String
  /-- The expected header `revision`. -/
  revision : String
  /-- The number of tests in the vector set. -/
  expectedTests : Nat
  /-- The parameter set of a test, as `ACVP_SETS` names it. -/
  paramSet : Test → IO String
  /-- Check one test; raise an error on a mismatch. -/
  run : Test → IO Unit

/-- How much of each vector set to check. -/
structure Config where
  /-- The directory holding the vector-set directories. -/
  dir : System.FilePath
  /-- How many tests of each group are checked. -/
  testsPerGroup : Nat := 1000000
  /-- The first test of each group that is checked (counting from `0`). -/
  first : Nat := 0
  /-- The parameter sets to check, by name; all if empty. -/
  only : List String := []

/-- Read a count from the environment, with a default. -/
def envCount (var : String) (default : Nat) : IO Nat :=
  return ((← IO.getEnv var).bind String.toNat?).getD default

/-- The configuration from the environment, with `base` supplying the defaults. -/
def Config.fromEnv (base : Config) : IO Config := do
  let only := ((← IO.getEnv "ACVP_SETS").getD "").splitOn "," |>.filter (· ≠ "")
  return { base with
    testsPerGroup := ← envCount "ACVP_TESTS" base.testsPerGroup
    first := ← envCount "ACVP_FIRST" base.first
    only := if only.isEmpty then base.only else only }

/-- Check the header and size of a loaded vector set, then the selected tests; return the
number of tests checked per parameter set, in order of first appearance. -/
def checkVectorSet (cfg : Config) (c : Check) (vs : VectorSet) :
    IO (Array (String × Nat)) := do
  check (vs.algorithm == c.algorithm && vs.mode == c.mode && vs.revision == c.revision)
    s!"{c.file}: header is {vs.algorithm} {vs.mode} {vs.revision}, expected \
      {c.algorithm} {c.mode} {c.revision}"
  check (vs.tests.size == c.expectedTests)
    s!"{c.file}: {vs.tests.size} tests, expected {c.expectedTests}"
  let mut counts : Array (String × Nat) := #[]
  let mut group := 0
  let mut index := 0
  for t in vs.tests do
    if t.tgId != group then
      group := t.tgId
      index := 0
    let name ← c.paramSet t
    if cfg.first ≤ index && index < cfg.first + cfg.testsPerGroup &&
        (cfg.only.isEmpty || cfg.only.contains name) then
      c.run t
      counts := match counts.findIdx? (·.1 == name) with
        | some i => counts.modify i fun (n, k) => (n, k + 1)
        | none => counts.push (name, 1)
    index := index + 1
  return counts

/-- Check every vector set; any mismatch raises an error. A name in `ACVP_SETS` that no test
of the vector sets carries is refused before any test runs. -/
def run (cfg : Config) (checks : List Check) : IO Unit := do
  let mut loaded : Array (Check × VectorSet) := #[]
  let mut seen : Array String := #[]
  for c in checks do
    let vs ← VectorSet.load cfg.dir c.file
    for t in vs.tests do
      let name ← c.paramSet t
      unless seen.contains name do seen := seen.push name
    loaded := loaded.push (c, vs)
  for name in cfg.only do
    check (seen.contains name) s!"ACVP_SETS names an unknown parameter set: {name}"
  for (c, vs) in loaded do
    let start ← IO.monoMsNow
    let counts ← checkVectorSet cfg c vs
    let total := counts.foldl (· + ·.2) 0
    let detail := ", ".intercalate (counts.toList.map fun (n, k) => s!"{n} {k}")
    IO.println s!"{c.file}: {total} of {c.expectedTests} tests match ({detail}) \
      ({((← IO.monoMsNow) - start) / 1000} s)"
    (← IO.getStdout).flush

end Assay.Kat.Acvp
