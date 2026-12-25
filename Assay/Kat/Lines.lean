/-
  Assay - machine-checked cryptographic reference specifications
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/hatter6822/Orbcrypt/blob/main/LICENSE
-/

module

/-!
# Line-by-line differential tests of deterministic operations

Some references have no fixed API to talk to, only their own functions: a library whose
deterministic operations (modulus switching, key switching, a bootstrap with given keys) a model
recomputes. This module runs such comparisons. A driver, written against the reference, draws
its inputs from a counter stream, runs the operations and prints one line per output; the model
draws the same inputs from the same stream, renders the line it expects, and the runner compares
the two lists line by line.

* `mix`, `draw` — the stream: word `idx` of stream `tag` under `seed` is splitmix64's finalizer
  of `seed · φ + tag · c + idx` (`φ = 0x9e3779b97f4a7c15`, `c = 0xd1b54a32d192ed03`), so any
  input can be drawn on its own, in any order, on both sides. `differential/stream.h` is the same
  stream for C and C++ drivers.
* `runDriver` — runs a driver and returns its non-empty output lines; a nonzero exit (a crash,
  a report of AddressSanitizer or UBSan in a sanitizer build) is an error carrying its standard
  error.
* `compare` — the report of two lists of lines: how many, how many the model marks as rejected
  inputs (the driver prints a placeholder where the reference refuses an input), how many differ,
  and the first differing ones.
* `run` — the whole test: run the driver, compute the expected lines (which may read the
  driver's lines, for parameters the reference derives and the model only checks), compare,
  print the differences and a summary, and return the exit code.

It imports only Lean's core.
-/

@[expose] public section

namespace Assay.Kat.Lines

/-- splitmix64's finalizer. -/
def mix (z : UInt64) : UInt64 :=
  let z := (z ^^^ (z >>> 30)) * 0xbf58476d1ce4e5b9
  let z := (z ^^^ (z >>> 27)) * 0x94d049bb133111eb
  z ^^^ (z >>> 31)

/-- Word `idx` of stream `tag` under `seed`. -/
def draw (seed tag idx : UInt64) : UInt64 :=
  mix (seed * 0x9e3779b97f4a7c15 + tag * 0xd1b54a32d192ed03 + idx)

/-- Word `idx` of stream `tag` under `seed`, as a natural number. -/
def drawNat (seed tag idx : UInt64) : Nat := (draw seed tag idx).toNat

/-- A line on which the driver and the model differ: its index, the driver's line and the
model's (empty past the end of a list). -/
structure Mismatch where
  /-- The line's index, from `0`. -/
  index : Nat
  /-- The driver's line. -/
  got : String
  /-- The model's line. -/
  want : String
deriving Repr, BEq

/-- The outcome of a comparison. -/
structure Report where
  /-- The model's lines. -/
  lines : Nat
  /-- The model's lines marking a rejected input. -/
  rejected : Nat
  /-- Differing lines, plus one if the two lists differ in length. -/
  failures : Nat
  /-- The first differing lines. -/
  mismatches : Array Mismatch
deriving Repr

/-- Compares the driver's lines `got` with the model's `want`, keeping the first `keep`
differences; `rejected` tells the model's lines that mark a rejected input (by default those
ending in ` -`). -/
def compare (got want : Array String) (rejected : String → Bool := (·.endsWith " -"))
    (keep : Nat := 5) : Report := Id.run do
  let mut failures := if got.size = want.size then 0 else 1
  let mut mismatches : Array Mismatch := #[]
  for i in [0:max got.size want.size] do
    let g := got.getD i ""
    let w := want.getD i ""
    if g != w then
      failures := failures + 1
      if mismatches.size < keep then mismatches := mismatches.push ⟨i, g, w⟩
  return { lines := want.size, rejected := (want.filter rejected).size, failures, mismatches }

/-- The differences of a report, for printing: each line's index, the driver's line and the
model's, cut to `width` characters. -/
def Report.render (r : Report) (width : Nat := 200) : String :=
  "\n".intercalate (r.mismatches.toList.map fun m =>
    s!"line {m.index}\n  library: {m.got.take width}\n  model:   {m.want.take width}")

/-- Runs the driver `cmd args` and returns its non-empty output lines. A nonzero exit status is
an error with the driver's standard error. -/
def runDriver (cmd : String) (args : Array String := #[]) : IO (Array String) := do
  let out ← IO.Process.output { cmd, args }
  if out.exitCode != 0 then
    throw <| IO.userError s!"{cmd} exited with {out.exitCode}:\n{out.stderr}"
  return ((out.stdout.splitOn "\n").filter (· ≠ "")).toArray

/-- The value of the environment variable `name` as a natural number, or `default`. -/
def envNat (name : String) (default : Nat) : IO Nat :=
  return ((← IO.getEnv name).bind String.toNat?).getD default

/-- Runs the driver `cmd args`, computes the model's lines from the driver's (`model` may read
them for parameters the reference derives), compares them, prints the differences and
`summary` of the report, and returns `0` if the lists agree, `1` otherwise or if the driver
fails. -/
def run (cmd : String) (args : Array String) (model : Array String → Array String)
    (summary : Report → String) (rejected : String → Bool := (·.endsWith " -")) :
    IO UInt32 := do
  let got? ← try some <$> runDriver cmd args catch e => do
    IO.eprintln (toString e)
    pure none
  let some got := got? | return 1
  if got.isEmpty then
    IO.eprintln s!"{cmd} printed nothing"
    return 1
  let r := compare got (model got) rejected
  if !r.mismatches.isEmpty then IO.println r.render
  IO.println (summary r)
  return if r.failures = 0 then 0 else 1

end Assay.Kat.Lines
