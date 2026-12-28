/-
  Assay - machine-checked cryptographic reference specifications
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/hatter6822/Orbcrypt/blob/main/LICENSE
-/

import Assay.Kat

/-!
# Self-tests of the harness

Run with `lake exe assay_test` (CI does). Any failure raises an error.

* **The NIST generator's draws** against the first seed and message that every NIST
  post-quantum `.rsp` file shares (`count = 0`).
* **Hexadecimal parsing** of both cases, and refusal of odd lengths and non-digits.
* **The runner on a toy scheme.** The test writes a three-test `.rsp` file for a toy scheme
  with `Assay.Kat.Rsp.render`, reads it back, and runs `Assay.Kat.Runner.checkScheme` on it. It then
  checks that the runner reports each kind of fault: wrong keys, a wrong signature, a verifier
  that accepts everything, a seed that is not the harness's, and a wrong declared size; and
  that the same tests with signed messages laid out signature first pass for the toy declared
  that way (`signedLayout`), and are refused for the toy declared message first.
* **The ACVP runner on a toy vector set.** The test writes a two-group vector set, checks the
  per-group selection (`testsPerGroup`, `first`, `only`) and the reading of a group's field
  through its tests, and checks that the runner reports a wrong expected value, a wrong test
  count, another algorithm's header, a file that is not JSON, an unknown parameter set, and a
  missing, mistyped or non-hexadecimal field.
* **The differential runner.** The toy model, with the stream of `differential/toy/toy.c`,
  agrees with itself (also declared signature first) and with that C version through
  `differential/nist_sign_driver.c`,
  compiled with AddressSanitizer and UBSan; the runner reports a wrong key, a wrong signature,
  a model or a reference that accepts everything, a reference in the other signed-message
  layout, a reference that crashes, one that reads a
  byte past the signed message, one that leaks (reported by LeakSanitizer at exit), and an
  unknown parameter set. A rejection case that moves a byte between the message and the
  signature, leaving the signed message unchanged, is refused by both.
* **The line runner.** The stream agrees with `differential/stream.h` at two points; the
  comparison counts rejected inputs, differing lines and a length difference; a C driver on
  the header (`differential/lines_example.c`, built with AddressSanitizer and UBSan) agrees with
  its Lean model, and the runner reports a wrong line and a driver that reads out of bounds.
-/

namespace KatSelfTest

open Assay.Kat

/-- Fail with `msg` unless `ok`. -/
def check (ok : Bool) (msg : String) : IO Unit :=
  unless ok do throw (IO.userError msg)

/-- The bytes of a hexadecimal literal of the tests. -/
def hex (s : String) : ByteArray :=
  match Hex.ofHex s with
  | .ok b => b
  | .error _ => ByteArray.empty

/-- Test 0 of every NIST `.rsp` file: its seed and its 33-byte message. -/
def harnessDraws : IO Unit := do
  let d := Harness.draws 2
  check (d[0]!.1 == hex "061550234D158C5EC95595FE04EF7A25767F2E24CC2BC479D09D86DC9ABCFDE7056A8C266F9EF97ED08541DBD2E1FFA1")
    "harness: seed of test 0"
  check (d[0]!.2 == hex "D81C4D8D734FCBFBEADE3D3F8A039FAA2A2C9957E835AD55B22E75BF57BB556AC8")
    "harness: message of test 0"
  check (d[1]!.2.size = 66) "harness: message length of test 1"
  IO.println "harness: the draws of test 0 match the NIST files"

/-- Hexadecimal parsing. -/
def hexParsing : IO Unit := do
  check (match Hex.ofHex "00aBcD7f" with
    | .ok b => b == ⟨#[0x00, 0xab, 0xcd, 0x7f]⟩ | .error _ => false) "hex: mixed case"
  check (Hex.toHex ⟨#[0x00, 0xab, 0xcd, 0x7f]⟩ == "00ABCD7F") "hex: upper-case output"
  check (match Hex.ofHex "abc" with | .error _ => true | .ok _ => false) "hex: odd length"
  check (match Hex.ofHex "0g" with | .error _ => true | .ok _ => false) "hex: non-digit"
  IO.println "hex: parsing and printing"

/-- The toy scheme's message digest: the byte sum plus the length, modulo 256. -/
def digest (msg : ByteArray) : UInt8 :=
  msg.foldl (· + ·) msg.size.toUInt8

/-- The toy scheme's tag over a nonce `r`: `r_j ⊕ sk_j ⊕ digest msg` for `j < 8`. -/
def tag (sk r msg : ByteArray) : ByteArray :=
  ⟨(Array.range 8).map fun j => r.get! j ^^^ sk.get! j ^^^ digest msg⟩

/-- The byte reversal of a byte string. -/
def reverse (b : ByteArray) : ByteArray :=
  ⟨b.data.reverse⟩

/-- A toy scheme, insecure by design, that exercises the runner: an 8-byte secret key drawn
from the stream, its reversal as public key, and as signature an 8-byte nonce drawn after it
followed by `tag`. -/
def toy : SignatureScheme where
  name := "TOY"
  rspFile := "toy/PQCsignKAT_8.rsp"
  publicKeyBytes := 8
  secretKeyBytes := 8
  signatureLength := .fixed 16
  keygen rng :=
    let (sk, rng) := Harness.nist.draw rng 8
    some ((reverse sk, sk), rng)
  sign sk msg rng :=
    let (r, _) := Harness.nist.draw rng 8
    some (r ++ tag sk r msg)
  verify pk msg sig :=
    sig.size == 16 && pk.size == 8 &&
      sig.extract 8 16 == tag (reverse pk) (sig.extract 0 8) msg

/-- The toy scheme's tests, from the harness's draws. -/
def toyTests (n : Nat) : Array Rsp.SignTest := Id.run do
  let mut out := #[]
  for i in [0:n] do
    let (seed, msg) := (Harness.draws n)[i]!
    let some ((pk, sk), rng) := toy.keygen (toy.randomness.init seed) | return out
    let some sig := toy.sign sk msg rng | return out
    let t : Rsp.SignTest :=
      ⟨i, seed, msg.size, msg, pk, sk, msg.size + sig.size, msg ++ sig⟩
    out := out.push t
  return out

/-- Write `tests` as the toy's `.rsp` file under `dir`. -/
def writeToy (dir : System.FilePath) (tests : Array Rsp.SignTest) : IO Unit := do
  IO.FS.createDirAll (dir / "toy")
  IO.FS.writeFile (dir / toy.rspFile) (Rsp.render "TOY" tests)

/-- Expect `act` to fail with an error that mentions `fragment`. -/
def expectFailure (what fragment : String) (act : IO Unit) : IO Unit := do
  let failed ← try act; pure none catch e => pure (some (toString e))
  match failed with
  | none => throw (IO.userError s!"runner: {what} was not reported")
  | some e => check ((e.splitOn fragment).length > 1) s!"runner: {what} reported as: {e}"

/-- The runner on the toy scheme, and on each kind of fault. -/
def runner : IO Unit := do
  let dir : System.FilePath := ".lake/assay-test"
  let tests := toyTests 3
  let cfg : Runner.Config := { katDir := dir, expectedTests := 3, rejectTests := 3 }
  writeToy dir tests
  check ((← Rsp.readSignTests (dir / toy.rspFile)).map Rsp.SignTest.lines ==
    tests.map Rsp.SignTest.lines) "rsp: rendering does not read back"
  Runner.checkScheme cfg (Harness.draws 3) toy
  expectFailure "a wrong public key" "public key mismatch" <|
    Runner.checkScheme cfg (Harness.draws 3)
      { toy with keygen := fun rng => (toy.keygen rng).map fun ((pk, sk), r) =>
          ((SignatureScheme.flipBit pk 3, sk), r) }
  expectFailure "a wrong signature" "signed message mismatch" <|
    Runner.checkScheme cfg (Harness.draws 3)
      { toy with sign := fun sk msg rng => (toy.sign sk msg rng).map (·.push 0) }
  expectFailure "a verifier that accepts everything" "accepted" <|
    Runner.checkScheme cfg (Harness.draws 3) { toy with verify := fun _ _ _ => true }
  expectFailure "a wrong declared size" "signature is 16 bytes" <|
    Runner.checkScheme cfg (Harness.draws 3) { toy with signatureLength := .fixed 17 }
  Runner.checkScheme cfg (Harness.draws 3) { toy with signatureLength := .atMost 16 }
  expectFailure "a signature over the maximum" "not at most 15 bytes" <|
    Runner.checkScheme cfg (Harness.draws 3) { toy with signatureLength := .atMost 15 }
  -- A wrong key in test 0 is reported from test 0 on, and skipped from test 1 on.
  writeToy dir (tests.modify 0 fun t => { t with pk := SignatureScheme.flipBit t.pk 0 })
  expectFailure "a wrong key in the first test" "test 0: public key mismatch" <|
    Runner.checkScheme cfg (Harness.draws 3) toy
  Runner.checkScheme { cfg with first := 1 } (Harness.draws 3) toy
  writeToy dir (tests.modify 1 fun t => { t with seed := SignatureScheme.flipBit t.seed 0 })
  expectFailure "a seed that is not the harness's" "differs from the harness's draws" <|
    Runner.checkScheme cfg (Harness.draws 3) toy
  -- The same tests with each signed message laid out signature first: the toy declared that
  -- way passes, and the toy declared message first is refused.
  let sigFirst := tests.map fun t =>
    { t with sm := Rsp.SignedLayout.signatureFirst.join t.msg t.signature }
  writeToy dir sigFirst
  Runner.checkScheme cfg (Harness.draws 3) { toy with signedLayout := .signatureFirst }
  expectFailure "a signed message in the other layout" "signed message does not hold it" <|
    Runner.checkScheme cfg (Harness.draws 3) toy
  IO.println "runner: the toy scheme passes, and each fault is reported"

/-- A two-group ACVP vector set of a toy algorithm whose "digest" is the byte sum of the
message: group 1 carries its parameter set, group 2 its parameter set and a `key` field that
its tests inherit. -/
def toyVectorSet (algorithm : String := "TOY") (digest1 : String := "03") : String :=
  "{\"vsId\": 0, \"algorithm\": \"" ++ algorithm ++ "\", \"mode\": \"digest\", " ++
  "\"revision\": \"1.0\", \"testGroups\": [" ++
  "{\"tgId\": 1, \"parameterSet\": \"A\", \"tests\": [" ++
  "{\"tcId\": 1, \"message\": \"0102\", \"digest\": \"" ++ digest1 ++ "\"}, " ++
  "{\"tcId\": 2, \"message\": \"\", \"digest\": \"00\"}]}, " ++
  "{\"tgId\": 2, \"parameterSet\": \"B\", \"key\": \"05\", \"tests\": [" ++
  "{\"tcId\": 3, \"message\": \"0A\", \"digest\": \"0F\"}]}]}"

/-- The toy check: the byte sum of `message`, plus `key` when the group has one. -/
def toyCheck (expectedTests : Nat := 3) : Acvp.Check where
  file := "TOY-digest-1.0"
  algorithm := "TOY"
  mode := "digest"
  revision := "1.0"
  expectedTests := expectedTests
  paramSet t := t.str "parameterSet"
  run t := do
    let key ← if t.has "key" then t.bytes "key" else pure (ByteArray.mk #[0])
    let sum := (← t.bytes "message").foldl (· + ·) key[0]!
    check (ByteArray.mk #[sum] == (← t.bytes "digest")) s!"{t.label}: digest mismatch"

/-- Write the toy vector set under `dir`. -/
def writeVectorSet (dir : System.FilePath) (text : String) : IO Unit := do
  IO.FS.createDirAll (dir / "TOY-digest-1.0")
  IO.FS.writeFile (dir / "TOY-digest-1.0" / "internalProjection.json") text

/-- The ACVP runner on a toy vector set, and each fault it reports. -/
def acvp : IO Unit := do
  let dir : System.FilePath := ".lake" / "kat_selftest_acvp"
  let cfg : Acvp.Config := { dir }
  writeVectorSet dir (toyVectorSet)
  let vs ← Acvp.VectorSet.load dir "TOY-digest-1.0"
  check (vs.tests.size == 3 && vs.tests.map (·.tcId) == #[1, 2, 3])
    "acvp: the toy vector set loads with its three tests in order"
  let counts ← Acvp.checkVectorSet cfg (toyCheck) vs
  check (counts == #[("A", 2), ("B", 1)]) s!"acvp: counts {counts}"
  let counts ← Acvp.checkVectorSet { cfg with testsPerGroup := 1 } (toyCheck) vs
  check (counts == #[("A", 1), ("B", 1)]) s!"acvp: one test per group gives {counts}"
  let counts ← Acvp.checkVectorSet { cfg with first := 1 } (toyCheck) vs
  check (counts == #[("A", 1)]) s!"acvp: from the second test of each group gives {counts}"
  let counts ← Acvp.checkVectorSet { cfg with only := ["B"] } (toyCheck) vs
  check (counts == #[("B", 1)]) s!"acvp: selecting B gives {counts}"
  Acvp.run cfg [toyCheck]
  expectFailure "an unknown parameter set" "ACVP_SETS names an unknown parameter set: C" <|
    Acvp.run { cfg with only := ["C"] } [toyCheck]
  expectFailure "a wrong test count" "3 tests, expected 4" <|
    Acvp.run cfg [toyCheck 4]
  writeVectorSet dir (toyVectorSet (digest1 := "04"))
  expectFailure "a wrong expected value" "TOY-digest-1.0 tgId 1 tcId 1: digest mismatch" <|
    Acvp.run cfg [toyCheck]
  Acvp.run { cfg with first := 1 } [toyCheck]
  writeVectorSet dir (toyVectorSet (algorithm := "OTHER"))
  expectFailure "a header of another algorithm" "header is OTHER digest 1.0" <|
    Acvp.run cfg [toyCheck]
  writeVectorSet dir "{\"algorithm\": \"TOY\""
  expectFailure "a file that is not JSON" "TOY-digest-1.0: not JSON" <|
    Acvp.run cfg [toyCheck]
  let t : Acvp.Test :=
    { file := "F", tgId := 7, group := Lean.Json.mkObj [("n", (1 : Nat))]
      test := Lean.Json.mkObj [("tcId", (9 : Nat)), ("s", "ZZ")] }
  check ((← t.nat "n") == 1) "acvp: a group field is read through the test"
  expectFailure "a missing field" "F tgId 7 tcId 9: field m is missing" (discard <| t.str "m")
  expectFailure "a field of the wrong type" "F tgId 7 tcId 9: field n" (discard <| t.str "n")
  expectFailure "a field that is not hexadecimal" "F tgId 7 tcId 9: field s" (discard <| t.bytes "s")
  IO.println "acvp: the toy vector set passes, and each fault is reported"

/-- The toy scheme with the stream of `differential/toy/toy.c`: the seed handed out in
order. -/
def toyStream : SignatureScheme :=
  let r := Harness.RandomBytes.ofExpansion id
  { toy with
    name := "TOY-STREAM"
    randomness := r
    keygen := fun rng =>
      let (sk, rng) := r.draw rng 8
      some ((reverse sk, sk), rng)
    sign := fun sk msg rng =>
      let (nonce, _) := r.draw rng 8
      some (nonce ++ tag sk nonce msg) }

/-- The differential runner: the toy model against itself and against its C version through
the driver, and each kind of fault. -/
def differential : IO Unit := do
  let cfg : Differential.Config := { cases := 6, tamper := 8, maxMessageBytes := 300 }
  let self := Differential.Reference.ofScheme toyStream
  let counts ← Differential.checkScheme cfg toyStream self
  -- Modifications that leave an input unchanged are dropped, so at most 1 + 8 + 6 per case;
  -- the toy has no other encodings of a valid signature.
  check (counts.cases == 6 && 6 * 9 ≤ counts.verdicts && counts.verdicts ≤ 6 * (1 + 8 + 6) &&
      counts.malleable.isEmpty)
    s!"differential: counts {repr counts}"
  -- The toy declared signature first, against itself: the same verdicts.
  let sigFirst : SignatureScheme := { toyStream with signedLayout := .signatureFirst }
  let countsSigFirst ← Differential.checkScheme cfg sigFirst
    (Differential.Reference.ofScheme sigFirst)
  check (countsSigFirst.verdicts == counts.verdicts && countsSigFirst.malleable.isEmpty)
    s!"differential: signature-first counts {repr countsSigFirst}"
  expectFailure "a reference in the other layout" "signed message mismatch" <|
    discard <| Differential.checkScheme cfg sigFirst self
  expectFailure "a wrong public key" "case 0: public key mismatch" <|
    discard <| Differential.checkScheme cfg
      { toyStream with keygen := fun rng => (toyStream.keygen rng).map fun ((pk, sk), r) =>
          ((SignatureScheme.flipBit pk 3, sk), r) } self
  expectFailure "a wrong signature" "signed message mismatch" <|
    discard <| Differential.checkScheme cfg
      { toyStream with sign := fun sk msg rng => (toyStream.sign sk msg rng).map (·.push 0) }
      self
  expectFailure "a verifier that accepts everything" "the model accepts and the reference rejects" <|
    discard <| Differential.checkScheme cfg { toyStream with verify := fun _ _ _ => true } self
  expectFailure "a reference that accepts everything" "the reference accepts and the model rejects" <|
    discard <| Differential.checkScheme cfg toyStream
      { self with openSigned := fun _ sm => pure (some (sm.extract 0 (sm.size - 16))) }
  -- A rejection case that moves the signature's first byte into the message: the signed
  -- message is unchanged and the reference opens it, but to the original message, so both
  -- refuse the detached pair.
  let shifted : SignatureScheme := { toyStream with
    rejectionCases := fun pk msg sig =>
      [⟨"the signature's first byte moved into the message", pk, msg.push (sig.get! 0),
        sig.extract 1 sig.size⟩] }
  discard <| Differential.checkScheme cfg shifted self
  -- The C version of the toy, through the driver, built with the sanitizers, and with each
  -- of its faults.
  let dir : System.FilePath := ".lake" / "differential"
  IO.FS.createDirAll dir
  let build (name : String) (defs : Array String) : IO String := do
    let driver := (dir / name).toString
    let cc ← IO.Process.output { cmd := "cc", args := #["-O1", "-g", "-Wall", "-Wextra",
      "-Werror", "-fsanitize=address,undefined", "-fno-sanitize-recover=all",
      "-Idifferential/toy"] ++ defs ++ #["-o", driver, "differential/nist_sign_driver.c",
      "differential/toy/toy.c"] }
    check (cc.exitCode == 0) s!"differential: {name} does not compile:\n{cc.stderr}"
    return driver
  let driver ← build "toy_driver" #[]
  Differential.run { cfg with cases := 20, maxMessageBytes := 5000 }
    [(shifted, Differential.Reference.ofProcess "TOY-STREAM" driver)]
  let leaky ← build "toy_driver_leak" #["-DASSAY_TOY_LEAK"]
  expectFailure "a leak reported at exit" "after its last answer" <|
    Differential.run cfg [(toyStream, Differential.Reference.ofProcess "TOY-LEAK" leaky)]
  let overread ← build "toy_driver_overread" #["-DASSAY_TOY_OVERREAD"]
  expectFailure "a read one byte past the signed message" "the reference exited with status" <|
    Differential.run cfg
      [(toyStream, Differential.Reference.ofProcess "TOY-OVERREAD" overread)]
  expectFailure "a reference that crashes" "the reference exited with status 3" <|
    Differential.run cfg
      [(toyStream, Differential.Reference.ofProcess "TOY-CRASH" "sh" #["-c", "read l; exit 3"])]
  expectFailure "an unknown parameter set" "DIFF_FILES names an unknown parameter set: X" <|
    Differential.run { cfg with only := ["X"] } []
  IO.println "differential: the toy model agrees with its C version, and each fault is reported"

/-- The model of `differential/lines_example.c`: line `i` is `i x x²` modulo `1000003` for
`x = draw(seed, 7, i) mod 1000003`, or `i -` for an even `x`. -/
def exampleLines (count seed : Nat) : Array String :=
  (Array.range count).map fun i =>
    let x := Lines.drawNat seed.toUInt64 7 i.toUInt64 % 1000003
    if x % 2 = 0 then s!"{i} -" else s!"{i} {x} {x * x % 1000003}"

/-- The line runner: the stream against `differential/stream.h`, the comparison, and a C
driver built on the header with AddressSanitizer and UBSan, with each of its faults. -/
def lines : IO Unit := do
  -- The stream at two points, as `differential/stream.h` computes it.
  check (Lines.draw 1 2 3 == 17066230161461156958 &&
      Lines.draw 0xffffffffffffffff 30 12345 == 17554137701780754120)
    "lines: the stream differs from differential/stream.h"
  -- The comparison.
  let r := Lines.compare #["a", "b -", "c"] #["a", "b -", "c"]
  check (r.lines == 3 && r.rejected == 1 && r.failures == 0 && r.mismatches.isEmpty)
    s!"lines: equal lists reported as {repr r}"
  let r := Lines.compare #["a", "x", "c", "y"] #["a", "b", "c"] (keep := 1)
  check (r.failures == 3 && r.mismatches == #[⟨1, "x", "b"⟩])
    s!"lines: a differing line and an extra one reported as {repr r}"
  -- The example driver, built with the sanitizers, and its faults.
  let dir : System.FilePath := ".lake" / "differential"
  IO.FS.createDirAll dir
  let build (name : String) (defs : Array String) : IO String := do
    let driver := (dir / name).toString
    let cc ← IO.Process.output { cmd := "cc", args := #["-O1", "-g", "-Wall", "-Wextra",
      "-Werror", "-fsanitize=address,undefined", "-fno-sanitize-recover=all",
      "-Idifferential"] ++ defs ++ #["-o", driver, "differential/lines_example.c"] }
    check (cc.exitCode == 0) s!"lines: {name} does not compile:\n{cc.stderr}"
    return driver
  let good ← build "lines_example" #[]
  let r := Lines.compare (← Lines.runDriver good #["40", "9"]) (exampleLines 40 9)
  check (r.lines == 40 && r.failures == 0 && 0 < r.rejected && r.rejected < 40)
    s!"lines: the example driver reported as {repr r}"
  let code ← Lines.run good #["40", "9"] (fun _ => exampleLines 40 9)
    (fun r => s!"{r.lines} lines, {r.failures} differences")
  check (code == 0) "lines: run fails on the example driver"
  let wrong ← build "lines_example_wrong" #["-DEXAMPLE_FAULT=1"]
  let r := Lines.compare (← Lines.runDriver wrong #["40", "9"]) (exampleLines 40 9)
  -- Line 3 differs unless its input is rejected (an even `x`).
  let line3 := (exampleLines 40 9)[3]!
  check (if line3.endsWith " -" then r.failures == 0 else r.failures == 1 &&
      r.mismatches.map (·.index) == #[3]) s!"lines: a wrong line reported as {repr r}"
  let crash ← build "lines_example_crash" #["-DEXAMPLE_FAULT=2"]
  expectFailure "a driver that reads out of bounds" "exited with" <|
    discard <| Lines.runDriver crash #["40", "9"]
  let code ← Lines.run crash #["40", "9"] (fun _ => exampleLines 40 9) (fun _ => "")
  check (code == 1) "lines: run passes a crashing driver"
  IO.println "lines: the example driver agrees with its model, and each fault is reported"

end KatSelfTest

/-- Run every self-test; any failure raises an error. -/
def main : IO Unit := do
  KatSelfTest.harnessDraws
  KatSelfTest.hexParsing
  KatSelfTest.runner
  KatSelfTest.acvp
  KatSelfTest.differential
  KatSelfTest.lines
