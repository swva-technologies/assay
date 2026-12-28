/-
  Assay - machine-checked cryptographic reference specifications
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/hatter6822/Orbcrypt/blob/main/LICENSE
-/

module

public import Assay.Kat.Rsp
public import Assay.Kat.Scheme

/-!
# The known-answer-test runner

`Assay.Kat.Runner.checkScheme` checks one parameter set of an executable model against the
reference's `.rsp` file:

* **Layout.** The file has the expected number of tests (100 for the NIST harness); test `i`
  has number `i`, a message of `33 (i + 1)` bytes, keys of the sizes the scheme declares, a
  signature of an allowed length, and a signed message that begins with the message.
* **The harness's draws.** The NIST generator seeded with `0, 1, …, 47` reproduces every seed
  and message (`Assay.Kat.Harness.draws`).
* **Key generation** reproduces the public and secret keys of the first `keygenTests` tests.
* **Signing** reproduces the signed messages of the first `signTests` tests.
* **Verification** accepts the signatures of the first `verifyTests` tests and refuses, on the
  first `rejectTests`, the scheme's own rejection cases and, unless the scheme turns them off,
  the generic ones (`Assay.SignatureScheme.genericRejectionCases`).

Any mismatch raises an error naming the parameter set, the test and the check, so the command
fails. `Assay.Kat.Runner.Config.fromEnv` reads the counts from the environment variables
`KAT_KEYGEN_TESTS`, `KAT_SIGN_TESTS`, `KAT_VERIFY_TESTS` and `KAT_REJECT_TESTS`;
`KAT_FIRST` starts those checks at a later test, to split a full run; and `KAT_FILES`, a
comma-separated list of parameter-set names, restricts the run.
-/

@[expose] public section

namespace Assay.Kat.Runner

/-- How much of each `.rsp` file to check. -/
structure Config where
  /-- The directory the `.rsp` files are fetched to. -/
  katDir : System.FilePath
  /-- The number of tests per file. -/
  expectedTests : Nat := 100
  /-- How many tests per file have their keys regenerated. -/
  keygenTests : Nat := 100
  /-- How many tests per file have their signatures regenerated. -/
  signTests : Nat := 100
  /-- How many tests per file have their signatures verified. -/
  verifyTests : Nat := 100
  /-- How many tests per file have the rejection cases run. -/
  rejectTests : Nat := 1
  /-- The first test of each file whose keys, signature, verification and rejection cases are
  checked (the layout and the harness's draws are checked for every test); a full run can be
  split by it. -/
  first : Nat := 0
  /-- The parameter sets to check, by name; all if empty. -/
  only : List String := []

/-- Read a count from the environment, with a default. -/
def envCount (var : String) (default : Nat) : IO Nat :=
  return ((← IO.getEnv var).bind String.toNat?).getD default

/-- The configuration from the environment, with `base` supplying the defaults. -/
def Config.fromEnv (base : Config) : IO Config := do
  let only := ((← IO.getEnv "KAT_FILES").getD "").splitOn "," |>.filter (· ≠ "")
  return { base with
    keygenTests := ← envCount "KAT_KEYGEN_TESTS" base.keygenTests
    signTests := ← envCount "KAT_SIGN_TESTS" base.signTests
    verifyTests := ← envCount "KAT_VERIFY_TESTS" base.verifyTests
    rejectTests := ← envCount "KAT_REJECT_TESTS" base.rejectTests
    first := ← envCount "KAT_FIRST" base.first
    only := if only.isEmpty then base.only else only }

/-- Whether the configuration selects a parameter set. -/
def Config.selects (cfg : Config) (name : String) : Bool :=
  cfg.only.isEmpty || cfg.only.contains name

/-- Fail with `msg` unless `ok`. -/
def check (ok : Bool) (msg : String) : IO Unit :=
  unless ok do throw (IO.userError msg)

/-- Check one parameter set against its `.rsp` file, with `expected` the harness's draws. -/
def checkScheme (cfg : Config) (expected : Array (ByteArray × ByteArray))
    (s : SignatureScheme) : IO Unit := do
  let start ← IO.monoMsNow
  let path := cfg.katDir / s.rspFile
  check (← path.pathExists) s!"{s.name}: missing {path}"
  let tests ← Rsp.readSignTests path
  check (tests.size = cfg.expectedTests)
    s!"{s.name}: expected {cfg.expectedTests} tests, found {tests.size}"
  for h : i in [0:tests.size] do
    let t := tests[i]
    let at_ := s!"{s.name}: test {i}"
    check (t.count = i) s!"{at_}: numbered {t.count}"
    check (t.mlen = Harness.messageLength i ∧ t.msg.size = t.mlen) s!"{at_}: message length"
    check (i < expected.size && (t.seed, t.msg) == expected[i]!)
      s!"{at_}: seed or message differs from the harness's draws"
    check (t.pk.size = s.publicKeyBytes)
      s!"{at_}: public key is {t.pk.size} bytes, not {s.publicKeyBytes}"
    check (t.sk.size = s.secretKeyBytes)
      s!"{at_}: secret key is {t.sk.size} bytes, not {s.secretKeyBytes}"
    check (t.smlen = t.sm.size ∧ t.mlen ≤ t.sm.size ∧
        s.signatureLength.admits (t.sm.size - t.mlen))
      s!"{at_}: signature is {t.sm.size - t.mlen} bytes, not {s.signatureLength}"
    check (s.signedLayout.message t.sm t.mlen == t.msg)
      s!"{at_}: signed message does not hold it ({repr s.signedLayout})"
    if cfg.first ≤ i && (i < cfg.keygenTests || i < cfg.signTests) then
      let some ((pk, sk), rng) := s.keygen (s.randomness.init t.seed)
        | throw (IO.userError s!"{at_}: key generation failed")
      if i < cfg.keygenTests then
        check (pk == t.pk) s!"{at_}: public key mismatch"
        check (sk == t.sk) s!"{at_}: secret key mismatch"
      if i < cfg.signTests then
        let some sig := s.sign t.sk t.msg rng
          | throw (IO.userError s!"{at_}: signing failed")
        check (s.signedLayout.join t.msg sig == t.sm) s!"{at_}: signed message mismatch"
    let sig := t.signature s.signedLayout
    if cfg.first ≤ i && i < cfg.verifyTests then
      check (s.verify t.pk t.msg sig) s!"{at_}: signature rejected"
    if cfg.first ≤ i && i < cfg.rejectTests then
      let generic := if s.genericRejection then
        SignatureScheme.genericRejectionCases t.pk t.msg sig else []
      for c in generic ++ s.rejectionCases t.pk t.msg sig do
        check (!s.verify c.pk c.msg c.sig) s!"{at_}: accepted {c.description}"
  let n := tests.size
  -- The number of tests checked among the first `k`, from `cfg.first` on.
  let ran (k : Nat) : Nat := min k n - min cfg.first (min k n)
  let from_ := if cfg.first = 0 then "" else s!" from test {cfg.first}"
  IO.println s!"{s.name}: layout, seeds and messages of {n} tests; keys of \
    {ran cfg.keygenTests} and signatures of {ran cfg.signTests} match{from_}; \
    {ran cfg.verifyTests} verified; rejection cases on {ran cfg.rejectTests} \
    ({((← IO.monoMsNow) - start) / 1000} s)"

/-- Check every selected parameter set; any mismatch raises an error. -/
def run (cfg : Config) (schemes : List SignatureScheme) : IO Unit := do
  let expected := Harness.draws cfg.expectedTests
  let selected := schemes.filter (cfg.selects ·.name)
  for name in cfg.only do
    check (schemes.any (·.name == name)) s!"KAT_FILES names an unknown parameter set: {name}"
  for s in selected do
    checkScheme cfg expected s

end Assay.Kat.Runner
