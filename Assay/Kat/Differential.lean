/-
  Assay - machine-checked cryptographic reference specifications
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/hatter6822/Orbcrypt/blob/main/LICENSE
-/

module

public import Assay.Kat.Hex
public import Assay.Kat.Scheme

/-!
# Differential testing against a reference implementation

The known-answer tests fix a model's outputs on the 100 inputs of each `.rsp` file. This
module compares an executable model (`Assay.Kat.SignatureScheme`) with the reference
implementation itself on as many fresh inputs as wanted, the reference running beside it as a
separate process:

* **Key generation and signing.** For each case, a fresh 48-byte seed and a message whose
  length is 0, short or up to `maxMessageBytes`, drawn from the NIST generator seeded with
  `DIFF_SEED` and the parameter set's name (so a run is reproducible). The model and the
  reference must agree on the keys and on the signed message, byte for byte, or both fail.
* **Verification.** On the honest signature and on `tamper` modified inputs per case (a bit
  of the signature, the message or the public key flipped, a byte of the signature replaced,
  the signature truncated, extended or replaced by random bytes or by the last case's), and
  on the scheme's own and the generic rejection cases, the model's verification and the
  reference's `crypto_sign_open` on the message and the signature, joined in the scheme's
  `signedLayout`, must give the same
  verdict, where the reference accepts when `crypto_sign_open` succeeds and returns that
  message. Modified inputs that
  both accept are listed: they are other encodings of a valid signature.

The reference is a `Reference`: two `IO` actions in the shape of the NIST API.
`Reference.ofProcess` runs `differential/nist_sign_driver.c`, compiled with the reference's
sources, and talks to it in lines of hexadecimal. A crash of the reference, for instance a
report of AddressSanitizer in a sanitizer build, ends the driver, and the runner reports the
request it died on; so does an exit with a nonzero status after the last answer, as when
LeakSanitizer reports a leak. Any disagreement raises an error naming the parameter set, the case and
the input, and writes the reference's request to `.lake/differential/` to replay it.
`Config.fromEnv` reads `DIFF_CASES`, `DIFF_TAMPER`, `DIFF_SEED`, `DIFF_MAX_MLEN` and
`DIFF_FILES` (a comma-separated list of parameter-set names).
-/

@[expose] public section

namespace Assay.Kat.Differential

open VCVio.Algorithms

/-- A reference implementation's NIST signature API, as the differential runner sees it. -/
structure Reference where
  /-- Seed `randombytes` with a 48-byte seed, then `crypto_sign_keypair` and `crypto_sign`:
  the public key, the secret key and the signed message, or `none` if either fails. -/
  keypairSign : (seed msg : ByteArray) → IO (Option (ByteArray × ByteArray × ByteArray))
  /-- `crypto_sign_open` of a signed message under a public key: the message if accepted. -/
  openSigned : (pk sm : ByteArray) → IO (Option ByteArray)
  /-- Stop the reference; fails if it does not exit cleanly. -/
  close : IO Unit := pure ()

/-- Bytes in the driver's hexadecimal, `-` for the empty string. -/
def wireHex (b : ByteArray) : String :=
  if b.isEmpty then "-" else Hex.toHex b

/-- Read a field of the driver's answer. -/
def fieldOfWire (s : String) : Except String ByteArray :=
  if s == "-" then .ok ByteArray.empty else Hex.ofHex s

/-- The last request sent to a reference process, recorded for the error report. -/
def lastRequestFile (name : String) : System.FilePath :=
  ".lake" / "differential" / s!"{name}.request"

/-- A reference served by `differential/nist_sign_driver.c`, compiled with the reference's
sources, run as `cmd args`. Each request is recorded in `lastRequestFile name` first, so the
one a crash happened on can be replayed with `driver < file`. -/
def Reference.ofProcess (name : String) (cmd : String) (args : Array String := #[]) :
    IO Reference := do
  let child ← IO.Process.spawn
    { cmd, args, stdin := .piped, stdout := .piped, stderr := .inherit }
  IO.FS.createDirAll (lastRequestFile name).parent.get!
  -- The exit status, once waited for: a process can be waited for only once.
  let status ← IO.mkRef (none : Option UInt32)
  let wait : IO UInt32 := do
    if let some code ← status.get then return code
    let code ← child.wait
    status.set (some code)
    return code
  let exited : IO (List String) := do
    let code ← wait
    throw (IO.userError s!"{name}: the reference exited with status {code} (a crash, or a \
      sanitizer report above); its request is in {lastRequestFile name}")
  let request (line : String) : IO (List String) := do
    IO.FS.writeFile (lastRequestFile name) (line ++ "\n")
    -- A write to a reference that has exited fails with a broken pipe.
    let sent ← try
        child.stdin.putStr (line ++ "\n")
        child.stdin.flush
        pure true
      catch _ => pure false
    if !sent then return (← exited)
    let answer ← child.stdout.getLine
    if answer.isEmpty then return (← exited)
    return answer.trimAsciiEnd.toString.splitOn " "
  let decode (what : String) (s : String) : IO ByteArray :=
    match fieldOfWire s with
    | .ok b => pure b
    | .error e => throw (IO.userError s!"{name}: the reference's {what}: {e}")
  return {
    keypairSign := fun seed msg => do
      match ← request s!"S {wireHex seed} {wireHex msg}" with
      | ["OK", pk, sk, sm] =>
        return some (← decode "public key" pk, ← decode "secret key" sk,
          ← decode "signed message" sm)
      | "FAIL" :: _ => return none
      | a => throw (IO.userError s!"{name}: unexpected answer {" ".intercalate a}")
    openSigned := fun pk sm => do
      match ← request s!"V {wireHex pk} {wireHex sm}" with
      | ["ACCEPT", m] => return some (← decode "message" m)
      | ["REJECT"] => return none
      | a => throw (IO.userError s!"{name}: unexpected answer {" ".intercalate a}")
    close := do
      -- The reference may have exited already, after a crash.
      try
        child.stdin.putStr "Q\n"
        child.stdin.flush
      catch _ => pure ()
      -- A sanitizer can report at exit (LeakSanitizer does), after every answer was right.
      let code ← wait
      unless code == 0 do
        throw (IO.userError s!"{name}: the reference exited with status {code} after its \
          last answer (a sanitizer report at exit, such as a leak, above)") }

/-- A scheme's own model as a reference, with signed messages in the scheme's
`signedLayout`; the self-test compares deliberately faulty models with it. -/
def Reference.ofScheme (s : SignatureScheme) : Reference where
  keypairSign seed msg := pure do
    let ((pk, sk), rng) ← s.keygen (s.randomness.init seed)
    let sig ← s.sign sk msg rng
    return (pk, sk, s.signedLayout.join msg sig)
  openSigned pk sm := pure do
    -- The split of the signed message: the longest allowed signature that verifies.
    let lens := match s.signatureLength with
      | .fixed n => [n]
      | .atMost n => (List.range (n + 1)).reverse
    let len ← lens.find? fun len =>
      len ≤ sm.size && s.verify pk (s.signedLayout.message sm (sm.size - len))
        (s.signedLayout.signature sm (sm.size - len))
    return s.signedLayout.message sm (sm.size - len)

/-- How many cases to draw, and how many modified inputs per case. -/
structure Config where
  /-- Cases per parameter set. -/
  cases : Nat := 10
  /-- Random modified inputs per case, besides the rejection cases. -/
  tamper : Nat := 8
  /-- The seed of the cases. -/
  seed : Nat := 0
  /-- The longest message drawn. -/
  maxMessageBytes : Nat := 4096
  /-- The parameter sets to check, by name; all if empty. -/
  only : List String := []

/-- Read a count from the environment, with a default. -/
def envNat (var : String) (default : Nat) : IO Nat :=
  return ((← IO.getEnv var).bind String.toNat?).getD default

/-- The configuration from the environment, with `base` supplying the defaults. -/
def Config.fromEnv (base : Config := {}) : IO Config := do
  let only := ((← IO.getEnv "DIFF_FILES").getD "").splitOn "," |>.filter (· ≠ "")
  return { base with
    cases := ← envNat "DIFF_CASES" base.cases
    tamper := ← envNat "DIFF_TAMPER" base.tamper
    seed := ← envNat "DIFF_SEED" base.seed
    maxMessageBytes := ← envNat "DIFF_MAX_MLEN" base.maxMessageBytes
    only := if only.isEmpty then base.only else only }

/-- The generator of a parameter set's cases: the NIST generator seeded with `assay-diff`,
the run's seed in eight little-endian bytes and the first 30 bytes of the name, padded with
zeros to 48 bytes. -/
def caseGenerator (seed : Nat) (name : String) : NistDrbg.State :=
  let pre := "assay-diff".toUTF8 ++ ⟨(Array.range 8).map fun i => (seed >>> (8 * i)).toUInt8⟩
  let all := pre ++ name.toUTF8.extract 0 30
  NistDrbg.init (all ++ ⟨Array.replicate (48 - all.size) 0⟩)

/-- Draw a number below `bound` (or `0` if `bound` is `0`). -/
def drawBelow (s : NistDrbg.State) (bound : Nat) : Nat × NistDrbg.State :=
  let (b, s) := NistDrbg.randomBytes s 4
  let v := b.foldl (fun acc x => acc * 256 + x.toNat) 0
  (if bound = 0 then 0 else v % bound, s)

/-- A modified input to verification, with what was modified. -/
abbrev VerifyInput := String × ByteArray × ByteArray × ByteArray

/-- Draw one modified input from an honest `(pk, msg, sig)`, with `prev` the last case's
signature. -/
def drawTamper (s : NistDrbg.State) (pk msg sig prev : ByteArray) :
    VerifyInput × NistDrbg.State := Id.run do
  let (kind, s) := drawBelow s 8
  let flip (b : ByteArray) (s : NistDrbg.State) : ByteArray × Nat × NistDrbg.State :=
    let (i, s) := drawBelow s (8 * b.size)
    (SignatureScheme.flipBit b i, i, s)
  match kind with
  | 0 =>
    let (sig', i, s) := flip sig s
    return ((s!"signature bit {i} flipped", pk, msg, sig'), s)
  | 1 =>
    if msg.isEmpty then
      let (b, s) := NistDrbg.randomBytes s 1
      return ((s!"a byte appended to the empty message", pk, b, sig), s)
    let (msg', i, s) := flip msg s
    return ((s!"message bit {i} flipped", pk, msg', sig), s)
  | 2 =>
    let (pk', i, s) := flip pk s
    return ((s!"public-key bit {i} flipped", pk', msg, sig), s)
  | 3 =>
    let (n, s) := drawBelow s sig.size
    return ((s!"the signature truncated to {n} bytes", pk, msg, sig.extract 0 n), s)
  | 4 =>
    let (n, s) := drawBelow s 16
    let (b, s) := NistDrbg.randomBytes s (n + 1)
    return ((s!"{n + 1} random bytes appended to the signature", pk, msg, sig ++ b), s)
  | 5 =>
    let (i, s) := drawBelow s sig.size
    let (b, s) := NistDrbg.randomBytes s 1
    return ((s!"signature byte {i} set to {b.get! 0}", pk, msg, sig.set! i (b.get! 0)), s)
  | 6 =>
    let (b, s) := NistDrbg.randomBytes s sig.size
    return ((s!"a random signature of {sig.size} bytes", pk, msg, b), s)
  | _ =>
    return (("the last case's signature", pk, msg, prev), s)

/-- What the differential runner counted on one parameter set. -/
structure Counts where
  /-- Cases whose keys and signatures were compared. -/
  cases : Nat := 0
  /-- Verification inputs whose verdicts were compared. -/
  verdicts : Nat := 0
  /-- Of those, the ones both accepted. -/
  accepted : Nat := 0
  /-- The modified inputs both accepted, by case: other encodings of a valid signature. -/
  malleable : Array String := #[]
deriving Repr, BEq

/-- Fail with `msg` unless `ok`. -/
def check (ok : Bool) (msg : String) : IO Unit :=
  unless ok do throw (IO.userError msg)

/-- Compare the model's and the reference's verdicts on one input. -/
def compareVerdict (s : SignatureScheme) (ref : Reference) (at_ : String)
    (input : VerifyInput) : IO Bool := do
  let (what, pk, msg, sig) := input
  let model := s.verify pk msg sig
  -- The driver's public-key buffer has the declared size; the reference is not asked
  -- about a key of another size, which the model must refuse.
  if pk.size != s.publicKeyBytes then
    check (!model) s!"{at_}: the model accepts a {pk.size}-byte public key ({what})"
    return false
  -- The model verifies a detached signature on a given message, so the reference accepts
  -- exactly when `crypto_sign_open` succeeds and returns that message: a signed message can
  -- also split into another message and a valid signature of it.
  let reference := (← ref.openSigned pk (s.signedLayout.join msg sig)) == some msg
  match model, reference with
  | true, true => return true
  | false, false => return false
  | true, false => throw (IO.userError s!"{at_}: the model accepts and the reference \
      rejects {what}")
  | false, true => throw (IO.userError s!"{at_}: the reference accepts and the model \
      rejects {what}")

/-- Compare a model with its reference on `cfg.cases` cases. -/
def checkScheme (cfg : Config) (s : SignatureScheme) (ref : Reference) : IO Counts := do
  let mut g := caseGenerator cfg.seed s.name
  let mut counts : Counts := {}
  let mut prev := ByteArray.empty
  for i in [0:cfg.cases] do
    let at_ := s!"{s.name}: DIFF_SEED={cfg.seed} case {i}"
    let (seed, g1) := NistDrbg.randomBytes g 48
    let (shape, g2) := drawBelow g1 4
    let (len, g3) := drawBelow g2 (match shape with
      | 0 => 1 | 1 => 65 | _ => cfg.maxMessageBytes + 1)
    let (msg, g4) := NistDrbg.randomBytes g3 len
    g := g4
    let model := do
      let ((pk, sk), rng) ← s.keygen (s.randomness.init seed)
      let sig ← s.sign sk msg rng
      return (pk, sk, sig)
    let reference ← ref.keypairSign seed msg
    counts := { counts with cases := counts.cases + 1 }
    match model, reference with
    | none, none => continue
    | some _, none => throw (IO.userError s!"{at_}: the reference fails to generate keys or \
        to sign a {msg.size}-byte message, and the model does not")
    | none, some _ => throw (IO.userError s!"{at_}: the model fails to generate keys or to \
        sign a {msg.size}-byte message, and the reference does not")
    | some (pk, sk, sig), some (pk', sk', sm') =>
      check (pk == pk') s!"{at_}: public key mismatch"
      check (sk == sk') s!"{at_}: secret key mismatch"
      check (s.signedLayout.join msg sig == sm')
        s!"{at_}: signed message mismatch ({msg.size}-byte message)"
      check (s.signatureLength.admits sig.size)
        s!"{at_}: a {sig.size}-byte signature, not {s.signatureLength}"
      check (← compareVerdict s ref at_ ("the honest signature", pk, msg, sig))
        s!"{at_}: the honest signature is rejected"
      let mut inputs : Array VerifyInput := #[]
      for _ in [0:cfg.tamper] do
        let (input, g') := drawTamper g pk msg sig (if prev.isEmpty then sig else prev)
        g := g'
        inputs := inputs.push input
      let generic := if s.genericRejection then
        SignatureScheme.genericRejectionCases pk msg sig else []
      for c in generic ++ s.rejectionCases pk msg sig do
        inputs := inputs.push (c.description, c.pk, c.msg, c.sig)
      -- A modification can leave the input unchanged (a bit of an empty message, the first
      -- case's own signature); those are the honest input again.
      inputs := inputs.filter fun (_, pk', msg', sig') => !(pk' == pk && msg' == msg && sig' == sig)
      let mut accepted := 1
      let mut malleable := counts.malleable
      for input in inputs do
        if ← compareVerdict s ref at_ input then
          accepted := accepted + 1
          malleable := malleable.push s!"case {i}: {input.1}"
      counts := { counts with
        verdicts := counts.verdicts + 1 + inputs.size
        accepted := counts.accepted + accepted
        malleable }
      prev := sig
  return counts

/-- Whether the configuration selects a parameter set. -/
def Config.selects (cfg : Config) (name : String) : Bool :=
  cfg.only.isEmpty || cfg.only.contains name

/-- Compare every selected parameter set with its reference, started by `start` (for example
`Reference.ofProcess`) and stopped afterwards; any disagreement raises an error. -/
def run (cfg : Config) (schemes : List (SignatureScheme × IO Reference)) : IO Unit := do
  for name in cfg.only do
    check (schemes.any (·.1.name == name)) s!"DIFF_FILES names an unknown parameter set: {name}"
  for (s, start) in schemes.filter (cfg.selects ·.1.name) do
    let t0 ← IO.monoMsNow
    let ref ← start
    -- A failed check is reported as it is; the reference's exit status only after a pass.
    let counts ← try checkScheme cfg s ref
      catch e =>
        try ref.close catch _ => pure ()
        throw e
    ref.close
    IO.println s!"{s.name}: keys and signatures of {counts.cases} cases match the \
      reference; {counts.verdicts} verdicts agree ({counts.accepted} accepted) \
      (DIFF_SEED={cfg.seed}, {((← IO.monoMsNow) - t0) / 1000} s)"
    -- Modified inputs that both accept are not disagreements, but show other encodings of
    -- a valid signature (malleability), so the run lists them.
    for m in counts.malleable do
      IO.println s!"{s.name}: both accept the modified input of {m}"

end Assay.Kat.Differential
