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

/-!
# Known-answer-test files

The NIST harnesses (`PQCgenKAT_sign`, `PQCgenKAT_kem`) write their known-answer tests as
`.rsp` files: a header line naming the scheme, then one record per test, each record a run
of `key = value` lines that begins with `count = <i>`. Signature files carry the fields
`count`, `seed`, `mlen`, `msg`, `pk`, `sk`, `smlen` and `sm`, where `sm` is the message
followed by its signature, or for some schemes the signature followed by the message
(`Assay.Kat.Rsp.SignedLayout`); key-encapsulation files carry `count`, `seed`, `pk`, `sk`, `ct`
and `ss`.

`Assay.Kat.Rsp.parse` reads the records of any such file without knowing its fields, and
`Assay.Kat.Rsp.SignTest.ofRecord` reads one signature test from a record. `Assay.Kat.Rsp.render`
writes signature tests back in the harness's layout, so a scheme's own outputs can be
compared with a reference file line by line, and the self-tests can build fixture files.
-/

@[expose] public section

namespace Assay.Kat.Rsp

/-- One record of a `.rsp` file: its `key = value` lines, in order. -/
abbrev Record := Array (String × String)

/-- The key and value of a `key = value` line, both trimmed. -/
def splitLine (line : String) : Option (String × String) :=
  match line.splitOn " = " with
  | [k, v] => some (k.trimAscii.toString, v.trimAscii.toString)
  | _ => none

/-- The records of a `.rsp` file, in order. A record begins at each `count = …` line; lines
that are not of the form `key = value` (the header, blank lines, comments) are skipped. -/
def parse (lines : Array String) : Array Record := Id.run do
  let mut out : Array Record := #[]
  let mut cur : Record := #[]
  for line in lines do
    if let some (k, v) := splitLine line then
      if k == "count" && !cur.isEmpty then
        out := out.push cur
        cur := #[]
      cur := cur.push (k, v)
  if !cur.isEmpty then out := out.push cur
  return out

/-- The value of the field `key` of a record. -/
def Record.get? (r : Record) (key : String) : Option String :=
  (r.find? (·.1 == key)).map (·.2)

/-- The value of the field `key`, or an error naming it. -/
def Record.field (r : Record) (key : String) : Except String String :=
  match r.get? key with
  | some v => .ok v
  | none => .error s!"missing field {key}"

/-- The field `key` read as a natural number. -/
def Record.nat (r : Record) (key : String) : Except String Nat := do
  let v ← r.field key
  match v.toNat? with
  | some n => .ok n
  | none => .error s!"field {key} is not a number: {v}"

/-- The field `key` read as hexadecimal bytes. -/
def Record.bytes (r : Record) (key : String) : Except String ByteArray := do
  match Hex.ofHex (← r.field key) with
  | .ok b => .ok b
  | .error e => .error s!"field {key}: {e}"

/-- One test of a signature `.rsp` file. -/
structure SignTest where
  /-- The test's number. -/
  count : Nat
  /-- The seed of the test's random bytes (48 bytes for the NIST generator). -/
  seed : ByteArray
  /-- The declared message length. -/
  mlen : Nat
  /-- The message. -/
  msg : ByteArray
  /-- The public key. -/
  pk : ByteArray
  /-- The secret key. -/
  sk : ByteArray
  /-- The declared signed-message length. -/
  smlen : Nat
  /-- The signed message: the message and its signature, in the scheme's `SignedLayout`. -/
  sm : ByteArray
deriving Inhabited

/-- Read a signature test from a record; every field must be present. -/
def SignTest.ofRecord (r : Record) : Except String SignTest := do
  return {
    count := ← r.nat "count", seed := ← r.bytes "seed", mlen := ← r.nat "mlen",
    msg := ← r.bytes "msg", pk := ← r.bytes "pk", sk := ← r.bytes "sk",
    smlen := ← r.nat "smlen", sm := ← r.bytes "sm" }

/-- How a signed message `sm` holds the message and its signature. The NIST API leaves the
order to the scheme: most put the message first, some (MAYO) the signature first. -/
inductive SignedLayout where
  /-- The message, then its signature. -/
  | messageFirst
  /-- The signature, then the message. -/
  | signatureFirst
deriving DecidableEq, Repr, Inhabited

namespace SignedLayout

/-- The signed message of `msg` and its signature `sig`. -/
def join : SignedLayout → (msg sig : ByteArray) → ByteArray
  | .messageFirst, msg, sig => msg ++ sig
  | .signatureFirst, msg, sig => sig ++ msg

/-- The message of a signed message `sm` whose message is `mlen` bytes long. -/
def message : SignedLayout → (sm : ByteArray) → (mlen : Nat) → ByteArray
  | .messageFirst, sm, mlen => sm.extract 0 mlen
  | .signatureFirst, sm, mlen => sm.extract (sm.size - mlen) sm.size

/-- The signature of a signed message `sm` whose message is `mlen` bytes long. -/
def signature : SignedLayout → (sm : ByteArray) → (mlen : Nat) → ByteArray
  | .messageFirst, sm, mlen => sm.extract mlen sm.size
  | .signatureFirst, sm, mlen => sm.extract 0 (sm.size - mlen)

/-- The message of a signed message is the message it was joined from. -/
theorem message_join (l : SignedLayout) (msg sig : ByteArray) :
    l.message (l.join msg sig) msg.size = msg := by
  cases l
  · exact Bytes.extract_prefix_of_size msg sig rfl
  · exact Bytes.extract_suffix_of_size sig msg rfl

/-- The signature of a signed message is the signature it was joined from. -/
theorem signature_join (l : SignedLayout) (msg sig : ByteArray) :
    l.signature (l.join msg sig) msg.size = sig := by
  cases l
  · exact Bytes.extract_append_size_size msg sig
  · have h : (sig ++ msg).size - msg.size = sig.size := by
      rw [ByteArray.size_append]
      omega
    show (sig ++ msg).extract 0 ((sig ++ msg).size - msg.size) = sig
    rw [h]
    exact Bytes.extract_prefix_of_size sig msg rfl

end SignedLayout

/-- The signature of a test whose signed message has layout `layout` (the message first,
unless given). -/
def SignTest.signature (t : SignTest) (layout : SignedLayout := .messageFirst) : ByteArray :=
  layout.signature t.sm t.msg.size

/-- Read the signature tests of a `.rsp` file, in order. -/
def readSignTests (path : System.FilePath) : IO (Array SignTest) := do
  let records := parse (← IO.FS.lines path)
  records.mapIdxM fun i r =>
    match SignTest.ofRecord r with
    | .ok t => pure t
    | .error e => throw (IO.userError s!"{path}: record {i}: {e}")

/-- The lines of one signature test, in the harness's layout, followed by a blank line. -/
def SignTest.lines (t : SignTest) : Array String :=
  #[s!"count = {t.count}", s!"seed = {Hex.toHex t.seed}", s!"mlen = {t.mlen}",
    s!"msg = {Hex.toHex t.msg}", s!"pk = {Hex.toHex t.pk}", s!"sk = {Hex.toHex t.sk}",
    s!"smlen = {t.smlen}", s!"sm = {Hex.toHex t.sm}", ""]

/-- A signature `.rsp` file: the header `# <scheme>`, a blank line, then the tests. -/
def render (scheme : String) (tests : Array SignTest) : String :=
  String.intercalate "\n" ((#[s!"# {scheme}", ""] ++ tests.flatMap SignTest.lines).toList) ++ "\n"

end Assay.Kat.Rsp
