/-
  Assay - machine-checked cryptographic reference specifications
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/hatter6822/Orbcrypt/blob/main/LICENSE
-/

module

public import Assay.Kat.Harness
public import Assay.Kat.Rsp

/-!
# The signature-scheme interface

A scheme repository describes each parameter set of its executable model as an
`Assay.SignatureScheme`: where its known-answer tests live, its key and signature sizes, the
`randombytes` stream its harness used, and its key generation, signing and verification on
byte strings. `Assay.Kat.Runner` checks such a description against the reference's
known-answer tests.

Key generation and signing draw from the test's `randombytes` stream in the order the
reference does: key generation first, from the freshly seeded stream, then signing from the
state key generation left. A scheme whose signing draws nothing ignores the state.

Signatures are detached: `sign` returns the signature, and the runner compares the message and
it, joined in the scheme's `signedLayout` (the message first by default, as most NIST
submissions lay out `sm`), with the test's signed message. `rejectionCases` lists modified
inputs that verification must refuse, named for the error report.
-/

@[expose] public section

namespace Assay.Kat

/-- A modified input that verification must refuse. -/
structure RejectionCase where
  /-- What was modified, for the error report. -/
  description : String
  /-- The public key given to verification. -/
  pk : ByteArray
  /-- The message given to verification. -/
  msg : ByteArray
  /-- The signature given to verification. -/
  sig : ByteArray

/-- The signature lengths a parameter set allows: exactly `n` bytes, or at most `n` bytes for
an encoding whose length varies (LESS publishes a varying number of seeds). -/
inductive SignatureLength where
  /-- Exactly `n` bytes. -/
  | fixed (n : Nat)
  /-- At most `n` bytes. -/
  | atMost (n : Nat)
deriving Repr

/-- Whether a signature of `len` bytes has an allowed length. -/
def SignatureLength.admits : SignatureLength → Nat → Bool
  | .fixed n, len => len == n
  | .atMost n, len => len ≤ n

instance : ToString SignatureLength where
  toString
    | .fixed n => s!"{n} bytes"
    | .atMost n => s!"at most {n} bytes"

/-- One parameter set of an executable signature scheme, as the known-answer-test runner
sees it. -/
structure SignatureScheme where
  /-- The parameter set's name; `KAT_FILES` selects parameter sets by it. -/
  name : String
  /-- The `.rsp` file, relative to the directory of known-answer tests. -/
  rspFile : System.FilePath
  /-- Public-key length in bytes. -/
  publicKeyBytes : Nat
  /-- Secret-key length in bytes. -/
  secretKeyBytes : Nat
  /-- The allowed signature lengths. -/
  signatureLength : SignatureLength
  /-- The random bytes of one test. -/
  randomness : Harness.RandomBytes := Harness.nist
  /-- Key generation: the public and secret keys, and the state of the stream after it;
  `none` if it fails. -/
  keygen : randomness.State → Option ((ByteArray × ByteArray) × randomness.State)
  /-- Signing a message under a secret key; `none` if it fails. -/
  sign : (sk msg : ByteArray) → randomness.State → Option ByteArray
  /-- Verification of a detached signature. -/
  verify : (pk msg sig : ByteArray) → Bool
  /-- How the scheme's signed messages hold the message and the signature. -/
  signedLayout : Rsp.SignedLayout := .messageFirst
  /-- Modified inputs that verification must refuse, built from a test's public key, message
  and signature. -/
  rejectionCases : (pk msg sig : ByteArray) → List RejectionCase := fun _ _ _ => []
  /-- Whether the runner also checks `SignatureScheme.genericRejectionCases`; a scheme whose
  encoding leaves some of those bits unused turns them off. -/
  genericRejection : Bool := true

namespace SignatureScheme

/-- Flip bit `i` of `b` (bit `i % 8` of byte `i / 8`). -/
def flipBit (b : ByteArray) (i : Nat) : ByteArray :=
  b.set! (i / 8) (b.get! (i / 8) ^^^ (1 <<< (i % 8).toUInt8))

/-- Modifications that every scheme must refuse: the signature one byte short and one byte
long, the message one byte longer, and the first bit of the public key, of the message and of
the signature flipped. -/
def genericRejectionCases (pk msg sig : ByteArray) : List RejectionCase :=
  [⟨"a signature one byte short", pk, msg, sig.extract 0 (sig.size - 1)⟩,
   ⟨"a signature one byte long", pk, msg, sig.push 0⟩,
   ⟨"a message one byte longer", pk, msg.push 0, sig⟩,
   ⟨"the first public-key bit flipped", flipBit pk 0, msg, sig⟩,
   ⟨"the first message bit flipped", pk, flipBit msg 0, sig⟩,
   ⟨"the first signature bit flipped", pk, msg, flipBit sig 0⟩]

end SignatureScheme

end Assay.Kat
