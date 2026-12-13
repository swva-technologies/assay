/-
  Assay - machine-checked cryptographic reference specifications
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/hatter6822/Orbcrypt/blob/main/LICENSE
-/

module

public import VCVio.Algorithms.NistDrbg

/-!
# The NIST known-answer-test harness

Every submission to the NIST post-quantum processes ships the same generator of known-answer
tests, `PQCgenKAT_sign.c` for signatures. It seeds the AES-256 counter-mode generator
(`VCVio.Algorithms.NistDrbg`) with the bytes `0, 1, …, 47` and draws, for test `i`, a 48-byte
seed and then a message of `33 (i + 1)` bytes (`Assay.Kat.Harness.draws`). Before key generation
of test `i` it reseeds `randombytes` with that test's seed, so the scheme's key generation and
then its signing consume one stream of random bytes.

Some submissions replace the generator behind `randombytes` (LESS expands the test's seed
with SHAKE). `Assay.Kat.Harness.RandomBytes` abstracts the stream: `Assay.Kat.Harness.nist` is the
standard one, and `Assay.Kat.Harness.RandomBytes.ofExpansion` makes one from any expansion of the
seed into a fixed number of bytes.
-/

@[expose] public section

namespace Assay.Kat.Harness

open VCVio.Algorithms

/-- The seed of the harness's own generator: the bytes `0, 1, …, 47`. -/
def harnessSeed : ByteArray :=
  ⟨(Array.range 48).map (·.toUInt8)⟩

/-- The message length of test `i`: `33 (i + 1)` bytes. -/
def messageLength (i : Nat) : Nat :=
  33 * (i + 1)

/-- The harness's draws for the first `n` tests: test `i` gets a 48-byte seed, then a message
of `messageLength i` bytes, all from one generator seeded with `harnessSeed`. -/
def draws (n : Nat) : Array (ByteArray × ByteArray) := Id.run do
  let mut s := NistDrbg.init harnessSeed
  let mut out := #[]
  for i in [0:n] do
    let (seed, s') := NistDrbg.randomBytes s 48
    let (msg, s'') := NistDrbg.randomBytes s' (messageLength i)
    s := s''
    out := out.push (seed, msg)
  return out

/-- A source of the random bytes a scheme draws during one test, seeded with the test's
seed: the scheme's `randombytes`. -/
structure RandomBytes where
  /-- The state between draws. -/
  State : Type
  /-- The state after seeding with a test's seed. -/
  init : ByteArray → State
  /-- Draw a number of bytes. -/
  draw : State → Nat → ByteArray × State

/-- The NIST generator, reseeded with each test's seed, as `PQCgenKAT_sign.c` does. -/
def nist : RandomBytes where
  State := NistDrbg.State
  init := NistDrbg.init
  draw := NistDrbg.randomBytes

/-- A stream that expands the seed once into a fixed number of bytes and hands them out in
order, as a SHAKE-based `randombytes` does. Draws past the end return fewer bytes. -/
def RandomBytes.ofExpansion (expand : ByteArray → ByteArray) : RandomBytes where
  State := ByteArray × Nat
  init seed := (expand seed, 0)
  draw s n := (s.1.extract s.2 (s.2 + n), (s.1, s.2 + n))

/-- Draws from an expansion are consecutive slices of it. -/
theorem RandomBytes.draw_ofExpansion (expand : ByteArray → ByteArray) (seed : ByteArray)
    (m n : Nat) :
    let r := RandomBytes.ofExpansion expand
    let (a, s) := r.draw (r.init seed) m
    let (b, _) := r.draw s n
    a = (expand seed).extract 0 m ∧ b = (expand seed).extract m (m + n) := by
  simp [RandomBytes.ofExpansion]

end Assay.Kat.Harness
