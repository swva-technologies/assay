/-
  Assay - machine-checked cryptographic reference specifications
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/hatter6822/Orbcrypt/blob/main/LICENSE
-/

module


/-!
# Binary fields, executable

A binary field `F_2[x] / (x^bits + low)`, with elements as natural numbers below `2^bits`:
bit `i` is the coefficient of `x^i`. Byte strings encode elements little-endian over
`bits / 8` bytes. `Assay.BinaryField.Moduli` names the fields that the schemes use and
proves their moduli irreducible; `Assay.BinaryField.Algebra` proves that this arithmetic is
that of `F₂[x] / (modulus)`. This file imports no Mathlib, so a known-answer-test executable
can use it.

Multiplication is a carry-less product, four bits at a time, followed by reduction
(`reduce`), which folds the bits above `λ` back with the modulus. `sumPow2` and
`echelonPow2` are the reference's `Σ eᵢ x^i` and `Σ eᵢ x^(s·i)`.
-/

@[expose] public section

namespace Assay

/-- The little-endian value of a byte string. -/
def ofLE (b : ByteArray) : Nat := Id.run do
  let mut acc := 0
  for i in [0:b.size] do
    acc := acc ||| (b.get! (b.size - 1 - i)).toNat <<< (8 * (b.size - 1 - i))
  return acc

/-- The `len` low bytes of `x`, little-endian. -/
def toLE (x len : Nat) : ByteArray := Id.run do
  let mut out := ByteArray.emptyWithCapacity len
  let mut v := x
  for _ in [0:len] do
    out := out.push (v % 256).toUInt8
    v := v >>> 8
  return out

/-- The bits `[off, off + width)` of `x`. -/
def bitsAt (x width off : Nat) : Nat := (x >>> off) % 2 ^ width

/-- Carry-less product of two natural numbers, four bits at a time. -/
def clmul (a b : Nat) : Nat := Id.run do
  let mut table : Array Nat := Array.replicate 16 0
  for k in [1:16] do
    let mut t := 0
    for j in [0:4] do
      if (k >>> j) % 2 = 1 then t := t ^^^ (a <<< j)
    table := table.set! k t
  let nibbles := (b.log2 + 4) / 4
  let mut r := 0
  for i in [0:nibbles] do
    r := (r <<< 4) ^^^ table[(b >>> (4 * (nibbles - 1 - i))) % 16]!
  return r

/-- A binary field `F_2[x] / (x^bits + low)`, where `low` lists the modulus below `x^bits`. -/
structure BinaryField where
  /-- Degree of the modulus. -/
  bits : Nat
  /-- The modulus without its leading term. -/
  low : Nat

namespace BinaryField

variable (F : BinaryField)

/-- Up to `fuel` folding steps: while `v` has bits at or above `bits`, replace `x^bits` by
`low` in its high part. -/
def reduceWithin : Nat → Nat → Nat
  | 0, v => v
  | fuel + 1, v =>
    if v >>> F.bits = 0 then v
    else reduceWithin fuel (v % 2 ^ F.bits ^^^ clmul (v >>> F.bits) F.low)

/-- Reduce a polynomial of any degree modulo `x^bits + low`. -/
def reduce (wide : Nat) : Nat := F.reduceWithin (wide.log2 + 1) wide

/-- Field multiplication. -/
def mul (a b : Nat) : Nat := F.reduce (clmul a b)

/-- Exponentiation by squaring. -/
def pow (a : Nat) (e : Nat) : Nat := Id.run do
  let mut r := 1
  let mut c := a
  for i in [0:e.log2 + 1] do
    if (e >>> i) % 2 = 1 then r := F.mul r c
    c := F.mul c c
  return r

/-- Multiplicative inverse, `a^(2^bits - 2)`. -/
def inv (a : Nat) : Nat := F.pow a (2 ^ F.bits - 2)

/-- `Σ eᵢ x^(stride · i)`, reduced. -/
def echelonPow2 (stride : Nat) (es : Array Nat) : Nat := Id.run do
  let mut w := 0
  for i in [0:es.size] do
    w := w ^^^ (es[i]! <<< (stride * i))
  return F.reduce w

/-- `Σ eᵢ x^i`, reduced. -/
def sumPow2 (es : Array Nat) : Nat := F.echelonPow2 1 es

/-- Bytes per element. -/
def bytes : Nat := F.bits / 8

/-- The element encoded little-endian at the start of `b`. -/
def ofBytes (b : ByteArray) : Nat := ofLE (b.extract 0 F.bytes)

/-- The little-endian encoding of an element. -/
def toBytes (a : Nat) : ByteArray := toLE a F.bytes

/-- `count` elements read from consecutive `λ / 8`-byte slices of `b`. -/
def ofBytesArray (b : ByteArray) (count : Nat) : Array Nat :=
  (Array.range count).map fun i => F.ofBytes (b.extract (i * F.bytes) ((i + 1) * F.bytes))

end BinaryField


end Assay
