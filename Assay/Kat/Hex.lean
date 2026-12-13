/-
  Assay - machine-checked cryptographic reference specifications
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/hatter6822/Orbcrypt/blob/main/LICENSE
-/

module

/-!
# Hexadecimal encoding

Known-answer-test files write every byte string as hexadecimal digits, two per byte, high
nibble first. `Assay.Kat.Hex.decode` reads such digits (either case) into bytes and
`Assay.Kat.Hex.encode` writes bytes as upper-case digits, the case the NIST harness prints.
`Assay.Kat.Hex.decode_encode` proves that decoding an encoding returns the bytes, so the
harness's own rendering of a test file (`Assay.Kat.Rsp.render`) can be read back exactly.

The decoder runs over the digits with an accumulator, so it uses constant stack depth on
the public keys and signatures of several hundred kilobytes that some schemes have.
-/

@[expose] public section

namespace Assay.Kat.Hex

/-- The value of one hexadecimal digit, given as its ASCII code: `0`–`9`, `a`–`f` or
`A`–`F`. -/
def nibble (c : UInt8) : Option UInt8 :=
  if 48 ≤ c ∧ c ≤ 57 then some (c - 48)
  else if 97 ≤ c ∧ c ≤ 102 then some (c - 87)
  else if 65 ≤ c ∧ c ≤ 70 then some (c - 55)
  else none

/-- The upper-case ASCII digit of a nibble `n < 16`. -/
def digit (n : UInt8) : UInt8 :=
  if n < 10 then n + 48 else n + 55

/-- The two ASCII digits of a byte, high nibble first. -/
def digits (x : UInt8) : List UInt8 :=
  [digit (x >>> 4), digit (x &&& 15)]

/-- Decode digit pairs onto the bytes `acc` already decoded. -/
def decodeAux : List UInt8 → Array UInt8 → Except String ByteArray
  | [], acc => .ok ⟨acc⟩
  | [_], _ => .error "odd number of hexadecimal digits"
  | hi :: lo :: rest, acc =>
    match nibble hi, nibble lo with
    | some h, some l => decodeAux rest (acc.push (h * 16 + l))
    | _, _ => .error s!"not a pair of hexadecimal digits: {hi} {lo}"

/-- Decode ASCII hexadecimal digits, two per byte, high nibble first. -/
def decode (s : ByteArray) : Except String ByteArray :=
  decodeAux s.data.toList #[]

/-- Encode bytes as upper-case ASCII hexadecimal digits, two per byte. -/
def encode (b : ByteArray) : ByteArray :=
  ⟨(b.data.toList.flatMap digits).toArray⟩

/-- Parse a hexadecimal string into bytes. -/
def ofHex (s : String) : Except String ByteArray :=
  decode s.toUTF8

/-- Write bytes as an upper-case hexadecimal string. -/
def toHex (b : ByteArray) : String :=
  String.ofList ((b.data.toList.flatMap digits).map fun c => Char.ofNat c.toNat)

/-- Each byte's two digits decode to the byte (checked on all 256 bytes). -/
theorem nibble_digits (x : UInt8) :
    nibble (digit (x >>> 4)) = some (x >>> 4) ∧ nibble (digit (x &&& 15)) = some (x &&& 15) ∧
      (x >>> 4) * 16 + (x &&& 15) = x := by
  revert x
  decide

/-- Decoding the digits of a list of bytes appends the bytes to the accumulator. -/
theorem decodeAux_flatMap_digits (l : List UInt8) (acc : Array UInt8) :
    decodeAux (l.flatMap digits) acc = .ok ⟨acc ++ l.toArray⟩ := by
  -- Induction on the bytes, with the accumulator generalised: each byte contributes its
  -- two digits, which `nibble_digits` decodes back to the byte.
  induction l generalizing acc with
  | nil => simp [decodeAux]
  | cons x rest ih =>
    obtain ⟨hHi, hLo, hByte⟩ := nibble_digits x
    have hStep : decodeAux ((x :: rest).flatMap digits) acc =
        decodeAux (rest.flatMap digits) (acc.push x) := by
      simp only [List.flatMap_cons, digits, List.cons_append, List.nil_append, decodeAux,
        hHi, hLo, hByte]
    rw [hStep, ih]
    simp

/-- Decoding an encoding returns the bytes. -/
theorem decode_encode (b : ByteArray) : decode (encode b) = .ok b := by
  simp [decode, encode, decodeAux_flatMap_digits]

end Assay.Kat.Hex
