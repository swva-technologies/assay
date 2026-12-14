/-
  Assay - machine-checked cryptographic reference specifications
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/hatter6822/Orbcrypt/blob/main/LICENSE
-/

module

public import Assay.BinaryField.Algebra

/-!
# The binary fields in use

`F_{2^8}` (AES) and `F_{2^128}`, `F_{2^192}`, `F_{2^256}` (FAEST, SDitH), each with its modulus
proved irreducible, so that `Assay.BinaryField.nonempty_algEquiv_galoisField` identifies the
executable arithmetic with `GaloisField 2 bits`.

## Main results

* `Assay.BinaryField.irreducible_field8`, `irreducible_field128`, `irreducible_field192`,
  `irreducible_field256`: the moduli are irreducible.
-/

@[expose] public section

namespace Assay

open Polynomial

namespace BinaryField

/-! ## `F_{2^8}`, the field of AES -/

/-- The field `F_{2^8}` of AES (FIPS 197), modulo `x^8 + x^4 + x^3 + x + 1`. -/
def field8 : BinaryField := ⟨8, 0x1b⟩

/-- `field8` has a positive degree and a low part below `x^8`. -/
theorem field8_wellFormed : field8.WellFormed := ⟨by decide, by decide⟩

/-- The modulus of `field8` is `x^8 + x^4 + x^3 + x + 1`. -/
theorem modulus_field8 : field8.modulus = X ^ 8 + X ^ 4 + X ^ 3 + X + 1 := by
  -- `0x1b` is `x^4 + x^3 + x + 1` bit by bit.
  have h : (0x1b : ℕ) = 1 <<< 4 ^^^ 1 <<< 3 ^^^ 1 <<< 1 ^^^ 1 := by decide
  simp only [modulus, field8, h, toPoly_xor, toPoly_shiftLeft, toPoly_one]
  ring

/-- The proper divisors of 8. -/
theorem properDivisors_8 : Nat.properDivisors 8 = {1, 2, 4} := by
  decide +kernel

/-- The modulus of `F_{2^8}` is irreducible (Rabin's test, checked by the kernel). -/
theorem irreducible_field8 : Irreducible field8.modulus := by
  have h2 : 2 < 2 ^ field8.bits := by decide +kernel
  refine field8.irreducible_modulus_of field8_wellFormed h2 (by decide +kernel)
    fun m hm hne => ?_
  have hmem : m ∈ Nat.properDivisors 8 :=
    Nat.mem_properDivisors.2 ⟨hm, lt_of_le_of_ne (Nat.le_of_dvd (by decide) hm) hne⟩
  simp only [properDivisors_8, Finset.mem_insert, Finset.mem_singleton] at hmem
  rcases hmem with rfl|rfl|rfl
  · exact field8.isCoprime_of_certificate' field8_wellFormed h2 1 0x1 0x7b (by decide +kernel)
  · exact field8.isCoprime_of_certificate' field8_wellFormed h2 2 0xb 0xaa (by decide +kernel)
  · exact field8.isCoprime_of_certificate' field8_wellFormed h2 4 0x13 0x51 (by decide +kernel)

/-! ## `F_{2^128}`, `F_{2^192}` and `F_{2^256}`

The moduli `x^128 + x^7 + x^2 + x + 1`, `x^192 + x^7 + x^2 + x + 1` and
`x^256 + x^10 + x^5 + x^2 + 1`, the fields of the FAEST and SDitH specifications, pass Rabin's
test. The kernel checks `x^(2^λ) = x` by repeated squaring and one Bézout certificate per
proper divisor of `λ`; the certificates were computed by the extended Euclidean algorithm
outside Lean. -/

/-- The field `F_{2^128}`. -/
def field128 : BinaryField := ⟨128, 0x87⟩

/-- `field128` has a positive degree and a low part below `x^128`. -/
theorem field128_wellFormed : field128.WellFormed := ⟨by decide, by decide +kernel⟩

/-- The proper divisors of 128. -/
theorem properDivisors_128 : Nat.properDivisors 128 = {1, 2, 4, 8, 16, 32, 64} := by
  decide +kernel

set_option maxRecDepth 100000 in
/-- The modulus of `F_{2^128}` is irreducible (Rabin's test, checked by the kernel). -/
theorem irreducible_field128 : Irreducible field128.modulus := by
  have h2 : 2 < 2 ^ field128.bits := by decide +kernel
  refine field128.irreducible_modulus_of field128_wellFormed h2 (by decide +kernel)
    fun m hm hne => ?_
  have hmem : m ∈ Nat.properDivisors 128 :=
    Nat.mem_properDivisors.2 ⟨hm, lt_of_le_of_ne (Nat.le_of_dvd (by decide) hm) hne⟩
  simp only [properDivisors_128, Finset.mem_insert, Finset.mem_singleton] at hmem
  rcases hmem with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact field128.isCoprime_of_certificate' field128_wellFormed h2 1
      0x1
      0x7fffffffffffffffffffffffffffffc1 (by decide +kernel)
  · exact field128.isCoprime_of_certificate' field128_wellFormed h2 2
      0x1
      0x1249249249249249249249249249249b (by decide +kernel)
  · exact field128.isCoprime_of_certificate' field128_wellFormed h2 4
      0x96bf
      0x96be2d7c5af8b5f16be2d7c5af8b5f5e (by decide +kernel)
  · exact field128.isCoprime_of_certificate' field128_wellFormed h2 8
      0x19b
      0x66dd7714d08ceda169c205b90eff1c0 (by decide +kernel)
  · exact field128.isCoprime_of_certificate' field128_wellFormed h2 16
      0xbfc692b053abddc89eeacc2de7dfc15
      0xbfcd6ed23bb5879e4d5695f66d7bfeed (by decide +kernel)
  · exact field128.isCoprime_of_certificate' field128_wellFormed h2 32
      0x17a733ba93eb7057007f46b5ae46f2c3
      0x76910f3242dc4d5ba17d8da77513d42d (by decide +kernel)
  · exact field128.isCoprime_of_certificate' field128_wellFormed h2 64
      0x34f319a5fb685836214ec51f73e3547b
      0x9e4af928ddbc838a41a8cafd2c95b018 (by decide +kernel)

/-- The field `F_{2^192}`. -/
def field192 : BinaryField := ⟨192, 0x87⟩

/-- `field192` has a positive degree and a low part below `x^192`. -/
theorem field192_wellFormed : field192.WellFormed := ⟨by decide, by decide +kernel⟩

/-- The proper divisors of 192. -/
theorem properDivisors_192 :
    Nat.properDivisors 192 = {1, 2, 3, 4, 6, 8, 12, 16, 24, 32, 48, 64, 96} := by
  decide +kernel

set_option maxRecDepth 100000 in
/-- The modulus of `F_{2^192}` is irreducible (Rabin's test, checked by the kernel). -/
theorem irreducible_field192 : Irreducible field192.modulus := by
  have h2 : 2 < 2 ^ field192.bits := by decide +kernel
  refine field192.irreducible_modulus_of field192_wellFormed h2 (by decide +kernel)
    fun m hm hne => ?_
  have hmem : m ∈ Nat.properDivisors 192 :=
    Nat.mem_properDivisors.2 ⟨hm, lt_of_le_of_ne (Nat.le_of_dvd (by decide) hm) hne⟩
  simp only [properDivisors_192, Finset.mem_insert, Finset.mem_singleton] at hmem
  rcases hmem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact field192.isCoprime_of_certificate' field192_wellFormed h2 1
      0x1
      0x7fffffffffffffffffffffffffffffffffffffffffffffc1 (by decide +kernel)
  · exact field192.isCoprime_of_certificate' field192_wellFormed h2 2
      0xb
      0xa49249249249249249249249249249249249249249249218 (by decide +kernel)
  · exact field192.isCoprime_of_certificate' field192_wellFormed h2 3
      0xf7
      0xf6eddbb76eddbb76eddbb76eddbb76eddbb76eddbb76eda2 (by decide +kernel)
  · exact field192.isCoprime_of_certificate' field192_wellFormed h2 4
      0x26c9
      0x26c94d929b25364a6c94d929b25364a6c94d929b25364a7f (by decide +kernel)
  · exact field192.isCoprime_of_certificate' field192_wellFormed h2 6
      0x50643ae71b3023e9
      0x50643ae71b3023e9a0c875ce366047d34190eb9c6cc08f8f (by decide +kernel)
  · exact field192.isCoprime_of_certificate' field192_wellFormed h2 8
      0x64da9e7be39f1f9599
      0xcd7195200714e275a1fe3364fdffaf1325734932a94a1227 (by decide +kernel)
  · exact field192.isCoprime_of_certificate' field192_wellFormed h2 12
      0x2127d4dfe1df1c11eb2c9157bcd34aa2a0e6f4e241900899
      0x45dd13249d56b6991ca24197b354e5afe2460d0ef6c063a7 (by decide +kernel)
  · exact field192.isCoprime_of_certificate' field192_wellFormed h2 16
      0xd24df0782423d78dc3f08a6ef55de5bc4a37f148da8b4b
      0x673449d398e5de08de85f11e3500c9ad8c8956ccf622d74 (by decide +kernel)
  · exact field192.isCoprime_of_certificate' field192_wellFormed h2 24
      0x2935cd576dc0bc40e482b1a057edac6ec17288758054f60d
      0x4a6ff8d09dfc6dda6c561fac5fac123902c0c206a9cbdfea (by decide +kernel)
  · exact field192.isCoprime_of_certificate' field192_wellFormed h2 32
      0x49995d60f0b13c996d39fb2631423df89e194c592e47f06c
      0x915afabe58971e2099fc27abc63af424a882d5dcdcac00cf (by decide +kernel)
  · exact field192.isCoprime_of_certificate' field192_wellFormed h2 48
      0x2109c4d03a0c1b3e55a7e1b4b7df72e66c3af61ec19531bd
      0x4730222d119fc634ff3930ce520440e44e08fe2189dda87d (by decide +kernel)
  · exact field192.isCoprime_of_certificate' field192_wellFormed h2 64
      0x2044511bb1bf6d1dd6ebb0cbafcabb0586fa8dd2a848b
      0x5d250df09cbe238d7b77315252dcc7f4b466c3ca9cbd85b7 (by decide +kernel)
  · exact field192.isCoprime_of_certificate' field192_wellFormed h2 96
      0x2cec2d0f1b7a14c16a07309495050fe81f0b853cfa55b79b
      0x4d7b1a4abdd7016c3a22a6f8086819e103fc6cc72d1f1899 (by decide +kernel)

/-- The field `F_{2^256}`. -/
def field256 : BinaryField := ⟨256, 0x425⟩

/-- `field256` has a positive degree and a low part below `x^256`. -/
theorem field256_wellFormed : field256.WellFormed := ⟨by decide, by decide +kernel⟩

/-- The proper divisors of 256. -/
theorem properDivisors_256 : Nat.properDivisors 256 = {1, 2, 4, 8, 16, 32, 64, 128} := by
  decide +kernel

set_option maxRecDepth 100000 in
/-- The modulus of `F_{2^256}` is irreducible (Rabin's test, checked by the kernel). -/
theorem irreducible_field256 : Irreducible field256.modulus := by
  have h2 : 2 < 2 ^ field256.bits := by decide +kernel
  refine field256.irreducible_modulus_of field256_wellFormed h2 (by decide +kernel)
    fun m hm hne => ?_
  have hmem : m ∈ Nat.properDivisors 256 :=
    Nat.mem_properDivisors.2 ⟨hm, lt_of_le_of_ne (Nat.le_of_dvd (by decide) hm) hne⟩
  simp only [properDivisors_256, Finset.mem_insert, Finset.mem_singleton] at hmem
  rcases hmem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact field256.isCoprime_of_certificate' field256_wellFormed h2 1
      0x1
      0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe0e (by decide +kernel)
  · exact field256.isCoprime_of_certificate' field256_wellFormed h2 2
      0x1
      0x1249249249249249249249249249249249249249249249249249249249249202 (by decide +kernel)
  · exact field256.isCoprime_of_certificate' field256_wellFormed h2 4
      0x24d9
      0x24d949b2936526ca4d949b2936526ca4d949b2936526ca4d949b2936526ca44e (by decide +kernel)
  · exact field256.isCoprime_of_certificate' field256_wellFormed h2 8
      0x27d
      0x9b6b5ed088ab88e9e827056def1b8ccfe4c9d1c3487db18964aa816ad3922cb8 (by decide +kernel)
  · exact field256.isCoprime_of_certificate' field256_wellFormed h2 16
      0x92a505092d6d71729661b8dab
      0x92813eefbb107563e0e468a1dcacbd5d3fb1977ec8a12b61619c69106c399d61 (by decide +kernel)
  · exact field256.isCoprime_of_certificate' field256_wellFormed h2 32
      0x64db7620d4a6a9f5e0c3c287c050f729281c7577ab17a78b2f04479b96b591d
      0x2175a777523a1673c3f9ca02c92b975aa8f272bf91edb747a9d360d98582b2e8 (by decide +kernel)
  · exact field256.isCoprime_of_certificate' field256_wellFormed h2 64
      0x73c02d4d5cb1df516f0094a0b9224227261f39c0f60570f60f41772dc7183ec9
      0xd5ce7cc9ecbca354be7f5fd7e142b190cc5bb5bf429c37ddb338f78e19745a44 (by decide +kernel)
  · exact field256.isCoprime_of_certificate' field256_wellFormed h2 128
      0x8b1a0274495b90d616ae2bae812272df459c3cc8ef82bd5b03e5bedd3afde48
      0x41d07da235f08b92d026035887191e2fd91148129c622b9bd3caaa61ed5af509 (by decide +kernel)

end BinaryField

end Assay
