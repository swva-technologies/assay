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

`F_{2^4}` (UOV and MAYO), `F_{2^8}` (AES, UOV), `F_{2^128}`, `F_{2^192}`, `F_{2^256}` (FAEST,
SDitH) and `F_{2^384}`, `F_{2^576}`, `F_{2^768}` (FAEST's leaf commitments), each with its modulus
proved irreducible, so that `Assay.BinaryField.nonempty_algEquiv_galoisField` identifies the
executable arithmetic with `GaloisField 2 bits`.

## Main results

* `Assay.BinaryField.irreducible_field4`, `irreducible_field8`, `irreducible_field128`,
  `irreducible_field192`, `irreducible_field256`: the moduli are irreducible.
* `Assay.BinaryField.irreducible_field384`, `irreducible_field576`, `irreducible_field768`: the
  moduli of FAEST's leaf commitments, `F_{2^{3λ}}`, are irreducible.
-/

@[expose] public section

namespace Assay

open Polynomial

namespace BinaryField

/-! ## `F_{2^4}`, the field of UOV and MAYO -/

/-- The field `F_{2^4}` of the oil-and-vinegar schemes (UOV's `GF(16)`, MAYO), modulo
`x^4 + x + 1`. -/
def field4 : BinaryField := ⟨4, 0x3⟩

/-- `field4` has a positive degree and a low part below `x^4`. -/
theorem field4_wellFormed : field4.WellFormed := ⟨by decide, by decide⟩

/-- The modulus of `field4` is `x^4 + x + 1`. -/
theorem modulus_field4 : field4.modulus = X ^ 4 + X + 1 := by
  -- `0x3` is `x + 1` bit by bit.
  have h : (0x3 : ℕ) = 1 <<< 1 ^^^ 1 := by decide
  simp only [modulus, field4, h, toPoly_xor, toPoly_shiftLeft, toPoly_one]
  ring

/-- The proper divisors of 4. -/
theorem properDivisors_4 : Nat.properDivisors 4 = {1, 2} := by
  decide +kernel

/-- The modulus of `F_{2^4}` is irreducible (Rabin's test, checked by the kernel). -/
theorem irreducible_field4 : Irreducible field4.modulus := by
  have h2 : 2 < 2 ^ field4.bits := by decide +kernel
  refine field4.irreducible_modulus_of field4_wellFormed h2 (by decide +kernel)
    fun m hm hne => ?_
  have hmem : m ∈ Nat.properDivisors 4 :=
    Nat.mem_properDivisors.2 ⟨hm, lt_of_le_of_ne (Nat.le_of_dvd (by decide) hm) hne⟩
  simp only [properDivisors_4, Finset.mem_insert, Finset.mem_singleton] at hmem
  rcases hmem with rfl|rfl
  · exact field4.isCoprime_of_certificate' field4_wellFormed h2 1 0x1 0x7 (by decide +kernel)
  · exact field4.isCoprime_of_certificate' field4_wellFormed h2 2 0x0 0x1 (by decide +kernel)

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

/-! ## `F_{2^384}`, `F_{2^576}` and `F_{2^768}`, the fields of FAEST's leaf commitments

FAEST hashes each leaf seed with a key in `F_{2^{3λ}}`. These moduli pass Rabin's test with the
maximal divisors only (`irreducible_modulus_of_primes`). The kernel checks `x^(2^n) = x` through
six checkpoints `x^(2^(k n / 6))` (`squareIter_chain`), one link per declaration to bound its
memory, and one Bézout certificate for each of `n / 2` and `n / 3`, against the checkpoints. -/

/-- The primes dividing `2^a · 3^b` are `2` and `3`. -/
theorem eq_two_or_three_of_dvd {p a b : ℕ} (hp : p.Prime) (h : p ∣ 2 ^ a * 3 ^ b) :
    p = 2 ∨ p = 3 := by
  rcases (Nat.Prime.dvd_mul hp).1 h with h | h
  · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).1 (hp.dvd_of_dvd_pow h))
  · exact Or.inr ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).1 (hp.dvd_of_dvd_pow h))

/-- The field `F_{2^384}`, modulo `x^384 + x^12 + x^3 + x^2 + 1`. -/
def field384 : BinaryField := ⟨384, 0x100d⟩

/-- `field384` has a positive degree and a low part below `x^384`. -/
theorem field384_wellFormed : field384.WellFormed := ⟨by decide, by decide +kernel⟩

/-- The checkpoints `x^(2^(k · 64))` modulo the modulus of `F_{2^384}`, for `k ≤ 6`. -/
def field384Checkpoints : List ℕ :=
  [0x2,
    0x110f43878498f7d20982f6faabf7a4274501c5574a37af63af19c11bc351c90c57696b580dddc0c2ba250e539b29047b,
    0x851e3c4a957c5330f48e487f569f9adb845d20850706f3b47ce0adf7492612e7a47373b121860067591242903ffe1190,
    0x4e5913683c06a3f163e5f41888ca753adbc4d38300763a023c017443f4d89f9150aba58aa9114edeb87de2dae5346c47,
    0x5935243626ed642072b9069fbcce023218d91540580c2b2e6f92d59f08886dd021b42006fe8a74a2e961a73d70bf570,
    0xdc8f9bd02376bc453347fed473886ed707f70c33b3ef35a7437543ef8eefa93e57b8698f13f9911dd8e10d68bcf1348b,
    0x2]

set_option maxRecDepth 100000 in
/-- Link 0 of `field384Checkpoints`: squaring checkpoint 0 `64` times gives checkpoint 1. -/
theorem field384Checkpoints_link0 :
    field384.squareIter 64 (field384Checkpoints.getD 0 0) = field384Checkpoints.getD 1 0 := by
  decide +kernel

set_option maxRecDepth 100000 in
/-- Link 1 of `field384Checkpoints`: squaring checkpoint 1 `64` times gives checkpoint 2. -/
theorem field384Checkpoints_link1 :
    field384.squareIter 64 (field384Checkpoints.getD 1 0) = field384Checkpoints.getD 2 0 := by
  decide +kernel

set_option maxRecDepth 100000 in
/-- Link 2 of `field384Checkpoints`: squaring checkpoint 2 `64` times gives checkpoint 3. -/
theorem field384Checkpoints_link2 :
    field384.squareIter 64 (field384Checkpoints.getD 2 0) = field384Checkpoints.getD 3 0 := by
  decide +kernel

set_option maxRecDepth 100000 in
/-- Link 3 of `field384Checkpoints`: squaring checkpoint 3 `64` times gives checkpoint 4. -/
theorem field384Checkpoints_link3 :
    field384.squareIter 64 (field384Checkpoints.getD 3 0) = field384Checkpoints.getD 4 0 := by
  decide +kernel

set_option maxRecDepth 100000 in
/-- Link 4 of `field384Checkpoints`: squaring checkpoint 4 `64` times gives checkpoint 5. -/
theorem field384Checkpoints_link4 :
    field384.squareIter 64 (field384Checkpoints.getD 4 0) = field384Checkpoints.getD 5 0 := by
  decide +kernel

set_option maxRecDepth 100000 in
/-- Link 5 of `field384Checkpoints`: squaring checkpoint 5 `64` times gives checkpoint 6. -/
theorem field384Checkpoints_link5 :
    field384.squareIter 64 (field384Checkpoints.getD 5 0) = field384Checkpoints.getD 6 0 := by
  decide +kernel

/-- `x^(2^(k · 64))` is checkpoint `k` of `field384Checkpoints`. -/
theorem squareIter_field384Checkpoints (k : ℕ) (hk : k ≤ 6) :
    field384.squareIter (64 * k) 2 = field384Checkpoints.getD k 0 :=
  field384.squareIter_chain (c := fun k => field384Checkpoints.getD k 0) (K := 6) (fun k hk => by
    interval_cases k
    exacts [field384Checkpoints_link0, field384Checkpoints_link1, field384Checkpoints_link2,
      field384Checkpoints_link3, field384Checkpoints_link4, field384Checkpoints_link5]) k hk

set_option maxRecDepth 100000 in
/-- The Bézout certificate of `F_{2^384}` for `x^(2^192) - x`, checkpoint 3. -/
theorem field384_certificate_half : clmulBits (field384.bits + 1)
    0x26866028e7e4bea5e0cf666c89c03d9025352504d389de7fea9e03e3ae38baba1f066486a83e0b99095aba6760c457a0
    field384.modulusNat ^^^ clmulBits (field384.bits + 1)
    0x8639adcf81c9a724cd09027dadb826e507b892656f5c67731477299aee8afef8980e0668250cd1fb6fdf56a357126bb5
    (field384Checkpoints.getD 3 0 ^^^ 2) = 1 := by decide +kernel

set_option maxRecDepth 100000 in
/-- The Bézout certificate of `F_{2^384}` for `x^(2^128) - x`, checkpoint 2. -/
theorem field384_certificate_third : clmulBits (field384.bits + 1)
    0x369ea0f841a9fd5ceb5a98cac8841604587b39a6138ec42381485b1a7489f9a515f819386b70ad078ddff31479ed9127
    field384.modulusNat ^^^ clmulBits (field384.bits + 1)
    0x6e9d779d0bfd7d280b009dc09f6ad2ab073ea05b4b6b7416cd79e8ec73e976cfa35e54ede7c1d7cadddb4f149cc4fec9
    (field384Checkpoints.getD 2 0 ^^^ 2) = 1 := by decide +kernel

/-- The modulus of `F_{2^384}` is irreducible (Rabin's test, checked by the kernel). -/
theorem irreducible_field384 : Irreducible field384.modulus := by
  have h2 : 2 < 2 ^ field384.bits := by decide +kernel
  have hsq : ∀ k ≤ 6, field384.squareIter (64 * k) 2 = field384Checkpoints.getD k 0 :=
    squareIter_field384Checkpoints
  refine field384.irreducible_modulus_of_primes field384_wellFormed h2
    (by rw [show field384.bits = 64 * 6 from rfl, hsq 6 le_rfl]; rfl) fun p hp hdvd => ?_
  rcases eq_two_or_three_of_dvd (a := 7) (b := 1) hp (by simpa [field384] using hdvd) with rfl | rfl
  · refine field384.isCoprime_of_certificate' field384_wellFormed h2 _ 0x26866028e7e4bea5e0cf666c89c03d9025352504d389de7fea9e03e3ae38baba1f066486a83e0b99095aba6760c457a0
      0x8639adcf81c9a724cd09027dadb826e507b892656f5c67731477299aee8afef8980e0668250cd1fb6fdf56a357126bb5 ?_
    rw [show field384.bits / 2 = 64 * 3 from rfl, hsq 3 (by norm_num)]
    exact field384_certificate_half
  · refine field384.isCoprime_of_certificate' field384_wellFormed h2 _ 0x369ea0f841a9fd5ceb5a98cac8841604587b39a6138ec42381485b1a7489f9a515f819386b70ad078ddff31479ed9127
      0x6e9d779d0bfd7d280b009dc09f6ad2ab073ea05b4b6b7416cd79e8ec73e976cfa35e54ede7c1d7cadddb4f149cc4fec9 ?_
    rw [show field384.bits / 3 = 64 * 2 from rfl, hsq 2 (by norm_num)]
    exact field384_certificate_third

/-- The field `F_{2^576}`, modulo `x^576 + x^13 + x^4 + x^3 + 1`. -/
def field576 : BinaryField := ⟨576, 0x2019⟩

/-- `field576` has a positive degree and a low part below `x^576`. -/
theorem field576_wellFormed : field576.WellFormed := ⟨by decide, by decide +kernel⟩

/-- The checkpoints `x^(2^(k · 96))` modulo the modulus of `F_{2^576}`, for `k ≤ 6`. -/
def field576Checkpoints : List ℕ :=
  [0x2,
    0xcc52cd60a2f893338f7dd0d5b0902c8a534358c963e2788192b6b1fbbc9b72972e0782522499cfe5c93a8804a7297dd3ece696ee3673e6773379bff6c42cc4cb94e1452ebedacc14,
    0xe1cb546e106fd99d6be50ccc8ba6735321f5948db0c39098c5ba3bcec4e955cc03b6efe9651ff094b4e781b5fce14534fd17a2db5c16d317255417fef0eb9fdebe6567e8c671df89,
    0x6a395093b1f64bcde9f86e859b8beafc0a43fadc7bf30b80023b92ad0a61e842592f2534b6cf9c8bd0b14f0a9da785648b01eb66443d205499ed3bed0842ca6f21f023a3f0829dd5,
    0xc423806aa573ca0737b3d7dccf94e6931f63e7a02678197e1af4aea65233c685b9f2370288b3915634a3773b964d7f34cc819e945cd8b4f1126c54315e4be06c82a8639ab3e2841c,
    0x57b79a24acc450a2f44604963347744874f7a1cd4cc9d75fbfb5bd1ce2a255b9f486e3e920ff713bfad724f86aadc2473957fd29cae122eec589fff2a21142fc4e46c5c666cc2920,
    0x2]

set_option maxRecDepth 100000 in
/-- Link 0 of `field576Checkpoints`: squaring checkpoint 0 `96` times gives checkpoint 1. -/
theorem field576Checkpoints_link0 :
    field576.squareIter 96 (field576Checkpoints.getD 0 0) = field576Checkpoints.getD 1 0 := by
  decide +kernel

set_option maxRecDepth 100000 in
/-- Link 1 of `field576Checkpoints`: squaring checkpoint 1 `96` times gives checkpoint 2. -/
theorem field576Checkpoints_link1 :
    field576.squareIter 96 (field576Checkpoints.getD 1 0) = field576Checkpoints.getD 2 0 := by
  decide +kernel

set_option maxRecDepth 100000 in
/-- Link 2 of `field576Checkpoints`: squaring checkpoint 2 `96` times gives checkpoint 3. -/
theorem field576Checkpoints_link2 :
    field576.squareIter 96 (field576Checkpoints.getD 2 0) = field576Checkpoints.getD 3 0 := by
  decide +kernel

set_option maxRecDepth 100000 in
/-- Link 3 of `field576Checkpoints`: squaring checkpoint 3 `96` times gives checkpoint 4. -/
theorem field576Checkpoints_link3 :
    field576.squareIter 96 (field576Checkpoints.getD 3 0) = field576Checkpoints.getD 4 0 := by
  decide +kernel

set_option maxRecDepth 100000 in
/-- Link 4 of `field576Checkpoints`: squaring checkpoint 4 `96` times gives checkpoint 5. -/
theorem field576Checkpoints_link4 :
    field576.squareIter 96 (field576Checkpoints.getD 4 0) = field576Checkpoints.getD 5 0 := by
  decide +kernel

set_option maxRecDepth 100000 in
/-- Link 5 of `field576Checkpoints`: squaring checkpoint 5 `96` times gives checkpoint 6. -/
theorem field576Checkpoints_link5 :
    field576.squareIter 96 (field576Checkpoints.getD 5 0) = field576Checkpoints.getD 6 0 := by
  decide +kernel

/-- `x^(2^(k · 96))` is checkpoint `k` of `field576Checkpoints`. -/
theorem squareIter_field576Checkpoints (k : ℕ) (hk : k ≤ 6) :
    field576.squareIter (96 * k) 2 = field576Checkpoints.getD k 0 :=
  field576.squareIter_chain (c := fun k => field576Checkpoints.getD k 0) (K := 6) (fun k hk => by
    interval_cases k
    exacts [field576Checkpoints_link0, field576Checkpoints_link1, field576Checkpoints_link2,
      field576Checkpoints_link3, field576Checkpoints_link4, field576Checkpoints_link5]) k hk

set_option maxRecDepth 100000 in
/-- The Bézout certificate of `F_{2^576}` for `x^(2^288) - x`, checkpoint 3. -/
theorem field576_certificate_half : clmulBits (field576.bits + 1)
    0x34de5ee2e8ad8b13def1a2f6bb178f227bd855cb4f2c0405afb953a2ddd762fb370f597faffcff819b28165c54f7369fd6f8d0d40238f36f1adf481c62c30412db7435bef8cd186c
    field576.modulusNat ^^^ clmulBits (field576.bits + 1)
    0x8500da21704eb2454ad7bed093faabd8101481bbdc3afdd2cb418f510c3f7a07b8ec7200cb483124bb95f8da4c566f44f4fa601b5f0f6d53e1ab6a56aed84c43322fad0de885907f
    (field576Checkpoints.getD 3 0 ^^^ 2) = 1 := by decide +kernel

set_option maxRecDepth 100000 in
/-- The Bézout certificate of `F_{2^576}` for `x^(2^192) - x`, checkpoint 2. -/
theorem field576_certificate_third : clmulBits (field576.bits + 1)
    0x759e5671e5de7a1786a513bcd194418cba7d3aedbf6525ef354022b31b8e4412f21041d31fe9772531cc07ecf7a91bc390aff4b487262d297a9852eca529d92871545af573d9c09
    field576.modulusNat ^^^ clmulBits (field576.bits + 1)
    0x8e5894f76aac73495405bbc222c6619e8f2ee0422f5585d7088016e68b2bbf111ff4472147bdba3ef9306f612db956d2e885c5f066b17b0a26a8ae9ef92046004a57c17dd0dbb30
    (field576Checkpoints.getD 2 0 ^^^ 2) = 1 := by decide +kernel

/-- The modulus of `F_{2^576}` is irreducible (Rabin's test, checked by the kernel). -/
theorem irreducible_field576 : Irreducible field576.modulus := by
  have h2 : 2 < 2 ^ field576.bits := by decide +kernel
  have hsq : ∀ k ≤ 6, field576.squareIter (96 * k) 2 = field576Checkpoints.getD k 0 :=
    squareIter_field576Checkpoints
  refine field576.irreducible_modulus_of_primes field576_wellFormed h2
    (by rw [show field576.bits = 96 * 6 from rfl, hsq 6 le_rfl]; rfl) fun p hp hdvd => ?_
  rcases eq_two_or_three_of_dvd (a := 6) (b := 2) hp (by simpa [field576] using hdvd) with rfl | rfl
  · refine field576.isCoprime_of_certificate' field576_wellFormed h2 _ 0x34de5ee2e8ad8b13def1a2f6bb178f227bd855cb4f2c0405afb953a2ddd762fb370f597faffcff819b28165c54f7369fd6f8d0d40238f36f1adf481c62c30412db7435bef8cd186c
      0x8500da21704eb2454ad7bed093faabd8101481bbdc3afdd2cb418f510c3f7a07b8ec7200cb483124bb95f8da4c566f44f4fa601b5f0f6d53e1ab6a56aed84c43322fad0de885907f ?_
    rw [show field576.bits / 2 = 96 * 3 from rfl, hsq 3 (by norm_num)]
    exact field576_certificate_half
  · refine field576.isCoprime_of_certificate' field576_wellFormed h2 _ 0x759e5671e5de7a1786a513bcd194418cba7d3aedbf6525ef354022b31b8e4412f21041d31fe9772531cc07ecf7a91bc390aff4b487262d297a9852eca529d92871545af573d9c09
      0x8e5894f76aac73495405bbc222c6619e8f2ee0422f5585d7088016e68b2bbf111ff4472147bdba3ef9306f612db956d2e885c5f066b17b0a26a8ae9ef92046004a57c17dd0dbb30 ?_
    rw [show field576.bits / 3 = 96 * 2 from rfl, hsq 2 (by norm_num)]
    exact field576_certificate_third

/-- The field `F_{2^768}`, modulo `x^768 + x^19 + x^17 + x^4 + 1`. -/
def field768 : BinaryField := ⟨768, 0xa0011⟩

/-- `field768` has a positive degree and a low part below `x^768`. -/
theorem field768_wellFormed : field768.WellFormed := ⟨by decide, by decide +kernel⟩

/-- The checkpoints `x^(2^(k · 128))` modulo the modulus of `F_{2^768}`, for `k ≤ 6`. -/
def field768Checkpoints : List ℕ :=
  [0x2,
    0xbf40b389ad44ee1a2fc19a915fd901b01be1869b1b19c18a35955a7b7ff11cc10eac3ee0d33bd56601f3b60a913de7cd08f417cece187e3bf641ef8942dcddad1203198681dd728561f1081d5ce226de2c986becfd512faf227131c75a821fe,
    0x8381a81c47e798a414fd509647d188014f398dd189838d59029ad0dbf7a4d1d1bd46fb824bb11a5685fdec712010fbd3ffbb7a240a9c6ca5ccc48aa124397ca992eea20a5a2b8b6b0db2238f673f3650668a923ecd2338c93263390bd7c7ab1c,
    0x93d25970c8197d754212cd6f26fce9a731cbdff8367b61f6cb498752d3f6e5287fe8614462a7dfedf70075b43dac525201e43fb320ca87d29c55791ed276f79ed901e5c2182528de9c1d6936a95aacc242fb0d29584e6de82582ea575bd0517d,
    0x8b330397698d5437547efba03b2285b49570d3a89a2e4ec6afdaaf3dbc4f279b87160ea305ef7f2568b8c9151ac4ea09eff8de3a500b6f2943565d6028ebc554e052f29b0cd5f6c136f977f4c20a9790cc5d8f87e2477c84b12e6ccc94593dc0,
    0x13520d72a1f776ef3264b45cad12368bf1f23c83539681929ed5a82ebe4b41d13967c94ff324d8bafffa3d375f97d6679a477d1ff221ec1d510a696547f9339642e9c6f7d0b5d08de991c4d76262b616552a19a6c726cc7cd7c52bcc4fa4a4ba,
    0x2]

set_option maxRecDepth 100000 in
/-- Link 0 of `field768Checkpoints`: squaring checkpoint 0 `128` times gives checkpoint 1. -/
theorem field768Checkpoints_link0 :
    field768.squareIter 128 (field768Checkpoints.getD 0 0) = field768Checkpoints.getD 1 0 := by
  decide +kernel

set_option maxRecDepth 100000 in
/-- Link 1 of `field768Checkpoints`: squaring checkpoint 1 `128` times gives checkpoint 2. -/
theorem field768Checkpoints_link1 :
    field768.squareIter 128 (field768Checkpoints.getD 1 0) = field768Checkpoints.getD 2 0 := by
  decide +kernel

set_option maxRecDepth 100000 in
/-- Link 2 of `field768Checkpoints`: squaring checkpoint 2 `128` times gives checkpoint 3. -/
theorem field768Checkpoints_link2 :
    field768.squareIter 128 (field768Checkpoints.getD 2 0) = field768Checkpoints.getD 3 0 := by
  decide +kernel

set_option maxRecDepth 100000 in
/-- Link 3 of `field768Checkpoints`: squaring checkpoint 3 `128` times gives checkpoint 4. -/
theorem field768Checkpoints_link3 :
    field768.squareIter 128 (field768Checkpoints.getD 3 0) = field768Checkpoints.getD 4 0 := by
  decide +kernel

set_option maxRecDepth 100000 in
/-- Link 4 of `field768Checkpoints`: squaring checkpoint 4 `128` times gives checkpoint 5. -/
theorem field768Checkpoints_link4 :
    field768.squareIter 128 (field768Checkpoints.getD 4 0) = field768Checkpoints.getD 5 0 := by
  decide +kernel

set_option maxRecDepth 100000 in
/-- Link 5 of `field768Checkpoints`: squaring checkpoint 5 `128` times gives checkpoint 6. -/
theorem field768Checkpoints_link5 :
    field768.squareIter 128 (field768Checkpoints.getD 5 0) = field768Checkpoints.getD 6 0 := by
  decide +kernel

/-- `x^(2^(k · 128))` is checkpoint `k` of `field768Checkpoints`. -/
theorem squareIter_field768Checkpoints (k : ℕ) (hk : k ≤ 6) :
    field768.squareIter (128 * k) 2 = field768Checkpoints.getD k 0 :=
  field768.squareIter_chain (c := fun k => field768Checkpoints.getD k 0) (K := 6) (fun k hk => by
    interval_cases k
    exacts [field768Checkpoints_link0, field768Checkpoints_link1, field768Checkpoints_link2,
      field768Checkpoints_link3, field768Checkpoints_link4, field768Checkpoints_link5]) k hk

set_option maxRecDepth 100000 in
/-- The Bézout certificate of `F_{2^768}` for `x^(2^384) - x`, checkpoint 3. -/
theorem field768_certificate_half : clmulBits (field768.bits + 1)
    0x5b5e5393677b2564261f4c5118359fdc93539d96503191b9c99608973e6cb997c3ef04627bfaa6db97a0d2ffa5636e4afec10a619b8f9716ef3653e25e68dd5ab68159be429562d59cba777f93915feb43a722981b7c3036552e0e3bc7c422e6
    field768.modulusNat ^^^ clmulBits (field768.bits + 1)
    0xa1aba99212d25eb22f62d3281c69128c731d5e0b6e00ff6fe029884567ea067f0c0b4fc98c68dfce7858fe266b3b9e9b19a04468596d9bc427f9e146d9120377837b818885d2840748960c95449adec78cb8cc4441d65f2e8bc0342c34aa7a09
    (field768Checkpoints.getD 3 0 ^^^ 2) = 1 := by decide +kernel

set_option maxRecDepth 100000 in
/-- The Bézout certificate of `F_{2^768}` for `x^(2^256) - x`, checkpoint 2. -/
theorem field768_certificate_third : clmulBits (field768.bits + 1)
    0x596ab5b38b22c0f28c5d24ac971e3b12ca27ce7dbb85833ced17dd644d2255fd8275a955fbf613fb7738c0cb3f5951e0ab7a568c7f3e15dfe1f548f42b9da936da9cf7f7cc1a2f03912c8c122ee09d7da036e11c96b2c391dac4e4a17e706fc5
    field768.modulusNat ^^^ clmulBits (field768.bits + 1)
    0xb1c1db5152497d51261798551f7e9e062d33a7ed8e4c3f3fabab574ba10e16777513e8d4eb8c7a4ce1bfd781b19efd6b3c92f2070066351868319d29b3bef0d8f5dd63c9b743ffaef62fb30f1370f4820c39f4fd1eaa8d34301c68d8c13dfabe
    (field768Checkpoints.getD 2 0 ^^^ 2) = 1 := by decide +kernel

/-- The modulus of `F_{2^768}` is irreducible (Rabin's test, checked by the kernel). -/
theorem irreducible_field768 : Irreducible field768.modulus := by
  have h2 : 2 < 2 ^ field768.bits := by decide +kernel
  have hsq : ∀ k ≤ 6, field768.squareIter (128 * k) 2 = field768Checkpoints.getD k 0 :=
    squareIter_field768Checkpoints
  refine field768.irreducible_modulus_of_primes field768_wellFormed h2
    (by rw [show field768.bits = 128 * 6 from rfl, hsq 6 le_rfl]; rfl) fun p hp hdvd => ?_
  rcases eq_two_or_three_of_dvd (a := 8) (b := 1) hp (by simpa [field768] using hdvd) with rfl | rfl
  · refine field768.isCoprime_of_certificate' field768_wellFormed h2 _ 0x5b5e5393677b2564261f4c5118359fdc93539d96503191b9c99608973e6cb997c3ef04627bfaa6db97a0d2ffa5636e4afec10a619b8f9716ef3653e25e68dd5ab68159be429562d59cba777f93915feb43a722981b7c3036552e0e3bc7c422e6
      0xa1aba99212d25eb22f62d3281c69128c731d5e0b6e00ff6fe029884567ea067f0c0b4fc98c68dfce7858fe266b3b9e9b19a04468596d9bc427f9e146d9120377837b818885d2840748960c95449adec78cb8cc4441d65f2e8bc0342c34aa7a09 ?_
    rw [show field768.bits / 2 = 128 * 3 from rfl, hsq 3 (by norm_num)]
    exact field768_certificate_half
  · refine field768.isCoprime_of_certificate' field768_wellFormed h2 _ 0x596ab5b38b22c0f28c5d24ac971e3b12ca27ce7dbb85833ced17dd644d2255fd8275a955fbf613fb7738c0cb3f5951e0ab7a568c7f3e15dfe1f548f42b9da936da9cf7f7cc1a2f03912c8c122ee09d7da036e11c96b2c391dac4e4a17e706fc5
      0xb1c1db5152497d51261798551f7e9e062d33a7ed8e4c3f3fabab574ba10e16777513e8d4eb8c7a4ce1bfd781b19efd6b3c92f2070066351868319d29b3bef0d8f5dd63c9b743ffaef62fb30f1370f4820c39f4fd1eaa8d34301c68d8c13dfabe ?_
    rw [show field768.bits / 3 = 128 * 2 from rfl, hsq 2 (by norm_num)]
    exact field768_certificate_third

end BinaryField

end Assay
