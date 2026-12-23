/-
  Assay - machine-checked cryptographic reference specifications
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/hatter6822/Orbcrypt/blob/main/LICENSE
-/

module
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Module.LinearMap.Defs
public import Mathlib.Algebra.Module.Pi
public import Mathlib.Algebra.Module.Prod
public import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# LWE ciphertexts and their noise

An LWE ciphertext of dimension `n` modulo `q` is a pair `(a, b)` of a mask `a : (ZMod q)^n` and
a body `b : ZMod q`. Under the secret `s` its *phase* is `b - ⟨a, s⟩`; a ciphertext encrypts a
message `m` with noise `e` when its phase is the message's encoding plus `e`. Everything an
LWE-based scheme computes on ciphertexts is linear in them, so the phase is all a correctness
argument needs.

Messages lie in `ZMod p` for a plaintext modulus `p`, encoded by the slot pitch `⌊q/p⌋`:
`m ↦ m ⌊q/p⌋`. Decryption rounds the phase to the nearest slot as the FHEW-style libraries do:
add half a slot, `⌊q/(2p)⌋`, and divide `p · phase` by `q`. When `p` does not divide `q` the
pitch is truncated, and the slot of message `m` sits `m · (q mod p) / p` below its ideal centre;
`decode_encode_add` gives a noise threshold that survives this, and
`natCast_mul_div_eq` the correction a sum of encodings carries when it wraps past `p`.

## Main definitions

* `Assay.Lattice.LweCiphertext` — a mask and a body.
* `Assay.Lattice.LweCiphertext.phaseOf` — `b - ⟨a, s⟩`, a linear map of the ciphertext.
* `Assay.Lattice.LweCiphertext.encrypt` — the ciphertext with mask `a`, noise `e`, plaintext `μ`.
* `Assay.Lattice.LweCiphertext.negAdd` — `(-a, μ - b)`, which negates the phase and adds `μ`
  (the NOT gate of FHEW for `μ = q/4`).
* `Assay.Lattice.encode`, `Assay.Lattice.decode` — slot encoding and rounding decryption.

## Main results

* `Assay.Lattice.LweCiphertext.phaseOf_add`, `phaseOf_sub`, `phaseOf_neg`, `phaseOf_smul`,
  `phaseOf_zsmul` — the phase of linear combinations.
* `Assay.Lattice.LweCiphertext.phaseOf_encrypt`, `phaseOf_negAdd`.
* `Assay.Lattice.decode_encode_add` — decryption returns `m` when the noise `e` satisfies
  `p (|e| + 1) + (p - 1)(q mod p) ≤ p ⌊q/(2p)⌋`.
* `Assay.Lattice.decode_encode_add_of_dvd` — for `p ∣ q`, the usual `|e| < ⌊q/(2p)⌋`.
* `Assay.Lattice.LweCiphertext.decrypt_encrypt` — encryption followed by decryption.
* `Assay.Lattice.natCast_mul_div_eq` — `m ⌊q/p⌋ = (m mod p) ⌊q/p⌋ - ⌊m/p⌋ (q mod p)` in
  `ZMod q`.
-/

@[expose] public section

namespace Assay.Lattice

open Finset

/-- An LWE ciphertext of dimension `n` modulo `q`: a mask `a` and a body `b`. As a product of
additive groups it has componentwise sums, negation and scalar multiplication. -/
abbrev LweCiphertext (n q : ℕ) := (Fin n → ZMod q) × ZMod q

namespace LweCiphertext

variable {n q : ℕ}

/-- The phase `b - ⟨a, s⟩` of a ciphertext under the secret `s`. -/
def phaseOf (s : Fin n → ZMod q) (c : LweCiphertext n q) : ZMod q :=
  c.2 - ∑ i, c.1 i * s i

/-- The phase as a `ZMod q`-linear map of the ciphertext. -/
def phaseLinear (s : Fin n → ZMod q) : LweCiphertext n q →ₗ[ZMod q] ZMod q where
  toFun := phaseOf s
  map_add' c d := by
    simp only [phaseOf, Prod.fst_add, Prod.snd_add, Pi.add_apply, add_mul, sum_add_distrib]
    ring
  map_smul' r c := by
    simp only [phaseOf, Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul, RingHom.id_apply,
      mul_sub, mul_sum, mul_assoc]

/-- `phaseLinear s` applies `phaseOf s`. -/
@[simp] theorem phaseLinear_apply (s : Fin n → ZMod q) (c : LweCiphertext n q) :
    phaseLinear s c = phaseOf s c := rfl

/-- The zero ciphertext has phase zero. -/
@[simp] theorem phaseOf_zero (s : Fin n → ZMod q) : phaseOf s (0 : LweCiphertext n q) = 0 :=
  (phaseLinear s).map_zero

/-- The phase of a sum is the sum of the phases (homomorphic addition). -/
@[simp] theorem phaseOf_add (s : Fin n → ZMod q) (c d : LweCiphertext n q) :
    phaseOf s (c + d) = phaseOf s c + phaseOf s d :=
  (phaseLinear s).map_add c d

/-- The phase of a negation is the negated phase. -/
@[simp] theorem phaseOf_neg (s : Fin n → ZMod q) (c : LweCiphertext n q) :
    phaseOf s (-c) = -phaseOf s c :=
  (phaseLinear s).map_neg c

/-- The phase of a difference is the difference of the phases (homomorphic subtraction). -/
@[simp] theorem phaseOf_sub (s : Fin n → ZMod q) (c d : LweCiphertext n q) :
    phaseOf s (c - d) = phaseOf s c - phaseOf s d :=
  (phaseLinear s).map_sub c d

/-- Multiplying a ciphertext by a constant multiplies its phase. -/
@[simp] theorem phaseOf_smul (s : Fin n → ZMod q) (r : ZMod q) (c : LweCiphertext n q) :
    phaseOf s (r • c) = r * phaseOf s c :=
  (phaseLinear s).map_smul r c

/-- Multiplying a ciphertext by an integer multiplies its phase. -/
@[simp] theorem phaseOf_zsmul (s : Fin n → ZMod q) (k : ℤ) (c : LweCiphertext n q) :
    phaseOf s (k • c) = k • phaseOf s c :=
  (phaseLinear s).toAddMonoidHom.map_zsmul k c

/-- Encryption under `s` with mask `a`, noise `e` and plaintext `μ` (already encoded):
the body is `⟨a, s⟩ + μ + e`. -/
def encrypt (s a : Fin n → ZMod q) (μ e : ZMod q) : LweCiphertext n q :=
  (a, ∑ i, a i * s i + μ + e)

/-- An encryption's phase is its plaintext plus its noise. -/
@[simp] theorem phaseOf_encrypt (s a : Fin n → ZMod q) (μ e : ZMod q) :
    phaseOf s (encrypt s a μ e) = μ + e := by
  simp only [phaseOf, encrypt]
  abel

/-- `(-a, μ - b)`: negates the phase and adds `μ`, with no key material. FHEW's NOT gate is
`negAdd (q/4)`. -/
def negAdd (μ : ZMod q) (c : LweCiphertext n q) : LweCiphertext n q :=
  (-c.1, μ - c.2)

/-- `negAdd μ` sends the phase `x` to `μ - x`. -/
@[simp] theorem phaseOf_negAdd (s : Fin n → ZMod q) (μ : ZMod q) (c : LweCiphertext n q) :
    phaseOf s (negAdd μ c) = μ - phaseOf s c := by
  simp only [phaseOf, negAdd, Pi.neg_apply, neg_mul, sum_neg_distrib]
  ring

end LweCiphertext

/-! ## Slot encoding and rounding decryption -/

/-- The encoding `(m mod p) ⌊q/p⌋` of a message `m` with plaintext modulus `p`. -/
def encode (p q m : ℕ) : ZMod q :=
  ((m % p * (q / p) : ℕ) : ZMod q)

/-- Rounding decryption: add half a slot, `⌊q/(2p)⌋`, to the phase and return
`⌊p · phase / q⌋`, on the representative of the phase in `[0, q)`. -/
def decode (p : ℕ) {q : ℕ} (x : ZMod q) : ℕ :=
  p * (x + ((q / (2 * p) : ℕ) : ZMod q)).val / q

/-- The decryption threshold. A phase `m ⌊q/p⌋ + e` with `m < p` decrypts to `m` when
`p (|e| + 1) + (p - 1)(q mod p) ≤ p ⌊q/(2p)⌋`: the noise must stay below half a slot by the
truncation `m (q mod p) / p` of the slot pitch, at its worst message `m = p - 1`. -/
theorem decode_encode_add {p q : ℕ} [NeZero q] {m : ℕ} (hm : m < p) {e : ℤ}
    (he : p * (e.natAbs + 1) + (p - 1) * (q % p) ≤ p * (q / (2 * p))) :
    decode p (((m * (q / p) : ℕ) : ZMod q) + (e : ZMod q)) = m := by
  -- Strategy: with `k = ⌊q/p⌋`, `δ = q mod p` and `h = ⌊q/(2p)⌋`, the phase plus half a slot
  -- is the integer `x = m k + e + h`, which lies in `[0, q)`; then `m q ≤ p x < (m + 1) q`.
  have hp : 0 < p := by omega
  have hq : 0 < q := Nat.pos_of_ne_zero (NeZero.ne q)
  set k := q / p with hk
  set h := q / (2 * p) with hh
  set δ := q % p with hδ
  have hqk : q = p * k + δ := (Nat.div_add_mod q p).symm
  have hδp : δ < p := Nat.mod_lt q hp
  have hhk : h = k / 2 := by rw [hh, hk, Nat.div_div_eq_div_mul, Nat.mul_comm]
  have h2hk : 2 * h ≤ k := by omega
  have h2ph : 2 * (p * h) ≤ q := by
    calc 2 * (p * h) = p * (2 * h) := by ring
      _ ≤ p * k := Nat.mul_le_mul_left p h2hk
      _ ≤ q := by omega
  -- From the hypothesis: `|e| < h` and `(p - 1) δ + p ≤ p (h - |e|)`.
  set a := e.natAbs with ha
  have hah : a + 1 ≤ h := by
    have : p * (a + 1) ≤ p * h := le_trans (Nat.le_add_right _ _) he
    exact Nat.le_of_mul_le_mul_left this hp
  have hmk : m * k ≤ (p - 1) * k := Nat.mul_le_mul_right k (by omega)
  have hmδ : m * δ ≤ (p - 1) * δ := Nat.mul_le_mul_right δ (by omega)
  -- The integer `x`, its range, and the bounds on `p x`, all in `ℤ`.
  have hea : -(a : ℤ) ≤ e ∧ e ≤ a := by
    constructor <;> [exact neg_le_of_abs_le (Int.abs_eq_natAbs e).le;
      exact le_of_abs_le (Int.abs_eq_natAbs e).le]
  set x : ℤ := (m * k : ℕ) + e + h with hx
  have hx0 : 0 ≤ x := by push_cast [hx]; nlinarith
  have hxq : x < q := by
    have : ((m * k : ℕ) : ℤ) ≤ (((p - 1) * k : ℕ) : ℤ) := by exact_mod_cast hmk
    have hpk : ((p - 1) * k : ℕ) + 2 * h ≤ q := by
      have : (p - 1) * k + k = p * k := by
        rw [← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel hp]
      omega
    have : (((p - 1) * k : ℕ) : ℤ) + 2 * h ≤ q := by exact_mod_cast hpk
    push_cast [hx] at *
    linarith
  -- The phase plus half a slot is `x` in `ZMod q`, with representative `x` itself.
  have hcast : ((m * k : ℕ) : ZMod q) + (e : ZMod q) + ((h : ℕ) : ZMod q) = ((x : ℤ) : ZMod q) := by
    push_cast [hx]; ring
  have hval : (((x : ℤ) : ZMod q).val : ℤ) = x := by
    rw [ZMod.val_intCast, Int.emod_eq_of_lt hx0 hxq]
  unfold decode
  rw [hcast]
  set v := ((x : ℤ) : ZMod q).val with hv
  -- `m q ≤ p v < (m + 1) q`.
  have hpv : (p : ℤ) * v = m * q - m * δ + p * (e + h) := by
    rw [hval, hx]; push_cast [hqk]; ring
  have hlo : m * q ≤ p * v := by
    have h1 : ((m * δ : ℕ) : ℤ) ≤ (((p - 1) * δ : ℕ) : ℤ) := by exact_mod_cast hmδ
    have h2 : (((p - 1) * δ : ℕ) : ℤ) + p * (a + 1) ≤ p * h := by
      have := he; zify at this ⊢
      have hp1 : ((p - 1 : ℕ) : ℤ) = p - 1 := by omega
      push_cast [hp1] at this ⊢; linarith
    have h3 : (p : ℤ) * (h - a) ≤ p * (e + h) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity); linarith [hea.1]
    have : (m : ℤ) * q ≤ p * v := by push_cast at h1; nlinarith
    exact_mod_cast this
  have hhi : p * v < (m + 1) * q := by
    have h1 : (p : ℤ) * (e + h) ≤ p * (a + h) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity); linarith [hea.2]
    have h2 : (p : ℤ) * (a + h) < q := by
      have : (2 * (p * h) : ℤ) ≤ q := by exact_mod_cast h2ph
      have : (p : ℤ) * a < p * h := by
        apply mul_lt_mul_of_pos_left _ (by exact_mod_cast hp); exact_mod_cast (by omega : a < h)
      nlinarith
    have : (p : ℤ) * v < (m + 1) * q := by
      have : (0 : ℤ) ≤ m * δ := by positivity
      nlinarith
    exact_mod_cast this
  exact Nat.div_eq_of_lt_le (by simpa [Nat.mul_comm] using hlo) (by simpa [Nat.mul_comm] using hhi)

/-- When `p` divides `q` the slot pitch is exact and the threshold is the usual one:
`|e| < ⌊q/(2p)⌋`. -/
theorem decode_encode_add_of_dvd {p q : ℕ} [NeZero q] (hpq : p ∣ q) {m : ℕ} (hm : m < p)
    {e : ℤ} (he : e.natAbs < q / (2 * p)) :
    decode p (((m * (q / p) : ℕ) : ZMod q) + (e : ZMod q)) = m := by
  apply decode_encode_add hm
  rw [Nat.mod_eq_zero_of_dvd hpq, Nat.mul_zero, Nat.add_zero]
  exact Nat.mul_le_mul_left p (by omega)

/-- A multiple `m ⌊q/p⌋` of the slot pitch is the encoding of `m mod p` minus `⌊m/p⌋ (q mod p)`:
since `p ⌊q/p⌋ = q - (q mod p)`, every wrap past `p` slots costs `q mod p`. The correction
vanishes when `p ∣ q`. -/
theorem natCast_mul_div_eq (p q m : ℕ) :
    ((m * (q / p) : ℕ) : ZMod q) = encode p q m - ((m / p * (q % p) : ℕ) : ZMod q) := by
  -- Strategy: `m = p ⌊m/p⌋ + (m mod p)` and `p ⌊q/p⌋ = q - (q mod p) ≡ -(q mod p)`.
  have hq : ((q : ℕ) : ZMod q) = 0 := ZMod.natCast_self q
  have hqk : ((p * (q / p) : ℕ) : ZMod q) = -((q % p : ℕ) : ZMod q) := by
    have : p * (q / p) + q % p = q := Nat.div_add_mod q p
    have : ((p * (q / p) : ℕ) : ZMod q) + ((q % p : ℕ) : ZMod q) = 0 := by
      rw [← Nat.cast_add, this, hq]
    exact eq_neg_of_add_eq_zero_left this
  have hm : m = p * (m / p) + m % p := (Nat.div_add_mod m p).symm
  unfold encode
  conv_lhs => rw [hm]
  push_cast at hqk ⊢
  linear_combination (↑(m / p) : ZMod q) * hqk

namespace LweCiphertext

variable {n q : ℕ}

/-- Decryption under `s`: rounding decryption of the phase. -/
def decrypt (p : ℕ) (s : Fin n → ZMod q) (c : LweCiphertext n q) : ℕ :=
  decode p (phaseOf s c)

/-- Correctness of encryption: an encryption of `m < p` with integer noise `e` within the
threshold of `decode_encode_add` decrypts to `m`. -/
theorem decrypt_encrypt {p : ℕ} [NeZero q] (s a : Fin n → ZMod q) {m : ℕ} (hm : m < p) {e : ℤ}
    (he : p * (e.natAbs + 1) + (p - 1) * (q % p) ≤ p * (q / (2 * p))) :
    decrypt p s (encrypt s a (encode p q m) e) = m := by
  rw [decrypt, phaseOf_encrypt, encode, Nat.mod_eq_of_lt hm]
  exact decode_encode_add hm he

end LweCiphertext

end Assay.Lattice
