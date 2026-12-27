/-
  Assay - machine-checked cryptographic reference specifications
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/hatter6822/Orbcrypt/blob/main/LICENSE
-/

module

public import Assay.Lattice.Rns
public import Mathlib.Data.Rat.Floor
public import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# BFV decryption: scale and round, and its RNS form

BFV keeps a message `m` modulo `t` in the phase `⌊Q m / t⌋ + e` modulo `Q`, and decrypts by
rounding `t x / Q` and reducing modulo `t`.

* `scaleRound Q t x = ⌊(2 t x + Q) / (2 Q)⌋`, the rounding of `t x / Q` (half up).
* `scaleRound_delta_add`, `decode_scaleRound` — on `⌊Q m / t⌋ + e + k Q` with
  `2 (t |e| + t) ≤ Q` it gives `m + t k`, so `m` modulo `t`.
* `scaleRound_hps` — the RNS form of Halevi, Polyakov and Shoup: with the residues `xᵢ` of `x`
  modulo pairwise coprime `qᵢ` and `t [q̂ᵢ⁻¹]_{qᵢ} = Iᵢ qᵢ + Fᵢ`, the rounding of `t [x]_Q / Q`
  is `∑ xᵢ Iᵢ + ⌊∑ xᵢ Fᵢ / qᵢ + 1/2⌋` modulo `t`. Implementations compute the fractional sum in
  floating point.
* `scaleRound_hpsBasis` — the same rounding computed modulo each `rⱼ` of a second basis from the
  residues modulo `q` and `r`, as BFV's multiplication scales a tensor product by `t / Q`.
-/

@[expose] public section

namespace Assay.Lattice.Bfv

open Rns

/-- The rounding of `t x / Q`, half up: `⌊(2 t x + Q) / (2 Q)⌋`. -/
def scaleRound (Q t : ℕ) (x : ℤ) : ℤ := (2 * t * x + Q) / (2 * Q)

/-- The rounding on `⌊Q m / t⌋ + e + k Q`: if `2 (t |e| + t) ≤ Q`, it is `m + t k`. -/
theorem scaleRound_delta_add {Q t : ℕ} (ht : 0 < t) (m e k : ℤ)
    (hsmall : 2 * (t * |e| + t) ≤ Q) :
    scaleRound Q t ((Q : ℤ) * m / t + e + k * Q) = m + t * k := by
  -- `t ⌊Q m / t⌋ = Q m - r` with `0 ≤ r < t`, so `2 t x + Q = 2 Q (m + t k) + (2 (t e - r) + Q)`,
  -- and the remainder lies in `[0, 2 Q)`.
  have htz : (0 : ℤ) < t := by exact_mod_cast ht
  set r := (Q : ℤ) * m % t
  have hdiv : (t : ℤ) * ((Q : ℤ) * m / t) = Q * m - r := by
    have := Int.mul_ediv_add_emod ((Q : ℤ) * m) t; simp only [r]; linarith
  have hr0 : 0 ≤ r := Int.emod_nonneg _ htz.ne'
  have hrt : r < t := Int.emod_lt_of_pos _ htz
  have he1 : -(t * |e|) ≤ t * e := by
    have := neg_abs_le e; nlinarith
  have he2 : t * e ≤ t * |e| := by
    have := le_abs_self e; nlinarith
  have hsmallz : 2 * ((t : ℤ) * |e| + t) ≤ Q := by exact_mod_cast hsmall
  have hQ : (0 : ℤ) < Q := by nlinarith [abs_nonneg e]
  have hsplit : 2 * (t : ℤ) * ((Q : ℤ) * m / t + e + k * Q) + Q =
      2 * Q * (m + t * k) + (2 * (t * e - r) + Q) := by
    linear_combination 2 * hdiv
  rw [scaleRound, hsplit, add_comm, Int.add_mul_ediv_left _ _ (by positivity),
    Int.ediv_eq_zero_of_lt (by linarith) (by linarith), zero_add]

/-- BFV decoding: on `⌊Q m / t⌋ + e + k Q` with `2 (t |e| + t) ≤ Q`, the rounding is `m`
modulo `t`. -/
theorem decode_scaleRound {Q t : ℕ} (ht : 0 < t) (m e k : ℤ)
    (hsmall : 2 * (t * |e| + t) ≤ Q) :
    scaleRound Q t ((Q : ℤ) * m / t + e + k * Q) % t = m % t := by
  rw [scaleRound_delta_add ht m e k hsmall, Int.add_mul_emod_self_left]

variable {k : ℕ}

/-- The integer part `⌊t [q̂ᵢ⁻¹]_{qᵢ} / qᵢ⌋` of HPS's scale-and-round. -/
def hpsInt (q : Fin k → ℕ) (t : ℕ) (i : Fin k) : ℤ := (t * qHatInv q i : ℤ) / q i

/-- The numerator `[t [q̂ᵢ⁻¹]_{qᵢ}]_{qᵢ}` of the fractional part `Fᵢ / qᵢ`. -/
def hpsFrac (q : Fin k → ℕ) (t : ℕ) (i : Fin k) : ℤ := (t * qHatInv q i : ℤ) % q i

/-- The unreduced CRT sum `∑ xᵢ [q̂ᵢ⁻¹]_{qᵢ} q̂ᵢ` is congruent to `x` modulo `Q`. -/
theorem sum_residues_mul_qHatInv_modEq {q : Fin k → ℕ} (hq : ∀ i, 0 < q i)
    (hcop : Pairwise (Function.onFun Nat.Coprime q)) (x : ℤ) :
    ∑ i, (x % q i) * qHatInv q i * qHat q i ≡ x [ZMOD modulus q] := by
  -- It differs from `fastBConv` by `∑ (xᵢ wᵢ - [xᵢ wᵢ]_{qᵢ}) q̂ᵢ`, a multiple of `Q`.
  refine Int.ModEq.trans ?_ (fastBConv_modEq_modulus hq hcop x)
  refine (Int.modEq_iff_dvd.2 ?_).symm
  rw [fastBConv, ← Finset.sum_sub_distrib]
  refine Finset.dvd_sum fun i _ => ?_
  have hQ : (modulus q : ℤ) = q i * qHat q i := by
    rw [← qHat_mul q i]; push_cast; ring
  rw [hQ, ← sub_mul]
  refine mul_dvd_mul_right ?_ _
  simp only [crtTerm, residues]
  exact ⟨(x % q i * qHatInv q i) / q i, by
    have := Int.mul_ediv_add_emod (x % q i * qHatInv q i) (q i); linarith⟩

/-- The rounding as a floor of rationals: `scaleRound Q t x = ⌊t x / Q + 1/2⌋`. -/
theorem scaleRound_eq_floor {Q : ℕ} (hQ : 0 < Q) (t : ℕ) (x : ℤ) :
    scaleRound Q t x = ⌊(t : ℚ) * x / Q + 1 / 2⌋ := by
  -- `(2 t x + Q) / (2 Q) = t x / Q + 1/2` in `ℚ`, and the integer quotient is its floor.
  have h := Rat.floor_intCast_div_natCast (2 * t * x + Q) (2 * Q)
  push_cast at h
  rw [scaleRound, ← h]
  congr 1
  have : (Q : ℚ) ≠ 0 := by exact_mod_cast hQ.ne'
  field_simp

/-- HPS's scale-and-round in RNS: the rounding of `t [x]_Q / Q` is
`∑ xᵢ Iᵢ + ⌊∑ xᵢ Fᵢ / qᵢ + 1/2⌋` modulo `t`, with `xᵢ = x mod qᵢ`, `Iᵢ = hpsInt q t i` and
`Fᵢ = hpsFrac q t i`. -/
theorem scaleRound_hps {q : Fin k → ℕ} (hq : ∀ i, 0 < q i)
    (hcop : Pairwise (Function.onFun Nat.Coprime q)) (t : ℕ) (x : ℤ) :
    scaleRound (modulus q) t (x % modulus q) ≡
      ∑ i, (x % q i) * hpsInt q t i +
        ⌊∑ i, ((x % q i * hpsFrac q t i : ℤ) : ℚ) / q i + 1 / 2⌋ [ZMOD t] := by
  -- `∑ xᵢ wᵢ q̂ᵢ = [x]_Q + Q v`; multiplied by `t / Q` it is `∑ xᵢ t wᵢ / qᵢ`, which splits into
  -- the integer `∑ xᵢ Iᵢ` and `∑ xᵢ Fᵢ / qᵢ`. So the two floors differ by `t v`.
  set Q := modulus q
  have hQ : 0 < Q := Finset.prod_pos fun i _ => hq i
  have hQq : (0 : ℚ) < Q := by exact_mod_cast hQ
  obtain ⟨v, hv⟩ : (Q : ℤ) ∣ ∑ i, (x % q i) * qHatInv q i * qHat q i - x % Q :=
    Int.ModEq.dvd ((Int.mod_modEq x Q).trans (sum_residues_mul_qHatInv_modEq hq hcop x).symm)
  have hterm : ∀ i, (t : ℚ) * (((x % q i) * qHatInv q i * qHat q i : ℤ) : ℚ) / Q =
      (((x % q i) * hpsInt q t i : ℤ) : ℚ) + ((x % q i * hpsFrac q t i : ℤ) : ℚ) / q i := by
    intro i
    have hQi : (Q : ℚ) = q i * qHat q i := by
      rw [show Q = modulus q from rfl, ← qHat_mul q i]; push_cast; ring
    have hqi : (q i : ℚ) ≠ 0 := by exact_mod_cast (hq i).ne'
    have hhat : (qHat q i : ℚ) ≠ 0 := by
      intro h; rw [h, mul_zero] at hQi; linarith
    have hsplit : ((t * qHatInv q i : ℤ) : ℚ) =
        q i * (hpsInt q t i : ℚ) + (hpsFrac q t i : ℚ) := by
      have := Int.mul_ediv_add_emod ((t * qHatInv q i : ℤ)) (q i)
      simp only [hpsInt, hpsFrac]
      exact_mod_cast this.symm
    push_cast at hsplit ⊢
    have h1 : (t : ℚ) * ((x % q i : ℤ) * qHatInv q i * qHat q i) / Q =
        ((x % q i : ℤ) : ℚ) * (t * qHatInv q i) / q i := by
      rw [hQi, div_eq_div_iff (mul_ne_zero hqi hhat) hqi]; ring
    rw [h1, hsplit]
    field_simp
  have hrat : (t : ℚ) * ((x % Q : ℤ) : ℚ) / Q + 1 / 2 =
      ((∑ i, (x % q i) * hpsInt q t i - t * v : ℤ) : ℚ) +
        (∑ i, ((x % q i * hpsFrac q t i : ℤ) : ℚ) / q i + 1 / 2) := by
    have hS : ((∑ i, (x % q i) * qHatInv q i * qHat q i : ℤ) : ℚ) = ((x % Q : ℤ) : ℚ) + Q * v := by
      have : (∑ i, (x % q i) * qHatInv q i * qHat q i : ℤ) = x % Q + Q * v := by linarith
      rw [this]; push_cast; ring
    have hsum : (t : ℚ) * ((∑ i, (x % q i) * qHatInv q i * qHat q i : ℤ) : ℚ) / Q =
        ∑ i, ((((x % q i) * hpsInt q t i : ℤ) : ℚ) +
          ((x % q i * hpsFrac q t i : ℤ) : ℚ) / q i) := by
      rw [← Finset.sum_congr rfl fun i _ => hterm i]
      simp only [Int.cast_sum, div_eq_mul_inv, Finset.mul_sum, Finset.sum_mul]
    rw [hS, Finset.sum_add_distrib] at hsum
    have hQne : (Q : ℚ) ≠ 0 := hQq.ne'
    have hsplitQ : (t : ℚ) * (((x % Q : ℤ) : ℚ) + Q * v) / Q =
        t * ((x % Q : ℤ) : ℚ) / Q + t * v := by
      field_simp
    rw [hsplitQ] at hsum
    push_cast at hsum ⊢
    linarith
  rw [scaleRound_eq_floor hQ, hrat, Int.floor_intCast_add]
  refine Int.modEq_iff_dvd.2 ⟨v, by ring⟩

section Basis

variable {m : ℕ}

/-- The integer part `⌊t R [ŝᵢ⁻¹]_{qᵢ} / qᵢ⌋` of HPS's scale-and-round into the basis `r`, where
`ŝᵢ = Q R / qᵢ` in the joint basis `q, r`. -/
def hpsBasisInt (q : Fin k → ℕ) (r : Fin m → ℕ) (t : ℕ) (i : Fin k) : ℤ :=
  (t * modulus r * qHatInv (Fin.append q r) (Fin.castAdd m i) : ℤ) / q i

/-- The numerator `[t R [ŝᵢ⁻¹]_{qᵢ}]_{qᵢ}` of the fractional part of HPS's scale-and-round into
the basis `r`. -/
def hpsBasisFrac (q : Fin k → ℕ) (r : Fin m → ℕ) (t : ℕ) (i : Fin k) : ℤ :=
  (t * modulus r * qHatInv (Fin.append q r) (Fin.castAdd m i) : ℤ) % q i

/-- The coefficient `t (R / rⱼ) [ŝ_{rⱼ}⁻¹]_{rⱼ}` of the residue modulo `rⱼ` itself in HPS's
scale-and-round into the basis `r`. -/
def hpsBasisOwn (q : Fin k → ℕ) (r : Fin m → ℕ) (t : ℕ) (j : Fin m) : ℤ :=
  (t * qHat r j * qHatInv (Fin.append q r) (Fin.natAdd k j) : ℤ)

/-- The product of the joint basis `q, r` is `Q R`. -/
theorem modulus_append (q : Fin k → ℕ) (r : Fin m → ℕ) :
    modulus (Fin.append q r) = modulus q * modulus r := by
  simp [modulus, Fin.prod_univ_add]

/-- HPS's scale-and-round into another basis, as BFV's multiplication uses it: for residues of
`x` modulo `q` and `r` (pairwise coprime together), the rounding of `t x / Q` is
`∑ᵢ xᵢ Iᵢ + x_{rⱼ} Oⱼ + ⌊∑ᵢ xᵢ Fᵢ / qᵢ + 1/2⌋` modulo `rⱼ`, with `Iᵢ = hpsBasisInt`,
`Fᵢ = hpsBasisFrac` and `Oⱼ = hpsBasisOwn`. Any `x` with these residues gives the same value. -/
theorem scaleRound_hpsBasis {q : Fin k → ℕ} {r : Fin m → ℕ} (hq : ∀ i, 0 < Fin.append q r i)
    (hcop : Pairwise (Function.onFun Nat.Coprime (Fin.append q r))) (t : ℕ) (x : ℤ)
    (j : Fin m) :
    scaleRound (modulus q) t x ≡
      ∑ i, (x % q i) * hpsBasisInt q r t i + (x % r j) * hpsBasisOwn q r t j +
        ⌊∑ i, ((x % q i * hpsBasisFrac q r t i : ℤ) : ℚ) / q i + 1 / 2⌋ [ZMOD r j] := by
  -- In the joint basis `s`, `∑ᵤ xᵤ wᵤ ŝᵤ = x + Q R v`. Times `t / Q`, the term of `qᵢ` is
  -- `xᵢ Iᵢ + xᵢ Fᵢ / qᵢ`, the term of `r_l` is the integer `x_l O_l`, and `Q R v` gives `t R v`.
  -- Modulo `rⱼ`, `t R v` and the terms of `r_l` for `l ≠ j` vanish (`rⱼ ∣ R / r_l`).
  set s := Fin.append q r
  set Q := modulus q
  set R := modulus r
  have hqpos : ∀ i, 0 < q i := fun i => by simpa [s] using hq (Fin.castAdd m i)
  have hrpos : ∀ l, 0 < r l := fun l => by simpa [s] using hq (Fin.natAdd k l)
  have hQ : 0 < Q := Finset.prod_pos fun i _ => hqpos i
  have hQq : (0 : ℚ) < Q := by exact_mod_cast hQ
  have hP : (modulus s : ℚ) = Q * R := by exact_mod_cast modulus_append q r
  obtain ⟨v, hv⟩ : (modulus s : ℤ) ∣ ∑ u, (x % s u) * qHatInv s u * qHat s u - x :=
    Int.ModEq.dvd (sum_residues_mul_qHatInv_modEq hq hcop x).symm
  have hhat : ∀ u, (qHat s u : ℚ) * s u = Q * R := fun u => by
    rw [← hP]; exact_mod_cast qHat_mul s u
  have htermQ : ∀ i, (t : ℚ) * (((x % s (Fin.castAdd m i)) * qHatInv s (Fin.castAdd m i) *
      qHat s (Fin.castAdd m i) : ℤ) : ℚ) / Q =
      (((x % q i) * hpsBasisInt q r t i : ℤ) : ℚ) +
        ((x % q i * hpsBasisFrac q r t i : ℤ) : ℚ) / q i := by
    intro i
    have hs : s (Fin.castAdd m i) = q i := by simp [s]
    have hqi : (q i : ℚ) ≠ 0 := by exact_mod_cast (hqpos i).ne'
    have hh := hhat (Fin.castAdd m i)
    rw [hs] at hh ⊢
    have hsplit : ((t * R * qHatInv s (Fin.castAdd m i) : ℤ) : ℚ) =
        q i * (hpsBasisInt q r t i : ℚ) + (hpsBasisFrac q r t i : ℚ) := by
      have := Int.mul_ediv_add_emod ((t * R * qHatInv s (Fin.castAdd m i) : ℤ)) (q i)
      simp only [hpsBasisInt, hpsBasisFrac]
      exact_mod_cast this.symm
    have hhatq : (qHat s (Fin.castAdd m i) : ℚ) = Q * R / q i := by
      rw [← hh]; field_simp
    push_cast at hsplit ⊢
    rw [hhatq]
    have h1 : (t : ℚ) * ((x % q i : ℤ) * qHatInv s (Fin.castAdd m i) * (Q * R / q i)) / Q =
        ((x % q i : ℤ) : ℚ) * (t * R * qHatInv s (Fin.castAdd m i)) / q i := by
      field_simp
    rw [h1, hsplit]
    field_simp
  have htermR : ∀ l, (t : ℚ) * (((x % s (Fin.natAdd k l)) * qHatInv s (Fin.natAdd k l) *
      qHat s (Fin.natAdd k l) : ℤ) : ℚ) / Q = (((x % r l) * hpsBasisOwn q r t l : ℤ) : ℚ) := by
    intro l
    have hs : s (Fin.natAdd k l) = r l := by simp [s]
    have hrl : (r l : ℚ) ≠ 0 := by exact_mod_cast (hrpos l).ne'
    have hh := hhat (Fin.natAdd k l)
    rw [hs] at hh ⊢
    have hRl : (qHat r l : ℚ) * r l = R := by exact_mod_cast qHat_mul r l
    have hhatr : (qHat s (Fin.natAdd k l) : ℚ) = Q * qHat r l := by
      apply mul_right_cancel₀ hrl; rw [hh, mul_assoc, hRl]
    simp only [hpsBasisOwn]
    push_cast
    rw [hhatr]
    field_simp
    ring
  have hsum : (t : ℚ) * ((∑ u, (x % s u) * qHatInv s u * qHat s u : ℤ) : ℚ) / Q =
      ∑ i, ((((x % q i) * hpsBasisInt q r t i : ℤ) : ℚ) +
        ((x % q i * hpsBasisFrac q r t i : ℤ) : ℚ) / q i) +
      ∑ l, (((x % r l) * hpsBasisOwn q r t l : ℤ) : ℚ) := by
    rw [← Finset.sum_congr rfl fun i _ => htermQ i, ← Finset.sum_congr rfl fun l _ => htermR l]
    rw [Int.cast_sum, Fin.sum_univ_add, mul_add, add_div, Finset.mul_sum, Finset.mul_sum]
    simp only [div_eq_mul_inv, Finset.sum_mul]
  have hS : ((∑ u, (x % s u) * qHatInv s u * qHat s u : ℤ) : ℚ) = (x : ℚ) + Q * R * v := by
    have : (∑ u, (x % s u) * qHatInv s u * qHat s u : ℤ) = x + modulus s * v := by linarith
    rw [this]; push_cast; rw [hP]
  rw [hS, Finset.sum_add_distrib] at hsum
  have hsplitQ : (t : ℚ) * ((x : ℚ) + Q * R * v) / Q = t * x / Q + t * R * v := by
    field_simp
  rw [hsplitQ] at hsum
  have hrat : (t : ℚ) * x / Q + 1 / 2 =
      ((∑ i, (x % q i) * hpsBasisInt q r t i + ∑ l, (x % r l) * hpsBasisOwn q r t l -
        t * R * v : ℤ) : ℚ) +
        (∑ i, ((x % q i * hpsBasisFrac q r t i : ℤ) : ℚ) / q i + 1 / 2) := by
    push_cast at hsum ⊢
    linarith
  rw [scaleRound_eq_floor hQ, hrat, Int.floor_intCast_add]
  -- Modulo `rⱼ`: drop `t R v` and the terms of `r_l`, `l ≠ j`.
  have hRj : (r j : ℤ) ∣ R := by
    exact_mod_cast Finset.dvd_prod_of_mem r (Finset.mem_univ j)
  have hother : (r j : ℤ) ∣ ∑ l ∈ Finset.univ.erase j, (x % r l) * hpsBasisOwn q r t l :=
    Finset.dvd_sum fun l hl => by
      refine Dvd.dvd.mul_left ?_ _
      simp only [hpsBasisOwn]
      have h := Int.natCast_dvd_natCast.2 (dvd_qHat r (Finset.ne_of_mem_erase hl))
      exact (h.mul_left _).mul_right _
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j)]
  obtain ⟨a, ha⟩ := hother
  obtain ⟨b, hb⟩ := hRj
  refine Int.modEq_iff_dvd.2 ⟨-(a - t * b * v), ?_⟩
  rw [ha, hb]; ring

end Basis
