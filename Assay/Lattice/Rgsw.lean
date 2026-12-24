/-
  Assay - machine-checked cryptographic reference specifications
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/hatter6822/Orbcrypt/blob/main/LICENSE
-/

module

public import Assay.Lattice.Rlwe
import Mathlib.Tactic.Ring

/-!
# RGSW ciphertexts and the external product

An RGSW encryption of `m` with gadget `g_k` holds, for every digit position `k`, two RLWE
ciphertexts: one whose phase is `e_(0,k) - m g_k s` (the gadget multiple added to the mask) and
one whose phase is `e_(1,k) + m g_k` (added to the body), as OpenFHE's `RGSWEncrypt` builds them.
The external product decomposes an RLWE ciphertext `(a, b)` into digits `a_k`, `b_k` with
`∑ a_k g_k = a - δ_a` and `∑ b_k g_k = b - δ_b` and sums the rows weighted by the digits.

*Noise of the external product* (`phaseOf_extProd`), exact: the phase is
`m · phase + ∑ (a_k e_(0,k) + b_k e_(1,k)) - m (δ_b - δ_a s)`. Approximate decomposition (the
lowest digit dropped) is the index set without that digit, with `δ` the dropped digit.

*CMUX* (`phaseOf_cmux`): `c_0 + C ⊡ (c_1 - c_0)` has phase `phase c_0 + m (phase c_1 - phase c_0)`
plus the external product's noise; for `m ∈ {0, 1}` it selects `c_0` or `c_1`.

*Coefficient-wise decomposition* (`sum_mul_algebraMap_eq`): digits read coefficient by
coefficient, with constant gadget values, recompose the ring element when every coefficient's
digits do, which links per-coefficient decompositions such as `Assay.Lattice.gadget_approx` to
the hypotheses here.
-/

@[expose] public section

namespace Assay.Lattice

open Polynomial Finset

namespace RlweCiphertext

variable {R : Type*} [CommRing R] {n : ℕ}

/-- Multiplying both parts by a ring element. -/
noncomputable def scale (r : Negacyclic R n) (c : RlweCiphertext R n) : RlweCiphertext R n := (r * c.1, r * c.2)

/-- Scaling multiplies the phase. -/
theorem phaseOf_scale (s r : Negacyclic R n) (c : RlweCiphertext R n) :
    phaseOf s (scale r c) = r * phaseOf s c := phaseOf_mul s r c

/-- The zero ciphertext has phase zero. -/
theorem phaseOf_zero (s : Negacyclic R n) : phaseOf s (0 : RlweCiphertext R n) = 0 := by
  simp [phaseOf]

/-- The phase of a finite sum is the sum of the phases. -/
theorem phaseOf_sum {ι : Type*} (s : Negacyclic R n) (t : Finset ι) (c : ι → RlweCiphertext R n) :
    phaseOf s (∑ k ∈ t, c k) = ∑ k ∈ t, phaseOf s (c k) := by
  classical
  induction t using Finset.induction_on with
  | empty => simp [phaseOf_zero]
  | insert k t hk ih => rw [sum_insert hk, sum_insert hk, phaseOf_add, ih]

end RlweCiphertext

/-- An RGSW ciphertext over the digit positions `ι`: the rows for the mask's digits and the rows
for the body's digits. -/
structure RgswCiphertext (R : Type*) [CommRing R] (n : ℕ) (ι : Type*) where
  /-- The rows the mask's digits weight: phase `e - m g_k s`. -/
  maskRow : ι → RlweCiphertext R n
  /-- The rows the body's digits weight: phase `e + m g_k`. -/
  bodyRow : ι → RlweCiphertext R n

namespace RgswCiphertext

variable {R : Type*} [CommRing R] {n : ℕ} {ι : Type*}

open RlweCiphertext

/-- `C` encrypts `m` under `s` with gadget `g` and row errors `e₀`, `e₁`. -/
def Encrypts (s m : Negacyclic R n) (g e₀ e₁ : ι → Negacyclic R n) (C : RgswCiphertext R n ι) :
    Prop :=
  ∀ k, phaseOf s (C.maskRow k) = e₀ k - m * g k * s ∧ phaseOf s (C.bodyRow k) = e₁ k + m * g k

/-- The external product with the digits `da` of the mask and `db` of the body, over the digit
positions `t`. -/
noncomputable def extProd (C : RgswCiphertext R n ι) (t : Finset ι) (da db : ι → Negacyclic R n) :
    RlweCiphertext R n :=
  ∑ k ∈ t, (scale (da k) (C.maskRow k) + scale (db k) (C.bodyRow k))

/-- The noise of the external product, exactly: `m` times the input's phase, plus the digits
times the row errors, minus `m` times the decomposition error's phase. -/
theorem phaseOf_extProd {s m : Negacyclic R n} {g e₀ e₁ : ι → Negacyclic R n}
    {C : RgswCiphertext R n ι} (hC : C.Encrypts s m g e₀ e₁) (t : Finset ι)
    {c : RlweCiphertext R n} {da db : ι → Negacyclic R n} {δa δb : Negacyclic R n}
    (ha : ∑ k ∈ t, da k * g k = c.1 - δa) (hb : ∑ k ∈ t, db k * g k = c.2 - δb) :
    phaseOf s (C.extProd t da db) =
      m * phaseOf s c + ∑ k ∈ t, (da k * e₀ k + db k * e₁ k) - m * (δb - δa * s) := by
  -- Phase of each term, then collect `∑ da g` and `∑ db g`.
  have hc1 : c.1 = ∑ k ∈ t, da k * g k + δa := by rw [ha]; ring
  have hc2 : c.2 = ∑ k ∈ t, db k * g k + δb := by rw [hb]; ring
  have key : ∑ k ∈ t, (da k * (e₀ k - m * g k * s) + db k * (e₁ k + m * g k)) =
      ∑ k ∈ t, (da k * e₀ k + db k * e₁ k) + m * ∑ k ∈ t, db k * g k -
        m * (∑ k ∈ t, da k * g k) * s := by
    rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib,
      ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun k _ => by ring
  rw [extProd, phaseOf_sum]
  simp only [phaseOf_add, phaseOf_scale, (hC _).1, (hC _).2]
  rw [key, phaseOf, hc1, hc2]
  ring

/-- CMUX: `c₀ + C ⊡ (c₁ - c₀)`, with `da`, `db` the digits of `c₁ - c₀`. -/
noncomputable def cmux (C : RgswCiphertext R n ι) (t : Finset ι) (da db : ι → Negacyclic R n)
    (c₀ : RlweCiphertext R n) : RlweCiphertext R n :=
  c₀ + C.extProd t da db

/-- The phase of a CMUX: `phase c₀ + m (phase c₁ - phase c₀)` plus the external product's noise.
For `m = 0` it is `c₀`'s phase, for `m = 1` it is `c₁`'s, up to that noise. -/
theorem phaseOf_cmux {s m : Negacyclic R n} {g e₀ e₁ : ι → Negacyclic R n}
    {C : RgswCiphertext R n ι} (hC : C.Encrypts s m g e₀ e₁) (t : Finset ι)
    {c₀ c₁ : RlweCiphertext R n} {da db : ι → Negacyclic R n} {δa δb : Negacyclic R n}
    (ha : ∑ k ∈ t, da k * g k = (c₁ - c₀).1 - δa) (hb : ∑ k ∈ t, db k * g k = (c₁ - c₀).2 - δb) :
    phaseOf s (C.cmux t da db c₀) =
      phaseOf s c₀ + m * (phaseOf s c₁ - phaseOf s c₀) +
        ∑ k ∈ t, (da k * e₀ k + db k * e₁ k) - m * (δb - δa * s) := by
  rw [cmux, phaseOf_add, phaseOf_extProd hC t ha hb, phaseOf_sub]
  ring

end RgswCiphertext

namespace Negacyclic

variable {R : Type*} [CommRing R] {n : ℕ} [Nontrivial R] [NeZero n] {ι : Type*}

/-- Elements with the same coefficients are equal. -/
theorem ext_coeffs {f g : Negacyclic R n} (h : coeffs f = coeffs g) : f = g :=
  basis.repr.injective (Finsupp.ext fun k => congrFun h k)

/-- Coefficients of a sum of elements times constants. -/
theorem coeffs_sum_mul_algebraMap (t : Finset ι) (d : ι → Negacyclic R n) (G : ι → R) (i : Fin n) :
    coeffs (∑ k ∈ t, d k * algebraMap R (Negacyclic R n) (G k)) i =
      ∑ k ∈ t, coeffs (d k) i * G k := by
  simp only [coeffs, mul_comm (d _), ← Algebra.smul_def, map_sum, map_smul,
    Finsupp.finsetSum_apply, Finsupp.smul_apply, smul_eq_mul, mul_comm (G _)]

/-- Digits read coefficient by coefficient recompose the element when every coefficient's digits
do: `∑ d_k G_k = a - δ` in the ring from the same equation on each coefficient. -/
theorem sum_mul_algebraMap_eq (t : Finset ι) (d : ι → Negacyclic R n) (G : ι → R)
    {a δ : Negacyclic R n} (h : ∀ i, ∑ k ∈ t, coeffs (d k) i * G k = coeffs a i - coeffs δ i) :
    ∑ k ∈ t, d k * algebraMap R (Negacyclic R n) (G k) = a - δ := by
  refine ext_coeffs (funext fun i => ?_)
  rw [coeffs_sum_mul_algebraMap, h, coeffs_sub, Pi.sub_apply]

end Negacyclic

end Assay.Lattice
