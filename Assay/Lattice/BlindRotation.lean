/-
  Assay - machine-checked cryptographic reference specifications
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/hatter6822/Orbcrypt/blob/main/LICENSE
-/

module

public import Assay.Lattice.Rgsw
import Mathlib.Tactic.Ring

/-!
# Blind rotation

CGGI bootstrapping rotates an RLWE accumulator by `X^(∑ x_i s_i)`, one LWE coefficient at a
time, without knowing the secret `s`. With a ternary secret each step is a two-key CMUX
(`ternaryStep`): the RGSW keys encrypt `[s_i = 1]` and `[s_i = -1]`, and the accumulator gains
`(X^(x_i) - 1)` times the external product with the first and `(X^(-x_i) - 1)` times the one
with the second.

*Integer powers of `X`* (`Negacyclic.rootZPow`): `X^k` for `k : ℤ`, through `X^(2n) = 1`;
`rootZPow_add` and `prod_rootZPow` turn products of rotations into a rotation by the sum, and
`rootZPow_eq_of_intCast_eq` says the rotation depends only on the exponent modulo `2n`.

*The ternary step* (`ternary_factor`, `phaseOf_ternaryStep`): for a ternary `s` the factor
`1 + (X^x - 1)[s = 1] + (X^(-x) - 1)[s = -1]` is `X^(x s)`, so the step's phase is `X^(x s)`
times the accumulator's phase, plus the two external products' noise.

*Chains of steps* (`phaseOf_stepChain`, `phaseOf_blindRotate`): steps that multiply the phase by
`μ_k` and add `e_k` compose to `(∏ μ_k) φ + ∑_k (∏_(j > k) μ_j) e_k`; for ternary steps the
product is the rotation `X^(∑ x_k s_k)`.

*Extraction* (`coeffs_rootZPow_mul_zero`, `phaseOf_sampleExtract_blindRotate`): coefficient `0`
of `X^m t` reads the test polynomial `t` at `-m`, negated across the wrap, so the LWE sample
extracted from the rotated accumulator has phase `t` looked up at `-∑ x_k s_k`, plus the
noise's constant coefficient. `decode_sampleExtract_blindRotate` is gate correctness: under
`decode_encode_add`'s noise threshold, the sample decrypts to the test polynomial's message.
-/

@[expose] public section

namespace Assay.Lattice

open Polynomial Finset

namespace Negacyclic

variable {R : Type*} [CommRing R] {n : ℕ}

/-- `X^(2n) = 1`. -/
theorem root_pow_two_mul : (AdjoinRoot.root (X ^ n + 1 : R[X])) ^ (2 * n) = 1 := by
  rw [two_mul, pow_add, root_pow_self]; ring

/-- Powers of `X` depend only on the exponent modulo `2n`. -/
theorem root_pow_mod (m : ℕ) :
    (AdjoinRoot.root (X ^ n + 1 : R[X])) ^ (m % (2 * n)) =
      (AdjoinRoot.root (X ^ n + 1 : R[X])) ^ m := by
  conv_rhs => rw [← Nat.mod_add_div m (2 * n), pow_add, pow_mul, root_pow_two_mul, one_pow,
    mul_one]

/-- `X^k` for an integer `k`: `X` to the representative of `k` in `[0, 2n)`. -/
noncomputable def rootZPow (n : ℕ) (k : ℤ) : Negacyclic R n :=
  (AdjoinRoot.root (X ^ n + 1 : R[X])) ^ (k % (2 * n : ℤ)).toNat

variable [NeZero n]

/-- `X^(a + b) = X^a X^b`. -/
theorem rootZPow_add (a b : ℤ) :
    (rootZPow n (a + b) : Negacyclic R n) = rootZPow n a * rootZPow n b := by
  -- Both exponents are congruent modulo `2n`, and the left one is reduced.
  have hM : (0 : ℤ) < 2 * n := by have := NeZero.pos n; omega
  have h0 : ∀ z : ℤ, 0 ≤ z % (2 * n : ℤ) := fun z => Int.emod_nonneg _ hM.ne'
  rw [rootZPow, rootZPow, rootZPow, ← pow_add, ← root_pow_mod (_ + _)]
  congr 1
  apply Nat.cast_injective (R := ℤ)
  push_cast
  rw [Int.toNat_of_nonneg (h0 _), Int.toNat_of_nonneg (h0 _), Int.toNat_of_nonneg (h0 _),
    ← Int.add_emod]

omit [NeZero n] in
/-- `X^0 = 1`. -/
theorem rootZPow_zero : (rootZPow n 0 : Negacyclic R n) = 1 := by
  simp [rootZPow]

omit [NeZero n] in
/-- A rotation depends only on its exponent modulo `2n`. -/
theorem rootZPow_eq_of_intCast_eq {a b : ℤ} (h : (a : ZMod (2 * n)) = b) :
    (rootZPow n a : Negacyclic R n) = rootZPow n b := by
  rw [ZMod.intCast_eq_intCast_iff'] at h
  simp only [rootZPow]
  push_cast at h
  rw [h]

/-- A product of rotations is the rotation by the sum. -/
theorem prod_rootZPow {ι : Type*} (t : Finset ι) (f : ι → ℤ) :
    ∏ k ∈ t, (rootZPow n (f k) : Negacyclic R n) = rootZPow n (∑ k ∈ t, f k) := by
  classical
  induction t using Finset.induction_on with
  | empty => simp [rootZPow_zero]
  | insert a t ha ih => rw [prod_insert ha, sum_insert ha, ih, rootZPow_add]

omit [NeZero n] in
/-- For `x < 2n`, `X^x` is the rotation by `x` and `X^((2n - x) mod 2n)` the rotation by `-x`. -/
theorem rootZPow_natCast {x : ℕ} (hx : x < 2 * n) :
    (rootZPow n x : Negacyclic R n) = (AdjoinRoot.root (X ^ n + 1 : R[X])) ^ x := by
  rw [rootZPow, Int.emod_eq_of_lt (by omega) (by omega)]; rfl

omit [NeZero n] in
/-- `X^((2n - x) mod 2n)` is the rotation by `-x`. -/
theorem rootZPow_neg_natCast {x : ℕ} (hx : x < 2 * n) :
    (rootZPow n (-x) : Negacyclic R n) =
      (AdjoinRoot.root (X ^ n + 1 : R[X])) ^ ((2 * n - x) % (2 * n)) := by
  rw [rootZPow]
  congr 1
  by_cases h0 : x = 0
  · subst h0; simp
  · have : (-(x : ℤ)) % (2 * n : ℤ) = ((2 * n - x : ℕ) : ℤ) := by
      rw [show (-(x : ℤ)) = ((2 * n - x : ℕ) : ℤ) + (-1) * (2 * n : ℤ) by push_cast [hx.le]; ring,
        Int.add_mul_emod_self_right, Int.emod_eq_of_lt (by omega) (by push_cast [hx.le]; omega)]
    rw [this, Int.toNat_natCast, Nat.mod_eq_of_lt (by omega)]

omit [NeZero n] in
/-- The ternary CMUX factor: for `s ∈ {0, 1, -1}` and `x < 2n`,
`1 + (X^x - 1)[s = 1] + (X^(-x) - 1)[s = -1] = X^(x s)`. -/
theorem ternary_factor {x : ℕ} (hx : x < 2 * n) {s : ℤ} (hs : s = 0 ∨ s = 1 ∨ s = -1) :
    1 + ((AdjoinRoot.root (X ^ n + 1 : R[X])) ^ x - 1) * (if s = 1 then 1 else 0) +
        ((AdjoinRoot.root (X ^ n + 1 : R[X])) ^ ((2 * n - x) % (2 * n)) - 1) *
          (if s = -1 then 1 else 0) =
      (rootZPow n (x * s) : Negacyclic R n) := by
  rcases hs with rfl | rfl | rfl
  · simp [rootZPow_zero]
  · simp [rootZPow_natCast hx]
  · simp [rootZPow_neg_natCast hx]

section Extraction

variable [Nontrivial R]

/-- Coefficient `0` of `X^m t` for `m < n`: `t_0` for `m = 0`, else `-t_(n - m)`. -/
theorem coeffs_root_pow_mul_zero {m : ℕ} (hm : m < n) (t : Negacyclic R n) :
    coeffs ((AdjoinRoot.root (X ^ n + 1 : R[X])) ^ m * t) ⟨0, NeZero.pos n⟩ =
      if h : m = 0 then coeffs t ⟨0, NeZero.pos n⟩ else -coeffs t ⟨n - m, by omega⟩ := by
  rw [coeffs_mul, sum_eq_single ⟨m, hm⟩]
  · simp only [coeffs_root_pow (show m < 2 * n by omega), ite_true]
    split_ifs with h0
    · subst h0
      rw [sum_eq_single ⟨0, NeZero.pos n⟩]
      · simp
      · intro j _ hj
        have hjv : (j : ℕ) ≠ 0 := fun h => hj (Fin.ext h)
        have := j.isLt
        have hj0 : j ≠ 0 := fun h => hjv (by simp [h])
        simp [hj0, show (j : ℕ) ≠ n by omega]
      · simp
    · rw [sum_eq_single ⟨n - m, by omega⟩]
      · have hn := NeZero.ne n
        simp [hn, show m + (n - m) = n by omega]
      · intro j _ hj
        have : (j : ℕ) ≠ n - m := fun h => hj (Fin.ext h)
        have := j.isLt
        simp [h0, show m + (j : ℕ) ≠ n by omega]
      · simp
  · intro i _ hi
    have : m ≠ (i : ℕ) := fun h => hi (Fin.ext h.symm)
    simp [coeffs_root_pow (show m < 2 * n by omega), this, show m ≠ (i : ℕ) + n by omega]
  · simp
/-- The constant coefficient of `X^m t`: `t` read at `-m`, that is at `(n - m mod n) mod n`, negated
when the read crosses the wrap `X^n = -1` (for `m < n` unless `m = 0`, for `n ≤ m < 2n` only when
`m = n`). -/
noncomputable def rotatedConstant (t : Negacyclic R n) (m : ℕ) : R :=
  (if (m < n ↔ m % n = 0) then 1 else -1) * coeffs t ⟨(n - m % n) % n, Nat.mod_lt _ (NeZero.pos n)⟩

/-- Coefficient `0` of `X^m t` for `m < 2n` is `rotatedConstant t m`. -/
theorem coeffs_root_pow_mul_zero_eq {m : ℕ} (hm : m < 2 * n) (t : Negacyclic R n) :
    coeffs ((AdjoinRoot.root (X ^ n + 1 : R[X])) ^ m * t) ⟨0, NeZero.pos n⟩ =
      rotatedConstant t m := by
  -- Below `n` this is `coeffs_root_pow_mul_zero`; above, `X^m = -X^(m - n)`.
  have hn := NeZero.pos n
  by_cases hlt : m < n
  · rw [coeffs_root_pow_mul_zero hlt, rotatedConstant]
    simp only [Nat.mod_eq_of_lt hlt]
    by_cases h0 : m = 0
    · subst h0; simp [hn.ne']
    · simp [h0, hlt, Nat.mod_eq_of_lt (show n - m < n by omega)]
  · have hmn : m % n = m - n := by
      rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
    have hneg : ∀ f : Negacyclic R n, coeffs (-f) ⟨0, hn⟩ = -coeffs f ⟨0, hn⟩ := fun f => by
      simp [coeffs]
    rw [rotatedConstant]
    simp only [hmn]
    rw [show (AdjoinRoot.root (X ^ n + 1 : R[X])) ^ m =
        -(AdjoinRoot.root (X ^ n + 1 : R[X])) ^ (m - n) by
      rw [← root_pow_add_self, Nat.sub_add_cancel (by omega)], neg_mul, hneg,
      coeffs_root_pow_mul_zero (show m - n < n by omega)]
    by_cases h0 : m - n = 0
    · simp [h0, hlt]
    · simp [h0, hlt, Nat.mod_eq_of_lt (show n - (m - n) < n by omega)]

/-- Coefficient `0` of `X^k t` for an integer `k` is `rotatedConstant t` at `k mod 2n`. -/
theorem coeffs_rootZPow_mul_zero (k : ℤ) (t : Negacyclic R n) :
    coeffs (rootZPow n k * t) ⟨0, NeZero.pos n⟩ = rotatedConstant t (k % (2 * n : ℤ)).toNat := by
  have hM : (0 : ℤ) < 2 * n := by have := NeZero.pos n; omega
  exact coeffs_root_pow_mul_zero_eq (by
    have := Int.emod_lt_of_pos k hM
    have := Int.emod_nonneg k hM.ne'
    omega) t

end Extraction

end Negacyclic

section Chain

variable {R : Type*} [CommRing R] {n : ℕ}

/-- The ciphertexts a chain of steps passes through: `c` after the first `k` steps `f 0, …,
f (k - 1)`. -/
def stepChain {α : Type*} (f : ℕ → α → α) (c : α) : ℕ → α
  | 0 => c
  | k + 1 => f k (stepChain f c k)

/-- Steps that multiply the phase by `μ k` and add `e k` (which may depend on the ciphertext)
compose: after `L` steps the phase is `(∏ μ_k) φ + ∑_k (∏_(k < j < L) μ_j) e_k`, each `e_k` taken
at the ciphertext step `k` saw. -/
theorem phaseOf_stepChain (s : Negacyclic R n) {f : ℕ → RlweCiphertext R n → RlweCiphertext R n}
    {μ : ℕ → Negacyclic R n} {e : ℕ → RlweCiphertext R n → Negacyclic R n}
    (hf : ∀ k c, RlweCiphertext.phaseOf s (f k c) = μ k * RlweCiphertext.phaseOf s c + e k c)
    (c : RlweCiphertext R n) (L : ℕ) :
    RlweCiphertext.phaseOf s (stepChain f c L) =
      (∏ k ∈ range L, μ k) * RlweCiphertext.phaseOf s c +
        ∑ k ∈ range L, (∏ j ∈ Ico (k + 1) L, μ j) * e k (stepChain f c k) := by
  -- Induction on `L`: the new step multiplies everything so far by `μ L`.
  induction L with
  | zero => simp [stepChain]
  | succ L ih =>
    have hsum : ∑ k ∈ range L, (∏ j ∈ Ico (k + 1) (L + 1), μ j) * e k (stepChain f c k) =
        μ L * ∑ k ∈ range L, (∏ j ∈ Ico (k + 1) L, μ j) * e k (stepChain f c k) := by
      rw [mul_sum]
      refine sum_congr rfl fun k hk => ?_
      rw [prod_Ico_succ_top (by simp at hk; omega)]
      ring
    rw [stepChain, hf, ih, prod_range_succ, sum_range_succ, hsum, Ico_self, prod_empty]
    ring

end Chain

namespace RgswCiphertext

variable {R : Type*} [CommRing R] {n : ℕ} {ι : Type*}

/-- One ternary blind-rotation step on the accumulator `c`, with the LWE coefficient `x` and the
keys `C₁` (for `s = 1`) and `C₂` (for `s = -1`): `c + (X^x - 1) (C₁ ⊡ c) + (X^(-x) - 1) (C₂ ⊡ c)`,
with `da`, `db` the digits of `c`. -/
noncomputable def ternaryStep (C₁ C₂ : RgswCiphertext R n ι) (t : Finset ι)
    (da db : ι → Negacyclic R n) (x : ℕ) (c : RlweCiphertext R n) : RlweCiphertext R n :=
  c + RlweCiphertext.scale ((AdjoinRoot.root (X ^ n + 1 : R[X])) ^ x - 1) (C₁.extProd t da db) +
    RlweCiphertext.scale ((AdjoinRoot.root (X ^ n + 1 : R[X])) ^ ((2 * n - x) % (2 * n)) - 1)
      (C₂.extProd t da db)

/-- The noise a ternary step adds: `(X^x - 1)` and `(X^(-x) - 1)` times the external products'
noise. -/
noncomputable def ternaryNoise (s m₁ m₂ : Negacyclic R n) (e₀ e₁ e₀' e₁' : ι → Negacyclic R n)
    (t : Finset ι) (da db : ι → Negacyclic R n) (δa δb : Negacyclic R n) (x : ℕ) :
    Negacyclic R n :=
  ((AdjoinRoot.root (X ^ n + 1 : R[X])) ^ x - 1) *
      (∑ k ∈ t, (da k * e₀ k + db k * e₁ k) - m₁ * (δb - δa * s)) +
    ((AdjoinRoot.root (X ^ n + 1 : R[X])) ^ ((2 * n - x) % (2 * n)) - 1) *
      (∑ k ∈ t, (da k * e₀' k + db k * e₁' k) - m₂ * (δb - δa * s))

/-- The phase of a ternary step: for keys encrypting `[s_i = 1]` and `[s_i = -1]`, `X^(x s_i)`
times the accumulator's phase, plus `ternaryNoise`. -/
theorem phaseOf_ternaryStep {s : Negacyclic R n} {si : ℤ} (hsi : si = 0 ∨ si = 1 ∨ si = -1)
    {g e₀ e₁ e₀' e₁' : ι → Negacyclic R n} {C₁ C₂ : RgswCiphertext R n ι}
    (hC₁ : C₁.Encrypts s (if si = 1 then 1 else 0) g e₀ e₁)
    (hC₂ : C₂.Encrypts s (if si = -1 then 1 else 0) g e₀' e₁') (t : Finset ι)
    {c : RlweCiphertext R n} {da db : ι → Negacyclic R n} {δa δb : Negacyclic R n}
    (ha : ∑ k ∈ t, da k * g k = c.1 - δa) (hb : ∑ k ∈ t, db k * g k = c.2 - δb)
    {x : ℕ} (hx : x < 2 * n) :
    RlweCiphertext.phaseOf s (ternaryStep C₁ C₂ t da db x c) =
      Negacyclic.rootZPow n (x * si) * RlweCiphertext.phaseOf s c +
        ternaryNoise s (if si = 1 then 1 else 0) (if si = -1 then 1 else 0) e₀ e₁ e₀' e₁' t da db
          δa δb x := by
  rw [ternaryStep, RlweCiphertext.phaseOf_add, RlweCiphertext.phaseOf_add,
    RlweCiphertext.phaseOf_scale, RlweCiphertext.phaseOf_scale, phaseOf_extProd hC₁ t ha hb,
    phaseOf_extProd hC₂ t ha hb, ← Negacyclic.ternary_factor hx hsi, ternaryNoise]
  ring

end RgswCiphertext

section BlindRotation

variable {R : Type*} [CommRing R] {n : ℕ} [NeZero n]

/-- Blind rotation: steps that rotate the phase by `X^(x_k s_k)` and add `e_k` compose to the
rotation by `X^(∑ x_k s_k)`, each `e_k` rotated by the steps after it. -/
theorem phaseOf_blindRotate (s : Negacyclic R n) {f : ℕ → RlweCiphertext R n → RlweCiphertext R n}
    {x : ℕ → ℕ} {si : ℕ → ℤ} {e : ℕ → RlweCiphertext R n → Negacyclic R n}
    (hf : ∀ k c, RlweCiphertext.phaseOf s (f k c) =
      Negacyclic.rootZPow n (x k * si k) * RlweCiphertext.phaseOf s c + e k c)
    (c : RlweCiphertext R n) (L : ℕ) :
    RlweCiphertext.phaseOf s (stepChain f c L) =
      Negacyclic.rootZPow n (∑ k ∈ range L, (x k : ℤ) * si k) * RlweCiphertext.phaseOf s c +
        ∑ k ∈ range L, Negacyclic.rootZPow n (∑ j ∈ Ico (k + 1) L, (x j : ℤ) * si j) *
          e k (stepChain f c k) := by
  rw [phaseOf_stepChain s hf, Negacyclic.prod_rootZPow]
  simp only [Negacyclic.prod_rootZPow]

/-- The bootstrapped LWE sample: the constant coefficient extracted from the rotated accumulator
has phase `rotatedConstant` of the initial phase (the test polynomial) at `∑ x_k s_k mod 2n`,
plus the constant coefficient of the rotated noise. -/
theorem phaseOf_sampleExtract_blindRotate {q : ℕ} [Nontrivial (ZMod q)]
    (s : Negacyclic (ZMod q) n) {f : ℕ → RlweCiphertext (ZMod q) n → RlweCiphertext (ZMod q) n}
    {x : ℕ → ℕ} {si : ℕ → ℤ} {e : ℕ → RlweCiphertext (ZMod q) n → Negacyclic (ZMod q) n}
    (hf : ∀ k c, RlweCiphertext.phaseOf s (f k c) =
      Negacyclic.rootZPow n (x k * si k) * RlweCiphertext.phaseOf s c + e k c)
    (c : RlweCiphertext (ZMod q) n) (L : ℕ) :
    LweCiphertext.phaseOf (Negacyclic.coeffs s)
        (RlweCiphertext.sampleExtract (stepChain f c L) ⟨0, NeZero.pos n⟩) =
      Negacyclic.rotatedConstant (RlweCiphertext.phaseOf s c)
          ((∑ k ∈ range L, (x k : ℤ) * si k) % (2 * n : ℤ)).toNat +
        Negacyclic.coeffs (∑ k ∈ range L,
          Negacyclic.rootZPow n (∑ j ∈ Ico (k + 1) L, (x j : ℤ) * si j) * e k (stepChain f c k))
          ⟨0, NeZero.pos n⟩ := by
  rw [RlweCiphertext.phaseOf_sampleExtract, phaseOf_blindRotate s hf, Negacyclic.coeffs_add,
    Pi.add_apply, Negacyclic.coeffs_rootZPow_mul_zero]

/-- Gate correctness given a noise bound: when the test polynomial's entry at the rotation is the
encoding `m ⌊q/p⌋` of `m < p` and the rotated noise's constant coefficient is an integer `e`
under `decode_encode_add`'s threshold, the extracted sample decrypts to `m`. -/
theorem decode_sampleExtract_blindRotate {q : ℕ} [NeZero q] [Nontrivial (ZMod q)]
    (s : Negacyclic (ZMod q) n) {f : ℕ → RlweCiphertext (ZMod q) n → RlweCiphertext (ZMod q) n}
    {x : ℕ → ℕ} {si : ℕ → ℤ} {e : ℕ → RlweCiphertext (ZMod q) n → Negacyclic (ZMod q) n}
    (hf : ∀ k c, RlweCiphertext.phaseOf s (f k c) =
      Negacyclic.rootZPow n (x k * si k) * RlweCiphertext.phaseOf s c + e k c)
    (c : RlweCiphertext (ZMod q) n) (L : ℕ) {p m : ℕ} (hm : m < p)
    (htest : Negacyclic.rotatedConstant (RlweCiphertext.phaseOf s c)
      ((∑ k ∈ range L, (x k : ℤ) * si k) % (2 * n : ℤ)).toNat = ((m * (q / p) : ℕ) : ZMod q))
    {ε : ℤ} (hnoise : Negacyclic.coeffs (∑ k ∈ range L,
      Negacyclic.rootZPow n (∑ j ∈ Ico (k + 1) L, (x j : ℤ) * si j) * e k (stepChain f c k))
        ⟨0, NeZero.pos n⟩ = (ε : ZMod q))
    (hε : p * (ε.natAbs + 1) + (p - 1) * (q % p) ≤ p * (q / (2 * p))) :
    decode p (LweCiphertext.phaseOf (Negacyclic.coeffs s)
      (RlweCiphertext.sampleExtract (stepChain f c L) ⟨0, NeZero.pos n⟩)) = m := by
  rw [phaseOf_sampleExtract_blindRotate s hf, htest, hnoise]
  exact decode_encode_add hm hε

end BlindRotation

end Assay.Lattice
