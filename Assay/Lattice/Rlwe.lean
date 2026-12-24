/-
  Assay - machine-checked cryptographic reference specifications
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/hatter6822/Orbcrypt/blob/main/LICENSE
-/

module

public import Assay.Lattice.Lwe
public import Mathlib.RingTheory.AdjoinRoot
import Mathlib.Tactic.Ring

/-!
# RLWE ciphertexts in the negacyclic ring

Ring-LWE works in `R[X]/(X^n + 1)`. Here it is `AdjoinRoot (X^n + 1)` (`Negacyclic R n`), which
is definitionally VCVio's `NegacyclicQuotient R n`, so results transfer to its executable ring
without conversion; this file imports only Mathlib.

* `Negacyclic.coeffs`: coordinates in the basis `1, X, …, X^(n-1)` (`basis_apply`), with
  `X^n = -1` (`root_pow_self`), and the negacyclic product rule (`coeffs_mul`).
* `RlweCiphertext.phaseOf`: the phase `b - a s` of a ciphertext, additive and
  `R[X]/(X^n+1)`-linear (`phaseOf_mul`); encryption puts `μ + e` in the phase
  (`phaseOf_encrypt`).
* *Monomial rotation*: multiplying both parts by `X^m` multiplies the phase by `X^m`
  (`phaseOf_rotate`), the step that blind rotation is built from.
* *Sample extraction*: coefficient `k` of an RLWE phase is the phase of an LWE ciphertext under
  the coefficient vector of `s` (`phaseOf_sampleExtract`), with OpenFHE's mask layout
  `a'_j = a_(k-j)` for `j ≤ k` and `-a_(n+k-j)` otherwise (`extractMask`).
-/

@[expose] public section

namespace Assay.Lattice

open Polynomial Finset

/-- The negacyclic ring `R[X]/(X^n + 1)`. -/
abbrev Negacyclic (R : Type*) [CommRing R] (n : ℕ) := AdjoinRoot (X ^ n + 1 : R[X])

namespace Negacyclic

variable {R : Type*} [CommRing R] {n : ℕ}

/-- `X^n + 1` is monic for `n ≠ 0`. -/
theorem monic_modulus [NeZero n] : (X ^ n + 1 : R[X]).Monic := by
  simpa using monic_X_pow_add_C (1 : R) (NeZero.ne n)

/-- `X^n + 1` has degree `n`. -/
theorem natDegree_modulus [Nontrivial R] [NeZero n] : (X ^ n + 1 : R[X]).natDegree = n := by
  simp

/-- In the negacyclic ring, `X^n = -1`. -/
theorem root_pow_self : (AdjoinRoot.root (X ^ n + 1 : R[X])) ^ n = -1 := by
  have h := AdjoinRoot.mk_self (f := (X ^ n + 1 : R[X]))
  rw [map_add, map_pow, AdjoinRoot.mk_X, map_one] at h
  exact eq_neg_of_add_eq_zero_left h

/-- `X^(m + n) = -X^m`. -/
theorem root_pow_add_self (m : ℕ) :
    (AdjoinRoot.root (X ^ n + 1 : R[X])) ^ (m + n) = -(AdjoinRoot.root (X ^ n + 1 : R[X])) ^ m := by
  rw [pow_add, root_pow_self, mul_neg_one]

variable [Nontrivial R] [NeZero n]

/-- The basis `1, X, …, X^(n-1)` of the negacyclic ring. -/
noncomputable def basis : Module.Basis (Fin n) R (Negacyclic R n) :=
  (AdjoinRoot.powerBasis' monic_modulus).basis.reindex (finCongr natDegree_modulus)

/-- The basis vector `i` is `X^i`. -/
theorem basis_apply (i : Fin n) :
    (basis i : Negacyclic R n) = (AdjoinRoot.root (X ^ n + 1 : R[X])) ^ (i : ℕ) := by
  simp only [basis, Module.Basis.reindex_apply, PowerBasis.basis_eq_pow, AdjoinRoot.powerBasis'_gen]
  rfl

/-- The coefficient vector of an element in the basis `1, X, …, X^(n-1)`. -/
noncomputable def coeffs (f : Negacyclic R n) (k : Fin n) : R := basis.repr f k

/-- Coefficients of a sum. -/
theorem coeffs_add (f g : Negacyclic R n) : coeffs (f + g) = coeffs f + coeffs g := by
  funext k; simp [coeffs]

/-- Coefficients of a difference. -/
theorem coeffs_sub (f g : Negacyclic R n) : coeffs (f - g) = coeffs f - coeffs g := by
  funext k; simp [coeffs]

/-- An element is the sum of its coefficients times the powers of `X`. -/
theorem sum_coeffs (f : Negacyclic R n) :
    ∑ i : Fin n, coeffs f i • (AdjoinRoot.root (X ^ n + 1 : R[X])) ^ (i : ℕ) = f := by
  simp_rw [← basis_apply]
  exact basis.sum_repr f

/-- Coefficient `k` of `X^m` for `m < 2n`: `1` at `m`, `-1` at `m - n` (since `X^n = -1`). -/
theorem coeffs_root_pow {m : ℕ} (hm : m < 2 * n) (k : Fin n) :
    coeffs ((AdjoinRoot.root (X ^ n + 1 : R[X])) ^ m) k =
      if m = k then 1 else if m = k + n then -1 else 0 := by
  by_cases hlt : m < n
  · rw [show (AdjoinRoot.root (X ^ n + 1 : R[X])) ^ m = basis ⟨m, hlt⟩ by rw [basis_apply]]
    simp only [coeffs, Module.Basis.repr_self, Finsupp.single_apply, Fin.ext_iff]
    by_cases hk : m = k
    · simp [hk]
    · simp [hk, show m ≠ k + n by omega]
  · obtain ⟨r, rfl⟩ : ∃ r, m = r + n := ⟨m - n, by omega⟩
    have hr : r < n := by omega
    rw [root_pow_add_self,
      show (AdjoinRoot.root (X ^ n + 1 : R[X])) ^ r = basis ⟨r, hr⟩ by rw [basis_apply]]
    simp only [coeffs, map_neg, Finsupp.coe_neg, Pi.neg_apply, Module.Basis.repr_self,
      Finsupp.single_apply, Fin.ext_iff]
    by_cases hk : r = k
    · simp [hk, NeZero.ne n]
    · simp [hk, show r + n ≠ (k : ℕ) by omega]

/-- The negacyclic product rule: `(f g)_k = ∑ f_i g_j` over `i + j = k`, minus the same sum
over `i + j = k + n`. -/
theorem coeffs_mul (f g : Negacyclic R n) (k : Fin n) :
    coeffs (f * g) k = ∑ i : Fin n, ∑ j : Fin n,
      (if (i : ℕ) + j = k then 1 else if (i : ℕ) + j = k + n then -1 else 0) *
        (coeffs f i * coeffs g j) := by
  conv_lhs => rw [← sum_coeffs f, ← sum_coeffs g]
  rw [Finset.sum_mul_sum]
  simp only [smul_mul_smul_comm, ← pow_add]
  have hlin : ∀ (x : Negacyclic R n), coeffs x k = basis.repr x k := fun _ => rfl
  rw [hlin, map_sum, Finsupp.finsetSum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_sum, Finsupp.finsetSum_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_smul, Finsupp.coe_smul, Pi.smul_apply, ← coeffs,
    coeffs_root_pow (by omega), smul_eq_mul, mul_comm]

end Negacyclic

/-- An RLWE ciphertext in `R[X]/(X^n + 1)`: a mask `a` and a body `b`. -/
abbrev RlweCiphertext (R : Type*) [CommRing R] (n : ℕ) := Negacyclic R n × Negacyclic R n

namespace RlweCiphertext

variable {R : Type*} [CommRing R] {n : ℕ}

/-- The phase `b - a s` of a ciphertext under the secret `s`. -/
noncomputable def phaseOf (s : Negacyclic R n) (c : RlweCiphertext R n) : Negacyclic R n :=
  c.2 - c.1 * s

/-- The phase of a sum is the sum of the phases. -/
theorem phaseOf_add (s : Negacyclic R n) (c d : RlweCiphertext R n) :
    phaseOf s (c + d) = phaseOf s c + phaseOf s d := by
  simp only [phaseOf, Prod.fst_add, Prod.snd_add]; ring

/-- The phase of a difference is the difference of the phases. -/
theorem phaseOf_sub (s : Negacyclic R n) (c d : RlweCiphertext R n) :
    phaseOf s (c - d) = phaseOf s c - phaseOf s d := by
  simp only [phaseOf, Prod.fst_sub, Prod.snd_sub]; ring

/-- The phase of a negation is the negated phase. -/
theorem phaseOf_neg (s : Negacyclic R n) (c : RlweCiphertext R n) :
    phaseOf s (-c) = -phaseOf s c := by
  simp only [phaseOf, Prod.fst_neg, Prod.snd_neg]; ring

/-- Multiplying both parts by a ring element multiplies the phase by it. -/
theorem phaseOf_mul (s r : Negacyclic R n) (c : RlweCiphertext R n) :
    phaseOf s (r * c.1, r * c.2) = r * phaseOf s c := by
  simp only [phaseOf]; ring

/-- Encryption of `μ` with mask `a` and error `e`: `(a, a s + μ + e)`. -/
noncomputable def encrypt (s a μ e : Negacyclic R n) : RlweCiphertext R n := (a, a * s + μ + e)

/-- An encryption's phase is the message plus the error. -/
theorem phaseOf_encrypt (s a μ e : Negacyclic R n) : phaseOf s (encrypt s a μ e) = μ + e := by
  simp only [phaseOf, encrypt]; ring

/-- Monomial rotation: both parts times `X^m`. -/
noncomputable def rotate (m : ℕ) (c : RlweCiphertext R n) : RlweCiphertext R n :=
  ((AdjoinRoot.root (X ^ n + 1 : R[X])) ^ m * c.1, (AdjoinRoot.root (X ^ n + 1 : R[X])) ^ m * c.2)

/-- Rotation by `X^m` multiplies the phase by `X^m`. -/
theorem phaseOf_rotate (s : Negacyclic R n) (m : ℕ) (c : RlweCiphertext R n) :
    phaseOf s (rotate m c) = (AdjoinRoot.root (X ^ n + 1 : R[X])) ^ m * phaseOf s c :=
  phaseOf_mul s _ c

/-- Rotation by `n` negates a ciphertext. -/
theorem rotate_self (c : RlweCiphertext R n) : rotate n c = -c := by
  simp only [rotate, Negacyclic.root_pow_self, neg_one_mul]
  rfl

variable [Nontrivial R] [NeZero n]

/-- The mask of the LWE ciphertext extracted at coefficient `k`: `a'_j = a_(k-j)` for `j ≤ k`,
and `-a_(n+k-j)` for `j > k`. -/
noncomputable def extractMask (a : Negacyclic R n) (k : Fin n) (j : Fin n) : R :=
  if h : (j : ℕ) ≤ k then Negacyclic.coeffs a ⟨k - j, by omega⟩
  else -Negacyclic.coeffs a ⟨n + k - j, by omega⟩

/-- The extracted mask is the column of the negacyclic product rule. -/
theorem extractMask_eq_sum (a : Negacyclic R n) (k j : Fin n) :
    extractMask a k j = ∑ i : Fin n,
      (if (i : ℕ) + j = k then 1 else if (i : ℕ) + j = k + n then -1 else 0) *
        Negacyclic.coeffs a i := by
  unfold extractMask
  split_ifs with h
  · rw [Finset.sum_eq_single ⟨k - j, by omega⟩]
    · simp [show (k : ℕ) - j + j = k by omega]
    · intro i _ hi
      have : (i : ℕ) ≠ k - j := fun e => hi (Fin.ext e)
      simp [show (i : ℕ) + j ≠ k by omega, show (i : ℕ) + j ≠ k + n by omega]
    · simp
  · rw [Finset.sum_eq_single ⟨n + k - j, by omega⟩]
    · simp [show n + (k : ℕ) - j + j = k + n by omega, NeZero.ne n]
    · intro i _ hi
      have : (i : ℕ) ≠ n + k - j := fun e => hi (Fin.ext e)
      simp [show (i : ℕ) + j ≠ k by omega, show (i : ℕ) + j ≠ k + n by omega]
    · simp

/-- Sample extraction: the LWE ciphertext whose phase under the coefficients of `s` is
coefficient `k` of the RLWE phase. -/
noncomputable def sampleExtract {q : ℕ} (c : RlweCiphertext (ZMod q) n) (k : Fin n)
    [Nontrivial (ZMod q)] : LweCiphertext n q :=
  (extractMask c.1 k, Negacyclic.coeffs c.2 k)

/-- Coefficient `k` of the RLWE phase is the LWE phase of the extracted sample. -/
theorem phaseOf_sampleExtract {q : ℕ} [Nontrivial (ZMod q)] (s : Negacyclic (ZMod q) n)
    (c : RlweCiphertext (ZMod q) n) (k : Fin n) :
    LweCiphertext.phaseOf (Negacyclic.coeffs s) (sampleExtract c k) =
      Negacyclic.coeffs (phaseOf s c) k := by
  simp only [LweCiphertext.phaseOf, sampleExtract, phaseOf, Negacyclic.coeffs_sub,
    Pi.sub_apply, Negacyclic.coeffs_mul, extractMask_eq_sum, Finset.sum_mul]
  congr 1
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
  ring

end RlweCiphertext

end Assay.Lattice
