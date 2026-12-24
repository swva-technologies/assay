/-
  Assay - machine-checked cryptographic reference specifications
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/hatter6822/Orbcrypt/blob/main/LICENSE
-/

module

public import Assay.Lattice.CoeffBound
public import Mathlib.RingTheory.ZMod.UnitsCyclic
public import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.Ring

/-!
# Automorphisms of the negacyclic ring and their key switching

For odd `g`, `X ↦ X^g` extends to an `R`-algebra endomorphism of `R[X]/(X^n + 1)`
(`Negacyclic.aut`), since `(X^g)^n = (X^n)^g = (-1)^g = -1`; it is an automorphism when `g` is
coprime to `n` (for `n` a power of two, every odd `g`), and the bound results below assume that.
Bootstrapping with automorphisms (the LMKCDEY accumulator, and the rotations of packed schemes)
applies it to a ciphertext and switches the key back.

* *The map* (`aut_root_pow`, `aut_rootZPow`, `aut_aut`, `aut_one`): it sends `X^k` to `X^(k g)`,
  also for integer exponents, and composes by multiplying the exponents.
* *Coefficients* (`coeffs_aut`, `CoeffBound.aut`): coefficient `k` of `aut g f` collects, with
  sign, the coefficients `f_i` with `i g ≡ k (mod n)`; for `g` coprime to `n` there is at most one
  such `i`, so the automorphism keeps coefficient bounds.
* *Ciphertexts* (`RlweCiphertext.aut`, `phaseOf_aut`): applied to both parts, it maps the phase
  under `s` to the automorphism of the phase, under the secret `aut g s`.
* *Key switching* (`RlweCiphertext.switchKey`, `phaseOf_switchKey`): with rows whose phases under
  `s` are `e_r - s' g_r`, and digits `d` of the mask (`∑ d_r g_r = a + δ`), the ciphertext
  `(0, b) + ∑ d_r • row_r` has the phase of `(a, b)` under `s'`, minus `s' δ`, plus `∑ d_r e_r`,
  under `s`. After an automorphism (`phaseOf_autSwitch`) the phase is `aut g` of the old phase,
  with the noise `∑ d_r e_r - aut g s · δ`, bounded by `coeffBound_autSwitchNoise`.
* *Exponents modulo `2n`* (`aut_eq_of_mod`, `autOf`, `autOf_autOf`, `autOf_rootZPow`,
  `autOf_eq_self`): the map depends only on `g mod 2n`; `autOf g` is `aut g` for odd `g` and the
  identity otherwise, so schedules of automorphisms compose without carrying oddness proofs.
* *Odd residues modulo powers of two* (`odd_pow_two_pow_mod`, `five_pow_two_pow_mod`,
  `exists_five_pow_of_odd`): every odd `u` is `±5^j` modulo `2^(k+2)` for some `j < 2^k`, the
  fact the LMKCDEY accumulator's discrete-log table rests on.
-/

@[expose] public section

namespace Assay.Lattice

open Polynomial Finset

namespace Negacyclic

variable {R : Type*} [CommRing R] {n : ℕ}

/-- `X^g` is a root of `X^n + 1` for odd `g`. -/
theorem aeval_root_pow_modulus {g : ℕ} (hg : Odd g) :
    aeval ((AdjoinRoot.root (X ^ n + 1 : R[X])) ^ g) (X ^ n + 1 : R[X]) = 0 := by
  rw [map_add, map_pow, aeval_X, map_one, ← pow_mul, mul_comm, pow_mul, root_pow_self,
    hg.neg_one_pow, neg_add_cancel]

/-- The algebra map `X ↦ X^g` of `R[X]/(X^n + 1)`, for odd `g`: an automorphism when `g` is
coprime to `n` (for `n` a power of two, every odd `g`). -/
noncomputable def aut (g : ℕ) (hg : Odd g) : Negacyclic R n →ₐ[R] Negacyclic R n :=
  AdjoinRoot.liftAlgHom (X ^ n + 1 : R[X]) (Algebra.ofId R _)
    ((AdjoinRoot.root (X ^ n + 1 : R[X])) ^ g) (by
      simpa [aeval_def] using aeval_root_pow_modulus (R := R) (n := n) hg)

variable {g : ℕ} (hg : Odd g)

/-- The automorphism sends `X` to `X^g`. -/
theorem aut_root : aut g hg (AdjoinRoot.root (X ^ n + 1 : R[X])) =
    (AdjoinRoot.root (X ^ n + 1 : R[X])) ^ g := by
  simp [aut]

/-- The automorphism sends `X^k` to `X^(k g)`. -/
theorem aut_root_pow (k : ℕ) : aut g hg ((AdjoinRoot.root (X ^ n + 1 : R[X])) ^ k) =
    (AdjoinRoot.root (X ^ n + 1 : R[X])) ^ (k * g) := by
  rw [map_pow, aut_root, ← pow_mul, mul_comm]

/-- Automorphisms compose by multiplying the exponents: applying `X ↦ X^h`, then `X ↦ X^g`,
sends `X` to `X^(h g)`. -/
theorem aut_aut {h : ℕ} (hh : Odd h) (f : Negacyclic R n) :
    aut g hg (aut h hh f) = aut (h * g) (hh.mul hg) f := by
  -- Both sides are algebra maps; they agree on `X`.
  have hext : (aut (R := R) (n := n) g hg).comp (aut h hh) = aut (h * g) (hh.mul hg) := by
    apply AdjoinRoot.algHom_ext
    rw [AlgHom.comp_apply, aut_root, aut_root_pow, aut_root]
  exact AlgHom.congr_fun hext f

/-- `X ↦ X` is the identity. -/
theorem aut_one (f : Negacyclic R n) : aut 1 odd_one f = f := by
  have hext : aut (R := R) (n := n) 1 odd_one = AlgHom.id R (Negacyclic R n) := by
    apply AdjoinRoot.algHom_ext
    rw [aut_root, pow_one, AlgHom.id_apply]
  rw [hext, AlgHom.id_apply]

/-- The automorphism sends `X^k` to `X^(k g)` for integer exponents too. -/
theorem aut_rootZPow [NeZero n] (k : ℤ) :
    aut g hg (rootZPow n k : Negacyclic R n) = rootZPow n (k * g) := by
  -- Both exponents are congruent to `k g` modulo `2n`; powers of `X` only see the residue.
  have hM : (0 : ℤ) < 2 * n := by have := NeZero.pos n; omega
  have h0 : ∀ z : ℤ, 0 ≤ z % (2 * n : ℤ) := fun z => Int.emod_nonneg _ hM.ne'
  rw [rootZPow, rootZPow, aut_root_pow, ← root_pow_mod (_ * g)]
  congr 1
  apply Nat.cast_injective (R := ℤ)
  push_cast
  rw [Int.toNat_of_nonneg (h0 _), Int.toNat_of_nonneg (h0 _), Int.mul_emod, Int.emod_emod_of_dvd,
    ← Int.mul_emod]
  exact dvd_refl _

/-- The automorphism depends only on `g` modulo `2n`, since `X^(2n) = 1`. -/
theorem aut_eq_of_mod {g' : ℕ} (hg' : Odd g') (h : g % (2 * n) = g' % (2 * n)) :
    aut (R := R) (n := n) g hg = aut g' hg' := by
  apply AdjoinRoot.algHom_ext
  rw [aut_root, aut_root, ← root_pow_mod g, h, root_pow_mod]

omit hg in
/-- `X ↦ X^g` for odd `g`, and the identity for even `g`: `aut` for exponents computed as
products of odd numbers, whose oddness is a lemma rather than an argument. -/
noncomputable def autOf (g : ℕ) : Negacyclic R n →ₐ[R] Negacyclic R n :=
  if h : Odd g then aut g h else AlgHom.id R _

/-- For odd `g`, `autOf g` is `aut g`. -/
theorem autOf_of_odd : autOf (R := R) (n := n) g = aut g hg := by
  unfold autOf; simp [hg]

include hg in
/-- `autOf` composes by multiplying odd exponents. -/
theorem autOf_autOf {h : ℕ} (hh : Odd h) (f : Negacyclic R n) :
    autOf g (autOf h f) = autOf (h * g) f := by
  rw [autOf_of_odd hg, autOf_of_odd hh, autOf_of_odd (hh.mul hg), aut_aut]

include hg in
/-- `autOf g` sends `X^k` to `X^(k g)`, for odd `g`. -/
theorem autOf_rootZPow [NeZero n] (k : ℤ) :
    autOf g (rootZPow n k : Negacyclic R n) = rootZPow n (k * g) := by
  rw [autOf_of_odd hg, aut_rootZPow]

omit hg in
/-- `autOf g` is the identity when `g ≡ 1 (mod 2n)`. -/
theorem autOf_eq_self (h1 : g % (2 * n) = 1 % (2 * n)) (f : Negacyclic R n) :
    autOf g f = f := by
  have hg : Odd g := by
    rcases Nat.even_or_odd g with he | ho
    · obtain ⟨m, rfl⟩ := he
      rcases Nat.eq_zero_or_pos n with h0 | hpos
      · subst h0; simp at h1; omega
      · have := congrArg (· % 2) h1
        simp only [Nat.mod_mod_of_dvd _ (dvd_mul_right 2 n)] at this
        omega
    · exact ho
  rw [autOf_of_odd hg, aut_eq_of_mod hg odd_one h1, aut_one]

section Coefficients

variable [Nontrivial R] [NeZero n]

/-- Coefficient `k` of `aut g f`: the coefficients `f_i` with `i g ≡ k (mod 2n)`, plus the
negated ones with `i g ≡ k + n (mod 2n)`. -/
theorem coeffs_aut (f : Negacyclic R n) (k : Fin n) :
    coeffs (aut g hg f) k = ∑ i : Fin n,
      (if (i : ℕ) * g % (2 * n) = k then 1 else if (i : ℕ) * g % (2 * n) = k + n then -1 else 0) *
        coeffs f i := by
  -- `aut g f = ∑ f_i X^(i g)`, and `X^(i g) = X^(i g mod 2n)` is a signed basis vector.
  conv_lhs => rw [← sum_coeffs f]
  have hlin : ∀ (x : Negacyclic R n), coeffs x k = basis.repr x k := fun _ => rfl
  rw [map_sum, hlin, map_sum, Finsupp.finsetSum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul, aut_root_pow, ← root_pow_mod, map_smul, Finsupp.coe_smul, Pi.smul_apply, ← coeffs,
    coeffs_root_pow (Nat.mod_lt _ (by have := NeZero.pos n; omega)), smul_eq_mul, mul_comm]

end Coefficients

end Negacyclic

namespace Negacyclic

variable {n : ℕ} [NeZero n] {q : ℕ} [Nontrivial (ZMod q)] {g : ℕ}

/-- For `g` coprime to `n`, the automorphism keeps coefficient bounds: each coefficient of
`aut g f` is a coefficient of `f`, up to sign, or zero. -/
theorem CoeffBound.aut {f : Negacyclic (ZMod q) n} {B : ℕ} (hf : CoeffBound f B) (hg : Odd g)
    (hgn : Nat.Coprime g n) : CoeffBound (aut g hg f) B := by
  intro k
  rw [coeffs_aut]
  -- At most one index `i` has `i g ≡ k (mod n)`, since `g` is invertible modulo `n`.
  have hmod : ∀ i : Fin n, ((i : ℕ) * g % (2 * n) = k ∨ (i : ℕ) * g % (2 * n) = k + n) →
      (i : ℕ) * g % n = k := by
    intro i hi
    have hk := k.isLt
    rw [← Nat.mod_mod_of_dvd _ (dvd_mul_left n 2)]
    rcases hi with hi | hi <;> rw [hi]
    · exact Nat.mod_eq_of_lt hk
    · rw [Nat.add_mod_right, Nat.mod_eq_of_lt hk]
  by_cases hex : ∃ i : Fin n, (i : ℕ) * g % (2 * n) = k ∨ (i : ℕ) * g % (2 * n) = k + n
  · obtain ⟨i₀, hi₀⟩ := hex
    rw [Finset.sum_eq_single i₀]
    · rcases hi₀ with h | h
      · simpa [h] using hf i₀
      · simp only [h, show (k : ℕ) + n ≠ k by have := NeZero.pos n; omega, ite_false, ite_true,
          neg_one_mul, ZMod.natAbs_valMinAbs_neg]
        exact hf i₀
    · intro i _ hne
      have hcond : ¬((i : ℕ) * g % (2 * n) = k ∨ (i : ℕ) * g % (2 * n) = k + n) := by
        intro hi
        apply hne
        have h₁ : (i : ℕ) * g ≡ (i₀ : ℕ) * g [MOD n] := (hmod i hi).trans (hmod i₀ hi₀).symm
        have h₂ := Nat.ModEq.cancel_right_of_coprime (Nat.coprime_comm.mp hgn) h₁
        exact Fin.ext (Nat.ModEq.eq_of_lt_of_lt h₂ i.isLt i₀.isLt)
      push Not at hcond
      simp [hcond.1, hcond.2]
    · simp
  · push Not at hex
    rw [Finset.sum_eq_zero fun i _ => by simp [(hex i).1, (hex i).2]]
    simp

end Negacyclic

/-! ## Odd residues modulo a power of two -/

/-- Odd numbers to the power `2^(k+1)` are `1` modulo `2^(k+2)`: the units modulo `2^(k+2)` number
`2^(k+1)`. So `g^(2^(k+1) - 1)` inverts an odd `g` modulo `2^(k+2)`. -/
theorem odd_pow_two_pow_mod {g : ℕ} (hg : Odd g) (k : ℕ) : g ^ 2 ^ (k + 1) % 2 ^ (k + 2) = 1 := by
  have h := Nat.ModEq.pow_totient (hg.coprime_two_right.pow_right (k + 2))
  rw [Nat.totient_prime_pow_succ Nat.prime_two] at h
  simpa [Nat.ModEq, Nat.one_mod_eq_one.mpr (Nat.one_lt_two_pow (n := k + 2) (by omega)).ne'] using h

/-- `5^(2^k) ≡ 1 (mod 2^(k+2))`: `5` has order `2^k` there. -/
theorem five_pow_two_pow_mod (k : ℕ) : 5 ^ 2 ^ k % 2 ^ (k + 2) = 1 := by
  have h := pow_orderOf_eq_one (5 : ZMod (2 ^ (k + 2)))
  rw [ZMod.orderOf_five] at h
  have h' : ((5 ^ 2 ^ k : ℕ) : ZMod (2 ^ (k + 2))) = ((1 : ℕ) : ZMod (2 ^ (k + 2))) := by
    push_cast; exact h
  rw [ZMod.natCast_eq_natCast_iff'] at h'
  rw [h', Nat.one_mod_eq_one.mpr (Nat.one_lt_two_pow (n := k + 2) (by omega)).ne']

/-- Every odd residue modulo `2^(k+2)` is `5^j` or `-5^j` for some `j < 2^k`: the powers of `5`
and `±1` are complements in the units. -/
theorem exists_five_pow_of_odd {u : ℕ} (hu : Odd u) (k : ℕ) :
    ∃ j < 2 ^ k, (u : ZMod (2 ^ (k + 2))) = 5 ^ j ∨ (u : ZMod (2 ^ (k + 2))) = -5 ^ j := by
  -- Write the unit `u` as `5^a · (-1)^b`, and reduce `a` modulo the order `2^k` of `5`.
  let U := ZMod.unitOfCoprime u (hu.coprime_two_right.pow_right (k + 2))
  obtain ⟨⟨⟨x, hx⟩, ⟨y, hy⟩⟩, hxy, -⟩ := Subgroup.IsComplement.existsUnique
    (Subgroup.isComplement'_def.mp (ZMod.isComplement'_zpowers_unitFive_neg_one (k + 2))) U
  obtain ⟨a, rfl⟩ := Submonoid.mem_powers_iff _ _ |>.mp (mem_powers_iff_mem_zpowers.mpr hx)
  obtain ⟨b, rfl⟩ := Submonoid.mem_powers_iff _ _ |>.mp (mem_powers_iff_mem_zpowers.mpr hy)
  refine ⟨a % 2 ^ k, Nat.mod_lt _ (by positivity), ?_⟩
  have hU : (u : ZMod (2 ^ (k + 2))) = ((ZMod.unitFive ^ a * (-1) ^ b : (ZMod (2 ^ (k + 2)))ˣ) :
      ZMod (2 ^ (k + 2))) := by
    rw [hxy, ZMod.coe_unitOfCoprime]
  have h5 : ((ZMod.unitFive ^ a : (ZMod (2 ^ (k + 2)))ˣ) : ZMod (2 ^ (k + 2))) =
      5 ^ (a % 2 ^ k) := by
    have ho : orderOf (ZMod.unitFive : (ZMod (2 ^ (k + 2)))ˣ) = 2 ^ k := by
      rw [ZMod.orderOf_unitFive, Nat.add_sub_cancel]
    have hmod := pow_mod_orderOf (ZMod.unitFive : (ZMod (2 ^ (k + 2)))ˣ) a
    rw [ho] at hmod
    rw [← hmod, Units.val_pow_eq_pow_val, ZMod.coe_unitFive]
  rw [Units.val_mul, h5] at hU
  rcases neg_one_pow_eq_or (ZMod (2 ^ (k + 2)))ˣ b with h | h <;> rw [h] at hU
  · left; simpa using hU
  · right; simpa using hU

namespace RlweCiphertext

variable {R : Type*} [CommRing R] {n : ℕ} {g : ℕ}

open Negacyclic

/-- The automorphism applied to both parts of a ciphertext. -/
noncomputable def aut (g : ℕ) (hg : Odd g) (c : RlweCiphertext R n) : RlweCiphertext R n :=
  (Negacyclic.aut g hg c.1, Negacyclic.aut g hg c.2)

/-- The automorphism of a ciphertext has, under `aut g s`, the automorphism of its phase
under `s`. -/
theorem phaseOf_aut (hg : Odd g) (s : Negacyclic R n) (c : RlweCiphertext R n) :
    phaseOf (Negacyclic.aut g hg s) (aut g hg c) = Negacyclic.aut g hg (phaseOf s c) := by
  simp only [phaseOf, aut, map_sub, map_mul]

variable {ι : Type*}

/-- Key switching: the body `b`, plus the rows `k_r` scaled by the digits `d_r` of the mask. -/
noncomputable def switchKey (t : Finset ι) (k : ι → RlweCiphertext R n) (d : ι → Negacyclic R n)
    (b : Negacyclic R n) : RlweCiphertext R n :=
  (0, b) + ∑ r ∈ t, scale (d r) (k r)

/-- The phase of a key switch. If the rows have phases `e_r - s' g_r` under `s`, and the digits
recompose the mask up to `δ` (`∑ d_r g_r = a + δ`), the switched ciphertext has, under `s`, the
phase of `(a, b)` under `s'`, minus `s' δ`, plus `∑ d_r e_r`. -/
theorem phaseOf_switchKey {t : Finset ι} {k : ι → RlweCiphertext R n} {d : ι → Negacyclic R n}
    {s s' a b δ : Negacyclic R n} {gs e : ι → Negacyclic R n}
    (hk : ∀ r ∈ t, phaseOf s (k r) = e r - s' * gs r) (hd : ∑ r ∈ t, d r * gs r = a + δ) :
    phaseOf s (switchKey t k d b) = phaseOf s' (a, b) - s' * δ + ∑ r ∈ t, d r * e r := by
  -- `∑ d_r (e_r - s' g_r) = ∑ d_r e_r - s' (a + δ)`.
  rw [switchKey, phaseOf_add, phaseOf_sum]
  have hrows : ∑ r ∈ t, phaseOf s (scale (d r) (k r)) =
      ∑ r ∈ t, d r * e r - s' * ∑ r ∈ t, d r * gs r := by
    rw [mul_sum, ← sum_sub_distrib]
    refine sum_congr rfl fun r hr => ?_
    rw [phaseOf_scale, hk r hr]; ring
  rw [hrows, hd]
  simp only [phaseOf]; ring

/-- The automorphism, then a key switch back to `s` with rows for `aut g s`: the phase is the
automorphism of the old phase, plus the noise `∑ d_r e_r - aut g s · δ`. -/
theorem phaseOf_autSwitch (hg : Odd g) {t : Finset ι} {k : ι → RlweCiphertext R n}
    {d : ι → Negacyclic R n} {s δ : Negacyclic R n} {gs e : ι → Negacyclic R n}
    (c : RlweCiphertext R n)
    (hk : ∀ r ∈ t, phaseOf s (k r) = e r - Negacyclic.aut g hg s * gs r)
    (hd : ∑ r ∈ t, d r * gs r = Negacyclic.aut g hg c.1 + δ) :
    phaseOf s (switchKey t k d (Negacyclic.aut g hg c.2)) =
      Negacyclic.aut g hg (phaseOf s c) + (∑ r ∈ t, d r * e r - Negacyclic.aut g hg s * δ) := by
  rw [phaseOf_switchKey hk hd, show (Negacyclic.aut g hg c.1, Negacyclic.aut g hg c.2) =
    aut g hg c from rfl, phaseOf_aut]
  ring

end RlweCiphertext

namespace RlweCiphertext

variable {n : ℕ} [NeZero n] {q : ℕ} [NeZero q] [Nontrivial (ZMod q)] {g : ℕ} {ι : Type*}

open Negacyclic

/-- The noise of an automorphism key switch is at most `|t| n D E + n S Δ`, for digits bounded
by `D`, row errors by `E`, the secret by `S` and the decomposition error by `Δ`. -/
theorem coeffBound_autSwitchNoise (hg : Odd g) (hgn : Nat.Coprime g n) (t : Finset ι)
    {d e : ι → Negacyclic (ZMod q) n} {s δ : Negacyclic (ZMod q) n} {D E S Δ : ℕ}
    (hd : ∀ r ∈ t, CoeffBound (d r) D) (he : ∀ r ∈ t, CoeffBound (e r) E) (hs : CoeffBound s S)
    (hδ : CoeffBound δ Δ) :
    CoeffBound (∑ r ∈ t, d r * e r - Negacyclic.aut g hg s * δ)
      (t.card * (n * (D * E)) + n * (S * Δ)) := by
  refine CoeffBound.sub ?_ ((hs.aut hg hgn).mul hδ)
  have h := coeffBound_sum t (fun r => d r * e r) (fun _ => n * (D * E))
    fun r hr => (hd r hr).mul (he r hr)
  simpa [sum_const, smul_eq_mul] using h

end RlweCiphertext

end Assay.Lattice
