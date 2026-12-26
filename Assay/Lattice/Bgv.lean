/-
  Assay - machine-checked cryptographic reference specifications
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/hatter6822/Orbcrypt/blob/main/LICENSE
-/

module

public import Assay.Lattice.Automorphism
public import Mathlib.Data.ZMod.ValMinAbs
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# BGV ciphertexts: decryption, the tensor product, relinearization

BGV keeps a message `m` modulo the plaintext modulus `t` in the phase `m + t e` of an RLWE
ciphertext modulo `Q`: decryption lifts each coefficient of the phase to its centred
representative and reduces it modulo `t`.

* `decode_centred` — the decoding of one coefficient: if the phase coefficient is the integer
  `m + t e` and `2 |m + t e| < Q`, its centred representative reduced modulo `t` is `m mod t`.
* `RlweCiphertext.tensor`, `phaseDeg2_tensor` — the product of two ciphertexts is a degree-2
  ciphertext `(d₀, d₁, d₂)` whose phase `d₀ - d₁ s + d₂ s²` is the product of the phases: BGV's
  homomorphic multiplication before relinearization.
* `RlweCiphertext.relinearize`, `phaseOf_relinearize` — relinearization: `(d₁, d₀)` plus a key
  switch of `d₂` with rows for `s²` has phase `d₀ - d₁ s + d₂ s²`, minus `s² δ`, plus
  `∑ d_r e_r`, for digits recomposing `-d₂ + δ`.

Modulus reduction, which BGV applies after a multiplication, is `Assay.Lattice.Rns.modReduce`.
-/

@[expose] public section

namespace Assay.Lattice

/-- BGV decoding of one coefficient: if the phase coefficient `c` is the integer `m + t e` and
`2 |m + t e| < Q`, then its centred representative is congruent to `m` modulo `t`. -/
theorem decode_centred {Q : ℕ} [NeZero Q] {c : ZMod Q} {m e t : ℤ}
    (hc : c = ((m + t * e : ℤ) : ZMod Q)) (hsmall : 2 * |m + t * e| < Q) :
    c.valMinAbs % t = m % t := by
  -- The centred representative of `c` is `m + t e` itself, which is `m` modulo `t`.
  have hval : c.valMinAbs = m + t * e := by
    have h1 := le_abs_self (m + t * e)
    have h2 := neg_abs_le (m + t * e)
    refine (ZMod.valMinAbs_spec c _).2 ⟨hc, ?_, ?_⟩ <;> linarith
  rw [hval, Int.add_mul_emod_self_left]

namespace RlweCiphertext

variable {R : Type*} [CommRing R] {n : ℕ}

/-- The phase `d₀ - d₁ s + d₂ s²` of a degree-2 ciphertext `(d₀, d₁, d₂)`. -/
noncomputable def phaseDeg2 (s : Negacyclic R n) (d : Negacyclic R n × Negacyclic R n ×
    Negacyclic R n) : Negacyclic R n :=
  d.1 - d.2.1 * s + d.2.2 * s ^ 2

/-- The tensor product of `(a, b)` and `(a', b')`: `(b b', a b' + a' b, a a')`. -/
noncomputable def tensor (c c' : RlweCiphertext R n) :
    Negacyclic R n × Negacyclic R n × Negacyclic R n :=
  (c.2 * c'.2, c.1 * c'.2 + c'.1 * c.2, c.1 * c'.1)

/-- The phase of the tensor product is the product of the phases. -/
theorem phaseDeg2_tensor (s : Negacyclic R n) (c c' : RlweCiphertext R n) :
    phaseDeg2 s (tensor c c') = phaseOf s c * phaseOf s c' := by
  simp only [phaseDeg2, tensor, phaseOf]; ring

variable {ι : Type*}

/-- Relinearization: `(d₁, d₀)` plus the key switch of the body `0` with digits `dg` of the
third part, which recompose `-d₂` (up to an error). -/
noncomputable def relinearize (t : Finset ι) (k : ι → RlweCiphertext R n)
    (dg : ι → Negacyclic R n) (d : Negacyclic R n × Negacyclic R n × Negacyclic R n) :
    RlweCiphertext R n :=
  (d.2.1, d.1) + switchKey t k dg 0

/-- The phase of a relinearized ciphertext. If the rows have phases `e_r - s² g_r` and the digits
recompose `-d₂ + δ`, the phase is the degree-2 phase, minus `s² δ`, plus `∑ dg_r e_r`. -/
theorem phaseOf_relinearize {t : Finset ι} {k : ι → RlweCiphertext R n}
    {dg : ι → Negacyclic R n} {s δ : Negacyclic R n} {gs e : ι → Negacyclic R n}
    (d : Negacyclic R n × Negacyclic R n × Negacyclic R n)
    (hk : ∀ r ∈ t, phaseOf s (k r) = e r - s ^ 2 * gs r)
    (hd : ∑ r ∈ t, dg r * gs r = -d.2.2 + δ) :
    phaseOf s (relinearize t k dg d) = phaseDeg2 s d - s ^ 2 * δ + ∑ r ∈ t, dg r * e r := by
  -- The key switch moves `(-d₂, 0)` from `s²` to `s`, whose phase there is `d₂ s²`.
  rw [relinearize, phaseOf_add, phaseOf_switchKey hk hd]
  simp only [phaseOf, phaseDeg2]; ring

end RlweCiphertext

end Assay.Lattice
