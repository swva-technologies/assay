/-
  Assay - machine-checked cryptographic reference specifications
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/hatter6822/Orbcrypt/blob/main/LICENSE
-/

module
public import VCVio.OracleComp.Constructions.SampleableType.Basic
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.FinEnum

/-!
# Fixed-weight challenge sets

LESS draws the challenge of its `t`-round repetition from strings of a fixed
weight `w`: exactly `w` rounds are opened against the public key and the
other `t - w` against the base point. The opened rounds cost a full group
element each, the others only a seed, so fixing `w` bounds the signature size
while the challenge space keeps `C(t, w)` elements.

`FixedWeight t w` is the set of `w`-element subsets of `Fin t`, and
`FixedWeight.toBits` encodes such a subset as the bit string of the rounds it
opens. Restricting `SigmaProtocol.parallel` along `toBits`
(`SigmaProtocol.restrictChallenges`) gives the fixed-weight protocol.

## Main results

* `FixedWeight.toBits_injective` — the encoding is injective, so special
  soundness survives the restriction.
* `FixedWeight.card` — there are `t.choose w` challenges.
-/

@[expose] public section

namespace Assay

/-- The fixed-weight challenge set: `w`-element subsets of the `t` rounds. -/
abbrev FixedWeight (t w : ℕ) := {s : Finset (Fin t) // s.card = w}

namespace FixedWeight

variable {t w : ℕ}

/-- The bit string of a fixed-weight challenge: round `i` gets challenge
`true` exactly when it is in the subset. -/
def toBits (s : FixedWeight t w) : Fin t → Bool := fun i => decide (i ∈ s.1)

/-- Distinct subsets give distinct bit strings. -/
theorem toBits_injective : Function.Injective (toBits (t := t) (w := w)) := by
  intro s s' h
  apply Subtype.ext
  ext i
  simpa [toBits] using congrFun h i

/-- There are `t.choose w` fixed-weight challenges. -/
theorem card : Fintype.card (FixedWeight t w) = t.choose w := by
  rw [Fintype.card_finset_len, Fintype.card_fin]

/-- A fixed-weight challenge set is nonempty when `w ≤ t`. -/
instance [h : Fact (w ≤ t)] : Nonempty (FixedWeight t w) := by
  obtain ⟨s, -, hs⟩ := Finset.exists_subset_card_eq
    (s := (Finset.univ : Finset (Fin t))) (by simpa using h.out)
  exact ⟨⟨s, hs⟩⟩

end FixedWeight

/-! ## Fixed-weight challenges over several keys -/

/-- The LESS challenge set with `n + 1` public keys: a weight-`w` set of
rounds, and for the `k`-th of them (in increasing order) a nonzero key index,
given as `v k : Fin n` and meaning key `(v k).succ`. -/
abbrev SparseChallenge (t w n : ℕ) := FixedWeight t w × (Fin w → Fin n)

namespace SparseChallenge

variable {t w n : ℕ}

/-- The digit string of a sparse challenge: round `i` gets key index `0` when
it is outside the set, and `(v k).succ` when it is the `k`-th round of the
set. -/
def toDigits (c : SparseChallenge t w n) : Fin t → Fin (n + 1) := fun i =>
  if h : i ∈ c.1.1 then (c.2 ((c.1.1.orderIsoOfFin c.1.2).symm ⟨i, h⟩)).succ else 0

/-- Distinct sparse challenges give distinct digit strings. -/
theorem toDigits_injective : Function.Injective (toDigits (t := t) (w := w) (n := n)) := by
  rintro ⟨S, v⟩ ⟨S', v'⟩ h
  have hmem : ∀ i, i ∈ S.1 ↔ i ∈ S'.1 := by
    intro i
    have hi := congrFun h i
    by_cases h₁ : i ∈ S.1 <;> by_cases h₂ : i ∈ S'.1 <;>
      simp_all [toDigits, Fin.succ_ne_zero, eq_comm (a := (0 : Fin (n + 1)))]
  have hS : S = S' := Subtype.ext (Finset.ext hmem)
  subst hS
  refine Prod.ext rfl (funext fun k => ?_)
  have hk := congrFun h (S.1.orderIsoOfFin S.2 k)
  have hmemk : ((S.1.orderIsoOfFin S.2 k : S.1) : Fin t) ∈ S.1 := (S.1.orderIsoOfFin S.2 k).2
  simpa only [toDigits, hmemk, ↓reduceDIte, Subtype.coe_eta, OrderIso.symm_apply_apply,
    Fin.succ_inj] using hk

/-- There are `C(t, w) · n ^ w` sparse challenges. -/
theorem card : Fintype.card (SparseChallenge t w n) = t.choose w * n ^ w := by
  rw [Fintype.card_prod, FixedWeight.card, Fintype.card_fun, Fintype.card_fin,
    Fintype.card_fin]

end SparseChallenge

end Assay
