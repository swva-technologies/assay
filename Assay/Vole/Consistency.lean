/-
  Assay - machine-checked cryptographic reference specifications
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/hatter6822/Orbcrypt/blob/main/LICENSE
-/

module
public import Assay.Vole.Correlation
public import Mathlib.Algebra.Module.BigOperators
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-!
# Linear maps of VOLE correlations

The VOLE consistency check of FAEST and SDitH hashes the prover's bits and tags with a
matrix `H` over the bits, drawn by Fiat–Shamir, and the verifier hashes its keys with the
same matrix. The check works because the correlation `Q i = V i - u i • Δ` is linear: the
hashed keys are the hashed tags minus the hashed bits times `Δ`. This file proves that, for
any matrix over `A`, and the same for any `A`-linear combination of the positions, which is
how the schemes open a linear function of the committed bits.

## Main definitions

* `Assay.Vole.hashBits`, `Assay.Vole.hashTags` — a matrix applied to bits and to tags.

## Main results

* `Assay.Vole.hashTags_key` — hashed keys are hashed tags minus hashed bits times `Δ`.
* `Assay.Vole.card_linearForm_eq_le` — a linear form with a nonzero coefficient takes a given
  value on at most `|X|^(L-1)` vectors over an injectively embedded `X`.
* `Assay.Vole.card_hashBits_eq_le` — the soundness of the hash: a uniformly random matrix maps a
  nonzero vector to a given value with probability `|K|^-m` for `m` rows.
* `Assay.Vole.card_identityHash_eq_zero_le` — the same for the systematic matrices `[I | M]` that
  SDitH draws: a random `M` sends a nonzero vector to zero with probability at most `|K|^-m`.
* `Assay.Vole.hashTags_blockKey` — a VOLE built from `τ` repetitions with their own bits and
  their own blocks of `Δ`: hashed keys are hashed tags minus `Σ_e` hashed bits of repetition `e`
  times block `e`.
* `Assay.Vole.card_sum_smul_eq_le` — a check that is a nonzero linear combination of the blocks
  of `Δ` passes for at most a `|X|^-1` share of the blocks.
-/

@[expose] public section

namespace Assay.Vole

open Finset

variable {ℓ m : ℕ} {A F : Type*} [CommRing A] [CommRing F] [Algebra A F]

/-- The matrix `H` applied to the bits: row `r` is `∑ i, H r i * u i`. -/
def hashBits (H : Fin m → Fin ℓ → A) (u : Fin ℓ → A) (r : Fin m) : A :=
  ∑ i, H r i * u i

/-- The matrix `H` applied to tags or keys: row `r` is `∑ i, H r i • V i`. -/
def hashTags (H : Fin m → Fin ℓ → A) (V : Fin ℓ → F) (r : Fin m) : F :=
  ∑ i, H r i • V i

/-- The systematic matrix `[I | M]`: row `r` is the unit vector `r` followed by row `r` of
`M`. -/
def identityHash {n : ℕ} (M : Fin m → Fin n → A) : Fin m → Fin (m + n) → A :=
  fun r => Fin.append (Pi.single r 1) (M r)

/-- `[I | M]` applied to `e` is the head of `e` plus `M` applied to its tail. -/
theorem hashBits_identityHash {n : ℕ} (M : Fin m → Fin n → A) (e : Fin (m + n) → A)
    (r : Fin m) :
    hashBits (identityHash M) e r =
      e (Fin.castAdd n r) + hashBits M (fun i => e (Fin.natAdd m i)) r := by
  -- Split the sum at `m`; the identity block keeps only position `r`.
  classical
  simp only [hashBits, identityHash]
  rw [Fin.sum_univ_add]
  simp only [Fin.append_left, Fin.append_right]
  congr 1
  rw [Finset.sum_eq_single r (fun b _ hb => by simp [hb]) (by simp)]
  simp

/-- A VOLE correlation survives a linear map: if `Q i = V i - u i • Δ` at every position,
then the hashed keys are the hashed tags minus the hashed bits times `Δ`. -/
theorem hashTags_key (H : Fin m → Fin ℓ → A) {u : Fin ℓ → A} {V Q : Fin ℓ → F} {Δ : F}
    (hQ : ∀ i, Q i = V i - u i • Δ) (r : Fin m) :
    hashTags H Q r = hashTags H V r - hashBits H u r • Δ := by
  -- Expand both sides position by position and collect the `Δ` terms.
  simp only [hashTags, hashBits, hQ, smul_sub, Finset.sum_sub_distrib, Finset.sum_smul,
    smul_smul]

/-- The VOLE of `Assay.Vole.Correlation`, hashed: the verifier's hashed keys are the prover's
hashed tags minus its hashed bits times the global key. -/
theorem hashTags_key_eq {N κ : ℕ} (H : Fin m → Fin ℓ → A) (β : Fin κ → F)
    (label : Fin N → Fin κ → Bool) (rs : Fin N → Fin ℓ → A) (δ : Fin N) (r : Fin m) :
    hashTags H (key β label rs δ) r =
      hashTags H (tag β label rs) r - hashBits H (voleU rs) r • globalKey β label δ :=
  hashTags_key H (key_eq β label rs δ) r

/-- **Repetitions with their own bits and blocks of `Δ`.** If each key is the tag minus
`Σ_e u e i • Δ e`, as for a VOLE merged from `τ` repetitions whose bits `u e` may differ, the
hashed keys are the hashed tags minus `Σ_e (H (u e)) r • Δ e`. -/
theorem hashTags_blockKey {τ : ℕ} (H : Fin m → Fin ℓ → A) {u : Fin τ → Fin ℓ → A}
    {V Q : Fin ℓ → F} {Δ : Fin τ → F} (hQ : ∀ i, Q i = V i - ∑ e, u e i • Δ e) (r : Fin m) :
    hashTags H Q r = hashTags H V r - ∑ e, hashBits H (u e) r • Δ e := by
  -- Expand both sides position by position and swap the two sums.
  simp only [hashTags, hashBits, hQ, smul_sub, Finset.sum_sub_distrib, Finset.smul_sum,
    Finset.sum_smul, smul_smul]
  rw [Finset.sum_comm]

section Counting

/-- **A nonzero linear form takes a value on few points.** If `ι : X → K` is injective and
`E l₀ ≠ 0`, at most `|X|^(L-1)` vectors `g : Fin L → X` have `Σ ι(g l) E l = b`. -/
theorem card_linearForm_eq_le {K X : Type*} [CommRing K] [IsDomain K] [DecidableEq K] [Fintype X]
    [DecidableEq X] {L : ℕ} (ι : X → K) (hι : Function.Injective ι) (E : Fin L → K) {l0 : Fin L}
    (hE : E l0 ≠ 0) (b : K) :
    (Finset.univ.filter fun g : Fin L → X => ∑ l, ι (g l) * E l = b).card ≤
      Fintype.card X ^ (L - 1) := by
  -- Two solutions that agree off `l₀` agree at `l₀`: restrict to the other coordinates.
  classical
  have hcard : Fintype.card ({l // l ≠ l0} → X) = Fintype.card X ^ (L - 1) := by
    rw [Fintype.card_fun, Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_subtype_eq]
  rw [← hcard, ← Finset.card_univ]
  refine Finset.card_le_card_of_injOn (fun g l => g l.1) (fun _ _ => Finset.mem_univ _) ?_
  intro g hg g' hg' hgg
  simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hg hg'
  have hoff : ∀ l, l ≠ l0 → g l = g' l := fun l hl => congrFun hgg ⟨l, hl⟩
  have hsplit : ∀ h : Fin L → X, ∑ l, ι (h l) * E l =
      ι (h l0) * E l0 + ∑ l ∈ Finset.univ.erase l0, ι (h l) * E l := fun h =>
    (Finset.add_sum_erase _ _ (Finset.mem_univ l0)).symm
  have hrest : ∑ l ∈ Finset.univ.erase l0, ι (g l) * E l =
      ∑ l ∈ Finset.univ.erase l0, ι (g' l) * E l :=
    Finset.sum_congr rfl fun l hl => by rw [hoff l (Finset.ne_of_mem_erase hl)]
  have h0 : g l0 = g' l0 := by
    apply hι
    have := hg.trans hg'.symm
    rw [hsplit g, hsplit g', hrest, add_left_inj] at this
    exact mul_right_cancel₀ hE this
  funext l
  by_cases hl : l = l0
  · rw [hl, h0]
  · exact hoff l hl

/-- **The hash catches a nonzero vector.** For a nonzero `e : Fin ℓ → K` over a finite domain,
at most `|K|^((ℓ - 1) m)` of the `|K|^(ℓ m)` matrices `H` with `m` rows have `H e = b`: a
uniformly random matrix maps `e` to `b` with probability at most `|K|^-m`. -/
theorem card_hashBits_eq_le {K : Type*} [CommRing K] [IsDomain K] [Fintype K] [DecidableEq K]
    {e : Fin ℓ → K} (he : e ≠ 0) (b : Fin m → K) :
    (Finset.univ.filter fun H : Fin m → Fin ℓ → K => hashBits H e = b).card ≤
      Fintype.card K ^ ((ℓ - 1) * m) := by
  -- The matrices are the products of their rows, and each row is a solution of one linear
  -- equation with the nonzero coefficients `e`.
  classical
  obtain ⟨l0, hl0⟩ : ∃ l0, e l0 ≠ 0 := by
    by_contra h
    push Not at h
    exact he (funext h)
  have hset : (Finset.univ.filter fun H : Fin m → Fin ℓ → K => hashBits H e = b) =
      Fintype.piFinset fun r => Finset.univ.filter fun row : Fin ℓ → K =>
        ∑ i, id (row i) * e i = b r := by
    ext H
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fintype.mem_piFinset, id, hashBits,
      funext_iff]
  rw [hset, Fintype.card_piFinset, pow_mul]
  calc _ ≤ ∏ _r : Fin m, Fintype.card K ^ (ℓ - 1) := by
        gcongr with r
        exact card_linearForm_eq_le id Function.injective_id e hl0 (b r)
    _ = _ := by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]

/-- **The hash `[I | M]` catches a nonzero vector.** For a nonzero `e`, at most
`|K|^((n - 1) m)` of the `|K|^(n m)` matrices `M` have `[I | M] e = 0`: a uniformly random `M`
sends `e` to zero with probability at most `|K|^-m`. -/
theorem card_identityHash_eq_zero_le {K : Type*} [CommRing K] [IsDomain K] [Fintype K]
    [DecidableEq K] {n : ℕ} {e : Fin (m + n) → K} (he : e ≠ 0) :
    (Finset.univ.filter fun M : Fin m → Fin n → K => hashBits (identityHash M) e = 0).card ≤
      Fintype.card K ^ ((n - 1) * m) := by
  -- If the tail of `e` is zero the head is not, and no `M` passes; otherwise `M` must map the
  -- tail to minus the head, and `card_hashBits_eq_le` counts those.
  classical
  by_cases htail : (fun i => e (Fin.natAdd m i)) = 0
  · have hhead : (fun r => e (Fin.castAdd n r)) ≠ 0 := by
      intro hh
      apply he
      funext i
      refine Fin.addCases (fun r => ?_) (fun i => ?_) i
      · exact congrFun hh r
      · exact congrFun htail i
    have hempty : (Finset.univ.filter fun M : Fin m → Fin n → K =>
        hashBits (identityHash M) e = 0) = ∅ := by
      refine Finset.filter_false_of_mem fun M _ hM => hhead (funext fun r => ?_)
      have := congrFun hM r
      rw [hashBits_identityHash, htail] at this
      simpa [hashBits] using this
    rw [hempty, Finset.card_empty]
    exact Nat.zero_le _
  · calc _ ≤ (Finset.univ.filter fun M : Fin m → Fin n → K =>
          hashBits M (fun i => e (Fin.natAdd m i)) = fun r => -e (Fin.castAdd n r)).card := by
          refine Finset.card_le_card fun M => ?_
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          intro hM
          funext r
          have := congrFun hM r
          rw [hashBits_identityHash] at this
          exact eq_neg_of_add_eq_zero_right this
      _ ≤ _ := card_hashBits_eq_le htail _

/-- **A nonzero combination of independent blocks takes a value on few points.** If
`ι l₀ : X → F` is injective and `E l₀` is a unit, at most `|X|^(L-1)` vectors
`g : Fin L → X` have `Σ_l E l • ι l (g l) = b`. -/
theorem card_sum_smul_eq_le {K F X : Type*} [Ring K] [AddCommGroup F] [Module K F] [DecidableEq F]
    [Fintype X] [DecidableEq X] {L : ℕ} (ι : Fin L → X → F) {l0 : Fin L} (hι : Function.Injective (ι l0))
    (E : Fin L → K) (hE : IsUnit (E l0)) (b : F) :
    (Finset.univ.filter fun g : Fin L → X => ∑ l, E l • ι l (g l) = b).card ≤
      Fintype.card X ^ (L - 1) := by
  -- Two solutions that agree off `l₀` agree at `l₀`: restrict to the other coordinates.
  classical
  have hcard : Fintype.card ({l // l ≠ l0} → X) = Fintype.card X ^ (L - 1) := by
    rw [Fintype.card_fun, Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_subtype_eq]
  rw [← hcard, ← Finset.card_univ]
  refine Finset.card_le_card_of_injOn (fun g l => g l.1) (fun _ _ => Finset.mem_univ _) ?_
  intro g hg g' hg' hgg
  simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hg hg'
  have hoff : ∀ l, l ≠ l0 → g l = g' l := fun l hl => congrFun hgg ⟨l, hl⟩
  have hsplit : ∀ h : Fin L → X, ∑ l, E l • ι l (h l) =
      E l0 • ι l0 (h l0) + ∑ l ∈ Finset.univ.erase l0, E l • ι l (h l) := fun h =>
    (Finset.add_sum_erase _ _ (Finset.mem_univ l0)).symm
  have hrest : ∑ l ∈ Finset.univ.erase l0, E l • ι l (g l) =
      ∑ l ∈ Finset.univ.erase l0, E l • ι l (g' l) :=
    Finset.sum_congr rfl fun l hl => by rw [hoff l (Finset.ne_of_mem_erase hl)]
  have h0 : g l0 = g' l0 := by
    apply hι
    have := hg.trans hg'.symm
    rw [hsplit g, hsplit g', hrest, add_left_inj] at this
    exact hE.smul_left_cancel.1 this
  funext l
  by_cases hl : l = l0
  · rw [hl, h0]
  · exact hoff l hl

end Counting

end Assay.Vole
