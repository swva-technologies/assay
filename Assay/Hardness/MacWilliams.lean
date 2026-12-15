/-
  Assay - machine-checked cryptographic reference specifications
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/hatter6822/Orbcrypt/blob/main/LICENSE
-/

module
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.LinearAlgebra.Quotient.Card
public import Mathlib.InformationTheory.Hamming
public import Mathlib.Logic.Equiv.Fintype
public import Assay.Hardness.LinearCode

/-!
# The MacWilliams extension theorem

Over a finite field, a linear map on a linear code that preserves Hamming weight is the
restriction of a monomial map (MacWilliams, 1962). So two codes are monomially equivalent
exactly when some linear bijection between them preserves Hamming weight
(`areMonomialEquivalentLinear_iff_exists_isometry`).

The proof counts. Write `ℓ i` for the coordinate functionals of `C` and `μ i` for those of the
image, both as functionals on `C`. For a subspace `U` of `C`, a functional that does not vanish
on `U` is nonzero at exactly `(q - 1) |U| / q` of its points, so summing weights over `U`
counts the functionals that do not vanish on `U` (`card_mul_sum_card_filter`). Equal weights
therefore give, for every `U`, as many `ℓ i` as `μ i` vanishing on `U`
(`card_filter_le_ker_eq`). Taking `U = C` and `U = ker ξ` shows that every line of functionals
holds as many `ℓ i` as `μ i` (`card_filter_span_eq`). Matching the coordinates line by line
gives the permutation, and the scalars relating `ℓ i` to its partner give the monomial map.

## Main results

* `Assay.exists_monoCode_eq_of_hammingNorm_eq` — the extension theorem.
* `Assay.areMonomialEquivalentLinear_iff_exists_isometry` — monomial equivalence is the
  existence of a linear Hamming isometry between the codes.
-/

@[expose] public section

namespace Assay

open Finset

variable {F : Type*} [Field F] [Fintype F] {V : Type*} [AddCommGroup V] [Module F V]

/-- A nonzero functional on a finite space has kernel of index `q`. -/
theorem card_eq_card_mul_card_ker (g : V →ₗ[F] F) (hg : g ≠ 0) [Fintype V] :
    Nat.card V = Fintype.card F * Nat.card (LinearMap.ker g) := by
  have hr : LinearMap.range g = ⊤ := by
    rcases Ideal.eq_bot_or_top (LinearMap.range g) with h | h
    · exact absurd (LinearMap.range_eq_bot.mp h) hg
    · exact h
  rw [Submodule.card_eq_card_quotient_mul_card (LinearMap.ker g), mul_comm,
    Nat.card_congr ((g.quotKerEquivRange).toEquiv.trans
      ((LinearEquiv.ofEq _ _ hr).trans (LinearEquiv.ofTop (⊤ : Submodule F F) rfl)).toEquiv),
    Nat.card_eq_fintype_card]

open Classical in
/-- `q · #{u ∈ U | g u ≠ 0}` is `0` if `g` vanishes on `U` and `(q - 1) |U|` otherwise. -/
theorem card_mul_filter_ne_zero [DecidableEq F] [Fintype V] (U : Submodule F V) (g : V →ₗ[F] F) :
    Fintype.card F * (univ.filter fun u : U => g u ≠ 0).card =
      if U ≤ LinearMap.ker g then 0 else (Fintype.card F - 1) * Fintype.card U := by
  split_ifs with hU
  · rw [Finset.card_eq_zero.mpr, mul_zero]
    exact Finset.filter_eq_empty_iff.mpr fun u _ h => h (hU u.2)
  · set g' := g ∘ₗ U.subtype
    have hg' : g' ≠ 0 := by
      intro h; apply hU; intro u hu
      exact LinearMap.congr_fun h ⟨u, hu⟩
    have hcard := card_eq_card_mul_card_ker g' hg'
    have hfil : (univ.filter fun u : U => g u ≠ 0).card + Nat.card (LinearMap.ker g') =
        Fintype.card U := by
      rw [Nat.card_eq_fintype_card, Fintype.card_subtype, ← Finset.card_union_of_disjoint]
      · congr 1; ext u; simp [g', LinearMap.mem_ker, em']
      · exact Finset.disjoint_filter.mpr fun u _ h h' => h (by simpa [g'] using h')
    rw [Nat.card_eq_fintype_card] at hcard
    have hq : 1 ≤ Fintype.card F := Fintype.card_pos
    rw [hcard] at hfil ⊢
    have ha : (univ.filter fun u : U => g u ≠ 0).card =
        Fintype.card F * Nat.card (LinearMap.ker g') - Nat.card (LinearMap.ker g') := by omega
    rw [ha, Nat.mul_sub, Nat.sub_mul, one_mul]

variable {ι : Type*} [Fintype ι]

open Classical in
/-- Summing the number of functionals nonzero at `u` over `u ∈ U`, times `q`. -/
theorem card_mul_sum_card_filter [DecidableEq F] [Fintype V] (U : Submodule F V) (ℓ : ι → V →ₗ[F] F) :
    Fintype.card F * ∑ u : U, (univ.filter fun i => ℓ i u ≠ 0).card =
      (Fintype.card F - 1) * Fintype.card U *
        (univ.filter fun i => ¬ U ≤ LinearMap.ker (ℓ i)).card := by
  simp_rw [Finset.card_filter]
  rw [Finset.sum_comm, Finset.mul_sum]
  simp_rw [← Finset.card_filter, card_mul_filter_ne_zero, Finset.card_filter, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  split_ifs <;> simp

open Classical in
/-- **Counting by subspaces.** Two families of functionals with the same number of nonzero
values at every point vanish on the same number of members on every subspace. -/
theorem card_filter_le_ker_eq [DecidableEq F] [Fintype V] {ℓ μ : ι → V →ₗ[F] F}
    (h : ∀ v, (univ.filter fun i => ℓ i v ≠ 0).card = (univ.filter fun i => μ i v ≠ 0).card)
    (U : Submodule F V) :
    (univ.filter fun i => U ≤ LinearMap.ker (ℓ i)).card =
      (univ.filter fun i => U ≤ LinearMap.ker (μ i)).card := by
  have hpos : 0 < (Fintype.card F - 1) * Fintype.card U := by
    have := Fintype.one_lt_card (α := F)
    exact Nat.mul_pos (by omega) Fintype.card_pos
  have hne := card_mul_sum_card_filter U ℓ
  rw [show (∑ u : U, (univ.filter fun i => ℓ i u ≠ 0).card) =
      ∑ u : U, (univ.filter fun i => μ i u ≠ 0).card from
        Finset.sum_congr rfl fun u _ => h u, card_mul_sum_card_filter U μ] at hne
  have hne := Nat.eq_of_mul_eq_mul_left hpos hne
  have hl := Finset.card_filter_add_card_filter_not (s := univ)
    (fun i => U ≤ LinearMap.ker (ℓ i))
  have hm := Finset.card_filter_add_card_filter_not (s := univ)
    (fun i => U ≤ LinearMap.ker (μ i))
  omega

omit [Fintype F] in
/-- A functional vanishes on the kernel of a nonzero functional `ξ` exactly when it spans the
same line as `ξ` or is zero. -/
theorem ker_le_ker_iff {ξ ℓ : V →ₗ[F] F} :
    LinearMap.ker ξ ≤ LinearMap.ker ℓ ↔
      Submodule.span F {ℓ} = Submodule.span F {ξ} ∨ ℓ = 0 := by
  constructor
  · intro h
    have hmem : ℓ ∈ Submodule.span F (Set.range fun _ : Unit => ξ) :=
      mem_span_of_iInf_ker_le_ker (L := fun _ : Unit => ξ) (by simpa using h)
    rw [Set.range_const, Submodule.mem_span_singleton] at hmem
    obtain ⟨a, rfl⟩ := hmem
    by_cases ha : a = 0
    · right; simp [ha]
    · left; exact Submodule.span_singleton_smul_eq (IsUnit.mk0 a ha) ξ
  · rintro (h | rfl)
    · have hmem : ℓ ∈ Submodule.span F {ξ} := h ▸ Submodule.mem_span_singleton_self ℓ
      obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hmem
      intro v hv
      simp only [LinearMap.mem_ker] at hv ⊢
      simp [hv]
    · intro v _; simp

open Classical in
/-- **Same lines, same multiplicities.** Two families of functionals with the same number of
nonzero values at every point have, for every subspace `W` of functionals, the same number of
members spanning `W`. -/
theorem card_filter_span_eq [DecidableEq F] [Fintype V] {ℓ μ : ι → V →ₗ[F] F}
    (h : ∀ v, (univ.filter fun i => ℓ i v ≠ 0).card = (univ.filter fun i => μ i v ≠ 0).card)
    (W : Submodule F (V →ₗ[F] F)) :
    (univ.filter fun i => Submodule.span F {ℓ i} = W).card =
      (univ.filter fun i => Submodule.span F {μ i} = W).card := by
  by_cases hW : ∃ ξ, Submodule.span F {ξ} = W
  swap
  · push Not at hW
    rw [Finset.filter_false_of_mem fun i _ => hW (ℓ i),
      Finset.filter_false_of_mem fun i _ => hW (μ i)]
  obtain ⟨ξ, rfl⟩ := hW
  have hzero : ∀ ν : ι → V →ₗ[F] F, (univ.filter fun i => ν i = 0) =
      univ.filter fun i => (⊤ : Submodule F V) ≤ LinearMap.ker (ν i) := fun ν => by
    ext i; simp [top_le_iff, LinearMap.ker_eq_top]
  by_cases hξ : ξ = 0
  · subst hξ
    have hz : ∀ ν : ι → V →ₗ[F] F, (univ.filter fun i =>
        Submodule.span F {ν i} = Submodule.span F {(0 : V →ₗ[F] F)}) =
          univ.filter fun i => ν i = 0 := fun ν => by
      ext i; simp
    rw [hz, hz, hzero, hzero]
    exact card_filter_le_ker_eq h ⊤
  · have hsplit : ∀ ν : ι → V →ₗ[F] F,
        (univ.filter fun i => LinearMap.ker ξ ≤ LinearMap.ker (ν i)).card =
          (univ.filter fun i => Submodule.span F {ν i} = Submodule.span F {ξ}).card +
            (univ.filter fun i => ν i = 0).card := fun ν => by
      rw [← Finset.card_union_of_disjoint, ← Finset.filter_or]
      · congr 1; ext i; simp [ker_le_ker_iff]
      · refine Finset.disjoint_filter.mpr fun i _ hs hz => hξ ?_
        rw [hz, Submodule.span_singleton_eq_bot.mpr rfl, eq_comm,
          Submodule.span_singleton_eq_bot] at hs
        exact hs
    have h1 := hsplit ℓ
    have h2 := hsplit μ
    rw [card_filter_le_ker_eq h] at h1
    rw [hzero ℓ, card_filter_le_ker_eq h ⊤, ← hzero μ] at h1
    omega

/-- **The MacWilliams extension theorem**, for linear codes over a finite field: a linear map on a
code that preserves Hamming weight is the restriction of a monomial map. -/
theorem exists_monoCode_eq_of_hammingNorm_eq [DecidableEq F] {C : Submodule F (ι → F)}
    (φ : C →ₗ[F] (ι → F)) (hφ : ∀ c : C, hammingNorm (φ c) = hammingNorm (c : ι → F)) :
    ∃ (π : Equiv.Perm ι) (d : ι → Fˣ), ∀ c : C, monoCode π d (c : ι → F) = φ c := by
  classical
  -- The coordinate functionals of `C` and of its image have equal multiplicities on each line.
  let ℓ : ι → C →ₗ[F] F := fun i => LinearMap.proj i ∘ₗ C.subtype
  let μ : ι → C →ₗ[F] F := fun i => LinearMap.proj i ∘ₗ φ
  have h : ∀ v : C, (univ.filter fun i => ℓ i v ≠ 0).card =
      (univ.filter fun i => μ i v ≠ 0).card := fun v => (hφ v).symm
  have hfib := card_filter_span_eq h
  -- Match them up line by line.
  let e : ι ≃ ι := Equiv.ofFiberEquiv (f := fun i => Submodule.span F {ℓ i})
    (g := fun i => Submodule.span F {μ i}) fun W =>
      Fintype.equivOfCardEq (by rw [Fintype.card_subtype, Fintype.card_subtype]; exact hfib W)
  have he : ∀ i, Submodule.span F {μ (e i)} = Submodule.span F {ℓ i} := fun i =>
    Equiv.ofFiberEquiv_map (f := fun i => Submodule.span F {ℓ i})
      (g := fun i => Submodule.span F {μ i}) _ i
  have hz : ∀ i, ∃ z : Fˣ, z • ℓ i = μ (e i) := fun i =>
    (Submodule.span_singleton_eq_span_singleton).mp (he i).symm
  choose z hz using hz
  refine ⟨e, fun j => z (e.symm j), fun c => funext fun j => ?_⟩
  have := LinearMap.congr_fun (hz (e.symm j)) c
  simp only [Equiv.apply_symm_apply] at this
  simp only [monoCode_apply]
  exact this

/-- **Monomial equivalence is linear Hamming isometry.** Over a finite field, `C` and `C'` are
monomially equivalent exactly when some linear map on `C` with image `C'` preserves Hamming
weight. -/
theorem areMonomialEquivalentLinear_iff_exists_isometry [DecidableEq F] (C C' : Submodule F (ι → F)) :
    AreMonomialEquivalentLinear C C' ↔
      ∃ φ : C →ₗ[F] (ι → F), (∀ c : C, hammingNorm (φ c) = hammingNorm (c : ι → F)) ∧
        LinearMap.range φ = C' := by
  constructor
  · rintro ⟨π, d, rfl⟩
    refine ⟨monoCode π d ∘ₗ C.subtype, fun c => ?_, ?_⟩
    · simp only [hammingNorm, LinearMap.comp_apply, Submodule.coe_subtype, ne_eq,
        monoCode_apply, mul_eq_zero, Units.ne_zero, false_or]
      exact Finset.card_bij (fun i _ => π.symm i) (by simp)
        (fun _ _ _ _ h => π.symm.injective h) fun j hj => ⟨π j, by simpa using hj, by simp⟩
    · rw [LinearMap.range_comp, Submodule.range_subtype]
  · rintro ⟨φ, hφ, rfl⟩
    obtain ⟨π, d, h⟩ := exists_monoCode_eq_of_hammingNorm_eq φ hφ
    refine ⟨π, d, ?_⟩
    ext y
    simp only [Submodule.mem_map, LinearMap.mem_range]
    constructor
    · rintro ⟨x, hx, rfl⟩; exact ⟨⟨x, hx⟩, (h ⟨x, hx⟩).symm⟩
    · rintro ⟨c, rfl⟩; exact ⟨c, c.2, h c⟩

end Assay
