/-
  Assay - machine-checked cryptographic reference specifications
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/hatter6822/Orbcrypt/blob/main/LICENSE
-/

module

public import Mathlib.Algebra.Algebra.Equiv
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Module.Submodule.Basic
public import Mathlib.Data.Fintype.Card
public import Mathlib.Algebra.Module.BigOperators
import Mathlib.Tactic.Abel

@[expose] public section

/-!
# Algebras split by orthogonal idempotents over a square-zero ideal

A `SquareZeroSplitting` of an `F`-algebra `A` is a family `e : ι → A` of
non-zero orthogonal idempotents with sum `1`, together with a two-sided
ideal `J` (a submodule closed under multiplication on both sides) with
`J * J = 0`, such that every element of `A` is a linear combination of the
`e i` modulo `J`. Radical-square-zero path algebras `F[Q]/J²` and their
products with `F^p` carry such a splitting, with `ι` the vertices and `J`
the span of the arrows.

The *link relation* `Linked i j` says that `e i * J * e j ≠ 0`: for a path
algebra it says that there is an arrow from `i` to `j`.

The main theorem, `SquareZeroSplitting.exists_equiv_linked_iff`, says that an
algebra isomorphism `A ≃ₐ[F] B` between split algebras induces a bijection of
the index sets that preserves the link relation in both directions. So the
quiver of a radical-square-zero algebra is an isomorphism invariant.

## Proof outline

1. `J` is determined by the ring structure:
   `x ∈ J ↔ ∀ a, (a * x) * (a * x) = 0` (`mem_iff_forall_sq_eq_zero`), so an
   algebra isomorphism maps `J` onto `J`.
2. The coefficients of an element modulo `J` are unique, additive and
   multiplicative on idempotent coefficient vectors. The images of the `e i`
   are orthogonal, sum to `1` and are non-zero, so every `e' k` appears in
   exactly one image, and every image contains some `e' k`. Doing the same for
   the inverse isomorphism shows the index sets have equal size, which forces
   `φ (e i) ≡ e' (τ i) (mod J)` for a bijection `τ`.
3. Since `J * J = 0`, `(e + n) * y * (e' + n') = e * y * e'` for `n, n', y ∈ J`,
   so the link relation transfers along `τ`.
-/

namespace Assay

open Finset

/-- A family of orthogonal idempotents with sum `1` that splits `A` over a
square-zero two-sided ideal `J`. -/
structure SquareZeroSplitting (F A ι : Type*) [Field F] [Ring A] [Algebra F A]
    [Fintype ι] [DecidableEq ι] where
  /-- The idempotents. -/
  e : ι → A
  /-- The square-zero ideal. -/
  J : Submodule F A
  mul_e : ∀ i j, e i * e j = if i = j then e i else 0
  sum_e : ∑ i, e i = 1
  e_ne_zero : ∀ i, e i ≠ 0
  mul_mem_left : ∀ a x, x ∈ J → a * x ∈ J
  mul_mem_right : ∀ a x, x ∈ J → x * a ∈ J
  mul_eq_zero : ∀ x y, x ∈ J → y ∈ J → x * y = 0
  exists_coeff : ∀ a, ∃ c : ι → F, a - ∑ i, c i • e i ∈ J

namespace SquareZeroSplitting

variable {F A B ι κ : Type*} [Field F] [Ring A] [Algebra F A] [Ring B] [Algebra F B]
  [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-- `i` is linked to `j` when `e i * J * e j ≠ 0`. -/
def Linked (S : SquareZeroSplitting F A ι) (i j : ι) : Prop :=
  ∃ x ∈ S.J, x ≠ 0 ∧ S.e i * x * S.e j = x

variable (S : SquareZeroSplitting F A ι)

/-- Left multiplication by `e k` picks out the `k`-th term of a combination. -/
theorem e_mul_sum (c : ι → F) (k : ι) : S.e k * ∑ i, c i • S.e i = c k • S.e k := by
  rw [Finset.mul_sum]
  simp_rw [mul_smul_comm, S.mul_e, smul_ite, smul_zero]
  simp [Finset.sum_ite_eq]

/-- Right multiplication by `e k` picks out the `k`-th term of a combination. -/
theorem sum_mul_e (c : ι → F) (k : ι) : (∑ i, c i • S.e i) * S.e k = c k • S.e k := by
  rw [Finset.sum_mul]
  simp_rw [smul_mul_assoc, S.mul_e, smul_ite, smul_zero]
  simp [Finset.sum_ite_eq']

/-- Products of combinations multiply coefficientwise. -/
theorem sum_mul_sum (c d : ι → F) :
    (∑ i, c i • S.e i) * (∑ i, d i • S.e i) = ∑ i, (c i * d i) • S.e i := by
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [smul_mul_assoc, S.e_mul_sum, smul_smul]

/-- A scalar multiple of an idempotent `e k` lies in `J` only when the
scalar is `0`. -/
theorem eq_zero_of_smul_e_mem {c : F} {k : ι} (h : c • S.e k ∈ S.J) : c = 0 := by
  have h2 := S.mul_eq_zero _ _ h h
  rw [smul_mul_smul_comm, S.mul_e] at h2
  simp only [↓reduceIte] at h2
  by_contra hc
  apply S.e_ne_zero k
  have hcc : c * c ≠ 0 := mul_ne_zero hc hc
  calc S.e k = (c * c)⁻¹ • ((c * c) • S.e k) := by rw [smul_smul, inv_mul_cancel₀ hcc, one_smul]
    _ = 0 := by rw [h2, smul_zero]

/-- A combination of the idempotents lies in `J` only when all its
coefficients vanish. -/
theorem coeff_eq_zero_of_sum_mem {c : ι → F} (h : ∑ i, c i • S.e i ∈ S.J) (k : ι) :
    c k = 0 := by
  apply S.eq_zero_of_smul_e_mem (k := k)
  have := S.mul_mem_right (S.e k) _ (S.mul_mem_left (S.e k) _ h)
  rwa [S.e_mul_sum, smul_mul_assoc, S.mul_e, ite_eq_left rfl] at this

/-- The coefficients of an element modulo `J` are unique. -/
theorem coeff_unique {a : A} {c d : ι → F} (hc : a - ∑ i, c i • S.e i ∈ S.J)
    (hd : a - ∑ i, d i • S.e i ∈ S.J) : c = d := by
  funext k
  have h : ∑ i, (d i - c i) • S.e i ∈ S.J := by
    have h' := S.J.sub_mem hc hd
    rw [sub_sub_sub_cancel_left] at h'
    simpa [sub_smul, Finset.sum_sub_distrib] using h'
  exact (sub_eq_zero.mp (S.coeff_eq_zero_of_sum_mem h k)).symm

/-- Coefficients modulo `J` multiply. -/
theorem mul_sub_sum_mem {a b : A} {c d : ι → F} (ha : a - ∑ i, c i • S.e i ∈ S.J)
    (hb : b - ∑ i, d i • S.e i ∈ S.J) :
    a * b - ∑ i, (c i * d i) • S.e i ∈ S.J := by
  have key : a * b - ∑ i, (c i * d i) • S.e i =
      (a - ∑ i, c i • S.e i) * b + (∑ i, c i • S.e i) * (b - ∑ i, d i • S.e i) := by
    rw [← S.sum_mul_sum, sub_mul, mul_sub]
    abel
  rw [key]
  exact S.J.add_mem (S.mul_mem_right _ _ ha) (S.mul_mem_left _ _ hb)

/-- Coefficients modulo `J` add over a finite sum. -/
theorem sum_sub_sum_mem {α : Type*} (s : Finset α) (a : α → A) (c : α → ι → F)
    (h : ∀ x ∈ s, a x - ∑ i, c x i • S.e i ∈ S.J) :
    ∑ x ∈ s, a x - ∑ i, (∑ x ∈ s, c x i) • S.e i ∈ S.J := by
  have key : ∑ x ∈ s, a x - ∑ i, (∑ x ∈ s, c x i) • S.e i =
      ∑ x ∈ s, (a x - ∑ i, c x i • S.e i) := by
    simp_rw [Finset.sum_smul]
    rw [Finset.sum_comm (s := Finset.univ), Finset.sum_sub_distrib]
  rw [key]
  exact Submodule.sum_mem _ h

/-- `J` is determined by the ring structure: `x ∈ J` exactly when
`(a * x)² = 0` for every `a`. -/
theorem mem_iff_forall_sq_eq_zero (x : A) : x ∈ S.J ↔ ∀ a, (a * x) * (a * x) = 0 := by
  constructor
  · intro hx a
    exact S.mul_eq_zero _ _ (S.mul_mem_left a x hx) (S.mul_mem_left a x hx)
  · intro h
    obtain ⟨c, hc⟩ := S.exists_coeff x
    have hzero : ∀ k, c k = 0 := by
      intro k
      have htn : S.e k * (x - ∑ i, c i • S.e i) ∈ S.J := S.mul_mem_left _ _ hc
      have hek : S.e k * x = c k • S.e k + S.e k * (x - ∑ i, c i • S.e i) := by
        rw [mul_sub, S.e_mul_sum]
        abel
      have hss : (c k • S.e k) * (c k • S.e k) = (c k * c k) • S.e k := by
        rw [smul_mul_smul_comm, S.mul_e, ite_eq_left rfl]
      have hsq := h (S.e k)
      rw [hek] at hsq
      have hmem : (c k * c k) • S.e k ∈ S.J := by
        set t := S.e k * (x - ∑ i, c i • S.e i)
        have hrest : (c k • S.e k) * t + t * (c k • S.e k) + t * t ∈ S.J :=
          S.J.add_mem (S.J.add_mem (S.mul_mem_left _ _ htn) (S.mul_mem_right _ _ htn))
            (S.mul_mem_left _ _ htn)
        have heq : (c k * c k) • S.e k = -((c k • S.e k) * t + t * (c k • S.e k) + t * t) := by
          rw [← hss, eq_neg_iff_add_eq_zero, ← hsq]
          simp only [add_mul, mul_add]
          abel
        rw [heq]
        exact S.J.neg_mem hrest
      exact mul_self_eq_zero.mp (S.eq_zero_of_smul_e_mem hmem)
    have hsum : ∑ i, c i • S.e i = 0 := by simp [hzero]
    rwa [hsum, sub_zero] at hc

/-- If `n, n', y ∈ J`, perturbing the outer factors of `a * y * b` by `n`
and `n'` does not change the product. -/
theorem add_mul_mul_add {y n n' : A} (a b : A) (hy : y ∈ S.J) (hn : n ∈ S.J)
    (hn' : n' ∈ S.J) : (a + n) * y * (b + n') = a * y * b := by
  rw [add_mul, S.mul_eq_zero n y hn hy, add_zero, mul_add,
    S.mul_eq_zero _ _ (S.mul_mem_left a y hy) hn', add_zero]

/-! ### Transport along an algebra isomorphism -/

variable (T : SquareZeroSplitting F B κ) (φ : A ≃ₐ[F] B)

/-- An algebra isomorphism maps `J` onto `J`. -/
theorem map_mem_iff (x : A) : φ x ∈ T.J ↔ x ∈ S.J := by
  rw [S.mem_iff_forall_sq_eq_zero, T.mem_iff_forall_sq_eq_zero]
  constructor
  · intro h a
    apply φ.injective
    rw [map_zero, ← h (φ a)]
    simp only [map_mul]
  · intro h b
    obtain ⟨a, rfl⟩ := φ.surjective b
    simp only [← map_mul, h a, map_zero]

/-- The image of each `e i` is, modulo `J`, the sum of the `e' k` over the
fibre of `i` under a surjection `ρ : κ → ι`. -/
theorem exists_surjective_map_e_sub_mem :
    ∃ ρ : κ → ι, Function.Surjective ρ ∧
      ∀ i, φ (S.e i) - ∑ k, (if ρ k = i then (1 : F) else 0) • T.e k ∈ T.J := by
  classical
  set c : ι → κ → F := fun i => (T.exists_coeff (φ (S.e i))).choose with hc_def
  have hc : ∀ i, φ (S.e i) - ∑ k, c i k • T.e k ∈ T.J := fun i =>
    (T.exists_coeff (φ (S.e i))).choose_spec
  -- Orthogonality: distinct images have disjoint coefficient supports.
  have horth : ∀ i j, i ≠ j → ∀ k, c i k * c j k = 0 := by
    intro i j hij k
    have hprod := T.mul_sub_sum_mem (hc i) (hc j)
    rw [← map_mul, S.mul_e, ite_eq_right hij, map_zero] at hprod
    have h0 : (0 : B) - ∑ k, (0 : κ → F) k • T.e k ∈ T.J := by simp
    exact congrFun (T.coeff_unique hprod h0) k
  -- Completeness: the coefficients of the images sum to `1`.
  have hsum : ∀ k, ∑ i, c i k = 1 := by
    have hs := T.sum_sub_sum_mem Finset.univ (fun i => φ (S.e i)) c (fun i _ => hc i)
    rw [← map_sum, S.sum_e, map_one] at hs
    have h1 : (1 : B) - ∑ k, (fun _ => (1 : F)) k • T.e k ∈ T.J := by simp [T.sum_e]
    exact fun k => congrFun (T.coeff_unique hs h1) k
  -- Each image has a non-zero coefficient.
  have hne : ∀ i, ∃ k, c i k ≠ 0 := by
    intro i
    by_contra hall
    push Not at hall
    have hmem : φ (S.e i) ∈ T.J := by simpa [hall] using hc i
    have hsq := T.mul_eq_zero _ _ hmem hmem
    rw [← map_mul, S.mul_e, ite_eq_left rfl, map_eq_zero_iff φ φ.injective] at hsq
    exact S.e_ne_zero i hsq
  -- Each `k` lies in the support of exactly one image.
  have hex : ∀ k, ∃ i, c i k ≠ 0 := by
    intro k
    by_contra hall
    push Not at hall
    have := hsum k
    simp [hall] at this
  choose ρ hρ using hex
  have huniq : ∀ i k, c i k ≠ 0 → ρ k = i := by
    intro i k hik
    by_contra hne'
    exact mul_ne_zero (hρ k) hik (horth _ _ hne' k)
  have hval : ∀ i k, c i k = if ρ k = i then 1 else 0 := by
    intro i k
    split_ifs with h
    · subst h
      rw [← hsum k, Finset.sum_eq_single (ρ k)]
      · intro j _ hj
        by_contra hjk
        exact hj (huniq j k hjk).symm
      · simp
    · by_contra hik
      exact h (huniq i k hik)
  refine ⟨ρ, fun i => ?_, fun i => ?_⟩
  · obtain ⟨k, hk⟩ := hne i
    exact ⟨k, huniq i k hk⟩
  · have := hc i
    simp_rw [hval] at this
    exact this

include S T φ in
/-- Split algebras that are isomorphic have index sets of the same size. -/
theorem card_eq : Fintype.card ι = Fintype.card κ := by
  obtain ⟨ρ, hρ, -⟩ := S.exists_surjective_map_e_sub_mem T φ
  obtain ⟨ρ', hρ', -⟩ := T.exists_surjective_map_e_sub_mem S φ.symm
  exact le_antisymm (Fintype.card_le_of_surjective ρ hρ) (Fintype.card_le_of_surjective ρ' hρ')

/-- An algebra isomorphism of split algebras sends each `e i` to some
`e' (τ i)` modulo `J`, for a bijection `τ` of the index sets. -/
theorem exists_equiv_map_e_sub_mem :
    ∃ τ : ι ≃ κ, ∀ i, φ (S.e i) - T.e (τ i) ∈ T.J := by
  obtain ⟨ρ, hρ, hspec⟩ := S.exists_surjective_map_e_sub_mem T φ
  have hbij : Function.Bijective ρ :=
    (Fintype.bijective_iff_surjective_and_card ρ).mpr ⟨hρ, (S.card_eq T φ).symm⟩
  set τ : ι ≃ κ := (Equiv.ofBijective ρ hbij).symm
  refine ⟨τ, fun i => ?_⟩
  have hfib : ∀ k, (ρ k = i) ↔ (τ i = k) := by
    intro k
    constructor
    · rintro rfl
      exact (Equiv.ofBijective ρ hbij).symm_apply_apply k
    · rintro rfl
      exact (Equiv.ofBijective ρ hbij).apply_symm_apply i
  have hsum : ∑ k, (if ρ k = i then (1 : F) else 0) • T.e k = T.e (τ i) := by
    simp_rw [hfib, ite_smul, one_smul, zero_smul]
    simp
  rw [← hsum]
  exact hspec i

include φ in
/-- **Link invariance.** An algebra isomorphism between split algebras
induces a bijection of the index sets preserving the link relation in both
directions. -/
theorem exists_equiv_linked_iff :
    ∃ τ : ι ≃ κ, ∀ i j, S.Linked i j ↔ T.Linked (τ i) (τ j) := by
  obtain ⟨τ, hτ⟩ := S.exists_equiv_map_e_sub_mem T φ
  have hdec : ∀ i, φ (S.e i) = T.e (τ i) + (φ (S.e i) - T.e (τ i)) := fun i => by abel
  -- For `y ∈ J'`, `φ (e i) * y * φ (e j) = e' (τ i) * y * e' (τ j)`.
  have hsand : ∀ i j y, y ∈ T.J → φ (S.e i) * y * φ (S.e j) = T.e (τ i) * y * T.e (τ j) := by
    intro i j y hy
    rw [hdec i, hdec j]
    exact T.add_mul_mul_add _ _ hy (hτ i) (hτ j)
  refine ⟨τ, fun i j => ⟨?_, ?_⟩⟩
  · rintro ⟨x, hx, hx0, hxe⟩
    refine ⟨φ x, (S.map_mem_iff T φ x).mpr hx, ?_, ?_⟩
    · exact (map_ne_zero_iff φ φ.injective).mpr hx0
    · rw [← hsand i j _ ((S.map_mem_iff T φ x).mpr hx), ← map_mul, ← map_mul, hxe]
  · rintro ⟨y, hy, hy0, hye⟩
    obtain ⟨x, rfl⟩ := φ.surjective y
    refine ⟨x, (S.map_mem_iff T φ x).mp hy, ?_, ?_⟩
    · rintro rfl
      exact hy0 (map_zero φ)
    · apply φ.injective
      rw [map_mul, map_mul, hsand i j _ hy, hye]

end SquareZeroSplitting

end Assay
