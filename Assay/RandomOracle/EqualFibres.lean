/-
  Assay - machine-checked cryptographic reference specifications
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/hatter6822/Orbcrypt/blob/main/LICENSE
-/

module

public import Assay.RandomOracle.Sampling
public import Mathlib.Logic.Equiv.Fin.Basic
public import Assay.BinaryField.Bytes

/-!
# Maps with fibres of one size

A verifier parses its challenges out of hash outputs: some of the output's bits, regrouped. Such
a parse sends the uniform law on outputs to the uniform law on challenges, because all its fibres
have one size. `Assay.EqualFibres f K` says that every fibre of `f` has `K` elements; it is kept
by composing with bijections on either side, holds for a projection of a product, and so for the
restriction of functions along an injective map (`equalFibres_restrict`), which is how a parse
of bits reads its challenge.

## Main definitions

* `Assay.EqualFibres` — every fibre has `K` elements.

## Main results

* `Assay.equalFibres_restrict` — restricting functions `N → X` along an injective `ι : A → N`
  has fibres of `|X|^(|N| - |A|)` elements.
* `Assay.EqualFibres.prEvent_uniformSample_comp` — such a map keeps the uniform law.
* `Assay.testBit_finBitsEquiv_symm` — the bits of the number with given bits.
-/

@[expose] public section

open OracleComp

namespace Assay

open Classical in
/-- **Every fibre of `f` has `K` elements.** -/
def EqualFibres {α β : Type} [Fintype α] (f : α → β) (K : ℕ) : Prop :=
  ∀ b, (Finset.univ.filter fun a => f a = b).card = K

variable {α β γ : Type}

open Classical in
/-- Precomposing with a bijection keeps the fibres' size. -/
theorem EqualFibres.comp_equiv [Fintype α] [Fintype β] {f : β → γ} {K : ℕ} (h : EqualFibres f K)
    (e : α ≃ β) :
    EqualFibres (f ∘ e) K := by
  intro c
  rw [← h c]
  refine Finset.card_bij (fun a _ => e a) (by simp) (fun _ _ _ _ h => e.injective h) ?_
  intro b hb
  exact ⟨e.symm b, by simpa using hb, by simp⟩

open Classical in
/-- Postcomposing with an injective map keeps the fibres of the points it reaches; with a
bijection, all fibres. -/
theorem EqualFibres.equiv_comp [Fintype α] {f : α → β} {K : ℕ} (h : EqualFibres f K) (e : β ≃ γ) :
    EqualFibres (e ∘ f) K := by
  intro c
  rw [← h (e.symm c)]
  congr 1
  ext a
  simp [Equiv.eq_symm_apply]

open Classical in
/-- The first projection of a product has fibres of `|β|` elements. -/
theorem equalFibres_fst [Fintype α] [Fintype β] :
    EqualFibres (Prod.fst : α × β → α) (Fintype.card β) := by
  intro a
  rw [← Finset.card_univ (α := β)]
  refine (Finset.card_bij (fun x _ => x.2) (by simp) ?_ ?_)
  · rintro ⟨x₁, y₁⟩ h₁ ⟨x₂, y₂⟩ h₂ h
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h₁ h₂
    simp only at h
    rw [h₁, h₂, h]
  · exact fun y _ => ⟨(a, y), by simp, rfl⟩

open Classical in
/-- **Restricting functions along an injective map** has fibres of `|X|^(|N| - |A|)` elements:
the values off the image are free. -/
theorem equalFibres_restrict {A N X : Type} [Fintype A] [Fintype N] [DecidableEq N] [Fintype X]
    {ι : A → N} (hι : Function.Injective ι) :
    EqualFibres (fun g : N → X => g ∘ ι) (Fintype.card X ^ (Fintype.card N - Fintype.card A)) := by
  -- Split a function on `N` into its values on the image of `ι` and off it.
  let e := Equiv.piEquivPiSubtypeProd (fun n => n ∈ Set.range ι) fun _ => X
  let r : A ≃ Set.range ι := Equiv.ofInjective ι hι
  let pre : (Set.range ι → X) ≃ (A → X) := Equiv.arrowCongr r.symm (Equiv.refl X)
  have hf : (fun g : N → X => g ∘ ι) = pre ∘ Prod.fst ∘ e := by
    funext g
    funext a
    simp [pre, e, r, Equiv.arrowCongr, Equiv.piEquivPiSubtypeProd]
  have hcard : Fintype.card {n // n ∉ Set.range ι} = Fintype.card N - Fintype.card A := by
    rw [Fintype.card_subtype_compl, Set.card_range_of_injective hι]
  rw [hf]
  have := ((equalFibres_fst (α := Set.range ι → X)
    (β := ∀ n : {n // n ∉ Set.range ι}, X)).comp_equiv e).equiv_comp pre
  rw [Fintype.card_pi, Finset.prod_const, Finset.card_univ, hcard] at this
  exact this

/-! ## Bits -/

/-- The numbers below `2^k` are their `k` bits. -/
noncomputable def finBitsEquiv (k : ℕ) : Fin (2 ^ k) ≃ (Fin k → Bool) :=
  Equiv.ofBijective (fun x i => x.1.testBit i) <| by
    -- Injective, between sets of `2^k` elements.
    refine (Fintype.bijective_iff_injective_and_card _).2 ⟨fun x y h => ?_, by simp⟩
    refine Fin.ext (Nat.eq_of_testBit_eq fun i => ?_)
    by_cases hi : i < k
    · exact congrFun h ⟨i, hi⟩
    · rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le x.2 (Nat.pow_le_pow_right (by norm_num)
        (by omega))), Nat.testBit_lt_two_pow (lt_of_lt_of_le y.2 (Nat.pow_le_pow_right
        (by norm_num) (by omega)))]

theorem finBitsEquiv_apply (k : ℕ) (x : Fin (2 ^ k)) (i : Fin k) :
    finBitsEquiv k x i = x.1.testBit i := rfl

/-- The bits of the number with bits `f`. -/
theorem testBit_finBitsEquiv_symm {k : ℕ} (f : Fin k → Bool) (i : ℕ) :
    (((finBitsEquiv k).symm f) : ℕ).testBit i = if h : i < k then f ⟨i, h⟩ else false := by
  split_ifs with h
  · exact congrFun ((finBitsEquiv k).apply_symm_apply f) ⟨i, h⟩
  · exact Nat.testBit_lt_two_pow (lt_of_lt_of_le ((finBitsEquiv k).symm f).2
      (Nat.pow_le_pow_right (by norm_num) (by omega)))

/-- Byte strings of length `n` are their `8n` bits, little-endian. -/
noncomputable def byteStringBitsEquiv (n : ℕ) :
    {b : ByteArray // b.size = n} ≃ (Fin (8 * n) → Bool) :=
  (byteStringEquivFin n).trans (finBitsEquiv (8 * n))

theorem byteStringBitsEquiv_apply (n : ℕ) (b : {b : ByteArray // b.size = n}) (i : Fin (8 * n)) :
    byteStringBitsEquiv n b i = (ofLE b.1).testBit i := rfl

/-- **A map with fibres of one size keeps the uniform law.** -/
theorem EqualFibres.prEvent_uniformSample_comp [Fintype α] [Fintype β] [SampleableType α]
    [Nonempty α] [SampleableType β]
    {f : α → β} {K : ℕ} (h : EqualFibres f K) (E : β → Prop) :
    Pr{let a ← ($ᵗ α : ProbComp α)}[E (f a)] = Pr{let b ← ($ᵗ β : ProbComp β)}[E b] := by
  classical
  exact RandomOracle.prEvent_uniformSample_comp_of_card_fiber f (fun b => by convert h b) E

end Assay
