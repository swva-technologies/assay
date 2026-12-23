/-
  Assay - machine-checked cryptographic reference specifications
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/hatter6822/Orbcrypt/blob/main/LICENSE
-/

module
public import VCVio.OracleComp.EvalDist.Sum
public import VCVio.OracleComp.Constructions.SampleableType.Measure
public import Assay.BinaryField.Bytes
public import Assay.Kat.Bytes

/-!
# Uniform samples and common prefixes

Bounds used by the game hops of byte-level schemes:

* `measureETVDist_bind_le_of_mem_support`, `measureETVDist_bind_le_prEvent_add`: after a common
  prefix, the total variation is at most a bound on the continuations over the prefix's support,
  plus the probability of the event off which that bound holds. Neither needs measurability.
* `prEvent_uniform_mem_le`, `prEvent_uniform_suffix_mem_le`: a uniform value read injectively as
  bytes, or the last `n` bytes of a uniform byte string, lies in a set `B` with probability at most
  `|B|` over the number of values.
* `uniformBytes`: a uniform byte string of a given length.
-/

@[expose] public section

open OracleComp MeasureTheory

namespace Assay.RandomOracle

/-- A uniform bound on the continuations over the support of a common prefix bounds the total
variation after it. -/
theorem measureETVDist_bind_le_of_mem_support {α β : Type} [MeasurableSpace β] (oa : ProbComp α)
    (f g : α → ProbComp β) {δ : ENNReal}
    (h : ∀ a ∈ support oa, measureETVDist (f a) (g a) ≤ δ) :
    measureETVDist (oa >>= f) (oa >>= g) ≤ δ :=
  calc measureETVDist (oa >>= f) (oa >>= g)
      ≤ ∑' x, Pr{let y ← oa}[y = x] * measureETVDist (f x) (g x) :=
        OracleComp.measureETVDist_bind_left_le_tsum oa f g
    _ ≤ ∑' x, Pr{let y ← oa}[y = x] * δ := by
        refine tsum_le_tsum fun x => ?_
        by_cases hx : x ∈ support oa
        · exact mul_le_mul' le_rfl (h x hx)
        · rw [prEvent_eq_zero_of_not_mem_support _ hx]
          simp
    _ = δ := by rw [ENNReal.tsum_mul_right, tsum_prEvent_eq_one, one_mul]

open Classical in
/-- The total variation after a common prefix is at most the probability of an event of the
prefix plus a bound on the continuations off that event. -/
theorem measureETVDist_bind_le_prEvent_add {α β : Type} [MeasurableSpace β] (oa : ProbComp α)
    (f g : α → ProbComp β) (E : α → Prop) {δ : ENNReal}
    (h : ∀ a ∈ support oa, ¬ E a → measureETVDist (f a) (g a) ≤ δ) :
    measureETVDist (oa >>= f) (oa >>= g) ≤ Pr{let a ← oa}[E a] + δ :=
  calc measureETVDist (oa >>= f) (oa >>= g)
      ≤ ∑' x, Pr{let y ← oa}[y = x] * measureETVDist (f x) (g x) :=
        OracleComp.measureETVDist_bind_left_le_tsum oa f g
    _ ≤ ∑' x, ((if E x then Pr{let y ← oa}[y = x] else 0) + Pr{let y ← oa}[y = x] * δ) := by
        refine tsum_le_tsum fun x => ?_
        by_cases hx : x ∈ support oa
        · by_cases hE : E x
          · simp only [hE, ↓reduceIte]
            exact (mul_le_of_le_one_right' (measureETVDist_le_one _ _)).trans le_self_add
          · simp only [hE, ↓reduceIte, zero_add]
            exact mul_le_mul' le_rfl (h x hx hE)
        · rw [prEvent_eq_zero_of_not_mem_support _ hx]
          simp
    _ = Pr{let a ← oa}[E a] + δ := by
        rw [tsum_add, ENNReal.tsum_mul_right, tsum_prEvent_eq_one, one_mul,
          prEvent_eq_tsum_ite]
/-- A uniform value, read injectively as a byte string, lies in a set of byte strings with
probability at most the set's size over the number of values. -/
theorem prEvent_uniform_mem_le {V : Type} [Fintype V] [SampleableType V] (f : V → ByteArray)
    (hf : Function.Injective f) (B : Set ByteArray) :
    Pr{let v ← ($ᵗ V)}[f v ∈ B] ≤ (B.encard : ENNReal) / Fintype.card V := by
  let : MeasurableSpace V := ⊤
  rw [prEvent_eq_evalDist_of_discrete]
  have hpre : ({x | f x ∈ B} : Set V).encard ≤ B.encard := by
    rw [← hf.encard_image]
    exact Set.encard_le_encard (Set.image_subset_iff.2 fun x hx => hx)
  cases hn : B.encard using ENat.recTopCoe with
  | top =>
    simp only [ENat.toENNReal_top]
    rw [ENNReal.top_div_of_ne_top (ENNReal.natCast_ne_top _)]
    exact le_top
  | coe n =>
    refine (SampleableType.evalDist_uniformSample_le_of_encard_le _ n (hpre.trans hn.le)).trans ?_
    simp

/-- The last `n` bytes of a uniform byte string of length `m + n` lie in a set `B` with probability
at most `|B| / 2^(8n)`. -/
theorem prEvent_uniform_suffix_mem_le (m n : ℕ) [SampleableType {b : ByteArray // b.size = m + n}]
    (B : Set ByteArray) :
    Pr{let v ← ($ᵗ {b : ByteArray // b.size = m + n})}[v.1.extract m (m + n) ∈ B] ≤
      (B.encard : ENNReal) / 2 ^ (8 * n) := by
  let : MeasurableSpace {b : ByteArray // b.size = m + n} := ⊤
  rw [prEvent_eq_evalDist_of_discrete]
  set e := Assay.byteStringAppendEquiv m n
  set T : Set {b : ByteArray // b.size = n} := Subtype.val ⁻¹' B
  have hT : T.encard ≤ B.encard := by
    rw [← Subtype.val_injective.encard_image]
    exact Set.encard_le_encard (Set.image_subset_iff.2 fun x hx => hx)
  have hS : ({v | v.1.extract m (m + n) ∈ B} : Set {b : ByteArray // b.size = m + n}).encard =
      ((Set.univ : Set {b : ByteArray // b.size = m}) ×ˢ T).encard := by
    have hpre : ({v | v.1.extract m (m + n) ∈ B} : Set {b : ByteArray // b.size = m + n}) =
        e ⁻¹' ((Set.univ : Set {b : ByteArray // b.size = m}) ×ˢ T) := by
      ext v
      simp only [Set.mem_preimage, Set.mem_prod, Set.mem_univ, true_and, T]
      rfl
    rw [hpre, Set.encard_preimage_of_injective_subset_range e.injective (by simp)]
  rw [Set.encard_prod, Set.encard_univ, ENat.card_eq_coe_fintype_card, Assay.card_byteString] at hS
  cases hn : B.encard using ENat.recTopCoe with
  | top =>
    simp only [ENat.toENNReal_top]
    rw [ENNReal.top_div_of_ne_top (by simp)]
    exact le_top
  | coe k =>
    refine (SampleableType.evalDist_uniformSample_le_of_encard_le _ (2 ^ (8 * m) * k)
      (hS.le.trans ?_)).trans ?_
    · rw [Nat.cast_mul]
      gcongr
      exact hT.trans hn.le
    · rw [Assay.card_byteString, mul_add, pow_add]
      push_cast
      rw [ENNReal.mul_div_mul_left _ _ (by simp) (by simp)]

/-- A uniform byte string of length `n`. -/
noncomputable def uniformBytes (n : ℕ) : ProbComp ByteArray := do
  let v ← $ᵗ (Vector UInt8 n)
  return ⟨v.toArray⟩

/-- A byte string of each length: zeros. -/
instance nonemptyByteString (n : ℕ) : Nonempty {b : ByteArray // b.size = n} :=
  ⟨⟨⟨Array.replicate n 0⟩, by simp [ByteArray.size]⟩⟩

/-- Uniform byte strings of each length. -/
noncomputable instance sampleableByteString (n : ℕ) :
    SampleableType {b : ByteArray // b.size = n} :=
  SampleableType.ofFintype _

/-- **A uniform byte string splits into independent uniform parts**: its first `m` bytes and the
`n` after them are two independent uniform strings. -/
theorem uniformBytes_split_evalDistEq (m n : ℕ) [SampleableType {b : ByteArray // b.size = m}]
    [SampleableType {b : ByteArray // b.size = n}]
    [SampleableType {b : ByteArray // b.size = m + n}] :
    (fun b => (b.1.extract 0 m, b.1.extract m (m + n))) <$>
        ($ᵗ {b : ByteArray // b.size = m + n} : ProbComp _) =ᵈ
      (do
        let x ← $ᵗ {b : ByteArray // b.size = m}
        let y ← $ᵗ {b : ByteArray // b.size = n}
        pure (x.1, y.1)) := by
  -- Strategy: concatenation is a bijection from pairs of the two lengths onto strings of length
  -- `m + n`, and the slices invert it.
  let cat : {b : ByteArray // b.size = m} → {b : ByteArray // b.size = n} →
      {b : ByteArray // b.size = m + n} :=
    fun x y => ⟨x.1 ++ y.1, by rw [ByteArray.size_append, x.2, y.2]⟩
  have hslice : ∀ x y, ((cat x y).1.extract 0 m, (cat x y).1.extract m (m + n)) = (x.1, y.1) := by
    intro x y
    refine Prod.ext (Assay.Kat.Bytes.extract_prefix_of_size _ _ x.2) ?_
    have h := Assay.Kat.Bytes.extract_suffix_of_size x.1 y.1 y.2
    rwa [ByteArray.size_append, x.2, y.2, Nat.add_sub_cancel] at h
  have hbij : Function.Bijective (Function.uncurry cat) := by
    constructor
    · rintro ⟨x, y⟩ ⟨x', y'⟩ h
      have h' := congrArg (fun b : {b : ByteArray // b.size = m + n} =>
        (b.1.extract 0 m, b.1.extract m (m + n))) h
      simp only [Function.uncurry_apply_pair, hslice] at h'
      exact Prod.ext (Subtype.ext (Prod.ext_iff.mp h').1) (Subtype.ext (Prod.ext_iff.mp h').2)
    · intro b
      refine ⟨(⟨b.1.extract 0 m, by simp [b.2]⟩, ⟨b.1.extract m (m + n), by simp [b.2]⟩), ?_⟩
      apply Subtype.ext
      change b.1.extract 0 m ++ b.1.extract m (m + n) = b.1
      rw [ByteArray.extract_append_extract, Nat.zero_min, Nat.max_eq_right (by omega)]
      nth_rewrite 2 [← ByteArray.extract_zero_size (b := b.1)]
      rw [b.2]
  refine ((SampleableType.evalDistEq_uniformSample_pair_of_bijective hbij).symm.map _).trans ?_
  simp only [map_bind, map_pure, hslice]
  exact EvalDistEq.refl _

/-- **A fixed mask keeps a uniform byte string uniform**: for `A < 2^(8n)`, the string of `n`
bytes `A ⊕ x`, little-endian, is uniform when `x` is. -/
theorem uniformBytes_xor_evalDistEq (n A : ℕ) (hA : A < 2 ^ (8 * n)) :
    (fun x : {b : ByteArray // b.size = n} => toLE (A ^^^ ofLE x.1) n) <$>
        ($ᵗ {b : ByteArray // b.size = n} : ProbComp _) =ᵈ
      Subtype.val <$> ($ᵗ {b : ByteArray // b.size = n} : ProbComp _) := by
  -- Strategy: masking by `A` is an involution on the strings of `n` bytes.
  let f : {b : ByteArray // b.size = n} → {b : ByteArray // b.size = n} :=
    fun x => ⟨toLE (A ^^^ ofLE x.1) n, size_toLE _ _⟩
  have hinv : Function.Involutive f := by
    intro x
    apply Subtype.ext
    obtain ⟨b, hb⟩ := x
    subst hb
    have hx : ofLE b < 2 ^ (8 * b.size) := ofLE_lt b
    change toLE (A ^^^ ofLE (toLE (A ^^^ ofLE b) b.size)) b.size = b
    rw [ofLE_toLE (Nat.xor_lt_two_pow hA hx), ← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor,
      toLE_ofLE]
  have h := (SampleableType.map_uniformSample_evalDistEq_of_bijective hinv.bijective).map
    Subtype.val
  rw [Functor.map_map] at h
  exact h

end Assay.RandomOracle
