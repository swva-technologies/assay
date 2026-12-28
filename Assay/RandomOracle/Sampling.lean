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
  `|B|` over the number of values; `prEvent_uniform_map_mem_le` reads a uniform value injectively
  into any type and bounds the chance that it lands in a finite set `W`.
* `one_div_le_div_of_le_mul`: `1 / D ≤ m / E` when `E ≤ m D`.
* `uniformBytes`: a uniform byte string of a given length.
* `prEvent_bind_le_add_const`, `prEvent_bind_le_add_const_of_mem_support`,
  `prEvent_bind_bind_or_le`: event bounds that survive a common draw.
* `measureETVDist_congr_left_of_evalDistEq`, `measureETVDist_congr_right_of_evalDistEq`: total
  variation depends only on the distributions.
* `run_mapM_map`, `mapM_congr_mem`, `foldlM_congr_mem`, `length_forall_of_mem_support_mapM`: lists
  of steps.
* `draws_first_evalDistEq`: two independent uniform draws commute to the front.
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

/-- A uniform draw lands, through an injective map, in `W` with probability at most
`|W| / |T|`. -/
theorem prEvent_uniform_map_mem_le {T C : Type} [SampleableType T] [Fintype T] [DecidableEq C]
    (g : T → C) (hg : Function.Injective g) (W : Finset C) :
    Pr{let u ← $ᵗ T}[g u ∈ W] ≤ W.card / (Fintype.card T : ENNReal) := by
  classical
  rw [SampleableType.prEvent_uniformSample]
  gcongr
  exact Finset.card_le_card_of_injOn g (fun u hu => by simpa using hu) hg.injOn

/-- `1 / D ≤ m / E` when `E ≤ m D`. -/
theorem one_div_le_div_of_le_mul {D m E : ℕ} (hm : 0 < m) (h : E ≤ m * D) :
    (1 : ENNReal) / D ≤ m / E := by
  calc (1 : ENNReal) / D = (m * 1 : ENNReal) / (m * D) := by
        rw [ENNReal.mul_div_mul_left _ _ (by exact_mod_cast hm.ne') (by simp)]
    _ ≤ m / E := by
        rw [mul_one]
        exact ENNReal.div_le_div_left (by exact_mod_cast h) _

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

/-! ## Binds, lists of steps and events -/

open scoped ENNReal

/-- A split of a continuation event into another continuation event and a constant survives a
common draw. -/
theorem prEvent_bind_le_add_const {α β γ : Type} (mx : ProbComp α)
    (f : α → ProbComp β) (g : α → ProbComp γ) (P : β → Prop) (Q : γ → Prop)
    {ε : ℝ≥0∞}
    (h : ∀ a, Pr{let y ← f a}[P y] ≤ Pr{let y ← g a}[Q y] + ε) :
    Pr{let y ← mx >>= f}[P y] ≤ Pr{let y ← mx >>= g}[Q y] + ε := by
  let _ : MeasurableSpace α := ⊤
  rw [prEvent_bind_eq_lintegral_of_discrete, prEvent_bind_eq_lintegral_of_discrete]
  calc ∫⁻ a, Pr{let y ← f a}[P y] ∂𝒟[mx]
      ≤ ∫⁻ a, (Pr{let y ← g a}[Q y] + ε) ∂𝒟[mx] := MeasureTheory.lintegral_mono h
    _ = ∫⁻ a, Pr{let y ← g a}[Q y] ∂𝒟[mx] + ε * 𝒟[mx] Set.univ := by
        rw [MeasureTheory.lintegral_add_right _ measurable_const, MeasureTheory.lintegral_const]
    _ ≤ _ := add_le_add le_rfl (mul_le_of_le_one_right' (evalDist_apply_univ_le_one _))

/-- The same, with the split asked only on the possible outputs. -/
theorem prEvent_bind_le_add_const_of_mem_support {α β γ : Type} (mx : ProbComp α)
    (f : α → ProbComp β) (g : α → ProbComp γ) (P : β → Prop) (Q : γ → Prop)
    {ε : ℝ≥0∞}
    (h : ∀ a ∈ support mx, Pr{let y ← f a}[P y] ≤ Pr{let y ← g a}[Q y] + ε) :
    Pr{let y ← mx >>= f}[P y] ≤ Pr{let y ← mx >>= g}[Q y] + ε := by
  rw [bind_eq_attach_bind mx f, bind_eq_attach_bind mx g]
  exact prEvent_bind_le_add_const _ _ _ P Q fun a => h a.1 a.2

/-- An event `P ∨ Q` after two draws is at most the sum of the events `P` and `Q`. -/
theorem prEvent_bind_bind_or_le {α β : Type} (mx : ProbComp α) (f : α → ProbComp β)
    (P Q : α → β → Prop) :
    Pr{let x ← mx; let y ← f x}[P x y ∨ Q x y] ≤
      Pr{let x ← mx; let y ← f x}[P x y] + Pr{let x ← mx; let y ← f x}[Q x y] := by
  let _ : MeasurableSpace α := ⊤
  simp only [prEvent_bind_bind_eq_lintegral_of_discrete]
  rw [← MeasureTheory.lintegral_add_left Measurable.of_discrete]
  exact MeasureTheory.lintegral_mono fun x => prEvent_or_le _ _ _

/-- Total variation reads the second computation only through its law. -/
theorem measureETVDist_congr_right_of_evalDistEq {α : Type} [MeasurableSpace α]
    (mx : ProbComp α) {my my' : ProbComp α} (h : my =ᵈ my') :
    measureETVDist mx my = measureETVDist mx my' := by
  unfold measureETVDist; rw [h.evalDist_eq]

/-- Total variation reads the first computation only through its law. -/
theorem measureETVDist_congr_left_of_evalDistEq {α : Type} [MeasurableSpace α]
    {mx mx' : ProbComp α} (my : ProbComp α) (h : mx =ᵈ mx') :
    measureETVDist mx my = measureETVDist mx' my := by
  unfold measureETVDist; rw [h.evalDist_eq]

/-- A list of stateful steps with each answer mapped by `φ` at its element is the list of steps
with the answers mapped. -/
theorem run_mapM_map {σ α β : Type} (f : α → StateT σ ProbComp β) (φ : α → β → β) :
    ∀ (l : List α) (s : σ), (l.mapM fun a => φ a <$> f a).run s =
      (fun z => (List.zipWith φ l z.1, z.2)) <$> (l.mapM f).run s
  | [], s => by simp
  | a :: l, s => by
    simp only [List.mapM_cons, StateT.run_bind, StateT.run_pure, map_bind,
      bind_map_left]
    refine bind_congr fun z => ?_
    rw [run_mapM_map f φ l z.2]
    simp [Functor.map_map]

/-- Lists of steps agreeing on the list's elements agree. -/
theorem mapM_congr_mem {m : Type → Type} [Monad m] [LawfulMonad m] {α β : Type} {f g : α → m β} :
    ∀ {l : List α}, (∀ a ∈ l, f a = g a) → l.mapM f = l.mapM g
  | [], _ => rfl
  | a :: l, h => by
    rw [List.mapM_cons, List.mapM_cons, h a (by simp),
      mapM_congr_mem (l := l) fun b hb => h b (by simp [hb])]

/-- Folds whose steps agree on the list's elements agree. -/
theorem foldlM_congr_mem {m : Type → Type} [Monad m] {α β : Type} {f g : β → α → m β} :
    ∀ {l : List α} (b : β), (∀ a ∈ l, ∀ b, f b a = g b a) → l.foldlM f b = l.foldlM g b
  | [], _, _ => rfl
  | a :: l, b, h => by
    rw [List.foldlM_cons, List.foldlM_cons, h a (by simp)]
    exact congrArg (g b a >>= ·)
      (funext fun b' => foldlM_congr_mem b' fun a' ha' => h a' (by simp [ha']))

/-- Outputs of a list of steps: as many as the list, each one an output of its step. -/
theorem length_forall_of_mem_support_mapM {ι α β : Type} {spec : OracleSpec ι}
    (f : α → OracleComp spec β) (P : β → Prop) (hf : ∀ a, ∀ y ∈ support (f a), P y) :
    ∀ (l : List α) (outs : List β), outs ∈ support (l.mapM f) →
      outs.length = l.length ∧ ∀ y ∈ outs, P y
  | [], outs, h => by simp at h; subst h; simp
  | a :: l, outs, h => by
    simp only [List.mapM_cons, bind_pure_comp, support_bind, support_map, Set.mem_iUnion,
      Set.mem_image] at h
    obtain ⟨b, hb, outs', hout, rfl⟩ := h
    obtain ⟨h1, h2⟩ := length_forall_of_mem_support_mapM f P hf l outs' hout
    refine ⟨by simp [h1], fun y hy => ?_⟩
    rcases List.mem_cons.1 hy with rfl | hy
    · exact hf a y hb
    · exact h2 y hy

/-- Two uniform draws commute to the front of two independent computations. -/
theorem draws_first_evalDistEq {Z β γ C1 C2 : Type} [SampleableType C1] [SampleableType C2]
    (GQ : ProbComp Z) (B : ProbComp β) (F : Z → β → C1 → C2 → γ) :
    (do
      let z ← GQ
      let b ← B
      let c1 ← $ᵗ C1
      let c2 ← $ᵗ C2
      pure (F z b c1 c2)) =ᵈ
    (do
      let c1 ← $ᵗ C1
      let c2 ← $ᵗ C2
      let z ← GQ
      let b ← B
      pure (F z b c1 c2)) := by
  let W : ProbComp (C1 × C2) := do
    let c1 ← $ᵗ C1
    let c2 ← $ᵗ C2
    pure (c1, c2)
  have hL : (do
      let z ← GQ
      let b ← B
      let c1 ← $ᵗ C1
      let c2 ← $ᵗ C2
      pure (F z b c1 c2)) =
        (GQ >>= fun z => B >>= fun b => W >>= fun w => pure (F z b w.1 w.2)) := by
    simp [W]
  have hR : (do
      let c1 ← $ᵗ C1
      let c2 ← $ᵗ C2
      let z ← GQ
      let b ← B
      pure (F z b c1 c2)) =
        (W >>= fun w => GQ >>= fun z => B >>= fun b => pure (F z b w.1 w.2)) := by
    simp [W]
  rw [hL, hR]
  refine (OracleComp.EvalDistEq.bind_congr_of_support GQ fun z _ =>
    OracleComp.EvalDistEq.bind_bind_swap B W _).trans ?_
  exact OracleComp.EvalDistEq.bind_bind_swap GQ W _

open Classical in
/-- **A map with fibres of one size carries the uniform law to the uniform law**: every event of
`f a`, for a uniform `a`, has its probability for a uniform value. -/
theorem prEvent_uniformSample_comp_of_card_fiber {α β : Type} [SampleableType α] [Fintype α]
    [Nonempty α] [SampleableType β] [Fintype β] (f : α → β) {K : ℕ}
    (hK : ∀ b, (Finset.univ.filter fun a => f a = b).card = K) (E : β → Prop) :
    Pr{let a ← ($ᵗ α : ProbComp α)}[E (f a)] = Pr{let b ← ($ᵗ β : ProbComp β)}[E b] := by
  -- Count the preimage of an event fibre by fibre: `|E| K` out of `|β| K`.
  rw [SampleableType.prEvent_uniformSample, SampleableType.prEvent_uniformSample]
  have hfib : ∀ s : Finset β, (Finset.univ.filter fun a => f a ∈ s).card = s.card * K := by
    intro s
    rw [Finset.card_eq_sum_card_fiberwise (f := f) (t := s) (fun a ha => by simpa using ha)]
    rw [Finset.sum_congr rfl fun b _ => ?_, Finset.sum_const, smul_eq_mul]
    rw [← hK b]
    congr 1
    ext a
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨-, h⟩; exact h
    · rintro rfl; exact ⟨by assumption, rfl⟩
  have hE := hfib (Finset.univ.filter E)
  have hA := hfib Finset.univ
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hE hA
  rw [Finset.filter_true_of_mem (fun _ _ => trivial), Finset.card_univ] at hA
  have hpos : 0 < K := by
    rcases Nat.eq_zero_or_pos K with h | h
    · rw [h, Nat.mul_zero] at hA
      exact absurd hA Fintype.card_ne_zero
    · exact h
  rw [hE, hA, Finset.card_univ, Nat.cast_mul, Nat.cast_mul]
  exact ENNReal.mul_div_mul_right _ _ (by exact_mod_cast hpos.ne') (ENNReal.natCast_ne_top K)

end Assay.RandomOracle
