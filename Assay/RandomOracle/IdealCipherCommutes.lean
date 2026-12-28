/-
  Assay - machine-checked cryptographic reference specifications
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/hatter6822/Orbcrypt/blob/main/LICENSE
-/

module
public import Assay.RandomOracle.Commuting
public import Assay.RandomOracle.IdealCipher
public import VCVio.OracleComp.EvalDist.Sum
public import VCVio.EvalDist.FiniteSupport

/-!
# The ideal cipher's queries commute

The lazily sampled ideal cipher (`Assay.IdealCipher.impl`) keeps its edges as lists, so two
queries in either order give the same answers but list the new edges in different orders. This
file reads each key's edges as a partial injection of blocks (`Assay.IdealCipher.KeyFn`), on
which the cipher is `Assay.IdealCipher.implFn`, and shows that its queries commute: two fresh
forward queries draw two distinct outputs uniformly in either order, and a fresh forward query
beside a fresh inverse query either links the two (with probability one over the number of
unused blocks) or draws an unused output and an unused input. The map from lists to partial
injections is respected by every query (`Assay.IdealCipher.map_step_run`), so the list cipher
gives every computation the output law of the commuting one.

## Main definitions

* `Assay.IdealCipher.KeyFn` — one key's edges as a partial injection.
* `Assay.IdealCipher.keyStep`, `Assay.IdealCipher.implFn` — the cipher on partial injections.
* `Assay.IdealCipher.Table.toFn` — a table's edges as partial injections.

## Main results

* `Assay.IdealCipher.keyStep_swap` — two queries at one key commute.
* `Assay.IdealCipher.commutes_implFn` — the cipher on partial injections commutes.
* `Assay.IdealCipher.map_step_run` — the list cipher maps to it.
-/

@[expose] public section

open OracleSpec OracleComp MeasureTheory

namespace Assay.IdealCipher

variable {B : Type} [DecidableEq B]

/-- A partial map of blocks that is injective where it is defined. -/
def PartialInj (f : B → Option B) : Prop :=
  ∀ x x' y, f x = some y → f x' = some y → x = x'

variable (B) in
/-- **One key's edges** as a partial injection: the forward answers fixed so far. -/
abbrev KeyFn : Type := {f : B → Option B // PartialInj f}

namespace KeyFn

/-- An edge from `x` to `y` is fresh: no edge has the input `x` or the output `y`. -/
def Fresh (f : KeyFn B) (x y : B) : Prop := f.1 x = none ∧ ∀ x', f.1 x' ≠ some y

/-- A fresh edge keeps the map injective. -/
theorem partialInj_update (f : KeyFn B) {x y : B} (h : f.Fresh x y) :
    PartialInj (Function.update f.1 x (some y)) := by
  intro a a' v ha ha'
  by_cases hax : a = x <;> by_cases hax' : a' = x
  · rw [hax, hax']
  · subst hax
    rw [Function.update_self, Option.some.injEq] at ha
    rw [Function.update_of_ne hax', ← ha] at ha'
    exact absurd ha' (h.2 a')
  · subst hax'
    rw [Function.update_self, Option.some.injEq] at ha'
    rw [Function.update_of_ne hax, ← ha'] at ha
    exact absurd ha (h.2 a)
  · rw [Function.update_of_ne hax] at ha
    rw [Function.update_of_ne hax'] at ha'
    exact f.2 a a' v ha ha'

variable [Fintype B]

instance (f : KeyFn B) (x y : B) : Decidable (f.Fresh x y) :=
  inferInstanceAs (Decidable (_ ∧ _))

/-- The map with the edge from `x` to `y` added, if it is fresh. -/
def addOr (f : KeyFn B) (x y : B) : KeyFn B :=
  if h : f.Fresh x y then ⟨Function.update f.1 x (some y), f.partialInj_update h⟩ else f

/-- A fresh edge is added. -/
theorem val_addOr {f : KeyFn B} {x y : B} (h : f.Fresh x y) :
    (f.addOr x y).1 = Function.update f.1 x (some y) := by
  simp only [addOr, h, ↓reduceDIte]

/-- The outputs that no edge uses. -/
def outs (f : KeyFn B) : Finset B := Finset.univ.filter fun y => ∀ x, f.1 x ≠ some y

/-- The inputs that no edge uses. -/
def ins (f : KeyFn B) : Finset B := Finset.univ.filter fun x => f.1 x = none

/-- An output is unused exactly when no edge has it. -/
theorem mem_outs {f : KeyFn B} {y : B} : y ∈ f.outs ↔ ∀ x, f.1 x ≠ some y := by
  simp [outs]

omit [DecidableEq B] in
/-- An input is unused exactly when no edge has it. -/
theorem mem_ins {f : KeyFn B} {x : B} : x ∈ f.ins ↔ f.1 x = none := by
  simp [ins]

/-- **As many unused inputs as unused outputs**: the edges pair used inputs with used outputs. -/
theorem card_ins_eq_card_outs (f : KeyFn B) : f.ins.card = f.outs.card := by
  -- Both are the blocks minus the edges; the edges biject used inputs with used outputs.
  have hdom : (Finset.univ.filter fun x => ¬ f.1 x = none).card =
      (Finset.univ.filter fun y => ¬ ∀ x, f.1 x ≠ some y).card := by
    refine Finset.card_bij (fun x hx => (f.1 x).get (Option.isSome_iff_ne_none.2
      (Finset.mem_filter.1 hx).2)) (fun x hx => ?_) (fun x hx x' hx' h => ?_) (fun y hy => ?_)
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_forall, not_not]
      exact ⟨x, Option.eq_some_of_isSome _⟩
    · have h' := Option.eq_some_of_isSome (Option.isSome_iff_ne_none.2 (Finset.mem_filter.1 hx').2)
      rw [← h] at h'
      exact f.2 x x' _ (Option.eq_some_of_isSome _) h'
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_forall, not_not] at hy
      obtain ⟨x, hx⟩ := hy
      refine ⟨x, by simp [hx], ?_⟩
      simp only [hx, Option.get_some]
  have h1 := Finset.card_filter_add_card_filter_not (s := Finset.univ) (fun x => f.1 x = none)
  have h2 := Finset.card_filter_add_card_filter_not (s := Finset.univ)
    (fun y => ∀ x, f.1 x ≠ some y)
  rw [ins, outs]
  omega

/-- A fresh input leaves an unused output. -/
theorem outs_nonempty {f : KeyFn B} {x : B} (hx : f.1 x = none) : f.outs.Nonempty := by
  rw [← Finset.card_pos, ← card_ins_eq_card_outs, Finset.card_pos]
  exact ⟨x, mem_ins.2 hx⟩

/-- A fresh output leaves an unused input. -/
theorem ins_nonempty {f : KeyFn B} {y : B} (hy : ∀ x, f.1 x ≠ some y) : f.ins.Nonempty := by
  rw [← Finset.card_pos, card_ins_eq_card_outs, Finset.card_pos]
  exact ⟨y, mem_outs.2 hy⟩

/-- The input of the edge to `y`, if any. -/
noncomputable def inv (f : KeyFn B) (y : B) : Option B :=
  if h : ∃ x, f.1 x = some y then some h.choose else none

/-- The inverse answers are the edges. -/
theorem inv_eq_some_iff (f : KeyFn B) {x y : B} : f.inv y = some x ↔ f.1 x = some y := by
  unfold inv
  split
  · next h =>
    rw [Option.some.injEq]
    exact ⟨fun e => e ▸ h.choose_spec, fun hx => f.2 _ _ _ h.choose_spec hx⟩
  · next h =>
    exact ⟨nofun, fun hx => absurd ⟨x, hx⟩ h⟩

/-- An inverse answer is missing exactly when the output is unused. -/
theorem inv_eq_none_iff (f : KeyFn B) {y : B} : f.inv y = none ↔ ∀ x, f.1 x ≠ some y := by
  refine ⟨fun h x hx => ?_, fun h => ?_⟩
  · rw [(f.inv_eq_some_iff).2 hx] at h
    cases h
  · cases e : f.inv y with
    | none => rfl
    | some x => exact absurd ((f.inv_eq_some_iff).1 e) (h x)

/-- The answer the edges give to a forward or an inverse query, if any. -/
noncomputable def lookup (f : KeyFn B) : B ⊕ B → Option B
  | .inl x => f.1 x
  | .inr y => f.inv y

/-- A fresh edge answers its forward query. -/
theorem lookup_addOr_inl {f : KeyFn B} {x y : B} (h : f.Fresh x y) :
    (f.addOr x y).lookup (.inl x) = some y := by
  change (f.addOr x y).1 x = some y
  rw [val_addOr h, Function.update_self]

/-- A fresh edge answers its inverse query. -/
theorem lookup_addOr_inr {f : KeyFn B} {x y : B} (h : f.Fresh x y) :
    (f.addOr x y).lookup (.inr y) = some x := by
  change (f.addOr x y).inv y = some x
  rw [inv_eq_some_iff, val_addOr h, Function.update_self]

/-- A fresh edge keeps every answer the edges gave. -/
theorem lookup_addOr_of_lookup {f : KeyFn B} {x y : B} (h : f.Fresh x y) {d : B ⊕ B} {v : B}
    (hv : f.lookup d = some v) : (f.addOr x y).lookup d = some v := by
  rcases d with x' | y'
  · change f.1 x' = some v at hv
    change (f.addOr x y).1 x' = some v
    have hne : x' ≠ x := fun e => by rw [e, h.1] at hv; cases hv
    rw [val_addOr h, Function.update_of_ne hne, hv]
  · change f.inv y' = some v at hv
    change (f.addOr x y).inv y' = some v
    rw [inv_eq_some_iff] at hv ⊢
    have hne : v ≠ x := fun e => by rw [e, h.1] at hv; cases hv
    rw [val_addOr h, Function.update_of_ne hne, hv]

/-- An unused output gives a fresh edge from an unused input. -/
theorem fresh_of_mem_outs {f : KeyFn B} {x y : B} (hx : f.1 x = none) (hy : y ∈ f.outs) :
    f.Fresh x y :=
  ⟨hx, mem_outs.1 hy⟩

/-- An unused input gives a fresh edge to an unused output. -/
theorem fresh_of_mem_ins {f : KeyFn B} {x y : B} (hx : x ∈ f.ins) (hy : f.inv y = none) :
    f.Fresh x y :=
  ⟨mem_ins.1 hx, (inv_eq_none_iff f).1 hy⟩

/-- An edge that is not fresh is not added. -/
theorem addOr_of_not_fresh {f : KeyFn B} {x y : B} (h : ¬ f.Fresh x y) : f.addOr x y = f := by
  simp only [addOr, h, ↓reduceDIte]

/-- The map with the edge a query's answer gives: `x ↦ b` for a forward query of `x`, `b ↦ y`
for an inverse query of `y`. -/
def addD (f : KeyFn B) : B ⊕ B → B → KeyFn B
  | .inl x, b => f.addOr x b
  | .inr y, b => f.addOr b y

/-- A fresh edge uses up its output. -/
theorem outs_addOr {f : KeyFn B} {x y : B} (h : f.Fresh x y) :
    (f.addOr x y).outs = f.outs.erase y := by
  ext y'
  simp only [mem_outs, Finset.mem_erase, val_addOr h]
  constructor
  · intro hy'
    refine ⟨fun e => hy' x (by rw [e, Function.update_self]), fun x' hx' => ?_⟩
    have hne : x' ≠ x := fun e => by rw [e, h.1] at hx'; cases hx'
    exact hy' x' (by rw [Function.update_of_ne hne]; exact hx')
  · rintro ⟨hne, hy'⟩ x'
    by_cases hx : x' = x
    · rw [hx, Function.update_self]
      exact fun e => hne (Option.some.inj e).symm
    · rw [Function.update_of_ne hx]
      exact hy' x'

/-- A fresh edge uses up its input. -/
theorem ins_addOr {f : KeyFn B} {x y : B} (h : f.Fresh x y) :
    (f.addOr x y).ins = f.ins.erase x := by
  ext x'
  simp only [mem_ins, Finset.mem_erase, val_addOr h]
  by_cases hx : x' = x
  · subst hx
    simp
  · simp [hx]

/-- A fresh edge answers the inverse query of its output, and leaves the others. -/
theorem inv_addOr {f : KeyFn B} {x y : B} (h : f.Fresh x y) (y' : B) :
    (f.addOr x y).inv y' = if y' = y then some x else f.inv y' := by
  split
  · next e =>
    subst e
    exact (inv_eq_some_iff _).2 (by rw [val_addOr h, Function.update_self])
  · next e =>
    cases hv : f.inv y' with
    | some v =>
      have hv' := (inv_eq_some_iff _).1 hv
      have hne : v ≠ x := fun e' => by rw [e', h.1] at hv'; cases hv'
      exact (inv_eq_some_iff _).2 (by rw [val_addOr h, Function.update_of_ne hne, hv'])
    | none =>
      refine (inv_eq_none_iff _).2 fun x' hx' => ?_
      rw [val_addOr h] at hx'
      by_cases hx : x' = x
      · rw [hx, Function.update_self] at hx'
        exact e (Option.some.inj hx').symm
      · rw [Function.update_of_ne hx] at hx'
        exact (inv_eq_none_iff _).1 hv x' hx'

/-- After a fresh edge, an edge with another input and another output is still fresh. -/
theorem fresh_addOr {f : KeyFn B} {x y x' y' : B} (h : f.Fresh x y) (h' : f.Fresh x' y')
    (hx : x ≠ x') (hy : y ≠ y') : (f.addOr x y).Fresh x' y' := by
  refine ⟨?_, fun x'' => ?_⟩
  · rw [val_addOr h, Function.update_of_ne (Ne.symm hx), h'.1]
  · rw [val_addOr h]
    by_cases hx'' : x'' = x
    · rw [hx'', Function.update_self]
      exact fun e => hy (Option.some.inj e)
    · rw [Function.update_of_ne hx'']
      exact h'.2 x''

/-- **Two fresh edges with distinct inputs and outputs can be added in either order.** -/
theorem addOr_comm {f : KeyFn B} {x y x' y' : B} (h : f.Fresh x y) (h' : f.Fresh x' y')
    (hx : x ≠ x') (hy : y ≠ y') : (f.addOr x y).addOr x' y' = (f.addOr x' y').addOr x y := by
  apply Subtype.ext
  rw [val_addOr (fresh_addOr h h' hx hy), val_addOr h,
    val_addOr (fresh_addOr h' h (Ne.symm hx) (Ne.symm hy)), val_addOr h']
  exact Function.update_comm hx _ _ _

end KeyFn

variable [Fintype B]

open KeyFn in
/-- **One query to one key** of the lazily sampled ideal cipher: a cached answer, or a uniform
unused block, linked by a new edge. -/
noncomputable def keyStep (f : KeyFn B) : B ⊕ B → ProbComp (B × KeyFn B)
  | .inl x =>
    if hx : f.1 x = none then
      (fun y => (y.1, f.addOr x y.1)) <$> uniformIn f.outs (outs_nonempty hx)
    else pure ((f.1 x).get (Option.isSome_iff_ne_none.2 hx), f)
  | .inr y =>
    if hy : f.inv y = none then
      (fun x => (x.1, f.addOr x.1 y)) <$> uniformIn f.ins (ins_nonempty (f.inv_eq_none_iff.1 hy))
    else pure ((f.inv y).get (Option.isSome_iff_ne_none.2 hy), f)

/-- A cached query changes nothing. -/
theorem keyStep_of_lookup_eq_some {f : KeyFn B} {d : B ⊕ B} {v : B} (h : f.lookup d = some v) :
    keyStep f d = pure (v, f) := by
  rcases d with x | y
  · change f.1 x = some v at h
    simp [keyStep, h]
  · change f.inv y = some v at h
    simp [keyStep, h]

/-- A fresh forward query draws an unused output. -/
theorem keyStep_inl_of_eq_none {f : KeyFn B} {x : B} (hx : f.1 x = none) :
    keyStep f (.inl x) =
      (fun y => (y.1, f.addOr x y.1)) <$> uniformIn f.outs (KeyFn.outs_nonempty hx) := by
  simp only [keyStep, hx, ↓reduceDIte]

/-- A fresh inverse query draws an unused input. -/
theorem keyStep_inr_of_eq_none {f : KeyFn B} {y : B} (hy : f.inv y = none) :
    keyStep f (.inr y) = (fun x => (x.1, f.addOr x.1 y)) <$>
      uniformIn f.ins (KeyFn.ins_nonempty (f.inv_eq_none_iff.1 hy)) := by
  simp only [keyStep, hy, ↓reduceDIte]

/-- **A query is cached**: after it, its answer is cached, and every earlier answer stays. -/
theorem lookup_of_mem_support_keyStep {f : KeyFn B} {d : B ⊕ B} {z : B × KeyFn B}
    (hz : z ∈ support (keyStep f d)) :
    z.2.lookup d = some z.1 ∧ ∀ d' v, f.lookup d' = some v → z.2.lookup d' = some v := by
  rcases d with x | y
  · by_cases hx : f.1 x = none
    · rw [keyStep_inl_of_eq_none hx, support_map] at hz
      obtain ⟨a, -, rfl⟩ := hz
      have h := KeyFn.fresh_of_mem_outs hx a.2
      exact ⟨KeyFn.lookup_addOr_inl h, fun d' v hv => KeyFn.lookup_addOr_of_lookup h hv⟩
    · obtain ⟨v, hv⟩ := Option.ne_none_iff_exists'.1 hx
      rw [keyStep_of_lookup_eq_some (d := .inl x) hv, support_pure,
        Set.mem_singleton_iff] at hz
      subst hz
      exact ⟨hv, fun _ _ h => h⟩
  · by_cases hy : f.inv y = none
    · rw [keyStep_inr_of_eq_none hy, support_map] at hz
      obtain ⟨a, -, rfl⟩ := hz
      have h := KeyFn.fresh_of_mem_ins a.2 hy
      exact ⟨KeyFn.lookup_addOr_inr h, fun d' v hv => KeyFn.lookup_addOr_of_lookup h hv⟩
    · obtain ⟨v, hv⟩ := Option.ne_none_iff_exists'.1 hy
      rw [keyStep_of_lookup_eq_some (d := .inr y) hv, support_pure,
        Set.mem_singleton_iff] at hz
      subst hz
      exact ⟨hv, fun _ _ h => h⟩

/-! ## Laws of uniform draws -/

omit [DecidableEq B] [Fintype B] in
/-- A uniform element of a finite set is each of its elements with probability one over its
size. -/
theorem prEvent_uniformIn_eq {s : Finset B} (hs : s.Nonempty) (y₀ : s) :
    Pr{let y ← uniformIn s hs}[y = y₀] = (s.card : ENNReal)⁻¹ := by
  have : Nonempty s := hs.to_subtype
  let := SampleableType.ofFintype s
  change Pr{let y ← $ᵗ s}[y = y₀] = _
  rw [SampleableType.prEvent_uniformSample_eq_singleton, Fintype.card_coe]

omit [Fintype B] in
/-- **A uniform element then a second draw**: the pair `(a₀, b₀)` has probability one over the
set's size times that of `b₀` after `a₀`, if `a₀` is in the set. -/
theorem prEvent_uniformIn_bind_pair {C : Type} {s : Finset B} (hs : s.Nonempty)
    (g : B → ProbComp C) (a₀ : B) (b₀ : C) :
    Pr{let z ← (do let a ← uniformIn s hs; let b ← g a.1; pure (a.1, b))}[z = (a₀, b₀)] =
      if a₀ ∈ s then (s.card : ENNReal)⁻¹ * Pr{let b ← g a₀}[b = b₀] else 0 := by
  -- Sum over the first draw; only `a₀` contributes.
  rw [prEvent_bind_eq_tsum, tsum_fintype]
  have hinner : ∀ a : s, Pr{let z ← (do let b ← g a.1; pure (a.1, b))}[z = (a₀, b₀)] =
      if a.1 = a₀ then Pr{let b ← g a₀}[b = b₀] else 0 := by
    intro a
    have hm : (g a.1 >>= fun b => pure (a.1, b)) = (fun b => (a.1, b)) <$> g a.1 :=
      (map_eq_bind_pure_comp _ _ _).symm
    rw [hm, prEvent_map]
    split
    · next h =>
      subst h
      exact prEvent_congr _ _ _ fun b => by simp
    · next h =>
      rw [prEvent_eq_zero_iff]
      intro b _ hb
      exact h (Prod.mk.inj hb).1
  simp only [hinner, prEvent_uniformIn_eq, mul_ite, mul_zero]
  split
  · next h =>
    rw [Finset.sum_eq_single ⟨a₀, h⟩ (fun a _ ha => by
      simp only [ne_eq, Subtype.ext_iff] at ha
      simp [ha]) (fun h' => absurd (Finset.mem_univ _) h')]
    simp
  · next h =>
    refine Finset.sum_eq_zero fun a _ => ?_
    have : a.1 ≠ a₀ := fun e => h (e ▸ a.2)
    simp [this]

omit [Fintype B] in
/-- A uniform element of a finite set, read as a block, is each of its elements with probability
one over its size. -/
theorem prEvent_map_val_uniformIn {s : Finset B} (hs : s.Nonempty) (b₀ : B) :
    Pr{let b ← Subtype.val <$> uniformIn s hs}[b = b₀] =
      if b₀ ∈ s then (s.card : ENNReal)⁻¹ else 0 := by
  rw [prEvent_map]
  split
  · next h =>
    refine (prEvent_congr (uniformIn s hs) (fun y => y.1 = b₀) (fun y => y = ⟨b₀, h⟩)
      fun y => by rw [Subtype.ext_iff]).trans ?_
    exact prEvent_uniformIn_eq hs ⟨b₀, h⟩
  · next h =>
    rw [prEvent_eq_zero_iff]
    intro y _ hy
    exact h (hy ▸ y.2)

/-! ## Two queries at one key -/

/-- A query's new state is the map with the edge its answer gives. -/
theorem snd_of_mem_support_keyStep {f : KeyFn B} {d : B ⊕ B} {z : B × KeyFn B}
    (hz : z ∈ support (keyStep f d)) : z.2 = f.addD d z.1 := by
  rcases d with x | y
  · by_cases hx : f.1 x = none
    · rw [keyStep_inl_of_eq_none hx, support_map] at hz
      obtain ⟨a, -, rfl⟩ := hz
      rfl
    · obtain ⟨v, hv⟩ := Option.ne_none_iff_exists'.1 hx
      rw [keyStep_of_lookup_eq_some (d := .inl x) hv, support_pure,
        Set.mem_singleton_iff] at hz
      subst hz
      exact (KeyFn.addOr_of_not_fresh fun h => by rw [h.1] at hv; cases hv).symm
  · by_cases hy : f.inv y = none
    · rw [keyStep_inr_of_eq_none hy, support_map] at hz
      obtain ⟨a, -, rfl⟩ := hz
      rfl
    · obtain ⟨v, hv⟩ := Option.ne_none_iff_exists'.1 hy
      rw [keyStep_of_lookup_eq_some (d := .inr y) hv, support_pure,
        Set.mem_singleton_iff] at hz
      subst hz
      exact (KeyFn.addOr_of_not_fresh fun h => h.2 v ((f.inv_eq_some_iff).1 hv)).symm

/-- A query is its answer's law, followed by the edge the answer gives. -/
theorem keyStep_eq_map_fst (f : KeyFn B) (d : B ⊕ B) :
    keyStep f d = (fun b => (b, f.addD d b)) <$> (Prod.fst <$> keyStep f d) := by
  rw [Functor.map_map]
  rcases d with x | y
  · by_cases hx : f.1 x = none
    · rw [keyStep_inl_of_eq_none hx, Functor.map_map]
      rfl
    · obtain ⟨v, hv⟩ := Option.ne_none_iff_exists'.1 hx
      rw [keyStep_of_lookup_eq_some (d := .inl x) hv, map_pure]
      exact congrArg pure (Prod.ext rfl
        (KeyFn.addOr_of_not_fresh fun h => by rw [h.1] at hv; cases hv).symm)
  · by_cases hy : f.inv y = none
    · rw [keyStep_inr_of_eq_none hy, Functor.map_map]
      rfl
    · obtain ⟨v, hv⟩ := Option.ne_none_iff_exists'.1 hy
      rw [keyStep_of_lookup_eq_some (d := .inr y) hv, map_pure]
      exact congrArg pure (Prod.ext rfl
        (KeyFn.addOr_of_not_fresh fun h => h.2 v ((f.inv_eq_some_iff).1 hv)).symm)

/-- The law of a query's answer. -/
noncomputable def ans (f : KeyFn B) (d : B ⊕ B) : ProbComp B := Prod.fst <$> keyStep f d

/-- A query followed by a computation: its answer, then the computation on the answer and the
edge it gives. -/
theorem keyStep_bind {δ : Type} (f : KeyFn B) (d : B ⊕ B) (k : B × KeyFn B → ProbComp δ) :
    keyStep f d >>= k = ans f d >>= fun b => k (b, f.addD d b) := by
  conv_lhs => rw [keyStep_eq_map_fst]
  rw [bind_map_left]
  rfl

/-- A cached query answers its cached answer. -/
theorem ans_of_lookup_eq_some {f : KeyFn B} {d : B ⊕ B} {v : B} (h : f.lookup d = some v) :
    ans f d = pure v := by
  rw [ans, keyStep_of_lookup_eq_some h, map_pure]

/-- The blocks a fresh query draws from: unused outputs, or unused inputs. -/
def freshSet (f : KeyFn B) : B ⊕ B → Finset B
  | .inl _ => f.outs
  | .inr _ => f.ins

/-- A fresh query leaves blocks to draw. -/
theorem freshSet_nonempty {f : KeyFn B} {d : B ⊕ B} (h : f.lookup d = none) :
    (freshSet f d).Nonempty := by
  rcases d with x | y
  · exact KeyFn.outs_nonempty h
  · exact KeyFn.ins_nonempty (f.inv_eq_none_iff.1 h)

/-- **A fresh query answers a uniform block** of its fresh set. -/
theorem ans_of_lookup_eq_none {f : KeyFn B} {d : B ⊕ B} (h : f.lookup d = none) :
    ans f d = Subtype.val <$> uniformIn (freshSet f d) (freshSet_nonempty h) := by
  rcases d with x | y
  · rw [ans, keyStep_inl_of_eq_none h, Functor.map_map]
    rfl
  · rw [ans, keyStep_inr_of_eq_none h, Functor.map_map]
    rfl

/-- A fresh query's answer gives a fresh edge. -/
theorem fresh_of_mem_freshSet {f : KeyFn B} {d : B ⊕ B} (h : f.lookup d = none) {b : B}
    (hb : b ∈ freshSet f d) :
    match d with
    | .inl x => f.Fresh x b
    | .inr y => f.Fresh b y := by
  rcases d with x | y
  · exact KeyFn.fresh_of_mem_outs h hb
  · exact KeyFn.fresh_of_mem_ins hb h

/-- A query's answer is cached in the edge it gives, beside every earlier answer. -/
theorem lookup_addD_of_mem_support_ans {f : KeyFn B} {d : B ⊕ B} {b : B}
    (hb : b ∈ support (ans f d)) :
    (f.addD d b).lookup d = some b ∧
      ∀ d' v, f.lookup d' = some v → (f.addD d b).lookup d' = some v := by
  rw [ans, support_map] at hb
  obtain ⟨z, hz, rfl⟩ := hb
  rw [← snd_of_mem_support_keyStep hz]
  exact lookup_of_mem_support_keyStep hz

/-- The probability that a query answers `b₀`: one if cached at `b₀`, else one over the fresh
set's size if `b₀` is in it. -/
theorem prEvent_ans_eq (f : KeyFn B) (d : B ⊕ B) (b₀ : B) :
    Pr{let b ← ans f d}[b = b₀] = match f.lookup d with
      | some v => if v = b₀ then 1 else 0
      | none => if b₀ ∈ freshSet f d then ((freshSet f d).card : ENNReal)⁻¹ else 0 := by
  cases h : f.lookup d with
  | some v =>
    rw [ans_of_lookup_eq_some h]
    by_cases hv : v = b₀ <;> simp [hv]
  | none =>
    rw [ans_of_lookup_eq_none h]
    exact prEvent_map_val_uniformIn _ _

/-- **A fresh query, then a second query**: the pair of answers `(a₀, b₀)` has probability one
over the fresh set's size times that of `b₀` after the edge to `a₀`, if `a₀` is in the fresh
set. -/
theorem prEvent_ans_pair {f : KeyFn B} {d : B ⊕ B} (h : f.lookup d = none) (d' : B ⊕ B)
    (a₀ b₀ : B) :
    Pr{let z ← (do let a ← ans f d; let b ← ans (f.addD d a) d'; pure (a, b))}[z = (a₀, b₀)] =
      if a₀ ∈ freshSet f d then
        ((freshSet f d).card : ENNReal)⁻¹ * Pr{let b ← ans (f.addD d a₀) d'}[b = b₀]
      else 0 := by
  rw [ans_of_lookup_eq_none h, bind_map_left]
  exact prEvent_uniformIn_bind_pair _ (fun a => ans (f.addD d a) d') a₀ b₀

/-- The answers of two queries in the other order, as a pair in the first order. -/
theorem pairs_swap (f : KeyFn B) (d d' : B ⊕ B) :
    (do let b ← ans f d'; let a ← ans (f.addD d' b) d; pure (a, b)) =
      Prod.swap <$> (do let b ← ans f d'; let a ← ans (f.addD d' b) d; pure (b, a)) := by
  simp [map_bind]

/-- A fresh query can answer exactly the blocks of its fresh set. -/
theorem mem_support_ans_of_lookup_eq_none {f : KeyFn B} {d : B ⊕ B} (h : f.lookup d = none)
    {b : B} : b ∈ support (ans f d) ↔ b ∈ freshSet f d := by
  rw [ans_of_lookup_eq_none h, support_map]
  exact ⟨fun ⟨y, _, e⟩ => e ▸ y.2, fun hb => ⟨⟨b, hb⟩, mem_support_uniformIn _ _, rfl⟩⟩

/-- A cached query can answer only its cached answer. -/
theorem mem_support_ans_of_lookup_eq_some {f : KeyFn B} {d : B ⊕ B} {v : B}
    (h : f.lookup d = some v) {b : B} : b ∈ support (ans f d) ↔ b = v := by
  rw [ans_of_lookup_eq_some h, support_pure, Set.mem_singleton_iff]

/-- A cached query's edge changes nothing. -/
theorem addD_of_lookup_eq_some {f : KeyFn B} {d : B ⊕ B} {v : B} (h : f.lookup d = some v)
    (b : B) : f.addD d b = f := by
  rcases d with x | y
  · exact KeyFn.addOr_of_not_fresh fun hf => by
      change f.1 x = some v at h
      rw [hf.1] at h
      cases h
  · exact KeyFn.addOr_of_not_fresh fun hf => hf.2 v ((f.inv_eq_some_iff).1 h)

/-- The answers of a query and then another. -/
noncomputable def pairsFwd (f : KeyFn B) (d d' : B ⊕ B) : ProbComp (B × B) := do
  let a ← ans f d
  let b ← ans (f.addD d a) d'
  pure (a, b)

/-- The answers of a query and then another, made in the other order. -/
noncomputable def pairsBwd (f : KeyFn B) (d d' : B ⊕ B) : ProbComp (B × B) := do
  let b ← ans f d'
  let a ← ans (f.addD d' b) d
  pure (a, b)

/-- Two queries **agree in either order**: the pair of answers has one law, and on every pair
both orders reach the same map. -/
def SwapAgrees (f : KeyFn B) (d d' : B ⊕ B) : Prop :=
  (letI : MeasurableSpace (B × B) := ⊤; 𝒟[pairsFwd f d d'] = 𝒟[pairsBwd f d d']) ∧
    ∀ p ∈ support (pairsBwd f d d'), (f.addD d p.1).addD d' p.2 = (f.addD d' p.2).addD d p.1

/-- Queries that agree in either order commute. -/
theorem keyStep_swap_of_swapAgrees {f : KeyFn B} {d d' : B ⊕ B} (H : SwapAgrees f d d')
    {γ : Type} [MeasurableSpace γ] (g : B → B → KeyFn B → ProbComp γ) :
    𝒟[keyStep f d >>= fun z => keyStep z.2 d' >>= fun y => g z.1 y.1 y.2] =
      𝒟[keyStep f d' >>= fun y => keyStep y.2 d >>= fun z => g z.1 y.1 z.2] := by
  let : MeasurableSpace (B × B) := ⊤
  simp only [keyStep_bind]
  calc _ = 𝒟[pairsFwd f d d' >>= fun p => g p.1 p.2 ((f.addD d p.1).addD d' p.2)] := by
        simp [pairsFwd, bind_assoc]
    _ = 𝒟[pairsBwd f d d' >>= fun p => g p.1 p.2 ((f.addD d p.1).addD d' p.2)] := by
        rw [evalDist_bind_of_discrete, evalDist_bind_of_discrete, H.1]
    _ = 𝒟[pairsBwd f d d' >>= fun p => g p.1 p.2 ((f.addD d' p.2).addD d p.1)] :=
        evalDist_bind_congr_of_support _ _ _ fun p hp => by rw [H.2 p hp]
    _ = _ := by simp [pairsBwd, bind_assoc]

/-- The pairs the other order can give. -/
theorem mem_support_pairsBwd {f : KeyFn B} {d d' : B ⊕ B} {p : B × B}
    (hp : p ∈ support (pairsBwd f d d')) :
    p.2 ∈ support (ans f d') ∧ p.1 ∈ support (ans (f.addD d' p.2) d) := by
  simp only [pairsBwd, support_bind, support_pure, Set.mem_iUnion, Set.mem_singleton_iff,
    exists_prop] at hp
  obtain ⟨b, hb, a, ha, rfl⟩ := hp
  exact ⟨hb, ha⟩

/-- **A query twice** agrees in either order: the second answer is the first. -/
theorem swapAgrees_self (f : KeyFn B) (d : B ⊕ B) : SwapAgrees f d d := by
  let : MeasurableSpace (B × B) := ⊤
  have hit : ∀ a ∈ support (ans f d), ans (f.addD d a) d = pure a := fun a ha =>
    ans_of_lookup_eq_some (lookup_addD_of_mem_support_ans ha).1
  refine ⟨?_, fun p hp => ?_⟩
  · calc 𝒟[pairsFwd f d d] = 𝒟[ans f d >>= fun a => pure (a, a)] :=
          evalDist_bind_congr_of_support _ _ _ fun a ha => by rw [hit a ha, pure_bind]
      _ = _ := evalDist_bind_congr_of_support _ _ _ fun a ha => by rw [hit a ha, pure_bind]
  · obtain ⟨hb, ha⟩ := mem_support_pairsBwd hp
    rw [hit _ hb, support_pure, Set.mem_singleton_iff] at ha
    rw [ha]

/-- **A cached query** agrees in either order with any query. -/
theorem swapAgrees_of_lookup_left {f : KeyFn B} {d : B ⊕ B} {v : B} (h : f.lookup d = some v)
    (d' : B ⊕ B) : SwapAgrees f d d' := by
  let : MeasurableSpace (B × B) := ⊤
  have keep : ∀ b ∈ support (ans f d'), (f.addD d' b).lookup d = some v := fun b hb =>
    (lookup_addD_of_mem_support_ans hb).2 d v h
  refine ⟨?_, fun p hp => ?_⟩
  · calc 𝒟[pairsFwd f d d'] = 𝒟[ans f d' >>= fun b => pure (v, b)] := by
          simp [pairsFwd, ans_of_lookup_eq_some h, addD_of_lookup_eq_some h]
      _ = _ := evalDist_bind_congr_of_support _ _ _ fun b hb => by
          rw [ans_of_lookup_eq_some (keep b hb), pure_bind]
  · obtain ⟨hb, ha⟩ := mem_support_pairsBwd hp
    rw [mem_support_ans_of_lookup_eq_some (keep _ hb)] at ha
    rw [ha, addD_of_lookup_eq_some h, addD_of_lookup_eq_some (keep _ hb)]

/-- **Any query** agrees in either order with a cached query. -/
theorem swapAgrees_of_lookup_right {f : KeyFn B} (d : B ⊕ B) {d' : B ⊕ B} {v : B}
    (h : f.lookup d' = some v) : SwapAgrees f d d' := by
  let : MeasurableSpace (B × B) := ⊤
  have keep : ∀ a ∈ support (ans f d), (f.addD d a).lookup d' = some v := fun a ha =>
    (lookup_addD_of_mem_support_ans ha).2 d' v h
  refine ⟨?_, fun p hp => ?_⟩
  · calc 𝒟[pairsFwd f d d'] = 𝒟[ans f d >>= fun a => pure (a, v)] :=
          evalDist_bind_congr_of_support _ _ _ fun a ha => by
            rw [ans_of_lookup_eq_some (keep a ha), pure_bind]
      _ = _ := by simp [pairsBwd, ans_of_lookup_eq_some h, addD_of_lookup_eq_some h]
  · obtain ⟨hb, ha⟩ := mem_support_pairsBwd hp
    rw [mem_support_ans_of_lookup_eq_some h] at hb
    have ha' : p.1 ∈ support (ans f d) := by rwa [hb, addD_of_lookup_eq_some h] at ha
    rw [hb, addD_of_lookup_eq_some h, addD_of_lookup_eq_some (keep _ ha')]

/-- The pairs of the other order are the pairs of the reverse order, swapped. -/
theorem prEvent_pairsBwd (f : KeyFn B) (d d' : B ⊕ B) (a₀ b₀ : B) :
    Pr{let z ← pairsBwd f d d'}[z = (a₀, b₀)] = Pr{let z ← pairsFwd f d' d}[z = (b₀, a₀)] := by
  rw [pairsBwd, pairs_swap, prEvent_map]
  exact prEvent_congr _ _ _ fun z => by
    obtain ⟨u, v⟩ := z
    simp [and_comm]

/-- **Two fresh forward queries** agree in either order: both draw two distinct unused outputs
uniformly. -/
theorem swapAgrees_inl_inl {f : KeyFn B} {x x' : B} (hx : f.1 x = none) (hx' : f.1 x' = none)
    (hne : x ≠ x') : SwapAgrees f (.inl x) (.inl x') := by
  -- After the edge to `a`, the other query draws from the unused outputs but `a`.
  have key : ∀ {x x' : B}, f.1 x = none → f.1 x' = none → x ≠ x' → ∀ a₀ b₀, a₀ ∈ f.outs →
      Pr{let b ← ans (f.addOr x a₀) (.inl x')}[b = b₀] =
        if b₀ ∈ f.outs.erase a₀ then ((f.outs.erase a₀).card : ENNReal)⁻¹ else 0 := by
    intro x x' hx hx' hne a₀ b₀ ha
    have hf := KeyFn.fresh_of_mem_outs hx ha
    have hl : (f.addOr x a₀).lookup (.inl x') = none := by
      change (f.addOr x a₀).1 x' = none
      rw [KeyFn.val_addOr hf, Function.update_of_ne (Ne.symm hne), hx']
    rw [prEvent_ans_eq, hl]
    simp only [freshSet, KeyFn.outs_addOr hf]
  refine ⟨evalDist_eq_of_prEvent_eq_eq _ _ (Set.toFinite _) (Set.toFinite _) fun p => ?_,
    fun p hp => ?_⟩
  · obtain ⟨a₀, b₀⟩ := p
    rw [prEvent_pairsBwd, pairsFwd, pairsFwd, prEvent_ans_pair (d := .inl x) hx,
      prEvent_ans_pair (d := .inl x') hx']
    simp only [freshSet, KeyFn.addD]
    by_cases ha : a₀ ∈ f.outs <;> by_cases hb : b₀ ∈ f.outs
    · simp only [ha, hb, ↓reduceIte]
      rw [key hx hx' hne a₀ b₀ ha, key hx' hx (Ne.symm hne) b₀ a₀ hb]
      by_cases hab : a₀ = b₀
      · subst hab
        simp
      · simp [Finset.mem_erase, hab, Ne.symm hab, ha, hb, Finset.card_erase_of_mem]
    · simp only [ha, hb, ↓reduceIte]
      rw [key hx hx' hne a₀ b₀ ha]
      simp [Finset.mem_erase, hb]
    · simp only [ha, hb, ↓reduceIte]
      rw [key hx' hx (Ne.symm hne) b₀ a₀ hb]
      simp [Finset.mem_erase, ha]
    · simp only [ha, hb, ↓reduceIte]
  · obtain ⟨hb, ha⟩ := mem_support_pairsBwd hp
    rw [mem_support_ans_of_lookup_eq_none (d := .inl x') hx'] at hb
    have hfb := KeyFn.fresh_of_mem_outs (y := p.2) hx' hb
    have hl : (f.addOr x' p.2).lookup (.inl x) = none := by
      change (f.addOr x' p.2).1 x = none
      rw [KeyFn.val_addOr hfb, Function.update_of_ne hne, hx]
    change p.1 ∈ support (ans (f.addOr x' p.2) (.inl x)) at ha
    rw [mem_support_ans_of_lookup_eq_none hl] at ha
    simp only [freshSet, KeyFn.outs_addOr hfb, Finset.mem_erase] at ha
    exact KeyFn.addOr_comm (KeyFn.fresh_of_mem_outs hx ha.2) hfb hne ha.1

/-- **Two fresh inverse queries** agree in either order: both draw two distinct unused inputs
uniformly. -/
theorem swapAgrees_inr_inr {f : KeyFn B} {y y' : B} (hy : f.inv y = none) (hy' : f.inv y' = none)
    (hne : y ≠ y') : SwapAgrees f (.inr y) (.inr y') := by
  -- After the edge from `a`, the other query draws from the unused inputs but `a`.
  have key : ∀ {y y' : B}, f.inv y = none → f.inv y' = none → y ≠ y' → ∀ a₀ b₀, a₀ ∈ f.ins →
      Pr{let b ← ans (f.addOr a₀ y) (.inr y')}[b = b₀] =
        if b₀ ∈ f.ins.erase a₀ then ((f.ins.erase a₀).card : ENNReal)⁻¹ else 0 := by
    intro y y' hy hy' hne a₀ b₀ ha
    have hf := KeyFn.fresh_of_mem_ins ha hy
    have hl : (f.addOr a₀ y).lookup (.inr y') = none := by
      change (f.addOr a₀ y).inv y' = none
      simp only [KeyFn.inv_addOr hf, Ne.symm hne, ↓reduceIte, hy']
    rw [prEvent_ans_eq, hl]
    simp only [freshSet, KeyFn.ins_addOr hf]
  refine ⟨evalDist_eq_of_prEvent_eq_eq _ _ (Set.toFinite _) (Set.toFinite _) fun p => ?_,
    fun p hp => ?_⟩
  · obtain ⟨a₀, b₀⟩ := p
    rw [prEvent_pairsBwd, pairsFwd, pairsFwd, prEvent_ans_pair (d := .inr y) hy,
      prEvent_ans_pair (d := .inr y') hy']
    simp only [freshSet, KeyFn.addD]
    by_cases ha : a₀ ∈ f.ins <;> by_cases hb : b₀ ∈ f.ins
    · simp only [ha, hb, ↓reduceIte]
      rw [key hy hy' hne a₀ b₀ ha, key hy' hy (Ne.symm hne) b₀ a₀ hb]
      by_cases hab : a₀ = b₀
      · subst hab
        simp
      · simp [Finset.mem_erase, hab, Ne.symm hab, ha, hb, Finset.card_erase_of_mem]
    · simp only [ha, hb, ↓reduceIte]
      rw [key hy hy' hne a₀ b₀ ha]
      simp [Finset.mem_erase, hb]
    · simp only [ha, hb, ↓reduceIte]
      rw [key hy' hy (Ne.symm hne) b₀ a₀ hb]
      simp [Finset.mem_erase, ha]
    · simp only [ha, hb, ↓reduceIte]
  · obtain ⟨hb, ha⟩ := mem_support_pairsBwd hp
    rw [mem_support_ans_of_lookup_eq_none (d := .inr y') hy'] at hb
    have hfb := KeyFn.fresh_of_mem_ins (x := p.2) hb hy'
    have hl : (f.addOr p.2 y').lookup (.inr y) = none := by
      change (f.addOr p.2 y').inv y = none
      simp only [KeyFn.inv_addOr hfb, hne, ↓reduceIte, hy]
    change p.1 ∈ support (ans (f.addOr p.2 y') (.inr y)) at ha
    rw [mem_support_ans_of_lookup_eq_none hl] at ha
    simp only [freshSet, KeyFn.ins_addOr hfb, Finset.mem_erase] at ha
    exact KeyFn.addOr_comm (KeyFn.fresh_of_mem_ins ha.2 hy) hfb ha.1 hne

/-- **A fresh forward query beside a fresh inverse query** agrees in either order: with
probability one over the number of unused blocks they link `x` to `y`, and otherwise draw an
unused output but `y` and an unused input but `x`. -/
theorem swapAgrees_inl_inr {f : KeyFn B} {x y : B} (hx : f.1 x = none) (hy : f.inv y = none) :
    SwapAgrees f (.inl x) (.inr y) := by
  have hyo : y ∈ f.outs := KeyFn.mem_outs.2 ((f.inv_eq_none_iff).1 hy)
  have hxi : x ∈ f.ins := KeyFn.mem_ins.2 hx
  -- After the edge `x ↦ a`, the inverse query of `y` is cached if `a = y`, else draws an unused
  -- input but `x`.
  have keyL : ∀ a₀ b₀, a₀ ∈ f.outs → Pr{let b ← ans (f.addOr x a₀) (.inr y)}[b = b₀] =
      if a₀ = y then (if x = b₀ then 1 else 0) else
        (if b₀ ∈ f.ins.erase x then ((f.ins.erase x).card : ENNReal)⁻¹ else 0) := by
    intro a₀ b₀ ha
    have hf := KeyFn.fresh_of_mem_outs hx ha
    rw [prEvent_ans_eq]
    by_cases hay : a₀ = y
    · have hl : (f.addOr x a₀).lookup (.inr y) = some x := by
        change (f.addOr x a₀).inv y = some x
        rw [KeyFn.inv_addOr hf]
        simp [hay]
      rw [hl]
      simp only [hay, ↓reduceIte]
    · have hl : (f.addOr x a₀).lookup (.inr y) = none := by
        change (f.addOr x a₀).inv y = none
        simp only [KeyFn.inv_addOr hf, Ne.symm hay, ↓reduceIte, hy]
      rw [hl]
      simp only [freshSet, KeyFn.ins_addOr hf, hay, ↓reduceIte]
  -- After the edge `b ↦ y`, the forward query of `x` is cached if `b = x`, else draws an unused
  -- output but `y`.
  have keyR : ∀ a₀ b₀, b₀ ∈ f.ins → Pr{let a ← ans (f.addOr b₀ y) (.inl x)}[a = a₀] =
      if b₀ = x then (if y = a₀ then 1 else 0) else
        (if a₀ ∈ f.outs.erase y then ((f.outs.erase y).card : ENNReal)⁻¹ else 0) := by
    intro a₀ b₀ hb
    have hf := KeyFn.fresh_of_mem_ins hb hy
    rw [prEvent_ans_eq]
    by_cases hbx : b₀ = x
    · have hl : (f.addOr b₀ y).lookup (.inl x) = some y := by
        change (f.addOr b₀ y).1 x = some y
        rw [KeyFn.val_addOr hf, hbx, Function.update_self]
      rw [hl]
      simp only [hbx, ↓reduceIte]
    · have hl : (f.addOr b₀ y).lookup (.inl x) = none := by
        change (f.addOr b₀ y).1 x = none
        rw [KeyFn.val_addOr hf, Function.update_of_ne (Ne.symm hbx), hx]
      rw [hl]
      simp only [freshSet, KeyFn.outs_addOr hf, hbx, ↓reduceIte]
  have hcard := KeyFn.card_ins_eq_card_outs f
  refine ⟨evalDist_eq_of_prEvent_eq_eq _ _ (Set.toFinite _) (Set.toFinite _) fun p => ?_,
    fun p hp => ?_⟩
  · obtain ⟨a₀, b₀⟩ := p
    rw [prEvent_pairsBwd, pairsFwd, pairsFwd, prEvent_ans_pair (d := .inl x) hx,
      prEvent_ans_pair (d := .inr y) hy]
    simp only [freshSet, KeyFn.addD]
    by_cases ha : a₀ ∈ f.outs <;> by_cases hb : b₀ ∈ f.ins
    · simp only [ha, hb, ↓reduceIte]
      rw [keyL a₀ b₀ ha, keyR a₀ b₀ hb]
      by_cases hay : a₀ = y <;> by_cases hbx : b₀ = x
      · subst hay hbx
        simp [hcard]
      · simp [hay, hbx, Ne.symm hbx]
      · simp [hay, hbx, Ne.symm hay]
      · simp [hay, hbx, ha, hb, Finset.card_erase_of_mem hxi, Finset.card_erase_of_mem hyo, hcard]
    · simp only [ha, hb, ↓reduceIte]
      rw [keyL a₀ b₀ ha]
      have hbx : b₀ ≠ x := fun e => hb (e ▸ hxi)
      simp [hb, Ne.symm hbx]
    · simp only [ha, hb, ↓reduceIte]
      rw [keyR a₀ b₀ hb]
      have hay : a₀ ≠ y := fun e => ha (e ▸ hyo)
      simp [ha, Ne.symm hay]
    · simp only [ha, hb, ↓reduceIte]
  · obtain ⟨hb, ha⟩ := mem_support_pairsBwd hp
    rw [mem_support_ans_of_lookup_eq_none (d := .inr y) hy] at hb
    have hfb := KeyFn.fresh_of_mem_ins (x := p.2) hb hy
    change p.1 ∈ support (ans (f.addOr p.2 y) (.inl x)) at ha
    change (f.addOr x p.1).addOr p.2 y = (f.addOr p.2 y).addOr x p.1
    by_cases hbx : p.2 = x
    · have hl : (f.addOr p.2 y).lookup (.inl x) = some y := by
        change (f.addOr p.2 y).1 x = some y
        rw [KeyFn.val_addOr hfb, hbx, Function.update_self]
      rw [mem_support_ans_of_lookup_eq_some hl] at ha
      rw [ha, hbx]
    · have hl : (f.addOr p.2 y).lookup (.inl x) = none := by
        change (f.addOr p.2 y).1 x = none
        rw [KeyFn.val_addOr hfb, Function.update_of_ne (Ne.symm hbx), hx]
      rw [mem_support_ans_of_lookup_eq_none hl] at ha
      simp only [freshSet, KeyFn.outs_addOr hfb, Finset.mem_erase] at ha
      exact KeyFn.addOr_comm (KeyFn.fresh_of_mem_outs hx ha.2) hfb (Ne.symm hbx) ha.1

/-- **Two queries at one key commute**: their answers and the final map have the same joint law
in either order. -/
theorem keyStep_swap (f : KeyFn B) (d d' : B ⊕ B) {γ : Type} [MeasurableSpace γ]
    (g : B → B → KeyFn B → ProbComp γ) :
    𝒟[keyStep f d >>= fun z => keyStep z.2 d' >>= fun y => g z.1 y.1 y.2] =
      𝒟[keyStep f d' >>= fun y => keyStep y.2 d >>= fun z => g z.1 y.1 z.2] := by
  -- A repeated or cached query agrees trivially; fresh queries by counting.
  by_cases hdd : d = d'
  · subst hdd
    exact keyStep_swap_of_swapAgrees (swapAgrees_self f d) g
  cases hl : f.lookup d with
  | some v => exact keyStep_swap_of_swapAgrees (swapAgrees_of_lookup_left hl d') g
  | none =>
    cases hl' : f.lookup d' with
    | some v => exact keyStep_swap_of_swapAgrees (swapAgrees_of_lookup_right d hl') g
    | none =>
      rcases d with x | y <;> rcases d' with x' | y'
      · exact keyStep_swap_of_swapAgrees
          (swapAgrees_inl_inl hl hl' fun e => hdd (congrArg Sum.inl e)) g
      · exact keyStep_swap_of_swapAgrees (swapAgrees_inl_inr hl hl') g
      · exact (keyStep_swap_of_swapAgrees (swapAgrees_inl_inr hl' hl)
          fun a b st => g b a st).symm
      · exact keyStep_swap_of_swapAgrees
          (swapAgrees_inr_inr hl hl' fun e => hdd (congrArg Sum.inr e)) g

/-! ## The cipher on partial injections -/

variable {K : Type} [DecidableEq K]

variable (K B) in
/-- **The lazily sampled ideal cipher on partial injections**: a query to key `k` runs
`keyStep` on that key's map. -/
noncomputable def implFn : QueryImpl (spec K B) (StateT (K → KeyFn B) ProbComp) :=
  ⟨fun q => StateT.mk fun c => (fun z => (z.1, Function.update c q.1 z.2)) <$> keyStep (c q.1) q.2⟩

/-- **The ideal cipher's queries commute**: at one key by `keyStep_swap`, at two keys because
they change different maps. -/
theorem commutes_implFn : Assay.RandomOracle.Commutes (implFn (K := K) (B := B)) := by
  rintro ⟨k, d⟩ ⟨k', d'⟩ c γ _ g
  simp only [implFn, StateT.run_mk, bind_map_left]
  by_cases hk : k = k'
  · subst hk
    simp only [Function.update_self, Function.update_idem]
    exact keyStep_swap (c k) d d' fun a b f => g a b (Function.update c k f)
  · simp only [Function.update_of_ne hk, Function.update_of_ne (Ne.symm hk)]
    refine (OracleComp.evalDist_bind_bind_swap _ _ _).trans ?_
    refine evalDist_bind_congr_of_support _ _ _ fun y _ => evalDist_bind_congr_of_support _ _ _
      fun z _ => ?_
    rw [Function.update_comm hk]

/-! ## From lists to partial injections -/

omit [DecidableEq B] [Fintype B] in
/-- Mapping a uniform element through a function of its value depends only on the set. -/
theorem map_uniformIn_congr {γ : Type} {s s' : Finset B} (h : s = s') (hs : s.Nonempty)
    (hs' : s'.Nonempty) (G : B → γ) :
    (fun y => G y.1) <$> uniformIn s hs = (fun y => G y.1) <$> uniformIn s' hs' := by
  subst h
  rfl

omit [Fintype B] [DecidableEq K] in
/-- A key's edges answer a forward query exactly when they hold the edge. -/
theorem lookupFwd_eq_some_iff {l : List (B × B)} (hl : Consistent l) {x y : B} :
    lookupFwd l x = some y ↔ (x, y) ∈ l :=
  lookup_inl_eq_some_iff (K := Unit) ⟨fun _ => l, fun _ => hl⟩ () x y

omit [Fintype B] [DecidableEq K] in
/-- A key's edges answer an inverse query exactly when they hold the edge. -/
theorem lookupInv_eq_some_iff {l : List (B × B)} (hl : Consistent l) {x y : B} :
    lookupInv l y = some x ↔ (x, y) ∈ l :=
  lookup_inr_eq_some_iff (K := Unit) ⟨fun _ => l, fun _ => hl⟩ () x y

/-- A table's edges as partial injections, one per key. -/
def Table.toFn (t : Table K B) : K → KeyFn B := fun k =>
  ⟨lookupFwd (t.1 k), fun _ _ _ hx hx' => (Prod.mk.inj (List.inj_on_of_nodup_map (t.2 k).2
    ((lookupFwd_eq_some_iff (t.2 k)).1 hx) ((lookupFwd_eq_some_iff (t.2 k)).1 hx') rfl)).1⟩

omit [DecidableEq K] in
/-- The partial injection answers inverse queries as the list does. -/
theorem inv_toFn (t : Table K B) (k : K) (y : B) : (t.toFn k).inv y = lookupInv (t.1 k) y := by
  apply Option.ext
  intro x
  rw [KeyFn.inv_eq_some_iff, lookupInv_eq_some_iff (t.2 k)]
  exact lookupFwd_eq_some_iff (t.2 k)

omit [DecidableEq K] in
/-- The list's unused outputs are the partial injection's. -/
theorem unusedOut_eq_outs (t : Table K B) (k : K) : unusedOut (t.1 k) = (t.toFn k).outs := by
  ext y
  rw [mem_unusedOut, KeyFn.mem_outs]
  constructor
  · intro hy x hx
    exact hy (List.mem_map.2 ⟨(x, y), (lookupFwd_eq_some_iff (t.2 k)).1 hx, rfl⟩)
  · intro hy hmem
    obtain ⟨e, he, rfl⟩ := List.mem_map.1 hmem
    exact hy e.1 ((lookupFwd_eq_some_iff (t.2 k)).2 he)

omit [DecidableEq K] in
/-- The list's unused inputs are the partial injection's. -/
theorem unusedIn_eq_ins (t : Table K B) (k : K) : unusedIn (t.1 k) = (t.toFn k).ins := by
  ext x
  rw [mem_unusedIn, KeyFn.mem_ins]
  exact (lookupFwd_eq_none_iff _ _).symm

/-- **Adding an edge to the list adds it to the partial injection.** -/
theorem toFn_addEdge (t : Table K B) (k : K) (x y : B) (hx : x ∉ (t.1 k).map Prod.fst)
    (hy : y ∉ (t.1 k).map Prod.snd) :
    (t.addEdge k x y hx hy).toFn = Function.update t.toFn k ((t.toFn k).addOr x y) := by
  have hf : (t.toFn k).Fresh x y := ⟨(lookupFwd_eq_none_iff _ _).2 hx, fun x' hx' => hy
    (List.mem_map.2 ⟨(x', y), (lookupFwd_eq_some_iff (t.2 k)).1 hx', rfl⟩)⟩
  funext k'
  apply Subtype.ext
  by_cases hk : k' = k
  · subst hk
    rw [Function.update_self, KeyFn.val_addOr hf]
    funext x'
    change lookupFwd (Function.update t.1 k' ((x, y) :: t.1 k') k') x' = _
    rw [Function.update_self]
    by_cases hx' : x' = x
    · subst hx'
      simp [lookupFwd]
    · rw [lookupFwd_cons_of_ne _ hx', Function.update_of_ne hx']
      rfl
  · rw [Function.update_of_ne hk]
    change lookupFwd (Function.update t.1 k ((x, y) :: t.1 k) k') = lookupFwd (t.1 k')
    rw [Function.update_of_ne hk]

/-- **The list cipher maps to the cipher on partial injections**: each query, read through
`Table.toFn`, is a query of `implFn`. -/
theorem map_step_run (q : K × (B ⊕ B)) (t : Table K B) :
    Prod.map id Table.toFn <$> (impl K B q).run t = (implFn (K := K) (B := B) q).run t.toFn := by
  obtain ⟨k, d⟩ := q
  change Prod.map id Table.toFn <$> step t (k, d) =
    (fun z => (z.1, Function.update t.toFn k z.2)) <$> keyStep (t.toFn k) d
  rcases d with x | y
  · dsimp only [step]
    split
    · next v h =>
      rw [keyStep_of_lookup_eq_some (f := t.toFn k) (d := .inl x) h, map_pure, map_pure]
      simp
    · next h =>
      rw [keyStep_inl_of_eq_none (f := t.toFn k) h, Functor.map_map, Functor.map_map]
      have hfun : (fun y : unusedOut (t.1 k) => Prod.map id Table.toFn
          (y.1, t.addEdge k x y.1 ((lookupFwd_eq_none_iff _ _).1 h) (mem_unusedOut.1 y.2))) =
          fun y => (y.1, Function.update t.toFn k ((t.toFn k).addOr x y.1)) :=
        funext fun y => by simp only [Prod.map, id, toFn_addEdge]
      rw [hfun]
      exact map_uniformIn_congr (unusedOut_eq_outs t k) _ _
        fun y => (y, Function.update t.toFn k ((t.toFn k).addOr x y))
  · dsimp only [step]
    have hinv := inv_toFn t k y
    split
    · next v h =>
      rw [keyStep_of_lookup_eq_some (f := t.toFn k) (d := .inr y) (hinv.trans h), map_pure,
        map_pure]
      simp
    · next h =>
      rw [keyStep_inr_of_eq_none (f := t.toFn k) (hinv.trans h), Functor.map_map,
        Functor.map_map]
      have hfun : (fun x : unusedIn (t.1 k) => Prod.map id Table.toFn
          (x.1, t.addEdge k x.1 y (mem_unusedIn.1 x.2) ((lookupInv_eq_none_iff _ _).1 h))) =
          fun x => (x.1, Function.update t.toFn k ((t.toFn k).addOr x.1 y)) :=
        funext fun x => by simp only [Prod.map, id, toFn_addEdge]
      rw [hfun]
      exact map_uniformIn_congr (unusedIn_eq_ins t k) _ _
        fun x => (x, Function.update t.toFn k ((t.toFn k).addOr x y))

/-- The list cipher is carried to the cipher on partial injections. -/
theorem carries_impl_toFn :
    Assay.RandomOracle.Carries (impl K B) (implFn (K := K) (B := B)) Table.toFn :=
  map_step_run

/-- **Extra computations are invisible beside a random oracle and the ideal cipher**: in the
experiment that answers uniform draws, a random oracle and the lazily sampled ideal cipher,
running each query of a computation after an extra computation leaves the law of its output
unchanged. -/
theorem evalDist_run'_simulateQ_withExtraState {ι₀ : Type} [DecidableEq ι₀]
    {spec₀ : OracleSpec.{0, 0} ι₀} [∀ t : spec₀.Domain, SampleableType (spec₀.Range t)]
    {α τ : Type} [MeasurableSpace α]
    (extra : τ → (t : (unifSpec + (spec₀ + spec K B)).Domain) →
      OracleComp (unifSpec + (spec₀ + spec K B)) τ)
    (record : τ → (t : (unifSpec + (spec₀ + spec K B)).Domain) →
      (unifSpec + (spec₀ + spec K B)).Range t → τ)
    (oa : OracleComp (unifSpec + (spec₀ + spec K B)) α) (r : τ)
    (s : spec₀.QueryCache × Table K B) :
    𝒟[(simulateQ ((QueryImpl.ofLift unifSpec ProbComp).liftTarget
          (StateT (spec₀.QueryCache × Table K B) ProbComp) +
          spec₀.randomOracle.parallelStateT (impl K B))
        ((simulateQ (Assay.RandomOracle.withExtraState extra record) oa).run' r)).run' s] =
      𝒟[(simulateQ ((QueryImpl.ofLift unifSpec ProbComp).liftTarget
          (StateT (spec₀.QueryCache × Table K B) ProbComp) +
          spec₀.randomOracle.parallelStateT (impl K B)) oa).run' s] := by
  -- Read the cipher's lists as partial injections, where the queries commute.
  have hc := ((carries_impl_toFn (K := K) (B := B)).parallelStateT_right
    spec₀.randomOracle).addUnif
  rw [hc.run'_simulateQ, hc.run'_simulateQ]
  exact ((Assay.RandomOracle.commutes_randomOracle (spec₀ := spec₀)).parallelStateT
    commutes_implFn).addUnif.evalDist_run'_simulateQ_withExtraState extra record oa r _

end Assay.IdealCipher
