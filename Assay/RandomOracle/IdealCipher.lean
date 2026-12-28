/-
  Assay - machine-checked cryptographic reference specifications
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/hatter6822/Orbcrypt/blob/main/LICENSE
-/

module
public import Assay.RandomOracle.CachedRun
public import VCVio.OracleComp.Constructions.SampleableType.Measure

/-!
# The lazily sampled ideal cipher

An ideal cipher with keys `K` on blocks `B` is a family of independent uniform permutations of
`B`, one per key, that a program can evaluate in both directions: the forward query `(k, inl x)`
asks for `E_k(x)` and the inverse query `(k, inr y)` for `E_k⁻¹(y)` (`Assay.IdealCipher.spec`).

`Assay.IdealCipher.impl` samples it lazily. Its state records, per key, the edges `x ↦ y` fixed
so far, with distinct inputs and distinct outputs (`Assay.IdealCipher.Table`). A query that an
edge answers returns that answer; a fresh forward query draws a uniform output that no edge of
the key uses, and a fresh inverse query a uniform unused input, and records the new edge. The
answers read from the edges form a cache (`Assay.IdealCipher.cacheOf`) in which the handler
caches its answers (`caches_impl`), so a run against the ideal cipher replays from its final
table (`Assay.RandomOracle.evalWithAnswerFn_eq_of_mem_support_run`). A fresh answer lands in a
fixed set `T` with probability at most `|T| / (|B| - n)`, where `n` is the number of edges of
the key (`prEvent_impl_mem_le`).

## Main definitions

* `Assay.IdealCipher.spec` — forward and inverse queries.
* `Assay.IdealCipher.Table` — the edges fixed so far, per key.
* `Assay.IdealCipher.cacheOf` — the answers the edges give.
* `Assay.IdealCipher.impl` — the lazily sampled ideal cipher.

## Main statements

* `Assay.IdealCipher.caches_impl` — the ideal cipher caches its answers in its edges.
* `Assay.IdealCipher.prEvent_impl_mem_le` — a fresh answer hits a fixed set rarely.
* `Assay.IdealCipher.mem_step_iff` — a fresh query adds its edge and keeps the others.
-/

@[expose] public section

open OracleSpec OracleComp

namespace Assay.IdealCipher

variable (K B : Type)

/-- **The ideal cipher's queries**: `(k, inl x)` asks for `E_k(x)`, `(k, inr y)` for
`E_k⁻¹(y)`; both answer a block. -/
abbrev spec : OracleSpec (K × (B ⊕ B)) := fun _ => B

/-- A key's edges are consistent: distinct inputs and distinct outputs. -/
def Consistent {B : Type} (l : List (B × B)) : Prop :=
  (l.map Prod.fst).Nodup ∧ (l.map Prod.snd).Nodup

/-- **The edges fixed so far**, per key, each key's edges consistent. -/
def Table : Type := {t : K → List (B × B) // ∀ k, Consistent (t k)}

/-- A uniform element of a nonempty finite set. -/
noncomputable def uniformIn {B : Type} (s : Finset B) (hs : s.Nonempty) : ProbComp s :=
  haveI : Nonempty s := hs.to_subtype
  haveI := SampleableType.ofFintype s
  $ᵗ s

/-- The support of a uniform element of a finite set. -/
theorem mem_support_uniformIn {B : Type} {s : Finset B} (hs : s.Nonempty) (y : s) :
    y ∈ support (uniformIn s hs) := by
  have : Nonempty s := hs.to_subtype
  let := SampleableType.ofFintype s
  exact mem_support_uniformSample _

/-- A uniform element of a finite set lies in `T` with probability at most `|T| / |s|`. -/
theorem prEvent_uniformIn_mem_le {B : Type} {s : Finset B} (hs : s.Nonempty) (T : Finset B) :
    Pr{let y ← uniformIn s hs}[y.1 ∈ T] ≤ T.card / s.card := by
  -- Count: the elements of `s` in `T` inject into `T`.
  classical
  have : Nonempty s := hs.to_subtype
  let := SampleableType.ofFintype s
  change Pr{let y ← $ᵗ s}[y.1 ∈ T] ≤ _
  rw [SampleableType.prEvent_uniformSample, Fintype.card_coe]
  refine ENNReal.div_le_div_right (Nat.cast_le.2 ?_) _
  exact Finset.card_le_card_of_injOn Subtype.val (fun y hy => by simpa using hy)
    (fun a _ b _ h => Subtype.ext h)

variable {K B} [DecidableEq K] [DecidableEq B]

/-- The table with no edges. -/
def Table.empty : Table K B := ⟨fun _ => [], fun _ => ⟨List.nodup_nil, List.nodup_nil⟩⟩

/-- The output of an edge from `x`, if any. -/
def lookupFwd (l : List (B × B)) (x : B) : Option B := (l.find? fun e => e.1 = x).map Prod.snd

/-- The input of an edge to `y`, if any. -/
def lookupInv (l : List (B × B)) (y : B) : Option B := (l.find? fun e => e.2 = y).map Prod.fst

/-- The answer the edges give to a query, if any. -/
def lookup (t : Table K B) : (q : K × (B ⊕ B)) → Option B
  | (k, .inl x) => lookupFwd (t.1 k) x
  | (k, .inr y) => lookupInv (t.1 k) y

/-- **The answers the edges give**, as a cache. -/
def cacheOf (t : Table K B) : (spec K B).QueryCache := ⟨lookup t⟩

/-- A forward lookup fails exactly when no edge has the input. -/
theorem lookupFwd_eq_none_iff (l : List (B × B)) (x : B) :
    lookupFwd l x = none ↔ x ∉ l.map Prod.fst := by
  simp only [lookupFwd, Option.map_eq_none_iff, List.find?_eq_none, decide_eq_true_eq,
    List.mem_map, not_exists, not_and]

/-- An inverse lookup fails exactly when no edge has the output. -/
theorem lookupInv_eq_none_iff (l : List (B × B)) (y : B) :
    lookupInv l y = none ↔ y ∉ l.map Prod.snd := by
  simp only [lookupInv, Option.map_eq_none_iff, List.find?_eq_none, decide_eq_true_eq,
    List.mem_map, not_exists, not_and]

/-- An edge with another input does not change a forward lookup. -/
theorem lookupFwd_cons_of_ne (l : List (B × B)) {x x' y : B} (h : x' ≠ x) :
    lookupFwd ((x, y) :: l) x' = lookupFwd l x' := by
  simp [lookupFwd, Ne.symm h]

/-- An edge with another output does not change an inverse lookup. -/
theorem lookupInv_cons_of_ne (l : List (B × B)) {x y y' : B} (h : y' ≠ y) :
    lookupInv ((x, y) :: l) y' = lookupInv l y' := by
  simp [lookupInv, Ne.symm h]

/-- An output that an inverse lookup finds is the output of an edge. -/
theorem mem_snd_of_lookupInv_eq_some {l : List (B × B)} {y x : B} (h : lookupInv l y = some x) :
    y ∈ l.map Prod.snd := by
  by_contra hy
  rw [(lookupInv_eq_none_iff l y).2 hy] at h
  cases h

/-- An input that a forward lookup finds is the input of an edge. -/
theorem mem_fst_of_lookupFwd_eq_some {l : List (B × B)} {x y : B} (h : lookupFwd l x = some y) :
    x ∈ l.map Prod.fst := by
  by_contra hx
  rw [(lookupFwd_eq_none_iff l x).2 hx] at h
  cases h

/-! ## Fresh edges -/

variable [Fintype B]

/-- The outputs that no edge of the key uses. -/
def unusedOut (l : List (B × B)) : Finset B := Finset.univ \ (l.map Prod.snd).toFinset

/-- The inputs that no edge of the key uses. -/
def unusedIn (l : List (B × B)) : Finset B := Finset.univ \ (l.map Prod.fst).toFinset

/-- A block is an unused output exactly when no edge has it as output. -/
theorem mem_unusedOut {l : List (B × B)} {y : B} : y ∈ unusedOut l ↔ y ∉ l.map Prod.snd := by
  simp [unusedOut]

/-- A block is an unused input exactly when no edge has it as input. -/
theorem mem_unusedIn {l : List (B × B)} {x : B} : x ∈ unusedIn l ↔ x ∉ l.map Prod.fst := by
  simp [unusedIn]

omit [DecidableEq B] in
/-- A key whose edges miss some input has fewer edges than blocks. -/
theorem length_lt_card_of_not_mem {l : List (B × B)} {f : B × B → B} (hl : (l.map f).Nodup)
    {x : B} (hx : x ∉ l.map f) : l.length < Fintype.card B := by
  have := (List.nodup_cons.2 ⟨hx, hl⟩).length_le_card
  simp only [List.length_cons, List.length_map] at this
  omega

/-- A key's unused outputs number the blocks minus its edges. -/
theorem card_unusedOut {l : List (B × B)} (hl : Consistent l) :
    (unusedOut l).card = Fintype.card B - l.length := by
  rw [unusedOut, Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
    List.toFinset_card_of_nodup hl.2, List.length_map]

/-- A key's unused inputs number the blocks minus its edges. -/
theorem card_unusedIn {l : List (B × B)} (hl : Consistent l) :
    (unusedIn l).card = Fintype.card B - l.length := by
  rw [unusedIn, Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
    List.toFinset_card_of_nodup hl.1, List.length_map]

/-- An input without an edge leaves an unused output. -/
theorem unusedOut_nonempty {l : List (B × B)} (hl : Consistent l) {x : B}
    (hx : x ∉ l.map Prod.fst) : (unusedOut l).Nonempty := by
  rw [← Finset.card_pos, card_unusedOut hl]
  have := length_lt_card_of_not_mem hl.1 hx
  omega

/-- An output without an edge leaves an unused input. -/
theorem unusedIn_nonempty {l : List (B × B)} (hl : Consistent l) {y : B}
    (hy : y ∉ l.map Prod.snd) : (unusedIn l).Nonempty := by
  rw [← Finset.card_pos, card_unusedIn hl]
  have := length_lt_card_of_not_mem hl.2 hy
  omega

/-- The table with the edge `x ↦ y` added to key `k`, for an unused input and output. -/
def Table.addEdge (t : Table K B) (k : K) (x y : B) (hx : x ∉ (t.1 k).map Prod.fst)
    (hy : y ∉ (t.1 k).map Prod.snd) : Table K B :=
  ⟨Function.update t.1 k ((x, y) :: t.1 k), fun k' => by
    by_cases hk : k' = k
    · subst hk
      simp only [Function.update_self, Consistent, List.map_cons]
      exact ⟨List.nodup_cons.2 ⟨hx, (t.2 k').1⟩, List.nodup_cons.2 ⟨hy, (t.2 k').2⟩⟩
    · rw [Function.update_of_ne hk]
      exact t.2 k'⟩

/-- One query to the lazily sampled ideal cipher, from the table `t`. -/
noncomputable def step (t : Table K B) : (q : K × (B ⊕ B)) → ProbComp (B × Table K B)
  | (k, .inl x) =>
    match h : lookupFwd (t.1 k) x with
    | some y => pure (y, t)
    | none =>
      have hx := (lookupFwd_eq_none_iff _ _).1 h
      (fun y => (y.1, t.addEdge k x y.1 hx (mem_unusedOut.1 y.2))) <$>
        uniformIn (unusedOut (t.1 k)) (unusedOut_nonempty (t.2 k) hx)
  | (k, .inr y) =>
    match h : lookupInv (t.1 k) y with
    | some x => pure (x, t)
    | none =>
      have hy := (lookupInv_eq_none_iff _ _).1 h
      (fun x => (x.1, t.addEdge k x.1 y (mem_unusedIn.1 x.2) hy)) <$>
        uniformIn (unusedIn (t.1 k)) (unusedIn_nonempty (t.2 k) hy)

variable (K B) in
/-- **The lazily sampled ideal cipher**, with its table as state. -/
noncomputable def impl : QueryImpl (spec K B) (StateT (Table K B) ProbComp) :=
  ⟨fun q => StateT.mk fun t => step t q⟩

/-! ## Caching and fresh answers -/

omit [Fintype B] in
/-- Adding an edge from an unused input to an unused output keeps every answer the table gave, and
answers both the edge's queries. -/
theorem lookup_addEdge (t : Table K B) (k : K) (x y : B) (hx : x ∉ (t.1 k).map Prod.fst)
    (hy : y ∉ (t.1 k).map Prod.snd) :
    lookup (t.addEdge k x y hx hy) (k, .inl x) = some y ∧
      lookup (t.addEdge k x y hx hy) (k, .inr y) = some x ∧
      ∀ q v, lookup t q = some v → lookup (t.addEdge k x y hx hy) q = some v := by
  -- Only key `k` changes, and there the new edge's input and output were unused.
  refine ⟨by simp [lookup, Table.addEdge, lookupFwd], by simp [lookup, Table.addEdge, lookupInv],
    ?_⟩
  rintro ⟨k', d⟩ v hv
  by_cases hk : k' = k
  · subst hk
    rcases d with x' | y'
    · have hne : x' ≠ x := fun h => hx (h ▸ mem_fst_of_lookupFwd_eq_some hv)
      simpa [lookup, Table.addEdge, lookupFwd_cons_of_ne _ hne] using hv
    · have hne : y' ≠ y := fun h => hy (h ▸ mem_snd_of_lookupInv_eq_some hv)
      simpa [lookup, Table.addEdge, lookupInv_cons_of_ne _ hne] using hv
  · rcases d with x' | y' <;> simpa [lookup, Table.addEdge, Function.update_of_ne hk] using hv

/-- **The ideal cipher caches its answers** in the answers its edges give. -/
theorem caches_impl : Assay.RandomOracle.Caches (impl K B) cacheOf := by
  -- A cached query changes nothing; a fresh one adds an edge between unused blocks.
  rintro ⟨k, d⟩ t z hz
  change z ∈ support (step t (k, d)) at hz
  rcases d with x | y
  · dsimp only [step] at hz
    split at hz
    · next y h =>
      simp only [support_pure, Set.mem_singleton_iff] at hz
      subst hz
      exact ⟨h, le_rfl⟩
    · next h =>
      simp only [support_map, Set.mem_image] at hz
      obtain ⟨y, -, rfl⟩ := hz
      have := lookup_addEdge t k x y.1 ((lookupFwd_eq_none_iff _ _).1 h) (mem_unusedOut.1 y.2)
      exact ⟨this.1, fun q v hv => this.2.2 q v hv⟩
  · dsimp only [step] at hz
    split at hz
    · next x h =>
      simp only [support_pure, Set.mem_singleton_iff] at hz
      subst hz
      exact ⟨h, le_rfl⟩
    · next h =>
      simp only [support_map, Set.mem_image] at hz
      obtain ⟨x, -, rfl⟩ := hz
      have := lookup_addEdge t k x.1 y (mem_unusedIn.1 x.2) ((lookupInv_eq_none_iff _ _).1 h)
      exact ⟨this.2.1, fun q v hv => this.2.2 q v hv⟩

/-- **A fresh answer of the ideal cipher hits a fixed set rarely**: at most `|T| / (|B| - n)`,
where `n` is the number of edges of the queried key. -/
theorem prEvent_impl_mem_le (t : Table K B) (q : K × (B ⊕ B)) (hq : lookup t q = none)
    (T : Finset B) :
    Pr{let z ← (impl K B q).run t}[z.1 ∈ T] ≤
      T.card / ((Fintype.card B - (t.1 q.1).length : ℕ) : ENNReal) := by
  -- A fresh query draws a uniform unused block, of which there are `|B| - n`.
  change Pr{let z ← step t q}[z.1 ∈ T] ≤ _
  rcases q with ⟨k, x | y⟩
  · dsimp only [step]
    split
    · next h => exact absurd hq (by simp [lookup, h])
    · next h =>
      rw [prEvent_map]
      have := prEvent_uniformIn_mem_le (unusedOut_nonempty (t.2 k)
        ((lookupFwd_eq_none_iff _ _).1 h)) T
      rwa [card_unusedOut (t.2 k)] at this
  · dsimp only [step]
    split
    · next h => exact absurd hq (by simp [lookup, h])
    · next h =>
      rw [prEvent_map]
      have := prEvent_uniformIn_mem_le (unusedIn_nonempty (t.2 k)
        ((lookupInv_eq_none_iff _ _).1 h)) T
      rwa [card_unusedIn (t.2 k)] at this

/-- **A fresh answer of the ideal cipher seen through a map**: if each value of `f` has at most
`m` preimages, `f` of a fresh answer lands in `W` with probability at most `|W| · m / (|B| - n)`,
where `n` is the number of edges of the queried key. -/
theorem prEvent_impl_map_mem_le {C : Type} [DecidableEq C] (t : Table K B) (q : K × (B ⊕ B))
    (hq : lookup t q = none) (f : B → C) (m : ℕ)
    (hf : ∀ c, (Finset.univ.filter fun b => f b = c).card ≤ m) (W : Finset C) :
    Pr{let z ← (impl K B q).run t}[f z.1 ∈ W] ≤
      (W.card * m : ℕ) / ((Fintype.card B - (t.1 q.1).length : ℕ) : ENNReal) := by
  -- The blocks that `f` sends into `W` are at most `|W| · m`.
  have hT : (Finset.univ.filter fun b => f b ∈ W).card ≤ W.card * m := by
    rw [mul_comm]
    refine Finset.card_le_mul_card_image_of_maps_to (fun b hb => (Finset.mem_filter.1 hb).2) m
      fun c _ => le_trans (Finset.card_le_card fun b hb => ?_) (hf c)
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb ⊢
    exact hb.2
  calc Pr{let z ← (impl K B q).run t}[f z.1 ∈ W]
      = Pr{let z ← (impl K B q).run t}[z.1 ∈ Finset.univ.filter fun b => f b ∈ W] := by simp
    _ ≤ _ := prEvent_impl_mem_le t q hq _
    _ ≤ _ := by gcongr

/-- A cached query of the ideal cipher returns its cached answer and keeps the table. -/
theorem impl_run_of_lookup_eq_some (t : Table K B) (q : K × (B ⊕ B)) {u : B}
    (hq : lookup t q = some u) : (impl K B q).run t = pure (u, t) := by
  change step t q = _
  rcases q with ⟨k, x | y⟩
  · dsimp only [step]
    split
    · next v h =>
      have : v = u := by simpa [lookup, h] using hq
      rw [this]
    · next h => simp [lookup, h] at hq
  · dsimp only [step]
    split
    · next v h =>
      have : v = u := by simpa [lookup, h] using hq
      rw [this]
    · next h => simp [lookup, h] at hq

/-- The edge that a query and its answer make: input first. -/
def edgeOf : (B ⊕ B) → B → B × B
  | .inl x, y => (x, y)
  | .inr y, x => (x, y)

/-- **A fresh query of the ideal cipher is a draw followed by an update**: its table is a function
of its answer, has at most one more edge, at the queried key, and gains no edge but the one the
query and its answer make. -/
theorem exists_impl_run_eq_map (t : Table K B) (q : K × (B ⊕ B)) (hq : lookup t q = none) :
    ∃ upd : B → Table K B,
      (impl K B q).run t = (fun u => (u, upd u)) <$> (Prod.fst <$> (impl K B q).run t) ∧
      (∀ u k, ((upd u).1 k).length ≤ (t.1 k).length + 1) ∧
      ∀ u k e, e ∈ (upd u).1 k → e ∈ t.1 k ∨ (k = q.1 ∧ e = edgeOf q.2 u) := by
  -- The new edge joins the query to the answer; an answer that is not a fresh block keeps `t`.
  classical
  have hlen : ∀ k' x y hx hy k, ((t.addEdge k' x y hx hy).1 k).length ≤ (t.1 k).length + 1 := by
    intro k' x y hx hy k
    by_cases hk : k = k'
    · subst hk
      simp [Table.addEdge]
    · simp [Table.addEdge, Function.update_of_ne hk]
  have hedge : ∀ k' x y hx hy k e, e ∈ (t.addEdge k' x y hx hy).1 k →
      e ∈ t.1 k ∨ (k = k' ∧ e = (x, y)) := by
    intro k' x y hx hy k e he
    by_cases hk : k = k'
    · subst hk
      simp only [Table.addEdge, Function.update_self, List.mem_cons] at he
      exact he.elim (fun h => Or.inr ⟨rfl, h⟩) Or.inl
    · simp only [Table.addEdge, Function.update_of_ne hk] at he
      exact Or.inl he
  rcases q with ⟨k, x | y⟩
  · change lookupFwd (t.1 k) x = none at hq
    have hx := (lookupFwd_eq_none_iff _ _).1 hq
    refine ⟨fun u => if hu : u ∉ (t.1 k).map Prod.snd then t.addEdge k x u hx hu else t, ?_,
      fun u k' => ?_, fun u k' e he => ?_⟩
    · change step t (k, .inl x) = _ <$> (Prod.fst <$> step t (k, .inl x))
      dsimp only [step]
      split
      · next h => simp [h] at hq
      · next h =>
        simp only [Functor.map_map]
        refine congrArg (· <$> _) (funext fun y => ?_)
        simp [mem_unusedOut.1 y.2]
    · dsimp only
      split
      · exact hlen _ _ _ _ _ _
      · exact Nat.le_succ _
    · dsimp only at he
      split at he
      · exact hedge _ _ _ _ _ _ _ he
      · exact Or.inl he
  · change lookupInv (t.1 k) y = none at hq
    have hy := (lookupInv_eq_none_iff _ _).1 hq
    refine ⟨fun u => if hu : u ∉ (t.1 k).map Prod.fst then t.addEdge k u y hu hy else t, ?_,
      fun u k' => ?_, fun u k' e he => ?_⟩
    · change step t (k, .inr y) = _ <$> (Prod.fst <$> step t (k, .inr y))
      dsimp only [step]
      split
      · next h => simp [h] at hq
      · next h =>
        simp only [Functor.map_map]
        refine congrArg (· <$> _) (funext fun x => ?_)
        simp [mem_unusedIn.1 x.2]
    · dsimp only
      split
      · exact hlen _ _ _ _ _ _
      · exact Nat.le_succ _
    · dsimp only at he
      split at he
      · exact hedge _ _ _ _ _ _ _ he
      · exact Or.inl he

omit [Fintype B] [DecidableEq K] in
/-- **A table's forward answers are its edges.** -/
theorem lookup_inl_eq_some_iff (t : Table K B) (k : K) (x y : B) :
    lookup t (k, .inl x) = some y ↔ (x, y) ∈ t.1 k := by
  change (((t.1 k).find? fun e => e.1 = x).map Prod.snd) = some y ↔ _
  constructor
  · intro h
    obtain ⟨e, he, rfl⟩ := Option.map_eq_some_iff.1 h
    have hx := List.find?_some he
    have hmem := List.mem_of_find?_eq_some he
    simp only [decide_eq_true_eq] at hx
    rw [← hx]
    exact hmem
  · intro h
    rcases he : (t.1 k).find? (fun e => e.1 = x) with _ | e
    · rw [List.find?_eq_none] at he
      exact absurd (he _ h) (by simp)
    · have hx := List.find?_some he
      simp only [decide_eq_true_eq] at hx
      have := List.inj_on_of_nodup_map (t.2 k).1 (List.mem_of_find?_eq_some he) h hx
      rw [he, this]
      rfl

omit [Fintype B] [DecidableEq K] in
/-- **A table's inverse answers are its edges.** -/
theorem lookup_inr_eq_some_iff (t : Table K B) (k : K) (x y : B) :
    lookup t (k, .inr y) = some x ↔ (x, y) ∈ t.1 k := by
  change (((t.1 k).find? fun e => e.2 = y).map Prod.fst) = some x ↔ _
  constructor
  · intro h
    obtain ⟨e, he, rfl⟩ := Option.map_eq_some_iff.1 h
    have hy := List.find?_some he
    have hmem := List.mem_of_find?_eq_some he
    simp only [decide_eq_true_eq] at hy
    rw [← hy]
    exact hmem
  · intro h
    rcases he : (t.1 k).find? (fun e => e.2 = y) with _ | e
    · rw [List.find?_eq_none] at he
      exact absurd (he _ h) (by simp)
    · have hy := List.find?_some he
      simp only [decide_eq_true_eq] at hy
      have := List.inj_on_of_nodup_map (t.2 k).2 (List.mem_of_find?_eq_some he) h hy
      rw [he, this]
      rfl

/-- **The edges after a step of the ideal cipher**: a fresh query adds the edge it makes with its
answer and keeps the others. -/
theorem mem_step_iff (t : Table K B) (q : K × (B ⊕ B))
    (hq : lookup t q = none) {z : B × Table K B}
    (hz : z ∈ support ((impl K B q).run t)) (k : K) (x y : B) :
    (x, y) ∈ z.2.1 k ↔ (x, y) ∈ t.1 k ∨ (k = q.1 ∧ (x, y) = edgeOf q.2 z.1) := by
  -- The new table's edges are at most the old ones and the new edge; it caches both.
  have hc := caches_impl q t z hz
  constructor
  · intro h
    obtain ⟨upd, hrun, -, hedge⟩ := exists_impl_run_eq_map t q hq
    rw [hrun, support_map] at hz
    obtain ⟨a, -, rfl⟩ := hz
    exact hedge a k (x, y) h
  · rintro (h | ⟨rfl, he⟩)
    · exact (lookup_inl_eq_some_iff _ _ _ _).1
        (hc.2 (t := (k, .inl x)) ((lookup_inl_eq_some_iff _ _ _ _).2 h))
    · obtain ⟨k, x' | y'⟩ := q
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
        exact (lookup_inl_eq_some_iff _ _ _ _).1 hc.1
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
        exact (lookup_inr_eq_some_iff _ _ _ _).1 hc.1

end Assay.IdealCipher
