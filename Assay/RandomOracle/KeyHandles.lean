/-
Copyright (c) 2026 Adam Hall. All rights reserved.
Released under the GNU General Public License v3.0 or later; see LICENSE.
Authors: Adam Hall
-/

module

public import Assay.RandomOracle.IdealCipherBeside
public import Assay.RandomOracle.WriteOnlyDraws
public import Mathlib.Data.List.GetD

/-!
# Secret keys behind handles

A signer that keys a random function with secret keys, some drawn and some derived from the
function's own outputs, can be written so that it never sees the keys: it asks for a fresh root
key or for a key derived at a point, and receives a *handle*, the key's index; it asks the
function at a handle and a point (`handleSpec`). Answered by value (`valueImpl`), a handle reads
its key and the function is asked at the key. Answered by handle (`handleImpl`), the function is
asked at the handle itself, and the keys are drawn and recorded without ever being read: a derived
key is the image under `f` of a fresh output. The two agree until two keys coincide or the program
misuses a handle: an unknown handle, a point both derived and asked, or a point derived twice,
which `handleImpl` flags (`relTriple_handleImpl_valueImpl`).

`handleImpl` is a handler whose record is written and never read (`recordDrawsImpl`), so its draws
can be made after the run.

## Main definitions

* `Assay.RandomOracle.handleSpec` — fresh roots, derived keys and function values, by handle.
* `Assay.RandomOracle.valueImpl` — handles read their keys.
* `Assay.RandomOracle.handleImpl` — the function asked at the handles; keys only recorded.
* `Assay.RandomOracle.HandleAgree` — the relation between the two states.

## Main statements

* `Assay.RandomOracle.relTriple_handleImpl_valueImpl` — one query, coupled until a key collision
  or a misuse.
* `Assay.RandomOracle.relTriple_valueImpl_valueIdealImpl` — the random function by key against
  the ideal cipher's forward queries, coupled until the function answers two points of a key
  alike.
* `Assay.RandomOracle.prEvent_fwdCollision_le_of_step` — any handler that adds at most one fresh
  function value per counted query collides with probability at most `q² / |B|`.
-/

@[expose] public section

open OracleSpec OracleComp OracleComp.ProgramLogic.Relational
open Assay.IdealCipher (fwdSpec)
open scoped ENNReal

namespace Assay.RandomOracle

/-- Queries by handle: a fresh root key, a key derived at a point, a value at a point. -/
inductive HandleQuery (B : Type) where
  | root : HandleQuery B
  | derive (h : ℕ) (x : B) : HandleQuery B
  | value (h : ℕ) (x : B) : HandleQuery B

/-- **Keys behind handles**: a root or a derived key is answered by its handle, a value by a
block. -/
abbrev handleSpec (B : Type) : OracleSpec (HandleQuery B)
  | .root => ℕ
  | .derive _ _ => ℕ
  | .value _ _ => B

variable {K B : Type} [DecidableEq K] [DecidableEq B] [Inhabited K]
  [SampleableType K] [SampleableType B] (f : B → K)

/-- **Handles read their keys**: the state holds the keys and the function's cache by key. -/
noncomputable def valueImpl :
    QueryImpl (handleSpec B) (StateT (List K × (fwdSpec K B).QueryCache) ProbComp) where
  toFun
  | .root => StateT.mk fun s => do
      let k ← $ᵗ K
      pure (s.1.length, s.1 ++ [k], s.2)
  | .derive h x => StateT.mk fun s => do
      let z ← ((fwdSpec K B).randomOracle (s.1.getD h default, x)).run s.2
      pure (s.1.length, s.1 ++ [f z.1], z.2)
  | .value h x => StateT.mk fun s =>
      (fun z => (z.1, s.1, z.2)) <$> ((fwdSpec K B).randomOracle (s.1.getD h default, x)).run s.2

variable (K B) in
/-- The state of `handleImpl` besides its record: the number of handles, the function's cache by
handle, the derived points and the misuse flag. -/
abbrev HandleState : Type := ℕ × (fwdSpec ℕ B).QueryCache × List (ℕ × B) × Bool

/-- A misuse of a handle: unknown, or at a derived point, or deriving at an asked point. -/
def HandleMisuse (s : HandleState B) : HandleQuery B → Bool
  | .root => false
  | .derive h x => decide (s.1 ≤ h ∨ (h, x) ∈ s.2.2.1 ∨ (s.2.1 (h, x)).isSome)
  | .value h x => decide (s.1 ≤ h ∨ (h, x) ∈ s.2.2.1)

/-- The step of `handleImpl` on its state besides the record, with the labels of the keys to
draw: `true` for a root, `false` for a derived key. -/
noncomputable def handleBase :
    (t : (handleSpec B).Domain) → HandleState B →
      ProbComp ((handleSpec B).Range t × HandleState B × List Bool)
  | .root, s => pure (s.1, (s.1 + 1, s.2.1, s.2.2.1, s.2.2.2), [true])
  | .derive h x, s => pure (s.1, (s.1 + 1, s.2.1, s.2.2.1 ++ [(h, x)],
      s.2.2.2 || HandleMisuse s (.derive h x)), [false])
  | .value h x, s => (fun z => (z.1, (s.1, z.2, s.2.2.1, s.2.2.2 || HandleMisuse s (.value h x)),
      [])) <$> ((fwdSpec ℕ B).randomOracle (h, x)).run s.2.1

/-- The draw of a key: uniform for a root, the image under `f` of a uniform block if derived. -/
noncomputable def keyDraw : Bool → ProbComp K
  | true => $ᵗ K
  | false => f <$> ($ᵗ B)

/-- **The function asked at the handles**: the keys are drawn and recorded, never read. -/
noncomputable abbrev handleImpl :
    QueryImpl (handleSpec B) (StateT (HandleState B × List K) ProbComp) :=
  recordDrawsImpl handleBase (keyDraw f)

/-! ## The coupling -/

/-- **The two states agree**: the same keys, one handle per key, the cache by handle read at the
keys off the derived points, and cached keys among the keys. -/
def HandleAgree (u : HandleState B × List K) (s : List K × (fwdSpec K B).QueryCache) : Prop :=
  u.2 = s.1 ∧ u.1.1 = s.1.length ∧ (∀ h x, (u.1.2.1 (h, x)).isSome → h < u.1.1) ∧
    (∀ k x, (s.2 (k, x)).isSome → k ∈ s.1) ∧
    ∀ h x, h < u.1.1 → (h, x) ∉ u.1.2.2.1 → s.2 (s.1.getD h default, x) = u.1.2.1 (h, x)

omit [DecidableEq K] [DecidableEq B] [SampleableType K] [SampleableType B] in
/-- The empty states agree. -/
theorem handleAgree_empty : HandleAgree (((0, ∅, [], false), []) : HandleState B × List K)
    (([], ∅) : List K × (fwdSpec K B).QueryCache) :=
  ⟨rfl, rfl, fun _ _ h => by simp at h, fun _ _ h => by simp at h, fun _ _ h => by simp at h⟩

/-- **The handle game has gone wrong**: a misuse was flagged or two keys coincide. -/
def HandleBad (u : HandleState B × List K) : Prop := u.1.2.2.2 = true ∨ ¬ u.2.Nodup

/-- A fresh root key: the same draw on both sides. -/
theorem relTriple_handleImpl_valueImpl_root (u : HandleState B × List K)
    (s : List K × (fwdSpec K B).QueryCache) (hR : HandleAgree u s) :
    RelTriple ((handleImpl f .root).run u) ((valueImpl f .root).run s)
      (fun p q => HandleBad p.2 ∨ (p.1 = q.1 ∧ HandleAgree p.2 q.2)) := by
  obtain ⟨⟨n, c, d, fl⟩, keys⟩ := u
  obtain ⟨keys', c'⟩ := s
  obtain ⟨h1, h2, hc, hc', hagree⟩ := hR
  dsimp only at h1 h2 hc hc' hagree
  subst h1 h2
  simp only [recordDrawsImpl_run, handleBase, valueImpl, keyDraw, StateT.run_mk,
    pure_bind, List.mapM_cons, List.mapM_nil, bind_assoc]
  refine relTriple_bind (relTriple_refl _) fun k k' (hk : k = k') => ?_
  subst hk
  refine relTriple_pure_pure ?_
  by_cases hmem : k ∈ keys
  · exact Or.inl (Or.inr fun hnd => (List.nodup_append.1 hnd).2.2 k hmem k (by simp) rfl)
  refine Or.inr ⟨rfl, rfl, by simp, fun h x hx => Nat.lt_succ_of_lt (hc h x hx), fun k₁ x hx =>
    List.mem_append_left _ (hc' k₁ x hx), fun h x hh hd => ?_⟩
  rcases Nat.lt_succ_iff_lt_or_eq.1 (by simpa using hh) with hh | rfl
  · rw [List.getD_append _ _ _ _ hh]
    exact hagree h x hh hd
  · have hk : (keys ++ [k]).getD keys.length default = k := by simp
    rw [hk]
    have h1 : c' (k, x) = none := Option.not_isSome_iff_eq_none.1 fun h => hmem (hc' k x h)
    have h2 : c (keys.length, x) = none :=
      Option.not_isSome_iff_eq_none.1 fun h => lt_irrefl _ (hc _ x h)
    rw [h1, h2]

omit [DecidableEq K] [DecidableEq B] [Inhabited K] [SampleableType K] [SampleableType B] in
/-- A query whose every outcome flags a misuse is coupled with anything. -/
theorem relTriple_of_flag {α β : Type} (oa : ProbComp (α × HandleState B × List K))
    (ob : ProbComp β) (hfl : ∀ p ∈ support oa, p.2.1.2.2.2 = true) (Q : _ → β → Prop) :
    RelTriple oa ob (fun p q => HandleBad p.2 ∨ Q p q) :=
  relTriple_post_mono (relTriple_prod (P := fun p => p.2.1.2.2.2 = true) (Q := fun _ => True)
    hfl fun _ _ => trivial) fun _ _ h => Or.inl (Or.inl h.1)

/-- A derived key: a misuse is flagged; otherwise the point is fresh on both sides and the same
output gives the key. -/
theorem relTriple_handleImpl_valueImpl_derive (h : ℕ) (x : B) (u : HandleState B × List K)
    (s : List K × (fwdSpec K B).QueryCache) (hR : HandleAgree u s) (hb : ¬ HandleBad u) :
    RelTriple ((handleImpl f (.derive h x)).run u) ((valueImpl f (.derive h x)).run s)
      (fun p q => HandleBad p.2 ∨ (p.1 = q.1 ∧ HandleAgree p.2 q.2)) := by
  obtain ⟨⟨n, c, d, fl⟩, keys⟩ := u
  obtain ⟨keys', c'⟩ := s
  obtain ⟨h1, h2, hc, hc', hagree⟩ := hR
  dsimp only at h1 h2 hc hc' hagree
  subst h1 h2
  have hfl : fl = false := by simpa using fun h => hb (Or.inl h)
  have hnd : keys.Nodup := not_not.1 fun h => hb (Or.inr h)
  subst hfl
  simp only [recordDrawsImpl_run, handleBase, valueImpl, keyDraw, StateT.run_mk,
    pure_bind, List.mapM_cons, List.mapM_nil, bind_assoc, Bool.false_or]
  by_cases hm : HandleMisuse (keys.length, c, d, false) (.derive h x) = true
  · refine relTriple_of_flag _ _ (fun p hp => ?_) _
    simp only [support_bind, support_map, Set.mem_iUnion, Set.mem_image, support_pure,
      Set.mem_singleton_iff] at hp
    obtain ⟨_, ⟨y, -, rfl⟩, ⟨_, -, rfl⟩⟩ := hp
    simpa using hm
  simp only [HandleMisuse, decide_eq_true_eq, not_or, not_le, Option.not_isSome_iff_eq_none]
    at hm
  obtain ⟨hh, hd, hnone⟩ := hm
  have hnone' : c' (keys.getD h default, x) = none := (hagree h x hh hd).trans hnone
  rw [randomOracle.run_eq]
  simp only [hnone', bind_map_left, bind_assoc, pure_bind]
  refine relTriple_bind (relTriple_refl ($ᵗ B)) fun y y' (hy : y = y') => ?_
  subst hy
  refine relTriple_pure_pure ?_
  by_cases hmem : f y ∈ keys
  · exact Or.inl (Or.inr fun hnd => (List.nodup_append.1 hnd).2.2 _ hmem _ (by simp) rfl)
  have hkey : keys.getD h default ∈ keys := by
    rw [List.getD_eq_getElem _ _ hh]; exact List.getElem_mem hh
  refine Or.inr ⟨rfl, rfl, by simp, fun h' x' hx => Nat.lt_succ_of_lt (hc h' x' hx),
    fun k' x' hx => ?_, fun h' x' hh' hd' => ?_⟩
  · by_cases he : (k', x') = (keys.getD h default, x)
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
      exact List.mem_append_left _ hkey
    · rw [QueryCache.cacheQuery_of_ne _ _ he] at hx
      exact List.mem_append_left _ (hc' k' x' hx)
  · have hd'' : (h', x') ∉ d ∧ (h', x') ≠ (h, x) := by simpa [not_or] using hd'
    rcases Nat.lt_succ_iff_lt_or_eq.1 (by simpa using hh') with hlt | rfl
    · rw [List.getD_append _ _ _ _ hlt]
      have hne : (keys.getD h' default, x') ≠ (keys.getD h default, x) := by
        intro he
        have he1 := (Prod.mk.inj he).1
        rw [List.getD_eq_getElem _ _ hlt, List.getD_eq_getElem _ _ hh] at he1
        exact hd''.2 (by rw [(List.Nodup.getElem_inj_iff hnd).1 he1, (Prod.mk.inj he).2])
      rw [QueryCache.cacheQuery_of_ne _ _ hne]
      exact hagree h' x' hlt hd''.1
    · have hk : (keys ++ [f y]).getD keys.length default = f y := by simp
      have hne : (f y, x') ≠ (keys.getD h default, x) := fun he =>
        hmem ((Prod.mk.inj he).1 ▸ hkey)
      rw [hk, QueryCache.cacheQuery_of_ne _ _ hne,
        Option.not_isSome_iff_eq_none.1 fun h => hmem (hc' _ x' h),
        Option.not_isSome_iff_eq_none.1 fun h => lt_irrefl _ (hc _ x' h)]

/-- A value: a misuse is flagged; otherwise both sides read the same cache entry, or draw it
alike. -/
theorem relTriple_handleImpl_valueImpl_value (h : ℕ) (x : B) (u : HandleState B × List K)
    (s : List K × (fwdSpec K B).QueryCache) (hR : HandleAgree u s) (hb : ¬ HandleBad u) :
    RelTriple ((handleImpl f (.value h x)).run u) ((valueImpl f (.value h x)).run s)
      (fun p q => HandleBad p.2 ∨ (p.1 = q.1 ∧ HandleAgree p.2 q.2)) := by
  obtain ⟨⟨n, c, d, fl⟩, keys⟩ := u
  obtain ⟨keys', c'⟩ := s
  obtain ⟨h1, h2, hc, hc', hagree⟩ := hR
  dsimp only at h1 h2 hc hc' hagree
  subst h1 h2
  have hfl : fl = false := by simpa using fun h => hb (Or.inl h)
  have hnd : keys.Nodup := not_not.1 fun h => hb (Or.inr h)
  subst hfl
  simp only [recordDrawsImpl_run, handleBase, valueImpl, StateT.run_mk, List.mapM_nil,
    bind_map_left, pure_bind, List.append_nil, Bool.false_or]
  by_cases hm : HandleMisuse (keys.length, c, d, false) (.value h x) = true
  · refine relTriple_of_flag _ _ (fun p hp => ?_) _
    simp only [support_bind, Set.mem_iUnion, support_pure, Set.mem_singleton_iff] at hp
    obtain ⟨_, -, rfl⟩ := hp
    simpa using hm
  simp only [HandleMisuse, decide_eq_true_eq, not_or, not_le] at hm
  obtain ⟨hh, hd⟩ := hm
  have hkey : keys.getD h default ∈ keys := by
    rw [List.getD_eq_getElem _ _ hh]; exact List.getElem_mem hh
  have hsame := hagree h x hh hd
  rw [randomOracle.run_eq, randomOracle.run_eq, hsame]
  cases hv : c (h, x) with
  | some v =>
    simp only [pure_bind, map_pure]
    exact relTriple_pure_pure (Or.inr ⟨rfl, rfl, rfl, hc, hc', hagree⟩)
  | none =>
    simp only [bind_assoc, pure_bind, map_bind, map_pure]
    refine relTriple_bind (relTriple_refl ($ᵗ B)) fun y y' (hy : y = y') => ?_
    subst hy
    refine relTriple_pure_pure (Or.inr ⟨rfl, rfl, rfl, fun h' x' hx => ?_, fun k' x' hx => ?_,
      fun h' x' hh' hd' => ?_⟩)
    · by_cases he : (h', x') = (h, x)
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj he; exact hh
      · rw [QueryCache.cacheQuery_of_ne _ _ he] at hx; exact hc h' x' hx
    · by_cases he : (k', x') = (keys.getD h default, x)
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj he; exact hkey
      · rw [QueryCache.cacheQuery_of_ne _ _ he] at hx; exact hc' k' x' hx
    · by_cases he : (h', x') = (h, x)
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
        rw [QueryCache.cacheQuery_self, QueryCache.cacheQuery_self]
      · have hne : (keys.getD h' default, x') ≠ (keys.getD h default, x) := by
          intro he'
          have he1 := (Prod.mk.inj he').1
          rw [List.getD_eq_getElem _ _ hh', List.getD_eq_getElem _ _ hh] at he1
          exact he (by rw [(List.Nodup.getElem_inj_iff hnd).1 he1, (Prod.mk.inj he').2])
        rw [QueryCache.cacheQuery_of_ne _ _ hne, QueryCache.cacheQuery_of_ne _ _ he]
        exact hagree h' x' hh' hd'

/-- **One query by handle, coupled with the query by value** until two keys coincide or a handle
is misused. -/
theorem relTriple_handleImpl_valueImpl (t : (handleSpec B).Domain) (u : HandleState B × List K)
    (s : List K × (fwdSpec K B).QueryCache) (hR : HandleAgree u s) (hb : ¬ HandleBad u) :
    RelTriple ((handleImpl f t).run u) ((valueImpl f t).run s)
      (fun p q => HandleBad p.2 ∨ (p.1 = q.1 ∧ HandleAgree p.2 q.2)) := by
  rcases t with _ | ⟨h, x⟩ | ⟨h, x⟩
  · exact relTriple_handleImpl_valueImpl_root f u s hR
  · exact relTriple_handleImpl_valueImpl_derive f h x u s hR hb
  · exact relTriple_handleImpl_valueImpl_value f h x u s hR hb

omit [DecidableEq K] [Inhabited K] in
/-- **A bad handle state stays bad.** -/
theorem handleBad_of_mem_support (t : (handleSpec B).Domain) {u : HandleState B × List K}
    (hb : HandleBad u) {z} (hz : z ∈ support ((handleImpl f t).run u)) : HandleBad z.2 := by
  obtain ⟨⟨n, c, d, fl⟩, keys⟩ := u
  rcases t with _ | ⟨h, x⟩ | ⟨h, x⟩ <;>
    simp only [recordDrawsImpl_run, handleBase, keyDraw, List.mapM_cons, List.mapM_nil,
      support_bind, support_pure, Set.mem_iUnion, Set.mem_singleton_iff, bind_map_left, pure_bind,
      bind_assoc] at hz
  all_goals
    obtain ⟨_, -, rfl⟩ := hz
    rcases hb with hb | hb
    · exact Or.inl (by simp_all)
    · exact Or.inr fun hnd => hb (hnd.sublist (List.sublist_append_left _ _))

/-! ## Handles on an ideal cipher -/

section Ideal

variable [Fintype B]

omit [Inhabited K] [SampleableType K] [SampleableType B] in
open Assay.IdealCipher in
/-- **A query of the ideal cipher writes only its own key**: a key with edges after the query
had edges before, or is the queried key. -/
theorem ne_nil_of_mem_support_impl (q : K × (B ⊕ B)) (t : Table K B) {z : B × Table K B}
    (hz : z ∈ support ((impl K B q).run t)) {k : K} (hk : z.2.1 k ≠ []) :
    t.1 k ≠ [] ∨ k = q.1 := by
  -- A cached query keeps the table; a fresh one adds one edge at the queried key.
  cases hq : lookup t q with
  | some u =>
    rw [impl_run_of_lookup_eq_some t q hq, support_pure, Set.mem_singleton_iff] at hz
    subst hz
    exact Or.inl hk
  | none =>
    obtain ⟨⟨x, y⟩, he⟩ := List.exists_mem_of_ne_nil _ hk
    rcases (mem_step_iff t q hq hz k x y).1 he with h | h
    · exact Or.inl (List.ne_nil_of_mem h)
    · exact Or.inr h.1

open Assay.IdealCipher in
/-- **Handles read their keys, on an ideal cipher**: as `valueImpl`, with forward queries to a
cipher table in place of the random function. -/
noncomputable def valueIdealImpl :
    QueryImpl (handleSpec B) (StateT (List K × Table K B) ProbComp) where
  toFun
  | .root => StateT.mk fun s => do
      let k ← $ᵗ K
      pure (s.1.length, s.1 ++ [k], s.2)
  | .derive h x => StateT.mk fun s => do
      let z ← (impl K B (s.1.getD h default, .inl x)).run s.2
      pure (s.1.length, s.1 ++ [f z.1], z.2)
  | .value h x => StateT.mk fun s =>
      (fun z => (z.1, s.1, z.2)) <$> (impl K B (s.1.getD h default, .inl x)).run s.2

open Assay.IdealCipher in
/-- **One query by value on a random function, coupled with the query on an ideal cipher** until
the function answers two plaintexts at one key alike. -/
theorem relTriple_valueImpl_valueIdealImpl (t : (handleSpec B).Domain)
    (s : List K × (fwdSpec K B).QueryCache) (u : List K × Table K B)
    (hR : u.1 = s.1 ∧ FwdAgree s.2 u.2) :
    RelTriple ((valueImpl f t).run s) ((valueIdealImpl f t).run u)
      (fun p q => FwdCollision p.2.2 ∨ (p.1 = q.1 ∧ q.2.1 = p.2.1 ∧ FwdAgree p.2.2 q.2.2)) := by
  obtain ⟨keys, c⟩ := s
  obtain ⟨keys', tb⟩ := u
  obtain ⟨h1, hag⟩ := hR
  dsimp only at h1 hag
  subst h1
  have hq : ∀ k x, ((fwdSpec K B).randomOracle (k, x)).run c =
      ((fwdSpec K B).romImpl (.inr (k, x))).run c := fun _ _ => rfl
  have hi : ∀ k x, (impl K B (k, .inl x)).run tb = (fwdImpl K B (.inr (k, x))).run tb :=
    fun _ _ => rfl
  rcases t with _ | ⟨h, x⟩ | ⟨h, x⟩
  · simp only [valueImpl, valueIdealImpl, StateT.run_mk]
    refine relTriple_bind (relTriple_refl _) fun k k' (hk : k = k') => ?_
    subst hk
    exact relTriple_pure_pure (Or.inr ⟨rfl, rfl, hag⟩)
  · simp only [valueImpl, valueIdealImpl, StateT.run_mk, hq, hi]
    refine relTriple_bind (relTriple_romImpl_fwdImpl _ c tb hag) fun z w hzw => ?_
    rcases hzw with hc | ⟨he, hag'⟩
    · exact relTriple_pure_pure (Or.inl hc)
    · rw [he]; exact relTriple_pure_pure (Or.inr ⟨rfl, rfl, hag'⟩)
  · simp only [valueImpl, valueIdealImpl, StateT.run_mk, hq, hi]
    refine relTriple_map (relTriple_post_mono (relTriple_romImpl_fwdImpl _ c tb hag) ?_)
    rintro z w (hc | ⟨he, hag'⟩)
    · exact Or.inl hc
    · exact Or.inr ⟨he, rfl, hag'⟩

omit [Fintype B] in
open Assay.IdealCipher in
/-- **A collision stays** under a query by value. -/
theorem fwdCollision_of_mem_support_valueImpl (t : (handleSpec B).Domain)
    (s : List K × (fwdSpec K B).QueryCache) (hc : FwdCollision s.2) {z}
    (hz : z ∈ support ((valueImpl f t).run s)) : FwdCollision z.2.2 := by
  obtain ⟨keys, c⟩ := s
  have hq : ∀ k x, ((fwdSpec K B).randomOracle (k, x)).run c =
      ((fwdSpec K B).romImpl (.inr (k, x))).run c := fun _ _ => rfl
  rcases t with _ | ⟨h, x⟩ | ⟨h, x⟩
  · simp only [valueImpl, StateT.run_mk, support_bind, support_pure, Set.mem_iUnion,
      Set.mem_singleton_iff] at hz
    obtain ⟨_, -, rfl⟩ := hz
    exact hc
  · simp only [valueImpl, StateT.run_mk, hq, support_bind, support_pure, Set.mem_iUnion,
      Set.mem_singleton_iff] at hz
    obtain ⟨w, hw, rfl⟩ := hz
    exact fwdCollision_of_mem_support_romImpl _ c hc hw
  · simp only [valueImpl, StateT.run_mk, hq, support_map, Set.mem_image] at hz
    obtain ⟨w, hw, rfl⟩ := hz
    exact fwdCollision_of_mem_support_romImpl _ c hc hw

omit [Fintype B] in
open Assay.IdealCipher in
/-- A step of `valueImpl` leaves the function's cache as it was or caches one fresh point. -/
theorem valueImpl_cache_step (t : HandleQuery B) (s : List K × (fwdSpec K B).QueryCache) {z}
    (hz : z ∈ support ((valueImpl f t).run s)) :
    z.2.2 = s.2 ∨ ∃ q u, s.2 q = none ∧ z.2.2 = s.2.cacheQuery q u := by
  obtain ⟨keys, c⟩ := s
  rcases t with _ | ⟨h, x⟩ | ⟨h, x⟩
  · simp only [valueImpl, StateT.run_mk, support_bind, support_pure, Set.mem_iUnion,
      Set.mem_singleton_iff] at hz
    obtain ⟨_, -, rfl⟩ := hz
    exact Or.inl rfl
  · simp only [valueImpl, StateT.run_mk, support_bind, support_pure, Set.mem_iUnion,
      Set.mem_singleton_iff] at hz
    obtain ⟨y, hy, rfl⟩ := hz
    rcases mem_support_randomOracle_run hy with ⟨-, h⟩ | ⟨h₁, h₂⟩
    · exact Or.inl h
    · exact Or.inr ⟨_, _, h₁, h₂⟩
  · simp only [valueImpl, StateT.run_mk, support_map, Set.mem_image] at hz
    obtain ⟨y, hy, rfl⟩ := hz
    rcases mem_support_randomOracle_run hy with ⟨-, h⟩ | ⟨h₁, h₂⟩
    · exact Or.inl h
    · exact Or.inr ⟨_, _, h₁, h₂⟩

open Assay.IdealCipher in
/-- A step of `valueImpl` from a cache without collisions makes one with probability at most the
number of cached points over `|B|`. -/
theorem prEvent_valueImpl_fwdCollision_le (t : HandleQuery B)
    (s : List K × (fwdSpec K B).QueryCache) (hfin : (cachedSet s.2).Finite)
    (hc : ¬FwdCollision s.2) :
    Pr{let z ← (valueImpl f t).run s}[FwdCollision z.2.2] ≤
      (cachedSet s.2).ncard * (Fintype.card B : ℝ≥0∞)⁻¹ := by
  set ε := (Fintype.card B : ℝ≥0∞)⁻¹
  obtain ⟨keys, c⟩ := s
  have hfresh : ∀ q' : K × B,
      Pr{let z ← ((fwdSpec K B).randomOracle q').run c}[FwdCollision z.2] ≤
        (cachedSet c).ncard * ε := by
    intro q'
    rw [randomOracle.run_eq]
    split
    · simp [hc]
    · rw [bind_pure_comp, prEvent_map]
      calc Pr{let u ← ($ᵗ (fwdSpec K B).Range q' : ProbComp B)}[
              ((fun u => (u, c.cacheQuery q' u)) u).2 |> FwdCollision] ≤
            Pr{let u ← ($ᵗ B : ProbComp B)}[∃ t ∈ hfin.toFinset, c t = some u] :=
            prEvent_mono _ _ _ fun u h => by
              obtain ⟨t, ht, e⟩ := exists_eq_some_of_fwdCollision_cacheQuery hc h
              exact ⟨t, by simpa using ht, e⟩
        _ ≤ hfin.toFinset.card * ε := prEvent_exists_finset_le_card_mul _ _ _ fun t _ => by
            cases h : c t with
            | none => simp
            | some v =>
              simp only [Option.some.injEq]
              exact (SampleableType.prEvent_uniformSample_eq_singleton' v).le
        _ = (cachedSet c).ncard * ε := by rw [Set.ncard_eq_toFinset_card _ hfin]
  rcases t with _ | ⟨h, x⟩ | ⟨h, x⟩
  · simp only [valueImpl, StateT.run_mk, bind_pure_comp, prEvent_map]
    simp [hc]
  · refine le_trans (le_of_eq ?_) (hfresh (keys.getD h default, x))
    simp only [valueImpl, StateT.run_mk, bind_pure_comp, prEvent_map]
  · refine le_trans (le_of_eq ?_) (hfresh (keys.getD h default, x))
    simp only [valueImpl, StateT.run_mk, prEvent_map]

omit [Inhabited K] [SampleableType K] [SampleableType B] in
open Assay.IdealCipher in
/-- **Collisions of a random function read through any handler**: if the handler's steps leave a
cache untouched except at counted queries, where they cache at most one fresh point and make a
collision with probability at most the number of cached points over `|B|`, a run with at most `q`
counted queries from the empty cache makes a collision with probability at most `q² / |B|`. -/
theorem prEvent_fwdCollision_le_of_step {ι σ : Type} {spec : OracleSpec ι}
    (impl : QueryImpl spec (StateT σ ProbComp)) (P : spec.Domain → Bool)
    (cache : σ → (fwdSpec K B).QueryCache)
    (hsupp : ∀ t s z, z ∈ support ((impl t).run s) → cache z.2 = cache s ∨
      (P t = true ∧ ∃ q u, cache s q = none ∧ cache z.2 = (cache s).cacheQuery q u))
    (hprob : ∀ t s, P t = true → (cachedSet (cache s)).Finite → ¬FwdCollision (cache s) →
      Pr{let z ← (impl t).run s}[FwdCollision (cache z.2)] ≤
        (cachedSet (cache s)).ncard * (Fintype.card B : ℝ≥0∞)⁻¹)
    {α : Type} (oa : OracleComp spec α) {q : ℕ} (hq : IsQueryBoundP oa (fun t => P t = true) q)
    (s : σ) (hs : cache s = ∅) :
    Pr{let z ← (simulateQ impl oa).run s}[FwdCollision (cache z.2)] ≤
      (q : ℝ≥0∞) ^ 2 * (Fintype.card B : ℝ≥0∞)⁻¹ := by
  -- The `i`-th counted query makes a collision with probability at most `i / |B|`.
  set ε := (Fintype.card B : ℝ≥0∞)⁻¹
  have h := prEvent_simulateQ_run_le_sum_of_isQueryBoundP impl (fun t => P t = true)
    (fun s => (cachedSet (cache s)).ncard) (fun s => (cachedSet (cache s)).Finite)
    (fun s => FwdCollision (cache s)) (fun n => n * ε) (fun m n hmn => by dsimp only; gcongr)
    (fun t s hs z hz => by
      rcases hsupp t s z hz with h | ⟨-, q', u, -, h⟩
      · rw [h]; exact hs
      · rw [h, cachedSet_cacheQuery]; exact hs.insert q')
    (fun t s ht _ hb z hz => by
      rcases hsupp t s z hz with h | ⟨h', -⟩
      · rw [h]; exact ⟨rfl, hb⟩
      · simp [h'] at ht)
    (fun t s _ _ _ z hz => by
      rcases hsupp t s z hz with h | ⟨-, q', u, -, h⟩
      · rw [h]; omega
      · rw [h, cachedSet_cacheQuery]; exact Set.ncard_insert_le _ _)
    (fun t s ht hfin hc => hprob t s ht hfin hc) oa hq s (by simp [hs, cachedSet])
    (fun ⟨_, _, _, _, _, _, _, h, _⟩ => by simp [hs] at h)
  refine h.trans ?_
  simp only [hs, cachedSet, QueryCache.empty_apply, Option.isSome_none, Bool.false_eq_true,
    Set.ofPred_false, Set.ncard_empty, zero_add]
  calc ∑ i ∈ Finset.range q, (i : ℝ≥0∞) * ε ≤ ∑ _i ∈ Finset.range q, (q : ℝ≥0∞) * ε :=
        Finset.sum_le_sum fun i hi => by gcongr; exact_mod_cast (Finset.mem_range.1 hi).le
    _ = (q : ℝ≥0∞) ^ 2 * ε := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring

open Assay.IdealCipher in
/-- **Collisions of the random function behind handles, beside another handler**: a run with at
most `q` queries by handle answers two plaintexts at one key alike with probability at most
`q² / |B|`. -/
theorem prEvent_beside_valueImpl_fwdCollision_le {ι' σ : Type} {spec' : OracleSpec ι'}
    (O : QueryImpl spec' (StateT σ ProbComp)) {α : Type} (oa : OracleComp (spec' + handleSpec B) α)
    {q : ℕ} (hq : IsQueryBoundP oa (fun t => t.isRight = true) q) (a : σ) (keys : List K) :
    Pr{let z ← (simulateQ (O.parallelStateT (valueImpl f)) oa).run (a, keys, ∅)}[
        FwdCollision z.2.2.2] ≤ (q : ℝ≥0∞) ^ 2 * (Fintype.card B : ℝ≥0∞)⁻¹ :=
  prEvent_fwdCollision_le_of_step (O.parallelStateT (valueImpl f)) (fun t => t.isRight)
    (fun s : σ × List K × (fwdSpec K B).QueryCache => s.2.2)
    (fun t s z hz => by
      rcases t with t | t <;>
        simp only [QueryImpl.parallelStateT, StateT.run_mk, support_map, Set.mem_image] at hz <;>
        obtain ⟨w, hw, rfl⟩ := hz
      · exact Or.inl rfl
      · rcases valueImpl_cache_step f t s.2 hw with h | h
        · exact Or.inl h
        · exact Or.inr ⟨rfl, h⟩)
    (fun t s ht hfin hc => by
      rcases t with t | t
      · simp at ht
      · simp only [QueryImpl.parallelStateT, StateT.run_mk, prEvent_map]
        exact prEvent_valueImpl_fwdCollision_le f t s.2 hfin hc)
    oa hq _ rfl

/-- The keys at which a table of the ideal cipher has an edge. -/
def touchedKeys (t : Assay.IdealCipher.Table K B) : Set K := {k | t.1 k ≠ []}

omit [Inhabited K] [SampleableType K] [SampleableType B] in
/-- **A query of the ideal cipher touches at most its own key**: the touched keys stay touched and
at most the queried key joins them. -/
theorem touchedKeys_impl_run (t : Assay.IdealCipher.Table K B) (q : K × (B ⊕ B)) {z}
    (hz : z ∈ support ((Assay.IdealCipher.impl K B q).run t)) :
    touchedKeys t ⊆ touchedKeys z.2 ∧ touchedKeys z.2 ⊆ insert q.1 (touchedKeys t) := by
  have hadd : ∀ (k : K) x y hx hy, touchedKeys t ⊆ touchedKeys (t.addEdge k x y hx hy) ∧
      touchedKeys (t.addEdge k x y hx hy) ⊆ insert k (touchedKeys t) := by
    intro k x y hx hy
    refine ⟨fun k' hk' => ?_, fun k' hk' => ?_⟩
    · by_cases h : k' = k
      · subst h; simp [touchedKeys, Assay.IdealCipher.Table.addEdge]
      · simpa [touchedKeys, Assay.IdealCipher.Table.addEdge, Function.update_of_ne h] using hk'
    · by_cases h : k' = k
      · exact Or.inl h
      · exact Or.inr (by
          simpa [touchedKeys, Assay.IdealCipher.Table.addEdge, Function.update_of_ne h] using hk')
  obtain ⟨k, x | y⟩ := q
  · simp only [Assay.IdealCipher.impl, StateT.run_mk, Assay.IdealCipher.step] at hz
    split at hz
    · simp only [support_pure, Set.mem_singleton_iff] at hz
      subst hz; exact ⟨subset_rfl, Set.subset_insert _ _⟩
    · simp only [support_map, Set.mem_image] at hz
      obtain ⟨w, -, rfl⟩ := hz
      dsimp only; exact hadd _ _ _ _ _
  · simp only [Assay.IdealCipher.impl, StateT.run_mk, Assay.IdealCipher.step] at hz
    split at hz
    · simp only [support_pure, Set.mem_singleton_iff] at hz
      subst hz; exact ⟨subset_rfl, Set.subset_insert _ _⟩
    · simp only [support_map, Set.mem_image] at hz
      obtain ⟨w, -, rfl⟩ := hz
      dsimp only; exact hadd _ _ _ _ _

omit [DecidableEq K] [DecidableEq B] [Fintype B] [Inhabited K] [SampleableType K]
  [SampleableType B] in
/-- The number of keys a step touches grows by at most one. -/
theorem ncard_touchedKeys_le_of_subset {t t' : Assay.IdealCipher.Table K B} {k : K}
    (h₁ : touchedKeys t ⊆ touchedKeys t') (h₂ : touchedKeys t' ⊆ insert k (touchedKeys t)) :
    (touchedKeys t').ncard ≤ (touchedKeys t).ncard + 1 := by
  by_cases hfin : (touchedKeys t).Finite
  · exact (Set.ncard_le_ncard h₂ (hfin.insert k)).trans (Set.ncard_insert_le _ _)
  · rw [Set.Infinite.ncard (fun h => hfin (h.subset h₁))]; omega

end Ideal

end Assay.RandomOracle
