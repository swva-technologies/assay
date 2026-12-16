/-
Copyright (c) 2026 swva-technologies. All rights reserved.
Released under MIT license as described in the file LICENSE.
-/

module

public import Mathlib.Data.Set.Function

/-!
# The unique element, if there is one

A straight-line extractor reads values back from what it knows: the unique known preimage of a
hash value, the unique seed of a commitment. `uniqueChoice P` is the element satisfying `P` when
exactly one does, and `none` otherwise; `uniqueChoice_eq_some` reads it off any witness.

## Main definitions

* `Assay.uniqueChoice` — the element satisfying a predicate, if it is unique.

## Main results

* `Assay.uniqueChoice_eq_some` — with a unique element, `uniqueChoice` returns it.
* `Assay.existsUnique_preimage` — a known preimage is unique among the known inputs when the
  map has no collision there.
-/

@[expose] public section

namespace Assay

open Classical in
/-- The element satisfying `P`, if exactly one does. -/
noncomputable def uniqueChoice {α : Type*} (P : α → Prop) : Option α :=
  if h : ∃! x, P x then some h.exists.choose else none

/-- `uniqueChoice` returns the unique element. -/
theorem uniqueChoice_eq_some {α : Type*} {P : α → Prop} (h : ∃! x, P x) {a : α} (ha : P a) :
    uniqueChoice P = some a := by
  classical
  rw [uniqueChoice, dite_eq_left h, h.unique h.exists.choose_spec ha]

/-- The known preimage is unique when the map has no collision among the known inputs. -/
theorem existsUnique_preimage {α β : Type*} {known : Set α} {f : α → β}
    (hinj : Set.InjOn f known) {x : α} (hx : x ∈ known) :
    ∃! y, y ∈ known ∧ f y = f x :=
  ⟨x, ⟨hx, rfl⟩, fun _ hy => hinj hy.1 hx hy.2⟩

end Assay
