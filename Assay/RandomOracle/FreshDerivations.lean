/-
  Assay - machine-checked cryptographic reference specifications
  Copyright (C) 2026  swva-technologies
  MIT License; see LICENSE.
-/

module

public import VCVio.OracleComp.QueryTracking.RandomOracle.HiddenSeed
public import VCVio.OracleComp.SimSemantics.StateT.UntilBad
public import VCVio.OracleComp.SimSemantics.StateT.StateProjection

/-!
# Fresh derivations

In VCVio's ideal hidden-seed game (`SecretEncoding.idealImpl`) a derivation is answered by an
independent table, lazily: a second derivation of the same input reads the first answer back. A
signer whose derived answers are later moved by a change of variables needs them never read
back. This file replaces the table by fresh draws: `freshImpl` draws every derivation afresh and
writes it over the table, and the two games differ only once some input is derived twice
(`prEvent_idealImpl_le_freshImpl_add`). The fresh game never reads a derived answer, so it
keeps only the set of derived inputs (`domainImpl`, `map_run_simulateQ_freshImpl`).

## Main definitions

* `Assay.RandomOracle.freshImpl` — derivations drawn afresh.
* `Assay.RandomOracle.domainImpl` — the same, recording only the derived inputs.
* `Assay.RandomOracle.domainMapImpl` — `domainImpl` with each derived answer passed through a map.

## Main statements

* `Assay.RandomOracle.prEvent_idealImpl_le_freshImpl_add` — the ideal game is the fresh one, up
  to a repeated derivation.
* `Assay.RandomOracle.map_run_simulateQ_freshImpl` — the fresh game forgets its answers.
* `Assay.RandomOracle.run_simulateQ_domainMapImpl_evalDistEq` — maps that keep the uniform
  distribution keep the game's law; `run_simulateQ_domainImpl_liftM` — a lifted sampling
  computation leaves the state.
-/

@[expose] public section

namespace Assay.RandomOracle

open OracleComp OracleSpec SecretEncoding

variable {ι : Type} [DecidableEq ι] {pub : OracleSpec ι} [∀ t, SampleableType (pub.Range t)]
  {X R : Type} [DecidableEq X] [SampleableType R]

variable (pub X R) in
/-- **Fresh derivations**: the ideal game, except that every derivation is drawn afresh and
written over the table, whether or not its input was drawn before. -/
noncomputable def freshImpl :
    QueryImpl (pub.withDerivations X R) (StateT (SplitCache pub X R) ProbComp) where
  toFun
  | .inl (.inl n) => StateT.mk fun st => (fun u => (u, st)) <$> (unifSpec.query n : ProbComp _)
  | .inl (.inr t) => StateT.mk fun st =>
      (fun z => (z.1, (z.2, st.2))) <$> (pub.randomOracle t).run st.1
  | .inr x => StateT.mk fun st => (fun u => (u, (st.1, st.2.cacheQuery x u))) <$> ($ᵗ R)

/-- Whether a query derives an input that was derived before. -/
def repeatQuery (st : SplitCache pub X R) : (pub.withDerivations X R).Domain → Bool
  | .inr x => (st.2 x).isSome
  | _ => false

variable (pub X R) in
/-- The ideal game with a flag raised by a repeated derivation. -/
noncomputable def idealRepeatImpl :
    QueryImpl (pub.withDerivations X R) (StateT (SplitCache pub X R × Bool) ProbComp) :=
  (idealImpl pub X R).extendState fun t st _ _ f => f || repeatQuery st t

variable (pub X R) in
/-- The fresh-derivation game with a flag raised by a repeated derivation. -/
noncomputable def freshRepeatImpl :
    QueryImpl (pub.withDerivations X R) (StateT (SplitCache pub X R × Bool) ProbComp) :=
  (freshImpl pub X R).extendState fun t st _ _ f => f || repeatQuery st t

/-- Once raised, the repeat flag stays raised in the ideal game. -/
theorem idealRepeatImpl_preservesInv :
    QueryImpl.PreservesInv (idealRepeatImpl pub X R) fun st => st.2 = true := by
  intro t st hst z hz
  simp only [idealRepeatImpl, QueryImpl.extendState_apply, support_bind, support_pure,
    Set.mem_iUnion, Set.mem_singleton_iff] at hz
  obtain ⟨_, -, rfl⟩ := hz
  simp [hst]

/-- Until a derivation repeats, the ideal and the fresh-derivation games take the same steps. -/
theorem agreeUntilBad_idealRepeatImpl_freshRepeatImpl :
    QueryImpl.AgreeUntilBad (idealRepeatImpl pub X R) (freshRepeatImpl pub X R)
      fun st => st.2 = true := by
  refine QueryImpl.AgreeUntilBad.of_run_eq_or_bad fun t ⟨st, f⟩ hf => ?_
  simp only [Bool.not_eq_true] at hf
  subst hf
  rcases t with (n | t) | x
  · left; rfl
  · left; rfl
  · rcases hx : st.2 x with _ | v
    · left
      simp only [idealRepeatImpl, freshRepeatImpl, QueryImpl.extendState_apply]
      rw [idealImpl_run_derive_none hx]
      simp [freshImpl, repeatQuery, hx]
    · right
      have hr : repeatQuery st (.inr x : (pub.withDerivations X R).Domain) = true := by
        simp [repeatQuery, hx]
      constructor <;> intro z hz <;>
        simp only [idealRepeatImpl, freshRepeatImpl, QueryImpl.extendState_apply, support_bind,
          support_pure, Set.mem_iUnion, Set.mem_singleton_iff, hr, Bool.or_true] at hz <;>
        obtain ⟨_, -, rfl⟩ := hz <;> rfl

/-- **Fresh derivations, up to a repeat**: an event of the ideal game is at most the same event
of the fresh-derivation game plus the probability that some derivation repeats in the ideal
game. -/
theorem prEvent_idealImpl_le_freshImpl_add {α : Type}
    (oa : OracleComp (pub.withDerivations X R) α) (st : SplitCache pub X R)
    (P : α × SplitCache pub X R → Prop) :
    Pr{let z ← (simulateQ (idealImpl pub X R) oa).run st}[P z] ≤
      Pr{let z ← (simulateQ (freshImpl pub X R) oa).run st}[P z] +
        Pr{let z ← (simulateQ (idealRepeatImpl pub X R) oa).run (st, false)}[z.2.2 = true] := by
  have h := agreeUntilBad_idealRepeatImpl_freshRepeatImpl.prEvent_simulateQ_run_le_add_bad_left
    idealRepeatImpl_preservesInv oa (st, false) fun z => P (z.1, z.2.1)
  rw [← OracleComp.extendState_run_proj_eq (idealImpl pub X R)
      (fun t st _ _ f => f || repeatQuery st t) oa st false,
    ← OracleComp.extendState_run_proj_eq (freshImpl pub X R)
      (fun t st _ _ f => f || repeatQuery st t) oa st false, prEvent_map, prEvent_map]
  exact h

variable (pub X) in
/-- The state of the fresh-derivation game that its runs read: the public cache and the set of
derived inputs. -/
abbrev DomainState : Type := pub.QueryCache × Set X

variable (pub X R) in
/-- **Fresh derivations, recording only their inputs**: the fresh-derivation game keeps the
public cache and the set of derived inputs, never a derived answer. -/
noncomputable def domainImpl :
    QueryImpl (pub.withDerivations X R) (StateT (DomainState pub X) ProbComp) where
  toFun
  | .inl (.inl n) => StateT.mk fun st => (fun u => (u, st)) <$> (unifSpec.query n : ProbComp _)
  | .inl (.inr t) => StateT.mk fun st =>
      (fun z => (z.1, (z.2, st.2))) <$> (pub.randomOracle t).run st.1
  | .inr x => StateT.mk fun st => (fun u => (u, (st.1, insert x st.2))) <$> ($ᵗ R)

/-- The public cache and the derived inputs of a split state. -/
def domainOf (st : SplitCache pub X R) : DomainState pub X := (st.1, {x | (st.2 x).isSome})

omit [DecidableEq ι] [∀ t, SampleableType (pub.Range t)] [SampleableType R] in
/-- Recording a derivation adds its input to the derived inputs. -/
theorem domainOf_cacheQuery (st : SplitCache pub X R) (x : X) (u : R) :
    domainOf (st.1, st.2.cacheQuery x u) = ((st.1, insert x (domainOf st).2) : DomainState pub X) := by
  simp only [domainOf, Prod.mk.injEq, true_and]
  ext y
  by_cases h : y = x
  · subst h; simp
  · simp [h]

/-- **The fresh-derivation game never reads its derived answers**: forgetting them turns it into
`domainImpl`. -/
theorem map_run_simulateQ_freshImpl {α : Type} (oa : OracleComp (pub.withDerivations X R) α)
    (st : SplitCache pub X R) :
    Prod.map id domainOf <$> (simulateQ (freshImpl pub X R) oa).run st =
      (simulateQ (domainImpl pub X R) oa).run (domainOf st) := by
  refine map_run_simulateQ_eq_of_query_map_eq _ _ domainOf (fun t st => ?_) oa st
  rcases t with (n | t) | x
  · simp [freshImpl, domainImpl]
  · simp [freshImpl, domainImpl, domainOf]
  · simp only [freshImpl, domainImpl, StateT.run_mk, Functor.map_map]
    congr 1
    funext u
    have := domainOf_cacheQuery st x u
    simp only [Prod.map_apply, id_eq]
    rw [this]
    rfl

omit [DecidableEq X] in
/-- A lifted sampling computation leaves the fresh-derivation game's state. -/
theorem run_simulateQ_domainImpl_liftM {α : Type} (oa : ProbComp α) (st : DomainState pub X) :
    (simulateQ (domainImpl pub X R) (liftM oa : OracleComp (pub.withDerivations X R) α)).run st =
      (fun a => (a, st)) <$> oa := by
  rw [QueryImpl.simulateQ_liftM_eq_of_query _
    (⟨fun n => liftM (unifSpec.query n)⟩ : QueryImpl unifSpec (StateT (DomainState pub X) ProbComp))
    fun n => by
      simp only [domainImpl]
      rfl]
  induction oa using OracleComp.inductionOn generalizing st with
  | pure x => simp
  | query_bind n oa ih =>
    simp [ih]

variable (pub X) in
/-- `domainImpl` with each derived answer at `x` passed through `Φ x`. -/
noncomputable def domainMapImpl (Φ : X → R → R) :
    QueryImpl (pub.withDerivations X R) (StateT (DomainState pub X) ProbComp) where
  toFun
  | .inl t => domainImpl pub X R (.inl t)
  | .inr x => StateT.mk fun st => (fun u => (Φ x u, (st.1, insert x st.2))) <$> ($ᵗ R)

omit [DecidableEq X] in
/-- **Derived answers passed through uniform-preserving maps keep the game's law.** -/
theorem run_simulateQ_domainMapImpl_evalDistEq (Φ : X → R → R)
    (hΦ : ∀ x, Φ x <$> ($ᵗ R) =ᵈ ($ᵗ R)) {α : Type} (oa : OracleComp (pub.withDerivations X R) α)
    (st : DomainState pub X) :
    (simulateQ (domainMapImpl pub X Φ) oa).run st =ᵈ (simulateQ (domainImpl pub X R) oa).run st := by
  refine evalDistEq_simulateQ_run _ _ (fun t s => ?_) oa st
  rcases t with t | x
  · exact .rfl
  · simp only [domainMapImpl, domainImpl, StateT.run_mk]
    have := (hΦ x).map (fun u => (u, (s.1, insert x s.2)))
    simpa [Functor.map_map] using this

end Assay.RandomOracle
