/-
  Assay - machine-checked cryptographic reference specifications
  Copyright (C) 2026  swva-technologies
  MIT License; see LICENSE.
-/

module

public import VCVio.OracleComp.QueryTracking.RandomOracle.HiddenSeed
import VCVio.OracleComp.Constructions.SampleableType.Measure
import VCVio.OracleComp.EvalDist.Measure

/-!
# Derivations against an independent table, up to an overlap

VCVio's hidden-seed lemma (`SecretEncoding.prEvent_realImpl_le_or`) compares the real game, in
which a derivation `x` is read from the public random oracle at its encoding `E.enc s x`, with
the ideal game, in which derivations are answered by an independent table. Its bad event is a
public query at any encoded point. When every public point is the encoding of some input (an
encoding that is a bijection, such as a mask by the secret), that event is any public query.

This file proves the finer comparison: the two games differ only once some input is both drawn
as a derivation and asked at its encoding as a public query. The real game is coupled on the
split state of the ideal game (`overlapRealImpl`), whose rebuilt cache reads a drawn derivation at
its encoding and the public cache everywhere else (`overlapMerge`).

## Main definitions

* `Assay.RandomOracle.overlapMerge` — the real cache rebuilt from a split state.
* `Assay.RandomOracle.overlapRealImpl` — the real game on the split state, with an overlap flag.
* `Assay.RandomOracle.overlapIdealImpl` — the ideal game with the same flag.

## Main statements

* `Assay.RandomOracle.prEvent_realImpl_le_or_overlap` — an event of the real game is at most the
  event, read on the rebuilt cache, or an input drawn as a derivation whose encoding is in the
  final public cache, in the ideal game.
-/

@[expose] public section

namespace Assay.RandomOracle

open OracleComp OracleSpec SecretEncoding

variable {ι : Type} {pub : OracleSpec ι} {S X R : Type}
  (E : SecretEncoding pub S X R)

/-- **The real cache rebuilt from a split state**: the encoding `E.enc s x` of a drawn derivation
reads the table at `x`; every other point reads the public cache. -/
noncomputable def overlapMerge (s : S) (st : SplitCache pub X R) : pub.QueryCache :=
  .ofFn fun t => ((E.merge s st) t).or (st.1 t)

/-- The rebuilt cache at an encoding reads the table at its input, then the public cache. -/
theorem overlapMerge_apply_enc (s : S) (st : SplitCache pub X R) (x : X) :
    overlapMerge E s st (E.enc s x) = ((st.2 x).map (cast (E.range_eq s x).symm)).or
      (st.1 (E.enc s x)) := by
  simp only [overlapMerge, QueryCache.ofFn_apply, merge_apply_enc]

/-- The rebuilt cache at a point that encodes nothing reads the public cache. -/
theorem overlapMerge_apply_of_not_exists (s : S) (st : SplitCache pub X R) {t : ι}
    (ht : ¬∃ x, E.enc s x = t) : overlapMerge E s st t = st.1 t := by
  simp only [overlapMerge, QueryCache.ofFn_apply, E.merge_apply_of_not_exists s st ht,
    Option.or_self]

/-- The rebuilt cache at a point whose input was not drawn reads the public cache. -/
theorem overlapMerge_apply_of_not_drawn (s : S) (st : SplitCache pub X R) {t : ι}
    (ht : ¬∃ x, E.enc s x = t ∧ (st.2 x).isSome) : overlapMerge E s st t = st.1 t := by
  by_cases h : ∃ x, E.enc s x = t
  · obtain ⟨x, rfl⟩ := h
    have hx : st.2 x = none := by
      cases hT : st.2 x with
      | none => rfl
      | some v => exact absurd ⟨x, rfl, by simp [hT]⟩ ht
    rw [overlapMerge_apply_enc, hx]
    rfl
  · exact overlapMerge_apply_of_not_exists E s st h

/-- Merging two empty caches gives the empty cache. -/
@[simp] theorem overlapMerge_empty (s : S) :
    overlapMerge E s ((∅, ∅) : SplitCache pub X R) = ∅ := by
  refine QueryCache.ext fun t => ?_
  simp [overlapMerge]

variable [DecidableEq ι]

/-- Filling the public cache at a point whose input was not drawn fills the rebuilt cache. -/
theorem overlapMerge_cacheQuery_public (s : S) (st : SplitCache pub X R) {t : ι}
    (ht : ¬∃ x, E.enc s x = t ∧ (st.2 x).isSome) (u : pub.Range t) :
    overlapMerge E s (st.1.cacheQuery t u, st.2) = (overlapMerge E s st).cacheQuery t u := by
  refine QueryCache.ext fun t' => ?_
  by_cases h : t' = t
  · subst h
    rw [QueryCache.cacheQuery_self, overlapMerge_apply_of_not_drawn E s _ (by simpa using ht),
      QueryCache.cacheQuery_self]
  · rw [QueryCache.cacheQuery_of_ne _ _ h]
    by_cases ht' : ∃ y, E.enc s y = t'
    · obtain ⟨y, rfl⟩ := ht'
      rw [overlapMerge_apply_enc, overlapMerge_apply_enc]
      simp only [QueryCache.cacheQuery_of_ne _ _ h]
    · rw [overlapMerge_apply_of_not_exists E s _ ht', overlapMerge_apply_of_not_exists E s _ ht']
      exact QueryCache.cacheQuery_of_ne _ _ h

variable [DecidableEq X]

/-- Filling the table at `x` fills the rebuilt cache at `E.enc s x`. -/
theorem overlapMerge_cacheQuery_table (s : S) (st : SplitCache pub X R) (x : X)
    (u : pub.Range (E.enc s x)) :
    overlapMerge E s (st.1, st.2.cacheQuery x (cast (E.range_eq s x) u)) =
      (overlapMerge E s st).cacheQuery (E.enc s x) u := by
  refine QueryCache.ext fun t => ?_
  simp only [overlapMerge, QueryCache.ofFn_apply, E.merge_cacheQuery_table]
  by_cases h : t = E.enc s x
  · subst h
    simp only [QueryCache.cacheQuery_self, Option.some_or]
  · rw [QueryCache.cacheQuery_of_ne _ _ h, QueryCache.cacheQuery_of_ne _ _ h,
      QueryCache.ofFn_apply]

/-! ## The overlap flag -/

open Classical in
/-- Whether a query, made from the split state `st`, asks an input both as a derivation and at
its encoding: a public query at the encoding of a drawn derivation, or a new derivation whose
encoding is in the public cache. -/
noncomputable def overlapQuery (s : S) (st : SplitCache pub X R) :
    (pub.withDerivations X R).Domain → Bool
  | .inl (.inr t) => decide (∃ x, E.enc s x = t ∧ (st.2 x).isSome)
  | .inr x => (st.2 x).isNone && (st.1 (E.enc s x)).isSome
  | _ => false

variable [∀ t, SampleableType (pub.Range t)]

open Classical in
/-- **The real game on the split state**: a public query at the encoding of a drawn derivation
reads the table and raises the flag; any other public query reads the public cache; a new
derivation reads the public cache at its encoding (raising the flag) or draws, and is stored in
the table. -/
noncomputable def overlapRealImpl (s : S) :
    QueryImpl (pub.withDerivations X R) (StateT (SplitCache pub X R × Bool) ProbComp) where
  toFun
  | .inl (.inl n) => StateT.mk fun st => (fun u => (u, st)) <$> (unifSpec.query n : ProbComp _)
  | .inl (.inr t) => StateT.mk fun st =>
      if h : ∃ x, E.enc s x = t ∧ (st.1.2 x).isSome then
        pure (cast (E.range_eq_of_enc_eq h.choose_spec.1).symm
          ((st.1.2 h.choose).get h.choose_spec.2), (st.1, true))
      else (fun z => (z.1, ((z.2, st.1.2), st.2))) <$> (pub.randomOracle t).run st.1.1
  | .inr x => StateT.mk fun st =>
      match st.1.2 x with
      | some v => pure (v, st)
      | none =>
        match st.1.1 (E.enc s x) with
        | some u => pure (cast (E.range_eq s x) u,
            ((st.1.1, st.1.2.cacheQuery x (cast (E.range_eq s x) u)), true))
        | none => do
            let u ← $ᵗ pub.Range (E.enc s x)
            pure (cast (E.range_eq s x) u,
              ((st.1.1, st.1.2.cacheQuery x (cast (E.range_eq s x) u)), st.2))

/-- A public query of the split real game at the encoding of a drawn derivation reads it. -/
theorem overlapRealImpl_run_of_drawn (s : S) {x : X} {t : ι} (hx : E.enc s x = t) {v : R}
    (st : SplitCache pub X R × Bool) (hv : st.1.2 x = some v) :
    (overlapRealImpl E s (.inl (.inr t))).run st =
      pure (cast (E.range_eq_of_enc_eq hx).symm v, (st.1, true)) := by
  have h : ∃ y, E.enc s y = t ∧ (st.1.2 y).isSome := ⟨x, hx, by simp [hv]⟩
  simp only [overlapRealImpl, StateT.run_mk, h, ↓reduceDIte]
  obtain rfl := E.injective s (h.choose_spec.1.trans hx.symm)
  simp [hv]

/-- A public query of the split real game at a point whose input was not drawn reads the public
cache. -/
theorem overlapRealImpl_run_of_not_drawn (s : S) {t : ι} (st : SplitCache pub X R × Bool)
    (ht : ¬∃ x, E.enc s x = t ∧ (st.1.2 x).isSome) :
    (overlapRealImpl E s (.inl (.inr t))).run st =
      (fun z => (z.1, ((z.2, st.1.2), st.2))) <$> (pub.randomOracle t).run st.1.1 := by
  simp only [overlapRealImpl, StateT.run_mk, ht, ↓reduceDIte]

/-- **Forgetting the flag and rebuilding the cache turns the split real game into the real
one.** -/
theorem map_run_simulateQ_overlapRealImpl (s : S) {α : Type}
    (oa : OracleComp (pub.withDerivations X R) α) (st : SplitCache pub X R × Bool) :
    Prod.map id (overlapMerge E s ∘ Prod.fst) <$> (simulateQ (overlapRealImpl E s) oa).run st =
      (simulateQ (E.realImpl s) oa).run (overlapMerge E s st.1) := by
  refine map_run_simulateQ_eq_of_query_map_eq _ _ _ (fun t st => ?_) oa st
  rcases t with (n | t) | x
  · simp only [overlapRealImpl, StateT.run_mk, realImpl_run_unif, Functor.map_map,
      Prod.map_apply, id_eq, Function.comp_apply]
    rfl
  · by_cases ht : ∃ x, E.enc s x = t ∧ (st.1.2 x).isSome
    · obtain ⟨x, rfl, hx⟩ := ht
      obtain ⟨v, hv⟩ := Option.isSome_iff_exists.1 hx
      rw [overlapRealImpl_run_of_drawn E s rfl st hv, realImpl_run_pub, randomOracle.run_eq,
        Function.comp_apply, overlapMerge_apply_enc, hv]
      simp
    · rw [overlapRealImpl_run_of_not_drawn E s st ht, realImpl_run_pub, randomOracle.run_eq,
        randomOracle.run_eq, Function.comp_apply, overlapMerge_apply_of_not_drawn E s _ ht]
      cases hc : st.1.1 t with
      | some v => simp
      | none =>
        simp only [map_bind, map_pure, Prod.map_apply, id_eq, Function.comp_apply]
        refine bind_congr fun u => ?_
        rw [← overlapMerge_cacheQuery_public E s _ ht]
  · rw [realImpl_run_derive, randomOracle.run_eq, Function.comp_apply, overlapMerge_apply_enc]
    simp only [overlapRealImpl, StateT.run_mk]
    cases hT : st.1.2 x with
    | some v => simp [cast_cast]
    | none =>
      cases hC : st.1.1 (E.enc s x) with
      | some u =>
        simp only [Option.map_none, Option.none_or, map_pure, Prod.map_apply, id_eq,
          Function.comp_apply]
        rw [overlapMerge_cacheQuery_table]
        have hm : overlapMerge E s st.1 (E.enc s x) = some u := by
          rw [overlapMerge_apply_enc, hT, hC]
          rfl
        congr 2
        refine QueryCache.ext fun t => ?_
        by_cases h : t = E.enc s x
        · subst h
          rw [QueryCache.cacheQuery_self, hm]
        · rw [QueryCache.cacheQuery_of_ne _ _ h]
      | none =>
        simp only [Option.map_none, Option.none_or, map_bind, map_pure, Prod.map_apply, id_eq]
        refine bind_congr fun u => ?_
        simp only [Function.comp_apply]
        rw [overlapMerge_cacheQuery_table]

variable [SampleableType R]

/-- **The ideal game with the overlap flag**, raised by a query that asks an input both as a
derivation and at its encoding (`overlapQuery`). -/
noncomputable def overlapIdealImpl (s : S) :
    QueryImpl (pub.withDerivations X R) (StateT (SplitCache pub X R × Bool) ProbComp) :=
  (idealImpl pub X R).extendState fun t st _ _ f => f || overlapQuery E s st t

/-- Forgetting the flag turns the flagged ideal game into the ideal one. -/
theorem map_run_simulateQ_overlapIdealImpl (s : S) {α : Type}
    (oa : OracleComp (pub.withDerivations X R) α) (st : SplitCache pub X R) (f : Bool) :
    Prod.map id Prod.fst <$> (simulateQ (overlapIdealImpl E s) oa).run (st, f) =
      (simulateQ (idealImpl pub X R) oa).run st :=
  extendState_run_proj_eq _ _ oa st f

/-- Once raised, the overlap flag stays raised. -/
theorem overlapIdealImpl_preservesInv (s : S) :
    QueryImpl.PreservesInv (overlapIdealImpl E s) fun st => st.2 = true := by
  intro t st hst z hz
  simp only [overlapIdealImpl, QueryImpl.extendState_apply, support_bind, support_pure,
    Set.mem_iUnion, Set.mem_singleton_iff] at hz
  obtain ⟨_, -, rfl⟩ := hz
  simp [hst]

/-- Off the flag, the split real game and the flagged ideal game take identically distributed
steps: they differ only in the samplers of new derivations, both uniform on `R`, and on the
queries that raise the flag in both. -/
theorem agreeUntilBad_overlapRealImpl_overlapIdealImpl (s : S) :
    QueryImpl.AgreeUntilBad (overlapRealImpl E s) (overlapIdealImpl E s)
      fun st => st.2 = true := by
  rintro t ⟨⟨c, T⟩, f⟩ hf Q
  simp only [Bool.not_eq_true] at hf
  subst hf
  rcases t with (n | t) | x
  · have h : (overlapRealImpl E s (.inl (.inl n))).run ((c, T), false) =
        (overlapIdealImpl E s (.inl (.inl n))).run ((c, T), false) := by
      simp [overlapRealImpl, overlapIdealImpl, idealImpl, overlapQuery]
    rw [h]
  · by_cases ht : ∃ x, E.enc s x = t ∧ (T x).isSome
    · obtain ⟨x, rfl, hx⟩ := ht
      obtain ⟨v, hv⟩ := Option.isSome_iff_exists.1 hx
      refine (prEvent_eq_zero_of_forall_mem_support _ _ fun z hz hz' => hz'.2 ?_).trans
        (prEvent_eq_zero_of_forall_mem_support _ _ fun z hz hz' => hz'.2 ?_).symm
      · rw [overlapRealImpl_run_of_drawn E s rfl ((c, T), false) hv] at hz
        simp only [support_pure, Set.mem_singleton_iff] at hz
        rw [hz]
      · simp only [overlapIdealImpl, QueryImpl.extendState_apply, support_bind, support_pure,
          Set.mem_iUnion, Set.mem_singleton_iff] at hz
        obtain ⟨_, -, rfl⟩ := hz
        simp only [overlapQuery, Bool.false_or, decide_eq_true_eq]
        exact ⟨x, rfl, hx⟩
    · have h : (overlapRealImpl E s (.inl (.inr t))).run ((c, T), false) =
          (overlapIdealImpl E s (.inl (.inr t))).run ((c, T), false) := by
        rw [overlapRealImpl_run_of_not_drawn E s _ ht]
        simp [overlapIdealImpl, idealImpl, overlapQuery, ht]
      rw [h]
  · cases hT : T x with
    | some v =>
      have h : (overlapRealImpl E s (.inr x)).run ((c, T), false) =
          (overlapIdealImpl E s (.inr x)).run ((c, T), false) := by
        simp [overlapRealImpl, overlapIdealImpl, idealImpl, hT, overlapQuery]
      rw [h]
    | none =>
      cases hC : c (E.enc s x) with
      | some u =>
        refine (prEvent_eq_zero_of_forall_mem_support _ _ fun z hz hz' => hz'.2 ?_).trans
          (prEvent_eq_zero_of_forall_mem_support _ _ fun z hz hz' => hz'.2 ?_).symm
        · simp only [overlapRealImpl, StateT.run_mk, hT, hC, support_pure,
            Set.mem_singleton_iff] at hz
          rw [hz]
        · simp only [overlapIdealImpl, QueryImpl.extendState_apply, support_bind, support_pure,
            Set.mem_iUnion, Set.mem_singleton_iff] at hz
          obtain ⟨_, -, rfl⟩ := hz
          simp [overlapQuery, hT, hC]
      | none =>
        have h₁ : (overlapRealImpl E s (.inr x)).run ((c, T), false) =
            (fun u => (u, ((c, T.cacheQuery x u), false))) <$>
              (cast (E.range_eq s x) <$> ($ᵗ pub.Range (E.enc s x))) := by
          simp [overlapRealImpl, hT, hC]
        have h₂ : (overlapIdealImpl E s (.inr x)).run ((c, T), false) =
            (fun u => (u, ((c, T.cacheQuery x u), false))) <$> ($ᵗ R) := by
          simp [overlapIdealImpl, idealImpl, hT, hC, overlapQuery]
        rw [h₁, h₂, prEvent_map (cast (E.range_eq s x) <$> ($ᵗ pub.Range (E.enc s x))),
          prEvent_map ($ᵗ R), SampleableType.prEvent_map_cast_uniformSample]

/-- From empty states, a raised overlap flag leaves some input drawn as a derivation whose encoding
is in the public cache. -/
theorem overlap_of_flag_of_mem_support (s : S) {α : Type}
    (oa : OracleComp (pub.withDerivations X R) α) {z : α × SplitCache pub X R × Bool}
    (hz : z ∈ support ((simulateQ (overlapIdealImpl E s) oa).run ((∅, ∅), false)))
    (hf : z.2.2 = true) : ∃ x, (z.2.1.2 x).isSome ∧ (z.2.1.1 (E.enc s x)).isSome := by
  refine simulateQ_run_preservesInv (overlapIdealImpl E s)
    (fun st => st.2 = true → ∃ x, (st.1.2 x).isSome ∧ (st.1.1 (E.enc s x)).isSome) ?_ oa _ ?_
    z hz hf
  · rintro t ⟨st, f⟩ hinv w hw
    rw [overlapIdealImpl, QueryImpl.extendState_apply, mem_support_bind_iff] at hw
    obtain ⟨v, hv, hw⟩ := hw
    rw [support_pure, Set.mem_singleton_iff] at hw
    subst hw
    dsimp only
    intro hflag
    have h1 := isSome_fst_apply_iff_of_mem_support_idealImpl hv
    have h2 := isSome_snd_apply_iff_of_mem_support_idealImpl hv
    rcases Bool.or_eq_true_iff.1 hflag with hf | hq
    · obtain ⟨x, hx1, hx2⟩ := hinv hf
      exact ⟨x, (h2 x).2 (Or.inl hx1), (h1 _).2 (Or.inl hx2)⟩
    · rcases t with (n | t) | x
      · simp [overlapQuery] at hq
      · simp only [overlapQuery, decide_eq_true_eq] at hq
        obtain ⟨x, rfl, hx⟩ := hq
        exact ⟨x, (h2 x).2 (Or.inl hx), (h1 _).2 (Or.inr rfl)⟩
      · simp only [overlapQuery, Bool.and_eq_true] at hq
        exact ⟨x, (h2 x).2 (Or.inr rfl), (h1 _).2 (Or.inl hq.2)⟩
  · intro h
    simp at h

/-- **Real game against the ideal game, up to an overlap**, for a fixed secret: an event of the
real game is at most the event, read on the rebuilt cache, or an input drawn as a derivation whose
encoding is in the final public cache, in the ideal game. -/
theorem prEvent_realImpl_le_or_overlap (s : S) {α : Type}
    (oa : OracleComp (pub.withDerivations X R) α) (P : α × pub.QueryCache → Prop) :
    Pr{let z ← (simulateQ (E.realImpl s) oa).run ∅}[P z] ≤
      Pr{let z ← (simulateQ (idealImpl pub X R) oa).run (∅, ∅)}[
        P (z.1, overlapMerge E s z.2) ∨
          ∃ x, (z.2.2 x).isSome ∧ (z.2.1 (E.enc s x)).isSome] := by
  -- Strategy: the split real game (`map_run_simulateQ_overlapRealImpl`) agrees with the flagged
  -- ideal game until the flag (`agreeUntilBad_overlapRealImpl_overlapIdealImpl`).
  have h := map_run_simulateQ_overlapRealImpl E s oa ((∅, ∅), false)
  rw [overlapMerge_empty] at h
  rw [← h, prEvent_map]
  refine ((agreeUntilBad_overlapRealImpl_overlapIdealImpl E s).symm.dominatedUntilBad
    |>.prEvent_simulateQ_run_le_map_or_bad (QueryImpl.PreservesInv.trivial _)
      (overlapIdealImpl_preservesInv E s) oa ((∅, ∅), false) trivial
      fun z => P (z.1, overlapMerge E s z.2.1)).trans ?_
  rw [← map_run_simulateQ_overlapIdealImpl E s oa (∅, ∅) false, prEvent_map]
  refine prEvent_mono_of_support _ _ _ fun z hz hP => hP.imp id fun hf => ?_
  exact overlap_of_flag_of_mem_support E s oa hz hf

end Assay.RandomOracle
