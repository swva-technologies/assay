/-
  Assay - machine-checked cryptographic reference specifications
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/hatter6822/Orbcrypt/blob/main/LICENSE
-/

module
public import Assay.RandomOracle.SignerHop
public import VCVio.OracleComp.SimSemantics.StateT.StateProjection
public import VCVio.OracleComp.SimSemantics.StateT.UntilBad

/-!
# Programming signers and the overlay reduction

A signing simulator that programs the random oracle is an oracle computation with a third kind of
query, `program t u`, which writes `u` at `t`. In the chosen-message game it runs against the
random oracle's cache, and a programmed answer overwrites the cache (`progSigner`). A forger
without signing queries runs the same adversary and the same simulator against its own random
oracle, keeping the programmed answers in an overlay (`overlayForger`): it answers a hash query
from the overlay if it can and forwards it otherwise. The overlay over the forger's random oracle
is the game's cache, query by query, so the adversary's view is the same. The forger's verdict
differs from the game's only when the judge asks a programmed input.

The game's oracles are `hs₁ + hs₂`, with programming on `hs₁`; the forger keeps `hs₂` private,
as a lazily sampled table of its own, and its random oracle is `hs₁`.

## Main definitions

* `Assay.RandomOracle.progSpec` — the programming queries.
* `Assay.RandomOracle.progSigner` — a programming simulator, run against the game's cache.
* `Assay.RandomOracle.overlayCache` — a cache read through an overlay.
* `Assay.RandomOracle.overlayForger` — the forger with an overlay.
* `Assay.RandomOracle.touchImpl` — a judge against the overlay, recording the inputs it asks.

## Main statements

* `Assay.RandomOracle.map_run_overlayForger` — the forger's run, read through its overlay, is
  the chosen-message game's.
* `Assay.RandomOracle.signerGame_progSigner_le` — the game with the programming signer is won at
  most as often as the forger's run with the judge, plus the judge asking a programmed input.
-/

@[expose] public section

open OracleComp OracleSpec

namespace Assay.RandomOracle

variable {ι₁ ι₂ : Type} {hs₁ : OracleSpec ι₁} {hs₂ : OracleSpec ι₂} {M S : Type}

variable (hs₁) in
/-- **The programming queries**: `program ⟨t, u⟩` writes `u` at `t` and answers nothing. -/
def progSpec : OracleSpec ((t : ι₁) × hs₁.Range t) := fun _ => Unit

variable (hs₁ hs₂) in
/-- The oracles of a programming simulator: uniform sampling, the hash functions, and
programming the first ones. -/
abbrev SimSpec := (unifSpec + (hs₁ + hs₂)) + progSpec hs₁

section Programming

variable [DecidableEq ι₁] [DecidableEq ι₂] [∀ t, SampleableType (hs₁.Range t)]
  [∀ t, SampleableType (hs₂.Range t)]

/-- A programming query overwrites the cache. -/
def progWrite : QueryImpl (progSpec hs₁) (StateT (hs₁ + hs₂).QueryCache ProbComp) :=
  ⟨fun q => modify fun c => c.cacheQuery (.inl q.1) q.2⟩

/-- **A programming simulator against the cache**: the random oracle, and programming that
overwrites the cache. -/
def progImpl : QueryImpl (SimSpec hs₁ hs₂) (StateT (hs₁ + hs₂).QueryCache ProbComp) :=
  QueryImpl.add (OracleSpec.romImpl (hs₁ + hs₂)) progWrite

/-- **The programming signer**: the simulator run against the game's cache. -/
def progSigner (sim : M → OracleComp (SimSpec hs₁ hs₂) S) (msg : M)
    (c : (hs₁ + hs₂).QueryCache) : ProbComp (S × (hs₁ + hs₂).QueryCache) :=
  (simulateQ progImpl (sim msg)).run c

end Programming

/-! ## The overlay -/

section OverlayCache

/-- **A cache read through an overlay**: the overlay's answer if it has one, else the cache's. -/
def overlayCache (O R : hs₁.QueryCache) : hs₁.QueryCache :=
  QueryCache.ofFn fun t => (O t).or (R t)

@[simp] theorem overlayCache_apply (O R : hs₁.QueryCache) (t : ι₁) :
    overlayCache O R t = (O t).or (R t) := rfl

@[simp] theorem overlayCache_empty_left (R : hs₁.QueryCache) : overlayCache ∅ R = R :=
  QueryCache.ext fun t => by simp

variable [DecidableEq ι₁]

/-- Writing to the overlay writes to the cache read through it. -/
theorem overlayCache_cacheQuery_left (O R : hs₁.QueryCache) (t : ι₁) (u : hs₁.Range t) :
    overlayCache (O.cacheQuery t u) R = (overlayCache O R).cacheQuery t u := by
  refine QueryCache.ext fun t' => ?_
  by_cases h : t' = t
  · subst h
    simp [QueryCache.cacheQuery_self]
  · simp [QueryCache.cacheQuery_of_ne _ _ h]

/-- Writing below the overlay, where it has no answer, writes to the cache read through it. -/
theorem overlayCache_cacheQuery_right (O R : hs₁.QueryCache) {t : ι₁} (hO : O t = none)
    (u : hs₁.Range t) :
    overlayCache O (R.cacheQuery t u) = (overlayCache O R).cacheQuery t u := by
  refine QueryCache.ext fun t' => ?_
  by_cases h : t' = t
  · subst h
    simp [QueryCache.cacheQuery_self, hO]
  · simp [QueryCache.cacheQuery_of_ne _ _ h]

end OverlayCache

/-! ## The game's cache from the forger's -/

section GameCache

variable (hs₁ hs₂) in
/-- The forger's private state: the overlay of programmed answers on `hs₁`, and its own table of
`hs₂`. -/
abbrev OverlayState : Type := hs₁.QueryCache × hs₂.QueryCache

/-- The game's cache from the forger's tables and its random oracle's cache `R`: `hs₁` read
through the overlay, `hs₂` from the forger's table. -/
def gameCache (s : OverlayState hs₁ hs₂) (R : hs₁.QueryCache) : (hs₁ + hs₂).QueryCache :=
  QueryCache.addEquiv hs₁ hs₂ (overlayCache s.1 R, s.2)

@[simp] theorem gameCache_inl (s : OverlayState hs₁ hs₂) (R : hs₁.QueryCache) (t : ι₁) :
    gameCache s R (.inl t) = (s.1 t).or (R t) := rfl

@[simp] theorem gameCache_inr (s : OverlayState hs₁ hs₂) (R : hs₁.QueryCache) (x : ι₂) :
    gameCache s R (.inr x) = s.2 x := rfl

variable [DecidableEq ι₁] [DecidableEq ι₂]

/-- Writing below the overlay writes to the game's cache. -/
theorem gameCache_cacheQuery_right (s : OverlayState hs₁ hs₂) (R : hs₁.QueryCache) {t : ι₁}
    (hO : s.1 t = none) (u : hs₁.Range t) :
    gameCache s (R.cacheQuery t u) = (gameCache s R).cacheQuery (.inl t) u := by
  rw [gameCache, overlayCache_cacheQuery_right _ _ hO, QueryCache.addEquiv_cacheQuery_inl]
  rfl

/-- Writing to the overlay writes to the game's cache. -/
theorem gameCache_cacheQuery_overlay (s : OverlayState hs₁ hs₂) (R : hs₁.QueryCache) (t : ι₁)
    (u : hs₁.Range t) :
    gameCache (s.1.cacheQuery t u, s.2) R = (gameCache s R).cacheQuery (.inl t) u := by
  rw [gameCache, overlayCache_cacheQuery_left, QueryCache.addEquiv_cacheQuery_inl]
  rfl

/-- Writing to the forger's own table writes to the game's cache. -/
theorem gameCache_cacheQuery_table (s : OverlayState hs₁ hs₂) (R : hs₁.QueryCache) (x : ι₂)
    (u : hs₂.Range x) :
    gameCache (s.1, s.2.cacheQuery x u) R = (gameCache s R).cacheQuery (.inr x) u := by
  rw [gameCache, gameCache, QueryCache.addEquiv_cacheQuery_inr]

end GameCache

/-! ## The forger with an overlay -/

section Forger

variable [DecidableEq ι₁] [DecidableEq ι₂] [∀ t, SampleableType (hs₁.Range t)]
  [∀ t, SampleableType (hs₂.Range t)]

/-- **The forger's hash oracles**: uniform sampling forwarded; `hs₁` from the overlay, else
forwarded to the forger's random oracle; `hs₂` from its own table, sampled lazily. -/
def overlayHash : QueryImpl (unifSpec + (hs₁ + hs₂))
    (StateT (OverlayState hs₁ hs₂) (OracleComp (unifSpec + hs₁))) where
  toFun
    | .inl n => liftM ((unifSpec + hs₁).query (.inl n))
    | .inr (.inl t) => StateT.mk fun s => match s.1 t with
      | some u => pure (u, s)
      | none => (fun u => (u, s)) <$> liftM ((unifSpec + hs₁).query (.inr t))
    | .inr (.inr x) => StateT.mk fun s => match s.2 x with
      | some u => pure (u, s)
      | none => (fun u => (u, (s.1, s.2.cacheQuery x u))) <$>
          (liftM ($ᵗ hs₂.Range x : ProbComp _) : OracleComp (unifSpec + hs₁) _)

/-- Programming writes to the overlay. -/
def overlayProg : QueryImpl (progSpec hs₁)
    (StateT (OverlayState hs₁ hs₂) (OracleComp (unifSpec + hs₁))) :=
  ⟨fun q => modify fun s => (s.1.cacheQuery q.1 q.2, s.2)⟩

/-- The simulator run by the forger. -/
def overlaySim : QueryImpl (SimSpec hs₁ hs₂)
    (StateT (OverlayState hs₁ hs₂) (OracleComp (unifSpec + hs₁))) :=
  QueryImpl.add overlayHash overlayProg

/-- **The forger's answers to the adversary**: hash queries as `overlayHash`, signing queries by
the simulator run with the overlay, logged. -/
def overlayCma (sim : M → OracleComp (SimSpec hs₁ hs₂) S) :
    QueryImpl ((unifSpec + (hs₁ + hs₂)) + (M →ₒ S))
      (StateT (OverlayState hs₁ hs₂ × QueryLog (M →ₒ S)) (OracleComp (unifSpec + hs₁))) :=
  QueryImpl.add
    ⟨fun t => StateT.mk fun s => (fun z => (z.1, (z.2, s.2))) <$> (overlayHash t).run s.1⟩
    ⟨fun msg => StateT.mk fun s => (fun z => (z.1, (z.2, s.2 ++ [⟨msg, z.1⟩]))) <$>
      (simulateQ overlaySim (sim msg)).run s.1⟩

/-- **The forger with an overlay**: the adversary run with `overlayCma` from empty tables. It
returns the adversary's output, its tables and the log of signing queries. -/
def overlayForger {α : Type} (sim : M → OracleComp (SimSpec hs₁ hs₂) S)
    (main : OracleComp ((unifSpec + (hs₁ + hs₂)) + (M →ₒ S)) α) :
    OracleComp (unifSpec + hs₁) (α × (OverlayState hs₁ hs₂ × QueryLog (M →ₒ S))) :=
  (simulateQ (overlayCma sim) main).run ((∅, ∅), [])

/-- **One query of the simulator, run by the forger against its random oracle, is the same query
against the game's cache.** -/
theorem map_run_overlaySim_query (t : (SimSpec hs₁ hs₂).Domain) (s : OverlayState hs₁ hs₂)
    (R : hs₁.QueryCache) :
    (fun y => (y.1.1, gameCache y.1.2 y.2)) <$>
        (simulateQ hs₁.romImpl ((overlaySim t).run s)).run R =
      (progImpl t).run (gameCache s R) := by
  rcases t with (n | t | x) | q
  · have h₁ : ((unifFwdImpl hs₁) n).run R =
        (fun u => (u, R)) <$> (unifSpec.query n : ProbComp (Fin (n + 1))) :=
      roSim.run_apply_inl (ro := hs₁.randomOracle) n R
    have h₂ : ((unifFwdImpl (hs₁ + hs₂)) n).run (gameCache s R) =
        (fun u => (u, gameCache s R)) <$> (unifSpec.query n : ProbComp (Fin (n + 1))) :=
      roSim.run_apply_inl (ro := (hs₁ + hs₂).randomOracle) n _
    simp [overlaySim, overlayHash, progImpl, QueryImpl.add, h₁, h₂, Functor.map_map]
  · simp only [overlaySim, overlayHash, progImpl, QueryImpl.add]
    rcases hO : s.1 t with _ | u
    · rcases hR : R t with _ | v
      · simp [hO, hR, gameCache_cacheQuery_right s R hO]
      · simp [hO, hR]
    · simp [hO]
  · simp only [overlaySim, overlayHash, progImpl, QueryImpl.add]
    rcases hH : s.2 x with _ | u
    · simp [hH, simulateQ_romImpl_liftM_run, ← gameCache_cacheQuery_table]
    · simp [hH]
  · show (fun y => (y.1.1, gameCache y.1.2 y.2)) <$>
        (simulateQ hs₁.romImpl (pure ((), (s.1.cacheQuery q.1 q.2, s.2)))).run R =
      pure ((), (gameCache s R).cacheQuery (.inl q.1) q.2)
    simp [gameCache_cacheQuery_overlay]

/-- **The simulator, run by the forger against its random oracle, is the programming signer**:
the forger's tables and random oracle's cache, read as the game's cache, are the game's. -/
theorem map_run_overlaySim {β : Type} (oa : OracleComp (SimSpec hs₁ hs₂) β)
    (s : OverlayState hs₁ hs₂) (R : hs₁.QueryCache) :
    (fun y => (y.1.1, gameCache y.1.2 y.2)) <$>
        (simulateQ hs₁.romImpl ((simulateQ overlaySim oa).run s)).run R =
      (simulateQ progImpl oa).run (gameCache s R) := by
  -- Flatten the two state layers and project query by query (`map_run_overlaySim_query`).
  rw [simulateQ_mapStateTBase_run_eq_map_flattenStateT, Functor.map_map]
  have h := map_run_simulateQ_eq_of_query_map_eq
    ((hs₁.romImpl.mapStateTBase overlaySim).flattenStateT) progImpl
    (fun p => gameCache p.1 p.2) (fun t p => by
      obtain ⟨s, R⟩ := p
      rw [QueryImpl.flattenStateT_mapStateTBase_apply_run, Functor.map_map]
      exact map_run_overlaySim_query t s R) oa (s, R)
  exact h

/-- **The forger's run, read through its overlay, is the chosen-message game's run** with the
programming signer, from the matching state. -/
theorem map_run_overlayCma {α : Type} (sim : M → OracleComp (SimSpec hs₁ hs₂) S)
    (main : OracleComp ((unifSpec + (hs₁ + hs₂)) + (M →ₒ S)) α) (s : OverlayState hs₁ hs₂)
    (log : QueryLog (M →ₒ S)) (R : hs₁.QueryCache) :
    (fun y => (y.1.1, (gameCache y.1.2.1 y.2, y.1.2.2))) <$>
        (simulateQ hs₁.romImpl ((simulateQ (overlayCma sim) main).run (s, log))).run R =
      (simulateQ (cmaImpl (hs := hs₁ + hs₂) (progSigner sim)) main).run (gameCache s R, log) := by
  -- Flatten, and project query by query: hash queries by `map_run_overlaySim_query`, signing
  -- queries by `map_run_overlaySim`.
  rw [simulateQ_mapStateTBase_run_eq_map_flattenStateT, Functor.map_map]
  have h := map_run_simulateQ_eq_of_query_map_eq
    ((hs₁.romImpl.mapStateTBase (overlayCma sim)).flattenStateT)
    (cmaImpl (hs := hs₁ + hs₂) (progSigner sim))
    (fun p => (gameCache p.1.1 p.2, p.1.2)) (fun t p => by
      obtain ⟨⟨s, log⟩, R⟩ := p
      rw [QueryImpl.flattenStateT_mapStateTBase_apply_run]
      rcases t with t | msg
      · have hq := map_run_overlaySim_query (.inl t) s R
        simp only [overlaySim, progImpl, QueryImpl.add] at hq
        simp only [overlayCma, cmaImpl, cmaOracleImpl, QueryImpl.add, QueryImpl.add_apply_inl,
          StateT.run_mk, ← hq, Functor.map_map, simulateQ_map, StateT.run_map]
        rfl
      · have hq := map_run_overlaySim (sim msg) s R
        simp only [overlayCma, cmaImpl, cmaSignImpl, progSigner, QueryImpl.add,
          QueryImpl.add_apply_inr, StateT.run_mk, ← hq, Functor.map_map, simulateQ_map,
          StateT.run_map]
        rfl) main ((s, log), R)
  exact h

end Forger

/-! ## The judge against the overlay -/

section Judge

variable [DecidableEq ι₁] [∀ t, SampleableType (hs₁.Range t)]

/-- **A judge against an overlay `O`, recording the inputs it asks.** Its state `T` holds the
answers it has given: an input it asked before gets the same answer, else the overlay's if it has
one, else the random oracle's. -/
def touchImpl (O : hs₁.QueryCache) :
    QueryImpl (unifSpec + hs₁) (StateT hs₁.QueryCache (OracleComp (unifSpec + hs₁))) where
  toFun
    | .inl n => liftM ((unifSpec + hs₁).query (.inl n))
    | .inr t => StateT.mk fun T => match T t with
      | some v => pure (v, T)
      | none => match O t with
        | some u => pure (u, T.cacheQuery t u)
        | none => (fun v => (v, T.cacheQuery t v)) <$> liftM ((unifSpec + hs₁).query (.inr t))

/-- The judge against an overlay, with the random oracle's cache as a second state. -/
def touchFlat (O : hs₁.QueryCache) :
    QueryImpl (unifSpec + hs₁) (StateT (hs₁.QueryCache × hs₁.QueryCache) ProbComp) :=
  (hs₁.romImpl.mapStateTBase (touchImpl O)).flattenStateT

/-- One query of the judge, while its record agrees with the cache read through the overlay,
is the random oracle's query on that cache. -/
theorem map_run_touchFlat_query (O : hs₁.QueryCache) (t : (unifSpec + hs₁).Domain)
    (T R : hs₁.QueryCache) (hT : T ≤ overlayCache O R) :
    Prod.map id (fun p => overlayCache O p.2) <$> ((touchFlat O t).run (T, R)) =
      (hs₁.romImpl t).run (overlayCache O R) := by
  rcases t with n | t
  · have h₁ : ((unifFwdImpl hs₁) n).run R =
        (fun u => (u, R)) <$> (unifSpec.query n : ProbComp (Fin (n + 1))) :=
      roSim.run_apply_inl (ro := hs₁.randomOracle) n R
    have h₂ : ((unifFwdImpl hs₁) n).run (overlayCache O R) =
        (fun u => (u, overlayCache O R)) <$> (unifSpec.query n : ProbComp (Fin (n + 1))) :=
      roSim.run_apply_inl (ro := hs₁.randomOracle) n _
    simp [touchFlat, touchImpl, h₁, h₂, Functor.map_map]
  · simp only [touchFlat, QueryImpl.flattenStateT_mapStateTBase_apply_run, touchImpl]
    rcases hTt : T t with _ | v
    · rcases hO : O t with _ | u
      · rcases hR : R t with _ | v
        · simp [hTt, hO, hR, overlayCache_cacheQuery_right O R hO]
        · simp [hTt, hO, hR]
      · simp [hTt, hO]
    · have h := hT hTt
      rw [overlayCache_apply] at h
      simp [hTt, h]

omit [∀ t, SampleableType (hs₁.Range t)] in
/-- Writing the same answer to two caches keeps them ordered. -/
theorem cacheQuery_le_cacheQuery {T C : hs₁.QueryCache} (h : T ≤ C) (t : ι₁) (v : hs₁.Range t) :
    T.cacheQuery t v ≤ C.cacheQuery t v := by
  intro t' w hw
  by_cases ht : t' = t
  · subst ht
    simpa [QueryCache.cacheQuery_self] using hw
  · rw [QueryCache.cacheQuery_of_ne _ _ ht] at hw ⊢
    exact h hw

omit [∀ t, SampleableType (hs₁.Range t)] in
/-- Writing a cache's own answer below it keeps it above. -/
theorem cacheQuery_le_of_eq_some {T C : hs₁.QueryCache} (h : T ≤ C) {t : ι₁} {v : hs₁.Range t}
    (hC : C t = some v) : T.cacheQuery t v ≤ C := by
  intro t' w hw
  by_cases ht : t' = t
  · subst ht
    simp only [QueryCache.cacheQuery_self, Option.some.injEq] at hw
    subst hw
    exact hC
  · rw [QueryCache.cacheQuery_of_ne _ _ ht] at hw
    exact h hw

/-- The judge's record stays below the cache read through the overlay. -/
theorem le_of_mem_support_touchFlat (O : hs₁.QueryCache) (t : (unifSpec + hs₁).Domain)
    (T R : hs₁.QueryCache) (hT : T ≤ overlayCache O R) {y}
    (hy : y ∈ support ((touchFlat O t).run (T, R))) : y.2.1 ≤ overlayCache O y.2.2 := by
  rcases t with n | t
  · have h₁ : ((unifFwdImpl hs₁) n).run R =
        (fun u => (u, R)) <$> (unifSpec.query n : ProbComp (Fin (n + 1))) :=
      roSim.run_apply_inl (ro := hs₁.randomOracle) n R
    simp only [touchFlat, QueryImpl.flattenStateT_mapStateTBase_apply_run, touchImpl] at hy
    simp [h₁] at hy
    obtain ⟨_, rfl⟩ := hy
    exact hT
  · simp only [touchFlat, QueryImpl.flattenStateT_mapStateTBase_apply_run, touchImpl] at hy
    rcases hTt : T t with _ | v
    · rcases hO : O t with _ | u
      · rcases hR : R t with _ | v
        · simp [hTt, hO, hR] at hy
          obtain ⟨w, rfl⟩ := hy
          rw [overlayCache_cacheQuery_right O R hO]
          exact cacheQuery_le_cacheQuery hT t w
        · simp [hTt, hO, hR] at hy
          subst hy
          exact cacheQuery_le_of_eq_some hT (by simp [hO, hR])
      · simp [hTt, hO] at hy
        subst hy
        exact cacheQuery_le_of_eq_some hT (by simp [hO])
    · simp [hTt] at hy
      subst hy
      exact hT

/-- **The judge against an overlay is the judge on the cache read through it.** -/
theorem run'_touchFlat (O R : hs₁.QueryCache) {β : Type} (oa : OracleComp (unifSpec + hs₁) β) :
    (simulateQ (touchFlat O) oa).run' (∅, R) = (simulateQ hs₁.romImpl oa).run' (overlayCache O R) :=
  run'_simulateQ_eq_of_query_map_eq_inv' (touchFlat O) hs₁.romImpl
    (fun p => p.1 ≤ overlayCache O p.2) (fun p => overlayCache O p.2)
    (fun t p hp y hy => le_of_mem_support_touchFlat O t p.1 p.2 hp hy)
    (fun t p hp => map_run_touchFlat_query O t p.1 p.2 hp) oa (∅, R) (fun _ _ h => by simp at h)

/-- The judge has asked an input of the overlay. -/
def TouchedOverlay (O : hs₁.QueryCache) (p : hs₁.QueryCache × hs₁.QueryCache) : Prop :=
  ∃ t, p.1 t ≠ none ∧ O t ≠ none

/-- **The judge against an overlay agrees with the judge against the random oracle alone until it
asks an input of the overlay.** -/
theorem agreeUntilBad_touchFlat (O : hs₁.QueryCache) :
    QueryImpl.AgreeUntilBad (touchFlat O) (touchFlat ∅) (TouchedOverlay O) := by
  refine QueryImpl.AgreeUntilBad.of_run_eq_or_bad fun t p hp => ?_
  obtain ⟨T, R⟩ := p
  rcases t with n | t
  · exact .inl (by simp [touchFlat, touchImpl])
  · rcases hTt : T t with _ | v
    · rcases hO : O t with _ | u
      · exact .inl (by simp [touchFlat, touchImpl, hTt, hO])
      · refine .inr ⟨fun y hy => ⟨t, ?_, by simp [hO]⟩, fun y hy => ⟨t, ?_, by simp [hO]⟩⟩
        · simp [touchFlat, touchImpl, hTt, hO] at hy
          subst hy
          simp [QueryCache.cacheQuery_self]
        · simp [touchFlat, touchImpl, hTt] at hy
          obtain ⟨w, _, -, rfl⟩ := hy
          simp [QueryCache.cacheQuery_self]
    · exact .inl (by simp [touchFlat, touchImpl, hTt])

/-- The judge's record only grows. -/
theorem le_record_of_mem_support_touchFlat (O : hs₁.QueryCache) (t : (unifSpec + hs₁).Domain)
    (T R : hs₁.QueryCache) {y} (hy : y ∈ support ((touchFlat O t).run (T, R))) : T ≤ y.2.1 := by
  rcases t with n | t
  · simp [touchFlat, touchImpl] at hy
    obtain ⟨_, _, -, rfl⟩ := hy
    exact le_rfl
  · simp only [touchFlat, QueryImpl.flattenStateT_mapStateTBase_apply_run, touchImpl] at hy
    rcases hTt : T t with _ | v
    · rcases hO : O t with _ | u
      · simp [hTt, hO] at hy
        obtain ⟨w, _, -, rfl⟩ := hy
        exact QueryCache.le_cacheQuery T hTt
      · simp [hTt, hO] at hy
        subst hy
        exact QueryCache.le_cacheQuery T hTt
    · simp [hTt] at hy
      subst hy
      exact le_rfl

/-- Once the judge has asked an input of the overlay, it stays so. -/
theorem preservesInv_touchedOverlay (O : hs₁.QueryCache) :
    QueryImpl.PreservesInv (touchFlat O) (TouchedOverlay O) := by
  rintro t ⟨T, R⟩ ⟨t', hT, hO⟩ y hy
  exact ⟨t', fun h => hT (Option.eq_none_iff_forall_ne_some.2 fun v hv =>
    Option.some_ne_none v (by rw [← le_record_of_mem_support_touchFlat O t T R hy hv]; exact h)),
    hO⟩

/-- **The judge on the cache read through an overlay** accepts at most as often as on the cache
below it, plus accepting after asking an input of the overlay. -/
theorem prEvent_run'_overlayCache_le (O R : hs₁.QueryCache) (oa : OracleComp (unifSpec + hs₁) Bool) :
    Pr{let b ← (simulateQ hs₁.romImpl oa).run' (overlayCache O R)}[b = true] ≤
      Pr{let b ← (simulateQ hs₁.romImpl oa).run' R}[b = true] +
        Pr{let z ← (simulateQ (touchFlat O) oa).run (∅, R)}[z.1 = true ∧ TouchedOverlay O z.2] := by
  -- Split on the bad event; the run without it is the run against the empty overlay.
  rw [← run'_touchFlat, StateT.run'_eq, prEvent_map,
    prEvent_eq_prEvent_and_add_prEvent_and_not _ _ fun z => TouchedOverlay O z.2, add_comm]
  refine add_le_add ?_ le_rfl
  have h := (agreeUntilBad_touchFlat O).prEvent_simulateQ_run_and_not_bad_le
    (preservesInv_touchedOverlay O) oa (∅, R) fun z => z.1 = true
  refine h.trans_eq ?_
  rw [← overlayCache_empty_left R, ← run'_touchFlat ∅ R, StateT.run'_eq, prEvent_map,
    overlayCache_empty_left]

end Judge

end Assay.RandomOracle

namespace Assay.RandomOracle

/-! ## The bound -/

section Bound

variable {ι₁ ι₂ : Type} {hs₁ : OracleSpec ι₁} {hs₂ : OracleSpec ι₂} {M S : Type}
  [DecidableEq ι₁] [DecidableEq ι₂] [∀ t, SampleableType (hs₁.Range t)]
  [∀ t, SampleableType (hs₂.Range t)]

variable (hs₂) in
/-- Queries to uniform sampling and `hs₁` as queries of the game. -/
def liftLeft : QueryImpl (unifSpec + hs₁) (OracleComp (unifSpec + (hs₁ + hs₂))) where
  toFun
    | .inl n => liftM ((unifSpec + (hs₁ + hs₂)).query (.inl n))
    | .inr t => liftM ((unifSpec + (hs₁ + hs₂)).query (.inr (.inl t)))

omit [∀ t, SampleableType (hs₁.Range t)] [∀ t, SampleableType (hs₂.Range t)] in
/-- Writing at an `hs₁` input writes to the `hs₁` part. -/
theorem fst_cacheQuery_inl (c : (hs₁ + hs₂).QueryCache) (t : ι₁) (u : hs₁.Range t) :
    (c.cacheQuery (.inl t) u).fst = c.fst.cacheQuery t u := by
  refine QueryCache.ext fun t' => ?_
  by_cases h : t' = t
  · subst h
    simp [QueryCache.cacheQuery_self]
  · rw [QueryCache.fst_apply, QueryCache.cacheQuery_of_ne _ _ (by simpa using h),
      QueryCache.cacheQuery_of_ne _ _ h, QueryCache.fst_apply]

/-- A judge asking `hs₁` only, run in the game, runs on the `hs₁` part of the cache. -/
theorem run'_liftLeft {β : Type} (oa : OracleComp (unifSpec + hs₁) β)
    (c : (hs₁ + hs₂).QueryCache) :
    (simulateQ (hs₁ + hs₂).romImpl (simulateQ (liftLeft hs₂) oa)).run' c =
      (simulateQ hs₁.romImpl oa).run' c.fst := by
  rw [← QueryImpl.simulateQ_compose, StateT.run'_eq, StateT.run'_eq,
    ← map_run_simulateQ_eq_of_query_map_eq _ hs₁.romImpl QueryCache.fst ?_ oa c, Functor.map_map]
  · rfl
  intro t c
  rcases t with n | t
  · have h₁ : ((unifFwdImpl hs₁) n).run c.fst =
        (fun u => (u, c.fst)) <$> (unifSpec.query n : ProbComp (Fin (n + 1))) :=
      roSim.run_apply_inl (ro := hs₁.randomOracle) n _
    have h₂ : ((unifFwdImpl (hs₁ + hs₂)) n).run c =
        (fun u => (u, c)) <$> (unifSpec.query n : ProbComp (Fin (n + 1))) :=
      roSim.run_apply_inl (ro := (hs₁ + hs₂).randomOracle) n _
    simp [liftLeft, h₁, h₂, Functor.map_map]
  · rcases hc : c (.inl t) with _ | u
    · simp [liftLeft, hc, fst_cacheQuery_inl]
    · simp [liftLeft, hc]

/-- **The forger's run with the judge against its overlay**: its output, the judge's verdict and
record, the forger's tables and its log of signing queries. -/
def overlayJudged {α : Type} (sim : M → OracleComp (SimSpec hs₁ hs₂) S)
    (main : OracleComp ((unifSpec + (hs₁ + hs₂)) + (M →ₒ S)) α)
    (judge : α → QueryLog (M →ₒ S) → OracleComp (unifSpec + hs₁) Bool) :
    OracleComp (unifSpec + hs₁)
      ((Bool × hs₁.QueryCache) × (OverlayState hs₁ hs₂ × QueryLog (M →ₒ S))) := do
  let w ← overlayForger sim main
  let r ← (simulateQ (touchImpl w.2.1.1) (judge w.1 w.2.2)).run ∅
  return (r, w.2)

/-- The forger's run with the judge against its overlay, judge's part: a flattened run. -/
theorem run_overlayJudged {α : Type} (sim : M → OracleComp (SimSpec hs₁ hs₂) S)
    (main : OracleComp ((unifSpec + (hs₁ + hs₂)) + (M →ₒ S)) α)
    (judge : α → QueryLog (M →ₒ S) → OracleComp (unifSpec + hs₁) Bool) :
    (simulateQ hs₁.romImpl (overlayJudged sim main judge)).run ∅ =
      (simulateQ hs₁.romImpl (overlayForger sim main)).run ∅ >>= fun y =>
        (fun z => (((z.1, z.2.1), y.1.2), z.2.2)) <$>
          (simulateQ (touchFlat y.1.2.1.1) (judge y.1.1 y.1.2.2)).run (∅, y.2) := by
  rw [overlayJudged, simulateQ_bind, StateT.run_bind]
  refine bind_congr fun y => ?_
  rw [simulateQ_bind, StateT.run_bind, simulateQ_mapStateTBase_run_eq_map_flattenStateT,
    bind_map_left, map_eq_bind_pure_comp]
  rfl

/-- **The chosen-message game with a programming signer, bounded by a forger with an overlay.**
The game with the signer `progSigner (sim pk)` and a judge asking `hs₁` only is won at most as
often as the forger `overlayForger` followed by the judge, against the random oracle `hs₁`, plus
the probability that the judge, against the forger's overlay, accepts after asking a programmed
input. -/
theorem signerGame_progSigner_le {PK SK α : Type} (keygen : ProbComp (PK × SK))
    (sim : PK → M → OracleComp (SimSpec hs₁ hs₂) S)
    (main : PK → OracleComp ((unifSpec + (hs₁ + hs₂)) + (M →ₒ S)) α)
    (judge : PK → α → QueryLog (M →ₒ S) → OracleComp (unifSpec + hs₁) Bool) :
    Pr{let b ← signerGame (hs := hs₁ + hs₂) keygen (fun pk _ => progSigner (sim pk)) main
        (fun pk a log => simulateQ (liftLeft hs₂) (judge pk a log))}[b = true] ≤
      Pr{let b ← keygen >>= fun x => (simulateQ hs₁.romImpl (do
          let w ← overlayForger (sim x.1) (main x.1)
          judge x.1 w.1 w.2.2)).run' ∅}[b = true] +
      Pr{let z ← keygen >>= fun x =>
          (simulateQ hs₁.romImpl (overlayJudged (sim x.1) (main x.1) (judge x.1))).run ∅}[
            z.1.1.1 = true ∧ ∃ t, z.1.1.2 t ≠ none ∧ z.1.2.1.1 t ≠ none] := by
  -- Key by key: the game's run is the forger's read through its overlay
  -- (`map_run_overlayCma`), and the judge on the cache read through the overlay is bounded by
  -- `prEvent_run'_overlayCache_le`.
  unfold signerGame
  refine prEvent_bind_le_add_of_forall_le keygen _ _ _ _ _ _ fun x => ?_
  obtain ⟨pk, sk⟩ := x
  have h0 : gameCache ((∅, ∅) : OverlayState hs₁ hs₂) ∅ = ∅ := QueryCache.ext fun t => by
    rcases t with t | t <;> simp
  have hrun := map_run_overlayCma (sim pk) (main pk) (∅, ∅) [] ∅
  rw [h0] at hrun
  have hfst : ∀ (s : OverlayState hs₁ hs₂) R, (gameCache s R).fst = overlayCache s.1 R :=
    fun s R => QueryCache.ext fun t => rfl
  dsimp only
  rw [← hrun, bind_map_left, run_overlayJudged, simulateQ_bind, StateT.run'_eq, StateT.run_bind]
  simp only [map_bind]
  rw [show (simulateQ (overlayCma (sim pk)) (main pk)).run ((∅, ∅), []) =
    overlayForger (sim pk) (main pk) from rfl]
  have key := prEvent_bind_le_add_of_forall_le
    ((simulateQ hs₁.romImpl (overlayForger (sim pk) (main pk))).run ∅)
    (fun a => (simulateQ (hs₁ + hs₂).romImpl (simulateQ (liftLeft hs₂)
      (judge pk a.1.1 a.1.2.2))).run' (gameCache a.1.2.1 a.2))
    (fun a => (fun x => x.1) <$> (simulateQ hs₁.romImpl (judge pk a.1.1 a.1.2.2)).run a.2)
    (fun a => (fun z => (((z.1, z.2.1), a.1.2), z.2.2)) <$>
      (simulateQ (touchFlat a.1.2.1.1) (judge pk a.1.1 a.1.2.2)).run (∅, a.2))
    (fun b => b = true) (fun b => b = true)
    (fun z : ((Bool × hs₁.QueryCache) × (OverlayState hs₁ hs₂ × QueryLog (M →ₒ S))) ×
        hs₁.QueryCache => z.1.1.1 = true ∧ ∃ t, z.1.1.2 t ≠ none ∧ z.1.2.1.1 t ≠ none)
    fun y => by
      simp only [run'_liftLeft, hfst]
      refine (prEvent_run'_overlayCache_le y.1.2.1.1 y.2 (judge pk y.1.1 y.1.2.2)).trans_eq ?_
      rw [StateT.run'_eq]
      congr 1
      rw [prEvent_map]
      rfl
  convert key using 2 <;> simp only [map_bind]

end Bound

end Assay.RandomOracle

/-! ## Invariants of the forger's run -/

namespace Assay.RandomOracle

section Flat

variable {ι₁ ι₂ : Type} {hs₁ : OracleSpec ι₁} {hs₂ : OracleSpec ι₂} {M S : Type}
  [DecidableEq ι₁] [DecidableEq ι₂] [∀ t, SampleableType (hs₁.Range t)]
  [∀ t, SampleableType (hs₂.Range t)]

/-- The simulator run by the forger, with the forger's random-oracle cache as a second state. -/
def overlaySimFlat :
    QueryImpl (SimSpec hs₁ hs₂) (StateT (OverlayState hs₁ hs₂ × hs₁.QueryCache) ProbComp) :=
  (hs₁.romImpl.mapStateTBase overlaySim).flattenStateT

/-- The simulator's run by the forger, against its random oracle, is the flattened run. -/
theorem run_overlaySim_eq_flat {β : Type} (oa : OracleComp (SimSpec hs₁ hs₂) β)
    (s : OverlayState hs₁ hs₂) (R : hs₁.QueryCache) :
    (simulateQ hs₁.romImpl ((simulateQ overlaySim oa).run s)).run R =
      (fun z => ((z.1, z.2.1), z.2.2)) <$> (simulateQ overlaySimFlat oa).run (s, R) :=
  simulateQ_mapStateTBase_run_eq_map_flattenStateT _ _ _ _ _

omit [DecidableEq ι₂] [∀ t, SampleableType (hs₂.Range t)] in
/-- The random oracle's cache only grows. -/
theorem le_of_mem_support_romImpl {β : Type} (oa : OracleComp (unifSpec + hs₁) β)
    (R : hs₁.QueryCache) {z : β × hs₁.QueryCache}
    (hz : z ∈ support ((simulateQ hs₁.romImpl oa).run R)) : R ≤ z.2 := by
  refine simulateQ_run_preservesInv hs₁.romImpl (fun R' => R ≤ R') ?_ oa R le_rfl z hz
  rintro (n | t) R' hR' y hy
  · have h₁ : ((unifFwdImpl hs₁) n).run R' =
        (fun u => (u, R')) <$> (unifSpec.query n : ProbComp (Fin (n + 1))) :=
      roSim.run_apply_inl (ro := hs₁.randomOracle) n R'
    simp only [OracleSpec.romImpl, QueryImpl.add_apply_inl, h₁, support_map,
      Set.mem_image] at hy
    obtain ⟨_, -, rfl⟩ := hy
    exact hR'
  · simp only [OracleSpec.romImpl, QueryImpl.add_apply_inr, randomOracle.run_eq] at hy
    rcases hc : R' t with _ | v
    · simp only [hc, support_bind, support_pure, Set.mem_iUnion, Set.mem_singleton_iff] at hy
      obtain ⟨u, -, rfl⟩ := hy
      exact hR'.trans (QueryCache.le_cacheQuery R' hc)
    · simp only [hc, support_pure, Set.mem_singleton_iff] at hy
      subst hy
      exact hR'

/-- **A uniform draw of the simulator** leaves the forger's state alone. -/
theorem mem_support_overlaySimFlat_unif (n : ℕ) (p : OverlayState hs₁ hs₂ × hs₁.QueryCache)
    {z} (hz : z ∈ support ((overlaySimFlat (.inl (.inl n))).run p)) : z.2 = p := by
  have h₁ : ((unifFwdImpl hs₁) n).run p.2 =
      (fun u => (u, p.2)) <$> (unifSpec.query n : ProbComp (Fin (n + 1))) :=
    roSim.run_apply_inl (ro := hs₁.randomOracle) n _
  rw [overlaySimFlat, QueryImpl.flattenStateT_mapStateTBase_apply_run] at hz
  simp only [overlaySim, QueryImpl.add, overlayHash] at hz
  simp [OracleSpec.romImpl, h₁] at hz
  obtain ⟨_, rfl⟩ := hz
  rfl

/-- **A query of the simulator to `hs₁`** leaves the forger's tables alone, only adds to its
random oracle's cache, and its answer is cached in the cache read through the overlay. -/
theorem mem_support_overlaySimFlat_hash (t : ι₁) (p : OverlayState hs₁ hs₂ × hs₁.QueryCache)
    {z} (hz : z ∈ support ((overlaySimFlat (.inl (.inr (.inl t)))).run p)) :
    z.2.1 = p.1 ∧ p.2 ≤ z.2.2 ∧ overlayCache p.1.1 z.2.2 t = some z.1 := by
  obtain ⟨⟨O, H⟩, R⟩ := p
  rw [overlaySimFlat, QueryImpl.flattenStateT_mapStateTBase_apply_run] at hz
  simp only [overlaySim, QueryImpl.add, overlayHash] at hz
  rcases hO : O t with _ | u
  · rcases hR : R t with _ | v
    · simp [hO, hR] at hz
      obtain ⟨w, -, rfl⟩ := hz
      exact ⟨rfl, QueryCache.le_cacheQuery R hR, by simp [hO]⟩
    · simp [hO, hR] at hz
      subst hz
      exact ⟨rfl, le_rfl, by simp [hO, hR]⟩
  · simp [hO] at hz
    subst hz
    exact ⟨rfl, le_rfl, by simp [hO]⟩

/-- **A query of the simulator to `hs₂`** leaves the overlay alone and only adds to the random
oracle's cache. -/
theorem mem_support_overlaySimFlat_table (x : ι₂) (p : OverlayState hs₁ hs₂ × hs₁.QueryCache)
    {z} (hz : z ∈ support ((overlaySimFlat (.inl (.inr (.inr x)))).run p)) :
    z.2.1.1 = p.1.1 ∧ p.2 ≤ z.2.2 := by
  obtain ⟨⟨O, H⟩, R⟩ := p
  rw [overlaySimFlat, QueryImpl.flattenStateT_mapStateTBase_apply_run] at hz
  simp only [overlaySim, QueryImpl.add, overlayHash, StateT.run_mk, support_map,
    Set.mem_image] at hz
  obtain ⟨w, hw, rfl⟩ := hz
  rcases hH : H x with _ | u
  · simp only [hH, simulateQ_map, StateT.run_map, support_map, Set.mem_image] at hw
    obtain ⟨v, hv, rfl⟩ := hw
    exact ⟨rfl, le_of_mem_support_romImpl (liftM ($ᵗ hs₂.Range x)) R hv⟩
  · simp [hH] at hw
    subst hw
    exact ⟨rfl, le_rfl⟩

/-- **A programming query of the simulator** writes to the overlay. -/
theorem mem_support_overlaySimFlat_prog (q : (t : ι₁) × hs₁.Range t)
    (p : OverlayState hs₁ hs₂ × hs₁.QueryCache)
    {z} (hz : z ∈ support ((overlaySimFlat (.inr q)).run p)) :
    z.2 = ((p.1.1.cacheQuery q.1 q.2, p.1.2), p.2) := by
  obtain ⟨⟨O, H⟩, R⟩ := p
  rw [overlaySimFlat, QueryImpl.flattenStateT_mapStateTBase_apply_run] at hz
  have hm : StateT.run (modify fun s : OverlayState hs₁ hs₂ => (s.1.cacheQuery q.1 q.2, s.2) :
      StateT (OverlayState hs₁ hs₂) (OracleComp (unifSpec + hs₁)) PUnit) (O, H) =
        pure (PUnit.unit, (O.cacheQuery q.1 q.2, H)) := rfl
  simp only [overlaySim, QueryImpl.add, overlayProg] at hz
  erw [hm, simulateQ_pure, StateT.run_pure] at hz
  simp at hz
  subst hz
  rfl

/-- **A hash query of the adversary or the simulator** leaves the overlay alone and only adds to
the random oracle's cache. -/
theorem mem_support_overlaySimFlat_inl (t : (unifSpec + (hs₁ + hs₂)).Domain)
    (p : OverlayState hs₁ hs₂ × hs₁.QueryCache)
    {z} (hz : z ∈ support ((overlaySimFlat (.inl t)).run p)) :
    z.2.1.1 = p.1.1 ∧ p.2 ≤ z.2.2 := by
  rcases t with n | t | x
  · rw [mem_support_overlaySimFlat_unif n p hz]
    exact ⟨rfl, le_rfl⟩
  · obtain ⟨h₁, h₂, -⟩ := mem_support_overlaySimFlat_hash t p hz
    exact ⟨by rw [h₁], h₂⟩
  · exact mem_support_overlaySimFlat_table x p hz

/-- **An invariant of the forger's run**, on its overlay, its log and its random oracle's cache:
one that holds at the start, survives growth of the cache, and survives each signing query of
the simulator run by the forger, holds at the end. -/
theorem inv_of_mem_support_overlayForger {α : Type} (sim : M → OracleComp (SimSpec hs₁ hs₂) S)
    (main : OracleComp ((unifSpec + (hs₁ + hs₂)) + (M →ₒ S)) α)
    (Inv : hs₁.QueryCache → QueryLog (M →ₒ S) → hs₁.QueryCache → Prop)
    (h0 : Inv ∅ [] ∅) (hmono : ∀ O log R R', Inv O log R → R ≤ R' → Inv O log R')
    (hsign : ∀ msg (s : OverlayState hs₁ hs₂) log R z, Inv s.1 log R →
      z ∈ support ((simulateQ overlaySimFlat (sim msg)).run (s, R)) →
      Inv z.2.1.1 (log ++ [⟨msg, z.1⟩]) z.2.2)
    {z} (hz : z ∈ support ((simulateQ hs₁.romImpl (overlayForger sim main)).run ∅)) :
    Inv z.1.2.1.1 z.1.2.2 z.2 := by
  -- Flatten the run and carry the invariant query by query.
  rw [overlayForger, simulateQ_mapStateTBase_run_eq_map_flattenStateT, support_map] at hz
  obtain ⟨w, hw, rfl⟩ := hz
  refine simulateQ_run_preservesInv _ (fun p => Inv p.1.1.1 p.1.2 p.2) ?_ main (((∅, ∅), []), ∅)
    h0 w hw
  rintro (t | msg) ⟨⟨s, log⟩, R⟩ hinv y hy
  · rw [QueryImpl.flattenStateT_mapStateTBase_apply_run] at hy
    simp only [overlayCma, QueryImpl.add, StateT.run_mk, simulateQ_map, StateT.run_map,
      Functor.map_map, support_map, Set.mem_image] at hy
    obtain ⟨v, hv, rfl⟩ := hy
    have hv' : (v.1.1, (v.1.2, v.2)) ∈ support ((overlaySimFlat (.inl t)).run (s, R)) := by
      rw [overlaySimFlat, QueryImpl.flattenStateT_mapStateTBase_apply_run]
      rw [support_map]
      exact ⟨v, hv, rfl⟩
    obtain ⟨hO, hR⟩ := mem_support_overlaySimFlat_inl t (s, R) hv'
    simp only at hO hR ⊢
    rw [hO]
    exact hmono _ _ _ _ hinv hR
  · rw [QueryImpl.flattenStateT_mapStateTBase_apply_run] at hy
    simp only [overlayCma, QueryImpl.add, StateT.run_mk, simulateQ_map, StateT.run_map,
      Functor.map_map, support_map, Set.mem_image] at hy
    obtain ⟨v, hv, rfl⟩ := hy
    rw [run_overlaySim_eq_flat, support_map] at hv
    obtain ⟨u, hu, rfl⟩ := hv
    exact hsign msg s log R u hinv hu

omit [DecidableEq ι₂] [∀ t, SampleableType (hs₂.Range t)] in
/-- **A uniform draw of the judge** leaves its state alone. -/
theorem mem_support_touchFlat_unif (O : hs₁.QueryCache) (n : ℕ)
    (p : hs₁.QueryCache × hs₁.QueryCache) {z} (hz : z ∈ support ((touchFlat O (.inl n)).run p)) :
    z.2 = p := by
  have h₁ : ((unifFwdImpl hs₁) n).run p.2 =
      (fun u => (u, p.2)) <$> (unifSpec.query n : ProbComp (Fin (n + 1))) :=
    roSim.run_apply_inl (ro := hs₁.randomOracle) n _
  rw [touchFlat, QueryImpl.flattenStateT_mapStateTBase_apply_run] at hz
  simp only [touchImpl] at hz
  simp [OracleSpec.romImpl, h₁] at hz
  obtain ⟨_, rfl⟩ := hz
  rfl

omit [DecidableEq ι₂] [∀ t, SampleableType (hs₂.Range t)] in
/-- **A hash query of the judge** is recorded with its answer, changes the record nowhere else,
and only adds to the random oracle's cache. -/
theorem mem_support_touchFlat_hash (O : hs₁.QueryCache) (t : ι₁)
    (p : hs₁.QueryCache × hs₁.QueryCache) {z} (hz : z ∈ support ((touchFlat O (.inr t)).run p)) :
    z.2.1 t = some z.1 ∧ p.1 ≤ z.2.1 ∧ (∀ t', t' ≠ t → z.2.1 t' = p.1 t') ∧ p.2 ≤ z.2.2 := by
  obtain ⟨T, R⟩ := p
  simp only [touchFlat, QueryImpl.flattenStateT_mapStateTBase_apply_run, touchImpl] at hz
  rcases hTt : T t with _ | v
  · rcases hO : O t with _ | u
    · rcases hR : R t with _ | v
      · simp [hTt, hO, hR] at hz
        obtain ⟨w, rfl⟩ := hz
        exact ⟨by simp, QueryCache.le_cacheQuery T hTt,
          fun t' ht' => QueryCache.cacheQuery_of_ne _ _ ht', QueryCache.le_cacheQuery R hR⟩
      · simp [hTt, hO, hR] at hz
        subst hz
        exact ⟨by simp, QueryCache.le_cacheQuery T hTt,
          fun t' ht' => QueryCache.cacheQuery_of_ne _ _ ht', le_rfl⟩
    · simp [hTt, hO] at hz
      subst hz
      exact ⟨by simp, QueryCache.le_cacheQuery T hTt,
        fun t' ht' => QueryCache.cacheQuery_of_ne _ _ ht', le_rfl⟩
  · simp [hTt] at hz
    subst hz
    exact ⟨hTt, le_rfl, fun _ _ => rfl, le_rfl⟩

end Flat

end Assay.RandomOracle

/-! ## Query counts of the forger -/

namespace Assay.RandomOracle

section Count

/-- **Query counts through a stateful handler, with two kinds of source queries**: if `oa` makes
at most `n₁` queries of the first kind and `n₂` of the second, and a handler step makes at most
`c₁` queries satisfying `q` for the first kind and `c₂` for the second (and none for a query of
neither kind), the simulation makes at most `n₁ c₁ + n₂ c₂`. -/
theorem isQueryBoundP_simulateQ_run_of_two {ι ι' σ α : Type} {spec : OracleSpec ι}
    {spec' : OracleSpec ι'} {impl : QueryImpl spec (StateT σ (OracleComp spec'))}
    {p₁ p₂ : ι → Bool} {q : ι' → Prop} [DecidablePred q] {c₁ c₂ : ℕ}
    (hstep : ∀ t s, IsQueryBoundP ((impl t).run s) q
      ((if p₁ t then c₁ else 0) + if p₂ t then c₂ else 0)) :
    ∀ (oa : OracleComp spec α) {n₁ n₂ : ℕ}, IsQueryBoundP oa (fun t => p₁ t = true) n₁ →
      IsQueryBoundP oa (fun t => p₂ t = true) n₂ →
      ∀ s, IsQueryBoundP ((simulateQ impl oa).run s) q (n₁ * c₁ + n₂ * c₂) := by
  intro oa
  induction oa using OracleComp.inductionOn with
  | pure x => intro _ _ _ _ _; simp
  | query_bind t k ih =>
    intro n₁ n₂ h₁ h₂ s
    rw [isQueryBoundP_query_bind_iff] at h₁ h₂
    rw [simulateQ_query_bind, StateT.run_bind]
    simp only [OracleQuery.input_query, OracleQuery.cont_query, monadLift_self, id_eq]
    refine (isQueryBoundP_bind (hstep t s) fun out _ => ih out.1 (h₁.2 out.1) (h₂.2 out.1)
      out.2).mono ?_
    rcases hp₁ : p₁ t <;> rcases hp₂ : p₂ t <;> simp only [hp₁, hp₂] at h₁ h₂ ⊢ <;>
      simp only [Bool.false_eq_true, not_false_eq_true, true_or, not_true_eq_false,
        false_or, ↓reduceIte, zero_add, add_zero] at h₁ h₂ ⊢
    · exact le_rfl
    · have := h₂.1
      rw [Nat.sub_mul]
      have : c₂ ≤ n₂ * c₂ := Nat.le_mul_of_pos_left c₂ this
      omega
    · have := h₁.1
      rw [Nat.sub_mul]
      have : c₁ ≤ n₁ * c₁ := Nat.le_mul_of_pos_left c₁ this
      omega
    · have h1 := Nat.le_mul_of_pos_left c₁ h₁.1
      have h2 := Nat.le_mul_of_pos_left c₂ h₂.1
      rw [Nat.sub_mul, Nat.sub_mul]
      omega

variable {ι₁ ι₂ : Type} {hs₁ : OracleSpec ι₁} {hs₂ : OracleSpec ι₂} {M S : Type}
  [DecidableEq ι₁] [DecidableEq ι₂] [∀ t, SampleableType (hs₁.Range t)]
  [∀ t, SampleableType (hs₂.Range t)]

/-- An `hs₁` query of the forger's random oracle satisfying `graph`. -/
def graphQuery (graph : ι₁ → Bool) : ℕ ⊕ ι₁ → Bool :=
  Sum.elim (fun _ => false) graph

/-- An `hs₁` query of the game satisfying `graph`. -/
def hashGraphQuery (graph : ι₁ → Bool) : ℕ ⊕ ι₁ ⊕ ι₂ → Bool
  | .inr (.inl t) => graph t
  | _ => false

/-- An `hs₁` query of the simulator satisfying `graph`. -/
def simGraphQuery {X : Type} (graph : ι₁ → Bool) : (ℕ ⊕ ι₁ ⊕ ι₂) ⊕ X → Bool :=
  Sum.elim (hashGraphQuery graph) fun _ => false

omit [DecidableEq ι₁] [∀ t, SampleableType (hs₁.Range t)] in
/-- A hash query of the forger forwards at most one query, and only a query of the same input. -/
theorem isQueryBoundP_overlayHash (graph : ι₁ → Bool) (t : (unifSpec + (hs₁ + hs₂)).Domain)
    (s : OverlayState hs₁ hs₂) :
    IsQueryBoundP ((overlayHash t).run s) (fun t => graphQuery graph t = true)
      (if hashGraphQuery graph t then 1 else 0) := by
  rcases t with n | t | x
  · simp [overlayHash, hashGraphQuery, graphQuery]
  · show IsQueryBoundP (StateT.run (overlayHash (.inr (.inl t))) s) _ (if graph t then 1 else 0)
    simp only [overlayHash, StateT.run_mk]
    rcases s.1 t with _ | u
    · simp only
      rw [map_eq_bind_pure_comp]
      refine (isQueryBoundP_bind (n := if graph t then 1 else 0) (m := 0)
        ((isQueryBoundP_query_iff _ _ _).2 fun h => ?_) fun _ _ => by simp).mono (by simp)
      simp only [graphQuery, Sum.elim_inr] at h
      simp [h]
    · simp
  · simp only [overlayHash, StateT.run_mk, hashGraphQuery]
    rcases s.2 x with _ | u
    · simp only
      exact (isQueryBoundP_map_iff _ _ _).2 ((isQueryBoundP_liftM_isRight _).of_imp
        fun t h => by rcases t <;> simp_all [graphQuery])
    · simp

omit [∀ t, SampleableType (hs₁.Range t)] in
/-- **The simulator run by the forger** forwards at most as many `graph` queries as it makes. -/
theorem isQueryBoundP_run_overlaySim (graph : ι₁ → Bool) {β : Type}
    (oa : OracleComp (SimSpec hs₁ hs₂) β) {c : ℕ}
    (h : IsQueryBoundP oa (fun t => simGraphQuery graph t = true) c) (s : OverlayState hs₁ hs₂) :
    IsQueryBoundP ((simulateQ overlaySim oa).run s) (fun t => graphQuery graph t = true) c := by
  have := isQueryBoundP_simulateQ_run_of_two (impl := overlaySim) (p₁ := simGraphQuery graph)
    (p₂ := fun _ => false) (q := fun t => graphQuery graph t = true) (c₁ := 1) (c₂ := 0)
    (fun t s => ?_) oa (n₂ := 0) h (by simp) s
  · simpa using this
  rcases t with t | q
  · have := isQueryBoundP_overlayHash graph t s
    simp only [overlaySim, QueryImpl.add, simGraphQuery, Sum.elim_inl, Bool.false_eq_true,
      ↓reduceIte, add_zero]
    exact this
  · have hm : StateT.run (modify fun s : OverlayState hs₁ hs₂ => (s.1.cacheQuery q.1 q.2, s.2) :
        StateT (OverlayState hs₁ hs₂) (OracleComp (unifSpec + hs₁)) PUnit) s =
          pure (PUnit.unit, (s.1.cacheQuery q.1 q.2, s.2)) := rfl
    simp only [overlaySim, QueryImpl.add, overlayProg, simGraphQuery, Sum.elim_inr,
      Bool.false_eq_true, ↓reduceIte, add_zero]
    erw [hm]
    trivial

omit [∀ t, SampleableType (hs₁.Range t)] in
/-- **The forger's `graph` queries**: at most one per hash query of the adversary and at most `c`
per signing query, if the simulator makes at most `c`. -/
theorem isQueryBoundP_overlayForger (graph : ι₁ → Bool) {α : Type}
    (sim : M → OracleComp (SimSpec hs₁ hs₂) S)
    (main : OracleComp ((unifSpec + (hs₁ + hs₂)) + (M →ₒ S)) α) {qH qS c : ℕ}
    (hH : IsQueryBoundP main (fun t => cmaHashQuery (hs₁ + hs₂) M S t = true) qH)
    (hS : IsQueryBoundP main (fun t => cmaSignQuery (hs₁ + hs₂) M S t = true) qS)
    (hsim : ∀ msg, IsQueryBoundP (sim msg) (fun t => simGraphQuery graph t = true) c) :
    IsQueryBoundP (overlayForger sim main) (fun t => graphQuery graph t = true) (qH + qS * c) := by
  have := isQueryBoundP_simulateQ_run_of_two (impl := overlayCma sim)
    (p₁ := cmaHashQuery (hs₁ + hs₂) M S) (p₂ := cmaSignQuery (hs₁ + hs₂) M S)
    (q := fun t => graphQuery graph t = true) (c₁ := 1) (c₂ := c) (fun t s => ?_) main hH hS
    ((∅, ∅), [])
  · simpa [overlayForger] using this
  rcases t with t | msg
  · simp only [overlayCma, QueryImpl.add, StateT.run_mk]
    refine (isQueryBoundP_map_iff _ _ _).2 ((isQueryBoundP_overlayHash graph t s.1).mono ?_)
    rcases t with n | t | x <;> simp [hashGraphQuery, cmaHashQuery, cmaSignQuery]
    exact ite_le_one le_rfl zero_le_one
  · simp only [overlayCma, QueryImpl.add, StateT.run_mk, cmaHashQuery, cmaSignQuery,
      Bool.false_eq_true, ↓reduceIte, zero_add]
    exact (isQueryBoundP_map_iff _ _ _).2 (isQueryBoundP_run_overlaySim graph _ (hsim msg) s.1)

omit [DecidableEq ι₂] [∀ t, SampleableType (hs₁.Range t)] [∀ t, SampleableType (hs₂.Range t)] in
/-- **The judge against an overlay** forwards at most as many `graph` queries as it makes. -/
theorem isQueryBoundP_run_touchImpl (graph : ι₁ → Bool) (O : hs₁.QueryCache) {β : Type}
    (oa : OracleComp (unifSpec + hs₁) β) {k : ℕ}
    (h : IsQueryBoundP oa (fun t => graphQuery graph t = true) k) (T : hs₁.QueryCache) :
    IsQueryBoundP ((simulateQ (touchImpl O) oa).run T) (fun t => graphQuery graph t = true) k := by
  have := isQueryBoundP_simulateQ_run_of_two (impl := touchImpl O) (p₁ := graphQuery graph)
    (p₂ := fun _ => false) (q := fun t => graphQuery graph t = true) (c₁ := 1) (c₂ := 0)
    (fun t s => ?_) oa (n₂ := 0) h (by simp) T
  · simpa using this
  rcases t with n | t
  · simp [touchImpl, graphQuery]
  · simp only [touchImpl, StateT.run_mk, Bool.false_eq_true, ↓reduceIte, add_zero]
    rcases s t with _ | v
    · rcases O t with _ | u
      · simp only
        rw [map_eq_bind_pure_comp]
        exact (isQueryBoundP_bind (n := if graphQuery graph (.inr t) then 1 else 0) (m := 0)
          ((isQueryBoundP_query_iff _ _ _).2 fun h => by simp [h]) fun _ _ => by simp).mono
            (by simp)
      · simp
    · simp

omit [∀ t, SampleableType (hs₁.Range t)] in
/-- **The forger's run with the judge** makes at most `qH + qS c + j` `graph` queries, if the
judge makes at most `j`. -/
theorem isQueryBoundP_overlayJudged (graph : ι₁ → Bool) {α : Type}
    (sim : M → OracleComp (SimSpec hs₁ hs₂) S)
    (main : OracleComp ((unifSpec + (hs₁ + hs₂)) + (M →ₒ S)) α)
    (judge : α → QueryLog (M →ₒ S) → OracleComp (unifSpec + hs₁) Bool) {qH qS c j : ℕ}
    (hH : IsQueryBoundP main (fun t => cmaHashQuery (hs₁ + hs₂) M S t = true) qH)
    (hS : IsQueryBoundP main (fun t => cmaSignQuery (hs₁ + hs₂) M S t = true) qS)
    (hsim : ∀ msg, IsQueryBoundP (sim msg) (fun t => simGraphQuery graph t = true) c)
    (hjudge : ∀ a log, IsQueryBoundP (judge a log) (fun t => graphQuery graph t = true) j) :
    IsQueryBoundP (overlayJudged sim main judge) (fun t => graphQuery graph t = true)
      (qH + qS * c + j) := by
  unfold overlayJudged
  refine isQueryBoundP_bind (isQueryBoundP_overlayForger graph sim main hH hS hsim) fun w _ => ?_
  exact (isQueryBoundP_bind (m := 0)
    (isQueryBoundP_run_touchImpl graph _ _ (hjudge w.1 w.2.2) ∅) fun _ _ => by simp).mono
      (by simp)

end Count

end Assay.RandomOracle
