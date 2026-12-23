/-
  Assay - machine-checked cryptographic reference specifications
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/hatter6822/Orbcrypt/blob/main/LICENSE
-/

module
public import Assay.RandomOracle.ChosenMessage
public import VCVio.OracleComp.QueryTracking.RandomOracle.EagerTable
public import Assay.RandomOracle.DerivationOverlap
public import VCVio.OracleComp.EvalDist.Measure
public import VCVio.ProgramLogic.Relational.SimulateQ.UntilBad

/-!
# A random oracle outside the game's cache

A scheme may evaluate a hash `D → R` on a finite domain as a plain function: its signer and
verifier take the function as a parameter. In the random-oracle model the function is a uniform
table `g`, and the adversary asks it through an oracle `D →ₒ R`. This file relates the two
readings of the signer-swap game (`Assay.RandomOracle.signerGame`).

* **Eager and lazy tables, with private coins.** Answering `D →ₒ R` lazily, alongside uniform
  sampling, has the law of drawing the table `g` first and answering from it
  (`romImpl_run'_evalDistEq_table`): VCVio's eager-table equivalence, for programs that also
  sample.
* **The game as one program.** `worldRun` runs the game for fixed keys as one program in a world
  `W` that holds the oracle `D →ₒ R`: the game's own random oracle `hs` is a cache in its state,
  uniform sampling and queries to `D →ₒ R` go to `W` through a forwarding handler, and the signer
  is a program of `W`. Running it against a table `g` is the signer-swap game in which the
  adversary's and the judge's queries to `D →ₒ R` are answered by `g` (`worldRun_unifFwd`), and
  averaged over a uniform `g` it is the program run against a lazy random oracle
  (`signerGame_table_evalDistEq`).
* **Derivations.** When the signer reads some of its points through VCVio's secret encodings
  (`SecretEncoding`), its program lives in the derivation world, and the real game of the
  hidden-seed lemma is the lazy run of the program whose signer reads the encoded points
  (`realImpl_worldRun`).
* **Close signers.** Two signers whose runs against a stateful handler of `W` are within `ε` in
  total variation, from every message, cache and state, give games within `q · ε` against `q`
  signing queries (`measureETVDist_worldRun_le`).

## Main definitions

* `Assay.RandomOracle.worldRun` — the signer-swap game for fixed keys, as a program in `W`.
* `Assay.RandomOracle.tableAnswer`, `Assay.RandomOracle.tableAnswerCma` — the oracle `D →ₒ R`
  answered by a table.

## Main results

* `Assay.RandomOracle.romImpl_run'_evalDistEq_table` — lazy and eager tables, with private coins.
* `Assay.RandomOracle.worldRun_simulateQ` — running the world through a handler.
* `Assay.RandomOracle.signerGame_table_evalDistEq` — the game averaged over a uniform table is
  the lazy run of `worldRun`.
* `Assay.RandomOracle.realImpl_worldRun` — the hidden-seed lemma's real game on `worldRun`.
* `Assay.RandomOracle.measureETVDist_worldRun_le` — close signers give close games.
* `Assay.RandomOracle.isQueryBoundP_simulateQ_tableAnswerCma` — answering `D →ₒ R` by a table
  keeps the query bounds on the other oracles (read through `worldQuery`).
-/

@[expose] public section

open OracleComp OracleSpec MeasureTheory

namespace Assay.RandomOracle

/-! ## Eager and lazy tables, with private coins -/

section Table

variable {D R : Type} [DecidableEq D] [Finite D] [SampleableType R] [SampleableType (D → R)]

/-- Overwriting one entry of a uniform table with a fresh uniform value leaves it uniform, before
any continuation. -/
theorem uniformTable_update_evalDistEq {β : Type} (t : D) (Ψ : (D → R) → ProbComp β) :
    (do let u ← $ᵗ R; let g ← $ᵗ (D → R); Ψ (Function.update g t u)) =ᵈ
      (do let g ← $ᵗ (D → R); Ψ g) := by
  -- Strategy: VCVio's marginalization for values `Ψ g`, then run the value.
  let _ : MeasurableSpace R := ⊤
  have _ : DiscreteMeasurableSpace R := ⟨fun _ => trivial⟩
  let _ : MeasurableSpace (ProbComp β) := ⊤
  have _ : DiscreteMeasurableSpace (ProbComp β) := ⟨fun _ => trivial⟩
  have _ : Countable D := Finite.to_countable
  have h := evalDist_uniformSample_bind_update_map (D := D) (R := R)
    (SampleableType.evalDist_uniformSample (β := R))
    (SampleableType.evalDist_uniformSample (β := D → R)) t Ψ
  have h' := (EvalDistEq.of_evalDist_eq h).bind_left id
  simpa only [bind_assoc, pure_bind, id] using h'

/-- **A lazy random oracle with private coins is a uniform table**: running a program of
`unifSpec + (D →ₒ R)` against the lazy random oracle from the cache `c` has the output law of
drawing a uniform table `g` and answering from `c` where it has an entry and from `g` elsewhere,
the uniform queries sampled as they come. -/
theorem romImpl_run'_evalDistEq_table {α : Type} (oa : OracleComp (unifSpec + (D →ₒ R)) α)
    (c : (D →ₒ R).QueryCache) :
    (simulateQ (D →ₒ R).romImpl oa).run' c =ᵈ
      (do let g ← $ᵗ (D → R)
          simulateQ (unifFwdAnswerImpl (QueryImpl.ofFn (tableExtending c g))) oa) := by
  -- Strategy: induction on the program. A uniform query commutes with drawing the table; a
  -- cached point is answered alike; a fresh point's value is the table's entry, which a fresh
  -- uniform value may overwrite (`uniformTable_update_evalDistEq`).
  induction oa using OracleComp.inductionOn generalizing c with
  | pure a =>
    simp only [simulateQ_pure, StateT.run'_pure', bind_pure_comp]
    let _ : MeasurableSpace α := ⊤
    have _ : DiscreteMeasurableSpace α := ⟨fun _ => trivial⟩
    refine EvalDistEq.of_evalDist_eq ?_
    simp
  | query_bind t f ih =>
    rcases t with n | t
    · simp only [simulateQ_bind, simulateQ_spec_query, StateT.run'_bind']
      rw [roSim.run_apply_inl]
      simp only [bind_map_left]
      refine (EvalDistEq.bind_right _ fun u => ih u c).trans ?_
      refine (OracleComp.EvalDistEq.bind_bind_swap _ _ _).trans ?_
      simp [unifFwdAnswerImpl]
    · simp only [simulateQ_bind, simulateQ_spec_query, StateT.run'_bind']
      rw [romImpl_apply_inr, randomOracle.run_eq]
      cases hc : c t with
      | some v =>
        simp only [pure_bind]
        refine (ih v c).trans ?_
        simp [unifFwdAnswerImpl, tableExtending, hc]
        exact EvalDistEq.refl _
      | none =>
        simp only [bind_assoc, pure_bind]
        refine (EvalDistEq.bind_right _ fun u => ih u _).trans ?_
        simp only [tableExtending_cacheQuery, tableExtending_update_of_none c _ hc]
        have := uniformTable_update_evalDistEq (D := D) (R := R) t
          (fun g => simulateQ (unifFwdAnswerImpl (QueryImpl.ofFn (tableExtending c g))) (f (g t)))
        simp only [Function.update_self] at this
        refine this.trans ?_
        simp [unifFwdAnswerImpl, tableExtending, hc]
        exact EvalDistEq.refl _

end Table

/-! ## The signer-swap game as one program -/

section World

variable {ι κ : Type} [DecidableEq ι] {hs : OracleSpec ι} [∀ t, SampleableType (hs.Range t)]
  {M S D R : Type} {W : OracleSpec κ}

/-- Uniform sampling in the world `W`, through the forwarding handler `fwd`. -/
def worldUnif (fwd : QueryImpl (unifSpec + (D →ₒ R)) (OracleComp W)) :
    QueryImpl unifSpec (OracleComp W) :=
  ⟨fun n => fwd (.inl n)⟩

variable (hs) in
/-- The judge's oracles in the world `W`: uniform sampling and `D →ₒ R` through `fwd`, the
game's random oracle `hs` from the cache. -/
def worldJudgeImpl (fwd : QueryImpl (unifSpec + (D →ₒ R)) (OracleComp W)) :
    QueryImpl (unifSpec + (hs + (D →ₒ R))) (StateT hs.QueryCache (OracleComp W)) :=
  ⟨fun
    | .inl n => liftM (fwd (.inl n))
    | .inr (.inl t) => StateT.mk fun c => simulateQ (worldUnif fwd) ((hs.randomOracle t).run c)
    | .inr (.inr x) => liftM (fwd (.inr x))⟩

variable (hs M S) in
/-- The chosen-message game's oracles in the world `W`: the judge's oracles, and signing queries
answered by the program `signer` from the cache, and logged. -/
def worldImpl (fwd : QueryImpl (unifSpec + (D →ₒ R)) (OracleComp W))
    (signer : M → hs.QueryCache → OracleComp W (S × hs.QueryCache)) :
    QueryImpl ((unifSpec + (hs + (D →ₒ R))) + (M →ₒ S))
      (StateT (CmaState hs M S) (OracleComp W)) :=
  ⟨fun
    | .inl t => StateT.mk fun s =>
        (fun z => (z.1, (z.2, s.2))) <$> ((worldJudgeImpl hs fwd t).run s.1)
    | .inr msg => StateT.mk fun s =>
        (fun z => (z.1, (z.2, s.2 ++ [⟨msg, z.1⟩]))) <$> signer msg s.1⟩

/-- **The signer-swap game for fixed keys, as one program in `W`**: the adversary `main` against
`worldImpl`, then `judge` on its output and the signing log, against the final cache. -/
noncomputable def worldRun {α : Type} (fwd : QueryImpl (unifSpec + (D →ₒ R)) (OracleComp W))
    (signer : M → hs.QueryCache → OracleComp W (S × hs.QueryCache))
    (main : OracleComp ((unifSpec + (hs + (D →ₒ R))) + (M →ₒ S)) α)
    (judge : α → QueryLog (M →ₒ S) → OracleComp (unifSpec + (hs + (D →ₒ R))) Bool) :
    OracleComp W Bool := do
  let z ← (simulateQ (worldImpl hs M S fwd signer) main).run (∅, [])
  (simulateQ (worldJudgeImpl hs fwd) (judge z.1 z.2.2)).run' z.2.1

variable (hs) in
/-- The oracle `D →ₒ R` answered by the table `g`, the other queries forwarded. -/
def tableAnswer (g : D → R) :
    QueryImpl (unifSpec + (hs + (D →ₒ R))) (OracleComp (unifSpec + hs)) :=
  ⟨fun
    | .inl n => (unifSpec + hs).query (.inl n)
    | .inr (.inl t) => (unifSpec + hs).query (.inr t)
    | .inr (.inr x) => pure (g x)⟩

variable (hs M S) in
/-- The oracle `D →ₒ R` answered by the table `g`, among the chosen-message game's oracles. -/
def tableAnswerCma (g : D → R) :
    QueryImpl ((unifSpec + (hs + (D →ₒ R))) + (M →ₒ S))
      (OracleComp ((unifSpec + hs) + (M →ₒ S))) :=
  ⟨fun
    | .inl t => liftM (tableAnswer hs g t)
    | .inr msg => ((unifSpec + hs) + (M →ₒ S)).query (.inr msg)⟩

/-- Against a table, uniform sampling in the world is uniform sampling. -/
theorem worldUnif_unifFwd (g : D → R) :
    worldUnif (unifFwdAnswerImpl (QueryImpl.ofFn g)) = QueryImpl.ofLift unifSpec ProbComp := by
  ext n
  rfl

/-- Against a table, the judge's oracles are the random-oracle model after `tableAnswer`. -/
theorem worldJudgeImpl_unifFwd (g : D → R) :
    worldJudgeImpl hs (unifFwdAnswerImpl (QueryImpl.ofFn g)) = hs.romImpl ∘ₛ tableAnswer hs g := by
  ext t s
  rcases t with n | t | x
  · simp [worldJudgeImpl, tableAnswer, unifFwdAnswerImpl]
    rw [unifFwdImpl, QueryImpl.liftTarget_apply]
    rfl
  · simp [worldJudgeImpl, tableAnswer, worldUnif_unifFwd]
  · simp [worldJudgeImpl, tableAnswer, unifFwdAnswerImpl]
    rfl

/-- The chosen-message game's random oracle and sampling, run from its state, are the
random-oracle model on the cache. -/
theorem run_simulateQ_cmaOracleImpl {α : Type} (oa : OracleComp (unifSpec + hs) α)
    (s : CmaState hs M S) :
    (simulateQ (cmaOracleImpl M S) oa).run s =
      (fun z => (z.1, (z.2, s.2))) <$> (simulateQ hs.romImpl oa).run s.1 := by
  induction oa using OracleComp.inductionOn generalizing s with
  | pure a => simp
  | query_bind t f ih =>
    simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind, cmaOracleImpl,
      StateT.run_mk, bind_map_left, map_bind]
    exact bind_congr fun a => ih a.1 (a.2, s.2)

/-- Against a table, the game's oracles are the chosen-message game's after `tableAnswerCma`. -/
theorem worldImpl_unifFwd (g : D → R)
    (signer : M → hs.QueryCache → ProbComp (S × hs.QueryCache)) :
    worldImpl hs M S (unifFwdAnswerImpl (QueryImpl.ofFn g)) signer =
      cmaImpl signer ∘ₛ tableAnswerCma hs M S g := by
  ext t s
  rcases t with t | msg
  · simp only [worldImpl, worldJudgeImpl_unifFwd, QueryImpl.apply_compose, tableAnswerCma,
      StateT.run_mk]
    rw [cmaImpl, QueryImpl.simulateQ_add_liftM_left, run_simulateQ_cmaOracleImpl]
    rfl
  · simp [worldImpl, tableAnswerCma, cmaImpl, cmaSignImpl]

/-- Forwarding through a handler `φ` composes with uniform sampling in the world. -/
theorem worldUnif_compose {κ' : Type} {W' : OracleSpec κ'} (φ : QueryImpl W (OracleComp W'))
    (fwd : QueryImpl (unifSpec + (D →ₒ R)) (OracleComp W)) :
    worldUnif (φ ∘ₛ fwd) = φ ∘ₛ worldUnif fwd := by
  ext n
  rfl

/-- Running one of the judge's oracles through a handler `φ` forwards through `φ`. -/
theorem worldJudgeImpl_compose {κ' : Type} {W' : OracleSpec κ'}
    (φ : QueryImpl W (OracleComp W')) (fwd : QueryImpl (unifSpec + (D →ₒ R)) (OracleComp W))
    (q : (unifSpec + (hs + (D →ₒ R))).Domain) (c : hs.QueryCache) :
    simulateQ φ ((worldJudgeImpl hs fwd q).run c) = (worldJudgeImpl hs (φ ∘ₛ fwd) q).run c := by
  rcases q with n | t | x
  · simp [worldJudgeImpl]
  · simp only [worldJudgeImpl, StateT.run_mk, worldUnif_compose, QueryImpl.simulateQ_compose]
  · simp [worldJudgeImpl]

/-- **Running the game's program through a handler** `φ` is the game whose forwarding and signer
run through `φ`. -/
theorem worldRun_simulateQ {κ' : Type} {W' : OracleSpec κ'} {α : Type}
    (φ : QueryImpl W (OracleComp W')) (fwd : QueryImpl (unifSpec + (D →ₒ R)) (OracleComp W))
    (signer : M → hs.QueryCache → OracleComp W (S × hs.QueryCache))
    (main : OracleComp ((unifSpec + (hs + (D →ₒ R))) + (M →ₒ S)) α)
    (judge : α → QueryLog (M →ₒ S) → OracleComp (unifSpec + (hs + (D →ₒ R))) Bool) :
    simulateQ φ (worldRun fwd signer main judge) =
      worldRun (φ ∘ₛ fwd) (fun m c => simulateQ φ (signer m c)) main judge := by
  -- Strategy: VCVio's two-stage simulation, query by query, for the game and the judge.
  unfold worldRun
  rw [simulateQ_bind, simulateQ_StateT_compose (worldImpl hs M S fwd signer) φ
    (worldImpl hs M S (φ ∘ₛ fwd) (fun m c => simulateQ φ (signer m c)))]
  · refine bind_congr fun z => ?_
    rw [StateT.run'_eq, StateT.run'_eq, simulateQ_map, simulateQ_StateT_compose
      (worldJudgeImpl hs fwd) φ (worldJudgeImpl hs (φ ∘ₛ fwd)) (worldJudgeImpl_compose φ fwd)]
  · intro q s
    rcases q with q | msg
    · simp only [worldImpl, StateT.run_mk, simulateQ_map, worldJudgeImpl_compose]
    · simp [worldImpl]

/-- **Against a table `g`, the game's program is the signer-swap game** in which the adversary's
and the judge's queries to `D →ₒ R` are answered by `g`. -/
theorem worldRun_unifFwd {α : Type} (g : D → R)
    (signer : M → hs.QueryCache → ProbComp (S × hs.QueryCache))
    (main : OracleComp ((unifSpec + (hs + (D →ₒ R))) + (M →ₒ S)) α)
    (judge : α → QueryLog (M →ₒ S) → OracleComp (unifSpec + (hs + (D →ₒ R))) Bool) :
    worldRun (unifFwdAnswerImpl (QueryImpl.ofFn g)) signer main judge =
      (do
        let z ← (simulateQ (cmaImpl signer) (simulateQ (tableAnswerCma hs M S g) main)).run
          (∅, [])
        (simulateQ hs.romImpl (simulateQ (tableAnswer hs g) (judge z.1 z.2.2))).run' z.2.1) := by
  unfold worldRun
  rw [worldImpl_unifFwd, worldJudgeImpl_unifFwd, QueryImpl.simulateQ_compose]
  simp only [QueryImpl.simulateQ_compose]

end World

/-! ## The game averaged over a uniform table -/

section Average

variable {ι : Type} [DecidableEq ι] {hs : OracleSpec ι} [∀ t, SampleableType (hs.Range t)]
  {M S PK SK D R : Type} [DecidableEq D] [Finite D] [SampleableType R] [SampleableType (D → R)]

/-- **The signer-swap game over a uniform table is the lazy run of the game's program**: drawing
`g` uniformly and playing the game whose signer is the program `signer` against `g`, whose
adversary's and judge's queries to `D →ₒ R` are answered by `g`, has the law of drawing keys
and running `worldRun` against a lazy random oracle `D →ₒ R`. -/
theorem signerGame_table_evalDistEq {α : Type} (keygen : ProbComp (PK × SK))
    (signer : PK → SK → M → hs.QueryCache →
      OracleComp (unifSpec + (D →ₒ R)) (S × hs.QueryCache))
    (main : PK → OracleComp ((unifSpec + (hs + (D →ₒ R))) + (M →ₒ S)) α)
    (judge : PK → α → QueryLog (M →ₒ S) → OracleComp (unifSpec + (hs + (D →ₒ R))) Bool) :
    (do
      let g ← $ᵗ (D → R)
      signerGame keygen
        (fun pk sk m c => simulateQ (unifFwdAnswerImpl (QueryImpl.ofFn g)) (signer pk sk m c))
        (fun pk => simulateQ (tableAnswerCma hs M S g) (main pk))
        (fun pk a log => simulateQ (tableAnswer hs g) (judge pk a log))) =ᵈ
      (do
        let keys ← keygen
        (simulateQ (D →ₒ R).romImpl (worldRun (QueryImpl.id' _) (signer keys.1 keys.2)
          (main keys.1) (judge keys.1))).run' ∅) := by
  -- Strategy: for each keys, the lazy table is a uniform one (`romImpl_run'_evalDistEq_table`),
  -- against which the program is the game (`worldRun_unifFwd`); then draw the table first.
  refine EvalDistEq.symm ((EvalDistEq.bind_right _ fun keys =>
    romImpl_run'_evalDistEq_table _ ∅).trans ?_)
  simp only [tableExtending_empty, worldRun_simulateQ, QueryImpl.compose_id', worldRun_unifFwd]
  refine (OracleComp.EvalDistEq.bind_bind_swap _ _ _).trans ?_
  simp only [signerGame]
  exact EvalDistEq.refl _

end Average

/-! ## Derivations -/

section Derivations

variable {ι : Type} [DecidableEq ι] {hs : OracleSpec ι} [∀ t, SampleableType (hs.Range t)]
  {M S D R Sec X : Type} [DecidableEq D] [SampleableType R]

/-- **The hidden-seed lemma's real game on the game's program**: with the signer a program of
the derivation world, the real game (derivations read at their encodings in the lazy random
oracle) is the lazy run of the program whose signer reads the encoded points itself. -/
theorem realImpl_worldRun {α : Type} (E : SecretEncoding (D →ₒ R) Sec X R) (sec : Sec)
    (signer : M → hs.QueryCache →
      OracleComp ((D →ₒ R).withDerivations X R) (S × hs.QueryCache))
    (main : OracleComp ((unifSpec + (hs + (D →ₒ R))) + (M →ₒ S)) α)
    (judge : α → QueryLog (M →ₒ S) → OracleComp (unifSpec + (hs + (D →ₒ R))) Bool) :
    simulateQ (E.realImpl sec)
        (worldRun ((D →ₒ R).withDerivationsLift X R) signer main judge) =
      simulateQ (D →ₒ R).romImpl (worldRun (QueryImpl.id' _)
        (fun m c => simulateQ (E.deriveImpl sec) (signer m c)) main judge) := by
  rw [SecretEncoding.realImpl, QueryImpl.simulateQ_compose, worldRun_simulateQ,
    SecretEncoding.deriveImpl_comp_withDerivationsLift]

end Derivations

/-! ## The game over a uniform table against the ideal derivation world -/

section Hop

variable {ι : Type} [DecidableEq ι] {hs : OracleSpec ι} [∀ t, SampleableType (hs.Range t)]
  {M S PK SK D R Sec X : Type} [DecidableEq D] [Finite D] [DecidableEq X] [SampleableType R]
  [SampleableType (D → R)]

/-- **The signer-swap game over a uniform table, against the ideal derivation world**: with the
signer a program of the derivation world whose derivations are read at their encodings under
`secOf sk`, the game over a uniform table `g` is won at most as often as, in VCVio's ideal game
(derivations answered by an independent table), the judge accepts or some input drawn as a
derivation has its encoding under the secret in the final public cache. -/
theorem prEvent_signerGame_table_le_ideal {α : Type} (E : SecretEncoding (D →ₒ R) Sec X R)
    (secOf : SK → Sec) (keygen : ProbComp (PK × SK))
    (signer : PK → SK → M → hs.QueryCache →
      OracleComp ((D →ₒ R).withDerivations X R) (S × hs.QueryCache))
    (main : PK → OracleComp ((unifSpec + (hs + (D →ₒ R))) + (M →ₒ S)) α)
    (judge : PK → α → QueryLog (M →ₒ S) → OracleComp (unifSpec + (hs + (D →ₒ R))) Bool) :
    Pr{let b ← (do
        let g ← $ᵗ (D → R)
        signerGame keygen
          (fun pk sk m c => simulateQ (unifFwdAnswerImpl (QueryImpl.ofFn g))
            (simulateQ (E.deriveImpl (secOf sk)) (signer pk sk m c)))
          (fun pk => simulateQ (tableAnswerCma hs M S g) (main pk))
          (fun pk a log => simulateQ (tableAnswer hs g) (judge pk a log)))}[b = true] ≤
      Pr{let keys ← keygen
         let z ← (simulateQ (SecretEncoding.idealImpl (D →ₒ R) X R)
          (worldRun ((D →ₒ R).withDerivationsLift X R) (signer keys.1 keys.2) (main keys.1)
            (judge keys.1))).run (∅, ∅)}[
        z.1 = true ∨ ∃ x, (z.2.2 x).isSome ∧ (z.2.1 (E.enc (secOf keys.2) x)).isSome] := by
  -- Strategy: the table game is the lazy run of the program (`signerGame_table_evalDistEq`),
  -- which is VCVio's real game (`realImpl_worldRun`); then `prEvent_realImpl_le_or_overlap`
  -- per keys.
  have h := signerGame_table_evalDistEq (hs := hs) keygen
    (fun pk sk m c => simulateQ (E.deriveImpl (secOf sk)) (signer pk sk m c)) main judge
  refine (h.prEvent_eq (fun b => b = true)).trans_le ?_
  let _ : MeasurableSpace (PK × SK) := ⊤
  simp only [prEvent_bind_eq_lintegral_of_discrete, prEvent_bind_bind_eq_lintegral_of_discrete]
  refine lintegral_mono fun keys => ?_
  rw [← realImpl_worldRun, StateT.run'_eq, prEvent_map]
  exact prEvent_realImpl_le_or_overlap E (secOf keys.2) _ (fun z => z.1 = true)

end Hop

/-! ## Close signers give close games -/

section SignerClose

open MeasureTheory ENNReal OracleComp.ProgramLogic.Relational

variable {ι κ : Type} [DecidableEq ι] {hs : OracleSpec ι} [∀ t, SampleableType (hs.Range t)]
  {M S D R : Type} {W : OracleSpec κ} {τ : Type}

variable (hs M S D R) in
/-- Whether a query of the chosen-message game's oracles is a signing query. -/
def IsWorldSignQuery : ((unifSpec + (hs + (D →ₒ R))) + (M →ₒ S)).Domain → Prop
  | .inl _ => False
  | .inr _ => True

instance : DecidablePred (IsWorldSignQuery hs M S D R) := fun
  | .inl _ => isFalse fun h => h
  | .inr _ => isTrue trivial

/-- **Close signers give close games**: if, against a stateful handler `impl` of the world, the
runs of two signers from every message, cache and state are within `ε` in total variation, then
the runs of the signer-swap game with them, against an adversary making at most `q` signing
queries, are within `q · ε`. -/
theorem measureETVDist_worldRun_le (impl : QueryImpl W (StateT τ ProbComp))
    (fwd : QueryImpl (unifSpec + (D →ₒ R)) (OracleComp W))
    (sig₁ sig₂ : M → hs.QueryCache → OracleComp W (S × hs.QueryCache)) {α : Type}
    (main : OracleComp ((unifSpec + (hs + (D →ₒ R))) + (M →ₒ S)) α)
    (judge : α → QueryLog (M →ₒ S) → OracleComp (unifSpec + (hs + (D →ₒ R))) Bool)
    {q : ℕ} (hq : main.IsQueryBoundP (IsWorldSignQuery hs M S D R) q) {ε : ℝ≥0∞}
    (hclose : ∀ msg c st, letI : MeasurableSpace ((S × hs.QueryCache) × τ) := ⊤
      measureETVDist ((simulateQ impl (sig₁ msg c)).run st)
        ((simulateQ impl (sig₂ msg c)).run st) ≤ ε) (st₀ : τ) :
    letI : MeasurableSpace (Bool × τ) := ⊤
    measureETVDist ((simulateQ impl (worldRun fwd sig₁ main judge)).run st₀)
      ((simulateQ impl (worldRun fwd sig₂ main judge)).run st₀) ≤ q * ε := by
  let _ : MeasurableSpace (Bool × τ) := ⊤
  let _ : MeasurableSpace ((α × CmaState hs M S) × τ) := ⊤
  let _ : MeasurableSpace (α × CmaState hs M S × τ) := ⊤
  -- Strategy: the judge's part is the same continuation; the adversary's part is one simulation
  -- on the product state whose handlers differ only on signing queries.
  let comb : (M → hs.QueryCache → OracleComp W (S × hs.QueryCache)) →
      QueryImpl ((unifSpec + (hs + (D →ₒ R))) + (M →ₒ S))
        (StateT (CmaState hs M S × τ) ProbComp) := fun sig =>
    ⟨fun t => StateT.mk fun sc =>
      (fun r => (r.1.1, (r.1.2, r.2))) <$>
        (simulateQ impl ((worldImpl hs M S fwd sig t).run sc.1)).run sc.2⟩
  have hflat : ∀ sig, (simulateQ impl ((simulateQ (worldImpl hs M S fwd sig) main).run (∅, []))).run
      st₀ = (fun r : α × CmaState hs M S × τ => ((r.1, r.2.1), r.2.2)) <$>
        (simulateQ (comb sig) main).run ((∅, []), st₀) := fun sig =>
    simulateQ_StateT_StateT_compose _ _ (comb sig) (fun t s c => by
      change _ = (fun r : _ × CmaState hs M S × τ => ((r.1, r.2.1), r.2.2)) <$>
        ((fun r : (_ × CmaState hs M S) × τ => (r.1.1, (r.1.2, r.2))) <$>
          (simulateQ impl ((worldImpl hs M S fwd sig t).run s)).run c)
      rw [Functor.map_map]
      exact (id_map _).symm) main _ _
  unfold worldRun
  simp only [simulateQ_bind, StateT.run_bind]
  refine (measureETVDist_bind_le _ _ _ measurable_from_top).trans ?_
  rw [hflat sig₁, hflat sig₂]
  refine (measureETVDist_map_le _ _ _ measurable_from_top).trans ?_
  refine measureETVDist_simulateQ_run_le_queryBoundP_mul (comb sig₁) (comb sig₂)
    (IsWorldSignQuery hs M S D R) (fun t ht sc => ?_) (fun t ht sc => ?_) main hq _
  · rcases t with t | msg
    · exact ht.elim
    let _ : MeasurableSpace ((S × hs.QueryCache) × τ) := ⊤
    let _ : MeasurableSpace (((unifSpec + (hs + (D →ₒ R))) + (M →ₒ S)).Range (.inr msg) ×
      CmaState hs M S × τ) := ⊤
    simp only [comb, StateT.run_mk, worldImpl, simulateQ_map, StateT.run_map, Functor.map_map]
    exact (measureETVDist_map_le _ _ _ measurable_from_top).trans (hclose msg sc.1.1 sc.2)
  · rcases t with t | msg
    · rfl
    · exact (ht trivial).elim

end SignerClose

/-! ## Query bounds through a table -/

section TableBounds

variable {ι : Type} {hs : OracleSpec ι} {M S D R : Type}

variable (hs M S D R) in
/-- A query predicate of the chosen-message game's oracles, read on the oracles with `D →ₒ R`
added: the same on the other queries, never on `D →ₒ R`. -/
def worldQuery (P : ((unifSpec + hs) + (M →ₒ S)).Domain → Bool) :
    ((unifSpec + (hs + (D →ₒ R))) + (M →ₒ S)).Domain → Bool
  | .inl (.inl n) => P (.inl (.inl n))
  | .inl (.inr (.inl t)) => P (.inl (.inr t))
  | .inl (.inr (.inr _)) => false
  | .inr msg => P (.inr msg)

/-- Answering `D →ₒ R` by a table keeps every bound on the other queries: a bound on the
queries meeting `P` of the simulation by the table is one on those meeting `worldQuery P`. -/
theorem isQueryBoundP_simulateQ_tableAnswerCma (g : D → R)
    (P : ((unifSpec + hs) + (M →ₒ S)).Domain → Bool) {α : Type}
    {oa : OracleComp ((unifSpec + (hs + (D →ₒ R))) + (M →ₒ S)) α} {n : ℕ}
    (h : IsQueryBoundP oa (fun q => worldQuery hs M S D R P q = true) n) :
    IsQueryBoundP (simulateQ (tableAnswerCma hs M S g) oa) (fun q => P q = true) n := by
  refine h.simulateQ_of_step (fun q hq => ?_) fun q hq => ?_ <;>
    rcases q with (n | t | x) | msg <;> simp only [worldQuery] at hq
  · simp only [tableAnswerCma, tableAnswer, liftM_liftM_query]
    exact (isQueryBoundP_query_iff (spec := (unifSpec + hs) + (M →ₒ S)) (fun q => P q = true)
      (.inl (.inl n)) _).2 (by simp [hq])
  · simp only [tableAnswerCma, tableAnswer, liftM_liftM_query]
    exact (isQueryBoundP_query_iff (spec := (unifSpec + hs) + (M →ₒ S)) (fun q => P q = true)
      (.inl (.inr t)) _).2 (by simp [hq])
  · simp at hq
  · simp [tableAnswerCma, hq]
  · simp only [tableAnswerCma, tableAnswer, liftM_liftM_query]
    exact (isQueryBoundP_query_iff (spec := (unifSpec + hs) + (M →ₒ S)) (fun q => P q = true)
      (.inl (.inl n)) _).2 (by simp [hq])
  · simp only [tableAnswerCma, tableAnswer, liftM_liftM_query]
    exact (isQueryBoundP_query_iff (spec := (unifSpec + hs) + (M →ₒ S)) (fun q => P q = true)
      (.inl (.inr t)) _).2 (by simp [hq])
  · simp [tableAnswerCma, tableAnswer]
  · simp [tableAnswerCma, hq]

end TableBounds

end Assay.RandomOracle
