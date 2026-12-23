/-
  Assay - machine-checked cryptographic reference specifications
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/hatter6822/Orbcrypt/blob/main/LICENSE
-/
module

public import Assay.RandomOracle.FreshDerivations
public import Assay.RandomOracle.TableOracle

/-!
# The fresh-derivation game as a table game

In the fresh-derivation game (`Assay.RandomOracle.domainImpl`) a derivation is answered by a fresh
uniform value and only its input is recorded. Forgetting the recorded inputs, the game is the lazy
random oracle run after answering each derivation by a fresh draw (`freshDeriveImpl`). So the
probability that the judge of the signer-swap game accepts there is the winning probability of
the game over a uniform table, in which the signer draws its derivations itself.

## Main definitions

* `Assay.RandomOracle.freshDeriveImpl` — derivations answered by fresh uniform draws.

## Main statements

* `Assay.RandomOracle.simulateQ_freshDeriveImpl_liftM` — sampling runs unchanged.
* `Assay.RandomOracle.map_run_simulateQ_domainImpl` — the fresh-derivation game, its derived
  inputs forgotten, is the lazy random oracle after fresh draws.
* `Assay.RandomOracle.prEvent_domainImpl_judge_eq_table` — the judge's acceptance there is the
  table game with fresh derivations.
-/

@[expose] public section

open OracleComp OracleSpec SecretEncoding

namespace Assay.RandomOracle

section Fresh
variable {ι : Type} [DecidableEq ι] {pub : OracleSpec ι} [∀ t, SampleableType (pub.Range t)]
  {X R : Type} [SampleableType R]

variable (pub X R) in
/-- **Derivations as fresh draws**: each derivation answered by a fresh uniform value, sampling
and the public oracle forwarded. -/
noncomputable def freshDeriveImpl :
    QueryImpl (pub.withDerivations X R) (OracleComp (unifSpec + pub)) where
  toFun
  | .inl t => (unifSpec + pub).query t
  | .inr _ => liftM ($ᵗ R : ProbComp R)

omit [DecidableEq ι] [∀ t, SampleableType (pub.Range t)] in
variable (pub X R) in
/-- Fresh draws for the derivations undo the lift of the sampling and the public oracle. -/
theorem freshDeriveImpl_comp_withDerivationsLift :
    freshDeriveImpl pub X R ∘ₛ pub.withDerivationsLift X R = QueryImpl.id' _ := by
  ext t
  simp [freshDeriveImpl, QueryImpl.id']

omit [DecidableEq ι] [∀ t, SampleableType (pub.Range t)] in
/-- A lifted sampling computation runs unchanged when derivations are fresh draws. -/
theorem simulateQ_freshDeriveImpl_liftM {α : Type} (oa : ProbComp α) :
    simulateQ (freshDeriveImpl pub X R) (liftM oa : OracleComp (pub.withDerivations X R) α) =
      (liftM oa : OracleComp (unifSpec + pub) α) := by
  rw [QueryImpl.simulateQ_liftM_eq_of_query _
    (⟨fun n => liftM (unifSpec.query n)⟩ : QueryImpl unifSpec (OracleComp (unifSpec + pub)))
    fun n => rfl]
  induction oa using OracleComp.inductionOn with
  | pure x => simp
  | query_bind n oa ih =>
    simp only [simulateQ_bind, simulateQ_spec_query, ih]
    rfl

/-- **The fresh-derivation game, its derived inputs forgotten, is the lazy random oracle** after
answering the derivations with fresh draws. -/
theorem map_run_simulateQ_domainImpl {α : Type} (oa : OracleComp (pub.withDerivations X R) α)
    (st : DomainState pub X) :
    (fun z => (z.1, z.2.1)) <$> (simulateQ (domainImpl pub X R) oa).run st =
      (simulateQ pub.romImpl (simulateQ (freshDeriveImpl pub X R) oa)).run st.1 := by
  induction oa using OracleComp.inductionOn generalizing st with
  | pure a => simp
  | query_bind t f ih =>
    rcases t with (n | t) | x
    · have hd : (domainImpl pub X R (.inl (.inl n))).run st =
          (fun u => (u, st)) <$> (unifSpec.query n : ProbComp _) := rfl
      simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind, map_bind, hd,
        bind_map_left]
      simp only [freshDeriveImpl, simulateQ_spec_query, OracleSpec.romImpl]
      rw [roSim.run_apply_inl]
      simp only [bind_map_left]
      exact bind_congr fun u => ih u st
    · have hd : (domainImpl pub X R (.inl (.inr t))).run st =
          (fun z => (z.1, (z.2, st.2))) <$> (pub.randomOracle t).run st.1 := rfl
      simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind, map_bind, hd,
        bind_map_left]
      simp only [freshDeriveImpl, simulateQ_spec_query,
        OracleSpec.romImpl_apply_inr]
      exact bind_congr fun z => ih z.1 (z.2, st.2)
    · have hd : (domainImpl pub X R (.inr x)).run st =
          (fun u => (u, (st.1, insert x st.2))) <$> ($ᵗ R) := rfl
      simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind, map_bind, hd,
        bind_map_left]
      simp only [freshDeriveImpl, OracleSpec.simulateQ_romImpl_liftM_run,
        bind_map_left]
      exact bind_congr fun u => ih u (st.1, insert x st.2)

end Fresh

section Hop

variable {ι : Type} [DecidableEq ι] {hs : OracleSpec ι} [∀ t, SampleableType (hs.Range t)]
  {M S PK SK D R X : Type} [DecidableEq D] [Finite D] [SampleableType R]
  [SampleableType (D → R)]

/-- **The judge in the fresh-derivation game is the judge of a table game**: with the signer a
program of the derivation world, the probability that the judge accepts in the fresh-derivation
game is the winning probability of the signer-swap game over a uniform table, in which the
signer's derivations are fresh draws. -/
theorem prEvent_domainImpl_judge_eq_table {α : Type} (keygen : ProbComp (PK × SK))
    (signer : PK → SK → M → hs.QueryCache →
      OracleComp ((D →ₒ R).withDerivations X R) (S × hs.QueryCache))
    (main : PK → OracleComp ((unifSpec + (hs + (D →ₒ R))) + (M →ₒ S)) α)
    (judge : PK → α → QueryLog (M →ₒ S) → OracleComp (unifSpec + (hs + (D →ₒ R))) Bool) :
    Pr{let keys ← keygen
       let z ← (simulateQ (domainImpl (D →ₒ R) X R)
        (worldRun ((D →ₒ R).withDerivationsLift X R) (signer keys.1 keys.2) (main keys.1)
          (judge keys.1))).run (∅, ∅)}[z.1 = true] =
      Pr{let b ← (do
          let g ← $ᵗ (D → R)
          signerGame keygen
            (fun pk sk m c => simulateQ (unifFwdAnswerImpl (QueryImpl.ofFn g))
              (simulateQ (freshDeriveImpl (D →ₒ R) X R) (signer pk sk m c)))
            (fun pk => simulateQ (tableAnswerCma hs M S g) (main pk))
            (fun pk a log => simulateQ (tableAnswer hs g) (judge pk a log)))}[b = true] := by
  -- Strategy: the table game is the lazy run of the program with fresh derivations
  -- (`signerGame_table_evalDistEq`), which is the fresh-derivation game with its derived inputs
  -- forgotten (`map_run_simulateQ_domainImpl`).
  have h := signerGame_table_evalDistEq (hs := hs) keygen
    (fun pk sk m c => simulateQ (freshDeriveImpl (D →ₒ R) X R) (signer pk sk m c)) main judge
  rw [h.prEvent_eq (fun b => b = true)]
  let _ : MeasurableSpace (PK × SK) := ⊤
  simp only [prEvent_bind_eq_lintegral_of_discrete, prEvent_bind_bind_eq_lintegral_of_discrete]
  refine MeasureTheory.lintegral_congr fun keys => ?_
  have hm := map_run_simulateQ_domainImpl (worldRun ((D →ₒ R).withDerivationsLift X R)
    (signer keys.1 keys.2) (main keys.1) (judge keys.1)) ((∅, ∅) : DomainState (D →ₒ R) X)
  rw [← freshDeriveImpl_comp_withDerivationsLift (D →ₒ R) X R, ← worldRun_simulateQ,
    StateT.run'_eq, ← hm, Functor.map_map, prEvent_map]

end Hop

end Assay.RandomOracle
