/-
  Assay - machine-checked cryptographic reference specifications
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/hatter6822/Orbcrypt/blob/main/LICENSE
-/

module
public import Assay.RandomOracle.StatefulCma
public import VCVio.CryptoFoundations.SignatureAlg
public import VCVio.OracleComp.QueryTracking.RandomOracle.Simulation
public import VCVio.OracleComp.QueryTracking.RandomOracle.Tape

/-!
# The chosen-message game in the random-oracle model, as a stateful run

VCVio's chosen-message experiment (`SignatureAlg.unforgeableExperiment`) wraps the adversary's
signing queries in a logging signing oracle and then answers every hash query from a lazy random
oracle. For game hops it is easier to have one stateful handler: `Assay.RandomOracle.cmaImpl`
answers the hash queries from the random oracle's cache and each signing query by a computation
`signer` from the cache, logging the message and its signature. `cmaExperiment` draws the keys,
runs the adversary against it, verifies the forgery against the final cache and checks that its
message was never signed.

It is the game of `Assay.RandomOracle.cmaImplOn` on the handler `hs.romImpl`
(`cmaImpl_eq_cmaImplOn`, `cmaExperiment_eq_cmaExperimentOn`).

`unforgeableAdvantage_eq_cmaExperiment`: for any signature scheme on the random oracle `hs` with
keys from a probabilistic computation, the chosen-message advantage is the probability that
`cmaExperiment` with the scheme's own signer (`realSigner`) returns `true`.

## Main definitions

* `Assay.RandomOracle.cmaImpl` — the chosen-message game's oracles, signing by a given signer.
* `Assay.RandomOracle.cmaExperiment` — the chosen-message experiment with that handler.
* `Assay.RandomOracle.realSigner` — the scheme's signing algorithm against the random oracle.
-/

@[expose] public section

open OracleComp OracleSpec

namespace Assay.RandomOracle

variable {ι : Type} [DecidableEq ι] {hs : OracleSpec ι} [∀ t, SampleableType (hs.Range t)]
  {M PK SK S : Type}

variable (hs M S) in
/-- The state of the chosen-message game: the random oracle's cache and the log of signing
queries. -/
abbrev CmaState : Type := hs.QueryCache × QueryLog (M →ₒ S)

variable (M S) in
/-- The random oracle and uniform sampling of the chosen-message game. -/
def cmaOracleImpl : QueryImpl (unifSpec + hs) (StateT (CmaState hs M S) ProbComp) :=
  ⟨fun t => StateT.mk fun s => (fun z => (z.1, (z.2, s.2))) <$> (hs.romImpl t).run s.1⟩

/-- Signing queries answered by a computation `signer` from the cache, and logged. -/
def cmaSignImpl (signer : M → hs.QueryCache → ProbComp (S × hs.QueryCache)) :
    QueryImpl (M →ₒ S) (StateT (CmaState hs M S) ProbComp) :=
  ⟨fun msg => StateT.mk fun s =>
    (fun z => (z.1, (z.2, s.2 ++ [⟨msg, z.1⟩]))) <$> signer msg s.1⟩

/-- The chosen-message game's oracles, with signing queries answered by `signer`. -/
def cmaImpl (signer : M → hs.QueryCache → ProbComp (S × hs.QueryCache)) :
    QueryImpl ((unifSpec + hs) + (M →ₒ S)) (StateT (CmaState hs M S) ProbComp) :=
  cmaOracleImpl (hs := hs) M S + cmaSignImpl signer

open scoped Classical in
/-- **The chosen-message experiment**, with signing queries answered by `signer`: keys from
`keygen`, the adversary `main` against the random oracle and the signer, then the verifier on
its forgery against the final cache. It returns whether the forgery verifies on a message never
signed. -/
noncomputable def cmaExperiment (keygen : ProbComp (PK × SK))
    (verify : PK → M → S → OracleComp (unifSpec + hs) Bool)
    (signer : PK → SK → M → hs.QueryCache → ProbComp (S × hs.QueryCache))
    (main : PK → OracleComp ((unifSpec + hs) + (M →ₒ S)) (M × S)) : ProbComp Bool := do
  let (pk, sk) ← keygen
  let z ← (simulateQ (cmaImpl (signer pk sk)) (main pk)).run (∅, [])
  let verified ← (simulateQ hs.romImpl (verify pk z.1.1 z.1.2)).run' z.2.1
  return (!z.2.2.wasQueried z.1.1 && verified)

/-- The random-oracle game is the game on the handler `hs.romImpl`. -/
theorem cmaImpl_eq_cmaImplOn (signer : M → hs.QueryCache → ProbComp (S × hs.QueryCache)) :
    cmaImpl signer = cmaImplOn hs.romImpl signer := rfl

/-- The random-oracle experiment is the experiment on the handler `hs.romImpl` from the empty
cache. -/
theorem cmaExperiment_eq_cmaExperimentOn (keygen : ProbComp (PK × SK))
    (verify : PK → M → S → OracleComp (unifSpec + hs) Bool)
    (signer : PK → SK → M → hs.QueryCache → ProbComp (S × hs.QueryCache))
    (main : PK → OracleComp ((unifSpec + hs) + (M →ₒ S)) (M × S)) :
    cmaExperiment keygen verify signer main =
      cmaExperimentOn hs.romImpl ∅ keygen verify signer main := rfl

/-- **The signer-swap game**: keys from `keygen`, the adversary `main` against the random oracle
and the signer, then `judge`, with oracle access to the same random oracle, on the adversary's
output and the log of signing queries. Comparing it for two signers states that `(main, judge)`
cannot tell them apart. -/
noncomputable def signerGame {α : Type} (keygen : ProbComp (PK × SK))
    (signer : PK → SK → M → hs.QueryCache → ProbComp (S × hs.QueryCache))
    (main : PK → OracleComp ((unifSpec + hs) + (M →ₒ S)) α)
    (judge : PK → α → QueryLog (M →ₒ S) → OracleComp (unifSpec + hs) Bool) : ProbComp Bool := do
  let (pk, sk) ← keygen
  let z ← (simulateQ (cmaImpl (signer pk sk)) (main pk)).run (∅, [])
  (simulateQ hs.romImpl (judge pk z.1 z.2.2)).run' z.2.1

open scoped Classical in
/-- The judge of the chosen-message experiment: the forgery verifies, on a message never
signed. -/
noncomputable def forgeryJudge (verify : PK → M → S → OracleComp (unifSpec + hs) Bool) (pk : PK)
    (z : M × S) (log : QueryLog (M →ₒ S)) : OracleComp (unifSpec + hs) Bool := do
  let verified ← verify pk z.1 z.2
  return (!log.wasQueried z.1 && verified)

/-- **The chosen-message experiment is the signer-swap game with the forgery judge.** -/
theorem cmaExperiment_eq_signerGame (keygen : ProbComp (PK × SK))
    (verify : PK → M → S → OracleComp (unifSpec + hs) Bool)
    (signer : PK → SK → M → hs.QueryCache → ProbComp (S × hs.QueryCache))
    (main : PK → OracleComp ((unifSpec + hs) + (M →ₒ S)) (M × S)) :
    cmaExperiment keygen verify signer main =
      signerGame keygen signer main (forgeryJudge verify) := by
  simp [cmaExperiment, signerGame, forgeryJudge, StateT.run'_eq]

/-- The scheme's signing algorithm, run against the random oracle from a cache. -/
def realSigner (sign : PK → SK → M → OracleComp (unifSpec + hs) S) (pk : PK) (sk : SK) (msg : M)
    (cache : hs.QueryCache) : ProbComp (S × hs.QueryCache) :=
  (simulateQ hs.romImpl (sign pk sk msg)).run cache

/-- The scheme's signer against the random oracle is its signer on the handler `hs.romImpl`. -/
theorem realSigner_eq_realSignerOn (sign : PK → SK → M → OracleComp (unifSpec + hs) S) :
    realSigner sign = realSignerOn hs.romImpl sign := rfl

/-- Running the signing-oracle wrapper of a scheme against the random oracle is running the
adversary against `cmaImpl` with the scheme's signer, the log appended to `log`. -/
theorem run_simulateQ_romImpl_runWithSigningOracle
    (alg : SignatureAlg (OracleComp (unifSpec + hs)) M PK SK S) (pk : PK) (sk : SK) {α : Type}
    (oa : OracleComp ((unifSpec + hs) + (M →ₒ S)) α) (cache : hs.QueryCache)
    (log : QueryLog (M →ₒ S)) :
    (fun z => (z.1.1, (z.2, log ++ z.1.2))) <$> (simulateQ hs.romImpl
        (alg.runWithSigningOracle pk sk oa)).run cache =
      (simulateQ (cmaImpl (realSigner alg.sign pk sk)) oa).run (cache, log) := by
  induction oa using OracleComp.inductionOn generalizing cache log with
  | pure x => simp [SignatureAlg.runWithSigningOracle]
  | query_bind t k ih =>
    rw [SignatureAlg.runWithSigningOracle, simulateQ_bind, simulateQ_spec_query, simulateQ_bind,
      simulateQ_spec_query, StateT.run_bind]
    rcases t with t | msg
    · simp only [QueryImpl.add_apply_inl, WriterT.run_bind', SignatureAlg.signingOracle,
        QueryImpl.passthrough_add, QueryImpl.liftTarget_apply, QueryImpl.id'_apply,
        WriterT.run_monadLift', simulateQ_bind, simulateQ_map, StateT.run_bind, StateT.run_map,
        bind_map_left, map_bind, cmaImpl, cmaOracleImpl, StateT.run_mk, simulateQ_spec_query,
        Functor.map_map]
      refine bind_congr fun a => ?_
      have h := ih a.1 a.2 log
      simp only [cmaImpl, cmaOracleImpl, SignatureAlg.runWithSigningOracle,
        SignatureAlg.signingOracle, QueryImpl.passthrough_add] at h
      rw [← h]
      congr 1
    · simp only [QueryImpl.add_apply_inr, WriterT.run_bind', SignatureAlg.signingOracle,
        QueryImpl.passthrough_add, QueryImpl.withLogging_apply, simulateQ_bind, simulateQ_map,
        StateT.run_bind, StateT.run_map, bind_map_left, map_bind, cmaImpl, cmaSignImpl,
        StateT.run_mk, Functor.map_map, realSigner]
      have hlift : ∀ {β : Type} (x : OracleComp (unifSpec + hs) β),
          (liftM x : WriterT (QueryLog (M →ₒ S)) (OracleComp (unifSpec + hs)) β).run =
            (·, ∅) <$> x := fun _ => rfl
      have htell : ∀ w : QueryLog (M →ₒ S),
          (tell w : WriterT (QueryLog (M →ₒ S)) (OracleComp (unifSpec + hs)) Unit).run =
            pure ((), w) := fun _ => rfl
      simp only [hlift, htell, WriterT.run_pure', simulateQ_map, simulateQ_pure, StateT.run_map,
        StateT.run_pure, bind_map_left, map_pure, pure_bind, bind_assoc]
      refine bind_congr fun a => ?_
      have h := ih a.1 a.2 (log ++ [⟨msg, a.1⟩])
      simp only [cmaImpl, cmaSignImpl, realSigner, SignatureAlg.runWithSigningOracle,
        SignatureAlg.signingOracle, QueryImpl.passthrough_add] at h
      rw [← h]
      congr 1
      funext z
      simp [List.append_assoc]

/-- **The chosen-message advantage is `cmaExperiment` with the scheme's signer**, for any
signature scheme on the random oracle `hs` whose keys come from a probabilistic computation. -/
theorem unforgeableAdvantage_eq_cmaExperiment
    (alg : SignatureAlg (OracleComp (unifSpec + hs)) M PK SK S) (keygen : ProbComp (PK × SK))
    (hkeygen : alg.keygen = liftM keygen) (adv : SignatureAlg.UnforgeableAdversary alg) :
    SignatureAlg.unforgeableAdvantage (ProbCompRuntime.rom hs) adv =
      𝒟[cmaExperiment keygen alg.verify (realSigner alg.sign) adv.main] {true} := by
  rw [SignatureAlg.unforgeableAdvantage, ProbCompRuntime.rom_evalDist]
  congr 2
  simp only [SignatureAlg.unforgeableExperiment, cmaExperiment, simulateQ_bind,
    StateT.run'_eq, StateT.run_bind, map_bind, hkeygen]
  simp only [simulateQ_romImpl_liftM_run, bind_map_left]
  refine bind_congr fun keys => ?_
  rw [← run_simulateQ_romImpl_runWithSigningOracle alg keys.1 keys.2 _ ∅ [], bind_map_left]
  refine bind_congr fun z => ?_
  simp

end Assay.RandomOracle

/-! ## Drawing ahead of time -/

namespace Assay.RandomOracle

variable {ι : Type} {spec : OracleSpec ι} {σ V : Type} [SampleableType V]

/-- A handler that answers the queries satisfying `draws` by drawing a uniform `r : V` and
running `use t r`, and the others by `impl`. -/
noncomputable def drawImpl (impl : QueryImpl spec (StateT σ ProbComp)) (draws : ι → Bool)
    (use : (t : ι) → V → StateT σ ProbComp (spec.Range t)) : QueryImpl spec (StateT σ ProbComp) :=
  ⟨fun t => if draws t then do
      let r ← liftM ($ᵗ V : ProbComp V)
      use t r
    else impl t⟩

/-- The same handler with its draws taken in order off a tape supplied ahead of time, drawing
uniformly once the tape runs out. -/
noncomputable def tapeDrawImpl (impl : QueryImpl spec (StateT σ ProbComp)) (draws : ι → Bool)
    (use : (t : ι) → V → StateT σ ProbComp (spec.Range t)) :
    QueryImpl spec (StateT (σ × List V) ProbComp) :=
  ⟨fun t => StateT.mk fun s =>
    if draws t then
      match s.2 with
      | r :: l => (fun z => (z.1, (z.2, l))) <$> (use t r).run s.1
      | [] => do
        let r ← ($ᵗ V : ProbComp V)
        (fun z => (z.1, (z.2, []))) <$> (use t r).run s.1
    else (fun z => (z.1, (z.2, s.2))) <$> (impl t).run s.1⟩

/-- A drawing query draws a fresh value and uses it. -/
theorem drawImpl_run_pos (impl : QueryImpl spec (StateT σ ProbComp)) (draws : ι → Bool)
    (use : (t : ι) → V → StateT σ ProbComp (spec.Range t)) {t : ι} (ht : draws t = true)
    (s : σ) :
    ((drawImpl impl draws use) t).run s = (do
      let r ← ($ᵗ V : ProbComp V)
      (use t r).run s) := by
  simp [drawImpl, ht]

/-- A query that draws nothing is `impl`'s. -/
theorem drawImpl_run_neg (impl : QueryImpl spec (StateT σ ProbComp)) (draws : ι → Bool)
    (use : (t : ι) → V → StateT σ ProbComp (spec.Range t)) {t : ι} (ht : draws t = false)
    (s : σ) : ((drawImpl impl draws use) t).run s = (impl t).run s := by
  simp [drawImpl, ht]

/-- A drawing query with a nonempty tape uses the tape's next value. -/
theorem tapeDrawImpl_run_cons (impl : QueryImpl spec (StateT σ ProbComp)) (draws : ι → Bool)
    (use : (t : ι) → V → StateT σ ProbComp (spec.Range t)) {t : ι} (ht : draws t = true)
    (s : σ) (r : V) (l : List V) :
    ((tapeDrawImpl impl draws use) t).run (s, r :: l) =
      (fun z => (z.1, (z.2, l))) <$> (use t r).run s := by
  simp [tapeDrawImpl, ht]

/-- A drawing query with an empty tape draws a fresh value. -/
theorem tapeDrawImpl_run_nil (impl : QueryImpl spec (StateT σ ProbComp)) (draws : ι → Bool)
    (use : (t : ι) → V → StateT σ ProbComp (spec.Range t)) {t : ι} (ht : draws t = true)
    (s : σ) :
    ((tapeDrawImpl impl draws use) t).run (s, []) = (do
      let r ← ($ᵗ V : ProbComp V)
      (fun z => (z.1, (z.2, ([] : List V)))) <$> (use t r).run s) := by
  simp [tapeDrawImpl, ht]

/-- A query that draws nothing is `impl`'s, the tape kept. -/
theorem tapeDrawImpl_run_neg (impl : QueryImpl spec (StateT σ ProbComp)) (draws : ι → Bool)
    (use : (t : ι) → V → StateT σ ProbComp (spec.Range t)) {t : ι} (ht : draws t = false)
    (s : σ) (l : List V) :
    ((tapeDrawImpl impl draws use) t).run (s, l) = (fun z => (z.1, (z.2, l))) <$> (impl t).run s := by
  simp [tapeDrawImpl, ht]

/-- **Drawing ahead of time.** Running `oa` with fresh draws has the same joint law of output and
state as drawing a tape of `m` independent uniform values first and taking the draws off it in
order. -/
theorem evalDist_run_drawImpl_eq_tapeList (impl : QueryImpl spec (StateT σ ProbComp))
    (draws : ι → Bool) (use : (t : ι) → V → StateT σ ProbComp (spec.Range t)) {α : Type}
    (oa : OracleComp spec α) (s : σ) (m : ℕ) :
    letI : MeasurableSpace (α × σ) := ⊤
    𝒟[(simulateQ (drawImpl impl draws use) oa).run s] =
      𝒟[(do let l ← AnswerTape.tapeList V m
            let z ← (simulateQ (tapeDrawImpl impl draws use) oa).run (s, l)
            return (z.1, z.2.1))] := by
  -- By induction on `oa`: a drawing query takes the tape's head, drawn first instead of at the
  -- query; another query's own randomness commutes with drawing the tape.
  let _ : MeasurableSpace (α × σ) := ⊤
  let _ : MeasurableSpace V := ⊤
  let _ : MeasurableSpace (List V) := ⊤
  induction oa using OracleComp.inductionOn generalizing s m with
  | pure x =>
    simp only [simulateQ_pure, StateT.run_pure, pure_bind]
    rw [_root_.evalDist_bind_const, MeasureTheory.measure_univ, one_smul]
  | query_bind t k ih =>
    simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind]
    cases ht : draws t
    · rw [drawImpl_run_neg impl draws use ht]
      simp only [tapeDrawImpl_run_neg impl draws use ht, bind_map_left, bind_assoc]
      rw [OracleComp.evalDist_bind_bind_swap]
      exact OracleComp.evalDist_bind_congr_of_support _ _ _ fun z _ => ih z.1 z.2 m
    · rw [drawImpl_run_pos impl draws use ht]
      cases m with
      | zero =>
        simp only [AnswerTape.tapeList_zero, pure_bind, tapeDrawImpl_run_nil impl draws use ht,
          bind_assoc, bind_map_left]
        refine OracleComp.evalDist_bind_congr_of_support _ _ _ fun r _ => ?_
        refine OracleComp.evalDist_bind_congr_of_support _ _ _ fun z _ => ?_
        simpa only [AnswerTape.tapeList_zero, pure_bind] using ih z.1 z.2 0
      | succ m' =>
        simp only [AnswerTape.tapeList_succ, bind_assoc, pure_bind,
          tapeDrawImpl_run_cons impl draws use ht, bind_map_left]
        refine OracleComp.evalDist_bind_congr_of_support _ _ _ fun r _ => ?_
        rw [OracleComp.evalDist_bind_bind_swap]
        exact OracleComp.evalDist_bind_congr_of_support _ _ _ fun z _ => ih z.1 z.2 m'

end Assay.RandomOracle
