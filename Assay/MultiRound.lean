/-
  Assay - machine-checked cryptographic reference specifications
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/hatter6822/Orbcrypt/blob/main/LICENSE
-/

module
public import VCVio.CryptoFoundations.FiatShamir.RoundByRound.Signature
public import VCVio.CryptoFoundations.FiatShamir.RoundByRound.ChainedSignature
public import Assay.Problem.Basic
import VCVio.EvalDist.Monad.Disagreement.Measure

/-!
# Multi-round Fiat–Shamir signatures without signing queries

A multi-round public-coin protocol, given as VCVio's
`RoundByRound.KnowledgeExtractionFamily`, becomes a signature scheme by Fiat–Shamir: the statement
proved is the public key together with the message, and every challenge is the random oracle's
answer at the round, the context before it (which contains the statement) and the prover's
message. This is the shape of VOLE-in-the-head and MPC-in-the-head signatures.

This file bounds forgery without signing queries (EUF-NMA) by a key-recovery problem of the
problem library. The key pair is drawn by a VCVio `GenerableRelation` `hr` for a relation `r`,
`statement pk message` is the protocol's statement for a key and a message, and the protocol's
relation at `statement pk message` implies `r pk`. The forger receives the public key, queries
the random oracle and outputs a message with a proof.

The key-recovery solver is named: `nmaKeyRecovery r statement forger` runs the forger and the
verifier against the lazily sampled random oracle and returns the first candidate witness of the
verifier's walk that satisfies `r` (VCVio's straight-line extractor, `fsExtractionRun`). No
rewinding is needed, so the bound loses no forking factor:
`Pr[forgery] ≤ Pr[the solver recovers a key] + (q + rounds) * ⨆ round, error round`
(`prEvent_nmaExperiment_le`), for a forger making at most `q` random-oracle queries and a
protocol with round-by-round knowledge error `error`.

With signing queries (EUF-CMA), `unforgeableAdvantage_le` signs with a prover `P` on the
generated witness (VCVio's `fsSignatureAlg`). VCVio's `unforgeableAdvantage_fsSignatureAlg_le`
replaces the signer by a simulator `sim` whose transcripts are programmed into the oracle, at a
cost of `qS * ζ + (qS * qH + C(qS, 2) * rounds) * (rounds * β)`, and turns the adversary into the
no-message forger `fsNmaForger`, to which `prEvent_nmaExperiment_le` applies.

## Main definitions

* `Assay.MultiRound.nmaAdversary` — the forger as a Fiat–Shamir adversary on statements.
* `Assay.MultiRound.nmaExperiment` — draw a key pair, run the forger and the verifier.
* `Assay.MultiRound.nmaKeyRecovery` — the key-recovery solver built from the forger.
* `Assay.MultiRound.chainNmaExperiment` — the EUF-NMA experiment with chained hashing.

## Main results

* `Assay.MultiRound.prEvent_nmaExperiment_le` — the EUF-NMA bound.
* `Assay.MultiRound.isQueryBoundP_fsNmaForger` — the no-message forger makes at most the
  adversary's random-oracle queries.
* `Assay.MultiRound.unforgeableAdvantage_le` — the EUF-CMA bound.
* `Assay.MultiRound.prEvent_chainNmaExperiment_le` — the EUF-NMA bound with chained hashing.
* `Assay.MultiRound.unforgeableAdvantage_fsChainSignatureAlg_le` — the EUF-CMA bound with
  chained hashing.

With chained hashing, where each challenge hashes the previous challenge and the round's message
(VCVio's `chainSpec`), `prEvent_chainNmaExperiment_le` reduces the chained experiment to the one
above for the translated forger `chainAdversary ∘ forger`, at the cost of VCVio's collision term
`(q + rounds) * β + (q + rounds)² * (2 * β)`, `β` bounding the probability of each challenge
value. With signing queries, `unforgeableAdvantage_fsChainSignatureAlg_le` applies
`unforgeableAdvantage_le` to VCVio's translated adversary `chainCmaAdversary`, which answers
signing queries with the whole-context signer and makes `qH + qS * rounds` hash queries, and adds
the collision term for `qH + qS * rounds + rounds` chained queries.
-/

@[expose] public section

open OracleSpec OracleComp RoundByRound
open scoped ENNReal

namespace Assay.MultiRound

variable {rounds : ℕ} (games : KnowledgeExtractionFamily rounds) {PK M : Type}
  {r : PK → games.Witness → Bool}

/-- The forger as a Fiat–Shamir adversary: it receives the public key and outputs the statement
of its message together with its proof. -/
def nmaAdversary (statement : PK → M → games.Statement)
    (forger : PK → OracleComp (unifSpec + games.fsSpec) (M × games.FSProof)) (pk : PK) :
    OracleComp (unifSpec + games.fsSpec) (games.Statement × games.FSProof) :=
  (fun out => (statement pk out.1, out.2)) <$> forger pk

variable [DecidableEq games.FSQuery]
  [∀ context message, Decidable (games.rejects context message)]

/-- The EUF-NMA experiment: draw a key pair, run the forger on the public key and the verifier on
its message and proof against the lazily sampled random oracle, and return the verdict. -/
def nmaExperiment (hr : GenerableRelation PK games.Witness r)
    (statement : PK → M → games.Statement)
    (forger : PK → OracleComp (unifSpec + games.fsSpec) (M × games.FSProof)) :
    ProbComp Bool := do
  let (pk, _) ← hr.gen
  let z ← games.fsExtractionRun (nmaAdversary games statement forger pk)
  return z.1.2.1

/-- **The key-recovery solver.** It runs the forger and the verifier against the lazily sampled
random oracle, and returns the first candidate witness of the verifier's walk that satisfies `r`
for the public key, or `default`. -/
def nmaKeyRecovery [Inhabited games.Witness] (r : PK → games.Witness → Bool)
    (statement : PK → M → games.Statement)
    (forger : PK → OracleComp (unifSpec + games.fsSpec) (M × games.FSProof)) (pk : PK) :
    ProbComp games.Witness := do
  let z ← games.fsExtractionRun (nmaAdversary games statement forger pk)
  return (z.1.2.2.find? (r pk ·)).getD default

/-- Every statement the forger's run reaches is the statement of the public key and some
message. -/
theorem exists_eq_statement_of_mem_support (statement : PK → M → games.Statement)
    (forger : PK → OracleComp (unifSpec + games.fsSpec) (M × games.FSProof)) (pk : PK)
    {z : (games.Statement × Bool × List games.Witness) × games.fsSpec.QueryCache}
    (hz : z ∈ support (games.fsExtractionRun (nmaAdversary games statement forger pk))) :
    ∃ m, z.1.1 = statement pk m := by
  simp only [KnowledgeExtractionFamily.fsExtractionRun, nmaAdversary, map_eq_bind_pure_comp,
    bind_assoc, Function.comp, pure_bind, simulateQ_bind, StateT.run_bind,
    mem_support_bind_iff] at hz
  obtain ⟨y, -, w, -, hz⟩ := hz
  simp only [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hz
  exact ⟨y.1.1, by rw [hz]⟩

/-- **EUF-NMA of a multi-round Fiat–Shamir signature, straight-line.** Let the protocol meet the
extensional round-by-round knowledge conditions with error `error`, let its relation at
`statement pk message` imply `r pk`, and let the forger make at most `q` random-oracle queries.
Then the forger succeeds without signing queries with probability at most the success of the
named solver `nmaKeyRecovery r statement forger` on `hr`, plus
`(q + rounds) * ⨆ round, error round`. -/
theorem prEvent_nmaExperiment_le [Inhabited games.Witness]
    (hr : GenerableRelation PK games.Witness r) (statement : PK → M → games.Statement)
    (hrel : ∀ pk m w, games.relation (statement pk m) w → r pk w = true)
    {error : Fin rounds → ℝ≥0∞} (hgames : games.ExtensionalConditions error)
    (forger : PK → OracleComp (unifSpec + games.fsSpec) (M × games.FSProof)) {q : ℕ}
    (hq : ∀ pk, IsQueryBoundP (forger pk) (fun t => t.isRight = true) q) :
    Pr{let b ← nmaExperiment games hr statement forger}[b = true] ≤
      Pr{let b ← hardRelationExperiment hr (nmaKeyRecovery games r statement forger)}[b = true] +
        ((q + rounds : ℕ) : ℝ≥0∞) * ⨆ round, error round := by
  have key := prEvent_bind_le_add_of_disagree (mx := hr.gen) (D := fun _ => False)
    (my := fun p => do
      let z ← games.fsExtractionRun (nmaAdversary games statement forger p.1)
      return z.1.2.1)
    (oc := fun p => do
      let w ← nmaKeyRecovery games r statement forger p.1
      return r p.1 w)
    (q := fun b => b = true) (ε₁ := 0)
    (ε₂ := ((q + rounds : ℕ) : ℝ≥0∞) * ⨆ round, error round) (by simp)
    (fun p _ _ => ?_)
  · simpa [nmaExperiment, hardRelationExperiment] using key
  · have hadv : IsQueryBoundP (nmaAdversary games statement forger p.1)
        (fun t => t.isRight = true) q := by
      simpa [nmaAdversary, map_eq_bind_pure_comp] using
        isQueryBoundP_bind (m := 0) (hq p.1) fun _ _ => by simp
    have hfs := games.prEvent_fsExtractionRun_le_of_extensionalConditions hgames _ hadv
    simp only [nmaKeyRecovery, bind_pure_comp, prEvent_map]
    rw [add_comm]
    refine le_trans (prEvent_mono_of_support _ _
      (fun z => (z.1.2.1 = true ∧ ∀ w ∈ z.1.2.2, ¬ games.relation z.1.1 w) ∨
        r p.1 ((z.1.2.2.find? (r p.1 ·)).getD default) = true) fun z hz hacc => ?_)
      ((prEvent_or_le _ _ _).trans (add_le_add hfs le_rfl))
    by_cases h : ∃ w ∈ z.1.2.2, games.relation z.1.1 w
    · obtain ⟨w, hw, hw'⟩ := h
      obtain ⟨m, hm⟩ := exists_eq_statement_of_mem_support games statement forger p.1 hz
      rw [hm] at hw'
      obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp
        (List.find?_isSome (p := (r p.1 ·)) |>.mpr ⟨w, hw, hrel _ _ _ hw'⟩)
      exact Or.inr (by rw [hv, Option.getD_some]; exact List.find?_some hv)
    · exact Or.inl ⟨hacc, fun w hw hw' => h ⟨w, hw, hw'⟩⟩

omit [∀ context message, Decidable (games.rejects context message)] in
open KnowledgeExtractionFamily in
/-- The no-message forger built from a chosen-message adversary makes at most as many
random-oracle queries as the adversary. -/
theorem isQueryBoundP_fsNmaForger (sim : games.Statement → ProbComp games.FSTranscript)
    (statement : PK → M → games.Statement)
    (main : PK → OracleComp ((unifSpec + games.fsSpec) + (M →ₒ games.FSProof))
      (M × games.FSProof)) (pk : PK) {qS qH : ℕ} (hQ : fsCmaQueryBound (main pk) qS qH) :
    IsQueryBoundP (fsNmaForger sim statement main pk) (fun t => t.isRight = true) qH := by
  rw [fsNmaForger, isQueryBoundP_map_iff]
  refine hQ.2.simulateQ_run_StateT_of_step
    (q := fun t : (unifSpec + games.fsSpec).Domain => t.isRight = true) (fun t s => ?_) _
  rcases t with ((n | q) | msg)
  · simp [fsNmaImpl, isQueryBoundP_map_iff]
  · simp only [fsNmaImpl, StateT.run_mk, ↓reduceIte]
    rcases s.1 q with _ | u
    · simp [isQueryBoundP_map_iff]
    · simp
  · simpa [fsNmaImpl, isQueryBoundP_map_iff] using
      isQueryBoundP_liftM_isRight (hs := games.fsSpec) (sim (statement pk msg))

attribute [local instance] KnowledgeExtractionFamily.fsSpec.sampleable

open KnowledgeExtractionFamily in
/-- **EUF-CMA of a multi-round Fiat–Shamir signature, straight-line.** The scheme signs with the
prover `P` on the generated witness. Let the protocol meet the extensional round-by-round
knowledge conditions with error `error`, let its relation at `statement pk message` imply
`r pk`, and let `statement pk` be injective. Let `sim` simulate `P`'s transcripts within `ζ` on
generated keys, and let the query of each round of `P`'s transcript be a given point with
probability at most `β`. Then an adversary making at most `qS` signing and `qH` random-oracle
queries wins with probability at most the success of the named key-recovery solver
`nmaKeyRecovery r statement (fsNmaForger sim statement adv.main)` on `hr`, plus
`(qH + rounds) * ⨆ round, error round` and
`qS * ζ + (qS * qH + C(qS, 2) * rounds) * (rounds * β)`. -/
theorem unforgeableAdvantage_le [Inhabited games.Witness]
    [∀ round, Inhabited (games.Message round)] [∀ round, Inhabited (games.Challenge round)]
    (hr : GenerableRelation PK games.Witness r) (statement : PK → M → games.Statement)
    (hrel : ∀ pk m w, games.relation (statement pk m) w → r pk w = true)
    {error : Fin rounds → ℝ≥0∞} (hgames : games.ExtensionalConditions error)
    (P : games.FSProver games.Witness) (sim : games.Statement → ProbComp games.FSTranscript)
    {ζ β : ℝ≥0∞}
    (hinj : ∀ pk sk, (pk, sk) ∈ support hr.gen → Function.Injective (statement pk))
    (hsim : ∀ pk sk, (pk, sk) ∈ support hr.gen → ∀ msg,
      letI : MeasurableSpace games.FSTranscript := ⊤;
      measureETVDist (P.honestTranscript (statement pk msg) sk) (sim (statement pk msg)) ≤ ζ)
    (hpoint : ∀ pk sk, (pk, sk) ∈ support hr.gen → ∀ msg (round : Fin rounds)
      (query : games.FSQuery),
      Pr{let tr ← P.honestTranscript (statement pk msg) sk}[
        games.fsPoint (statement pk msg) tr.1.messages tr.2 round = query] ≤ β)
    (adv : SignatureAlg.UnforgeableAdversary (fsSignatureAlg P hr.gen statement))
    {qS qH : ℕ} (hQ : ∀ pk, fsCmaQueryBound (adv.main pk) qS qH) :
    SignatureAlg.unforgeableAdvantage (ProbCompRuntime.rom games.fsSpec) adv ≤
      Pr{let b ← hardRelationExperiment hr
          (nmaKeyRecovery games r statement (fsNmaForger sim statement adv.main))}[b = true] +
        ((qH + rounds : ℕ) : ℝ≥0∞) * (⨆ round, error round) +
        (qS * ζ + (qS * qH + qS.choose 2 * rounds) * (rounds * β)) := by
  refine (unforgeableAdvantage_fsSignatureAlg_le P hr.gen statement sim hinj hsim hpoint adv
    hQ).trans ?_
  gcongr ?_ + _
  rw [← prEvent_eq_evalDist_singleton]
  exact prEvent_nmaExperiment_le games hr statement hrel hgames _
    fun pk => isQueryBoundP_fsNmaForger games sim statement adv.main pk (hQ pk)

/-! ## Chained hashing -/

section chained

/-- The EUF-NMA experiment with chained hashing: draw a key pair, run the forger on the public
key and the verifier on its message and proof against the lazily sampled chained random oracle
(VCVio's `chainSpec`: each challenge hashes the previous challenge and the round's message), and
return the verdict. -/
def chainNmaExperiment [DecidableEq games.ChainQuery] (hr : GenerableRelation PK games.Witness r)
    (statement : PK → M → games.Statement)
    (forger : PK → OracleComp (unifSpec + games.chainSpec) (M × games.FSProof)) :
    ProbComp Bool := do
  let (pk, _) ← hr.gen
  let z ← games.fsChainExtractionRun ((fun out => (statement pk out.1, out.2)) <$> forger pk)
  return z.1.2.1

variable [DecidableEq games.ChainKey] [DecidableEq games.ChainQuery]

/-- **EUF-NMA of a multi-round Fiat–Shamir signature with chained hashing.** Under the
hypotheses of `prEvent_nmaExperiment_le`, when each challenge value has probability at most `β`
and an extended context determines the challenge that extended it, a forger against the chained
random oracle making at most `q` queries succeeds with probability at most the success of the
named solver `nmaKeyRecovery r statement (chainAdversary ∘ forger)` on `hr`, plus
`(q + rounds) * ⨆ round, error round` and the collision term
`(q + rounds) * β + (q + rounds)² * (2 * β)` of VCVio's `prEvent_fsChainExtractionRun_le`. -/
theorem prEvent_chainNmaExperiment_le [Inhabited games.Witness]
    (hr : GenerableRelation PK games.Witness r) (statement : PK → M → games.Statement)
    (hrel : ∀ pk m w, games.relation (statement pk m) w → r pk w = true)
    {error : Fin rounds → ℝ≥0∞} (hgames : games.ExtensionalConditions error) {β : ℝ≥0∞}
    (hchallenge : ∀ (round : Fin rounds) (challenge : games.Challenge round),
      Pr{let u ← games.sampleChallenge round}[u = challenge] ≤ β)
    (hextend : ∀ round context message challenge context' message' challenge',
      games.extend round context message challenge =
        games.extend round context' message' challenge' → challenge = challenge')
    (forger : PK → OracleComp (unifSpec + games.chainSpec) (M × games.FSProof)) {q : ℕ}
    (hq : ∀ pk, IsQueryBoundP (forger pk) (fun t => t.isRight = true) q) :
    Pr{let b ← chainNmaExperiment games hr statement forger}[b = true] ≤
      Pr{let b ← hardRelationExperiment hr
          (nmaKeyRecovery games r statement fun pk => games.chainAdversary (forger pk))}[
            b = true] +
        ((q + rounds : ℕ) : ℝ≥0∞) * (⨆ round, error round) +
        (((q + rounds : ℕ) : ℝ≥0∞) * β +
          ((q + rounds : ℕ) : ℝ≥0∞) * ((q + rounds : ℕ) : ℝ≥0∞) * (2 * β)) := by
  -- Per key, the chained run is the prefix run of the translated forger up to the collision
  -- term; then `prEvent_nmaExperiment_le` applies to the translated forger.
  have key := prEvent_bind_le_add_of_disagree (mx := hr.gen) (D := fun _ => False)
    (my := fun p => do
      let z ← games.fsChainExtractionRun
        ((fun out => (statement p.1 out.1, out.2)) <$> forger p.1)
      return z.1.2.1)
    (oc := fun p => do
      let z ← games.fsExtractionRun
        (nmaAdversary games statement (games.chainAdversary ∘ forger) p.1)
      return z.1.2.1)
    (q := fun b => b = true) (ε₁ := 0)
    (ε₂ := ((q + rounds : ℕ) : ℝ≥0∞) * β +
      ((q + rounds : ℕ) : ℝ≥0∞) * ((q + rounds : ℕ) : ℝ≥0∞) * (2 * β)) (by simp)
    (fun p _ _ => ?_)
  · have hchain : Pr{let b ← chainNmaExperiment games hr statement forger}[b = true] ≤
        Pr{let b ← nmaExperiment games hr statement (games.chainAdversary ∘ forger)}[b = true] +
          (((q + rounds : ℕ) : ℝ≥0∞) * β +
            ((q + rounds : ℕ) : ℝ≥0∞) * ((q + rounds : ℕ) : ℝ≥0∞) * (2 * β)) := by
      simpa [chainNmaExperiment, nmaExperiment] using key
    exact hchain.trans (add_le_add_left (prEvent_nmaExperiment_le games hr statement hrel hgames
      _ fun pk => games.isQueryBoundP_chainAdversary _ (hq pk)) _)
  · have hadv : IsQueryBoundP ((fun out => (statement p.1 out.1, out.2)) <$> forger p.1)
        (fun t => t.isRight = true) q := by
      simpa [map_eq_bind_pure_comp] using
        isQueryBoundP_bind (m := 0) (hq p.1) fun _ _ => by simp
    have hmap : games.chainAdversary ((fun out => (statement p.1 out.1, out.2)) <$> forger p.1) =
        nmaAdversary games statement (games.chainAdversary ∘ forger) p.1 := by
      simp [KnowledgeExtractionFamily.chainAdversary, nmaAdversary, simulateQ_map,
        StateT.run_map, Functor.map_map]
    simp only [bind_pure_comp, prEvent_map]
    rw [← hmap]
    exact games.prEvent_fsChainExtractionRun_le hchallenge hextend _ hadv
      fun x => x.2.1 = true

attribute [local instance] KnowledgeExtractionFamily.chainSpec.sampleable

omit [DecidableEq games.FSQuery] in
open KnowledgeExtractionFamily in
/-- **EUF-CMA of a multi-round Fiat–Shamir signature with chained hashing.** The scheme
`fsChainSignatureAlg` signs with the prover `P` on the generated witness and hashes each
challenge from the previous challenge and the round's message. Under the hypotheses of
`unforgeableAdvantage_le`, when each challenge value has probability at most `δ` and an extended
context determines the challenge that extended it, an adversary making at most `qS` signing and
`qH` chained random-oracle queries wins with probability at most the bound of
`unforgeableAdvantage_le` for VCVio's translated adversary `chainCmaAdversary` (which makes
`qH + qS * rounds` prefix queries), plus VCVio's collision term for
`Q = qH + qS * rounds + rounds` chained queries, `Q * δ + Q² * (2 * δ)`. -/
theorem unforgeableAdvantage_fsChainSignatureAlg_le [Inhabited games.Witness]
    [∀ round, Inhabited (games.Message round)] [∀ round, Inhabited (games.Challenge round)]
    [DecidableEq games.FSQuery]
    (hr : GenerableRelation PK games.Witness r) (statement : PK → M → games.Statement)
    (hrel : ∀ pk m w, games.relation (statement pk m) w → r pk w = true)
    {error : Fin rounds → ℝ≥0∞} (hgames : games.ExtensionalConditions error)
    (P : games.FSProver games.Witness) (sim : games.Statement → ProbComp games.FSTranscript)
    {ζ β δ : ℝ≥0∞}
    (hinj : ∀ pk sk, (pk, sk) ∈ support hr.gen → Function.Injective (statement pk))
    (hsim : ∀ pk sk, (pk, sk) ∈ support hr.gen → ∀ msg,
      letI : MeasurableSpace games.FSTranscript := ⊤;
      measureETVDist (P.honestTranscript (statement pk msg) sk) (sim (statement pk msg)) ≤ ζ)
    (hpoint : ∀ pk sk, (pk, sk) ∈ support hr.gen → ∀ msg (round : Fin rounds)
      (query : games.FSQuery),
      Pr{let tr ← P.honestTranscript (statement pk msg) sk}[
        games.fsPoint (statement pk msg) tr.1.messages tr.2 round = query] ≤ β)
    (hchallenge : ∀ (round : Fin rounds) (challenge : games.Challenge round),
      Pr{let u ← games.sampleChallenge round}[u = challenge] ≤ δ)
    (hextend : ∀ round context message challenge context' message' challenge',
      games.extend round context message challenge =
        games.extend round context' message' challenge' → challenge = challenge')
    (adv : SignatureAlg.UnforgeableAdversary (fsChainSignatureAlg P hr.gen statement))
    {qS qH : ℕ}
    (hH : ∀ pk, (adv.main pk).IsQueryBoundP
      (SignatureAlg.IsHashQuery (hs := games.chainSpec) (M := M) (S := games.FSProof)) qH)
    (hS : ∀ pk, (adv.main pk).IsQueryBoundP
      (SignatureAlg.IsSignQuery (hs := games.chainSpec) (M := M) (S := games.FSProof)) qS) :
    SignatureAlg.unforgeableAdvantage (ProbCompRuntime.rom games.chainSpec) adv ≤
      Pr{let b ← hardRelationExperiment hr
          (nmaKeyRecovery games r statement
            (fsNmaForger sim statement (chainCmaAdversary P hr.gen statement adv).main))}[
              b = true] +
        ((qH + qS * rounds + rounds : ℕ) : ℝ≥0∞) * (⨆ round, error round) +
        (qS * ζ + (qS * ((qH + qS * rounds : ℕ) : ℝ≥0∞) + qS.choose 2 * rounds) *
          (rounds * β)) +
        (((qH + qS * rounds + rounds : ℕ) : ℝ≥0∞) * δ +
          ((qH + qS * rounds + rounds : ℕ) : ℝ≥0∞) * ((qH + qS * rounds + rounds : ℕ) : ℝ≥0∞) *
            (2 * δ)) :=
  (unforgeableAdvantage_fsChainSignatureAlg_le_chainCmaAdversary hchallenge hextend P hr.gen
    statement adv hH hS).trans (add_le_add_left (unforgeableAdvantage_le games hr statement hrel
      hgames P sim hinj hsim hpoint _
        fun pk => fsCmaQueryBound_chainCmaAdversary P hr.gen statement adv hH hS pk) _)

end chained

end Assay.MultiRound
