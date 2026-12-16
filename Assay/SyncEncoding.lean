/-
  Assay - machine-checked cryptographic reference specifications
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/hatter6822/Orbcrypt/blob/main/LICENSE
-/

module

public import VCVio.CryptoFoundations.SyncSignatureAlg.Unforgeability

/-!
# Encoded synchronized signature schemes

A synchronized signature scheme `wire` encodes a scheme `alg` when its key generation encodes the
public key of `alg`, its signing encodes the signature of `alg` at the signed epoch, and every
signature it accepts under an encoded public key is the encoding of a signature that `alg`
accepts. `reduce` turns an adversary against `wire` into one against `alg`: it runs the wire
adversary on the encoded public key, answers each signing query with one signing query of `alg`
whose answer it encodes, and reads the forgery back. Its strong-unforgeability advantage is at
least the wire adversary's (`strongUnforgeableAdvantage_le_reduce`), under every runtime, and it
makes the same signing queries (`signingQueryBound_reduce`).
-/

@[expose] public section

namespace Assay.SyncEncoding

open OracleSpec OracleComp SyncSignatureAlg

variable {ι : Type} {spec : OracleSpec ι} {M PK SK S E WPK Raw : Type}

/-- The history of `wire` that corresponds to a history of `alg`: every answer encoded at its
epoch. -/
def encodeHistory (encode : E → S → Raw) (history : History E M S) : History E M Raw :=
  fun e => (history e).map fun entry => (entry.1, entry.2.map (encode e))

/-- The encoding of the empty history is empty. -/
@[simp] theorem encodeHistory_emptyHistory (encode : E → S → Raw) :
    encodeHistory encode (emptyHistory : History E M S) = emptyHistory := rfl

/-- An epoch is unused in the encoded history exactly when it is unused in the history. -/
theorem encodeHistory_eq_none (encode : E → S → Raw) (history : History E M S) (e : E) :
    encodeHistory encode history e = none ↔ history e = none := by
  -- `encodeHistory` maps the entry at `e`, and `Option.map` is `none` exactly on `none`.
  simp [encodeHistory]

/-- Recording an answer and then encoding is encoding and then recording the encoded answer. -/
theorem encodeHistory_record [DecidableEq E] (encode : E → S → Raw) (history : History E M S)
    (e : E) (msg : M) (answer : Option S) :
    encodeHistory encode (record history e msg answer) =
      record (encodeHistory encode history) e msg (answer.map (encode e)) := by
  -- Pointwise: `record` updates an unused epoch and leaves a used one, and by
  -- `encodeHistory_eq_none` the epoch is used in both histories or in neither.
  funext e'
  by_cases hused : history e = none
  · have hw : encodeHistory encode history e = none := (encodeHistory_eq_none _ _ _).2 hused
    rw [record_eq_update _ _ _ _ hused, record_eq_update _ _ _ _ hw]
    by_cases he : e' = e
    · subst he; simp [encodeHistory, Function.update]
    · simp [encodeHistory, Function.update, he]
  · have hw : encodeHistory encode history e ≠ none := by
      rwa [Ne, encodeHistory_eq_none]
    rw [record_used _ _ _ _ hused, record_used _ _ _ _ hw]

/-- Updating an epoch and then encoding is encoding and then updating with the encoded entry. -/
theorem encodeHistory_update [DecidableEq E] (encode : E → S → Raw) (history : History E M S)
    (e : E) (msg : M) (answer : Option S) :
    encodeHistory encode (Function.update history e (some (msg, answer))) =
      Function.update (encodeHistory encode history) e (some (msg, answer.map (encode e))) := by
  -- Pointwise, splitting on whether the epoch is the updated one.
  funext e'
  by_cases he : e' = e
  · subst he; simp [encodeHistory, Function.update]
  · simp [encodeHistory, Function.update, he]

/-- Answer the queries of a wire adversary with queries of an adversary against `alg`: ambient
queries pass through, and a signing query at epoch `e` becomes the same signing query of `alg`,
whose answer is encoded at `e`. -/
@[simps] def signingImpl (encode : E → S → Raw) :
    QueryImpl (spec + signingSpec E M Raw) (OracleComp (spec + signingSpec E M S)) where
  toFun
  | .inl t => (query (spec := spec + signingSpec E M S) (.inl t) : OracleComp _ (spec.Range t))
  | .inr q => Option.map (encode q.1) <$>
      (query (spec := spec + signingSpec E M S) (.inr q) : OracleComp _ (Option S))

/-- The adversary against `alg` built from a wire adversary: it runs the wire adversary on the
encoded public key through `signingImpl` and reads its forged signature back with `read`. -/
def reduce (encodePK : PK → WPK) (encode : E → S → Raw) (read : E → Raw → S)
    (adv : UnforgeableAdversary spec WPK E M Raw) : UnforgeableAdversary spec PK E M S where
  forge pk := (fun f => (f.1, f.2.1, read f.1 f.2.2)) <$>
    simulateQ (signingImpl encode) (adv.forge (encodePK pk))

variable (alg : SyncSignatureAlg (OracleComp spec) M PK SK S E)
  (wire : SyncSignatureAlg (OracleComp spec) M WPK SK Raw E)

/-- Running a wire program against `wire`'s signing oracle from the encoded history is running it
through `signingImpl` against `alg`'s signing oracle and encoding the final history. -/
theorem runWithSigningOracle_signingImpl [DecidableEq E] (encode : E → S → Raw)
    (hsign : ∀ sk e msg, wire.sign sk e msg = Option.map (encode e) <$> alg.sign sk e msg)
    (sk : SK) {α : Type} (oa : OracleComp (spec + signingSpec E M Raw) α)
    (history : History E M S) :
    wire.runWithSigningOracle sk oa (encodeHistory encode history) =
      (fun z => (z.1, encodeHistory encode z.2)) <$>
        alg.runWithSigningOracle sk (simulateQ (signingImpl encode) oa) history := by
  -- Induction on the program. An ambient query passes through both sides; a signing query is
  -- answered by the kernels of `wire` and `alg`, whose answers and new histories correspond by
  -- `hsign` and `encodeHistory_update`.
  induction oa using OracleComp.inductionOn generalizing history with
  | pure a => simp [runWithSigningOracle, runWithSigningKernel]
  | query_bind t k ih =>
    simp only [runWithSigningOracle, runWithSigningKernel] at ih ⊢
    rw [simulateQ_bind, simulateQ_bind, simulateQ_bind, StateT.run_bind, StateT.run_bind]
    cases t with
    | inl t =>
      simp only [OracleSpec.passthrough, QueryImpl.passthrough_add] at ih
      simp [OracleSpec.passthrough, QueryImpl.passthrough_add, ih]
    | inr q =>
      obtain ⟨e, msg⟩ := q
      simp only [OracleSpec.passthrough, QueryImpl.passthrough_add] at ih
      cases hused : history e with
      | some entry =>
        have hw : encodeHistory encode history e = some (entry.1, entry.2.map (encode e)) := by
          simp [encodeHistory, hused]
        have h1 : ((signingKernelOracle (wire.sign sk)) (e, msg)).run
            (encodeHistory encode history) = pure (none, encodeHistory encode history) :=
          signingKernelOracle_used _ _ e msg entry.1 _ hw
        have h2 : ((signingKernelOracle (alg.sign sk)) (e, msg)).run history =
            pure (none, history) := signingKernelOracle_used _ _ e msg entry.1 _ hused
        simp [OracleSpec.passthrough, QueryImpl.passthrough_add, h1, h2, ih]
      | none =>
        have hw : encodeHistory encode history e = none := by simp [encodeHistory, hused]
        have h1 : ((signingKernelOracle (wire.sign sk)) (e, msg)).run
            (encodeHistory encode history) = (do
              let answer ← wire.sign sk e msg
              pure (answer, Function.update (encodeHistory encode history) e
                (some (msg, answer)))) :=
          signingKernelOracle_unused _ _ e msg hw
        have h2 : ((signingKernelOracle (alg.sign sk)) (e, msg)).run history = (do
              let answer ← alg.sign sk e msg
              pure (answer, Function.update history e (some (msg, answer)))) :=
          signingKernelOracle_unused _ _ e msg hused
        simp only [OracleSpec.passthrough, QueryImpl.passthrough_add] at h1 h2 ⊢
        simp [h1, h2, hsign]
        refine bind_congr fun a => ?_
        have := ih (Option.map (encode e) a) (Function.update history e (some (msg, a)))
        rwa [encodeHistory_update] at this

/-- A strong forgery against `wire` under an encoded public key, read back, is a strong forgery
against `alg`. -/
theorem strongValid_reduce [DecidableEq M] [DecidableEq S] [DecidableEq Raw]
    (encodePK : PK → WPK) (encode : E → S → Raw) (read : E → Raw → S)
    (hverify : ∀ pk e msg raw, wire.verify (encodePK pk) e msg raw = true →
      raw = encode e (read e raw) ∧ alg.verify pk e msg (read e raw) = true)
    (pk : PK) (forgery : Forgery E M Raw) (history : History E M S)
    (h : wire.strongValid (encodePK pk, forgery, encodeHistory encode history) = true) :
    alg.strongValid (pk, (forgery.1, forgery.2.1, read forgery.1 forgery.2.2), history) =
      true := by
  -- `hverify` reads the accepted wire signature back to one `alg` accepts, and it is fresh in
  -- `history` because its encoding is fresh in the encoded history.
  obtain ⟨e, msg, raw⟩ := forgery
  simp only [strongValid, strongFresh, Bool.and_eq_true, decide_eq_true_eq] at h ⊢
  obtain ⟨hraw, hv⟩ := hverify pk e msg raw h.1
  refine ⟨hv, fun hentry => h.2 ?_⟩
  simp only [encodeHistory, hentry, Option.map_some]
  rw [← hraw]

/-- The SUF-CMA advantage of a wire adversary is at most that of `reduce` against `alg`, under
every runtime. -/
theorem strongUnforgeableAdvantage_le_reduce [DecidableEq E] [DecidableEq M] [DecidableEq S]
    [DecidableEq Raw] (encodePK : PK → WPK) (encode : E → S → Raw) (read : E → Raw → S)
    (hkeygen : wire.keygen = (fun keys => (encodePK keys.1, keys.2)) <$> alg.keygen)
    (hsign : ∀ sk e msg, wire.sign sk e msg = Option.map (encode e) <$> alg.sign sk e msg)
    (hverify : ∀ pk e msg raw, wire.verify (encodePK pk) e msg raw = true →
      raw = encode e (read e raw) ∧ alg.verify pk e msg (read e raw) = true)
    (runtime : ProbCompRuntime (OracleComp spec))
    (adv : UnforgeableAdversary spec WPK E M Raw) :
    wire.strongUnforgeableAdvantage runtime adv ≤
      alg.strongUnforgeableAdvantage runtime (reduce encodePK encode read adv) := by
  -- Both experiments are the same run (`hkeygen`, `runWithSigningOracle_signingImpl`), so the
  -- wire win event is contained in the `alg` win event (`strongValid_reduce`).
  let run : OracleComp spec (PK × (Forgery E M Raw × History E M S)) := do
    let keys ← alg.keygen
    let z ← alg.runWithSigningOracle keys.2
      (simulateQ (signingImpl encode) (adv.forge (encodePK keys.1))) emptyHistory
    pure (keys.1, z)
  have hwire : wire.strongUnforgeableExperiment adv =
      (fun x => wire.strongValid (encodePK x.1, x.2.1, encodeHistory encode x.2.2)) <$> run := by
    simp only [strongUnforgeableExperiment, interaction, hkeygen, run]
    simp only [bind_map_left, map_bind]
    refine bind_congr fun keys => ?_
    rw [← encodeHistory_emptyHistory encode, runWithSigningOracle_signingImpl alg wire encode hsign]
    simp
  have hreduce : alg.strongUnforgeableExperiment (reduce encodePK encode read adv) =
      (fun x => alg.strongValid (x.1, (x.2.1.1, x.2.1.2.1, read x.2.1.1 x.2.1.2.2), x.2.2)) <$>
        run := by
    simp only [strongUnforgeableExperiment, interaction, reduce, run, runWithSigningOracle,
      runWithSigningKernel, map_bind]
    refine bind_congr fun keys => ?_
    erw [simulateQ_map, StateT.run_map]
    simp
  simp only [strongUnforgeableAdvantage, hwire, hreduce]
  let : MeasurableSpace (PK × (Forgery E M Raw × History E M S)) := ⊤
  rw [runtime.evalDist_map _ Measurable.of_discrete,
    runtime.evalDist_map _ Measurable.of_discrete,
    MeasureTheory.Measure.map_apply Measurable.of_discrete (MeasurableSet.singleton true),
    MeasureTheory.Measure.map_apply Measurable.of_discrete (MeasurableSet.singleton true)]
  exact MeasureTheory.measure_mono fun x hx =>
    strongValid_reduce alg wire encodePK encode read hverify x.1 x.2.1 x.2.2 hx

/-- `reduce` makes one signing query for each signing query of the wire adversary, so it keeps
the wire adversary's bound on signing queries. -/
theorem signingQueryBound_reduce (encodePK : PK → WPK) (encode : E → S → Raw)
    (read : E → Raw → S) (adv : UnforgeableAdversary spec WPK E M Raw) {qs : ℕ}
    (h : SigningQueryBound qs adv) : SigningQueryBound qs (reduce encodePK encode read adv) := by
  -- `signingImpl` answers each query with at most one query of the same kind.
  intro pk
  simp only [reduce]
  erw [isQueryBoundP_map_iff]
  apply (h (encodePK pk)).simulateQ_of_step
  · rintro (t | q) ht <;> simp_all [signingImpl_apply]
  · rintro (t | q) ht <;> simp_all [signingImpl_apply]

end Assay.SyncEncoding
