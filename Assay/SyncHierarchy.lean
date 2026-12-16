/-
  Assay - machine-checked cryptographic reference specifications
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/hatter6822/Orbcrypt/blob/main/LICENSE
-/

module

public import VCVio.CryptoFoundations.SyncSignatureAlg.Unforgeability
public import VCVio.EvalDist.Monad.UniformTable
public import VCVio.OracleComp.EvalDist.Measure
public import VCVio.OracleComp.Constructions.SampleableType.Basic

/-!
# Two-level synchronized signatures

An outer synchronized scheme certifies the public keys of an inner one, as in the hierarchical
signatures of RFC 8554 (HSS). Each outer epoch `e₁` has its own inner key pair, derived by
`innerKey` from an independent uniform seed. A signature at `(e₁, e₂)` is the outer signature at
`e₁` of the inner public key, that public key, and the inner signature at `e₂` of the message.
The outer signer is deterministic (`signOuter`), so every signature at `e₁` carries the same
certificate.

`strongUnforgeableAdvantage_le` bounds the strong unforgeability advantage of an adversary
against `scheme` by that of `outerReduction` against the outer scheme plus, for every outer
epoch `e`, that of `innerReduction e` against the inner scheme. A forgery either certifies a
public key or signature that the signer never certified at its outer epoch, which is a strong
forgery of the outer scheme, or it reuses the honest certificate, and then its inner part is a
strong forgery under the honest inner key of its outer epoch. `outerReduction` signs every
outer epoch once (`signingQueryBound_outerReduction`); `innerReduction e` plants its challenge
key at `e` and forwards the queries at `e` (`signingQueryBound_innerReduction`).
-/

@[expose] public section

namespace Assay.SyncHierarchy

open OracleSpec OracleComp SyncSignatureAlg

variable {M PK₁ SK₁ S₁ E₁ PK₂ SK₂ S₂ E₂ R : Type}

/-- The two-level scheme: the secret key is the outer secret key and one seed per outer epoch;
signing at `(e₁, e₂)` signs the message with the inner key of `e₁` at `e₂` and attaches the outer
certificate of that key; verification checks both levels. -/
noncomputable def scheme [SampleableType (E₁ → R)]
    (outer : SyncSignatureAlg ProbComp PK₂ PK₁ SK₁ S₁ E₁) (signOuter : SK₁ → E₁ → PK₂ → S₁)
    (inner : SyncSignatureAlg ProbComp M PK₂ SK₂ S₂ E₂) (innerKey : R → PK₂ × SK₂) :
    SyncSignatureAlg ProbComp M PK₁ (SK₁ × (E₁ → R)) (S₁ × PK₂ × S₂) (E₁ × E₂) where
  keygen := do
    let keys ← outer.keygen
    let seeds ← $ᵗ (E₁ → R)
    pure (keys.1, (keys.2, seeds))
  sign sk e msg :=
    Option.map (fun s => (signOuter sk.1 e.1 (innerKey (sk.2 e.1)).1, (innerKey (sk.2 e.1)).1, s))
      <$> inner.sign (innerKey (sk.2 e.1)).2 e.2 msg
  verify pk e msg sig := outer.verify pk e.1 sig.2.1 sig.1 && inner.verify sig.2.1 e.2 msg sig.2.2

/-- If the outer key pair is derived from a uniform seed, so is the key pair of `scheme`: from a
uniform pair of the outer seed and the seeds of the outer epochs. `scheme` can then be the inner
scheme of another level. -/
theorem keygen_scheme_eq_map {R₁ : Type} [SampleableType R₁] [SampleableType (E₁ → R)]
    (outer : SyncSignatureAlg ProbComp PK₂ PK₁ SK₁ S₁ E₁) (signOuter : SK₁ → E₁ → PK₂ → S₁)
    (inner : SyncSignatureAlg ProbComp M PK₂ SK₂ S₂ E₂) (innerKey : R → PK₂ × SK₂)
    (outerKey : R₁ → PK₁ × SK₁) (hkey : outer.keygen = outerKey <$> ($ᵗ R₁)) :
    (scheme outer signOuter inner innerKey).keygen =
      (fun x : R₁ × (E₁ → R) => ((outerKey x.1).1, ((outerKey x.1).2, x.2))) <$>
        ($ᵗ (R₁ × (E₁ → R))) := by
  rw [SampleableType.uniformSample_prod_eq_bind]
  simp [scheme, hkey, map_bind]

section lift

variable {ι : Type} {spec : OracleSpec ι} {M' PK SK S E : Type}

/-- A program lifted from the ambient oracles makes no signing query: the signing oracle leaves
the history unchanged. -/
theorem runWithSigningOracle_liftComp [DecidableEq E]
    (alg : SyncSignatureAlg (OracleComp spec) M' PK SK S E) (sk : SK) {α : Type}
    (oa : OracleComp spec α) (history : History E M' S) :
    alg.runWithSigningOracle sk (liftComp oa (spec + signingSpec E M' S)) history =
      (·, history) <$> oa := by
  -- The passthrough summand answers the lifted queries; the state is never touched.
  simp only [runWithSigningOracle, runWithSigningKernel]
  rw [QueryImpl.passthrough_add, QueryImpl.simulateQ_add_liftComp_left]
  induction oa using OracleComp.inductionOn generalizing history with
  | pure x => rfl
  | query_bind t k ih =>
    simp [simulateQ_bind, StateT.run_bind]

end lift

section inner

variable [SampleableType (E₁ → R)]
  (outer : SyncSignatureAlg ProbComp PK₂ PK₁ SK₁ S₁ E₁) (signOuter : SK₁ → E₁ → PK₂ → S₁)
  (inner : SyncSignatureAlg ProbComp M PK₂ SK₂ S₂ E₂) (innerKey : R → PK₂ × SK₂)

/-- The inner history at outer epoch `guess` of a history of `scheme`: its entries at
`(guess, e₂)`, with the inner signature of each answer. -/
def project (guess : E₁) (history : History (E₁ × E₂) M (S₁ × PK₂ × S₂)) : History E₂ M S₂ :=
  fun e₂ => (history (guess, e₂)).map fun entry => (entry.1, entry.2.map fun s => s.2.2)

@[simp] theorem project_emptyHistory (guess : E₁) :
    project guess (emptyHistory : History (E₁ × E₂) M (S₁ × PK₂ × S₂)) = emptyHistory := by
  funext e₂; simp [project, emptyHistory]

/-- An unused epoch of `scheme` at `guess` is unused in the projected history. -/
theorem project_eq_none (guess : E₁) (history : History (E₁ × E₂) M (S₁ × PK₂ × S₂)) (e₂ : E₂)
    (h : history (guess, e₂) = none) : project guess history e₂ = none := by
  simp [project, h]

/-- Recording at `(guess, e₂)` records the inner signature at `e₂`. -/
theorem project_update_self [DecidableEq E₁] [DecidableEq E₂] (guess : E₁) (history : History (E₁ × E₂) M (S₁ × PK₂ × S₂))
    (e₂ : E₂) (msg : M) (answer : Option S₂) (f : S₂ → S₁ × PK₂ × S₂)
    (hf : ∀ s, (f s).2.2 = s) :
    project guess (Function.update history (guess, e₂) (some (msg, answer.map f))) =
      Function.update (project guess history) e₂ (some (msg, answer)) := by
  funext e
  by_cases he : e = e₂
  · subst he
    simp only [project]
    erw [Function.update_self, Function.update_self]
    cases answer <;> simp [hf]
  · simp [project, Function.update, he]

/-- Recording at another outer epoch leaves the projection unchanged. -/
theorem project_update_of_ne [DecidableEq E₁] [DecidableEq E₂] (guess e₁ : E₁) (hne : e₁ ≠ guess)
    (history : History (E₁ × E₂) M (S₁ × PK₂ × S₂)) (e₂ : E₂) (entry : M × Option (S₁ × PK₂ × S₂)) :
    project guess (Function.update history (e₁, e₂) (some entry)) = project guess history := by
  funext e
  have : (guess, e) ≠ (e₁, e₂) := fun h => hne (congrArg Prod.fst h).symm
  simp [project, Function.update, this]

/-- The signing callback of `innerReduction`: at outer epoch `guess` it forwards the request to
the inner challenger and attaches the certificate of the challenge key `pk`; elsewhere it signs
as `scheme` does with the outer key `sk` and the seeds `seeds`. -/
noncomputable def innerKernel [DecidableEq E₁] (guess : E₁) (pk : PK₂) (sk : SK₁) (seeds : E₁ → R)
    (e : E₁ × E₂) (msg : M) : OracleComp (unifSpec + signingSpec E₂ M S₂) (Option (S₁ × PK₂ × S₂)) :=
  if e.1 = guess then
    Option.map (fun s => (signOuter sk guess pk, pk, s)) <$>
      (query (spec := unifSpec + signingSpec E₂ M S₂) (.inr (e.2, msg)) : OracleComp _ (Option S₂))
  else
    liftComp ((scheme outer signOuter inner innerKey).sign (sk, seeds) e msg)
      (unifSpec + signingSpec E₂ M S₂)

/-- The seed at `guess` does not reach `innerKernel`. -/
theorem innerKernel_update [DecidableEq E₁] (guess : E₁) (pk : PK₂) (sk : SK₁) (seeds : E₁ → R) (r : R) :
    innerKernel outer signOuter inner innerKey guess pk sk (Function.update seeds guess r) =
      innerKernel outer signOuter inner innerKey guess pk sk seeds := by
  funext e msg
  by_cases he : e.1 = guess
  · simp [innerKernel, he]
  · simp [innerKernel, he, scheme, Function.update]

/-- `innerReduction`'s answers to the queries of an adversary against `scheme`: uniform queries
pass through, signing queries go to `signingKernelOracle` with `innerKernel`. -/
@[simps] noncomputable def innerImpl [DecidableEq E₁] [DecidableEq E₂] (guess : E₁) (pk : PK₂) (sk : SK₁) (seeds : E₁ → R) :
    QueryImpl (unifSpec + signingSpec (E₁ × E₂) M (S₁ × PK₂ × S₂))
      (StateT (History (E₁ × E₂) M (S₁ × PK₂ × S₂))
        (OracleComp (unifSpec + signingSpec E₂ M S₂))) where
  toFun
  | .inl t => liftM (query (spec := unifSpec + signingSpec E₂ M S₂) (.inl t) :
      OracleComp (unifSpec + signingSpec E₂ M S₂) (unifSpec.Range t))
  | .inr q => signingKernelOracle (innerKernel outer signOuter inner innerKey guess pk sk seeds) q

/-- The adversary against the inner scheme that plants its challenge key at outer epoch `guess`:
it draws the seeds and the outer key pair, runs the adversary against `scheme` through
`innerImpl`, and outputs the inner part of the forgery. -/
noncomputable def innerReduction [DecidableEq E₁] [DecidableEq E₂] (guess : E₁)
    (adv : UnforgeableAdversary unifSpec PK₁ (E₁ × E₂) M (S₁ × PK₂ × S₂)) :
    UnforgeableAdversary unifSpec PK₂ E₂ M S₂ where
  forge pk := do
    let seeds ← liftComp ($ᵗ (E₁ → R)) (unifSpec + signingSpec E₂ M S₂)
    let keys ← liftComp outer.keygen (unifSpec + signingSpec E₂ M S₂)
    let z ← (simulateQ (innerImpl outer signOuter inner innerKey guess pk keys.2 seeds)
      (adv.forge keys.1)).run emptyHistory
    pure (z.1.1.2, z.1.2.1, z.1.2.2.2.2)

/-- Running an adversary against `scheme` through `innerImpl` against the inner signing oracle,
from the projected history, is running it against `scheme`'s signing oracle with the challenge
key pair at `guess`, and projecting the final history. -/
theorem runWithSigningOracle_innerImpl [DecidableEq E₁] [DecidableEq E₂] (guess : E₁)
    (pk : PK₂) (sk₂ : SK₂) (sk : SK₁) (seeds : E₁ → R) (hkey : innerKey (seeds guess) = (pk, sk₂))
    {α : Type} (oa : OracleComp (unifSpec + signingSpec (E₁ × E₂) M (S₁ × PK₂ × S₂)) α)
    (history : History (E₁ × E₂) M (S₁ × PK₂ × S₂)) :
    inner.runWithSigningOracle sk₂
        ((simulateQ (innerImpl outer signOuter inner innerKey guess pk sk seeds) oa).run history)
        (project guess history) =
      (fun z => (z, project guess z.2)) <$>
        (scheme outer signOuter inner innerKey).runWithSigningOracle (sk, seeds) oa history := by
  -- Induction on the program. A uniform query passes through both sides. A signing query at a
  -- used epoch is refused on both sides. At an unused epoch `(guess, e₂)` the inner challenger
  -- signs with `sk₂`, the key `scheme` derives there (`hkey`), and `project_update_self` matches
  -- the histories; at another outer epoch the reduction signs itself, which the inner oracle
  -- does not see (`runWithSigningOracle_liftComp`, `project_update_of_ne`).
  induction oa using OracleComp.inductionOn generalizing history with
  | pure a => simp [runWithSigningOracle, runWithSigningKernel]
  | query_bind t k ih =>
    simp only [runWithSigningOracle, runWithSigningKernel] at ih ⊢
    rw [simulateQ_bind, simulateQ_bind, StateT.run_bind, StateT.run_bind]
    cases t with
    | inl t =>
      simp only [OracleSpec.passthrough, QueryImpl.passthrough_add] at ih
      simp [OracleSpec.passthrough, QueryImpl.passthrough_add, ih]
    | inr q =>
      obtain ⟨⟨e₁, e₂⟩, msg⟩ := q
      simp only [OracleSpec.passthrough, QueryImpl.passthrough_add] at ih
      cases hused : history (e₁, e₂) with
      | some entry =>
        have h1 : ((signingKernelOracle (innerKernel outer signOuter inner innerKey guess pk sk
            seeds)) ((e₁, e₂), msg)).run history = pure (none, history) :=
          signingKernelOracle_used _ history (e₁, e₂) msg entry.1 entry.2 hused
        have h2 : ((signingKernelOracle ((scheme outer signOuter inner innerKey).sign
            (sk, seeds))) ((e₁, e₂), msg)).run history = pure (none, history) :=
          signingKernelOracle_used _ history (e₁, e₂) msg entry.1 entry.2 hused
        simp [OracleSpec.passthrough, QueryImpl.passthrough_add, h1, h2, ih]
      | none =>
        have h2 : ((signingKernelOracle ((scheme outer signOuter inner innerKey).sign
            (sk, seeds))) ((e₁, e₂), msg)).run history = (do
              let answer ← (scheme outer signOuter inner innerKey).sign (sk, seeds) (e₁, e₂) msg
              pure (answer, Function.update history (e₁, e₂) (some (msg, answer)))) :=
          signingKernelOracle_unused _ history (e₁, e₂) msg hused
        have h1 : ((signingKernelOracle (innerKernel outer signOuter inner innerKey guess pk sk
            seeds)) ((e₁, e₂), msg)).run history = (do
              let answer ← innerKernel outer signOuter inner innerKey guess pk sk seeds (e₁, e₂) msg
              pure (answer, Function.update history (e₁, e₂) (some (msg, answer)))) :=
          signingKernelOracle_unused _ history (e₁, e₂) msg hused
        by_cases he : e₁ = guess
        · subst he
          have hp : project e₁ history e₂ = none := project_eq_none e₁ history e₂ hused
          have h3 : ((signingKernelOracle (inner.sign sk₂)) (e₂, msg)).run
              (project e₁ history) = (do
                let answer ← inner.sign sk₂ e₂ msg
                pure (answer, Function.update (project e₁ history) e₂ (some (msg, answer)))) :=
            signingKernelOracle_unused _ _ e₂ msg hp
          have hsign : (scheme outer signOuter inner innerKey).sign (sk, seeds) (e₁, e₂) msg =
              Option.map (fun s => (signOuter sk e₁ pk, pk, s)) <$> inner.sign sk₂ e₂ msg := by
            simp [scheme, hkey]
          simp only [OracleSpec.passthrough, QueryImpl.passthrough_add] at h1 h2 ⊢
          simp [h1, h2, hsign, innerKernel, h3]
          refine bind_congr fun a => ?_
          have := ih (Option.map (fun s => (signOuter sk e₁ pk, pk, s)) a)
            (Function.update history (e₁, e₂)
              (some (msg, Option.map (fun s => (signOuter sk e₁ pk, pk, s)) a)))
          rwa [project_update_self _ _ _ _ _ _ (fun _ => rfl)] at this
        · have hsign : innerKernel outer signOuter inner innerKey guess pk sk seeds (e₁, e₂) msg =
              liftComp ((scheme outer signOuter inner innerKey).sign (sk, seeds) (e₁, e₂) msg)
                (unifSpec + signingSpec E₂ M S₂) := by
            simp [innerKernel, he]
          have hl := runWithSigningOracle_liftComp inner sk₂
            ((scheme outer signOuter inner innerKey).sign (sk, seeds) (e₁, e₂) msg)
            (project guess history)
          simp only [runWithSigningOracle, runWithSigningKernel, OracleSpec.passthrough,
            QueryImpl.passthrough_add, liftComp_eq_liftM] at hl
          simp only [OracleSpec.passthrough, QueryImpl.passthrough_add] at h1 h2 ⊢
          simp [h1, h2, hsign, hl]
          refine bind_congr fun a => ?_
          have := ih a (Function.update history (e₁, e₂) (some (msg, a)))
          rwa [project_update_of_ne guess e₁ he] at this


/-- The seed at `guess` does not reach `innerImpl`. -/
theorem innerImpl_update [DecidableEq E₁] [DecidableEq E₂] (guess : E₁) (pk : PK₂) (sk : SK₁)
    (seeds : E₁ → R) (r : R) :
    innerImpl outer signOuter inner innerKey guess pk sk (Function.update seeds guess r) =
      innerImpl outer signOuter inner innerKey guess pk sk seeds := by
  simp only [innerImpl, innerKernel_update]

/-- `innerReduction guess` makes at most one signing query for each signing query of the
adversary against `scheme`. -/
theorem signingQueryBound_innerReduction [DecidableEq E₁] [DecidableEq E₂] (guess : E₁)
    (adv : UnforgeableAdversary unifSpec PK₁ (E₁ × E₂) M (S₁ × PK₂ × S₂)) {qs : ℕ}
    (h : SigningQueryBound qs adv) :
    SigningQueryBound qs (innerReduction outer signOuter inner innerKey guess adv) := by
  -- The lifted draws make no signing query; `innerImpl` answers a uniform query without one and
  -- a signing query with at most one, forwarded only at `guess`.
  intro pk
  simp only [innerReduction, liftComp_eq_liftM]
  refine (isQueryBoundP_bind (isQueryBoundP_liftM_isRight _) fun seeds _ =>
    isQueryBoundP_bind (isQueryBoundP_liftM_isRight _) fun keys _ =>
      isQueryBoundP_bind ((h keys.1).simulateQ_run_StateT_of_step ?_ emptyHistory) fun _ _ =>
        isQueryBoundP_pure _ _ 0).mono (by omega)
  rintro (t | ⟨e, msg⟩) history
  · simp [innerImpl_apply]
  · simp only [innerImpl_apply, Sum.isRight_inr, ite_true]
    cases hused : history e with
    | some entry =>
      rw [show (signingKernelOracle (innerKernel outer signOuter inner innerKey guess pk keys.2
          seeds) (e, msg)).run history = pure (none, history) from
        signingKernelOracle_used _ history e msg entry.1 entry.2 hused]
      exact isQueryBoundP_pure _ _ _
    | none =>
      rw [show (signingKernelOracle (innerKernel outer signOuter inner innerKey guess pk keys.2
          seeds) (e, msg)).run history = _ from
        signingKernelOracle_unused _ history e msg hused]
      refine (isQueryBoundP_bind (n := 1) (m := 0) ?_ fun _ _ => isQueryBoundP_pure _ _ _)
      by_cases he : e.1 = guess
      · simp [innerKernel, he]
      · simp only [innerKernel, he, ite_false, liftComp_eq_liftM]
        exact (isQueryBoundP_liftM_isRight _).mono (Nat.zero_le _)

end inner

section outer

variable [SampleableType (E₁ → R)]
  (outer : SyncSignatureAlg ProbComp PK₂ PK₁ SK₁ S₁ E₁) (signOuter : SK₁ → E₁ → PK₂ → S₁)
  (inner : SyncSignatureAlg ProbComp M PK₂ SK₂ S₂ E₂) (innerKey : R → PK₂ × SK₂)

/-- Request the outer signature of `pks e` at every epoch `e` of `epochs`, in order, and collect
the answers. -/
noncomputable def certifyAll [DecidableEq E₁] (pks : E₁ → PK₂) :
    List E₁ → OracleComp (unifSpec + signingSpec E₁ PK₂ S₁) (E₁ → Option S₁)
  | [] => pure fun _ => none
  | e :: rest => do
    let s ← (query (spec := unifSpec + signingSpec E₁ PK₂ S₁) (.inr (e, pks e)) :
      OracleComp (unifSpec + signingSpec E₁ PK₂ S₁) (Option S₁))
    let table ← certifyAll pks rest
    pure (Function.update table e s)

/-- Running a program and then a continuation against the signing oracle threads the history. -/
theorem runWithSigningOracle_bind {ι : Type} {spec : OracleSpec ι} {M' PK SK S E : Type}
    [DecidableEq E] (alg : SyncSignatureAlg (OracleComp spec) M' PK SK S E) (sk : SK)
    {α β : Type} (oa : OracleComp (spec + signingSpec E M' S) α)
    (f : α → OracleComp (spec + signingSpec E M' S) β) (history : History E M' S) :
    alg.runWithSigningOracle sk (oa >>= f) history =
      alg.runWithSigningOracle sk oa history >>= fun z => alg.runWithSigningOracle sk (f z.1) z.2 := by
  simp [runWithSigningOracle, runWithSigningKernel, simulateQ_bind, StateT.run_bind]

/-- With a deterministic outer signer, certifying the epochs of a duplicate-free list, all unused,
returns their certificates and records them. -/
theorem runWithSigningOracle_certifyAll [DecidableEq E₁]
    (hsign : ∀ sk e msg, outer.sign sk e msg = pure (some (signOuter sk e msg)))
    (sk : SK₁) (pks : E₁ → PK₂) (epochs : List E₁) (hnodup : epochs.Nodup)
    (history : History E₁ PK₂ S₁) (hfresh : ∀ e ∈ epochs, history e = none) :
    outer.runWithSigningOracle sk (certifyAll pks epochs) history =
      pure (fun e => if e ∈ epochs then some (signOuter sk e (pks e)) else none,
        fun e => if e ∈ epochs then some (pks e, some (signOuter sk e (pks e))) else history e) := by
  -- Induction on the list: the first epoch is unused, so it is signed and recorded; the rest
  -- stay unused after that record, because the list has no duplicates.
  induction epochs generalizing history with
  | nil => simp [certifyAll, runWithSigningOracle, runWithSigningKernel]; rfl
  | cons e rest ih =>
    rw [List.nodup_cons] at hnodup
    have hq : outer.runWithSigningOracle sk
        (query (spec := unifSpec + signingSpec E₁ PK₂ S₁) (.inr (e, pks e)) :
          OracleComp (unifSpec + signingSpec E₁ PK₂ S₁) (Option S₁)) history =
        pure (some (signOuter sk e (pks e)),
          record history e (pks e) (some (signOuter sk e (pks e)))) := by
      have he := hfresh e (List.mem_cons_self ..)
      simp only [runWithSigningOracle, runWithSigningKernel, OracleSpec.passthrough,
        QueryImpl.passthrough_add]
      simp [StateT.run, hsign, he]
    simp only [certifyAll]
    rw [runWithSigningOracle_bind, hq]
    simp only [pure_bind]
    rw [runWithSigningOracle_bind,
      ih hnodup.2 _ (fun e' he' => by
        have hne : e' ≠ e := fun h => hnodup.1 (h ▸ he')
        rw [record_other _ _ _ _ _ hne]
        exact hfresh e' (List.mem_cons_of_mem _ he'))]
    simp only [runWithSigningOracle, runWithSigningKernel, simulateQ_pure, StateT.run_pure]
    erw [pure_bind]
    congr 2
    · funext e'
      by_cases h : e' = e
      · subst h; simp [hnodup.1]
      · simp [Function.update, h]
    · funext e'
      by_cases h : e' = e
      · subst h
        simp [hnodup.1, record_unused _ _ _ _ (hfresh e' (List.mem_cons_self ..))]
      · simp [h, record_other _ _ _ _ _ h]

/-- The signing callback of `outerReduction`: with the certificates `table` it signs as `scheme`
does, and it refuses at an outer epoch without a certificate. -/
noncomputable def outerKernel (seeds : E₁ → R) (table : E₁ → Option S₁) (e : E₁ × E₂) (msg : M) :
    ProbComp (Option (S₁ × PK₂ × S₂)) :=
  match table e.1 with
  | none => pure none
  | some s₁ => Option.map (fun s => (s₁, (innerKey (seeds e.1)).1, s)) <$>
      inner.sign (innerKey (seeds e.1)).2 e.2 msg

/-- The adversary against the outer scheme: it draws the seeds, has every outer epoch certify its
inner public key, answers the signing queries of the adversary against `scheme` itself with those
certificates, and outputs the certificate of the forgery. -/
noncomputable def outerReduction [Fintype E₁] [DecidableEq E₁] [DecidableEq E₂]
    (adv : UnforgeableAdversary unifSpec PK₁ (E₁ × E₂) M (S₁ × PK₂ × S₂)) :
    UnforgeableAdversary unifSpec PK₁ E₁ PK₂ S₁ where
  forge pk := do
    let seeds ← liftComp ($ᵗ (E₁ → R)) (unifSpec + signingSpec E₁ PK₂ S₁)
    let table ← certifyAll (fun e => (innerKey (seeds e)).1) (Finset.univ : Finset E₁).toList
    let z ← liftComp (runWithSigningKernel (outerKernel inner innerKey seeds table)
      (adv.forge pk) emptyHistory) (unifSpec + signingSpec E₁ PK₂ S₁)
    pure (z.1.1.1, z.1.2.2.2.1, z.1.2.2.1)

/-- With a deterministic outer signer, `outerReduction` against the outer signing oracle runs the
adversary against `scheme`'s signing oracle, and leaves every outer epoch certified. -/
theorem runWithSigningOracle_outerReduction [Fintype E₁] [DecidableEq E₁] [DecidableEq E₂]
    (hsign : ∀ sk e msg, outer.sign sk e msg = pure (some (signOuter sk e msg)))
    (adv : UnforgeableAdversary unifSpec PK₁ (E₁ × E₂) M (S₁ × PK₂ × S₂)) (pk : PK₁) (sk : SK₁) :
    outer.runWithSigningOracle sk ((outerReduction inner innerKey adv).forge pk) emptyHistory =
      ($ᵗ (E₁ → R)) >>= fun seeds =>
        (scheme outer signOuter inner innerKey).runWithSigningOracle (sk, seeds) (adv.forge pk)
          emptyHistory >>= fun z =>
        pure ((z.1.1.1, z.1.2.2.2.1, z.1.2.2.1),
          fun e => some ((innerKey (seeds e)).1, some (signOuter sk e (innerKey (seeds e)).1))) := by
  -- The seeds and the forgery run are lifted, so the outer oracle only sees the certification of
  -- every epoch (`runWithSigningOracle_certifyAll`); with every certificate present, the
  -- reduction's callback is `scheme`'s signer.
  simp only [outerReduction]
  rw [runWithSigningOracle_bind, runWithSigningOracle_liftComp]
  simp only [bind_map_left]
  refine bind_congr fun seeds => ?_
  rw [runWithSigningOracle_bind, runWithSigningOracle_certifyAll outer signOuter hsign sk _ _
    (Finset.nodup_toList _) emptyHistory (fun _ _ => rfl)]
  simp only [Finset.mem_toList, Finset.mem_univ, ite_true]
  erw [pure_bind]
  rw [runWithSigningOracle_bind, runWithSigningOracle_liftComp]
  have hkernel : outerKernel inner innerKey seeds
      (fun e => some (signOuter sk e (innerKey (seeds e)).1)) =
      (scheme outer signOuter inner innerKey).sign (sk, seeds) := by
    funext e msg; simp [outerKernel, scheme]
  simp only [bind_map_left, hkernel]
  simp only [runWithSigningOracle, runWithSigningKernel]
  refine bind_congr fun a => ?_
  rfl

/-- `certifyAll` makes one signing query per listed epoch. -/
theorem isQueryBoundP_certifyAll [DecidableEq E₁] (pks : E₁ → PK₂) (epochs : List E₁) :
    IsQueryBoundP (certifyAll (S₁ := S₁) pks epochs) (fun q => q.isRight = true) epochs.length := by
  -- One query for the head, then the rest by induction.
  induction epochs with
  | nil => exact isQueryBoundP_pure _ _ _
  | cons e rest ih =>
    simp only [certifyAll, List.length_cons]
    rw [Nat.add_comm]
    refine isQueryBoundP_bind ((isQueryBoundP_query_iff _ _ _).2 fun _ => Nat.one_pos)
      fun _ _ => ?_
    exact (isQueryBoundP_bind ih fun _ _ => isQueryBoundP_pure _ _ 0).mono (by omega)

/-- `outerReduction` makes one signing query per outer epoch. -/
theorem signingQueryBound_outerReduction [Fintype E₁] [DecidableEq E₁] [DecidableEq E₂]
    (adv : UnforgeableAdversary unifSpec PK₁ (E₁ × E₂) M (S₁ × PK₂ × S₂)) :
    SigningQueryBound (Fintype.card E₁) (outerReduction inner innerKey adv) := by
  -- The lifted draws and the lifted run make no signing query.
  intro pk
  simp only [outerReduction, liftComp_eq_liftM]
  refine (isQueryBoundP_bind (isQueryBoundP_liftM_isRight _) fun seeds _ =>
    isQueryBoundP_bind (isQueryBoundP_certifyAll _ _) fun _ _ =>
      isQueryBoundP_bind (isQueryBoundP_liftM_isRight _) fun _ _ =>
        isQueryBoundP_pure _ _ 0).mono ?_
  simp [Finset.length_toList]

end outer

section bound

variable [SampleableType (E₁ → R)]
  (outer : SyncSignatureAlg ProbComp PK₂ PK₁ SK₁ S₁ E₁) (signOuter : SK₁ → E₁ → PK₂ → S₁)
  (inner : SyncSignatureAlg ProbComp M PK₂ SK₂ S₂ E₂) (innerKey : R → PK₂ × SK₂)

/-- The joint run behind the three experiments: the outer key pair, the seeds, and the run of the
adversary against `scheme`'s signing oracle. -/
noncomputable def jointRun [DecidableEq E₁] [DecidableEq E₂]
    (adv : UnforgeableAdversary unifSpec PK₁ (E₁ × E₂) M (S₁ × PK₂ × S₂)) :
    ProbComp ((PK₁ × SK₁) × (E₁ → R) ×
      (Forgery (E₁ × E₂) M (S₁ × PK₂ × S₂) × History (E₁ × E₂) M (S₁ × PK₂ × S₂))) := do
  let keys ← outer.keygen
  let seeds ← $ᵗ (E₁ → R)
  let z ← (scheme outer signOuter inner innerKey).runWithSigningOracle (keys.2, seeds)
    (adv.forge keys.1) emptyHistory
  pure (keys, seeds, z)

/-- The success mass of a Boolean observation of a computation is the probability of the
observation. -/
theorem evalDist_map_true {α : Type} (mx : ProbComp α) (f : α → Bool) :
    𝒟[f <$> mx] {true} = Pr{let x ← mx}[f x = true] := by
  rw [← prEvent_eq_evalDist_singleton, prEvent_map]

/-- The strong unforgeability experiment of `scheme` observes the joint run. -/
theorem strongUnforgeableExperiment_scheme [DecidableEq E₁] [DecidableEq E₂] [DecidableEq M]
    [DecidableEq S₁] [DecidableEq PK₂] [DecidableEq S₂]
    (adv : UnforgeableAdversary unifSpec PK₁ (E₁ × E₂) M (S₁ × PK₂ × S₂)) :
    (scheme outer signOuter inner innerKey).strongUnforgeableExperiment adv =
      (fun x => (scheme outer signOuter inner innerKey).strongValid (x.1.1, x.2.2)) <$>
        jointRun outer signOuter inner innerKey adv := by
  simp [strongUnforgeableExperiment, interaction, jointRun, scheme, map_bind]

/-- The forgery against the outer scheme carried by a forgery against `scheme`: its outer epoch,
the certified public key and the certificate. -/
def outerForgery (forgery : Forgery (E₁ × E₂) M (S₁ × PK₂ × S₂)) : Forgery E₁ PK₂ S₁ :=
  (forgery.1.1, forgery.2.2.2.1, forgery.2.2.1)

/-- The outer history once every outer epoch has certified its inner public key. -/
def certifiedHistory (sk : SK₁) (seeds : E₁ → R) : History E₁ PK₂ S₁ :=
  fun e => some ((innerKey (seeds e)).1, some (signOuter sk e (innerKey (seeds e)).1))

/-- The strong unforgeability experiment of `outerReduction` observes the joint run. -/
theorem strongUnforgeableExperiment_outerReduction [Fintype E₁] [DecidableEq E₁] [DecidableEq E₂]
    [DecidableEq PK₂] [DecidableEq S₁]
    (hsign : ∀ sk e msg, outer.sign sk e msg = pure (some (signOuter sk e msg)))
    (adv : UnforgeableAdversary unifSpec PK₁ (E₁ × E₂) M (S₁ × PK₂ × S₂)) :
    outer.strongUnforgeableExperiment (outerReduction inner innerKey adv) =
      (fun x => outer.strongValid (x.1.1, outerForgery x.2.2.1,
        certifiedHistory signOuter innerKey x.1.2 x.2.1)) <$>
        jointRun outer signOuter inner innerKey adv := by
  simp only [strongUnforgeableExperiment, interaction, jointRun, map_bind]
  refine bind_congr fun keys => ?_
  rw [runWithSigningOracle_outerReduction outer signOuter inner innerKey hsign]
  simp only [map_eq_bind_pure_comp, Function.comp_def, pure_bind]
  erw [bind_assoc]
  refine bind_congr fun seeds => ?_
  erw [bind_assoc]
  refine bind_congr fun z => ?_
  erw [pure_bind]
  rfl

/-- The forgery against the inner scheme carried by a forgery against `scheme`: its inner epoch,
the message and the inner signature. -/
def innerForgery (forgery : Forgery (E₁ × E₂) M (S₁ × PK₂ × S₂)) : Forgery E₂ M S₂ :=
  (forgery.1.2, forgery.2.1, forgery.2.2.2.2)

/-- With inner keys derived from uniform seeds, the strong unforgeability experiment of
`innerReduction guess` has the law of an observation of the joint run: the challenge key is the
one `scheme` derives at `guess` from a uniform seed. -/
theorem evalDist_strongUnforgeableExperiment_innerReduction [SampleableType R] [Finite E₁]
    [DecidableEq E₁]
    [DecidableEq E₂] [DecidableEq M] [DecidableEq S₂]
    (hkey : inner.keygen = innerKey <$> ($ᵗ R)) (guess : E₁)
    (adv : UnforgeableAdversary unifSpec PK₁ (E₁ × E₂) M (S₁ × PK₂ × S₂)) :
    𝒟[inner.strongUnforgeableExperiment (innerReduction outer signOuter inner innerKey guess adv)] =
      𝒟[(fun x => inner.strongValid ((innerKey (x.2.1 guess)).1, innerForgery x.2.2.1,
          project guess x.2.2.2)) <$> jointRun outer signOuter inner innerKey adv] := by
  -- The experiment draws the challenge seed `r`, then the reduction's seeds and outer key pair,
  -- and runs the adversary against `scheme` with `r` written at `guess`
  -- (`runWithSigningOracle_innerImpl`). Writing a fresh uniform seed into a uniform table does
  -- not change its law (`evalDist_bind_bind_update`), and the seeds and the outer key pair are
  -- independent draws (`evalDist_bind_bind_swap`).
  let G : (E₁ → R) → ProbComp Bool := fun seeds => outer.keygen >>= fun keys =>
    (scheme outer signOuter inner innerKey).runWithSigningOracle (keys.2, seeds) (adv.forge keys.1)
      emptyHistory >>= fun z =>
    pure (inner.strongValid ((innerKey (seeds guess)).1, innerForgery z.1, project guess z.2))
  have hexp : inner.strongUnforgeableExperiment (innerReduction outer signOuter inner innerKey
      guess adv) = ($ᵗ R) >>= fun r => ($ᵗ (E₁ → R)) >>= fun seeds =>
        G (Function.update seeds guess r) := by
    simp only [strongUnforgeableExperiment, interaction, hkey, innerReduction, map_bind,
      bind_map_left]
    refine bind_congr fun r => ?_
    rw [runWithSigningOracle_bind, runWithSigningOracle_liftComp]
    simp only [bind_map_left]
    erw [bind_assoc]
    refine bind_congr fun seeds => ?_
    rw [runWithSigningOracle_bind, runWithSigningOracle_liftComp]
    simp only [bind_map_left, G]
    erw [bind_assoc]
    refine bind_congr fun keys => ?_
    rw [runWithSigningOracle_bind, ← innerImpl_update outer signOuter inner innerKey guess _ _
      seeds r, show (emptyHistory : History E₂ M S₂) =
        project guess (emptyHistory : History (E₁ × E₂) M (S₁ × PK₂ × S₂)) from
        (project_emptyHistory guess).symm,
      runWithSigningOracle_innerImpl outer signOuter inner innerKey guess _ _ keys.2
        (Function.update seeds guess r) (by simp)]
    simp only [Function.update_self, bind_map_left]
    erw [bind_assoc]
    refine bind_congr fun z => ?_
    simp [runWithSigningOracle, runWithSigningKernel, innerForgery]
    rfl
  have hrun : (fun x => inner.strongValid ((innerKey (x.2.1 guess)).1, innerForgery x.2.2.1,
      project guess x.2.2.2)) <$> jointRun outer signOuter inner innerKey adv =
      outer.keygen >>= fun keys => ($ᵗ (E₁ → R)) >>= fun seeds =>
        (scheme outer signOuter inner innerKey).runWithSigningOracle (keys.2, seeds)
          (adv.forge keys.1) emptyHistory >>= fun z =>
        pure (inner.strongValid ((innerKey (seeds guess)).1, innerForgery z.1, project guess z.2)) := by
    simp [jointRun, map_bind]
  let : MeasurableSpace R := ⊤
  rw [hexp, hrun, evalDist_bind_bind_update ($ᵗ R) ($ᵗ (E₁ → R))
    SampleableType.evalDist_uniformSample SampleableType.evalDist_uniformSample guess G]
  exact evalDist_bind_bind_swap _ _ _

/-- The successful answers of `scheme` carry the honest certificate of their outer epoch. -/
def Certified (sk : SK₁) (seeds : E₁ → R) (e : E₁ × E₂) (_msg : M) (sig : S₁ × PK₂ × S₂) : Prop :=
  sig.1 = signOuter sk e.1 (innerKey (seeds e.1)).1 ∧ sig.2.1 = (innerKey (seeds e.1)).1

/-- A strong forgery against `scheme`, after a run whose answers carry honest certificates, is a
strong forgery against the outer scheme under the certified history, or against the inner scheme
under the honest inner key of its outer epoch and the projected history. -/
theorem strongValid_cases [DecidableEq E₁] [DecidableEq E₂] [DecidableEq M] [DecidableEq S₁]
    [DecidableEq PK₂] [DecidableEq S₂] (pk : PK₁) (sk : SK₁) (seeds : E₁ → R)
    (forgery : Forgery (E₁ × E₂) M (S₁ × PK₂ × S₂)) (history : History (E₁ × E₂) M (S₁ × PK₂ × S₂))
    (hcert : SuccessfulHistorySatisfies (Certified signOuter innerKey sk seeds) history)
    (h : (scheme outer signOuter inner innerKey).strongValid (pk, forgery, history) = true) :
    outer.strongValid (pk, outerForgery forgery, certifiedHistory signOuter innerKey sk seeds) =
        true ∨
      inner.strongValid ((innerKey (seeds forgery.1.1)).1, innerForgery forgery,
        project forgery.1.1 history) = true := by
  -- If the certificate or the certified key differs from the honest one of the outer epoch, the
  -- forgery's outer part is fresh in the certified history. Otherwise its inner part verifies
  -- under the honest key, and it is fresh in the projected history: an equal projected entry
  -- would, by `hcert`, be the whole forgery.
  obtain ⟨⟨e₁, e₂⟩, msg, s₁, pk₂, s₂⟩ := forgery
  simp only [strongValid, strongFresh, scheme, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨hout, hin⟩, hfresh⟩ := h
  by_cases hhon : pk₂ = (innerKey (seeds e₁)).1 ∧ s₁ = signOuter sk e₁ (innerKey (seeds e₁)).1
  · right
    obtain ⟨rfl, rfl⟩ := hhon
    simp only [strongValid, strongFresh, innerForgery, Bool.and_eq_true]
    refine ⟨hin, decide_eq_true fun hentry => hfresh ?_⟩
    simp only [project, Option.map_eq_some_iff] at hentry
    obtain ⟨⟨m, a⟩, hh, heq⟩ := hentry
    simp only [Prod.mk.injEq, Option.map_eq_some_iff] at heq
    obtain ⟨rfl, s, rfl, hs⟩ := heq
    obtain ⟨hs₁, hs₂⟩ := hcert _ _ _ hh
    rw [hh]
    obtain ⟨t₁, t₂, t₃⟩ := s
    simp_all
  · left
    simp only [strongValid, strongFresh, outerForgery, certifiedHistory, Bool.and_eq_true]
    refine ⟨hout, decide_eq_true fun heq => hhon ?_⟩
    simp only [Option.some.injEq, Prod.mk.injEq] at heq
    exact ⟨heq.1.symm, heq.2.symm⟩

/-- Every successful answer in the history of the joint run carries the honest certificate. -/
theorem certified_of_mem_support_jointRun [DecidableEq E₁] [DecidableEq E₂]
    (adv : UnforgeableAdversary unifSpec PK₁ (E₁ × E₂) M (S₁ × PK₂ × S₂))
    {x : (PK₁ × SK₁) × (E₁ → R) ×
      (Forgery (E₁ × E₂) M (S₁ × PK₂ × S₂) × History (E₁ × E₂) M (S₁ × PK₂ × S₂))}
    (hx : x ∈ support (jointRun outer signOuter inner innerKey adv)) :
    SuccessfulHistorySatisfies (Certified signOuter innerKey x.1.2 x.2.1) x.2.2.2 := by
  -- `scheme`'s signer only returns certified signatures, and the run preserves that.
  simp only [jointRun, support_bind, support_pure, Set.mem_iUnion, Set.mem_singleton_iff] at hx
  obtain ⟨keys, _, seeds, _, z, hz, rfl⟩ := hx
  refine runWithSigningOracle_preserves_successfulHistorySatisfies _ _ _ ?_ _ _
    (successfulHistorySatisfies_empty _) z hz
  intro e msg sig hsig
  simp only [scheme, support_map, Set.mem_image, Option.map_eq_some_iff] at hsig
  obtain ⟨_, _, s, rfl, rfl⟩ := hsig
  exact ⟨rfl, rfl⟩

/-- **Strong unforgeability of the two-level scheme.** With a deterministic outer signer and inner
keys derived from uniform seeds, the strong unforgeability advantage of an adversary against
`scheme` is at most that of `outerReduction` against the outer scheme plus, summed over the outer
epochs `guess`, that of `innerReduction guess` against the inner scheme. -/
theorem strongUnforgeableAdvantage_le [SampleableType R] [Fintype E₁] [DecidableEq E₁]
    [DecidableEq E₂] [DecidableEq M] [DecidableEq S₁] [DecidableEq PK₂] [DecidableEq S₂]
    (hsign : ∀ sk e msg, outer.sign sk e msg = pure (some (signOuter sk e msg)))
    (hkey : inner.keygen = innerKey <$> ($ᵗ R))
    (adv : UnforgeableAdversary unifSpec PK₁ (E₁ × E₂) M (S₁ × PK₂ × S₂)) :
    (scheme outer signOuter inner innerKey).strongUnforgeableAdvantage ProbCompRuntime.probComp
        adv ≤
      outer.strongUnforgeableAdvantage ProbCompRuntime.probComp
          (outerReduction inner innerKey adv) +
        ∑ guess, inner.strongUnforgeableAdvantage ProbCompRuntime.probComp
          (innerReduction outer signOuter inner innerKey guess adv) := by
  -- All three experiments observe the joint run. On its support a win against `scheme` is a
  -- win of the outer observation or of the inner observation at the forgery's outer epoch
  -- (`strongValid_cases`); the union bound over the two cases and the outer epochs concludes.
  simp only [strongUnforgeableAdvantage, ProbCompRuntime.probComp_evalDist]
  rw [strongUnforgeableExperiment_scheme, strongUnforgeableExperiment_outerReduction outer
    signOuter inner innerKey hsign]
  simp only [evalDist_strongUnforgeableExperiment_innerReduction outer signOuter inner innerKey
    hkey, evalDist_map_true]
  calc _ ≤ Pr{let x ← jointRun outer signOuter inner innerKey adv}[
        outer.strongValid (x.1.1, outerForgery x.2.2.1,
          certifiedHistory signOuter innerKey x.1.2 x.2.1) = true ∨
        ∃ guess ∈ (Finset.univ : Finset E₁), inner.strongValid ((innerKey (x.2.1 guess)).1,
          innerForgery x.2.2.1, project guess x.2.2.2) = true] := by
        refine prEvent_mono_of_support _ _ _ fun x hx hwin => ?_
        rcases strongValid_cases outer signOuter inner innerKey x.1.1 x.1.2 x.2.1 x.2.2.1
          x.2.2.2 (certified_of_mem_support_jointRun outer signOuter inner innerKey adv hx)
          hwin with h | h
        · exact .inl h
        · exact .inr ⟨x.2.2.1.1.1, Finset.mem_univ _, h⟩
    _ ≤ _ := (prEvent_or_le _ _ _).trans (add_le_add le_rfl (prEvent_exists_finset_le _ _ _))

end bound

end Assay.SyncHierarchy
