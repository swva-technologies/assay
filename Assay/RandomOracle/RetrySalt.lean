/-
  Assay - machine-checked cryptographic reference specifications
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/hatter6822/Orbcrypt/blob/main/LICENSE
-/

module
public import Assay.RandomOracle.Overlay
public import Assay.RandomOracle.Sampling
public import Assay.RandomOracle.TableOracle
public import VCVio.OracleComp.QueryTracking.SubSpec

/-!
# Signing by retrying salts

Hash-and-sign schemes such as salted UOV (its specification's Appendix A) sign a message by
drawing a fresh salt, hashing the message with it to a digest, and trying to sign the digest; on
failure they draw another salt, up to `K` attempts (`retrySign`, `retryLoop`). This file bounds
such a signer's chosen-message experiment in the random-oracle model by the experiment with a
programming simulator, which draws the signature first and programs the accepted digest, given
that the retrying core is close in distribution to that simulator
(`cmaExperiment_retrySign_le`). It is a game hop: the simulator's experiment still has to be
bounded, for instance by `signerGame_progSigner_le` and a no-message bound. Four signer hops get
there:

* against the random oracle, every salted digest the signer asks is fresh unless a salt repeats
  within the signature or hits a digest already cached (`measureETVDist_retrySign_le`, at most
  `(K · N + C(K, 2)) / |salts|` from a cache of `N` salted digests);
* the fresh signer is, in distribution, a core that ignores the cache plus writes of its rejected
  digests at independent hidden salts (`evalDistEq_freshSigner`);
* the hidden writes matter only when the adversary or the verifier asks a hidden entry: a split
  state with an answer tape and a flag bounds that by `qS · K · N / |salts|`
  (`prEvent_hiddenSigner_le`, `cmaExperiment_hiddenSigner_le`);
* the signer without hidden writes is within `δ` of the programming simulator `retrySim` per
  signature (`measureETVDist_plainSigner_le`).

`signerGame_progSigner_le` then turns the simulator's game into a no-message game plus the chance
that the judge asks a programmed input, both of which a scheme bounds separately.
-/

@[expose] public section

open OracleComp OracleSpec MeasureTheory ENNReal

namespace Assay.RandomOracle

variable {R X : Type} [SampleableType R] {ι₂ : Type} [DecidableEq ι₂]
  {hs₂ : OracleSpec ι₂}
  [∀ t, SampleableType (hs₂.Range t)] {k : ℕ}

/-- Salts of `k` bytes. -/
abbrev SaltK (k : ℕ) : Type := {b : ByteArray // b.size = k}

variable (R hs₂) in
/-- The hash functions of a salted scheme: the salted digest, and any others. -/
abbrev retrySpec : OracleSpec (ByteArray ⊕ ι₂) := (ByteArray →ₒ R) + hs₂

noncomputable section

/-- **Retrying salts**: up to `n` attempts, each with a fresh salt `ρ` and the digest of
`msg ‖ ρ`; an attempt succeeds when `attempt` accepts the digest, and its signature part is drawn
from the computation `attempt` returns. -/
def retryLoop (attempt : R → Option (ProbComp X)) (msg : ByteArray) :
    ℕ → OracleComp (unifSpec + retrySpec R hs₂) (Option (X × SaltK k))
  | 0 => pure none
  | n + 1 => do
    let ρ ← (liftM ($ᵗ SaltK k : ProbComp (SaltK k)) :
      OracleComp (unifSpec + retrySpec R hs₂) (SaltK k))
    let t ← liftM ((unifSpec + retrySpec R hs₂).query (.inr (.inl (msg ++ ρ.val))))
    match attempt t with
    | some px => do
      let x ← (liftM px : OracleComp (unifSpec + retrySpec R hs₂) X)
      pure (some (x, ρ))
    | none => retryLoop attempt msg n

/-- The same attempts against a cache, with every digest drawn fresh and written at `msg ‖ ρ`. -/
def freshLoop (attempt : R → Option (ProbComp X)) (msg : ByteArray) :
    ℕ → (retrySpec R hs₂).QueryCache →
      ProbComp (Option (X × SaltK k) × (retrySpec R hs₂).QueryCache)
  | 0, c => pure (none, c)
  | n + 1, c => do
    let ρ ← ($ᵗ SaltK k : ProbComp (SaltK k))
    let t ← ($ᵗ R : ProbComp R)
    let c' := c.cacheQuery (.inl (msg ++ ρ.val)) t
    match attempt t with
    | some px => do
      let x ← px
      pure (some (x, ρ), c')
    | none => freshLoop attempt msg n c'

variable (R hs₂) in
/-- The number of salted digests a cache holds. -/
def saltedNum (c : (retrySpec R hs₂).QueryCache) : ℕ∞ :=
  ({b : ByteArray | (c (.inl b)).isSome} : Set ByteArray).encard

variable (R hs₂) in
/-- The number of salted digests a cache holds, as a weight. -/
def saltedCount (c : (retrySpec R hs₂).QueryCache) : ℝ≥0∞ :=
  saltedNum R hs₂ c

omit [SampleableType R] [DecidableEq ι₂] [∀ t, SampleableType (hs₂.Range t)] in
/-- A fresh salt lands on a cached digest of `msg ‖ ·` with probability at most the number of
cached digests over the number of salts. -/
theorem prEvent_salt_cached_le (msg : ByteArray) (c : (retrySpec R hs₂).QueryCache) :
    Pr{let ρ ← ($ᵗ SaltK k : ProbComp (SaltK k))}[(c (.inl (msg ++ ρ.val))).isSome] ≤
      saltedCount R hs₂ c / Fintype.card (SaltK k) := by
  classical
  let _ : MeasurableSpace (SaltK k) := ⊤
  have hinj : Function.Injective fun ρ : SaltK k => msg ++ ρ.val := fun a b h =>
    Subtype.ext (Assay.Kat.Bytes.append_inj_of_size_eq_right h (a.2.trans b.2.symm)).2
  have hS : ({ρ : SaltK k | (c (.inl (msg ++ ρ.val))).isSome} : Set (SaltK k)).encard ≤
      ({b : ByteArray | (c (.inl b)).isSome} : Set ByteArray).encard := by
    rw [← hinj.encard_image]
    exact Set.encard_le_encard (by rintro _ ⟨ρ, hρ, rfl⟩; exact hρ)
  rw [prEvent_eq_evalDist_of_discrete]
  unfold saltedCount saltedNum
  generalize ({b : ByteArray | (c (.inl b)).isSome} : Set ByteArray).encard = N at hS
  induction N using ENat.recTopCoe with
  | top => simp [ENNReal.top_div_of_ne_top]
  | coe n => exact (SampleableType.evalDist_uniformSample_le_of_encard_le _ n hS).trans (by simp)

omit [SampleableType R] [∀ t, SampleableType (hs₂.Range t)] in
/-- Writing one entry adds at most one salted digest. -/
theorem saltedNum_cacheQuery_le (c : (retrySpec R hs₂).QueryCache) (t : ByteArray ⊕ ι₂)
    (u : (retrySpec R hs₂).Range t) :
    saltedNum R hs₂ (c.cacheQuery t u) ≤ saltedNum R hs₂ c + 1 := by
  classical
  unfold saltedNum
  have hsub : ({b : ByteArray | ((c.cacheQuery t u) (.inl b)).isSome} : Set ByteArray) ⊆
      insert (t.elim id fun _ => ByteArray.empty) {b | (c (.inl b)).isSome} := by
    intro b hb
    by_cases h : (Sum.inl b : ByteArray ⊕ ι₂) = t
    · subst h
      exact Set.mem_insert _ _
    · refine Set.mem_insert_of_mem _ ?_
      simpa [QueryCache.cacheQuery_of_ne _ _ h] using hb
  exact (Set.encard_le_encard hsub).trans (Set.encard_insert_le _ _)

omit [SampleableType R] [∀ t, SampleableType (hs₂.Range t)] in
/-- Writing one entry adds at most one salted digest, as a weight. -/
theorem saltedCount_cacheQuery_le (c : (retrySpec R hs₂).QueryCache) (t : ByteArray ⊕ ι₂)
    (u : (retrySpec R hs₂).Range t) :
    saltedCount R hs₂ (c.cacheQuery t u) ≤ saltedCount R hs₂ c + 1 := by
  unfold saltedCount
  exact_mod_cast saltedNum_cacheQuery_le c t u

/-- **Reading the cache or drawing fresh**: retrying salts against the random oracle from a
cache `c` is within `(n · N + C(n, 2)) / |salts|` of drawing every digest fresh, where `N` is the
number of salted digests `c` holds: the two differ only when a salt lands on a cached digest. -/
theorem measureETVDist_retryLoop_le (attempt : R → Option (ProbComp X)) (msg : ByteArray)
    (n : ℕ) (c : (retrySpec R hs₂).QueryCache) :
    letI : MeasurableSpace (Option (X × SaltK k) × (retrySpec R hs₂).QueryCache) := ⊤
    measureETVDist ((simulateQ (retrySpec R hs₂).romImpl
        (retryLoop (k := k) attempt msg n)).run c) (freshLoop attempt msg n c) ≤
      (n * saltedCount R hs₂ c + n.choose 2) / Fintype.card (SaltK k) := by
  let _ : MeasurableSpace (Option (X × SaltK k) × (retrySpec R hs₂).QueryCache) := ⊤
  induction n generalizing c with
  | zero => simp [retryLoop, freshLoop]
  | succ n ih =>
    simp only [retryLoop, simulateQ_bind, StateT.run_bind, simulateQ_romImpl_liftM_run,
      bind_map_left]
    simp only [freshLoop]
    refine (measureETVDist_bind_le_prEvent_add ($ᵗ SaltK k) _ _
      (fun ρ => (c (.inl (msg ++ ρ.val))).isSome = true)
      (δ := (n * (saltedCount R hs₂ c + 1) + n.choose 2) / Fintype.card (SaltK k))
      fun ρ _ hρ => ?_).trans ?_
    · have hnone : c (.inl (msg ++ ρ.val)) = none := by simpa using hρ
      simp [hnone]
      refine measureETVDist_bind_left_le_of_forall_le ($ᵗ R) _ _ fun t => ?_
      rcases h : attempt t with _ | px
      · refine (ih _).trans ?_
        gcongr
        exact saltedCount_cacheQuery_le _ _ _
      · simp [simulateQ_romImpl_liftM_run]
    · refine (add_le_add (prEvent_salt_cached_le msg c) le_rfl).trans (le_of_eq ?_)
      rw [ENNReal.div_add_div_same]
      congr 1
      have : ((n + 1).choose 2 : ℝ≥0∞) = n + n.choose 2 := by
        rw [Nat.choose_succ_succ', Nat.choose_one_right]
        push_cast
        rfl
      rw [this]
      push_cast
      ring

omit [∀ t, SampleableType (hs₂.Range t)] in
/-- Drawing fresh adds at most one salted digest per attempt. -/
theorem saltedCount_le_of_mem_support_freshLoop (attempt : R → Option (ProbComp X))
    (msg : ByteArray) (n : ℕ) (c : (retrySpec R hs₂).QueryCache)
    (z : Option (X × SaltK k) × (retrySpec R hs₂).QueryCache)
    (hz : z ∈ support (freshLoop attempt msg n c)) :
    saltedCount R hs₂ z.2 ≤ saltedCount R hs₂ c + n := by
  induction n generalizing c with
  | zero =>
    simp only [freshLoop, mem_support_pure_iff] at hz
    subst hz
    simp
  | succ n ih =>
    simp only [freshLoop, mem_support_bind_iff] at hz
    obtain ⟨ρ, -, t, -, hz⟩ := hz
    have h1 := saltedCount_cacheQuery_le c (.inl (msg ++ ρ.val)) t
    rcases h : attempt t with _ | px
    · rw [h] at hz
      refine (ih _ hz).trans ?_
      calc _ ≤ saltedCount R hs₂ c + 1 + n := add_le_add h1 le_rfl
        _ = _ := by push_cast; ring
    · rw [h] at hz
      simp only [mem_support_bind_iff, mem_support_pure_iff] at hz
      obtain ⟨x, -, rfl⟩ := hz
      exact h1.trans (add_le_add le_rfl (by exact_mod_cast Nat.le_add_left 1 n))

variable {A S : Type}

/-- **Signing by retrying salts**: draw the per-signature secret `a`, then retry salts up to `K`
times; the signature encodes the accepted part and its salt, or is `fail`. -/
def retrySign (init : ProbComp A) (attempt : A → R → Option (ProbComp X))
    (enc : X → SaltK k → S) (fail : S) (K : ℕ) (msg : ByteArray) :
    OracleComp (unifSpec + retrySpec R hs₂) S := do
  let a ← (liftM init : OracleComp (unifSpec + retrySpec R hs₂) A)
  let r ← retryLoop (k := k) (attempt a) msg K
  pure (r.elim fail fun z => enc z.1 z.2)

/-- The same signer with every digest drawn fresh and written to the cache. -/
def freshSigner (init : ProbComp A) (attempt : A → R → Option (ProbComp X))
    (enc : X → SaltK k → S) (fail : S) (K : ℕ) (msg : ByteArray)
    (c : (retrySpec R hs₂).QueryCache) : ProbComp (S × (retrySpec R hs₂).QueryCache) := do
  let a ← init
  let z ← freshLoop (attempt a) msg K c
  pure (z.1.elim fail fun z => enc z.1 z.2, z.2)

/-- The signer against the random oracle is within `(K · N + C(K, 2)) / |salts|` of the fresh
signer, from a cache holding `N` salted digests. -/
theorem measureETVDist_retrySign_le (init : ProbComp A) (attempt : A → R → Option (ProbComp X))
    (enc : X → SaltK k → S) (fail : S) (K : ℕ) (msg : ByteArray)
    (c : (retrySpec R hs₂).QueryCache) :
    letI : MeasurableSpace (S × (retrySpec R hs₂).QueryCache) := ⊤
    measureETVDist ((simulateQ (retrySpec R hs₂).romImpl
        (retrySign (k := k) init attempt enc fail K msg)).run c)
      (freshSigner init attempt enc fail K msg c) ≤
      (K * saltedCount R hs₂ c + K.choose 2) / Fintype.card (SaltK k) := by
  let _ : MeasurableSpace (S × (retrySpec R hs₂).QueryCache) := ⊤
  let _ : MeasurableSpace (Option (X × SaltK k) × (retrySpec R hs₂).QueryCache) := ⊤
  simp only [retrySign, freshSigner, simulateQ_bind, StateT.run_bind, simulateQ_romImpl_liftM_run,
    bind_map_left, simulateQ_pure, StateT.run_pure]
  refine measureETVDist_bind_left_le_of_forall_le init _ _ fun a => ?_
  let f : Option (X × SaltK k) × (retrySpec R hs₂).QueryCache →
      S × (retrySpec R hs₂).QueryCache :=
    fun z => (z.1.elim fail fun z => enc z.1 z.2, z.2)
  have h := measureETVDist_map_le (m := ProbComp)
    ((simulateQ (retrySpec R hs₂).romImpl (retryLoop (k := k) (attempt a) msg K)).run c)
    (freshLoop (attempt a) msg K c) f measurable_from_top
  simp only [f, map_eq_bind_pure_comp] at h
  exact h.trans (measureETVDist_retryLoop_le _ msg K c)

/-! ## The verifier inside the run -/

section Judge

variable {ι : Type} [DecidableEq ι] {hs : OracleSpec ι} [∀ t, SampleableType (hs.Range t)]
  {M PK SK S : Type}

/-- The adversary followed by the verifier on its forgery, as one run with the game's
oracles. -/
def withVerify (verify : PK → M → S → OracleComp (unifSpec + hs) Bool)
    (main : PK → OracleComp ((unifSpec + hs) + (M →ₒ S)) (M × S)) (pk : PK) :
    OracleComp ((unifSpec + hs) + (M →ₒ S)) (M × Bool) := do
  let z ← main pk
  let b ← OracleComp.liftComp (verify pk z.1 z.2) ((unifSpec + hs) + (M →ₒ S))
  pure (z.1, b)

open scoped Classical in
/-- **The chosen-message experiment with the verifier inside the run.** -/
theorem cmaExperiment_eq_withVerify (keygen : ProbComp (PK × SK))
    (verify : PK → M → S → OracleComp (unifSpec + hs) Bool)
    (signer : PK → SK → M → hs.QueryCache → ProbComp (S × hs.QueryCache))
    (main : PK → OracleComp ((unifSpec + hs) + (M →ₒ S)) (M × S)) :
    cmaExperiment keygen verify signer main = (do
      let (pk, sk) ← keygen
      let z ← (simulateQ (cmaImpl (signer pk sk)) (withVerify verify main pk)).run (∅, [])
      return (!z.2.2.wasQueried z.1.1 && z.1.2)) := by
  simp only [cmaExperiment, withVerify, simulateQ_bind, StateT.run_bind, cmaImpl,
    QueryImpl.simulateQ_add_liftComp_left, bind_map_left, simulateQ_pure,
    StateT.run_pure, pure_bind, StateT.run'_eq, bind_assoc]
  refine bind_congr fun _ => bind_congr fun z => ?_
  rw [run_simulateQ_cmaOracleImpl]
  simp

end Judge

/-! ## Writes at hidden salts -/

section Hidden

variable {K : ℕ}

/-- The all-zero salt, so that vectors of salts have a default entry. -/
instance : Inhabited (SaltK k) := ⟨⟨⟨Array.replicate k 0⟩, by simp [ByteArray.size]⟩⟩

variable (k K) in
/-- The salts of the rejected attempts of one signing. -/
abbrev HiddenSalts : Type := Vector (SaltK k) K

/-- Writing the rejected digests `ts` at `msg ‖ σ_j`, in order. -/
def writeHidden (msg : ByteArray) (σ : HiddenSalts k K) (ts : List R)
    (c : (retrySpec R hs₂).QueryCache) : (retrySpec R hs₂).QueryCache :=
  (σ.toList.zip ts).foldl (fun c p => c.cacheQuery (.inl (msg ++ p.1.val)) p.2) c

/-- Writing the accepted digest, if any. -/
def writeAcc (acc : Option (ByteArray × R)) (c : (retrySpec R hs₂).QueryCache) :
    (retrySpec R hs₂).QueryCache :=
  match acc with
  | none => c
  | some p => c.cacheQuery (.inl p.1) p.2

/-- Erasing the entry the accepted digest overwrites. -/
def eraseAcc (acc : Option (ByteArray × R)) (c : (retrySpec R hs₂).QueryCache) :
    (retrySpec R hs₂).QueryCache :=
  match acc with
  | none => c
  | some p => QueryCache.ofFn fun t => if t = .inl p.1 then none else c t

variable (k K) in
/-- **A signer with hidden writes**: it draws hidden salts, runs `core` for a signature, the
rejected digests and the accepted one, writes the rejected digests at the hidden salts and then
the accepted one. -/
def hiddenSigner {PK SK : Type}
    (core : PK → SK → ByteArray → ProbComp (S × List R × Option (ByteArray × R)))
    (pk : PK) (sk : SK) (msg : ByteArray) (c : (retrySpec R hs₂).QueryCache) :
    ProbComp (S × (retrySpec R hs₂).QueryCache) := do
  let σ ← $ᵗ HiddenSalts k K
  let z ← core pk sk msg
  pure (z.1, writeAcc z.2.2 (writeHidden msg σ z.2.1 c))

variable (k K) in
/-- The same signer without the hidden writes. -/
def plainSigner {PK SK : Type}
    (core : PK → SK → ByteArray → ProbComp (S × List R × Option (ByteArray × R)))
    (pk : PK) (sk : SK) (msg : ByteArray) (c : (retrySpec R hs₂).QueryCache) :
    ProbComp (S × (retrySpec R hs₂).QueryCache) := do
  let _σ ← $ᵗ HiddenSalts k K
  let z ← core pk sk msg
  pure (z.1, writeAcc z.2.2 c)

variable (R hs₂ S) in
/-- The split state: the cache off the hidden entries, the hidden entries, the log and a flag
raised when a hash query asks a hidden entry. -/
abbrev SplitState : Type :=
  (retrySpec R hs₂).QueryCache × (retrySpec R hs₂).QueryCache ×
    QueryLog (ByteArray →ₒ S) × Bool

variable (R hs₂ S) in
/-- The oracles of the chosen-message game on byte-string messages. -/
abbrev CmaSpec := (unifSpec + retrySpec R hs₂) + (ByteArray →ₒ S)

/-- One query of the split game given the hidden salts of a signing. Hash queries read the cache
off the hidden entries, and raise the flag at a hidden entry; with `reads` they answer from it
there instead. -/
def splitUse (core : ByteArray → ProbComp (S × List R × Option (ByteArray × R)))
    (reads : Bool) :
    (t : (CmaSpec R hs₂ S).Domain) → HiddenSalts k K →
      StateT (SplitState R hs₂ S) ProbComp ((CmaSpec R hs₂ S).Range t)
  | .inl (.inl n), _ => StateT.mk fun s =>
      (fun z => (z.1, (z.2, s.2))) <$> ((retrySpec R hs₂).romImpl (.inl n)).run s.1
  | .inl (.inr t), _ => StateT.mk fun s =>
      match reads, s.2.1 t with
      | true, some u => pure (u, (s.1, s.2.1, s.2.2.1, true))
      | _, h => (fun z => (z.1, (z.2, s.2.1, s.2.2.1, s.2.2.2 || h.isSome))) <$>
          ((retrySpec R hs₂).romImpl (.inr t)).run s.1
  | .inr msg, σ => StateT.mk fun s => do
      let z ← core msg
      pure (z.1, (writeAcc z.2.2 s.1, eraseAcc z.2.2 (writeHidden msg σ z.2.1 s.2.1),
        s.2.2.1 ++ [⟨msg, z.1⟩], s.2.2.2))

variable (R hs₂ S) in
/-- Whether a query of the game is a signing query. -/
def isSignQ : (CmaSpec R hs₂ S).Domain → Bool
  | .inl _ => false
  | .inr _ => true

variable (k K) in
/-- **The split game**: signing queries draw their hidden salts. -/
def splitImpl (core : ByteArray → ProbComp (S × List R × Option (ByteArray × R)))
    (reads : Bool) :
    QueryImpl (CmaSpec R hs₂ S) (StateT (SplitState R hs₂ S) ProbComp) :=
  drawImpl ⟨fun t => splitUse (k := k) (K := K) core reads t default⟩ (isSignQ R hs₂ S)
    (splitUse (k := k) (K := K) core reads)

omit [SampleableType R] [∀ t, SampleableType (hs₂.Range t)] in
/-- Hidden writes below an overlay are hidden writes through it. -/
theorem overlayCache_foldl_cacheQuery (msg : ByteArray) (l : List (SaltK k × R))
    (H c : (retrySpec R hs₂).QueryCache) :
    overlayCache (l.foldl (fun c p => c.cacheQuery (.inl (msg ++ p.1.val)) p.2) H) c =
      l.foldl (fun c p => c.cacheQuery (.inl (msg ++ p.1.val)) p.2) (overlayCache H c) := by
  induction l generalizing H with
  | nil => rfl
  | cons p l ih =>
    simp only [List.foldl_cons]
    rw [ih, overlayCache_cacheQuery_left]

omit [SampleableType R] [∀ t, SampleableType (hs₂.Range t)] in
/-- The hidden entries written to the overlay are written through it. -/
theorem overlayCache_writeHidden (msg : ByteArray) (σ : HiddenSalts k K) (ts : List R)
    (H c : (retrySpec R hs₂).QueryCache) :
    overlayCache (writeHidden msg σ ts H) c = writeHidden msg σ ts (overlayCache H c) :=
  overlayCache_foldl_cacheQuery msg _ H c

omit [SampleableType R] [∀ t, SampleableType (hs₂.Range t)] in
/-- The accepted digest, written below the overlay and erased from it, is written through it. -/
theorem overlayCache_eraseAcc_writeAcc (acc : Option (ByteArray × R))
    (H c : (retrySpec R hs₂).QueryCache) :
    overlayCache (eraseAcc acc H) (writeAcc acc c) = writeAcc acc (overlayCache H c) := by
  rcases acc with _ | ⟨b, u⟩
  · rfl
  · refine QueryCache.ext fun t => ?_
    by_cases h : t = .inl b
    · subst h
      simp [eraseAcc, writeAcc, QueryCache.cacheQuery_self]
    · simp [eraseAcc, writeAcc, h]

/-- The split game with reads, seen through its overlay, is the game with hidden writes, one
query at a time. -/
theorem map_run_splitImpl_true_query {PK SK : Type}
    (core : PK → SK → ByteArray → ProbComp (S × List R × Option (ByteArray × R)))
    (pk : PK) (sk : SK) (t : (CmaSpec R hs₂ S).Domain) (s : SplitState R hs₂ S) :
    Prod.map id (fun s : SplitState R hs₂ S => (overlayCache s.2.1 s.1, s.2.2.1)) <$>
        ((splitImpl k K (core pk sk) true) t).run s =
      ((cmaImpl (hiddenSigner k K core pk sk)) t).run (overlayCache s.2.1 s.1, s.2.2.1) := by
  obtain ⟨c, H, log, f⟩ := s
  rcases t with (n | t) | msg
  · simp [splitImpl, drawImpl, isSignQ, splitUse, cmaImpl, cmaOracleImpl, unifFwdImpl,
      QueryImpl.liftTarget_apply]
  · simp only [splitImpl, drawImpl, isSignQ, Bool.false_eq_true, ↓reduceIte]
    rcases hH : H t with _ | u
    · simp only [splitUse, hH, cmaImpl, cmaOracleImpl, QueryImpl.add_apply_inl,
        StateT.run_mk, Option.isSome_none, Bool.or_false, Functor.map_map]
      erw [randomOracle.run_eq, randomOracle.run_eq]
      have hov : (overlayCache H c) t = c t := by simp [hH]
      rw [hov]
      rcases hc : c t with _ | u
      · simp [overlayCache_cacheQuery_right _ _ hH]
      · simp
    · simp [splitUse, hH, cmaImpl, cmaOracleImpl]
  · simp [splitImpl, drawImpl, isSignQ, splitUse, cmaImpl, cmaSignImpl, hiddenSigner,
      overlayCache_writeHidden, overlayCache_eraseAcc_writeAcc]

/-- The split game without reads, forgetting the hidden entries, is the game without hidden
writes, one query at a time. -/
theorem map_run_splitImpl_false_query {PK SK : Type}
    (core : PK → SK → ByteArray → ProbComp (S × List R × Option (ByteArray × R)))
    (pk : PK) (sk : SK) (t : (CmaSpec R hs₂ S).Domain) (s : SplitState R hs₂ S) :
    Prod.map id (fun s : SplitState R hs₂ S => (s.1, s.2.2.1)) <$>
        ((splitImpl k K (core pk sk) false) t).run s =
      ((cmaImpl (plainSigner k K core pk sk)) t).run (s.1, s.2.2.1) := by
  obtain ⟨c, H, log, f⟩ := s
  rcases t with (n | t) | msg
  · simp [splitImpl, drawImpl, isSignQ, splitUse, cmaImpl, cmaOracleImpl, unifFwdImpl,
      QueryImpl.liftTarget_apply]
  · simp [splitImpl, drawImpl, isSignQ, splitUse, cmaImpl, cmaOracleImpl]
  · simp [splitImpl, drawImpl, isSignQ, splitUse, cmaImpl, cmaSignImpl, plainSigner]

/-- **The split games agree until the flag**: they differ only at a hash query asking a hidden
entry, which raises the flag in both. -/
theorem agreeUntilBad_splitImpl
    (core : ByteArray → ProbComp (S × List R × Option (ByteArray × R))) :
    QueryImpl.AgreeUntilBad (splitImpl (hs₂ := hs₂) k K core true)
      (splitImpl (hs₂ := hs₂) k K core false)
      fun s => s.2.2.2 = true := by
  refine QueryImpl.AgreeUntilBad.of_run_eq_or_bad fun t s hs => ?_
  obtain ⟨c, H, log, f⟩ := s
  simp only at hs
  rcases t with (n | t) | msg
  · exact .inl rfl
  · rcases hH : H t with _ | u
    · left
      simp [splitImpl, drawImpl, isSignQ, splitUse, hH]
    · right
      simp [splitImpl, drawImpl, isSignQ, splitUse, hH]
  · exact .inl rfl

/-- The flag of the split game stays raised. -/
theorem preservesInv_splitImpl
    (core : ByteArray → ProbComp (S × List R × Option (ByteArray × R)))
    (reads : Bool) :
    QueryImpl.PreservesInv (splitImpl (hs₂ := hs₂) k K core reads) fun s => s.2.2.2 = true := by
  intro t s hs z hz
  obtain ⟨c, H, log, f⟩ := s
  simp only at hs
  subst hs
  rcases t with (n | t) | msg
  · simp [splitImpl, drawImpl, isSignQ, splitUse] at hz
    obtain ⟨_, _, -, rfl⟩ := hz
    rfl
  · simp only [splitImpl, drawImpl, isSignQ, Bool.false_eq_true, ↓reduceIte] at hz
    rcases reads <;> rcases hH : H t with _ | u <;>
      simp [splitUse, hH] at hz <;> obtain ⟨_, _, -, rfl⟩ := hz <;> rfl
  · simp [splitImpl, drawImpl, isSignQ, splitUse] at hz
    obtain ⟨_, _, _, _, -, rfl⟩ := hz
    rfl

omit [SampleableType R] [DecidableEq ι₂] [∀ t, SampleableType (hs₂.Range t)] in
/-- An entry of a uniform vector is uniform. -/
theorem prEvent_uniformVector_getElem {α : Type} [SampleableType α] [Fintype α] (n : ℕ)
    (j : Fin n) (P : α → Prop) :
    Pr{let σ ← ($ᵗ Vector α n : ProbComp (Vector α n))}[P σ[j]] =
      Pr{let a ← ($ᵗ α : ProbComp α)}[P a] := by
  induction n with
  | zero => exact j.elim0
  | succ m ih =>
    have hbij :
        Function.Bijective (Function.uncurry fun (σ : Vector α m) (a : α) => σ.push a) :=
      ⟨fun x y h => Prod.ext (Vector.push_eq_push.mp h).2 (Vector.push_eq_push.mp h).1,
        fun x => ⟨(x.pop, x.back), Vector.push_pop_back x⟩⟩
    rw [← SampleableType.prEvent_uniformSample_pair_of_bijective hbij
      (fun σ : Vector α (m + 1) => P σ[j])]
    by_cases hj : (j : ℕ) < m
    · have h1 : ∀ (σ : Vector α m) (a : α), (σ.push a)[j] = σ[(⟨j, hj⟩ : Fin m)] :=
        fun σ a => Vector.getElem_push_lt hj
      simp only [h1]
      have h := prEvent_bind_bind_and ($ᵗ Vector α m) ($ᵗ α)
        (fun σ : Vector α m => P σ[(⟨j, hj⟩ : Fin m)]) (fun _ => True)
      simp only [and_true] at h
      rw [h, (SampleableType.prEvent_uniformSample_eq_one_iff (fun _ ↦ True)).mpr
        (fun _ ↦ trivial), mul_one,
        ih ⟨j, hj⟩]
    · have hjm : (j : ℕ) = m := by omega
      have h1 : ∀ (σ : Vector α m) (a : α), (σ.push a)[j] = a := fun σ a => by
        simp only [Fin.getElem_fin, hjm]
        exact Vector.getElem_push_eq
      simp only [h1]
      have h := prEvent_bind_bind_and ($ᵗ Vector α m) ($ᵗ α) (fun _ => True) P
      simp only [true_and] at h
      rw [h, (SampleableType.prEvent_uniformSample_eq_one_iff (fun _ ↦ True)).mpr
        (fun _ ↦ trivial), one_mul]

omit [SampleableType R] [DecidableEq ι₂] [∀ t, SampleableType (hs₂.Range t)] in
/-- A uniform vector of hidden salts puts some salt on a cached digest of `msg ‖ ·` with
probability at most `K` times the number of cached digests over the number of salts. -/
theorem prEvent_hiddenSalts_cached_le (msg : ByteArray) (c : (retrySpec R hs₂).QueryCache) :
    Pr{let σ ← ($ᵗ HiddenSalts k K : ProbComp (HiddenSalts k K))}[
        ∃ j : Fin K, (c (.inl (msg ++ σ[j].val))).isSome] ≤
      K * (saltedCount R hs₂ c / Fintype.card (SaltK k)) := by
  refine (prEvent_exists_le_card_mul _ (fun (j : Fin K) (σ : HiddenSalts k K) =>
    (c (.inl (msg ++ σ[j].val))).isSome = true) fun j => ?_).trans (by rw [Fintype.card_fin])
  rw [prEvent_uniformVector_getElem K j (fun ρ : SaltK k => (c (.inl (msg ++ ρ.val))).isSome)]
  exact prEvent_salt_cached_le msg c

omit [SampleableType R] [DecidableEq ι₂] [∀ t, SampleableType (hs₂.Range t)] in
/-- **The tape of hidden salts against a cache**: pairing the `m` signings of a log with a tape
of `m` uniform vectors of hidden salts, some hidden salt lands on a cached digest of its message
with probability at most `m · K · N / |salts|`, for a cache holding `N` salted digests. -/
theorem prEvent_tapeList_cached_le (c : (retrySpec R hs₂).QueryCache) (m : ℕ)
    (log : QueryLog (ByteArray →ₒ S)) :
    Pr{let τ ← AnswerTape.tapeList (HiddenSalts k K) m}[
        ∃ p ∈ τ.zip log, ∃ j : Fin K, (c (.inl (p.2.1 ++ p.1[j].val))).isSome] ≤
      m * (K * (saltedCount R hs₂ c / Fintype.card (SaltK k))) := by
  induction m generalizing log with
  | zero => simp
  | succ m ih =>
    rcases log with _ | ⟨e, log⟩
    · simp
    · rw [AnswerTape.tapeList_succ]
      simp only [List.zip_cons_cons, List.mem_cons, exists_eq_or_imp, prEvent_norm]
      set A : HiddenSalts k K → Prop :=
        fun a => ∃ j : Fin K, (c (.inl (e.1 ++ a[j].val))).isSome = true
      set B : List (HiddenSalts k K) → Prop := fun l =>
        ∃ p ∈ l.zip log, ∃ j : Fin K, (c (.inl (p.2.1 ++ p.1[j].val))).isSome = true
      have key := prEvent_or_le (do
        let a ← ($ᵗ HiddenSalts k K : ProbComp (HiddenSalts k K))
        let l ← AnswerTape.tapeList (HiddenSalts k K) m
        pure (a, l)) (fun z => A z.1) (fun z => B z.2)
      simp only [prEvent_norm] at key
      refine key.trans ?_
      have hA := prEvent_bind_bind_and ($ᵗ HiddenSalts k K)
        (AnswerTape.tapeList (HiddenSalts k K) m) A (fun _ => True)
      have hB := prEvent_bind_bind_and ($ᵗ HiddenSalts k K)
        (AnswerTape.tapeList (HiddenSalts k K) m) (fun _ => True) B
      simp only [and_true, true_and] at hA hB
      rw [hA, hB]
      simp only [prEvent_true_eq_one, mul_one, one_mul]
      refine (add_le_add (prEvent_hiddenSalts_cached_le e.1 c) (ih log)).trans (le_of_eq ?_)
      push_cast
      ring

/-- A pair of a list with a prefix of another list is a pair of it with the whole list. -/
theorem mem_zip_append {α β : Type} {τ : List α} {l l' : List β} {p : α × β}
    (h : p ∈ τ.zip l) : p ∈ τ.zip (l ++ l') := by
  induction τ generalizing l with
  | nil => simp at h
  | cons a τ ih =>
    cases l with
    | nil => simp at h
    | cons b l =>
      simp only [List.cons_append, List.zip_cons_cons, List.mem_cons] at h ⊢
      exact h.imp_right ih

/-- The entry of `τ` after the first `l.length` is paired with the entry appended to `l`. -/
theorem mem_zip_append_of_drop_eq {α β : Type} {τ : List α} {l : List β} {r : α}
    {rest : List α}
    (h : τ.drop l.length = r :: rest) (e : β) : (r, e) ∈ τ.zip (l ++ [e]) := by
  induction l generalizing τ with
  | nil => simp only [List.length_nil, List.drop_zero] at h; simp [h]
  | cons b l ih =>
    cases τ with
    | nil => simp at h
    | cons a τ =>
      simp only [List.length_cons, List.drop_succ_cons] at h
      simp only [List.cons_append, List.zip_cons_cons, List.mem_cons]
      exact .inr (ih h)

variable (k K) in
/-- **The bad event of a tape of hidden salts**: more signings than the tape holds, or a hidden
salt of the tape paired with the message of its signing on a cached digest. -/
def TapeBad (τ : List (HiddenSalts k K)) (c : (retrySpec R hs₂).QueryCache)
    (log : QueryLog (ByteArray →ₒ S)) : Prop :=
  τ.length < log.length ∨
    ∃ p ∈ τ.zip log, ∃ j : Fin K, (c (.inl (p.2.1 ++ p.1[j].val))).isSome = true

omit [SampleableType R] [DecidableEq ι₂] [∀ t, SampleableType (hs₂.Range t)] in
/-- The bad event persists as the cache and the log grow. -/
theorem TapeBad.mono {τ : List (HiddenSalts k K)} {c c' : (retrySpec R hs₂).QueryCache}
    {log : QueryLog (ByteArray →ₒ S)} (l : QueryLog (ByteArray →ₒ S))
    (h : TapeBad k K τ c log)
    (hc : ∀ t, (c t).isSome = true → (c' t).isSome = true) : TapeBad k K τ c' (log ++ l) := by
  rcases h with h | ⟨p, hp, j, hj⟩
  · exact .inl (h.trans_le (by simp))
  · exact .inr ⟨p, mem_zip_append hp, j, hc _ hj⟩

omit [SampleableType R] [∀ t, SampleableType (hs₂.Range t)] in
/-- The entries of hidden writes are the old ones and those at the hidden salts. -/
theorem isSome_writeHidden {msg : ByteArray} {σ : HiddenSalts k K} {ts : List R}
    {c : (retrySpec R hs₂).QueryCache} {t : ByteArray ⊕ ι₂}
    (h : (writeHidden msg σ ts c t).isSome = true) :
    (c t).isSome = true ∨ ∃ j : Fin K, t = .inl (msg ++ σ[j].val) := by
  have key : ∀ (l : List (SaltK k × R)) (c : (retrySpec R hs₂).QueryCache),
      ((l.foldl (fun c p => c.cacheQuery (.inl (msg ++ p.1.val)) p.2) c) t).isSome = true →
        (c t).isSome = true ∨ ∃ p ∈ l, t = .inl (msg ++ p.1.val) := by
    intro l
    induction l with
    | nil => exact fun c h => .inl h
    | cons p l ih =>
      intro c h
      rcases ih _ h with h | ⟨q, hq, rfl⟩
      · rcases (QueryCache.isSome_cacheQuery_apply_iff _ _).mp h with h | h
        · exact .inr ⟨p, List.mem_cons_self, h⟩
        · exact .inl h
      · exact .inr ⟨q, List.mem_cons_of_mem _ hq, rfl⟩
  rcases key _ c h with h | ⟨p, hp, rfl⟩
  · exact .inl h
  · obtain ⟨i, hi, hpi⟩ := List.mem_iff_getElem.mp (List.of_mem_zip hp).1
    refine .inr ⟨⟨i, by simpa using hi⟩, ?_⟩
    simp only [Vector.getElem_toList] at hpi
    simp [Fin.getElem_fin, hpi]

variable (k K) in
/-- The split game with the hidden salts taken off a tape. -/
def tapeSplitImpl (core : ByteArray → ProbComp (S × List R × Option (ByteArray × R)))
    (reads : Bool) :
    QueryImpl (CmaSpec R hs₂ S)
      (StateT (SplitState R hs₂ S × List (HiddenSalts k K)) ProbComp) :=
  tapeDrawImpl ⟨fun t => splitUse (k := k) (K := K) core reads t default⟩ (isSignQ R hs₂ S)
    (splitUse (k := k) (K := K) core reads)

variable (k K) in
/-- The invariant of the split game on a tape `τ`: the rest of the tape follows the signings,
the flag implies the bad event, and every hidden entry is at a hidden salt of the tape. -/
def TapeInv (τ : List (HiddenSalts k K)) (s : SplitState R hs₂ S × List (HiddenSalts k K)) :
    Prop :=
  s.2 = τ.drop s.1.2.2.1.length ∧ (s.1.2.2.2 = true → TapeBad k K τ s.1.1 s.1.2.2.1) ∧
    ∀ t, (s.1.2.1 t).isSome = true → τ.length < s.1.2.2.1.length ∨
      ∃ p ∈ τ.zip s.1.2.2.1, ∃ j : Fin K, t = .inl (p.2.1 ++ p.1[j].val)

/-- The split game without reads keeps the invariant. -/
theorem tapeInv_tapeSplitImpl
    (core : ByteArray → ProbComp (S × List R × Option (ByteArray × R)))
    (τ : List (HiddenSalts k K)) (t : (CmaSpec R hs₂ S).Domain)
    (s : SplitState R hs₂ S × List (HiddenSalts k K)) (hs : TapeInv k K τ s)
    (z) (hz : z ∈ support ((tapeSplitImpl k K core false t).run s)) : TapeInv k K τ z.2 := by
  obtain ⟨⟨c, H, log, f⟩, rest⟩ := s
  obtain ⟨hrest, hf, hH⟩ := hs
  simp only at hrest hf hH
  rcases t with (n | t) | msg
  · simp [tapeSplitImpl, tapeDrawImpl, isSignQ, splitUse, unifFwdImpl,
      QueryImpl.liftTarget_apply] at hz
    obtain ⟨_, _, -, rfl⟩ := hz
    exact ⟨hrest, hf, hH⟩
  · simp [tapeSplitImpl, tapeDrawImpl, isSignQ, splitUse] at hz
    -- the new cache keeps the old entries and holds `t`
    have hgrow : ∀ c' : (retrySpec R hs₂).QueryCache,
        (∀ t', (c t').isSome = true → (c' t').isSome = true) → (c' t).isSome = true →
        ∀ f', (f' = true → f = true ∨ (H t).isSome = true) →
        TapeInv k K τ
          (((c', H, log, f'), rest) : SplitState R hs₂ S × List (HiddenSalts k K)) := by
      intro c' hc hct f' hf'
      refine ⟨hrest, fun h => ?_, hH⟩
      rcases hf' h with h | h
      · simpa using (hf h).mono [] hc
      · rcases hH t h with h | ⟨p, hp, j, rfl⟩
        · exact .inl h
        · exact .inr ⟨p, hp, j, hct⟩
    rcases hc : c t with _ | u
    · simp [hc] at hz
      obtain ⟨_, _, _, rfl⟩ := hz
      refine hgrow _ (fun t' h => ?_) (by simp) _ (by simp)
      exact (QueryCache.isSome_cacheQuery_apply_iff _ _).mpr (.inr h)
    · simp [hc] at hz
      obtain ⟨rfl, rfl⟩ := hz
      exact hgrow _ (fun _ h => h) (by simp [hc]) _ (by simp)
  · have hnew : ∀ (r : HiddenSalts k K) (rest' : List (HiddenSalts k K))
        (a : S × List R × Option (ByteArray × R))
        (e : (t : (ByteArray →ₒ S).Domain) × (ByteArray →ₒ S).Range t), e.1 = msg →
        (τ.length < (log ++ [e]).length ∨ (r, e) ∈ τ.zip (log ++ [e])) →
        rest' = τ.drop (log ++ [e]).length →
        TapeInv k K τ (((writeAcc a.2.2 c, eraseAcc a.2.2 (writeHidden msg r a.2.1 H),
          log ++ [e], f), rest') : SplitState R hs₂ S × List (HiddenSalts k K)) := by
      intro r rest' a e he hr hrest'
      refine ⟨hrest', fun h => (hf h).mono _ fun t ht => ?_, fun t ht => ?_⟩
      · rcases a with ⟨_, _, _ | ⟨b, u⟩⟩
        · exact ht
        · exact (QueryCache.isSome_cacheQuery_apply_iff _ _).mpr (.inr ht)
      · have ht' : (writeHidden msg r a.2.1 H t).isSome = true := by
          rcases a with ⟨_, _, _ | ⟨b, u⟩⟩
          · exact ht
          · simp only [eraseAcc, QueryCache.ofFn_apply] at ht
            split_ifs at ht
            · exact absurd ht (by simp)
            · exact ht
        rcases isSome_writeHidden ht' with ht' | ⟨j, rfl⟩
        · rcases hH t ht' with h | ⟨p, hp, j, rfl⟩
          · exact .inl (h.trans_le (by simp))
          · exact .inr ⟨p, mem_zip_append hp, j, rfl⟩
        · rcases hr with hr | hr
          · exact .inl hr
          · exact .inr ⟨_, hr, j, by simp [he]⟩
    rcases rest with _ | ⟨r, rest⟩
    · simp [tapeSplitImpl, tapeDrawImpl, isSignQ, splitUse] at hz
      obtain ⟨r, a, ts, acc, -, rfl⟩ := hz
      have hle : τ.length ≤ log.length := List.drop_eq_nil_iff.mp hrest.symm
      refine hnew r [] (a, ts, acc) _ rfl (.inl (by simp; omega)) ?_
      exact (List.drop_eq_nil_of_le (by simp; omega)).symm
    · simp [tapeSplitImpl, tapeDrawImpl, isSignQ, splitUse] at hz
      obtain ⟨a, ts, acc, -, rfl⟩ := hz
      refine hnew r rest (a, ts, acc) _ rfl (.inr (mem_zip_append_of_drop_eq hrest.symm _)) ?_
      rw [List.length_append, List.length_singleton, ← List.drop_drop, ← hrest]
      rfl

/-- The split game without reads on a tape, forgetting the hidden entries and the tape, is the
game without hidden writes in distribution, one query at a time. -/
theorem evalDistEq_map_run_tapeSplitImpl_query {PK SK : Type}
    (core : PK → SK → ByteArray → ProbComp (S × List R × Option (ByteArray × R)))
    (pk : PK) (sk : SK) (t : (CmaSpec R hs₂ S).Domain)
    (s : SplitState R hs₂ S × List (HiddenSalts k K)) :
    (Prod.map id (fun s : SplitState R hs₂ S × List (HiddenSalts k K) => (s.1.1, s.1.2.2.1)) <$>
        ((tapeSplitImpl k K (core pk sk) false) t).run s) =ᵈ
      ((cmaImpl (plainSigner k K core pk sk)) t).run (s.1.1, s.1.2.2.1) := by
  obtain ⟨⟨c, H, log, f⟩, rest⟩ := s
  rcases t with (n | t) | msg
  · simp [tapeSplitImpl, tapeDrawImpl, isSignQ, splitUse, cmaImpl, cmaOracleImpl, unifFwdImpl,
      QueryImpl.liftTarget_apply]
  · simp [tapeSplitImpl, tapeDrawImpl, isSignQ, splitUse, cmaImpl, cmaOracleImpl]
  · rcases rest with _ | ⟨r, rest⟩
    · simp [tapeSplitImpl, tapeDrawImpl, isSignQ, splitUse, cmaImpl, cmaSignImpl, plainSigner]
    · simp only [tapeSplitImpl, tapeDrawImpl, isSignQ, splitUse, cmaImpl, cmaSignImpl,
        plainSigner]
      simp
      exact (OracleComp.EvalDistEq.bind_const _ _).symm

omit [SampleableType R] [DecidableEq ι₂] [∀ t, SampleableType (hs₂.Range t)] in
/-- A tape of `m` hidden-salt vectors has length `m`. -/
theorem length_of_mem_support_tapeList {m : ℕ} {τ : List (HiddenSalts k K)}
    (h : τ ∈ support (AnswerTape.tapeList (HiddenSalts k K) m)) : τ.length = m := by
  rw [AnswerTape.tapeList_eq_map_answerTape] at h
  simp only [support_map, Set.mem_image] at h
  obtain ⟨f, -, rfl⟩ := h
  simp

/-- **The flag of the split game without reads**: for a game whose runs without hidden writes
make at most `qS` signings and leave at most `N` salted digests cached, a hash query asks a
hidden entry with probability at most `qS · K · N / |salts|`. -/
theorem prEvent_splitImpl_flag_le {PK SK α : Type}
    (core : PK → SK → ByteArray → ProbComp (S × List R × Option (ByteArray × R)))
    (pk : PK) (sk : SK) (oa : OracleComp (CmaSpec R hs₂ S) α)
    (c₀ : (retrySpec R hs₂).QueryCache)
    (qS : ℕ) (N : ℝ≥0∞)
    (hlog : ∀ z ∈ support
        ((simulateQ (cmaImpl (plainSigner k K core pk sk)) oa).run (c₀, [])),
      z.2.2.length ≤ qS)
    (hN : ∀ z ∈ support ((simulateQ (cmaImpl (plainSigner k K core pk sk)) oa).run (c₀, [])),
      saltedCount R hs₂ z.2.1 ≤ N) :
    Pr{let z ← (simulateQ (splitImpl k K (core pk sk) false) oa).run (c₀, ∅, [], false)}[
        z.2.2.2.2 = true] ≤ qS * (K * (N / Fintype.card (SaltK k))) := by
  set s₀ : SplitState R hs₂ S := (c₀, ∅, [], false)
  -- Draw the hidden salts ahead, on a tape of `qS` vectors.
  have h1 : Pr{let z ← (simulateQ (splitImpl k K (core pk sk) false) oa).run s₀}[
        z.2.2.2.2 = true] =
      Pr{let τ ← AnswerTape.tapeList (HiddenSalts k K) qS
         let z ← (simulateQ (tapeSplitImpl k K (core pk sk) false) oa).run (s₀, τ)}[
        z.2.1.2.2.2 = true] := by
    let _ : MeasurableSpace (α × SplitState R hs₂ S) := ⊤
    have h := EvalDistEq.of_evalDist_eq (evalDist_run_drawImpl_eq_tapeList
      ⟨fun t => splitUse (k := k) (K := K) (core pk sk) false t default⟩ (isSignQ R hs₂ S)
      (splitUse (k := k) (K := K) (core pk sk) false) oa s₀ qS)
    have := h.prEvent_eq fun z => z.2.2.2.2 = true
    simp only [map_bind, map_pure] at this
    unfold splitImpl tapeSplitImpl
    rw [this]
    simp only [prEvent_norm]
  rw [h1]
  -- The flag implies the bad event of the tape.
  have h2 :
      Pr{let τ ← AnswerTape.tapeList (HiddenSalts k K) qS
         let z ← (simulateQ (tapeSplitImpl k K (core pk sk) false) oa).run (s₀, τ)}[
        z.2.1.2.2.2 = true] ≤
      Pr{let τ ← AnswerTape.tapeList (HiddenSalts k K) qS
         let z ← (simulateQ (tapeSplitImpl k K (core pk sk) false) oa).run (s₀, τ)}[
        TapeBad k K τ z.2.1.1 z.2.1.2.2.1] := by
    refine prEvent_bind_mono_of_support _ _ _ fun τ _ => ?_
    refine prEvent_mono_of_support _ _ _ fun z hz hf => ?_
    have hinv := simulateQ_run_preserves_inv_of_query (tapeSplitImpl k K (core pk sk) false)
      (TapeInv k K τ) (fun t s hs z hz => tapeInv_tapeSplitImpl (core pk sk) τ t s hs z hz) oa
      (s₀, τ) ⟨by simp [s₀], by simp [s₀], by simp [s₀]⟩ z hz
    exact hinv.2.1 hf
  -- The run without reads, forgetting the hidden entries, does not depend on the tape.
  have h3 :
      Pr{let τ ← AnswerTape.tapeList (HiddenSalts k K) qS
         let z ← (simulateQ (tapeSplitImpl k K (core pk sk) false) oa).run (s₀, τ)}[
        TapeBad k K τ z.2.1.1 z.2.1.2.2.1] =
      Pr{let τ ← AnswerTape.tapeList (HiddenSalts k K) qS
         let w ← (simulateQ (cmaImpl (plainSigner k K core pk sk)) oa).run (c₀, [])}[
        TapeBad k K τ w.2.1 w.2.2] := by
    refine prEvent_bind_congr_of_support _ _ _ fun τ _ => ?_
    have h := evalDistEq_map_run_simulateQ_eq_of_query_evalDistEq_map_eq
      (tapeSplitImpl k K (core pk sk) false) (cmaImpl (plainSigner k K core pk sk))
      (fun s : SplitState R hs₂ S × List (HiddenSalts k K) => (s.1.1, s.1.2.2.1))
      (fun t s => evalDistEq_map_run_tapeSplitImpl_query core pk sk t s) oa (s₀, τ)
    have := h.prEvent_eq fun w => TapeBad k K τ w.2.1 w.2.2
    simp only [prEvent_norm] at this ⊢
    simpa [Prod.map] using this
  rw [h3] at h2
  refine h2.trans ?_
  rw [prEvent_bind_map_swap]
  suffices hw : ∀ w ∈ support
      ((simulateQ (cmaImpl (plainSigner k K core pk sk)) oa).run (c₀, [])),
      Pr{let τ ← AnswerTape.tapeList (HiddenSalts k K) qS}[TapeBad k K τ w.2.1 w.2.2] ≤
        qS * (K * (N / Fintype.card (SaltK k))) by
    have := prEvent_bind_le_of_forall_le_of_support (m := ProbComp)
      ((simulateQ (cmaImpl (plainSigner k K core pk sk)) oa).run (c₀, []))
      (fun w => (fun τ => TapeBad k K τ w.2.1 w.2.2) <$> AnswerTape.tapeList (HiddenSalts k K) qS)
      id (fun w h => by simpa using hw w h)
    simpa using this
  intro w hw
  refine (prEvent_or_le _ _ _).trans ?_
  rw [prEvent_eq_zero_of_forall_mem_support _ _ fun τ hτ => by
    rw [length_of_mem_support_tapeList hτ]; exact not_lt.mpr (hlog w hw), zero_add]
  refine (prEvent_tapeList_cached_le w.2.1 qS w.2.2).trans ?_
  gcongr
  exact hN w hw

/-- **Hidden writes cost the flag**: an event of the output and the log of the game with hidden
writes is at most as likely as in the game without them plus `qS · K · N / |salts|`, for a game
whose runs without hidden writes make at most `qS` signings and leave at most `N` salted digests
cached. -/
theorem prEvent_hiddenSigner_le {PK SK α : Type}
    (core : PK → SK → ByteArray → ProbComp (S × List R × Option (ByteArray × R)))
    (pk : PK) (sk : SK) (oa : OracleComp (CmaSpec R hs₂ S) α)
    (c₀ : (retrySpec R hs₂).QueryCache)
    (qS : ℕ) (N : ℝ≥0∞)
    (hlog : ∀ z ∈ support
        ((simulateQ (cmaImpl (plainSigner k K core pk sk)) oa).run (c₀, [])),
      z.2.2.length ≤ qS)
    (hN : ∀ z ∈ support ((simulateQ (cmaImpl (plainSigner k K core pk sk)) oa).run (c₀, [])),
      saltedCount R hs₂ z.2.1 ≤ N)
    (P : α × QueryLog (ByteArray →ₒ S) → Prop) :
    Pr{let z ← (simulateQ (cmaImpl (hiddenSigner k K core pk sk)) oa).run (c₀, [])}[
        P (z.1, z.2.2)] ≤
      Pr{let z ← (simulateQ (cmaImpl (plainSigner k K core pk sk)) oa).run (c₀, [])}[
        P (z.1, z.2.2)] + qS * (K * (N / Fintype.card (SaltK k))) := by
  have ht := OracleComp.map_run_simulateQ_eq_of_query_map_eq
    (splitImpl k K (core pk sk) true) (cmaImpl (hiddenSigner k K core pk sk))
    (fun s : SplitState R hs₂ S => (overlayCache s.2.1 s.1, s.2.2.1))
    (map_run_splitImpl_true_query core pk sk) oa (c₀, ∅, [], false)
  have hf := OracleComp.map_run_simulateQ_eq_of_query_map_eq
    (splitImpl k K (core pk sk) false) (cmaImpl (plainSigner k K core pk sk))
    (fun s : SplitState R hs₂ S => (s.1, s.2.2.1))
    (map_run_splitImpl_false_query core pk sk) oa (c₀, ∅, [], false)
  simp only [overlayCache_empty_left] at ht
  rw [← ht, ← hf]
  simp only [prEvent_norm, Functor.map_map]
  refine ((agreeUntilBad_splitImpl (core pk sk)).prEvent_simulateQ_run_le_add_bad_right
    (preservesInv_splitImpl (core pk sk) false) oa (c₀, ∅, [], false)
    (fun z => P (z.1, z.2.2.2.1))).trans ?_
  exact add_le_add (le_of_eq rfl) (prEvent_splitImpl_flag_le core pk sk oa c₀ qS N hlog hN)

omit [SampleableType R] [DecidableEq ι₂] [∀ t, SampleableType (hs₂.Range t)] in
/-- A uniform vector, read as a list, is a tape of independent uniform values. -/
theorem evalDistEq_toList_uniformVector {α : Type} [SampleableType α] [Fintype α] (n : ℕ) :
    (Vector.toList <$> ($ᵗ Vector α n : ProbComp (Vector α n))) =ᵈ
      AnswerTape.tapeList α n := by
  induction n with
  | zero =>
    rw [AnswerTape.tapeList_zero]
    have : (Vector.toList : Vector α 0 → List α) = fun _ => [] := by
      funext v; simp
    rw [this]
    exact OracleComp.EvalDistEq.map_const _ _
  | succ n ih =>
    let g : α → Vector α n → Vector α (n + 1) :=
      fun a v => ⟨#[a] ++ v.toArray, by simp [Nat.add_comm]⟩
    have hg : ∀ a v, (g a v).toList = a :: v.toList := fun a v => by
      simp [g, Vector.toList]
    have hbij : Function.Bijective (Function.uncurry g) := by
      refine ⟨fun x y h => ?_, fun w => ?_⟩
      · have h' := congrArg Vector.toList h
        simp only [Function.uncurry, hg, List.cons.injEq] at h'
        exact Prod.ext h'.1 (Vector.toList_inj.mp h'.2)
      · refine ⟨(w.toList.head (by simp), ⟨w.toList.tail.toArray, by simp⟩), ?_⟩
        refine Vector.toList_inj.mp ?_
        simp only [Function.uncurry, hg]
        simp
    rw [AnswerTape.tapeList_succ]
    refine (EvalDistEq.map_congr Vector.toList
      (SampleableType.evalDistEq_uniformSample_pair_of_bijective hbij).symm).trans ?_
    simp only [map_bind, map_pure, hg]
    exact EvalDistEq.bind_right _ fun a =>
      (by simpa only [bind_pure_comp, Functor.map_map] using EvalDistEq.map_congr (List.cons a) ih)

/-- Writing the rejected digests `ts` at `msg ‖ σ_j` for a list of salts, in order. -/
def writeHiddenL (msg : ByteArray) (σs : List (SaltK k)) (ts : List R)
    (c : (retrySpec R hs₂).QueryCache) : (retrySpec R hs₂).QueryCache :=
  (σs.zip ts).foldl (fun c p => c.cacheQuery (.inl (msg ++ p.1.val)) p.2) c

omit [SampleableType R] [∀ t, SampleableType (hs₂.Range t)] in
/-- The hidden writes at a vector of salts are the writes at its list of entries, in order. -/
theorem writeHidden_eq_writeHiddenL (msg : ByteArray) (σ : HiddenSalts k K) (ts : List R)
    (c : (retrySpec R hs₂).QueryCache) :
    writeHidden msg σ ts c = writeHiddenL msg σ.toList ts c :=
  rfl

/-- **The attempts without their salts**: up to `n` attempts, each with a fresh digest; it
returns the accepted signature part and salt, drawn only on acceptance, the rejected digests, and
the accepted salted digest. -/
def coreLoop (attempt : R → Option (ProbComp X)) (msg : ByteArray) :
    ℕ → ProbComp (Option (X × SaltK k) × List R × Option (ByteArray × R))
  | 0 => pure (none, [], none)
  | n + 1 => do
    let ρ ← ($ᵗ SaltK k : ProbComp (SaltK k))
    let t ← ($ᵗ R : ProbComp R)
    match attempt t with
    | some px => do
      let x ← px
      pure (some (x, ρ), [], some (msg ++ ρ.val, t))
    | none => do
      let z ← coreLoop attempt msg n
      pure (z.1, t :: z.2.1, z.2.2)

omit [∀ t, SampleableType (hs₂.Range t)] in
/-- **Fresh attempts are attempts with their rejected salts drawn ahead**: the rejected digests
are written at independent salts drawn first, then the accepted one. -/
theorem evalDistEq_freshLoop [Fintype (SaltK k)] (attempt : R → Option (ProbComp X))
    (msg : ByteArray) (n : ℕ) (c : (retrySpec R hs₂).QueryCache) :
    freshLoop (k := k) attempt msg n c =ᵈ (do
      let σs ← AnswerTape.tapeList (SaltK k) n
      let z ← coreLoop (k := k) attempt msg n
      pure (z.1, writeAcc z.2.2 (writeHiddenL msg σs z.2.1 c))) := by
  induction n generalizing c with
  | zero => simp [freshLoop, coreLoop, writeHiddenL, writeAcc]
  | succ n ih =>
    rw [AnswerTape.tapeList_succ]
    simp only [freshLoop, coreLoop, bind_assoc, pure_bind]
    refine (OracleComp.EvalDistEq.bind_bind_swap _ _ _).trans (EvalDistEq.symm ?_)
    refine (EvalDistEq.bind_right _ fun a => OracleComp.EvalDistEq.bind_bind_swap _ _ _).trans ?_
    refine (EvalDistEq.bind_right _ fun a => EvalDistEq.bind_right _ fun ρ =>
      OracleComp.EvalDistEq.bind_bind_swap _ _ _).trans ?_
    refine (EvalDistEq.bind_right _ fun a => OracleComp.EvalDistEq.bind_bind_swap _ _ _).trans ?_
    refine (OracleComp.EvalDistEq.bind_bind_swap _ _ _).trans ?_
    refine EvalDistEq.bind_right _ fun t => ?_
    rcases h : attempt t with _ | px
    · simp only [bind_assoc, pure_bind]
      refine (EvalDistEq.bind_right _ fun a => OracleComp.EvalDistEq.bind_const _ _).trans ?_
      refine EvalDistEq.bind_right _ fun a => ?_
      simp only [writeHiddenL, List.zip_cons_cons, List.foldl_cons] at ih ⊢
      exact (ih _).symm
    · simp only [bind_assoc, pure_bind, writeHiddenL, List.zip_nil_right, List.foldl_nil,
        writeAcc]
      refine EvalDistEq.trans (OracleComp.EvalDistEq.bind_const ($ᵗ SaltK k) _) ?_
      refine EvalDistEq.bind_right _ fun ρ => ?_
      exact OracleComp.EvalDistEq.bind_const (AnswerTape.tapeList (SaltK k) n) _

/-- The core of the retrying signer: the per-signature secret, then the attempts without their
salts. -/
def retryCore (init : ProbComp A) (attempt : A → R → Option (ProbComp X))
    (enc : X → SaltK k → S) (fail : S) (K : ℕ) (msg : ByteArray) :
    ProbComp (S × List R × Option (ByteArray × R)) := do
  let a ← init
  let z ← coreLoop (k := k) (attempt a) msg K
  pure (z.1.elim fail fun z => enc z.1 z.2, z.2)

omit [∀ t, SampleableType (hs₂.Range t)] in
/-- **The fresh signer writes its rejected digests at hidden salts**: it is the signer with
hidden writes over the retrying core, in distribution. -/
theorem evalDistEq_freshSigner [Fintype (SaltK k)] {PK SK : Type} (init : ProbComp A)
    (attempt : A → R → Option (ProbComp X)) (enc : X → SaltK k → S) (fail : S)
    (pk : PK) (sk : SK) (msg : ByteArray) (c : (retrySpec R hs₂).QueryCache) :
    freshSigner init attempt enc fail K msg c =ᵈ
      hiddenSigner k K (fun (_ : PK) (_ : SK) => retryCore init attempt enc fail K)
        pk sk msg c := by
  refine EvalDistEq.symm ?_
  simp only [hiddenSigner, retryCore, freshSigner, bind_assoc, pure_bind]
  refine (OracleComp.EvalDistEq.bind_bind_swap _ _ _).trans ?_
  refine EvalDistEq.bind_right _ fun a => ?_
  let G : List (SaltK k) → ProbComp (S × (retrySpec R hs₂).QueryCache) := fun l => do
    let z ← coreLoop (k := k) (attempt a) msg K
    pure (z.1.elim fail fun z => enc z.1 z.2, writeAcc z.2.2 (writeHiddenL msg l z.2.1 c))
  have h1 : (do
      let σ ← ($ᵗ HiddenSalts k K : ProbComp (HiddenSalts k K))
      let z ← coreLoop (k := k) (attempt a) msg K
      pure (z.1.elim fail fun z => enc z.1 z.2, writeAcc z.2.2 (writeHidden msg σ z.2.1 c))) =
      (Vector.toList <$> ($ᵗ HiddenSalts k K : ProbComp (HiddenSalts k K))) >>= G := by
    simp only [bind_map_left, G, writeHidden_eq_writeHiddenL]
  rw [h1]
  refine (EvalDistEq.bind_left (evalDistEq_toList_uniformVector K) G).trans ?_
  have h2 := EvalDistEq.map_congr
    (fun z : Option (X × SaltK k) × (retrySpec R hs₂).QueryCache =>
      (z.1.elim fail fun z => enc z.1 z.2, z.2)) (evalDistEq_freshLoop (attempt a) msg K c)
  simp only [map_bind, map_pure] at h2
  simpa only [bind_pure_comp, G] using h2.symm

/-- Uniform draws inside a programming simulator. -/
def retrySimUnif : QueryImpl unifSpec (OracleComp (SimSpec (ByteArray →ₒ R) hs₂)) :=
  ⟨fun n => liftM ((SimSpec (ByteArray →ₒ R) hs₂).query (.inl (.inl n)))⟩

/-- **The simulator of a retrying signer**: a signature and the salted digest to program, drawn
by `draw`; it programs the digest. -/
def retrySim (draw : ByteArray → ProbComp (S × Option (ByteArray × R))) (msg : ByteArray) :
    OracleComp (SimSpec (ByteArray →ₒ R) hs₂) S := do
  let z ← simulateQ (retrySimUnif (R := R) (hs₂ := hs₂)) (draw msg)
  match z.2 with
  | none => pure z.1
  | some p => do
    let _ ← liftM ((SimSpec (ByteArray →ₒ R) hs₂).query (.inr ⟨p.1, p.2⟩))
    pure z.1

/-- The simulator's uniform draws, run by the programming signer, leave the cache alone. -/
theorem run_simulateQ_progImpl_retrySimUnif {β : Type} (oa : ProbComp β)
    (c : ((ByteArray →ₒ R) + hs₂).QueryCache) :
    (simulateQ progImpl (simulateQ (retrySimUnif (R := R) (hs₂ := hs₂)) oa)).run c =
      (fun x => (x, c)) <$> oa := by
  induction oa using OracleComp.inductionOn generalizing c with
  | pure x => simp
  | query_bind n k ih =>
    simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind, map_bind]
    simp only [retrySimUnif, simulateQ_query, OracleQuery.input_query, OracleQuery.cont_query,
      id_map, progImpl]
    erw [QueryImpl.add_apply_inl, QueryImpl.add_apply_inl]
    simp [unifFwdImpl, QueryImpl.liftTarget_apply]
    exact bind_congr fun a => ih a c

/-- The programming signer of the simulator writes the drawn digest. -/
theorem progSigner_retrySim (draw : ByteArray → ProbComp (S × Option (ByteArray × R)))
    (msg : ByteArray) (c : ((ByteArray →ₒ R) + hs₂).QueryCache) :
    progSigner (retrySim (hs₂ := hs₂) draw) msg c =
      (fun z => (z.1, writeAcc z.2 c)) <$> draw msg := by
  simp only [progSigner, retrySim, simulateQ_bind, StateT.run_bind,
    run_simulateQ_progImpl_retrySimUnif, bind_map_left]
  rw [map_eq_bind_pure_comp]
  congr 1
  funext z
  rcases z with ⟨s, _ | ⟨b, u⟩⟩
  · simp [writeAcc]
  · simp only [writeAcc, progImpl, simulateQ_bind, simulateQ_query, OracleQuery.input_query,
      OracleQuery.cont_query, id_map, simulateQ_pure, StateT.run_bind, StateT.run_pure]
    erw [QueryImpl.add_apply_inr]
    simp [progWrite]
    rfl

/-- **The signer without hidden writes is close to the simulator's programming signer**, as
close as the core's signature and accepted digest are to the simulator's draw. -/
theorem measureETVDist_plainSigner_le {PK SK : Type}
    (core : PK → SK → ByteArray → ProbComp (S × List R × Option (ByteArray × R)))
    (draw : PK → ByteArray → ProbComp (S × Option (ByteArray × R))) {δ : ℝ≥0∞}
    (pk : PK) (sk : SK) (msg : ByteArray)
    (hδ : letI : MeasurableSpace (S × Option (ByteArray × R)) := ⊤
      measureETVDist ((fun z => (z.1, z.2.2)) <$> core pk sk msg) (draw pk msg) ≤ δ)
    (c : ((ByteArray →ₒ R) + hs₂).QueryCache) :
    letI : MeasurableSpace (S × ((ByteArray →ₒ R) + hs₂).QueryCache) := ⊤
    measureETVDist (plainSigner k K core pk sk msg c)
      (progSigner (retrySim (hs₂ := hs₂) (draw pk)) msg c) ≤ δ := by
  let _ : MeasurableSpace (S × ((ByteArray →ₒ R) + hs₂).QueryCache) := ⊤
  let _ : MeasurableSpace (S × Option (ByteArray × R)) := ⊤
  let g : S × Option (ByteArray × R) → S × ((ByteArray →ₒ R) + hs₂).QueryCache :=
    fun z => (z.1, writeAcc z.2 c)
  have hplain : plainSigner k K core pk sk msg c =ᵈ g <$> ((fun z => (z.1, z.2.2)) <$>
      core pk sk msg) := by
    simp only [plainSigner, Functor.map_map, g]
    simpa only [bind_pure_comp] using OracleComp.EvalDistEq.bind_const
      ($ᵗ HiddenSalts k K) ((fun z => (z.1, writeAcc z.2.2 c)) <$> core pk sk msg)
  rw [measureETVDist_congr_left_of_evalDistEq _ hplain, progSigner_retrySim]
  exact (measureETVDist_map_le (m := ProbComp) _ _ g measurable_from_top).trans hδ

section Counting

variable {PK SK : Type}

omit [SampleableType R] [∀ t, SampleableType (hs₂.Range t)] in
omit [DecidableEq ι₂] in
/-- The verifier inside the run asks no signing query. -/
theorem isQueryBoundP_withVerify_sign
    (verify : PK → ByteArray → S → OracleComp (unifSpec + retrySpec R hs₂) Bool)
    (main : PK → OracleComp (CmaSpec R hs₂ S) (ByteArray × S)) (pk : PK) {qS : ℕ}
    (hS : (main pk).IsQueryBoundP (fun t => cmaSignQuery (retrySpec R hs₂) ByteArray S t = true)
      qS) :
    (withVerify verify main pk).IsQueryBoundP
      (fun t => cmaSignQuery (retrySpec R hs₂) ByteArray S t = true) qS := by
  have hnone : ∀ {β : Type} (oa : OracleComp (unifSpec + retrySpec R hs₂) β) (n : ℕ),
      oa.IsQueryBoundP (fun _ => False) n := by
    intro β oa
    induction oa using OracleComp.inductionOn with
    | pure x => exact fun n => isQueryBoundP_pure _ x n
    | query_bind t k ih =>
      exact fun n => (isQueryBoundP_query_bind_iff _ t k n).mpr ⟨.inl not_false, fun u => by
        simp [ih u n]⟩
  have h : (withVerify verify main pk).IsQueryBoundP
      (fun t => cmaSignQuery (retrySpec R hs₂) ByteArray S t = true) (qS + (0 + 0)) := by
    unfold withVerify
    exact isQueryBoundP_bind hS fun z _ => isQueryBoundP_bind
      (IsQueryBoundP.liftComp_subSpec (p := fun _ => False) (fun t => by simp [cmaSignQuery])
        (hnone (verify pk z.1 z.2) 0))
      fun _ _ => isQueryBoundP_pure _ _ _
  simpa using h

omit [SampleableType R] [∀ t, SampleableType (hs₂.Range t)] in
omit [DecidableEq ι₂] in
/-- The verifier inside the run adds its hash queries. -/
theorem isQueryBoundP_withVerify_hash
    (verify : PK → ByteArray → S → OracleComp (unifSpec + retrySpec R hs₂) Bool)
    (main : PK → OracleComp (CmaSpec R hs₂ S) (ByteArray × S)) (pk : PK) {qH qV : ℕ}
    (hH : (main pk).IsQueryBoundP (fun t => cmaHashQuery (retrySpec R hs₂) ByteArray S t = true)
      qH)
    (hV : ∀ msg sig, (verify pk msg sig).IsQueryBoundP (fun t => t.isRight = true) qV) :
    (withVerify verify main pk).IsQueryBoundP
      (fun t => cmaHashQuery (retrySpec R hs₂) ByteArray S t = true) (qH + qV) := by
  have h : (withVerify verify main pk).IsQueryBoundP
      (fun t => cmaHashQuery (retrySpec R hs₂) ByteArray S t = true) (qH + (qV + 0)) := by
    unfold withVerify
    exact isQueryBoundP_bind hH fun z _ => isQueryBoundP_bind
      (IsQueryBoundP.liftComp_subSpec (p := fun t => t.isRight = true)
        (fun t => by rcases t with _ | _ <;> simp [cmaHashQuery]; rfl) (hV z.1 z.2))
      fun _ _ => isQueryBoundP_pure _ _ _
  simpa using h

/-- A run of the chosen-message game logs at most as many signings as its signing queries. -/
theorem length_le_of_mem_support_run_cmaImpl {α : Type}
    (signer : ByteArray → (retrySpec R hs₂).QueryCache →
      ProbComp (S × (retrySpec R hs₂).QueryCache))
    (oa : OracleComp (CmaSpec R hs₂ S) α) {qS : ℕ}
    (hS : oa.IsQueryBoundP (fun t => cmaSignQuery (retrySpec R hs₂) ByteArray S t = true) qS)
    (c : (retrySpec R hs₂).QueryCache) {z}
    (hz : z ∈ support ((simulateQ (cmaImpl signer) oa).run
      (c, []))) : z.2.2.length ≤ qS := by
  have h := hS.resource_le_add_of_mem_support_run_simulateQ
    (fun s : CmaState (retrySpec R hs₂) ByteArray S => (s.2.length : ℕ∞))
    (fun t s w hw => ?_) hz
  · simpa using h
  · rcases t with t | msg
    · simp only [cmaImpl, cmaOracleImpl, QueryImpl.add_apply_inl, StateT.run_mk,
        support_map, Set.mem_image] at hw
      obtain ⟨_, -, rfl⟩ := hw
      simp
    · simp only [cmaImpl, cmaSignImpl, QueryImpl.add_apply_inr, StateT.run_mk,
        support_map, Set.mem_image] at hw
      obtain ⟨_, -, rfl⟩ := hw
      simp [cmaSignQuery]

omit [SampleableType R] [∀ t, SampleableType (hs₂.Range t)] in
/-- Writing the accepted digest adds at most one salted digest. -/
theorem saltedNum_writeAcc_le (acc : Option (ByteArray × R)) (c : (retrySpec R hs₂).QueryCache) :
    saltedNum R hs₂ (writeAcc acc c) ≤ saltedNum R hs₂ c + 1 := by
  rcases acc with _ | ⟨b, u⟩
  · exact le_self_add
  · exact saltedNum_cacheQuery_le c (.inl b) u

/-- **The salted digests of a run without hidden writes**: at most one per hash query and one
per signing. -/
theorem saltedCount_le_of_mem_support_run_plainSigner {α : Type}
    (core : PK → SK → ByteArray → ProbComp (S × List R × Option (ByteArray × R)))
    (pk : PK) (sk : SK) (oa : OracleComp (CmaSpec R hs₂ S) α) {qS qH : ℕ}
    (hS : oa.IsQueryBoundP (fun t => cmaSignQuery (retrySpec R hs₂) ByteArray S t = true) qS)
    (hH : oa.IsQueryBoundP (fun t => cmaHashQuery (retrySpec R hs₂) ByteArray S t = true) qH)
    {z} (hz : z ∈ support ((simulateQ (cmaImpl (plainSigner k K core pk sk)) oa).run (∅, []))) :
    saltedCount R hs₂ z.2.1 ≤ qH + qS := by
  let f : CmaState (retrySpec R hs₂) ByteArray S → ℕ∞ :=
    fun s => saltedNum R hs₂ s.1 - s.2.length
  have hf := hH.resource_le_add_of_mem_support_run_simulateQ f (fun t s w hw => ?_) hz
  · have hlen := length_le_of_mem_support_run_cmaImpl (plainSigner k K core pk sk) oa hS ∅ hz
    have h0 : f (∅, []) = 0 := by simp [f, saltedNum]
    rw [h0, zero_add] at hf
    unfold saltedCount
    have key : saltedNum R hs₂ z.2.1 ≤ f z.2 + (z.2.2.length : ℕ∞) := le_tsub_add
    have hlen' : (z.2.2.length : ℕ∞) ≤ qS := by exact_mod_cast hlen
    have : saltedNum R hs₂ z.2.1 ≤ (qH : ℕ∞) + qS := key.trans (add_le_add hf hlen')
    have h' := (ENat.toENNReal_le.mpr this)
    simpa using h'
  · obtain ⟨c, log⟩ := s
    rcases t with (n | t) | msg
    · simp [cmaImpl, cmaOracleImpl, unifFwdImpl, QueryImpl.liftTarget_apply] at hw
      obtain ⟨_, -, rfl⟩ := hw
      simp [f]
    · simp only [cmaImpl, cmaOracleImpl, QueryImpl.add_apply_inl, StateT.run_mk,
        support_map, Set.mem_image] at hw
      obtain ⟨⟨u, c'⟩, hc', rfl⟩ := hw
      have hgrow : saltedNum R hs₂ c' ≤ saltedNum R hs₂ c + 1 := by
        erw [randomOracle.run_eq] at hc'
        rcases h : c t with _ | v
        · simp only [h, mem_support_bind_iff, mem_support_pure_iff] at hc'
          obtain ⟨_, -, hc'⟩ := hc'
          rw [Prod.mk.injEq] at hc'
          rw [hc'.2]
          exact saltedNum_cacheQuery_le c t _
        · simp only [h, mem_support_pure_iff, Prod.mk.injEq] at hc'
          rw [hc'.2]
          exact le_self_add
      simp only [f, cmaHashQuery, ↓reduceIte]
      rw [tsub_le_iff_right]
      calc saltedNum R hs₂ c' ≤ saltedNum R hs₂ c + 1 := hgrow
        _ ≤ saltedNum R hs₂ c - (log.length : ℕ∞) + (log.length : ℕ∞) + 1 :=
          add_le_add le_tsub_add le_rfl
        _ = _ := by ring
    · simp only [cmaImpl, cmaSignImpl, QueryImpl.add_apply_inr, StateT.run_mk,
        support_map, Set.mem_image] at hw
      obtain ⟨w', hw', rfl⟩ := hw
      simp only [plainSigner, mem_support_bind_iff, mem_support_pure_iff] at hw'
      obtain ⟨_, -, a, -, rfl⟩ := hw'
      simp only [f, cmaHashQuery, Bool.false_eq_true, ↓reduceIte, add_zero, List.length_append,
        List.length_singleton, Nat.cast_add, Nat.cast_one]
      rw [tsub_le_iff_right]
      calc saltedNum R hs₂ (writeAcc a.2.2 c) ≤ saltedNum R hs₂ c + 1 :=
            saltedNum_writeAcc_le _ _
        _ ≤ saltedNum R hs₂ c - (log.length : ℕ∞) + (log.length : ℕ∞) + 1 :=
          add_le_add le_tsub_add le_rfl
        _ = _ := by ring

end Counting

/-! ## The chain on the chosen-message experiment -/

section Chain

variable {PK SK : Type}

/-- **Hidden writes, on the experiment**: against an adversary making at most `qS` signing and
`qH` hash queries, and a verifier making at most `qV` hash queries, the experiment with hidden
writes succeeds at most `qS · K · (qH + qV + qS) / |salts|` more often than without them. -/
theorem cmaExperiment_hiddenSigner_le (keygen : ProbComp (PK × SK))
    (verify : PK → ByteArray → S → OracleComp (unifSpec + retrySpec R hs₂) Bool)
    (core : PK → SK → ByteArray → ProbComp (S × List R × Option (ByteArray × R)))
    (main : PK → OracleComp (CmaSpec R hs₂ S) (ByteArray × S)) {qS qH qV : ℕ}
    (hS : ∀ pk, (main pk).IsQueryBoundP
      (fun t => cmaSignQuery (retrySpec R hs₂) ByteArray S t = true) qS)
    (hH : ∀ pk, (main pk).IsQueryBoundP
      (fun t => cmaHashQuery (retrySpec R hs₂) ByteArray S t = true) qH)
    (hV : ∀ pk msg sig, (verify pk msg sig).IsQueryBoundP (fun t => t.isRight = true) qV) :
    𝒟[cmaExperiment keygen verify (hiddenSigner k K core) main] {true} ≤
      𝒟[cmaExperiment keygen verify (plainSigner k K core) main] {true} +
        qS * (K * ((qH + qV + qS) / Fintype.card (SaltK k))) := by
  rw [cmaExperiment_eq_withVerify, cmaExperiment_eq_withVerify, ← prEvent_eq_evalDist_singleton,
    ← prEvent_eq_evalDist_singleton]
  refine prEvent_bind_le_add_const_of_mem_support _ _ _ _ _ fun keys _ => ?_
  obtain ⟨pk, sk⟩ := keys
  simp only [prEvent_norm]
  have hS' := isQueryBoundP_withVerify_sign verify main pk (hS pk)
  have hH' := isQueryBoundP_withVerify_hash verify main pk (hH pk) (hV pk)
  have h := prEvent_hiddenSigner_le (k := k) (K := K) core pk sk (withVerify verify main pk) ∅ qS
    ((qH + qV + qS : ℕ) : ℝ≥0∞)
    (fun z hz => length_le_of_mem_support_run_cmaImpl (plainSigner k K core pk sk) _ hS' ∅ hz)
    (fun z hz => (saltedCount_le_of_mem_support_run_plainSigner (k := k) (K := K) core pk sk _
      hS' hH' hz).trans
      (by push_cast; rfl))
    (fun x => (!x.2.wasQueried x.1.1 && x.1.2) = true)
  push_cast at h
  convert h using 1 <;> congr!

/-- **Salt-retry signing, down to the programming simulator.** A signer that draws a
fresh salt for each of at most `K` attempts and hashes the message with it, against an adversary
making at most `qS` signing and `qH` hash queries and a verifier making at most `qV` hash queries,
is forged at most as often as the programming simulator `retrySim (draw pk)` is, plus
`qS · C(K, 2) / |salts|` for repeated salts within a signature,
`(qS · qH + C(qS, 2) · K) · K / |salts|` for salts the adversary or an earlier signature hashed,
`qS · K · (qH + qV + qS) / |salts|` for the rejected digests the signer leaves in the cache, and
`qS · δ`, where `δ` bounds the distance of the retrying core's signature and accepted digest from
`draw pk` on every key pair. -/
theorem cmaExperiment_retrySign_le {A : Type} (keygen : ProbComp (PK × SK))
    (verify : PK → ByteArray → S → OracleComp (unifSpec + retrySpec R hs₂) Bool)
    (init : PK → SK → ProbComp A) (attempt : PK → SK → A → R → Option (ProbComp X))
    (enc : X → SaltK k → S) (fail : S)
    (draw : PK → ByteArray → ProbComp (S × Option (ByteArray × R))) {δ : ℝ≥0∞}
    (hδ : ∀ pk sk, (pk, sk) ∈ support keygen → ∀ msg,
      letI : MeasurableSpace (S × Option (ByteArray × R)) := ⊤
      measureETVDist ((fun z => (z.1, z.2.2)) <$>
        retryCore (init pk sk) (attempt pk sk) enc fail K msg) (draw pk msg) ≤ δ)
    (main : PK → OracleComp (CmaSpec R hs₂ S) (ByteArray × S)) {qS qH qV : ℕ}
    (hS : ∀ pk, (main pk).IsQueryBoundP
      (fun t => cmaSignQuery (retrySpec R hs₂) ByteArray S t = true) qS)
    (hH : ∀ pk, (main pk).IsQueryBoundP
      (fun t => cmaHashQuery (retrySpec R hs₂) ByteArray S t = true) qH)
    (hV : ∀ pk msg sig, (verify pk msg sig).IsQueryBoundP (fun t => t.isRight = true) qV) :
    𝒟[cmaExperiment keygen verify
        (realSigner fun pk sk => retrySign (init pk sk) (attempt pk sk) enc fail K) main] {true} ≤
      𝒟[cmaExperiment keygen verify (fun pk _ => progSigner (retrySim (draw pk))) main] {true} +
        (qS * (K.choose 2 / Fintype.card (SaltK k)) +
          (qS * qH + qS.choose 2 * K) * (K / Fintype.card (SaltK k))) +
        qS * (K * ((qH + qV + qS) / Fintype.card (SaltK k))) + qS * δ := by
  -- Proof strategy: four signer hops. The real signer is close to the fresh signer (repeated
  -- or known salts), which is the signer with hidden writes in distribution; the hidden writes
  -- cost the cached-digest term, and the plain signer is close to the simulator per signature.
  set core : PK → SK → ByteArray → ProbComp (S × List R × Option (ByteArray × R)) :=
    fun pk sk => retryCore (init pk sk) (attempt pk sk) enc fail K
  have hreal := (cmaExperiment_le_of_signer_close keygen verify
    (fun pk sk => freshSigner (init pk sk) (attempt pk sk) enc fail K)
    (realSigner fun pk sk => retrySign (init pk sk) (attempt pk sk) enc fail K)
    (ζ := K.choose 2 / Fintype.card (SaltK k)) (β := K / Fintype.card (SaltK k)) (g := K)
    (saltedCount R hs₂) (by simp [saltedCount, saltedNum]) saltedCount_cacheQuery_le
    (fun pk sk _ msg c => by
      let _ : MeasurableSpace (S × (retrySpec R hs₂).QueryCache) := ⊤
      refine (measureETVDist_comm _ _).trans_le
        ((measureETVDist_retrySign_le _ _ _ _ _ _ _).trans_eq ?_)
      simp only [div_eq_mul_inv]
      ring)
    (fun pk sk _ msg c z hz => by
      simp only [freshSigner, support_bind, support_pure, Set.mem_iUnion,
        Set.mem_singleton_iff] at hz
      obtain ⟨a, -, w, hw, rfl⟩ := hz
      exact saltedCount_le_of_mem_support_freshLoop _ _ _ _ _ hw)
    main hS hH).1
  have hfresh := (cmaExperiment_le_of_signer_close keygen verify
    (fun pk sk => freshSigner (init pk sk) (attempt pk sk) enc fail K)
    (hiddenSigner k K core)
    (ζ := 0) (β := 0) (g := 0) (fun _ => 0) rfl (fun _ _ _ => by simp)
    (fun pk sk _ msg c => by
      let _ : MeasurableSpace (S × (retrySpec R hs₂).QueryCache) := ⊤
      refine (measureETVDist_congr_left_of_evalDistEq _
        (evalDistEq_freshSigner (K := K) (init pk sk) (attempt pk sk) enc fail pk sk msg
          c)).trans_le
        ?_
      exact (measureETVDist_self _).trans_le (by simp))
    (fun _ _ _ _ _ _ _ => by simp) main hS hH).2
  have hhidden := cmaExperiment_hiddenSigner_le (k := k) (K := K) keygen verify core main hS hH hV
  have hplain := (cmaExperiment_le_of_signer_close keygen verify
    (plainSigner k K core) (fun pk _ => progSigner (retrySim (draw pk)))
    (ζ := δ) (β := 0) (g := 0) (fun _ => 0) rfl (fun _ _ _ => by simp)
    (fun pk sk hk msg c => by
      simpa using measureETVDist_plainSigner_le (k := k) (K := K) core draw pk sk msg
        (hδ pk sk hk msg) c)
    (fun _ _ _ _ _ _ _ => by simp) main hS hH).2
  simp only [mul_zero, add_zero] at hfresh hplain
  refine (hreal.trans (add_le_add (hfresh.trans
    (hhidden.trans (add_le_add hplain le_rfl))) le_rfl)).trans (le_of_eq ?_)
  ring

end Chain

end Hidden

end

end Assay.RandomOracle
