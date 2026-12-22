/-
  Assay - machine-checked cryptographic reference specifications
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/hatter6822/Orbcrypt/blob/main/LICENSE
-/

module
public import Assay.RandomOracle.ChosenMessage
public import Assay.Kat.Bytes
public import VCVio.OracleComp.QueryTracking.RandomOracle.HiddenSeed
public import VCVio.OracleComp.ProbComp.IndepProductEvents

/-!
# Fresh salts in signing

A scheme on the random oracle `hs + (ByteArray →ₒ R)` whose signer draws a fresh salt
`ρ : Vector UInt8 k` and hashes `pre ++ ρ` for every prefix `pre` it hashes with the salted oracle
(FAEST's `H₃` is of this shape). Its salted queries are written as a program `saltedSign` whose
last oracle takes the prefix alone; `appendSalt ρ` appends the salt.

As long as no adversary query hits `pre ++ ρ` for a salt drawn during signing, and no two salts
collide, the salted hashes of a signing are fresh random values, independent of the adversary's
view. The statement goes through VCVio's hidden-seed lemma: the `i`-th signing's salted query at
`pre` is the derivation `(i, pre)`, encoded at `pre ++ ρᵢ`.

The salt is secret: `saltedSign` does not receive it, so a signature carries the salted
oracle's answers but never `ρ` itself (FAEST's `ρ` is of this kind). A signer that publishes its
salt is outside this module: once `ρ` is public the adversary can ask `pre ++ ρ` for any prefix it
knows, so freshness would have to come from an unpredictable prefix instead.
-/

@[expose] public section

open OracleComp OracleSpec AnswerTape

namespace Assay.RandomOracle

/-- Salts of type `V` written as byte strings of one length. -/
structure SaltCode (V : Type) where
  /-- The bytes of a salt. -/
  toBytes : V → ByteArray
  /-- The common length of the salts' bytes. -/
  len : ℕ
  size_toBytes : ∀ v, (toBytes v).size = len
  injective : Function.Injective toBytes

/-- The bytes of a salt `ρ : Vector UInt8 k`. -/
def saltBytes {k : ℕ} (v : Vector UInt8 k) : ByteArray := ⟨v.toArray⟩

variable {ι : Type} (hs : OracleSpec ι) (R : Type)

/-- The random oracle of a salted scheme: the scheme's other oracles `hs` and the salted oracle. -/
abbrev saltedSpec : OracleSpec (ι ⊕ ByteArray) := hs + (ByteArray →ₒ R)

variable {hs R}

/-- Append `salt` to every query of the salted oracle; forward every other query. -/
def appendSalt (salt : ByteArray) :
    QueryImpl (unifSpec + saltedSpec hs R) (OracleComp (unifSpec + saltedSpec hs R)) :=
  ⟨fun
    | .inl n => (unifSpec + saltedSpec hs R).query (.inl n)
    | .inr (.inl t) => (unifSpec + saltedSpec hs R).query (.inr (.inl t))
    | .inr (.inr pre) => (unifSpec + saltedSpec hs R).query (.inr (.inr (pre ++ salt)))⟩

/-- The derivation world of a salted scheme with `N` salted signings: derivation `(i, pre)` is the
`i`-th signing's salted hash of `pre`. -/
abbrev saltWorld (N : ℕ) := (saltedSpec hs R).withDerivations (Fin N × ByteArray) R

/-- The `i`-th signing in the derivation world: its salted queries become derivations `(i, pre)`. -/
def deriveSalt {N : ℕ} (i : Fin N) :
    QueryImpl (unifSpec + saltedSpec hs R) (OracleComp (saltWorld (hs := hs) (R := R) N)) :=
  ⟨fun
    | .inl n => (saltWorld (hs := hs) (R := R) N).query (.inl (.inl n))
    | .inr (.inl t) => (saltWorld (hs := hs) (R := R) N).query (.inl (.inr (.inl t)))
    | .inr (.inr pre) => (saltWorld (hs := hs) (R := R) N).query (.inr (i, pre))⟩

/-- The plain derivation: the `i`-th signing's salted hash of `pre` is the salted oracle at
`pre ++ ρᵢ`. -/
def plainDerive {V : Type} (c : SaltCode V) {N : ℕ} (s : Fin N → V) :
    QueryImpl (saltWorld (hs := hs) (R := R) N) (OracleComp (unifSpec + saltedSpec hs R)) :=
  ⟨fun
    | .inl t => (unifSpec + saltedSpec hs R).query t
    | .inr (i, pre) => (unifSpec + saltedSpec hs R).query (.inr (.inr (pre ++ c.toBytes (s i))))⟩

/-- The bytes of length `N` that are `1` at position `i` and `0` elsewhere. -/
def oneHot {N : ℕ} (i : Fin N) : ByteArray := ⟨Array.ofFn fun j : Fin N => if j = i then 1 else 0⟩

/-- A salt's bytes have its length. -/
theorem size_saltBytes {k : ℕ} (v : Vector UInt8 k) : (saltBytes v).size = k := by
  simp [saltBytes, ByteArray.size]

/-- `oneHot i` has `N` bytes. -/
theorem size_oneHot {N : ℕ} (i : Fin N) : (oneHot i).size = N := by
  simp [oneHot, ByteArray.size]

/-- Distinct salts have distinct bytes. -/
theorem saltBytes_injective {k : ℕ} : Function.Injective (saltBytes (k := k)) := by
  intro v w h
  have : v.toArray = w.toArray := congrArg ByteArray.data h
  exact Vector.toArray_inj.mp this

/-- Distinct positions have distinct one-hot strings. -/
theorem oneHot_injective {N : ℕ} : Function.Injective (oneHot (N := N)) := by
  intro i j h
  have h' := congrArg (fun b : ByteArray => b.data[i.val]?) h
  simp [oneHot] at h'
  by_contra hij
  simp [hij] at h'

/-- Salts `Vector UInt8 k`, as their bytes. -/
def SaltCode.vector (k : ℕ) : SaltCode (Vector UInt8 k) where
  toBytes := saltBytes
  len := k
  size_toBytes := size_saltBytes
  injective := saltBytes_injective

variable {V : Type} (c : SaltCode V)

open scoped Classical in
/-- The point of the salted oracle at which the `i`-th signing's salted hash of `pre` is read:
`pre ++ ρᵢ` when the salts are distinct, and otherwise `pre ++ ρᵢ ++ oneHot i`, which keeps the
encoding injective. -/
noncomputable def saltPoint {N : ℕ} (s : Fin N → V) (x : Fin N × ByteArray) : ByteArray :=
  if Function.Injective s then x.2 ++ c.toBytes (s x.1)
  else x.2 ++ c.toBytes (s x.1) ++ oneHot x.1

/-- The salted points of distinct signings or prefixes are distinct. -/
theorem saltPoint_injective {N : ℕ} (s : Fin N → V) : Function.Injective (saltPoint c s) := by
  rintro ⟨i, a⟩ ⟨j, b⟩ h
  unfold saltPoint at h
  split_ifs at h with hs
  · obtain ⟨h1, h2⟩ := Assay.Kat.Bytes.append_inj_of_size_eq_right h (by rw [c.size_toBytes, c.size_toBytes])
    have := hs (c.injective h2)
    subst this
    exact Prod.ext rfl h1
  · obtain ⟨h1, h2⟩ := Assay.Kat.Bytes.append_inj_of_size_eq_right h (by rw [size_oneHot, size_oneHot])
    have hij := oneHot_injective h2
    subst hij
    obtain ⟨h3, -⟩ := Assay.Kat.Bytes.append_inj_of_size_eq_right h1 (by simp only [c.size_toBytes])
    exact Prod.ext rfl h3

variable (hs R) in
/-- The salted hashes of the signings as a secret encoding of the derivation world. -/
noncomputable def saltEncoding (N : ℕ) :
    SecretEncoding (saltedSpec hs R) (Fin N → V) (Fin N × ByteArray) R where
  enc s x := .inr (saltPoint c s x)
  range_eq _ _ := rfl
  injective s _ _ h := saltPoint_injective c s (Sum.inr_injective h)

/-- With distinct salts, the encoding's derivation is the plain one. -/
theorem deriveImpl_saltEncoding {N : ℕ} {s : Fin N → V} (hinj : Function.Injective s) :
    (saltEncoding hs R c N).deriveImpl s = plainDerive c s := by
  ext t : 1
  rcases t with t | ⟨i, pre⟩
  · rfl
  · have hpt : saltPoint c s (i, pre) = pre ++ c.toBytes (s i) := by
      simp only [saltPoint, hinj, ite_true]
    have hc : ∀ (y : ByteArray) (h : (saltedSpec hs R).Range (.inr y) = R),
        (cast h <$> (unifSpec + saltedSpec hs R).query (.inr (.inr y)) :
          OracleComp (unifSpec + saltedSpec hs R) R) =
          (unifSpec + saltedSpec hs R).query (.inr (.inr y)) := fun _ _ => id_map _
    simp only [SecretEncoding.deriveImpl_apply]
    exact (hc (saltPoint c s (i, pre)) _).trans (by rw [hpt]; rfl)

/-! ## The chance of hitting a salted point -/

/-- The salts `v` for which some prefix `pre` makes `pre ++ v` (or `pre ++ v ++ oneHot i`) equal
to `b`: at most two. -/
def saltCandidates {N : ℕ} (b : ByteArray) (i : Fin N) : Set V :=
  {v | ∃ pre, pre ++ c.toBytes v = b} ∪ {v | ∃ pre, pre ++ c.toBytes v ++ oneHot i = b}

/-- A byte string has at most two candidate salts at each position. -/
theorem encard_saltCandidates_le {N : ℕ} (b : ByteArray) (i : Fin N) :
    (saltCandidates c b i).encard ≤ 2 := by
  have h1 : ({v | ∃ pre, pre ++ c.toBytes v = b} : Set V).encard ≤ 1 := by
    refine Set.encard_le_one_iff.mpr fun v w ⟨p, hp⟩ ⟨q, hq⟩ => c.injective ?_
    exact (Assay.Kat.Bytes.append_inj_of_size_eq_right (hp.trans hq.symm) (by rw [c.size_toBytes, c.size_toBytes])).2
  have h2 : ({v | ∃ pre, pre ++ c.toBytes v ++ oneHot i = b} : Set V).encard ≤ 1 := by
    refine Set.encard_le_one_iff.mpr fun v w ⟨p, hp⟩ ⟨q, hq⟩ => c.injective ?_
    have := (Assay.Kat.Bytes.append_inj_of_size_eq_right (hp.trans hq.symm) rfl).1
    exact (Assay.Kat.Bytes.append_inj_of_size_eq_right this (by rw [c.size_toBytes, c.size_toBytes])).2
  exact (Set.encard_union_le _ _).trans ((add_le_add h1 h2).trans_eq (by norm_num))

/-- An input in the range of the salt encoding is a salted input whose salt is a candidate. -/
theorem mem_range_saltEncoding_imp (N : ℕ) (s : Fin N → V) (t : ι ⊕ ByteArray)
    (h : t ∈ Set.range ((saltEncoding hs R c N).enc s)) :
    ∃ b i, t = .inr b ∧ s i ∈ saltCandidates c b i := by
  obtain ⟨⟨i, pre⟩, rfl⟩ := h
  refine ⟨_, i, rfl, ?_⟩
  simp only [saltPoint]
  split_ifs
  · exact Or.inl ⟨pre, rfl⟩
  · exact Or.inr ⟨pre, rfl⟩

variable (hs R) in
/-- **A point is a salted point with probability at most `2N / |V|`**, for `N` independent
uniform salts. -/
theorem prEvent_mem_range_saltEncoding_le [SampleableType V] [Fintype V] (N : ℕ)
    (t : ι ⊕ ByteArray) :
    Pr{let s ← answerTape V N}[t ∈ Set.range ((saltEncoding hs R c N).enc s)] ≤
      2 * N / Fintype.card V := by
  let _ : MeasurableSpace V := ⊤
  rw [prEvent_eq_evalDist_of_discrete]
  rcases t with t | b
  · refine (MeasureTheory.measure_mono (t := ∅) fun s hs => ?_).trans (by simp)
    obtain ⟨b, i, hb, -⟩ := mem_range_saltEncoding_imp c N s _ hs
    exact absurd hb (by simp)
  · refine (evalDist_answerTape_le_sum_of_subset_biUnion Finset.univ _
      (fun i => {s : Fin N → V | ∀ _j : Fin 1, s i ∈ saltCandidates c b i})
      (fun _ => 2 / Fintype.card V) (fun s hs => ?_) fun i _ => ?_).trans ?_
    · obtain ⟨b', i, hb, hi⟩ := mem_range_saltEncoding_imp c N s _ hs
      cases hb
      exact Set.mem_biUnion (Finset.mem_univ i) fun _ => hi
    · refine evalDist_answerTape_setOf_forall_mem_le_prod (p := fun _ : Fin 1 => i)
        (fun a b _ => Subsingleton.elim a b) (fun _ => saltCandidates c b i) (fun _ => 2 / Fintype.card V)
        (fun _ => ?_) |>.trans (by simp)
      exact SampleableType.evalDist_uniformSample_le_of_encard_le _ 2
        (encard_saltCandidates_le c b i)
    · rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_div_assoc,
        mul_comm]

/-- **Birthday bound**: `N` independent uniform salts collide with probability at most
`C(N, 2) / |V|`. -/
theorem prEvent_not_injective_answerTape_le [SampleableType V] [Fintype V] (N : ℕ) :
    Pr{let s ← answerTape V N}[¬ Function.Injective s] ≤ N.choose 2 / Fintype.card V := by
  classical
  let _ : MeasurableSpace V := ⊤
  have hV : (Fintype.card V : ENNReal) ≠ 0 := by
    have : Nonempty V := inferInstance
    exact_mod_cast Fintype.card_ne_zero
  rw [prEvent_eq_evalDist_of_discrete]
  refine (evalDist_answerTape_le_sum_of_subset_biUnion
      ((Finset.univ.filter fun x : Fin N × Fin N => x.1 < x.2) ×ˢ (Finset.univ : Finset V)) _
      (fun x => {s : Fin N → V | ∀ m : Fin 2, s (![x.1.1, x.1.2] m) ∈ ({x.2} : Set V)})
      (fun _ => (Fintype.card V : ENNReal)⁻¹ ^ 2) (fun s hs => ?_) fun x hx => ?_).trans ?_
  · simp only [Set.mem_ofPred_eq, Function.Injective, not_forall] at hs
    obtain ⟨i, j, hij, hne⟩ := hs
    rcases lt_or_gt_of_ne hne with h | h
    · refine Set.mem_biUnion (x := ((i, j), s i)) (by simp [h]) fun m => ?_
      fin_cases m <;> simp [hij]
    · refine Set.mem_biUnion (x := ((j, i), s j)) (by simp [h]) fun m => ?_
      fin_cases m <;> simp [hij]
  · simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and, and_true] at hx
    refine evalDist_answerTape_setOf_forall_mem_le_pow ?_ _ _ fun m =>
      (SampleableType.evalDist_uniformSample_singleton _).le
    intro a b hab
    fin_cases a <;> fin_cases b <;> simp_all [hx.ne, hx.ne']
  · rw [Finset.sum_const, Finset.card_product, Fintype.card_product_filter_lt, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    push_cast
    rw [pow_two, ← mul_assoc, mul_assoc _ (Fintype.card V : ENNReal),
      ENNReal.mul_inv_cancel hV (ENNReal.natCast_ne_top _), mul_one, div_eq_mul_inv]

/-! ## The chosen-message game in the derivation world -/

section Program

variable [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] [SampleableType R]
  {M PK SK Sig : Type} {N : ℕ}

/-- The chosen-message oracles in the derivation world: hash and sampling queries are forwarded
to the public oracle, and the `i`-th signing (`i < N`) runs `saltedSign` with its salted queries
as the derivations `(i, pre)`. Past `N` signings the signer answers `default`. -/
def saltSignImpl [Inhabited Sig] (saltedSign : PK → SK → M → OracleComp (unifSpec + saltedSpec hs R) Sig)
    (pk : PK) (sk : SK) :
    QueryImpl ((unifSpec + saltedSpec hs R) + (M →ₒ Sig))
      (StateT (ℕ × QueryLog (M →ₒ Sig)) (OracleComp (saltWorld (hs := hs) (R := R) N))) :=
  ⟨fun
    | .inl t => liftM ((saltWorld (hs := hs) (R := R) N).query (.inl t))
    | .inr msg => StateT.mk fun st =>
      if h : st.1 < N then
        (fun sig => (sig, (st.1 + 1, st.2 ++ [⟨msg, sig⟩]))) <$>
          simulateQ (deriveSalt ⟨st.1, h⟩) (saltedSign pk sk msg)
      else pure ((default : Sig), (st.1 + 1, st.2 ++ [⟨msg, (default : Sig)⟩]))⟩

open scoped Classical in
/-- The chosen-message experiment as one program of the derivation world: keys, the adversary
against `saltSignImpl`, then the verifier on its forgery. -/
noncomputable def saltProgram [Inhabited Sig] (keygen : ProbComp (PK × SK))
    (verify : PK → M → Sig → OracleComp (unifSpec + saltedSpec hs R) Bool)
    (saltedSign : PK → SK → M → OracleComp (unifSpec + saltedSpec hs R) Sig)
    (main : PK → OracleComp ((unifSpec + saltedSpec hs R) + (M →ₒ Sig)) (M × Sig)) :
    OracleComp (saltWorld (hs := hs) (R := R) N) Bool := do
  let keys ← (liftM keygen : OracleComp (saltWorld (hs := hs) (R := R) N) (PK × SK))
  let z ← (simulateQ (saltSignImpl (N := N) saltedSign keys.1 keys.2) (main keys.1)).run (0, [])
  let verified ← simulateQ ((saltedSpec hs R).withDerivationsLift (Fin N × ByteArray) R)
    (verify keys.1 z.1.1 z.1.2)
  return (!z.2.2.wasQueried z.1.1 && verified)

/-- The scheme's signer with the salt fixed to `v`. The salt reaches only the salted oracle's
queries, not `saltedSign`, so it never appears in a signature. -/
def fixedSaltSign (saltedSign : PK → SK → M → OracleComp (unifSpec + saltedSpec hs R) Sig) (v : V)
    (pk : PK) (sk : SK) (msg : M) : OracleComp (unifSpec + saltedSpec hs R) Sig :=
  simulateQ (appendSalt (c.toBytes v)) (saltedSign pk sk msg)

variable (hs R M Sig) in
/-- Whether a chosen-message query is a signing query. -/
def isSignQuery : ((unifSpec + saltedSpec hs R) + (M →ₒ Sig)).Domain → Bool
  | .inl _ => false
  | .inr _ => true

/-- The chosen-message oracles with the signing salt given: signing with the salt fixed. -/
def saltUse (saltedSign : PK → SK → M → OracleComp (unifSpec + saltedSpec hs R) Sig)
    (pk : PK) (sk : SK) :
    (t : ((unifSpec + saltedSpec hs R) + (M →ₒ Sig)).Domain) → V →
      StateT (CmaState (saltedSpec hs R) M Sig) ProbComp
        (((unifSpec + saltedSpec hs R) + (M →ₒ Sig)).Range t)
  | .inl t, _ => cmaOracleImpl M Sig t
  | .inr msg, v => cmaSignImpl (realSigner (fixedSaltSign c saltedSign v) pk sk) msg

/-- **A signer that draws its salt is `drawImpl` of the fixed-salt signer.** -/
theorem cmaImpl_eq_drawImpl [SampleableType V]
    {sign saltedSign : PK → SK → M → OracleComp (unifSpec + saltedSpec hs R) Sig}
    (hsign : ∀ pk sk msg, sign pk sk msg =
      (liftM ($ᵗ V : ProbComp V) : OracleComp (unifSpec + saltedSpec hs R) V) >>=
        fun v => fixedSaltSign c saltedSign v pk sk msg) (pk : PK) (sk : SK) :
    cmaImpl (realSigner sign pk sk) =
      drawImpl (cmaImpl (realSigner sign pk sk)) (isSignQuery hs R M Sig)
        (saltUse c saltedSign pk sk) := by
  ext t : 1
  rcases t with t | msg
  · rfl
  · refine StateT.ext fun st => ?_
    simp only [drawImpl, isSignQuery, ite_true, saltUse, cmaImpl, QueryImpl.add_apply_inr,
      cmaSignImpl, realSigner, StateT.run_mk, hsign, simulateQ_bind, StateT.run_bind,
      simulateQ_romImpl_liftM_run, bind_map_left, map_bind]
    simp

omit [DecidableEq ι] [(t : ι) → SampleableType (hs.Range t)] [SampleableType R] in
/-- The `i`-th signing's derivations, answered plainly, append the `i`-th salt. -/
theorem plainDerive_comp_deriveSalt (s : Fin N → V) (i : Fin N) :
    plainDerive (hs := hs) (R := R) c s ∘ₛ deriveSalt i = appendSalt (c.toBytes (s i)) := by
  ext t : 1
  rcases t with n | t | pre <;> rfl

omit [DecidableEq ι] [(t : ι) → SampleableType (hs.Range t)] [SampleableType R] in
/-- The lift of sampling and public queries, answered plainly, is the identity. -/
theorem plainDerive_comp_withDerivationsLift (s : Fin N → V) :
    plainDerive (hs := hs) (R := R) c s ∘ₛ
        (saltedSpec hs R).withDerivationsLift (Fin N × ByteArray) R =
      QueryImpl.id' (unifSpec + saltedSpec hs R) := by
  ext t : 1
  rcases t with n | t <;> rfl

/-- The real derivation-world game: the random oracle, with derivations answered plainly. -/
noncomputable abbrev plainRealImpl (s : Fin N → V) :
    QueryImpl (saltWorld (hs := hs) (R := R) N) (StateT (saltedSpec hs R).QueryCache ProbComp) :=
  (saltedSpec hs R).romImpl ∘ₛ plainDerive c s

/-- The chosen-message oracles of the derivation world, run in the real derivation-world game,
as one handler on the counter, the log and the cache. -/
noncomputable def flatSaltImpl [Inhabited Sig]
    (saltedSign : PK → SK → M → OracleComp (unifSpec + saltedSpec hs R) Sig) (s : Fin N → V)
    (pk : PK) (sk : SK) :
    QueryImpl ((unifSpec + saltedSpec hs R) + (M →ₒ Sig))
      (StateT ((ℕ × QueryLog (M →ₒ Sig)) × (saltedSpec hs R).QueryCache) ProbComp) :=
  ((plainRealImpl c s).mapStateTBase (saltSignImpl saltedSign pk sk)).flattenStateT

/-- A hash query of the flattened real game is the random oracle's query. -/
theorem flatSaltImpl_run_inl [Inhabited Sig]
    (saltedSign : PK → SK → M → OracleComp (unifSpec + saltedSpec hs R) Sig) (s : Fin N → V)
    (pk : PK) (sk : SK) (t : (unifSpec + saltedSpec hs R).Domain) (n : ℕ)
    (log : QueryLog (M →ₒ Sig)) (cache : (saltedSpec hs R).QueryCache) :
    (flatSaltImpl c saltedSign s pk sk (.inl t)).run ((n, log), cache) =
      (fun z => (z.1, ((n, log), z.2))) <$> ((saltedSpec hs R).romImpl t).run cache := by
  rcases t with m | t <;>
  simp [flatSaltImpl, QueryImpl.flattenStateT_apply, saltSignImpl, plainRealImpl,
    QueryImpl.mapStateTBase_apply, plainDerive]

/-- A signing query of the flattened real game signs with the `n`-th salt and logs it. -/
theorem flatSaltImpl_run_inr [Inhabited Sig]
    (saltedSign : PK → SK → M → OracleComp (unifSpec + saltedSpec hs R) Sig) (s : Fin N → V)
    (pk : PK) (sk : SK) (msg : M) {n : ℕ} (hn : n < N)
    (log : QueryLog (M →ₒ Sig)) (cache : (saltedSpec hs R).QueryCache) :
    (flatSaltImpl c saltedSign s pk sk (.inr msg)).run ((n, log), cache) =
      (fun z => (z.1, ((n + 1, log ++ [⟨msg, z.1⟩]), z.2))) <$>
        (simulateQ (saltedSpec hs R).romImpl
          (fixedSaltSign c saltedSign (s ⟨n, hn⟩) pk sk msg)).run cache := by
  simp only [flatSaltImpl, QueryImpl.flattenStateT_apply, saltSignImpl, hn, dite_true,
    QueryImpl.mapStateTBase_apply, StateT.run_mk, simulateQ_map, StateT.run_map, Functor.map_map,
    fixedSaltSign, ← plainDerive_comp_deriveSalt, QueryImpl.simulateQ_compose]
  rfl

/-- The tape state matching a state of `flatSaltImpl`: the cache and log, and the salts not yet
used. -/
def saltTapeState (s : Fin N → V)
    (st : (ℕ × QueryLog (M →ₒ Sig)) × (saltedSpec hs R).QueryCache) :
    CmaState (saltedSpec hs R) M Sig × List V :=
  ((st.2, st.1.2), (List.ofFn s).drop st.1.1)

/-- **The derivation-world run is the run with the salts on a tape**, as long as the adversary
makes at most `b` signing queries and `n + b ≤ N`. -/
theorem map_run_flatSaltImpl_eq_tapeDrawImpl [Inhabited Sig] [SampleableType V]
    {sign saltedSign : PK → SK → M → OracleComp (unifSpec + saltedSpec hs R) Sig}
    (s : Fin N → V) (pk : PK) (sk : SK) {α : Type}
    {oa : OracleComp ((unifSpec + saltedSpec hs R) + (M →ₒ Sig)) α} {b : ℕ}
    (hb : IsQueryBoundP oa (fun t => isSignQuery hs R M Sig t = true) b)
    (st : (ℕ × QueryLog (M →ₒ Sig)) × (saltedSpec hs R).QueryCache) (hst : st.1.1 + b ≤ N) :
    Prod.map id (saltTapeState s) <$> (simulateQ (flatSaltImpl c saltedSign s pk sk) oa).run st =
      (simulateQ (tapeDrawImpl (cmaImpl (realSigner sign pk sk)) (isSignQuery hs R M Sig)
        (saltUse c saltedSign pk sk)) oa).run (saltTapeState s st) := by
  refine IsQueryBound.map_run_simulateQ_eq_of_query_map_eq hb (fun st b => st.1.1 + b ≤ N) _
    ?_ ?_ st hst
  · rintro (t | msg) b hcan ⟨⟨n, log⟩, cache⟩ hinv z hz
    · rw [flatSaltImpl_run_inl, support_map] at hz
      obtain ⟨w, -, rfl⟩ := hz
      simpa [isSignQuery] using hinv
    · have hb : 0 < b := by simpa [isSignQuery] using hcan
      have hn : n < N := by simp at hinv; omega
      rw [flatSaltImpl_run_inr c saltedSign s pk sk msg hn, support_map] at hz
      obtain ⟨w, -, rfl⟩ := hz
      simp only [isSignQuery, ite_true]
      simp at hinv
      omega
  · rintro (t | msg) b hcan ⟨⟨n, log⟩, cache⟩ hinv
    · rw [flatSaltImpl_run_inl]
      simp only [saltTapeState]
      rw [tapeDrawImpl_run_neg _ _ _ rfl]
      simp [cmaImpl, cmaOracleImpl, Functor.map_map]
      rfl
    · have hb : 0 < b := by simpa [isSignQuery] using hcan
      have hn : n < N := by simp at hinv; omega
      rw [flatSaltImpl_run_inr c saltedSign s pk sk msg hn]
      have hdrop : (List.ofFn s).drop n = s ⟨n, hn⟩ :: (List.ofFn s).drop (n + 1) := by
        rw [List.drop_eq_getElem_cons (by simpa using hn), List.getElem_ofFn]
      simp only [saltTapeState, hdrop]
      rw [tapeDrawImpl_run_cons _ _ _ rfl]
      simp [saltUse, cmaSignImpl, realSigner, Functor.map_map]
      rfl

open scoped Classical in
/-- The real derivation-world game of the program: keys, the flattened run, the verifier. -/
theorem map_run_simulateQ_plainRealImpl_saltProgram [Inhabited Sig] (keygen : ProbComp (PK × SK))
    (verify : PK → M → Sig → OracleComp (unifSpec + saltedSpec hs R) Bool)
    (saltedSign : PK → SK → M → OracleComp (unifSpec + saltedSpec hs R) Sig)
    (main : PK → OracleComp ((unifSpec + saltedSpec hs R) + (M →ₒ Sig)) (M × Sig))
    (s : Fin N → V) :
    Prod.fst <$> (simulateQ (plainRealImpl c s)
        (saltProgram (N := N) keygen verify saltedSign main)).run ∅ = (do
      let keys ← keygen
      let z ← (simulateQ (flatSaltImpl c saltedSign s keys.1 keys.2) (main keys.1)).run
        ((0, []), ∅)
      let verified ← (simulateQ (saltedSpec hs R).romImpl (verify keys.1 z.1.1 z.1.2)).run' z.2.2
      return (!z.2.1.2.wasQueried z.1.1 && verified)) := by
  simp only [saltProgram, simulateQ_bind, StateT.run_bind, map_bind]
  have hkey : (simulateQ (plainRealImpl c s)
      (liftM keygen : OracleComp (saltWorld (hs := hs) (R := R) N) (PK × SK))).run ∅ =
        (·, ∅) <$> keygen := by
    have hlift : simulateQ (plainDerive c s)
        (liftM keygen : OracleComp (saltWorld (hs := hs) (R := R) N) (PK × SK)) =
          (liftM keygen : OracleComp (unifSpec + saltedSpec hs R) (PK × SK)) := by
      rw [QueryImpl.simulateQ_liftM_eq_of_query _ ⟨fun t => liftM (unifSpec.query t)⟩
        fun _ => rfl]
      rfl
    rw [plainRealImpl, QueryImpl.simulateQ_compose, hlift, simulateQ_romImpl_liftM_run]
  rw [hkey, bind_map_left]
  refine bind_congr fun keys => ?_
  have hver : ∀ {β : Type} (oa : OracleComp (unifSpec + saltedSpec hs R) β),
      simulateQ (plainRealImpl c s)
          (simulateQ ((saltedSpec hs R).withDerivationsLift (Fin N × ByteArray) R) oa) =
        simulateQ (saltedSpec hs R).romImpl oa := fun oa => by
    rw [plainRealImpl, QueryImpl.simulateQ_compose, ← QueryImpl.simulateQ_compose (plainDerive c s),
      plainDerive_comp_withDerivationsLift, simulateQ_id']
  simp only [OracleComp.simulateQ_mapStateTBase_run_eq_map_flattenStateT, bind_map_left, hver,
    simulateQ_pure, StateT.run_pure, map_pure, StateT.run'_eq, bind_map_left]
  rfl

open scoped Classical in
/-- **The chosen-message experiment of a fresh-salt signer is the derivation-world program with
the salts drawn ahead**, for an adversary making at most `N` signing queries. -/
theorem evalDist_cmaExperiment_eq_saltProgram [Inhabited Sig] [SampleableType V]
    (keygen : ProbComp (PK × SK))
    (verify : PK → M → Sig → OracleComp (unifSpec + saltedSpec hs R) Bool)
    {sign saltedSign : PK → SK → M → OracleComp (unifSpec + saltedSpec hs R) Sig}
    (hsign : ∀ pk sk msg, sign pk sk msg =
      (liftM ($ᵗ V : ProbComp V) : OracleComp (unifSpec + saltedSpec hs R) V) >>=
        fun v => fixedSaltSign c saltedSign v pk sk msg)
    (main : PK → OracleComp ((unifSpec + saltedSpec hs R) + (M →ₒ Sig)) (M × Sig))
    (hbound : ∀ pk, IsQueryBoundP (main pk) (fun t => isSignQuery hs R M Sig t = true) N) :
    𝒟[cmaExperiment keygen verify (realSigner sign) main] =
      𝒟[do
        let s ← answerTape V N
        Prod.fst <$> (simulateQ (plainRealImpl c s)
          (saltProgram (N := N) keygen verify saltedSign main)).run ∅] := by
  simp only [map_run_simulateQ_plainRealImpl_saltProgram]
  rw [OracleComp.evalDist_bind_bind_swap]
  unfold cmaExperiment
  refine OracleComp.evalDist_bind_congr_of_support _ _ _ fun keys _ => ?_
  obtain ⟨pk, sk⟩ := keys
  dsimp only
  rw [cmaImpl_eq_drawImpl c hsign pk sk]
  let _ : MeasurableSpace ((M × Sig) × CmaState (saltedSpec hs R) M Sig) := ⊤
  rw [evalDist_bind_of_discrete, evalDist_run_drawImpl_eq_tapeList _ _ _ _ _ N,
    ← evalDist_bind_of_discrete]
  simp only [AnswerTape.tapeList_eq_map_answerTape, bind_map_left, bind_assoc]
  refine OracleComp.evalDist_bind_congr_of_support _ _ _ fun s _ => ?_
  have hproj := map_run_flatSaltImpl_eq_tapeDrawImpl c (sign := sign) (saltedSign := saltedSign) s pk sk
    (hbound pk)
    ((0, []), ∅) (by simp)
  have h0 : saltTapeState s (((0 : ℕ), ([] : QueryLog (M →ₒ Sig))),
      (∅ : (saltedSpec hs R).QueryCache)) = ((∅, []), List.ofFn s) := rfl
  rw [h0] at hproj
  rw [← hproj]
  simp only [bind_map_left, pure_bind, Prod.map, id, saltTapeState]

variable (hs R N) in
/-- The public salted-oracle queries of the derivation world. -/
def isSaltedQuery : (saltWorld (hs := hs) (R := R) N).Domain → Bool
  | .inl (.inr (.inr _)) => true
  | _ => false

/-- With distinct salts the real derivation-world game is the plain one. -/
theorem realImpl_saltEncoding {s : Fin N → V} (hinj : Function.Injective s) :
    (saltEncoding hs R c N).realImpl s = plainRealImpl c s := by
  rw [SecretEncoding.realImpl, deriveImpl_saltEncoding c hinj]

open scoped Classical in
/-- **Fresh salts hide the salted hashes of signing.** For a signer that draws a fresh salt
from `V`, an adversary making at most `N` signing queries, and a derivation-world program making
at most `q` public salted queries, the chosen-message experiment succeeds at most as often as the
ideal derivation-world game, in which each signing's salted hashes are independent fresh values,
plus `q · 2N / |V|` for hitting a salted point and `C(N, 2) / |V|` for two equal salts. -/
theorem cmaExperiment_le_idealSaltProgram [Inhabited Sig] [SampleableType V] [Fintype V]
    (keygen : ProbComp (PK × SK))
    (verify : PK → M → Sig → OracleComp (unifSpec + saltedSpec hs R) Bool)
    {sign saltedSign : PK → SK → M → OracleComp (unifSpec + saltedSpec hs R) Sig}
    (hsign : ∀ pk sk msg, sign pk sk msg =
      (liftM ($ᵗ V : ProbComp V) : OracleComp (unifSpec + saltedSpec hs R) V) >>=
        fun v => fixedSaltSign c saltedSign v pk sk msg)
    (main : PK → OracleComp ((unifSpec + saltedSpec hs R) + (M →ₒ Sig)) (M × Sig))
    (hbound : ∀ pk, IsQueryBoundP (main pk) (fun t => isSignQuery hs R M Sig t = true) N)
    {q : ℕ} (hq : IsQueryBoundP (saltProgram (N := N) keygen verify saltedSign main)
      (fun t => isSaltedQuery hs R N t = true) q) :
    𝒟[cmaExperiment keygen verify (realSigner sign) main] {true} ≤
      Pr{let z ← (simulateQ (SecretEncoding.idealImpl (saltedSpec hs R) (Fin N × ByteArray) R)
          (saltProgram (N := N) keygen verify saltedSign main)).run (∅, ∅)}[z.1 = true] +
        q * (2 * N / Fintype.card V) + N.choose 2 / Fintype.card V := by
  set E := saltEncoding hs R c N
  set prog := saltProgram (N := N) keygen verify saltedSign main
  -- The experiment is the plain derivation-world game with the salts drawn ahead.
  have h1 : 𝒟[cmaExperiment keygen verify (realSigner sign) main] {true} =
      Pr{let s ← answerTape V N; let z ← (simulateQ (plainRealImpl c s) prog).run ∅}[
        z.1 = true] := by
    rw [evalDist_cmaExperiment_eq_saltProgram c keygen verify hsign main hbound,
      ← prEvent_eq_evalDist_singleton]
    simp only [map_bind, Functor.map_map]
    rfl
  -- Distinct salts make the plain game the real hidden-seed game; equal salts are the
  -- birthday term.
  have h2 : Pr{let s ← answerTape V N; let z ← (simulateQ (plainRealImpl c s) prog).run ∅}[
        z.1 = true] ≤
      Pr{let s ← answerTape V N; let z ← (simulateQ (E.realImpl s) prog).run ∅}[
        Function.Injective s ∧ z.1 = true] + Pr{let s ← answerTape V N}[¬ Function.Injective s] := by
    have := prEvent_bind_le_add_of_forall_le (answerTape V N)
      (fun s => (fun z => z.1 = true) <$> (simulateQ (plainRealImpl c s) prog).run ∅)
      (fun s => (fun z => Function.Injective s ∧ z.1 = true) <$>
        (simulateQ (E.realImpl s) prog).run ∅)
      (fun s => (pure (¬ Function.Injective s) : ProbComp Prop)) id id id fun s => ?_
    · simpa only [id_map, bind_pure_comp] using this
    · simp only [id_map]
      by_cases hinj : Function.Injective s
      · rw [realImpl_saltEncoding c hinj]
        simp only [hinj, true_and]
        exact le_self_add
      · have h1 : prEvent (pure True : ProbComp Prop) = 1 := by
          simp
        simp only [hinj, not_false_eq_true, h1]
        exact (prEvent_le_one _).trans le_add_self
  -- The hidden-seed lemma: the real game is the ideal one up to hitting a salted point.
  have h3 := E.prEvent_realImpl_le_add_mul (ms := answerTape V N)
    (fun t => prEvent_mem_range_saltEncoding_le hs R c N t)
    (p := fun t => isSaltedQuery hs R N t = true) (fun _ _ => rfl) hq
    (fun s z => Function.Injective s ∧ z.1 = true)
  have h4 : Pr{let s ← answerTape V N; let z ← (simulateQ
        (SecretEncoding.idealImpl (saltedSpec hs R) (Fin N × ByteArray) R) prog).run (∅, ∅)}[
        Function.Injective s ∧ (z.1, E.merge s z.2).1 = true] ≤
      Pr{let z ← (simulateQ (SecretEncoding.idealImpl (saltedSpec hs R) (Fin N × ByteArray) R)
        prog).run (∅, ∅)}[z.1 = true] := by
    refine le_of_le_of_eq (b := Pr{let s ← answerTape V N; let z ← (simulateQ
        (SecretEncoding.idealImpl (saltedSpec hs R) (Fin N × ByteArray) R) prog).run (∅, ∅)}[
        z.1 = true]) ?_ (prEvent_bind_const _ _)
    have := prEvent_bind_mono_of_forall_le (answerTape V N)
      (fun s => (fun z => Function.Injective s ∧ (z.1, E.merge s z.2).1 = true) <$> (simulateQ
        (SecretEncoding.idealImpl (saltedSpec hs R) (Fin N × ByteArray) R) prog).run (∅, ∅))
      (fun _ => (fun z => z.1 = true) <$> (simulateQ
        (SecretEncoding.idealImpl (saltedSpec hs R) (Fin N × ByteArray) R) prog).run (∅, ∅))
      id id fun s => ?_
    · simpa only [id_map] using this
    · simp only [id_map]
      exact prEvent_mono _ _ _ fun z h => h.2
  calc _ = _ := h1
    _ ≤ _ := h2
    _ ≤ _ := add_le_add (h3.trans (add_le_add h4 le_rfl))
      (prEvent_not_injective_answerTape_le N)

/-! ## The ideal game as a chosen-message experiment -/

/-- Signing with a private salted oracle: the scheme's queries go to the shared random oracle,
its salted queries to a table of its own. -/
noncomputable def freshSaltImpl :
    QueryImpl (unifSpec + saltedSpec hs R)
      (StateT ((saltedSpec hs R).QueryCache × (ByteArray →ₒ R).QueryCache) ProbComp) :=
  ⟨fun
    | .inl n => StateT.mk fun st => (fun u => (u, st)) <$> (unifSpec.query n : ProbComp _)
    | .inr (.inl t) => StateT.mk fun st =>
      (fun z => (z.1, (z.2, st.2))) <$> ((saltedSpec hs R).randomOracle (.inl t)).run st.1
    | .inr (.inr pre) => StateT.mk fun st =>
      (fun z => (z.1, (st.1, z.2))) <$> ((ByteArray →ₒ R).randomOracle pre).run st.2⟩

/-- The signer whose salted hashes are a fresh random function for each signature. -/
noncomputable def freshSaltSigner
    (saltedSign : PK → SK → M → OracleComp (unifSpec + saltedSpec hs R) Sig) (pk : PK) (sk : SK)
    (msg : M) (cache : (saltedSpec hs R).QueryCache) :
    ProbComp (Sig × (saltedSpec hs R).QueryCache) :=
  (fun z => (z.1, z.2.1)) <$> (simulateQ freshSaltImpl (saltedSign pk sk msg)).run (cache, ∅)

/-- The `i`-th signing's part of the ideal game's derivation table. -/
def tableAt (i : Fin N) (T : (Fin N × ByteArray →ₒ R).QueryCache) : (ByteArray →ₒ R).QueryCache :=
  T.comap (fun pre => (i, pre)) fun _ u => u

omit [SampleableType R] in
/-- Writing at the `i`-th signing's input writes to its part of the table. -/
theorem tableAt_cacheQuery (i : Fin N) (T : (Fin N × ByteArray →ₒ R).QueryCache) (pre : ByteArray)
    (u : R) : tableAt i (T.cacheQuery (i, pre) u) = (tableAt i T).cacheQuery pre u :=
  QueryCache.comap_cacheQuery (fun pre => (i, pre)) (fun _ _ h => (Prod.mk.inj h).2) _ T pre u

/-- **The `i`-th signing in the ideal game is signing with a private table**: its derivations are
read from the `i`-th part of the ideal game's table. -/
theorem map_run_simulateQ_idealImpl_deriveSalt (i : Fin N) {α : Type}
    (oa : OracleComp (unifSpec + saltedSpec hs R) α)
    (st : SecretEncoding.SplitCache (saltedSpec hs R) (Fin N × ByteArray) R) :
    Prod.map id (fun st => (st.1, tableAt i st.2)) <$>
        (simulateQ (SecretEncoding.idealImpl (saltedSpec hs R) (Fin N × ByteArray) R ∘ₛ
          deriveSalt i) oa).run st =
      (simulateQ freshSaltImpl oa).run (st.1, tableAt i st.2) := by
  refine OracleComp.map_run_simulateQ_eq_of_query_map_eq (m := ProbComp) _ _
    (fun st => (st.1, tableAt i st.2))
    (fun t st => ?_) oa st
  rcases t with n | t | pre
  · simp [deriveSalt, freshSaltImpl, SecretEncoding.idealImpl_apply, Functor.map_map]
  · simp [deriveSalt, freshSaltImpl, SecretEncoding.idealImpl_apply, Functor.map_map]
  · rcases h : st.2 (i, pre) with _ | v
    · have h' : tableAt i st.2 pre = none := by simp [tableAt, h]
      simp only [deriveSalt, freshSaltImpl, QueryImpl.apply_compose, simulateQ_spec_query,
        StateT.run_mk, SecretEncoding.idealImpl_run_derive_none h, Functor.map_map]
      simp [h', tableAt_cacheQuery]
    · have h' : tableAt i st.2 pre = some v := by simp [tableAt, h]
      simp only [deriveSalt, freshSaltImpl, QueryImpl.apply_compose, simulateQ_spec_query,
        StateT.run_mk, SecretEncoding.idealImpl_run_derive_some h, map_pure]
      simp [h']

/-- The chosen-message oracles of the derivation world, run in the ideal game, as one handler on
the counter, the log, the public cache and the derivation table. -/
noncomputable def flatIdealImpl [Inhabited Sig]
    (saltedSign : PK → SK → M → OracleComp (unifSpec + saltedSpec hs R) Sig) (pk : PK) (sk : SK) :
    QueryImpl ((unifSpec + saltedSpec hs R) + (M →ₒ Sig))
      (StateT ((ℕ × QueryLog (M →ₒ Sig)) ×
        SecretEncoding.SplitCache (saltedSpec hs R) (Fin N × ByteArray) R) ProbComp) :=
  ((SecretEncoding.idealImpl (saltedSpec hs R) (Fin N × ByteArray) R).mapStateTBase
    (saltSignImpl saltedSign pk sk)).flattenStateT

/-- A hash query of the flattened ideal game is the ideal oracles' query. -/
theorem flatIdealImpl_run_inl [Inhabited Sig]
    (saltedSign : PK → SK → M → OracleComp (unifSpec + saltedSpec hs R) Sig)
    (pk : PK) (sk : SK) (t : (unifSpec + saltedSpec hs R).Domain) (n : ℕ)
    (log : QueryLog (M →ₒ Sig))
    (st : SecretEncoding.SplitCache (saltedSpec hs R) (Fin N × ByteArray) R) :
    (flatIdealImpl saltedSign pk sk (.inl t)).run ((n, log), st) =
      (fun z => (z.1, ((n, log), z.2))) <$>
        (SecretEncoding.idealImpl (saltedSpec hs R) (Fin N × ByteArray) R (.inl t)).run st := by
  simp [flatIdealImpl, QueryImpl.flattenStateT_apply, saltSignImpl,
    QueryImpl.mapStateTBase_apply]

/-- A signing query of the flattened ideal game signs against the `n`-th derived salt and logs
it. -/
theorem flatIdealImpl_run_inr [Inhabited Sig]
    (saltedSign : PK → SK → M → OracleComp (unifSpec + saltedSpec hs R) Sig)
    (pk : PK) (sk : SK) (msg : M) {n : ℕ} (hn : n < N) (log : QueryLog (M →ₒ Sig))
    (st : SecretEncoding.SplitCache (saltedSpec hs R) (Fin N × ByteArray) R) :
    (flatIdealImpl saltedSign pk sk (.inr msg)).run ((n, log), st) =
      (fun z => (z.1, ((n + 1, log ++ [⟨msg, z.1⟩]), z.2))) <$>
        (simulateQ (SecretEncoding.idealImpl (saltedSpec hs R) (Fin N × ByteArray) R ∘ₛ
          deriveSalt ⟨n, hn⟩) (saltedSign pk sk msg)).run st := by
  simp only [flatIdealImpl, QueryImpl.flattenStateT_apply, saltSignImpl, hn, dite_true,
    QueryImpl.mapStateTBase_apply, StateT.run_mk, simulateQ_map, StateT.run_map, Functor.map_map,
    QueryImpl.simulateQ_compose]
  rfl

/-- The `i`-th signing in the ideal game draws no derivation of a later signing. -/
theorem table_eq_none_of_mem_support_deriveSalt (i : Fin N) {α : Type}
    (oa : OracleComp (unifSpec + saltedSpec hs R) α)
    (st : SecretEncoding.SplitCache (saltedSpec hs R) (Fin N × ByteArray) R)
    (hst : ∀ j : Fin N, i < j → ∀ pre, st.2 (j, pre) = none) :
    ∀ z ∈ support ((simulateQ (SecretEncoding.idealImpl (saltedSpec hs R) (Fin N × ByteArray) R ∘ₛ
        deriveSalt i) oa).run st), ∀ j : Fin N, i < j → ∀ pre, z.2.2 (j, pre) = none := by
  refine OracleComp.simulateQ_run_preserves_inv_of_query _
    (fun st => ∀ j : Fin N, i < j → ∀ pre, st.2 (j, pre) = none) (fun t st hinv w hw => ?_) oa st hst
  intro j hj pre
  rw [← Option.not_isSome_iff_eq_none]
  rcases t with n | t | p
  · simp only [deriveSalt, QueryImpl.apply_compose, simulateQ_spec_query] at hw
    rw [SecretEncoding.isSome_snd_apply_iff_of_mem_support_idealImpl hw, hinv j hj pre]
    simp
  · simp only [deriveSalt, QueryImpl.apply_compose, simulateQ_spec_query] at hw
    rw [SecretEncoding.isSome_snd_apply_iff_of_mem_support_idealImpl hw, hinv j hj pre]
    simp
  · simp only [deriveSalt, QueryImpl.apply_compose, simulateQ_spec_query] at hw
    rw [SecretEncoding.isSome_snd_apply_iff_of_mem_support_idealImpl hw, hinv j hj pre]
    simp only [Option.isSome_none, Bool.false_eq_true, Sum.inr.injEq, Prod.mk.injEq, false_or,
      not_and]
    intro h
    exact absurd (h ▸ hj) (lt_irrefl _)

/-- The chosen-message state of a state of `flatIdealImpl`: the public cache and the log. -/
def idealCmaState
    (st : (ℕ × QueryLog (M →ₒ Sig)) ×
      SecretEncoding.SplitCache (saltedSpec hs R) (Fin N × ByteArray) R) :
    CmaState (saltedSpec hs R) M Sig :=
  (st.2.1, st.1.2)

/-- **The ideal derivation-world run is the chosen-message run with the private-table signer**, as
long as the adversary makes at most `b` signing queries, `n + b ≤ N`, and the table holds no
derivation of the signings to come. -/
theorem map_run_flatIdealImpl_eq_cmaImpl [Inhabited Sig]
    (saltedSign : PK → SK → M → OracleComp (unifSpec + saltedSpec hs R) Sig) (pk : PK) (sk : SK)
    {α : Type} {oa : OracleComp ((unifSpec + saltedSpec hs R) + (M →ₒ Sig)) α} {b : ℕ}
    (hb : IsQueryBoundP oa (fun t => isSignQuery hs R M Sig t = true) b)
    (st : (ℕ × QueryLog (M →ₒ Sig)) ×
      SecretEncoding.SplitCache (saltedSpec hs R) (Fin N × ByteArray) R)
    (hst : st.1.1 + b ≤ N ∧ ∀ j : Fin N, st.1.1 ≤ j.val → ∀ pre, st.2.2 (j, pre) = none) :
    Prod.map id idealCmaState <$> (simulateQ (flatIdealImpl saltedSign pk sk) oa).run st =
      (simulateQ (cmaImpl (freshSaltSigner saltedSign pk sk)) oa).run (idealCmaState st) := by
  refine IsQueryBound.map_run_simulateQ_eq_of_query_map_eq hb
    (fun st b => st.1.1 + b ≤ N ∧ ∀ j : Fin N, st.1.1 ≤ j.val → ∀ pre, st.2.2 (j, pre) = none) _
    ?_ ?_ st hst
  · rintro (t | msg) b hcan ⟨⟨n, log⟩, st⟩ ⟨hinv, htab⟩ z hz
    · rw [flatIdealImpl_run_inl, support_map] at hz
      obtain ⟨w, hw, rfl⟩ := hz
      refine ⟨by simpa [isSignQuery] using hinv, fun j hj pre => ?_⟩
      rw [← Option.not_isSome_iff_eq_none,
        SecretEncoding.isSome_snd_apply_iff_of_mem_support_idealImpl hw, htab j hj pre]
      simp
    · have hb : 0 < b := by simpa [isSignQuery] using hcan
      have hn : n < N := by simp at hinv; omega
      rw [flatIdealImpl_run_inr saltedSign pk sk msg hn, support_map] at hz
      obtain ⟨w, hw, rfl⟩ := hz
      refine ⟨by simp only [isSignQuery, ite_true]; simp at hinv; omega, fun j hj pre => ?_⟩
      exact table_eq_none_of_mem_support_deriveSalt ⟨n, hn⟩ _ st
        (fun j hj pre => htab j (le_of_lt hj) pre) w hw j (by simp at hj ⊢; omega) pre
  · rintro (t | msg) b hcan ⟨⟨n, log⟩, st⟩ ⟨hinv, htab⟩
    · rw [flatIdealImpl_run_inl]
      rcases t with m | t
      · simp [idealCmaState, cmaImpl, cmaOracleImpl, SecretEncoding.idealImpl_apply,
          Functor.map_map, unifFwdImpl]
      · simp [idealCmaState, cmaImpl, cmaOracleImpl, SecretEncoding.idealImpl_apply,
          Functor.map_map]
    · have hb : 0 < b := by simpa [isSignQuery] using hcan
      have hn : n < N := by simp at hinv; omega
      rw [flatIdealImpl_run_inr saltedSign pk sk msg hn]
      have hempty : tableAt ⟨n, hn⟩ st.2 = ∅ := by
        ext pre
        have := htab ⟨n, hn⟩ le_rfl pre
        simp only [tableAt, QueryCache.comap_apply, QueryCache.empty_apply]
        erw [this]
        rfl
      have hinner := map_run_simulateQ_idealImpl_deriveSalt ⟨n, hn⟩ (saltedSign pk sk msg) st
      rw [hempty] at hinner
      simp only [idealCmaState, cmaImpl, QueryImpl.add_apply_inr, cmaSignImpl, StateT.run_mk,
        freshSaltSigner, ← hinner, Functor.map_map]
      rfl

/-- A computation lifted from the public random oracle runs in the ideal game on the public
cache alone. -/
theorem map_run_simulateQ_idealImpl_withDerivationsLift {α : Type}
    (oa : OracleComp (unifSpec + saltedSpec hs R) α)
    (st : SecretEncoding.SplitCache (saltedSpec hs R) (Fin N × ByteArray) R) :
    Prod.map id Prod.fst <$> (simulateQ (SecretEncoding.idealImpl (saltedSpec hs R)
        (Fin N × ByteArray) R) (simulateQ ((saltedSpec hs R).withDerivationsLift
          (Fin N × ByteArray) R) oa)).run st =
      (simulateQ (saltedSpec hs R).romImpl oa).run st.1 := by
  rw [← QueryImpl.simulateQ_compose]
  refine OracleComp.map_run_simulateQ_eq_of_query_map_eq (m := ProbComp) _ _ Prod.fst
    (fun t st => ?_) oa st
  rcases t with m | t
  · simp [SecretEncoding.idealImpl_apply, Functor.map_map, unifFwdImpl]
  · simp [SecretEncoding.idealImpl_apply, Functor.map_map]

open scoped Classical in
/-- **The ideal derivation-world game is the chosen-message experiment whose signer has a
private salted oracle**, for an adversary making at most `N` signing queries. -/
theorem map_run_simulateQ_idealImpl_saltProgram [Inhabited Sig] (keygen : ProbComp (PK × SK))
    (verify : PK → M → Sig → OracleComp (unifSpec + saltedSpec hs R) Bool)
    (saltedSign : PK → SK → M → OracleComp (unifSpec + saltedSpec hs R) Sig)
    (main : PK → OracleComp ((unifSpec + saltedSpec hs R) + (M →ₒ Sig)) (M × Sig))
    (hbound : ∀ pk, IsQueryBoundP (main pk) (fun t => isSignQuery hs R M Sig t = true) N) :
    Prod.fst <$> (simulateQ (SecretEncoding.idealImpl (saltedSpec hs R) (Fin N × ByteArray) R)
        (saltProgram (N := N) keygen verify saltedSign main)).run (∅, ∅) =
      cmaExperiment keygen verify (freshSaltSigner saltedSign) main := by
  simp only [saltProgram, simulateQ_bind, StateT.run_bind, map_bind,
    SecretEncoding.run_simulateQ_idealImpl_liftM, bind_map_left, cmaExperiment]
  refine bind_congr fun keys => ?_
  rw [OracleComp.simulateQ_mapStateTBase_run_eq_map_flattenStateT, bind_map_left]
  have hproj := map_run_flatIdealImpl_eq_cmaImpl saltedSign keys.1 keys.2 (hbound keys.1)
    ((0, []), (∅, ∅)) ⟨(zero_add N).le, fun _ _ _ => rfl⟩
  have h0 : idealCmaState (((0 : ℕ), ([] : QueryLog (M →ₒ Sig))),
      ((∅, ∅) : SecretEncoding.SplitCache (saltedSpec hs R) (Fin N × ByteArray) R)) = (∅, []) :=
    rfl
  rw [h0, flatIdealImpl] at hproj
  rw [← hproj, bind_map_left]
  refine bind_congr fun z => ?_
  have hv := map_run_simulateQ_idealImpl_withDerivationsLift (N := N)
    (verify keys.1 z.1.1 z.1.2) z.2.2
  simp only [StateT.run'_eq, Prod.map, idealCmaState, id, ← hv, Functor.map_map, simulateQ_pure,
    StateT.run_pure, map_pure, bind_map_left]

variable (hs R) in
/-- The salted-oracle queries of the scheme's own programs. -/
def isSaltedPubQuery : (unifSpec + saltedSpec hs R).Domain → Bool
  | .inr (.inr _) => true
  | _ => false

variable (hs R M Sig) in
/-- The salted-oracle queries of a chosen-message adversary. -/
def isSaltedCmaQuery : ((unifSpec + saltedSpec hs R) + (M →ₒ Sig)).Domain → Bool
  | .inl (.inr (.inr _)) => true
  | _ => false

omit [DecidableEq ι] [(t : ι) → SampleableType (hs.Range t)] [SampleableType R] in
/-- **The program's salted queries are the adversary's and the verifier's.** -/
theorem isQueryBoundP_saltProgram [Inhabited Sig] (keygen : ProbComp (PK × SK))
    (verify : PK → M → Sig → OracleComp (unifSpec + saltedSpec hs R) Bool)
    (saltedSign : PK → SK → M → OracleComp (unifSpec + saltedSpec hs R) Sig)
    (main : PK → OracleComp ((unifSpec + saltedSpec hs R) + (M →ₒ Sig)) (M × Sig)) {qH qV : ℕ}
    (hmain : ∀ pk, IsQueryBoundP (main pk) (fun t => isSaltedCmaQuery hs R M Sig t = true) qH)
    (hverify : ∀ pk msg σ,
      IsQueryBoundP (verify pk msg σ) (fun t => isSaltedPubQuery hs R t = true) qV) :
    IsQueryBoundP (saltProgram (N := N) keygen verify saltedSign main)
      (fun t => isSaltedQuery hs R N t = true) (qH + qV) := by
  rw [← zero_add (qH + qV)]
  refine isQueryBoundP_bind
    (isQueryBoundP_liftM_withDerivations (fun _ h => Bool.false_ne_true h) keygen)
    fun keys _ => isQueryBoundP_bind ?_ fun z _ => ?_
  · refine (hmain keys.1).simulateQ_run_StateT_of_step (fun t st => ?_) _
    rcases t with t | msg
    · rcases t with n | t | pre <;>
        simp [saltSignImpl, isSaltedCmaQuery, isSaltedQuery, isQueryBoundP_map_iff]
    · simp only [saltSignImpl, StateT.run_mk, isSaltedCmaQuery, Bool.false_eq_true, ite_false]
      split
      · rw [isQueryBoundP_map_iff]
        refine isQueryBoundP_simulateQ_zero _ fun t => ?_
        rcases t with n | t | pre <;>
          exact (isQueryBoundP_query_iff _ _ _).2 fun h => absurd h Bool.false_ne_true
      · exact isQueryBoundP_pure _ _ _
  · rw [← add_zero qV]
    refine isQueryBoundP_bind ?_ fun _ _ => isQueryBoundP_pure _ _ _
    refine (hverify _ _ _).simulateQ_of_step (fun t ht => ?_) fun t ht => ?_
    · rcases t with n | t | pre <;> simp_all [isSaltedPubQuery, isSaltedQuery]
    · rcases t with n | t | pre <;> simp_all [isSaltedPubQuery, isSaltedQuery]

/-- **Fresh salts make the salted hashes of signing private.** For a signer that draws a fresh
salt from `V`, an adversary making at most `N` signing queries and at most `qH` salted-oracle
queries, and a verifier making at most `qV`, the chosen-message experiment succeeds at most as
often as the one whose signer hashes with its own fresh random salted oracle, plus
`(qH + qV) · 2N / |V|` for hitting a salted point and `C(N, 2) / |V|` for two equal salts. -/
theorem cmaExperiment_le_freshSaltSigner [Inhabited Sig] [SampleableType V] [Fintype V]
    (keygen : ProbComp (PK × SK))
    (verify : PK → M → Sig → OracleComp (unifSpec + saltedSpec hs R) Bool)
    {sign saltedSign : PK → SK → M → OracleComp (unifSpec + saltedSpec hs R) Sig}
    (hsign : ∀ pk sk msg, sign pk sk msg =
      (liftM ($ᵗ V : ProbComp V) : OracleComp (unifSpec + saltedSpec hs R) V) >>=
        fun v => fixedSaltSign c saltedSign v pk sk msg)
    (main : PK → OracleComp ((unifSpec + saltedSpec hs R) + (M →ₒ Sig)) (M × Sig))
    (hbound : ∀ pk, IsQueryBoundP (main pk) (fun t => isSignQuery hs R M Sig t = true) N)
    {qH qV : ℕ}
    (hmain : ∀ pk, IsQueryBoundP (main pk) (fun t => isSaltedCmaQuery hs R M Sig t = true) qH)
    (hverify : ∀ pk msg σ,
      IsQueryBoundP (verify pk msg σ) (fun t => isSaltedPubQuery hs R t = true) qV) :
    𝒟[cmaExperiment keygen verify (realSigner sign) main] {true} ≤
      𝒟[cmaExperiment keygen verify (freshSaltSigner saltedSign) main] {true} +
        (qH + qV : ℕ) * (2 * N / Fintype.card V) + N.choose 2 / Fintype.card V := by
  refine (cmaExperiment_le_idealSaltProgram c keygen verify hsign main hbound
    (isQueryBoundP_saltProgram keygen verify saltedSign main hmain hverify)).trans_eq ?_
  rw [← map_run_simulateQ_idealImpl_saltProgram keygen verify saltedSign main hbound,
    ← prEvent_eq_evalDist_singleton, Functor.map_map]

end Program

end Assay.RandomOracle
