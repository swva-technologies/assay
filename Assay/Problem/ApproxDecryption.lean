/-
  Assay - machine-checked cryptographic reference specifications
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/hatter6822/Orbcrypt/blob/main/LICENSE
-/
module

public import VCVio.CryptoFoundations.AsymmEncAlg.INDCPA.Oracle
public import VCVio.ProgramLogic.Relational.SimulateQ.UntilBad
public import Assay.Problem.RenyiTwo

/-!
# Decryption results of approximate homomorphic encryption (IND-CPA^D)

Li and Micciancio (EUROCRYPT 2021) showed that IND-CPA does not protect approximate homomorphic
encryption (CKKS) once decryption results are shared: a decrypted value carries its noise, and the
noise reveals the key. Their notion IND-CPA^D gives the adversary, besides the public key,

* left-or-right encryption: a query `(m₀, m₁)` returns an encryption of `m₀` or of `m₁`,
  according to the hidden bit;
* evaluation: a query `g` evaluates the circuit `g` on the ciphertexts so far, and the game
  records `g` applied to both lists of plaintexts;
* decryption: a query `i` returns the decryption of the `i`-th ciphertext, only when its left and
  right plaintexts agree, so that the answer cannot reveal the bit by its plaintext alone.

A scheme is given as a VCVio `AsymmEncAlg` (key generation and encryption) and a `HomEval`
(evaluation, the circuit on plaintexts, and decryption before rounding into a value group `V`).
Decryption is *flooded* (`realAnswer`): the raw decrypted value plus a fresh sample of a
distribution `flood`, as OpenFHE's `NOISE_FLOODING_DECRYPT` mode adds a discrete Gaussian.

*The bound* (`IND_CPAD_Advantage_le`): the IND-CPA^D advantage is at most the IND-CPA advantage of
the named reduction `reduction`, plus `2 · qD · δ`, plus the two probabilities `noiseFailure`
(one per bit) that a decryption query concerns a ciphertext whose noise lies outside a set
`noiseOK`, for an adversary making at most `qD` decryption queries, if shifting `flood` by any
noise in `noiseOK` moves it by at most `δ` in total variation. The proof:

1. Replace each answer by the plaintext's noiseless value plus flooding (`simAnswer`) when the
   noise lies in `noiseOK` (`mixedAnswer`): each such query costs `δ`, by VCVio's query-bounded
   budget (`measureETVDist_run_real_mixed`).
2. Replace the remaining answers too: the games agree until a query with noise outside `noiseOK`
   raises a flag, by VCVio's identical-until-bad lemma (`measureETVDist_run_mixed_sim`).
3. The simulated answers need neither the key nor the bit, so the game is the IND-CPA game of the
   reduction (`IND_CPA_LR_Experiment_reduction`).

*In Rényi divergence* (`IND_CPAD_Advantage_le_of_renyiTwo`): if instead shifting `flood` by noise
in `noiseOK` keeps it within `K` of itself in order-two Rényi divergence, the middle term is
`√(K^qD - 1)`. The first hop multiplies divergences over the run
(`Assay.RenyiTwo.renyiTwo_simulateQ_run_le_pow`) and converts to total variation once at the end,
so the queries enter under a square root, as in divergence-based analyses of noise flooding.

`noiseFailure` is measured in the game with simulated answers, where the adversary's view does not
depend on the key; bounding it is a noise analysis of the scheme's evaluation. `δ` is a property of
the flooding distribution alone. Neither is assumed here: both are terms of the bound.
-/

@[expose] public section

open OracleSpec OracleComp ENNReal MeasureTheory
open OracleComp.ProgramLogic.Relational

namespace Assay.ApproxDec

variable {M PK SK C G V : Type}

/-- Homomorphic evaluation and raw decryption of a public-key scheme with plaintexts `M` and
ciphertexts `C`: `eval pk g cs` evaluates the circuit `g` on the ciphertexts `cs` (it may read
any of them), `apply g ms` is the same circuit on plaintexts, `rawDecrypt sk c` is the decrypted
value before any rounding or decoding, and `value m` is the value a plaintext decrypts to without
noise. The noise of `c` as an encryption of `m` is `rawDecrypt sk c - value m`. -/
structure HomEval (M PK SK C G V : Type) where
  /-- Homomorphic evaluation of a circuit on the ciphertexts so far. -/
  eval : PK → G → List C → ProbComp C
  /-- The circuit on plaintexts. -/
  apply : G → List M → M
  /-- Decryption before rounding or decoding. -/
  rawDecrypt : SK → C → V
  /-- The noiseless decrypted value of a plaintext. -/
  value : M → V

/-- The oracles of an IND-CPA^D adversary: uniform sampling, left-or-right encryption, evaluation
of a circuit on the ciphertexts so far, and decryption of the `i`-th ciphertext. -/
abbrev spec (M C G V : Type) :=
  unifSpec + ((M × M →ₒ C) + (G →ₒ C) + (ℕ →ₒ Option V))

variable (M C G V) in
/-- The decryption queries. -/
def isDecryption : (spec M C G V).Domain → Bool
  | .inr (.inr _) => true
  | _ => false

/-- An IND-CPA^D adversary: given the public key, it queries the oracles and guesses the bit. -/
abbrev Adversary (M PK C G V : Type) := PK → OracleComp (spec M C G V) Bool

/-- The game's state: every ciphertext with its left and right plaintexts, in order, and a flag. -/
abbrev State (M C : Type) := List (C × M × M) × Bool

variable [DecidableEq M]

/-- The game's handler at hidden bit `b`. An encryption query `(m₀, m₁)` encrypts `m₀` if `b`
and `m₁` otherwise; an evaluation query `g` evaluates `g` on the ciphertexts so far and records
`g` on both plaintext lists. A decryption query `i` is answered, by `answer c m`, only when the
`i`-th ciphertext `c` has the same plaintext `m` on both sides; it raises the flag if `bad c m`. -/
def gameImpl (encAlg : AsymmEncAlg ProbComp M PK SK C) (hom : HomEval M PK SK C G V) (pk : PK)
    (b : Bool) (bad : C → M → Bool) (answer : C → M → ProbComp V) :
    QueryImpl (spec M C G V) (StateT (State M C) ProbComp) := ⟨fun t =>
  match t with
  | .inl n => StateT.mk fun s => do
      let x ← (liftM (unifSpec.query n) : ProbComp _)
      return (x, s)
  | .inr (.inl (.inl mm)) => StateT.mk fun s => do
      let c ← encAlg.encrypt pk (if b then mm.1 else mm.2)
      return (c, (s.1.concat (c, mm.1, mm.2), s.2))
  | .inr (.inl (.inr g)) => StateT.mk fun s => do
      let c ← hom.eval pk g (s.1.map (·.1))
      return (c, (s.1.concat (c, hom.apply g (s.1.map (·.2.1)), hom.apply g (s.1.map (·.2.2))),
        s.2))
  | .inr (.inr i) => StateT.mk fun s =>
      match s.1[i]? with
      | some (c, m₀, m₁) =>
          if m₀ = m₁ then do
            let v ← answer c m₀
            return (some v, (s.1, s.2 || bad c m₀))
          else return (none, s)
      | none => return (none, s)⟩


section Apply

variable (encAlg : AsymmEncAlg ProbComp M PK SK C) (hom : HomEval M PK SK C G V) (pk : PK)
  (b : Bool) (bad : C → M → Bool) (answer : C → M → ProbComp V) (s : State M C)

/-- A sampling query of the game. -/
@[simp] theorem gameImpl_run_unif (n : ℕ) :
    ((gameImpl encAlg hom pk b bad answer) (.inl n)).run s =
      (fun x => (x, s)) <$> (liftM (unifSpec.query n) : ProbComp _) := rfl

/-- An encryption query of the game. -/
@[simp] theorem gameImpl_run_enc (mm : M × M) :
    ((gameImpl encAlg hom pk b bad answer) (.inr (.inl (.inl mm)))).run s =
      (fun c => (c, (s.1.concat (c, mm.1, mm.2), s.2))) <$>
        encAlg.encrypt pk (if b then mm.1 else mm.2) := by
  simp [gameImpl]

/-- An evaluation query of the game. -/
@[simp] theorem gameImpl_run_eval (g : G) :
    ((gameImpl encAlg hom pk b bad answer) (.inr (.inl (.inr g)))).run s =
      (fun c => (c, (s.1.concat (c, hom.apply g (s.1.map (·.2.1)),
        hom.apply g (s.1.map (·.2.2))), s.2))) <$> hom.eval pk g (s.1.map (·.1)) := by
  simp [gameImpl]

/-- A decryption query of the game. -/
theorem gameImpl_run_dec (i : ℕ) :
    ((gameImpl encAlg hom pk b bad answer) (.inr (.inr i))).run s =
      match s.1[i]? with
      | some (c, m₀, m₁) =>
          if m₀ = m₁ then (fun v => (some v, (s.1, s.2 || bad c m₀))) <$> answer c m₀
          else pure (none, s)
      | none => pure (none, s) := by
  simp only [gameImpl]
  rcases h : s.1[i]? with _ | ⟨c, m₀, m₁⟩ <;> simp [h]

end Apply

variable [AddCommGroup V]

/-- The noise of `c` as an encryption of `m` falls outside `noiseOK`. -/
def noiseBad (hom : HomEval M PK SK C G V) (noiseOK : V → Prop) [DecidablePred noiseOK]
    (sk : SK) (c : C) (m : M) : Bool :=
  !decide (noiseOK (hom.rawDecrypt sk c - hom.value m))

/-- Flooded decryption: the raw decrypted value plus a fresh sample of `flood`. -/
def realAnswer (hom : HomEval M PK SK C G V) (flood : ProbComp V) (sk : SK) (c : C) (_m : M) :
    ProbComp V :=
  (hom.rawDecrypt sk c + ·) <$> flood

/-- The simulated answer: the noiseless value of the plaintext plus a fresh sample of `flood`. It
needs neither the key nor the hidden bit. -/
def simAnswer (hom : HomEval M PK SK C G V) (flood : ProbComp V) (_c : C) (m : M) : ProbComp V :=
  (hom.value m + ·) <$> flood

/-- The intermediate answer: simulated when the noise lies in `noiseOK`, flooded otherwise. -/
def mixedAnswer (hom : HomEval M PK SK C G V) (flood : ProbComp V) (noiseOK : V → Prop)
    [DecidablePred noiseOK] (sk : SK) (c : C) (m : M) : ProbComp V :=
  if noiseBad hom noiseOK sk c m then realAnswer hom flood sk c m else simAnswer hom flood c m

/-- The run of the adversary in the game with decryption answers `answer`. -/
def run (encAlg : AsymmEncAlg ProbComp M PK SK C) (hom : HomEval M PK SK C G V)
    (noiseOK : V → Prop) [DecidablePred noiseOK] (adversary : Adversary M PK C G V)
    (pk : PK) (sk : SK) (b : Bool) (answer : C → M → ProbComp V) :
    ProbComp (Bool × State M C) :=
  (simulateQ (gameImpl encAlg hom pk b (noiseBad hom noiseOK sk) answer) (adversary pk)).run
    ([], false)

/-- The IND-CPA^D experiment at hidden bit `b`, with flooded decryption by `flood`. -/
def IND_CPAD_Experiment (encAlg : AsymmEncAlg ProbComp M PK SK C) (hom : HomEval M PK SK C G V)
    (flood : ProbComp V) (adversary : Adversary M PK C G V) (b : Bool) : ProbComp Bool := do
  let (pk, sk) ← encAlg.keygen
  let z ← run encAlg hom (fun _ => True) adversary pk sk b (realAnswer hom flood sk)
  return z.1

/-- The IND-CPA^D advantage: the distance between the experiments at the two bits, in the
convention of `AsymmEncAlg.IND_CPA_Advantage` (`IND_CPA_Advantage_eq_boolDist_LR`). -/
noncomputable def IND_CPAD_Advantage (encAlg : AsymmEncAlg ProbComp M PK SK C)
    (hom : HomEval M PK SK C G V) (flood : ProbComp V) (adversary : Adversary M PK C G V) :
    ℝ≥0∞ :=
  𝒟[IND_CPAD_Experiment encAlg hom flood adversary true].boolDist
    𝒟[IND_CPAD_Experiment encAlg hom flood adversary false]

/-- The probability, in the game with simulated decryptions at bit `b`, that some answered
decryption query is of a ciphertext whose noise falls outside `noiseOK`. -/
noncomputable def noiseFailure (encAlg : AsymmEncAlg ProbComp M PK SK C)
    (hom : HomEval M PK SK C G V) (flood : ProbComp V) (noiseOK : V → Prop)
    [DecidablePred noiseOK] (adversary : Adversary M PK C G V) (b : Bool) : ℝ≥0∞ :=
  Pr{let z ← (encAlg.keygen >>= fun ks =>
    run encAlg hom noiseOK adversary ks.1 ks.2 b (simAnswer hom flood))}[z.2.2 = true]

/-- The reduction's handler: encryption queries go to the left-or-right oracle, evaluation runs on
the public key, and an admissible decryption query is answered with `simAnswer`. -/
def reductionImpl (encAlg : AsymmEncAlg ProbComp M PK SK C) (hom : HomEval M PK SK C G V)
    (flood : ProbComp V) (pk : PK) :
    QueryImpl (spec M C G V) (StateT (List (C × M × M)) (OracleComp encAlg.IND_CPA_oracleSpec)) :=
  ⟨fun t =>
  match t with
  | .inl n => StateT.mk fun s => do
      let x ← (liftM (unifSpec.query n) : OracleComp encAlg.IND_CPA_oracleSpec _)
      return (x, s)
  | .inr (.inl (.inl mm)) => StateT.mk fun s => do
      let c ← (liftM ((M × M →ₒ C).query mm) : OracleComp encAlg.IND_CPA_oracleSpec _)
      return (c, s.concat (c, mm.1, mm.2))
  | .inr (.inl (.inr g)) => StateT.mk fun s => do
      let c ← (liftM (hom.eval pk g (s.map (·.1))) : OracleComp encAlg.IND_CPA_oracleSpec _)
      return (c, s.concat (c, hom.apply g (s.map (·.2.1)), hom.apply g (s.map (·.2.2))))
  | .inr (.inr i) => StateT.mk fun s =>
      match s[i]? with
      | some (c, m₀, m₁) =>
          if m₀ = m₁ then do
            let v ← (liftM (simAnswer hom flood c m₀) : OracleComp encAlg.IND_CPA_oracleSpec _)
            return (some v, s)
          else return (none, s)
      | none => return (none, s)⟩

section ReductionApply

variable (encAlg : AsymmEncAlg ProbComp M PK SK C) (hom : HomEval M PK SK C G V)
  (flood : ProbComp V) (pk : PK) (s : List (C × M × M))

/-- A sampling query of the reduction. -/
@[simp] theorem reductionImpl_run_unif (n : ℕ) :
    ((reductionImpl encAlg hom flood pk) (.inl n)).run s =
      (fun x => (x, s)) <$> (liftM (unifSpec.query n) : OracleComp encAlg.IND_CPA_oracleSpec _) :=
  by simp [reductionImpl]

/-- An encryption query of the reduction. -/
@[simp] theorem reductionImpl_run_enc (mm : M × M) :
    ((reductionImpl encAlg hom flood pk) (.inr (.inl (.inl mm)))).run s =
      (fun c => (c, s.concat (c, mm.1, mm.2))) <$>
        (liftM ((M × M →ₒ C).query mm) : OracleComp encAlg.IND_CPA_oracleSpec _) := by
  simp [reductionImpl]

/-- An evaluation query of the reduction. -/
@[simp] theorem reductionImpl_run_eval (g : G) :
    ((reductionImpl encAlg hom flood pk) (.inr (.inl (.inr g)))).run s =
      (fun c => (c, s.concat (c, hom.apply g (s.map (·.2.1)), hom.apply g (s.map (·.2.2))))) <$>
        (liftM (hom.eval pk g (s.map (·.1))) : OracleComp encAlg.IND_CPA_oracleSpec _) := by
  simp [reductionImpl]

/-- A decryption query of the reduction. -/
theorem reductionImpl_run_dec (i : ℕ) :
    ((reductionImpl encAlg hom flood pk) (.inr (.inr i))).run s =
      match s[i]? with
      | some (c, m₀, m₁) =>
          if m₀ = m₁ then (fun v => (some v, s)) <$>
            (liftM (simAnswer hom flood c m₀) : OracleComp encAlg.IND_CPA_oracleSpec _)
          else pure (none, s)
      | none => pure (none, s) := by
  simp only [reductionImpl]
  rcases h : s[i]? with _ | ⟨c, m₀, m₁⟩ <;> simp [h]

end ReductionApply

/-- The IND-CPA adversary built from an IND-CPA^D adversary: it runs it with `reductionImpl`. -/
def reduction (encAlg : AsymmEncAlg ProbComp M PK SK C) (hom : HomEval M PK SK C G V)
    (flood : ProbComp V) (adversary : Adversary M PK C G V) : encAlg.IND_CPA_Adversary :=
  fun pk => (simulateQ (reductionImpl encAlg hom flood pk) (adversary pk)).run' []

/-- Through the left-or-right oracle at bit `b`, the reduction's run is the game with simulated
decryptions at bit `b`, without its flag. -/
theorem simulateQ_run_reductionImpl (encAlg : AsymmEncAlg ProbComp M PK SK C)
    (hom : HomEval M PK SK C G V) (flood : ProbComp V) (bad : C → M → Bool) (pk : PK) (b : Bool)
    {α : Type} (oa : OracleComp (spec M C G V) α) (s : List (C × M × M)) (fl : Bool) :
    simulateQ (encAlg.IND_CPA_queryImpl pk b)
        ((simulateQ (reductionImpl encAlg hom flood pk) oa).run s) =
      (fun z => (z.1, z.2.1)) <$>
        (simulateQ (gameImpl encAlg hom pk b bad (simAnswer hom flood)) oa).run (s, fl) := by
  induction oa using OracleComp.inductionOn generalizing s fl with
  | pure a => simp
  | query_bind t k ih =>
    rcases t with n | (mm | g) | i
    · simp only [simulateQ_bind, simulateQ_query, OracleQuery.input_query, OracleQuery.cont_query,
        id_map, StateT.run_bind]
      rw [reductionImpl_run_unif, gameImpl_run_unif]
      simp only [simulateQ_map, bind_map_left, map_bind]
      have hq : simulateQ (encAlg.IND_CPA_queryImpl pk b)
          (liftM (unifSpec.query n) : OracleComp encAlg.IND_CPA_oracleSpec _) =
          (liftM (unifSpec.query n) : ProbComp _) := by
        rw [AsymmEncAlg.IND_CPA_queryImpl, QueryImpl.simulateQ_add_liftM_query_left]
        rfl
      rw [hq]
      exact bind_congr fun a => ih a s fl
    · simp only [simulateQ_bind, simulateQ_query, OracleQuery.input_query, OracleQuery.cont_query,
        id_map, StateT.run_bind]
      rw [reductionImpl_run_enc, gameImpl_run_enc]
      simp only [simulateQ_map, bind_map_left, map_bind]
      rw [AsymmEncAlg.IND_CPA_queryImpl, QueryImpl.simulateQ_add_liftM_query_right]
      exact bind_congr fun c => ih c _ _
    · simp only [simulateQ_bind, simulateQ_query, OracleQuery.input_query, OracleQuery.cont_query,
        id_map, StateT.run_bind]
      rw [reductionImpl_run_eval, gameImpl_run_eval]
      simp only [simulateQ_map, bind_map_left, map_bind]
      rw [AsymmEncAlg.IND_CPA_queryImpl, QueryImpl.simulateQ_add_liftM_left, simulateQ_id']
      exact bind_congr fun c => ih c _ _
    · simp only [simulateQ_bind, simulateQ_query, OracleQuery.input_query, OracleQuery.cont_query,
        id_map, StateT.run_bind, reductionImpl_run_dec, gameImpl_run_dec]
      rcases h : s[i]? with _ | ⟨c, m₀, m₁⟩
      · simpa using ih none s fl
      · by_cases hm : m₀ = m₁
        · simp only [hm, ite_true, simulateQ_map, bind_map_left, map_bind]
          rw [AsymmEncAlg.IND_CPA_queryImpl, QueryImpl.simulateQ_add_liftM_left, simulateQ_id']
          exact bind_congr fun v => ih _ _ _
        · simpa [hm] using ih none s fl

omit [AddCommGroup V] in
/-- The game's outputs and records do not depend on how the flag is raised. -/
theorem map_run_gameImpl_flag (encAlg : AsymmEncAlg ProbComp M PK SK C)
    (hom : HomEval M PK SK C G V) (pk : PK) (b : Bool) (bad bad' : C → M → Bool)
    (answer : C → M → ProbComp V) {α : Type} (oa : OracleComp (spec M C G V) α)
    (s : List (C × M × M)) (fl fl' : Bool) :
    (fun z => (z.1, z.2.1)) <$> (simulateQ (gameImpl encAlg hom pk b bad answer) oa).run (s, fl) =
      (fun z => (z.1, z.2.1)) <$>
        (simulateQ (gameImpl encAlg hom pk b bad' answer) oa).run (s, fl') := by
  induction oa using OracleComp.inductionOn generalizing s fl fl' with
  | pure a => simp
  | query_bind t k ih =>
    simp only [simulateQ_bind, simulateQ_query, OracleQuery.input_query, OracleQuery.cont_query,
      id_map, StateT.run_bind, map_bind]
    rcases t with n | (mm | g) | i
    · rw [gameImpl_run_unif, gameImpl_run_unif]
      simp only [bind_map_left]
      exact bind_congr fun x => ih x _ _ _
    · rw [gameImpl_run_enc, gameImpl_run_enc]
      simp only [bind_map_left]
      exact bind_congr fun x => ih x _ _ _
    · rw [gameImpl_run_eval, gameImpl_run_eval]
      simp only [bind_map_left]
      exact bind_congr fun x => ih x _ _ _
    · rw [gameImpl_run_dec, gameImpl_run_dec]
      rcases h : s[i]? with _ | ⟨c, m₀, m₁⟩
      · simpa [h] using ih none s fl fl'
      · by_cases hm : m₀ = m₁
        · simp only [hm, ite_true, bind_map_left]
          exact bind_congr fun v => ih _ _ _ _
        · simpa [h, hm] using ih none s fl fl'

/-- The experiment with simulated decryptions at bit `b` is the reduction's left-or-right
experiment at bit `b`. -/
theorem IND_CPA_LR_Experiment_reduction (encAlg : AsymmEncAlg ProbComp M PK SK C)
    (hom : HomEval M PK SK C G V) (flood : ProbComp V) (noiseOK : V → Prop)
    [DecidablePred noiseOK] (adversary : Adversary M PK C G V) (b : Bool) :
    encAlg.IND_CPA_LR_Experiment (reduction encAlg hom flood adversary) b =
      (do
        let ks ← encAlg.keygen
        let z ← run encAlg hom noiseOK adversary ks.1 ks.2 b (simAnswer hom flood)
        return z.1) := by
  unfold AsymmEncAlg.IND_CPA_LR_Experiment reduction run
  refine bind_congr fun ks => ?_
  have h := congrArg (Prod.fst <$> ·) (simulateQ_run_reductionImpl encAlg hom flood
    (noiseBad hom noiseOK ks.2) ks.1 b (adversary ks.1) [] false)
  simp only [Functor.map_map] at h
  simp only [StateT.run'_eq, simulateQ_map, h, bind_pure_comp]

omit [AddCommGroup V] in
/-- The handlers with different answers agree on every query but decryption. -/
theorem gameImpl_run_of_not_isDecryption (encAlg : AsymmEncAlg ProbComp M PK SK C)
    (hom : HomEval M PK SK C G V) (pk : PK) (b : Bool) (bad : C → M → Bool)
    (answer answer' : C → M → ProbComp V) (t : (spec M C G V).Domain)
    (ht : ¬isDecryption M C G V t = true) (s : State M C) :
    ((gameImpl encAlg hom pk b bad answer) t).run s =
      ((gameImpl encAlg hom pk b bad answer') t).run s := by
  rcases t with n | (mm | g) | i
  · rfl
  · rfl
  · rfl
  · exact absurd rfl ht

/-- **First hop.** Against an adversary making at most `qD` decryption queries, the game with
flooded decryptions and the game with `mixedAnswer` are within `qD · δ`, if shifting `flood` by a
noise in `noiseOK` moves it by at most `δ` in total variation. -/
theorem measureETVDist_run_real_mixed (encAlg : AsymmEncAlg ProbComp M PK SK C)
    (hom : HomEval M PK SK C G V) (flood : ProbComp V) (noiseOK : V → Prop)
    [DecidablePred noiseOK] {δ : ℝ≥0∞}
    (hFlood : ∀ e, noiseOK e →
      letI : MeasurableSpace V := ⊤
      measureETVDist ((e + ·) <$> flood) flood ≤ δ)
    (adversary : Adversary M PK C G V) (pk : PK) (sk : SK) (b : Bool) {qD : ℕ}
    (hq : (adversary pk).IsQueryBoundP (fun t => isDecryption M C G V t = true) qD) :
    measureETVDist (Prod.fst <$> run encAlg hom noiseOK adversary pk sk b (realAnswer hom flood sk))
      (Prod.fst <$> run encAlg hom noiseOK adversary pk sk b (mixedAnswer hom flood noiseOK sk)) ≤
      qD * δ := by
  -- VCVio's query-bounded budget: only a decryption query of a ciphertext with noise in
  -- `noiseOK` differs, and there the two answers are `flood` shifted by `rawDecrypt` and by
  -- `value m`, which differ by the noise.
  let : MeasurableSpace V := ⊤
  have h := measureETVDist_simulateQ_run'_le_queryBoundP_mul_add_prEvent_bad
    (gameImpl encAlg hom pk b (noiseBad hom noiseOK sk) (realAnswer hom flood sk))
    (gameImpl encAlg hom pk b (noiseBad hom noiseOK sk) (mixedAnswer hom flood noiseOK sk))
    (fun _ => False) (fun t => isDecryption M C G V t = true)
    (ε := δ) ?_ ?_ (fun _ _ h => h.elim)
    (adversary pk) hq ([], false)
  · rwa [prEvent_eq_zero_of_forall_not _ _ fun _ h => h, add_zero] at h
  · intro t ht s _
    let : MeasurableSpace ((spec M C G V).Range t × State M C) := ⊤
    rcases t with n | (mm | g) | i
    · exact absurd ht (by simp [isDecryption])
    · exact absurd ht (by simp [isDecryption])
    · exact absurd ht (by simp [isDecryption])
    rw [gameImpl_run_dec, gameImpl_run_dec]
    rcases s.1[i]? with _ | ⟨c, m₀, m₁⟩
    · simp
    by_cases hm : m₀ = m₁
    swap
    · simp [hm]
    simp only [hm, ite_true]
    by_cases hb : noiseBad hom noiseOK sk c m₁ = true
    · simp [mixedAnswer, hb]
    simp only [mixedAnswer, hb, Bool.false_eq_true, ite_false]
    refine (measureETVDist_map_le _ _ _ measurable_from_top).trans ?_
    have hok : noiseOK (hom.rawDecrypt sk c - hom.value m₁) := by
      simpa [noiseBad] using hb
    have hreal : realAnswer hom flood sk c m₁ =
        (hom.value m₁ + ·) <$> ((hom.rawDecrypt sk c - hom.value m₁ + ·) <$> flood) := by
      simp only [realAnswer, Functor.map_map]
      congr 1
      funext x
      abel
    rw [hreal, simAnswer]
    exact (measureETVDist_map_le _ _ _ measurable_from_top).trans (hFlood _ hok)
  · intro t ht s _
    exact gameImpl_run_of_not_isDecryption encAlg hom pk b _ _ _ t ht s

omit [AddCommGroup V] in
/-- From a flagged state, every handler keeps the flag raised. -/
theorem flag_of_mem_support_gameImpl (encAlg : AsymmEncAlg ProbComp M PK SK C)
    (hom : HomEval M PK SK C G V) (pk : PK) (b : Bool) (bad : C → M → Bool)
    (answer : C → M → ProbComp V) (t : (spec M C G V).Domain) (s : State M C)
    (hs : s.2 = true) (z) (hz : z ∈ support (((gameImpl encAlg hom pk b bad answer) t).run s)) :
    z.2.2 = true := by
  rcases t with n | (mm | g) | i
  · rw [gameImpl_run_unif] at hz
    obtain ⟨x, -, rfl⟩ := (by simpa only [support_map] using hz : z ∈ _ '' _)
    exact hs
  · rw [gameImpl_run_enc] at hz
    obtain ⟨x, -, rfl⟩ := (by simpa only [support_map] using hz : z ∈ _ '' _)
    exact hs
  · rw [gameImpl_run_eval] at hz
    obtain ⟨x, -, rfl⟩ := (by simpa only [support_map] using hz : z ∈ _ '' _)
    exact hs
  · rw [gameImpl_run_dec] at hz
    rcases h : s.1[i]? with _ | ⟨c, m₀, m₁⟩ <;> rw [h] at hz
    · simp only [support_pure, Set.mem_singleton_iff] at hz
      subst hz
      exact hs
    by_cases hm : m₀ = m₁
    · simp only [hm, ite_true] at hz
      obtain ⟨x, -, rfl⟩ := (by simpa only [support_map] using hz : z ∈ _ '' _)
      simp [hs]
    · simp only [hm, ite_false, support_pure, Set.mem_singleton_iff] at hz
      subst hz
      exact hs

/-- **Second hop.** The game with `mixedAnswer` and the game with simulated decryptions agree
until the flag is raised: their outputs are within the probability of a raised flag, which is the
same in both. -/
theorem measureETVDist_run_mixed_sim (encAlg : AsymmEncAlg ProbComp M PK SK C)
    (hom : HomEval M PK SK C G V) (flood : ProbComp V) (noiseOK : V → Prop)
    [DecidablePred noiseOK] (adversary : Adversary M PK C G V) (pk : PK) (sk : SK) (b : Bool) :
    measureETVDist
        (Prod.fst <$> run encAlg hom noiseOK adversary pk sk b (mixedAnswer hom flood noiseOK sk))
        (Prod.fst <$> run encAlg hom noiseOK adversary pk sk b (simAnswer hom flood)) ≤
      Pr{let z ← (run encAlg hom noiseOK adversary pk sk b
        (simAnswer hom flood))}[z.2.2 = true] := by
  -- The handlers differ only on a decryption query of a ciphertext whose noise is not in
  -- `noiseOK`, and that query raises the flag in both.
  have hagree : ∀ t (s : State M C), ¬s.2 = true →
      ∀ q : (spec M C G V).Range t × State M C → Prop,
      Pr{let z ← ((gameImpl encAlg hom pk b (noiseBad hom noiseOK sk)
          (mixedAnswer hom flood noiseOK sk)) t).run s}[q z ∧ ¬z.2.2 = true] =
        Pr{let z ← ((gameImpl encAlg hom pk b (noiseBad hom noiseOK sk)
          (simAnswer hom flood)) t).run s}[q z ∧ ¬z.2.2 = true] := by
    intro t s _ q
    by_cases ht : isDecryption M C G V t = true
    swap
    · rw [gameImpl_run_of_not_isDecryption encAlg hom pk b _ _ (simAnswer hom flood) t ht s]
    rcases t with n | (mm | g) | i
    · exact absurd ht (by simp [isDecryption])
    · exact absurd ht (by simp [isDecryption])
    · exact absurd ht (by simp [isDecryption])
    rw [gameImpl_run_dec, gameImpl_run_dec]
    rcases s.1[i]? with _ | ⟨c, m₀, m₁⟩
    · rfl
    by_cases hm : m₀ = m₁
    swap
    · simp only [hm, ite_false]
    simp only [hm, ite_true]
    by_cases hb : noiseBad hom noiseOK sk c m₁ = true
    · rw [prEvent_map, prEvent_map, prEvent_eq_zero_of_forall_not _ _ (by simp [hb]),
        prEvent_eq_zero_of_forall_not _ _ (by simp [hb])]
    · simp only [mixedAnswer, hb, Bool.false_eq_true, ite_false]
  have hmono : ∀ (answer : C → M → ProbComp V) t (s : State M C), s.2 = true →
      ∀ z ∈ support (((gameImpl encAlg hom pk b (noiseBad hom noiseOK sk) answer) t).run s),
        z.2.2 = true :=
    fun answer t s hs z hz => flag_of_mem_support_gameImpl encAlg hom pk b _ answer t s hs z hz
  have h := measureETVDist_simulateQ_run'_le_prEvent_bad _ _ (fun s : State M C => s.2 = true)
    hagree (hmono _) (hmono _) (adversary pk) ([], false)
  rw [prEvent_simulateQ_run_bad_eq _ _ (fun s : State M C => s.2 = true) hagree (hmono _)
    (hmono _) (adversary pk) ([], false)] at h
  simpa only [run, StateT.run'_eq] using h

/-- At each bit, the IND-CPA^D experiment and the experiment with simulated decryptions are within
`qD · δ` plus the probability of a decryption query outside `noiseOK`. -/
theorem boolDist_experiment_sim_le (encAlg : AsymmEncAlg ProbComp M PK SK C)
    (hom : HomEval M PK SK C G V) (flood : ProbComp V) (noiseOK : V → Prop)
    [DecidablePred noiseOK] {δ : ℝ≥0∞}
    (hFlood : ∀ e, noiseOK e →
      letI : MeasurableSpace V := ⊤
      measureETVDist ((e + ·) <$> flood) flood ≤ δ)
    (adversary : Adversary M PK C G V) {qD : ℕ}
    (hq : ∀ pk, (adversary pk).IsQueryBoundP (fun t => isDecryption M C G V t = true) qD)
    (b : Bool) :
    𝒟[IND_CPAD_Experiment encAlg hom flood adversary b].boolDist
        𝒟[encAlg.IND_CPA_LR_Experiment (reduction encAlg hom flood adversary) b] ≤
      qD * δ + noiseFailure encAlg hom flood noiseOK adversary b := by
  -- Key by key, the two hops; then integrate over the keys.
  let : MeasurableSpace (PK × SK) := ⊤
  rw [IND_CPA_LR_Experiment_reduction encAlg hom flood noiseOK]
  have hexp : IND_CPAD_Experiment encAlg hom flood adversary b =
      encAlg.keygen >>= fun ks => Prod.fst <$>
        run encAlg hom noiseOK adversary ks.1 ks.2 b (realAnswer hom flood ks.2) := by
    unfold IND_CPAD_Experiment
    refine bind_congr fun ks => ?_
    have h := congrArg (Prod.fst <$> ·) (map_run_gameImpl_flag encAlg hom ks.1 b
      (noiseBad hom (fun _ => True) ks.2) (noiseBad hom noiseOK ks.2)
      (realAnswer hom flood ks.2) (adversary ks.1) [] false false)
    simp only [Functor.map_map] at h
    simpa only [run, bind_pure_comp] using h
  rw [hexp, MeasureTheory.Measure.boolDist]
  simp only [bind_pure_comp]
  refine (measure_absDiff_apply_le_measureETVDist _ _ (MeasurableSet.singleton true)).trans ?_
  refine (measureETVDist_bind_bind_le_lintegral _ _ _ measurable_from_top measurable_from_top
    (fun ks : PK × SK => qD * δ + Pr{let z ← (run encAlg hom noiseOK adversary ks.1 ks.2 b
      (simAnswer hom flood))}[z.2.2 = true])
    (Filter.Eventually.of_forall fun ks => ?_)).trans_eq ?_
  · exact (measureETVDist_triangle _ _ _).trans (add_le_add
      (measureETVDist_run_real_mixed encAlg hom flood noiseOK hFlood adversary ks.1 ks.2 b
        (hq ks.1))
      (measureETVDist_run_mixed_sim encAlg hom flood noiseOK adversary ks.1 ks.2 b))
  · rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one, noiseFailure,
      prEvent_bind_eq_lintegral_of_discrete]

/-- **IND-CPA^D from IND-CPA.** Against an adversary making at most `qD` decryption queries, the
IND-CPA^D advantage with decryptions flooded by `flood` is at most the IND-CPA advantage of the
named reduction `reduction …`, plus `2 · qD · δ`, plus the probabilities `noiseFailure … b`
that a decryption query concerns a ciphertext whose noise falls outside `noiseOK`, if shifting
`flood` by a noise in `noiseOK` moves it by at most `δ` in total variation. -/
theorem IND_CPAD_Advantage_le (encAlg : AsymmEncAlg ProbComp M PK SK C)
    (hom : HomEval M PK SK C G V) (flood : ProbComp V) (noiseOK : V → Prop)
    [DecidablePred noiseOK] {δ : ℝ≥0∞}
    (hFlood : ∀ e, noiseOK e →
      letI : MeasurableSpace V := ⊤
      measureETVDist ((e + ·) <$> flood) flood ≤ δ)
    (adversary : Adversary M PK C G V) {qD : ℕ}
    (hq : ∀ pk, (adversary pk).IsQueryBoundP (fun t => isDecryption M C G V t = true) qD) :
    IND_CPAD_Advantage encAlg hom flood adversary ≤
      encAlg.IND_CPA_Advantage (reduction encAlg hom flood adversary) + 2 * (qD * δ) +
        noiseFailure encAlg hom flood noiseOK adversary true +
        noiseFailure encAlg hom flood noiseOK adversary false := by
  -- Triangle through the reduction's experiments at both bits.
  set R := fun b => 𝒟[encAlg.IND_CPA_LR_Experiment (reduction encAlg hom flood adversary) b]
  set X := fun b => 𝒟[IND_CPAD_Experiment encAlg hom flood adversary b]
  have h := boolDist_experiment_sim_le encAlg hom flood noiseOK hFlood adversary hq
  have h₁ := MeasureTheory.Measure.boolDist_triangle (X true) (R true) (X false)
  have h₂ := MeasureTheory.Measure.boolDist_triangle (R true) (R false) (X false)
  rw [MeasureTheory.Measure.boolDist_comm (R false)] at h₂
  rw [IND_CPAD_Advantage, AsymmEncAlg.IND_CPA_Advantage_eq_boolDist_LR]
  calc (X true).boolDist (X false)
      ≤ (X true).boolDist (R true) +
          ((R true).boolDist (R false) + (X false).boolDist (R false)) :=
        h₁.trans (add_le_add le_rfl h₂)
    _ ≤ (qD * δ + noiseFailure encAlg hom flood noiseOK adversary true) +
          ((R true).boolDist (R false) + (qD * δ + noiseFailure encAlg hom flood noiseOK adversary
            false)) := add_le_add (h true) (add_le_add le_rfl (h false))
    _ = _ := by ring

/-! ## The first hop in Rényi divergence -/

/-- **First hop, in order-two Rényi divergence.** Against an adversary making at most `qD`
decryption queries, the game with flooded decryptions and the game with `mixedAnswer` are within
`√(K^qD - 1) / 2` in total variation, if shifting `flood` by a noise in `noiseOK` keeps it within
`K` of itself in order-two Rényi divergence (`Assay.RenyiTwo.renyiTwo`). -/
theorem measureETVDist_run_real_mixed_of_renyiTwo (encAlg : AsymmEncAlg ProbComp M PK SK C)
    (hom : HomEval M PK SK C G V) (flood : ProbComp V) (noiseOK : V → Prop)
    [DecidablePred noiseOK] {K : ℝ≥0∞} (hK : 1 ≤ K)
    (hFlood : ∀ e, noiseOK e → RenyiTwo.renyiTwo ((e + ·) <$> flood) flood ≤ K)
    (adversary : Adversary M PK C G V) (pk : PK) (sk : SK) (b : Bool) {qD : ℕ}
    (hq : (adversary pk).IsQueryBoundP (fun t => isDecryption M C G V t = true) qD) :
    measureETVDist (Prod.fst <$> run encAlg hom noiseOK adversary pk sk b (realAnswer hom flood sk))
      (Prod.fst <$> run encAlg hom noiseOK adversary pk sk b (mixedAnswer hom flood noiseOK sk)) ≤
      (K ^ qD - 1) ^ (1 / 2 : ℝ) / 2 := by
  -- Divergences multiply over the run: only a decryption query of a ciphertext with noise in
  -- `noiseOK` differs, and there the answers are `flood` shifted by the noise and unshifted,
  -- both moved by `value m`.
  let : MeasurableSpace Bool := ⊤
  have hrun := RenyiTwo.renyiTwo_simulateQ_run_le_pow
    (gameImpl encAlg hom pk b (noiseBad hom noiseOK sk) (realAnswer hom flood sk))
    (gameImpl encAlg hom pk b (noiseBad hom noiseOK sk) (mixedAnswer hom flood noiseOK sk))
    (fun t => isDecryption M C G V t = true) hK ?_ ?_ (adversary pk) hq ([], false)
  · refine (RenyiTwo.measureETVDist_le_renyiTwo _ _).trans ?_
    have h := (RenyiTwo.renyiTwo_map_le _ _ Prod.fst).trans hrun
    gcongr
    exact h
  · intro t ht s
    rcases t with n | (mm | g) | i
    · exact absurd ht (by simp [isDecryption])
    · exact absurd ht (by simp [isDecryption])
    · exact absurd ht (by simp [isDecryption])
    rw [gameImpl_run_dec, gameImpl_run_dec]
    rcases s.1[i]? with _ | ⟨c, m₀, m₁⟩
    · simpa using hK
    by_cases hm : m₀ = m₁
    swap
    · simpa [hm] using hK
    simp only [hm, ite_true]
    by_cases hb : noiseBad hom noiseOK sk c m₁ = true
    · simpa [mixedAnswer, hb] using hK
    simp only [mixedAnswer, hb, Bool.false_eq_true, ite_false]
    refine (RenyiTwo.renyiTwo_map_le _ _ _).trans ?_
    have hok : noiseOK (hom.rawDecrypt sk c - hom.value m₁) := by
      simpa [noiseBad] using hb
    have hreal : realAnswer hom flood sk c m₁ =
        (hom.value m₁ + ·) <$> ((hom.rawDecrypt sk c - hom.value m₁ + ·) <$> flood) := by
      simp only [realAnswer, Functor.map_map]
      congr 1
      funext x
      abel
    rw [hreal, simAnswer]
    exact (RenyiTwo.renyiTwo_map_le _ _ _).trans (hFlood _ hok)
  · intro t ht s
    exact gameImpl_run_of_not_isDecryption encAlg hom pk b _ _ _ t ht s

/-- At each bit, the IND-CPA^D experiment and the experiment with simulated decryptions are within
`√(K^qD - 1) / 2` plus the probability of a decryption query outside `noiseOK`, under the
divergence hypothesis of `measureETVDist_run_real_mixed_of_renyiTwo`. -/
theorem boolDist_experiment_sim_le_of_renyiTwo (encAlg : AsymmEncAlg ProbComp M PK SK C)
    (hom : HomEval M PK SK C G V) (flood : ProbComp V) (noiseOK : V → Prop)
    [DecidablePred noiseOK] {K : ℝ≥0∞} (hK : 1 ≤ K)
    (hFlood : ∀ e, noiseOK e → RenyiTwo.renyiTwo ((e + ·) <$> flood) flood ≤ K)
    (adversary : Adversary M PK C G V) {qD : ℕ}
    (hq : ∀ pk, (adversary pk).IsQueryBoundP (fun t => isDecryption M C G V t = true) qD)
    (b : Bool) :
    𝒟[IND_CPAD_Experiment encAlg hom flood adversary b].boolDist
        𝒟[encAlg.IND_CPA_LR_Experiment (reduction encAlg hom flood adversary) b] ≤
      (K ^ qD - 1) ^ (1 / 2 : ℝ) / 2 + noiseFailure encAlg hom flood noiseOK adversary b := by
  -- As `boolDist_experiment_sim_le`, with the first hop in divergence.
  let : MeasurableSpace (PK × SK) := ⊤
  rw [IND_CPA_LR_Experiment_reduction encAlg hom flood noiseOK]
  have hexp : IND_CPAD_Experiment encAlg hom flood adversary b =
      encAlg.keygen >>= fun ks => Prod.fst <$>
        run encAlg hom noiseOK adversary ks.1 ks.2 b (realAnswer hom flood ks.2) := by
    unfold IND_CPAD_Experiment
    refine bind_congr fun ks => ?_
    have h := congrArg (Prod.fst <$> ·) (map_run_gameImpl_flag encAlg hom ks.1 b
      (noiseBad hom (fun _ => True) ks.2) (noiseBad hom noiseOK ks.2)
      (realAnswer hom flood ks.2) (adversary ks.1) [] false false)
    simp only [Functor.map_map] at h
    simpa only [run, bind_pure_comp] using h
  rw [hexp, MeasureTheory.Measure.boolDist]
  simp only [bind_pure_comp]
  refine (measure_absDiff_apply_le_measureETVDist _ _ (MeasurableSet.singleton true)).trans ?_
  refine (measureETVDist_bind_bind_le_lintegral _ _ _ measurable_from_top measurable_from_top
    (fun ks : PK × SK => (K ^ qD - 1) ^ (1 / 2 : ℝ) / 2 +
      Pr{let z ← (run encAlg hom noiseOK adversary ks.1 ks.2 b
        (simAnswer hom flood))}[z.2.2 = true])
    (Filter.Eventually.of_forall fun ks => ?_)).trans_eq ?_
  · exact (measureETVDist_triangle _ _ _).trans (add_le_add
      (measureETVDist_run_real_mixed_of_renyiTwo encAlg hom flood noiseOK hK hFlood adversary
        ks.1 ks.2 b (hq ks.1))
      (measureETVDist_run_mixed_sim encAlg hom flood noiseOK adversary ks.1 ks.2 b))
  · rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one, noiseFailure,
      prEvent_bind_eq_lintegral_of_discrete]

/-- **IND-CPA^D from IND-CPA, in Rényi divergence.** Against an adversary making at most `qD`
decryption queries, the IND-CPA^D advantage with decryptions flooded by `flood` is at most the
IND-CPA advantage of the named reduction `reduction …`, plus `√(K^qD - 1)`, plus the
probabilities `noiseFailure … b`, if shifting `flood` by a noise in `noiseOK` keeps it within `K`
of itself in order-two Rényi divergence. The queries enter under a square root, where the
total-variation bound `IND_CPAD_Advantage_le` charges `2 qD δ`. -/
theorem IND_CPAD_Advantage_le_of_renyiTwo (encAlg : AsymmEncAlg ProbComp M PK SK C)
    (hom : HomEval M PK SK C G V) (flood : ProbComp V) (noiseOK : V → Prop)
    [DecidablePred noiseOK] {K : ℝ≥0∞} (hK : 1 ≤ K)
    (hFlood : ∀ e, noiseOK e → RenyiTwo.renyiTwo ((e + ·) <$> flood) flood ≤ K)
    (adversary : Adversary M PK C G V) {qD : ℕ}
    (hq : ∀ pk, (adversary pk).IsQueryBoundP (fun t => isDecryption M C G V t = true) qD) :
    IND_CPAD_Advantage encAlg hom flood adversary ≤
      encAlg.IND_CPA_Advantage (reduction encAlg hom flood adversary) +
        (K ^ qD - 1) ^ (1 / 2 : ℝ) +
        noiseFailure encAlg hom flood noiseOK adversary true +
        noiseFailure encAlg hom flood noiseOK adversary false := by
  -- Triangle through the reduction's experiments at both bits.
  set R := fun b => 𝒟[encAlg.IND_CPA_LR_Experiment (reduction encAlg hom flood adversary) b]
  set X := fun b => 𝒟[IND_CPAD_Experiment encAlg hom flood adversary b]
  set D := (K ^ qD - 1) ^ (1 / 2 : ℝ)
  have h := boolDist_experiment_sim_le_of_renyiTwo encAlg hom flood noiseOK hK hFlood adversary hq
  have h₁ := MeasureTheory.Measure.boolDist_triangle (X true) (R true) (X false)
  have h₂ := MeasureTheory.Measure.boolDist_triangle (R true) (R false) (X false)
  rw [MeasureTheory.Measure.boolDist_comm (R false)] at h₂
  rw [IND_CPAD_Advantage, AsymmEncAlg.IND_CPA_Advantage_eq_boolDist_LR]
  calc (X true).boolDist (X false)
      ≤ (X true).boolDist (R true) +
          ((R true).boolDist (R false) + (X false).boolDist (R false)) :=
        h₁.trans (add_le_add le_rfl h₂)
    _ ≤ (D / 2 + noiseFailure encAlg hom flood noiseOK adversary true) +
          ((R true).boolDist (R false) + (D / 2 + noiseFailure encAlg hom flood noiseOK adversary
            false)) := add_le_add (h true) (add_le_add le_rfl (h false))
    _ = (R true).boolDist (R false) + (D / 2 + D / 2) +
          noiseFailure encAlg hom flood noiseOK adversary true +
          noiseFailure encAlg hom flood noiseOK adversary false := by ring
    _ = _ := by rw [ENNReal.add_halves]

end Assay.ApproxDec
