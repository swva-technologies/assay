/-
  Assay - machine-checked cryptographic reference specifications
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/hatter6822/Orbcrypt/blob/main/LICENSE
-/
module

public import Assay.Lattice.Lwe
public import VCVio.CryptoFoundations.HardnessAssumptions.NoisyLearning
public import VCVio.CryptoFoundations.SymmEncAlg
public import VCVio.CryptoFoundations.SymmEncAlg.INDCPA

/-!
# Noisy-learning encryption and its CPA security

Secret-key LWE encryption, as FHEW and TFHE encrypt their inputs: a ciphertext of `μ` is a fresh
noisy sample `(a, f(s, a) + e)` with `μ` added to its second part. This file states it for any
VCVio `NoisyLearning.Problem` and proves it CPA-secure for multiple encryptions
(`SymmEncAlg.IND_CPA_Advantage`, left-or-right queries) from the problem with a sample oracle.

*The sample-oracle problem* (`sampleAdvantage`): a distinguisher with an oracle that returns, on
each query, either a fresh real sample `(a, f(s, a) + e)` under one secret `s` drawn at the start,
or a fresh reference sample `(a, u)`. This is the many-sample form of the decision problem; with
one query it is VCVio's game (`sampleAdvantage_oneSample`).

*The scheme* (`scheme`): key generation samples the secret; encryption adds the encoded message to
a fresh real sample; decryption decodes `c₂ - f(s, c₁)`.

*CPA security* (`IND_CPA_Advantage_le`): the CPA advantage is at most the sample-oracle advantages
of the two named distinguishers `reduction … true` and `reduction … false`, which answer each
left-or-right query with a sample plus the selected message. With real samples this is the CPA
experiment itself (`sampleRealExperiment_reduction`); with reference samples whose second part is
translation-invariant, a ciphertext no longer depends on the message (`evalDist_ideal_eq`). No
query bound is needed.

*LWE* (`lweProblem`, `lweScheme`): uniform `a ∈ (ZMod q)^n`, `f(s, a) = ⟨a, s⟩`, secrets and errors
from any samplers (ternary or Gaussian secrets, as OpenFHE uses), messages modulo `p` encoded with
the pitch `⌊q/p⌋` and decrypted by rounding. An encryption is `LweCiphertext.encrypt`
(`lweScheme_encrypt`); it decrypts correctly when the error sampler stays below the threshold of
`decode_encode_add` (`lweScheme_complete`), and it is CPA-secure from LWE with a sample oracle
(`lweScheme_IND_CPA_Advantage_le`).

No problem is assumed hard here.
-/

@[expose] public section

open OracleSpec OracleComp ENNReal

namespace Assay.NoisyEnc

variable {Sample Secret Output : Type}

/-- The interface of a sample oracle: each query returns one sample. -/
abbrev sampleSpec (Sample Output : Type) : OracleSpec Unit := Unit →ₒ Sample × Output

/-- A fresh real sample `(a, f(s, a) + e)` under the secret `s`. -/
def realSample [Add Output] (problem : NoisyLearning.Problem Sample Secret Output) (s : Secret) :
    ProbComp (Sample × Output) := do
  let a ← problem.sampleChallenge
  let e ← problem.sampleError
  return (a, problem.noiseless s a + e)

/-- The handler of the real world: ambient uniform queries pass through; each sample query is a
fresh real sample under `s`. -/
def realImpl [Add Output] (problem : NoisyLearning.Problem Sample Secret Output) (s : Secret) :
    QueryImpl (unifSpec + sampleSpec Sample Output) ProbComp :=
  unifSpec.passthrough +
    (⟨fun _ => realSample problem s⟩ : QueryImpl (sampleSpec Sample Output) ProbComp)

/-- The handler of the ideal world: each sample query is a fresh reference sample. -/
def idealImpl (problem : NoisyLearning.Problem Sample Secret Output) :
    QueryImpl (unifSpec + sampleSpec Sample Output) ProbComp :=
  unifSpec.passthrough +
    (⟨fun _ => NoisyLearning.uniformDistr problem⟩ : QueryImpl (sampleSpec Sample Output) ProbComp)

/-- A distinguisher with a sample oracle (and uniform randomness). -/
abbrev SampleAdversary (Sample Output : Type) :=
  OracleComp (unifSpec + sampleSpec Sample Output) Bool

/-- The real world: draw the secret, then answer every sample query with a fresh real sample. -/
def sampleRealExperiment [Add Output] (problem : NoisyLearning.Problem Sample Secret Output)
    (adv : SampleAdversary Sample Output) : ProbComp Bool := do
  let s ← problem.sampleSecret
  simulateQ (realImpl problem s) adv

/-- The ideal world: answer every sample query with a fresh reference sample. -/
def sampleIdealExperiment (problem : NoisyLearning.Problem Sample Secret Output)
    (adv : SampleAdversary Sample Output) : ProbComp Bool :=
  simulateQ (idealImpl problem) adv

/-- The sample-oracle advantage: the distance between the two worlds' probabilities of `true`. -/
noncomputable def sampleAdvantage [Add Output]
    (problem : NoisyLearning.Problem Sample Secret Output)
    (adv : SampleAdversary Sample Output) : ℝ≥0∞ :=
  𝒟[sampleRealExperiment problem adv].boolDist 𝒟[sampleIdealExperiment problem adv]

/-- One query to the sample oracle. -/
def sampleQuery : OracleComp (unifSpec + sampleSpec Sample Output) (Sample × Output) :=
  (unifSpec + sampleSpec Sample Output).query (Sum.inr ())

/-- The one-sample distinguisher of VCVio's decision game as a sample-oracle distinguisher: one
query, then the given distinguisher on the answer. -/
def oneSample (problem : NoisyLearning.Problem Sample Secret Output)
    (adv : NoisyLearning.Adversary problem) :
    OracleComp (unifSpec + sampleSpec Sample Output) Bool := do
  let c ← sampleQuery
  liftM (adv c)

/-- With one query, the sample-oracle problem is VCVio's decision game. -/
theorem sampleAdvantage_oneSample [Add Output]
    (problem : NoisyLearning.Problem Sample Secret Output)
    (adv : NoisyLearning.Adversary problem) :
    sampleAdvantage problem (oneSample problem adv) = NoisyLearning.advantage problem adv := by
  -- Both worlds unfold to VCVio's; the real one samples the secret first, a swap of binds.
  rw [NoisyLearning.advantage_eq_boolDist, sampleAdvantage]
  congr 1
  · simp [sampleRealExperiment, oneSample, realImpl, realSample, NoisyLearning.realExperiment,
      NoisyLearning.distr, sampleQuery, QueryImpl.simulateQ_add_liftM_left]
    exact OracleComp.evalDist_bind_bind_swap _ _ _
  · simp [sampleIdealExperiment, oneSample, idealImpl, NoisyLearning.randomExperiment,
      sampleQuery, QueryImpl.simulateQ_add_liftM_left]

variable {M : Type} [AddCommGroup Output]

/-- Noisy-learning encryption: the key is a secret, a ciphertext of `m` is a fresh real sample
with `encode m` added to its second part, and decryption decodes `c₂ - f(s, c₁)`. -/
def scheme (problem : NoisyLearning.Problem Sample Secret Output) (encode : M → Output)
    (decode : Output → Option M) : SymmEncAlg ProbComp M Secret (Sample × Output) where
  keygen := problem.sampleSecret
  encrypt s m := do
    let c ← realSample problem s
    return (c.1, c.2 + encode m)
  decrypt s c := return decode (c.2 - problem.noiseless s c.1)

variable {Λ : Type} [DecidableEq Λ]


/-- Encryption through the sample oracle: one sample, plus the encoded message. -/
def oracleEncrypt (encode : M → Output) (m : M) :
    OracleComp (unifSpec + sampleSpec Sample Output) (Sample × Output) := do
  let c ← sampleQuery
  return (c.1, c.2 + encode m)

/-- The distinguisher at hidden bit `b`: run the CPA adversary, with ambient queries passed through
and each left-or-right query at bit `b` answered by `oracleEncrypt`. -/
def reduction (problem : NoisyLearning.Problem Sample Secret Output) (encode : M → Output)
    (decode : Output → Option M) (leak : M → Λ)
    (adversary : (scheme problem encode decode).IND_CPA_Adversary) (b : Bool) :
    SampleAdversary Sample Output :=
  simulateQ (unifSpec.passthrough + LeftOrRight.oracle (oracleEncrypt encode) leak b) adversary

/-- With real samples, the distinguisher at bit `b` is the CPA experiment at `b`. -/
theorem sampleRealExperiment_reduction (problem : NoisyLearning.Problem Sample Secret Output)
    (encode : M → Output) (decode : Output → Option M) (leak : M → Λ)
    (adversary : (scheme problem encode decode).IND_CPA_Adversary) (b : Bool) :
    sampleRealExperiment problem (reduction problem encode decode leak adversary b) =
      (scheme problem encode decode).IND_CPA_Experiment leak adversary b := by
  -- Query by query, the reduction's answer under the real handler is the scheme's encryption.
  unfold sampleRealExperiment reduction SymmEncAlg.IND_CPA_Experiment
  refine bind_congr fun s => QueryImpl.simulateQ_simulateQ_eq_of_apply (fun t => ?_) adversary
  rcases t with n | ⟨m₀, m₁⟩
  · simp [realImpl, QueryImpl.simulateQ_add_liftM_left]
  · simp [realImpl, LeftOrRight.oracle_apply, oracleEncrypt, scheme, sampleQuery]


/-- Encryption with the reference sample in place of the real one. -/
def idealEncrypt (problem : NoisyLearning.Problem Sample Secret Output) (encode : M → Output)
    (m : M) : ProbComp (Sample × Output) := do
  let c ← NoisyLearning.uniformDistr problem
  return (c.1, c.2 + encode m)

/-- With reference samples, the distinguisher at bit `b` answers each query with `idealEncrypt`. -/
theorem sampleIdealExperiment_reduction (problem : NoisyLearning.Problem Sample Secret Output)
    (encode : M → Output) (decode : Output → Option M) (leak : M → Λ)
    (adversary : (scheme problem encode decode).IND_CPA_Adversary) (b : Bool) :
    sampleIdealExperiment problem (reduction problem encode decode leak adversary b) =
      simulateQ (unifSpec.passthrough + LeftOrRight.oracle (idealEncrypt problem encode) leak b)
        adversary := by
  -- Query by query, the reduction's answer under the ideal handler is `idealEncrypt`.
  unfold sampleIdealExperiment reduction
  refine QueryImpl.simulateQ_simulateQ_eq_of_apply (fun t => ?_) adversary
  rcases t with n | ⟨m₀, m₁⟩
  · simp [idealImpl, QueryImpl.simulateQ_add_liftM_left]
  · simp [idealImpl, LeftOrRight.oracle_apply, oracleEncrypt, idealEncrypt, sampleQuery]

/-- With a translation-invariant reference value, the ideal game has the same distribution at both
bits: `u + encode m` has the law of `u` whatever `m` is. -/
theorem evalDist_ideal_eq (problem : NoisyLearning.Problem Sample Secret Output)
    (encode : M → Output) (leak : M → Λ)
    (hunif : ∀ x : Output, (· + x) <$> problem.sampleUniform =ᵈ problem.sampleUniform)
    {α : Type} [MeasurableSpace α]
    (oa : OracleComp (unifSpec + LeftOrRight.spec M (Sample × Output)) α) :
    𝒟[simulateQ (unifSpec.passthrough +
        LeftOrRight.oracle (idealEncrypt problem encode) leak true) oa] =
      𝒟[simulateQ (unifSpec.passthrough +
        LeftOrRight.oracle (idealEncrypt problem encode) leak false) oa] := by
  -- Each answer has the same law at both bits, so the simulations do.
  refine OracleComp.evalDist_simulateQ_congr _ _ (fun t => ?_) oa
  have henc : ∀ m m' : M, idealEncrypt problem encode m =ᵈ idealEncrypt problem encode m' := by
    intro m m'
    unfold idealEncrypt NoisyLearning.uniformDistr
    simp only [bind_assoc, pure_bind]
    refine EvalDistEq.bind_right _ fun a => ?_
    have h₁ := ((hunif (encode m)).trans (hunif (encode m')).symm).map (Prod.mk a)
    simp only [Functor.map_map] at h₁
    simpa only [bind_pure_comp] using h₁
  rcases t with n | ⟨m₀, m₁⟩
  · exact EvalDistEq.rfl
  · by_cases h : leak m₀ = leak m₁
    · simp only [QueryImpl.passthrough_add, QueryImpl.add_apply_inr,
        LeftOrRight.oracle_apply_of_leak_eq _ _ _ h, ite_true, Bool.false_eq_true, ite_false]
      exact (henc m₁ m₀).map some
    · simp only [QueryImpl.passthrough_add, QueryImpl.add_apply_inr,
        LeftOrRight.oracle_apply_of_leak_ne _ _ _ h]
      exact EvalDistEq.rfl

/-- **CPA security** for multiple encryptions: the CPA advantage is at most the sample-oracle
advantages of the two named distinguishers `reduction … true` and `reduction … false`, when the
reference value is translation-invariant. -/
theorem IND_CPA_Advantage_le (problem : NoisyLearning.Problem Sample Secret Output)
    (encode : M → Output) (decode : Output → Option M) (leak : M → Λ)
    (hunif : ∀ x : Output, (· + x) <$> problem.sampleUniform =ᵈ problem.sampleUniform)
    (adversary : (scheme problem encode decode).IND_CPA_Adversary) :
    (scheme problem encode decode).IND_CPA_Advantage ProbCompRuntime.probComp leak adversary ≤
      sampleAdvantage problem (reduction problem encode decode leak adversary true) +
        sampleAdvantage problem (reduction problem encode decode leak adversary false) := by
  -- Triangle through the ideal game, which is the same at both bits.
  rw [SymmEncAlg.IND_CPA_Advantage_eq_boolDist]
  have hG : ∀ b, 𝒟[(scheme problem encode decode).IND_CPA_Experiment leak adversary b].boolDist
      𝒟[simulateQ (unifSpec.passthrough + LeftOrRight.oracle (idealEncrypt problem encode) leak b)
        adversary] =
        sampleAdvantage problem (reduction problem encode decode leak adversary b) := by
    intro b
    rw [sampleAdvantage, sampleRealExperiment_reduction, sampleIdealExperiment_reduction]
  have hF := evalDist_ideal_eq problem encode leak hunif adversary
  set G := fun b => 𝒟[(scheme problem encode decode).IND_CPA_Experiment leak adversary b]
  set F := fun b => 𝒟[simulateQ (unifSpec.passthrough +
    LeftOrRight.oracle (idealEncrypt problem encode) leak b) adversary]
  have h₁ := MeasureTheory.Measure.boolDist_triangle (G true) (F true) (G false)
  have h₂ : (F true).boolDist (G false) = (G false).boolDist (F false) := by
    rw [show F true = F false from hF, MeasureTheory.Measure.boolDist_comm]
  rw [h₂] at h₁
  exact h₁.trans (add_le_add (hG true).le (hG false).le)


section Lwe

variable (n q : ℕ) [NeZero q]

/-- LWE with one sample per query: uniform `a`, the noiseless value `⟨a, s⟩` (the phase's inner
product), secrets and errors from the given samplers, and a uniform reference value. -/
def lweProblem (secretSamp : ProbComp (Fin n → ZMod q)) (errSamp : ProbComp (ZMod q)) :
    NoisyLearning.Problem (Fin n → ZMod q) (Fin n → ZMod q) (ZMod q) where
  sampleChallenge := $ᵗ (Fin n → ZMod q)
  sampleSecret := secretSamp
  sampleError := errSamp
  noiseless s a := ∑ i, a i * s i
  sampleUniform := $ᵗ (ZMod q)

/-- The uniform reference value of LWE is translation-invariant. -/
theorem lweProblem_uniform (secretSamp : ProbComp (Fin n → ZMod q)) (errSamp : ProbComp (ZMod q))
    (x : ZMod q) :
    (· + x) <$> (lweProblem n q secretSamp errSamp).sampleUniform =ᵈ
      (lweProblem n q secretSamp errSamp).sampleUniform :=
  SampleableType.map_uniformSample_evalDistEq_of_bijective
    ⟨add_left_injective x, fun z => ⟨z - x, sub_add_cancel z x⟩⟩


/-- Symmetric LWE encryption of messages modulo `p`: `(a, ⟨a, s⟩ + e + m ⌊q/p⌋)` for uniform `a`,
decrypted by rounding (`Assay.Lattice.decode`). -/
def lweScheme (p : ℕ) (secretSamp : ProbComp (Fin n → ZMod q)) (errSamp : ProbComp (ZMod q)) :
    SymmEncAlg ProbComp (Fin p) (Fin n → ZMod q) (Assay.Lattice.LweCiphertext n q) :=
  scheme (lweProblem n q secretSamp errSamp) (fun m => Assay.Lattice.encode p q m)
    (fun x => if h : Assay.Lattice.decode p x < p then some ⟨_, h⟩ else none)

/-- An encryption is `LweCiphertext.encrypt` with a uniform mask and a sampled error. -/
theorem lweScheme_encrypt (p : ℕ) (secretSamp : ProbComp (Fin n → ZMod q))
    (errSamp : ProbComp (ZMod q)) (s : Fin n → ZMod q) (m : Fin p) :
    (lweScheme n q p secretSamp errSamp).encrypt s m = do
      let a ← $ᵗ (Fin n → ZMod q)
      let e ← errSamp
      return Assay.Lattice.LweCiphertext.encrypt s a (Assay.Lattice.encode p q m) e := by
  simp [lweScheme, scheme, realSample, lweProblem, Assay.Lattice.LweCiphertext.encrypt,
    add_right_comm]

/-- Correctness: if every error the sampler can return has a representative `t` below the
decoding threshold, every message decrypts to itself with probability one. -/
theorem lweScheme_complete (p : ℕ) (secretSamp : ProbComp (Fin n → ZMod q))
    (errSamp : ProbComp (ZMod q))
    (herr : ∀ e ∈ support errSamp, ∃ t : ℤ, (t : ZMod q) = e ∧
      p * (t.natAbs + 1) + (p - 1) * (q % p) ≤ p * (q / (2 * p))) :
    (lweScheme n q p secretSamp errSamp).Complete := by
  -- Every error in the support decodes back to the message, so the round trip is constant.
  let : MeasurableSpace (Fin p) := ⊤
  intro m
  have hdec : ∀ e ∈ support errSamp, ∀ s a : Fin n → ZMod q,
      (if h : Assay.Lattice.decode p (∑ i, a i * s i + e + Assay.Lattice.encode p q m -
          ∑ i, a i * s i) < p then some (⟨_, h⟩ : Fin p) else none) = some m := by
    intro e he s a
    obtain ⟨t, rfl, ht⟩ := herr e he
    have hv : Assay.Lattice.decode p (∑ i, a i * s i + (t : ZMod q) +
        Assay.Lattice.encode p q m - ∑ i, a i * s i) = m := by
      rw [show ∑ i, a i * s i + (t : ZMod q) + Assay.Lattice.encode p q m - ∑ i, a i * s i =
        ((m.val * (q / p) : ℕ) : ZMod q) + (t : ZMod q) by
          simp [Assay.Lattice.encode, Nat.mod_eq_of_lt m.isLt]; ring]
      exact Assay.Lattice.decode_encode_add m.isLt ht
    simp [hv]
  have hexp : (lweScheme n q p secretSamp errSamp).completenessExperiment m =
      (secretSamp >>= fun s => ($ᵗ (Fin n → ZMod q)) >>= fun a => errSamp >>= fun e =>
        pure (if h : Assay.Lattice.decode p (∑ i, a i * s i + e + Assay.Lattice.encode p q m -
          ∑ i, a i * s i) < p then some (⟨_, h⟩ : Fin p) else none)) := by
    simp [SymmEncAlg.completenessExperiment, lweScheme, scheme, realSample, lweProblem]
  rw [hexp]
  have hconst : 𝒟[(secretSamp >>= fun s => ($ᵗ (Fin n → ZMod q)) >>= fun a =>
      errSamp >>= fun e => pure (if h : Assay.Lattice.decode p (∑ i, a i * s i + e +
        Assay.Lattice.encode p q m - ∑ i, a i * s i) < p then some (⟨_, h⟩ : Fin p) else none))] =
      𝒟[(fun _ => some m) <$> (secretSamp >>= fun s => ($ᵗ (Fin n → ZMod q)) >>= fun a =>
        errSamp >>= fun e => pure (s, a, e))] := by
    simp only [map_bind, map_pure]
    refine OracleComp.evalDist_bind_congr_of_support _ _ _ fun s _ => ?_
    refine OracleComp.evalDist_bind_congr_of_support _ _ _ fun a _ => ?_
    refine OracleComp.evalDist_bind_congr_of_support _ _ _ fun e he => ?_
    rw [hdec e he s a]
  exact hconst.trans (OracleComp.evalDist_map_const _ _)

/-- **CPA security of LWE encryption** from LWE with a sample oracle, for any secret and error
samplers. -/
theorem lweScheme_IND_CPA_Advantage_le (p : ℕ) (secretSamp : ProbComp (Fin n → ZMod q))
    (errSamp : ProbComp (ZMod q)) {Λ : Type} [DecidableEq Λ] (leak : Fin p → Λ)
    (adversary : (lweScheme n q p secretSamp errSamp).IND_CPA_Adversary) :
    (lweScheme n q p secretSamp errSamp).IND_CPA_Advantage ProbCompRuntime.probComp leak
        adversary ≤
      sampleAdvantage (lweProblem n q secretSamp errSamp)
          (reduction (lweProblem n q secretSamp errSamp) _ _ leak adversary true) +
        sampleAdvantage (lweProblem n q secretSamp errSamp)
          (reduction (lweProblem n q secretSamp errSamp) _ _ leak adversary false) :=
  IND_CPA_Advantage_le _ _ _ leak (lweProblem_uniform n q secretSamp errSamp) adversary

end Lwe

end Assay.NoisyEnc
