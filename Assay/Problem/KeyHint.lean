/-
  Assay - machine-checked cryptographic reference specifications
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/hatter6822/Orbcrypt/blob/main/LICENSE
-/
module

public import Assay.Problem.NoisyEncryption

/-!
# CPA security with a key-dependent hint

FHE schemes publish evaluation keys that are encryptions of the secret key itself: in FHEW and
TFHE, the bootstrapping key encrypts the LWE secret and the key-switching key encrypts the ring
secret under it. CPA security of the encryption alone says nothing about an adversary that also
sees such a key. This file states CPA security with a *hint* drawn from the key, and reduces it to
CPA security of the scheme plus one named assumption about the hint.

*The hinted game* (`hintedExperiment`, `hintedAdvantage`): sample the key `k`, then the hint
`h ← hint k`; the adversary receives `h` and plays the left-or-right CPA game under `k`.

*The swap assumption* (`swapExperiment`, `swapAdvantage`): in the hinted game at a fixed bit, the
real hint `hint k` is replaced by the hint of an independent key, `hint k'` for a fresh
`k' ← keygen`. For evaluation keys this is the usual *circular security* assumption: publishing
the key's encryption of itself does not help an adversary that also has an encryption oracle.
Nothing here assumes it; it is the hypothesis the bound is stated in.

*The bound* (`hintedAdvantage_le`): the hinted advantage is at most the swap advantages at both bits
plus the CPA advantage of the named adversary `fakeHintAdversary`, which draws an independent key
and its hint itself. For LWE encryption the last term is bounded by the sample-oracle problem
(`lweScheme_hintedAdvantage_le`).
-/

@[expose] public section

open OracleSpec OracleComp ENNReal

namespace Assay.KeyHint

variable {M K C H : Type} {Λ : Type} [DecidableEq Λ]

/-- A CPA adversary that first receives a hint. -/
abbrev Adversary (encAlg : SymmEncAlg ProbComp M K C) (H : Type) :=
  H → encAlg.IND_CPA_Adversary

/-- The left-or-right CPA game at bit `b` with the hint `h` given to the adversary, under the key
`k`. -/
def gameWith (encAlg : SymmEncAlg ProbComp M K C) (leak : M → Λ)
    (adversary : Adversary encAlg H) (b : Bool) (k : K) (h : H) : ProbComp Bool :=
  simulateQ (QueryImpl.id' unifSpec + LeftOrRight.oracle (encAlg.encrypt k) leak b) (adversary h)

/-- The hinted CPA experiment at bit `b`: a key, its hint, then the CPA game with the hint. -/
def hintedExperiment (encAlg : SymmEncAlg ProbComp M K C) (hint : K → ProbComp H)
    (leak : M → Λ) (adversary : Adversary encAlg H) (b : Bool) : ProbComp Bool := do
  let k ← encAlg.keygen
  let h ← hint k
  gameWith encAlg leak adversary b k h

/-- The hinted CPA advantage: the distance between the experiments at the two bits. -/
noncomputable def hintedAdvantage (encAlg : SymmEncAlg ProbComp M K C) (hint : K → ProbComp H)
    (leak : M → Λ) (adversary : Adversary encAlg H) : ℝ≥0∞ :=
  𝒟[hintedExperiment encAlg hint leak adversary true].boolDist
    𝒟[hintedExperiment encAlg hint leak adversary false]

/-- The swap experiment at bit `b`: the hinted experiment with the real hint (`real = true`) or the
hint of an independent fresh key (`real = false`). -/
def swapExperiment (encAlg : SymmEncAlg ProbComp M K C) (hint : K → ProbComp H)
    (leak : M → Λ) (adversary : Adversary encAlg H) (b real : Bool) : ProbComp Bool := do
  let k ← encAlg.keygen
  let h ← if real then hint k else (encAlg.keygen >>= hint)
  gameWith encAlg leak adversary b k h

/-- The swap advantage at bit `b`: how well the adversary tells the real hint from the hint of an
independent key, while playing the CPA game at `b`. Circular security of the hint is the
assumption that it is small. -/
noncomputable def swapAdvantage (encAlg : SymmEncAlg ProbComp M K C) (hint : K → ProbComp H)
    (leak : M → Λ) (adversary : Adversary encAlg H) (b : Bool) : ℝ≥0∞ :=
  𝒟[swapExperiment encAlg hint leak adversary b true].boolDist
    𝒟[swapExperiment encAlg hint leak adversary b false]

/-- The CPA adversary that draws an independent key and its hint itself, then runs the hinted
adversary on that hint. -/
def fakeHintAdversary (encAlg : SymmEncAlg ProbComp M K C) (hint : K → ProbComp H)
    (adversary : Adversary encAlg H) : encAlg.IND_CPA_Adversary := do
  let h ← (liftM (encAlg.keygen >>= hint) : OracleComp (unifSpec + LeftOrRight.spec M C) H)
  adversary h

/-- With the real hint, the swap experiment is the hinted experiment. -/
theorem swapExperiment_true (encAlg : SymmEncAlg ProbComp M K C) (hint : K → ProbComp H)
    (leak : M → Λ) (adversary : Adversary encAlg H) (b : Bool) :
    swapExperiment encAlg hint leak adversary b true =
      hintedExperiment encAlg hint leak adversary b := by
  simp [swapExperiment, hintedExperiment]

/-- With the hint of an independent key, the swap experiment is the CPA experiment of
`fakeHintAdversary`. -/
theorem swapExperiment_false (encAlg : SymmEncAlg ProbComp M K C) (hint : K → ProbComp H)
    (leak : M → Λ) (adversary : Adversary encAlg H) (b : Bool) :
    swapExperiment encAlg hint leak adversary b false =
      encAlg.IND_CPA_Experiment leak (fakeHintAdversary encAlg hint adversary) b := by
  -- The lifted draw passes through the ambient handler unchanged.
  simp [swapExperiment, SymmEncAlg.IND_CPA_Experiment, fakeHintAdversary, gameWith,
    QueryImpl.simulateQ_add_liftM_left]

/-- **CPA security with a hint**: the hinted advantage is at most the swap advantages at both bits
plus the CPA advantage of `fakeHintAdversary`. -/
theorem hintedAdvantage_le (encAlg : SymmEncAlg ProbComp M K C) (hint : K → ProbComp H)
    (leak : M → Λ) (adversary : Adversary encAlg H) :
    hintedAdvantage encAlg hint leak adversary ≤
      swapAdvantage encAlg hint leak adversary true +
        encAlg.IND_CPA_Advantage ProbCompRuntime.probComp leak
          (fakeHintAdversary encAlg hint adversary) +
        swapAdvantage encAlg hint leak adversary false := by
  -- Triangle: real hint at `true`, fake hint at `true`, fake hint at `false`, real at `false`.
  rw [SymmEncAlg.IND_CPA_Advantage_eq_boolDist, ← swapExperiment_false, ← swapExperiment_false]
  unfold hintedAdvantage swapAdvantage
  rw [← swapExperiment_true, ← swapExperiment_true]
  set R := fun b => 𝒟[swapExperiment encAlg hint leak adversary b true]
  set F := fun b => 𝒟[swapExperiment encAlg hint leak adversary b false]
  have h₁ := MeasureTheory.Measure.boolDist_triangle (R true) (F true) (R false)
  have h₂ := MeasureTheory.Measure.boolDist_triangle (F true) (F false) (R false)
  rw [MeasureTheory.Measure.boolDist_comm (F false) (R false)] at h₂
  exact h₁.trans (by rw [add_assoc]; exact add_le_add le_rfl h₂)

section Lwe

variable (n q : ℕ) [NeZero q]

/-- **CPA security of LWE encryption with a hint**: the swap advantages at both bits plus the
sample-oracle advantages of the two named distinguishers built from `fakeHintAdversary`. -/
theorem lweScheme_hintedAdvantage_le (p : ℕ) (secretSamp : ProbComp (Fin n → ZMod q))
    (errSamp : ProbComp (ZMod q)) (hint : (Fin n → ZMod q) → ProbComp H) (leak : Fin p → Λ)
    (adversary : Adversary (NoisyEnc.lweScheme n q p secretSamp errSamp) H) :
    hintedAdvantage (NoisyEnc.lweScheme n q p secretSamp errSamp) hint leak adversary ≤
      swapAdvantage (NoisyEnc.lweScheme n q p secretSamp errSamp) hint leak adversary true +
        (NoisyEnc.sampleAdvantage (NoisyEnc.lweProblem n q secretSamp errSamp)
            (NoisyEnc.reduction (NoisyEnc.lweProblem n q secretSamp errSamp) _ _ leak
              (fakeHintAdversary _ hint adversary) true) +
          NoisyEnc.sampleAdvantage (NoisyEnc.lweProblem n q secretSamp errSamp)
            (NoisyEnc.reduction (NoisyEnc.lweProblem n q secretSamp errSamp) _ _ leak
              (fakeHintAdversary _ hint adversary) false)) +
        swapAdvantage (NoisyEnc.lweScheme n q p secretSamp errSamp) hint leak adversary false :=
  (hintedAdvantage_le _ hint leak adversary).trans <| add_le_add (add_le_add le_rfl
    (NoisyEnc.lweScheme_IND_CPA_Advantage_le n q p secretSamp errSamp leak
      (fakeHintAdversary _ hint adversary))) le_rfl

end Lwe

end Assay.KeyHint
