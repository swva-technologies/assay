/-
  Assay - machine-checked cryptographic reference specifications
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/hatter6822/Orbcrypt/blob/main/LICENSE
-/

module
public import Assay.RandomOracle.ChosenMessage
public import VCVio.EvalDist.Monad.Bool
public import VCVio.OracleComp.SimSemantics.QueryImpl.Compose
public import VCVio.OracleComp.SimSemantics.StateT.Measure

/-!
# Challenge oracles and signers that sample

A *challenge oracle* answers each query at a public input `z` with a fresh sample of `D z`.
Telling two families `D₀` and `D₁` apart through such an oracle is a multi-query, adaptive
distinguishing game (`chalGame`, `chalAdvantage`); for `D₁ z = gen z <$> $ᵗ S` and `D₀ z = $ᵗ R`
it is the multi-instance security of a generator `gen` with public input `z` (an IV, a tweak).

A signer that, on each signing query, computes a public input `z` and a state from the cache,
draws `x ← D z` and finishes from `x` (`samplingSigner`) can be swapped for the same signer on
`D'`: the signer-swap games differ by the challenge advantage of a named reduction
(`signerReduction`), which runs the whole game and asks the challenge oracle at each signing
query.

A reduction may also answer each challenge query by a computation against another challenge
oracle (`chalRelay`), which moves an advantage between families (`chalAdvantage_eq_chalRelay`),
and a sequence of families chains its consecutive advantages (`prEvent_chalGame_le_sum`).

## Main statements

* `prEvent_chalGame_le` — the game on `D₀` is won at most the challenge advantage more often
  than on `D₁`.
* `chalAdvantage_eq_chalRelay` — a relayed adversary has the same advantage against the
  families it relays to.
* `chalGame_signerReduction` — the reduction against the oracle for `D` is the game with the
  signer sampling from `D`.
* `signerGame_le_chalAdvantage` — the game with the signer on `D₀` is won at most the
  challenge advantage of `signerReduction` more often than with the signer on `D₁`.
-/

@[expose] public section

open OracleComp OracleSpec

namespace Assay.RandomOracle

section Challenge

variable {Z R : Type}

/-- The oracles of a challenge game: uniform sampling, and the challenge oracle `Z →ₒ R`. -/
abbrev ChalSpec (Z R : Type) := unifSpec + (Z →ₒ R)

/-- The challenge oracle for `D`: each query at `z` answers a fresh sample of `D z`. -/
def chalImpl (D : Z → ProbComp R) : QueryImpl (ChalSpec Z R) ProbComp :=
  QueryImpl.id' unifSpec + (⟨fun z => D z⟩ : QueryImpl (Z →ₒ R) ProbComp)

/-- **The challenge game**: the adversary against the challenge oracle for `D`. -/
def chalGame (D : Z → ProbComp R) (adv : OracleComp (ChalSpec Z R) Bool) : ProbComp Bool :=
  simulateQ (chalImpl D) adv

/-- **The challenge advantage**: how well `adv` tells the challenge oracles for `D₀` and `D₁`
apart. -/
noncomputable def chalAdvantage (D₀ D₁ : Z → ProbComp R) (adv : OracleComp (ChalSpec Z R) Bool) :
    ENNReal :=
  𝒟[chalGame D₀ adv].boolDist 𝒟[chalGame D₁ adv]

/-- The challenge game on `D₀` is won at most the challenge advantage more often than on `D₁`. -/
theorem prEvent_chalGame_le (D₀ D₁ : Z → ProbComp R) (adv : OracleComp (ChalSpec Z R) Bool) :
    Pr{let b ← chalGame D₀ adv}[b = true] ≤
      Pr{let b ← chalGame D₁ adv}[b = true] + chalAdvantage D₀ D₁ adv := by
  rw [chalAdvantage, boolDist_evalDist_eq_absDiff, ENNReal.absDiff]
  calc _ ≤ Pr{let b ← chalGame D₁ adv}[b = true] +
        (Pr{let b ← chalGame D₀ adv}[b = true] - Pr{let b ← chalGame D₁ adv}[b = true]) :=
        le_add_tsub
    _ ≤ _ := add_le_add le_rfl le_self_add

/-- **Relaying challenges**: answer each challenge query at `z` by the oracle computation
`impl z` against another challenge oracle, and uniform sampling by uniform sampling. -/
def chalRelay {Z' R' : Type} (impl : Z → OracleComp (ChalSpec Z' R') R) :
    QueryImpl (ChalSpec Z R) (OracleComp (ChalSpec Z' R')) :=
  ⟨fun
    | .inl n => liftM ((ChalSpec Z' R').query (.inl n))
    | .inr z => impl z⟩

/-- **A relayed adversary against `G` plays the game on `D`** when each relayed answer, run
against the challenge oracle for `G`, is a sample of `D`. -/
theorem chalGame_simulateQ_chalRelay {Z' R' : Type} (G : Z' → ProbComp R') (D : Z → ProbComp R)
    (impl : Z → OracleComp (ChalSpec Z' R') R)
    (h : ∀ z, simulateQ (chalImpl G) (impl z) = D z) (adv : OracleComp (ChalSpec Z R) Bool) :
    chalGame G (simulateQ (chalRelay impl) adv) = chalGame D adv := by
  -- Strategy: both sides are one simulation of `adv`; compare the handlers query by query.
  refine QueryImpl.simulateQ_simulateQ_eq_of_apply (fun q => ?_) adv
  rcases q with n | z
  · simp [chalRelay, chalImpl]
  · exact h z

/-- **The challenge advantage of a relayed adversary**: telling `D₀` from `D₁` through `adv` is
telling `G₀` from `G₁` through the relayed adversary, when the relay turns each `Gᵢ` into
`Dᵢ`. -/
theorem chalAdvantage_eq_chalRelay {Z' R' : Type} (G₀ G₁ : Z' → ProbComp R')
    (D₀ D₁ : Z → ProbComp R) (impl : Z → OracleComp (ChalSpec Z' R') R)
    (h₀ : ∀ z, simulateQ (chalImpl G₀) (impl z) = D₀ z)
    (h₁ : ∀ z, simulateQ (chalImpl G₁) (impl z) = D₁ z) (adv : OracleComp (ChalSpec Z R) Bool) :
    chalAdvantage D₀ D₁ adv = chalAdvantage G₀ G₁ (simulateQ (chalRelay impl) adv) := by
  rw [chalAdvantage, chalAdvantage, chalGame_simulateQ_chalRelay G₀ D₀ impl h₀,
    chalGame_simulateQ_chalRelay G₁ D₁ impl h₁]

/-- **A relayed adversary against `G` plays the game on `D` in distribution** when each relayed
answer, run against the challenge oracle for `G`, is a sample of `D` in distribution. -/
theorem chalGame_simulateQ_chalRelay_evalDistEq {Z' R' : Type} (G : Z' → ProbComp R')
    (D : Z → ProbComp R) (impl : Z → OracleComp (ChalSpec Z' R') R)
    (h : ∀ z, simulateQ (chalImpl G) (impl z) =ᵈ D z) (adv : OracleComp (ChalSpec Z R) Bool) :
    chalGame G (simulateQ (chalRelay impl) adv) =ᵈ chalGame D adv := by
  -- Strategy: compose the two simulations; the composite handler agrees with `chalImpl D` in
  -- distribution query by query.
  let : MeasurableSpace Bool := ⊤
  refine EvalDistEq.of_evalDist_eq ?_
  rw [chalGame, ← QueryImpl.simulateQ_compose, chalGame]
  refine OracleComp.evalDist_simulateQ_congr _ _ (fun q => ?_) adv
  rcases q with n | z
  · simp only [QueryImpl.compose, chalRelay, chalImpl]
    simp
  · exact h z

/-- **The challenge advantage of a relayed adversary**, with the relay correct in distribution. -/
theorem chalAdvantage_eq_chalRelay_of_evalDistEq {Z' R' : Type} (G₀ G₁ : Z' → ProbComp R')
    (D₀ D₁ : Z → ProbComp R) (impl : Z → OracleComp (ChalSpec Z' R') R)
    (h₀ : ∀ z, simulateQ (chalImpl G₀) (impl z) =ᵈ D₀ z)
    (h₁ : ∀ z, simulateQ (chalImpl G₁) (impl z) =ᵈ D₁ z) (adv : OracleComp (ChalSpec Z R) Bool) :
    chalAdvantage D₀ D₁ adv = chalAdvantage G₀ G₁ (simulateQ (chalRelay impl) adv) := by
  rw [chalAdvantage, chalAdvantage,
    (chalGame_simulateQ_chalRelay_evalDistEq G₀ D₀ impl h₀ adv).evalDist_eq,
    (chalGame_simulateQ_chalRelay_evalDistEq G₁ D₁ impl h₁ adv).evalDist_eq]

/-- **Hybrids**: the game on the first of `K + 1` families is won at most the sum of the
consecutive challenge advantages more often than on the last. -/
theorem prEvent_chalGame_le_sum (D : ℕ → Z → ProbComp R) (adv : OracleComp (ChalSpec Z R) Bool) :
    ∀ K, Pr{let b ← chalGame (D 0) adv}[b = true] ≤
      Pr{let b ← chalGame (D K) adv}[b = true] +
        ∑ k ∈ Finset.range K, chalAdvantage (D k) (D (k + 1)) adv
  | 0 => by simp
  | K + 1 => by
    refine (prEvent_chalGame_le_sum D adv K).trans ?_
    rw [Finset.sum_range_succ, add_comm (∑ k ∈ Finset.range K, _), ← add_assoc]
    exact add_le_add (prEvent_chalGame_le (D K) (D (K + 1)) adv) le_rfl

end Challenge

section Signer

variable {Z R : Type} {ι : Type} [DecidableEq ι] {hs : OracleSpec ι}
  [∀ t, SampleableType (hs.Range t)] {M PK SK S T : Type}

/-- **A signer that samples**: from the cache, a public input `z` and a state; a sample `x` of
`D z`; then the signature and the new cache from the state and `x`. -/
def samplingSigner (A : PK → SK → M → hs.QueryCache → ProbComp (Z × T))
    (B : PK → SK → M → T → R → ProbComp (S × hs.QueryCache)) (D : Z → ProbComp R)
    (pk : PK) (sk : SK) (msg : M) (c : hs.QueryCache) : ProbComp (S × hs.QueryCache) := do
  let a ← A pk sk msg c
  let x ← D a.1
  B pk sk msg a.2 x

variable (M S) in
/-- The chosen-message oracles of the reduction: the random oracle as in the game, and each
signing query answered by `A`, a query to the challenge oracle at its public input, then `B`. -/
def chalCmaImpl (A : PK → SK → M → hs.QueryCache → ProbComp (Z × T))
    (B : PK → SK → M → T → R → ProbComp (S × hs.QueryCache)) (pk : PK) (sk : SK) :
    QueryImpl ((unifSpec + hs) + (M →ₒ S))
      (StateT (CmaState hs M S) (OracleComp (ChalSpec Z R))) :=
  ⟨fun
    | .inl t => StateT.mk fun s => liftM ((cmaOracleImpl (hs := hs) M S t).run s)
    | .inr msg => StateT.mk fun s => do
      let a ← (liftM (A pk sk msg s.1) : OracleComp (ChalSpec Z R) (Z × T))
      let x ← liftM ((ChalSpec Z R).query (.inr a.1))
      (fun w => (w.1, (w.2, s.2 ++ [⟨msg, w.1⟩]))) <$>
        (liftM (B pk sk msg a.2 x) : OracleComp (ChalSpec Z R) (S × hs.QueryCache))⟩

/-- **The reduction to the challenge game**: the signer-swap game, with each signing query
asking the challenge oracle for its sample. -/
noncomputable def signerReduction {α : Type} (keygen : ProbComp (PK × SK))
    (A : PK → SK → M → hs.QueryCache → ProbComp (Z × T))
    (B : PK → SK → M → T → R → ProbComp (S × hs.QueryCache))
    (main : PK → OracleComp ((unifSpec + hs) + (M →ₒ S)) α)
    (judge : PK → α → QueryLog (M →ₒ S) → OracleComp (unifSpec + hs) Bool) :
    OracleComp (ChalSpec Z R) Bool := do
  let keys ← (liftM keygen : OracleComp (ChalSpec Z R) (PK × SK))
  let z ← (simulateQ (chalCmaImpl M S A B keys.1 keys.2) (main keys.1)).run (∅, [])
  liftM ((simulateQ hs.romImpl (judge keys.1 z.1 z.2.2)).run' z.2.1)

/-- **The reduction against the challenge oracle for `D` is the signer-swap game with the
signer sampling from `D`.** -/
theorem chalGame_signerReduction {α : Type} (keygen : ProbComp (PK × SK))
    (A : PK → SK → M → hs.QueryCache → ProbComp (Z × T))
    (B : PK → SK → M → T → R → ProbComp (S × hs.QueryCache)) (D : Z → ProbComp R)
    (main : PK → OracleComp ((unifSpec + hs) + (M →ₒ S)) α)
    (judge : PK → α → QueryLog (M →ₒ S) → OracleComp (unifSpec + hs) Bool) :
    chalGame D (signerReduction keygen A B main judge) =
      signerGame keygen (samplingSigner A B D) main judge := by
  -- Strategy: drop the lifts of `keygen` and the judge, then collapse the reduction's two
  -- simulation layers query by query (`simulateQ_StateT_compose`).
  simp only [chalGame, signerReduction, signerGame, chalImpl, simulateQ_bind,
    QueryImpl.simulateQ_add_liftM_left, simulateQ_id']
  refine bind_congr fun keys => ?_
  rw [simulateQ_StateT_compose (chalCmaImpl M S A B keys.1 keys.2) _
    (cmaImpl (samplingSigner A B D keys.1 keys.2)) ?_]
  intro q s
  rcases q with t | msg
  · simp [chalCmaImpl, cmaImpl, QueryImpl.simulateQ_add_liftM_left, simulateQ_id']
  · simp [chalCmaImpl, cmaImpl, cmaSignImpl, samplingSigner, simulateQ_bind,
      QueryImpl.simulateQ_add_liftM_left, simulateQ_id', simulateQ_map]

/-- **Swapping a sampling signer's distribution**: the signer-swap game with the signer on `D₀`
is won at most the challenge advantage of `signerReduction` more often than with the signer on
`D₁`. -/
theorem signerGame_le_chalAdvantage {α : Type} (keygen : ProbComp (PK × SK))
    (A : PK → SK → M → hs.QueryCache → ProbComp (Z × T))
    (B : PK → SK → M → T → R → ProbComp (S × hs.QueryCache)) (D₀ D₁ : Z → ProbComp R)
    (main : PK → OracleComp ((unifSpec + hs) + (M →ₒ S)) α)
    (judge : PK → α → QueryLog (M →ₒ S) → OracleComp (unifSpec + hs) Bool) :
    Pr{let b ← signerGame keygen (samplingSigner A B D₀) main judge}[b = true] ≤
      Pr{let b ← signerGame keygen (samplingSigner A B D₁) main judge}[b = true] +
        chalAdvantage D₀ D₁ (signerReduction keygen A B main judge) := by
  rw [← chalGame_signerReduction keygen A B D₀, ← chalGame_signerReduction keygen A B D₁]
  exact prEvent_chalGame_le D₀ D₁ _

/-- **Signers equal in distribution give signer-swap games equal in distribution.** -/
theorem signerGame_evalDistEq {α : Type} (keygen : ProbComp (PK × SK))
    {signer₁ signer₂ : PK → SK → M → hs.QueryCache → ProbComp (S × hs.QueryCache)}
    (h : ∀ pk sk msg c, signer₁ pk sk msg c =ᵈ signer₂ pk sk msg c)
    (main : PK → OracleComp ((unifSpec + hs) + (M →ₒ S)) α)
    (judge : PK → α → QueryLog (M →ₒ S) → OracleComp (unifSpec + hs) Bool) :
    signerGame keygen signer₁ main judge =ᵈ signerGame keygen signer₂ main judge := by
  -- Strategy: the handlers agree in distribution query by query, so the runs do.
  unfold signerGame
  refine EvalDistEq.bind_congr_of_support _ fun keys _ => ?_
  refine (OracleComp.evalDistEq_simulateQ_run _ _ (fun q s => ?_) _ _).bind fun z => ?_
  · rcases q with t | msg
    · exact EvalDistEq.refl _
    · exact (h keys.1 keys.2 msg s.1).map _
  · exact EvalDistEq.refl _

end Signer

end Assay.RandomOracle
