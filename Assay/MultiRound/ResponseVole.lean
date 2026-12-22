/-
Copyright (c) 2026 swva-technologies. All rights reserved.
Released under MIT license as described in the file LICENSE.
-/
module

public import Assay.MultiRound.Vole
public import Assay.Vole.ResponseProtocol

/-!
# Round-by-round knowledge of the VOLE-in-the-head proof on a committed response

`Assay.MultiRound.Vole` packages the proof in the ideal-VOLE model. Here the commitment is a
partial response function `R : X → Option (Fin L → F)` (`Assay.Vole.ResponseProtocol`): the
opening a binding commitment can be made to at each verifier key `x`, with `Δ = ι x`. The
committed values need not be bits, nor the openings affine in `Δ`: the hash check makes them so.

* **Round 0.** The prover sends `R`; the verifier draws the hash key `h`.
* **Round 1.** The prover sends `(ũ, ṽ)` and a correction `δ` (FAEST's `d = w - u`, which
  moves the committed values to the witness); the verifier draws a batching key `b`, and the
  constraints are batched by the vector `bat b` (uniform vectors, or a hash such as FAEST's ZK
  hash, `Assay.Vole.twoPointBatch`).
* **Round 2.** The prover sends the QuickSilver coefficients; the verifier draws `x` and accepts
  when `Assay.Vole.ResponseAccepts` holds, with the statement's masks `mask s`.

The witness extracted after round 1 is the line `Assay.Vole.responseLine` through the openings
that pass the hash check, shifted by `δ`, and the relation is `Satisfies (K := F) f`. The doomed contexts: after
round 0, a hash with no bad triple in the graph of `R`; after round 1, also a batched constraint
that does not vanish on the line's witness; after round 2, a rejected transcript. The errors:

* round 0: `|X|³ n₀ / |C|`, for a hash family with `Assay.Vole.CatchesNonzero F hash n₀`;
* round 1: `n_b / |B|`, for batching vectors with `Assay.Vole.BatchesNonzero bat n_b`
  (`|F|^(c-1) / |F|^c` for uniform vectors, `Assay.Vole.batchesNonzero_id`);
* round 2: `d / |X|`, for injective `ι`.

## Main definitions

* `Assay.MultiRound.responseGames` — the protocol as a `KnowledgeExtractionFamily 3`.
* `Assay.MultiRound.responseError` — its round-by-round knowledge errors.

## Main results

* `Assay.MultiRound.responseGames_extensionalConditions` — round-by-round knowledge.
* `Assay.MultiRound.prEvent_nmaExperiment_response_le` — the EUF-NMA bound.
-/

@[expose] public section

open OracleComp RoundByRound Assay.Vole
open scoped ENNReal

namespace Assay.MultiRound

variable (S F : Type) [Field F] (L m c d : ℕ) (X C B : Type)

/-- The prover's message of each round: the committed response, the hashed values, the
QuickSilver coefficients. -/
def responseMessage : ℕ → Type
  | 0 => X → Option (Fin L → F)
  | 1 => (Fin m → F) × (Fin m → F) × (Fin L → F)
  | _ => Fin d → F

/-- The verifier's challenge of each round: the hash key, the batching key, the key `x`. -/
def responseChallenge : ℕ → Type
  | 0 => C
  | 1 => B
  | _ => X

/-- The context after `n` rounds: the statement, then each round's message and challenge. -/
def responseContext : ℕ → Type
  | 0 => S
  | n + 1 => responseContext n × responseMessage F L m d X n × responseChallenge X C B n

variable {S F L m c d X C B}

/-- The statement of a context. -/
def responseStatement : (n : ℕ) → responseContext S F L m d X C B n → S
  | 0, s => s
  | n + 1, ctx => responseStatement n ctx.1

variable [Fintype X] (hash : C → Fin m → Fin L → F) (bat : B → Fin c → F)
  (f : S → Fin c → MvPolynomial (Fin L) F)
  (mask : S → Fin (d - 1) → Fin L → F) (ι : X → F)

/-- The verifier accepts a complete transcript. -/
def responseAccepts (ctx : responseContext S F L m d X C B 3) : Prop :=
  ResponseAccepts (f ctx.1.1.1) (hash ctx.1.1.2.2) (bat ctx.1.2.2) (mask ctx.1.1.1) ctx.1.1.2.1
    ctx.1.2.1.1 ctx.1.2.1.2.1 ctx.1.2.1.2.2 ctx.2.1 ι ctx.2.2

/-- The witness of a context after round 1: the line through the openings that pass the hash
check, shifted by the prover's correction. -/
noncomputable def responseWitness (ctx : responseContext S F L m d X C B 1)
    (msg : (Fin m → F) × (Fin m → F) × (Fin L → F)) : Fin L → F :=
  (responseLine ι ctx.2.1 (hash ctx.2.2) msg.1 msg.2.1).1 + msg.2.2

/-- The doomed contexts. -/
def responseDoomed : (n : ℕ) → responseContext S F L m d X C B n → Prop
  | 0, _ => True
  | 1, ctx => ¬ HashCollinear (hash ctx.2.2) (responseGraph ι ctx.2.1)
  | 2, ctx => ¬ HashCollinear (hash ctx.1.2.2) (responseGraph ι ctx.1.2.1) ∧
      MvPolynomial.eval (responseWitness hash ι ctx.1 ctx.2.1) (batch (f ctx.1.1) (bat ctx.2.2)) ≠ 0
  | 3, ctx => ¬ responseAccepts hash bat f mask ι ctx
  | _ + 4, _ => True

/-- The extractor: nothing before the hashed values; then the line's witness. -/
noncomputable def responseExtract : (n : ℕ) → responseContext S F L m d X C B n →
    responseMessage F L m d X n → Fin L → F
  | 0, _, _ => 0
  | 1, ctx, msg => responseWitness hash ι ctx msg
  | 2, ctx, _ => responseWitness hash ι ctx.1 ctx.2.1
  | _ + 3, _, _ => 0

/-- The round-by-round knowledge errors: the bad hash keys, the batching keys that cancel a
violated constraint, the keys that pass QuickSilver, each as a fraction of the challenge space. -/
noncomputable def responseError (X C B : Type) [Fintype X] [Fintype C] [Fintype B]
    (n0 nb d : ℕ) (round : Fin 3) : ℝ≥0∞ :=
  match round with
  | 0 => (Fintype.card X ^ 3 * n0 : ℕ) / (Fintype.card C : ℝ≥0∞)
  | 1 => (nb : ℝ≥0∞) / (Fintype.card B : ℝ≥0∞)
  | 2 => (d : ℝ≥0∞) / (Fintype.card X : ℝ≥0∞)

variable [SampleableType C] [SampleableType B] [SampleableType X]

variable (d) in
/-- **The VOLE-in-the-head proof on a committed response, as a knowledge-extraction family.** -/
noncomputable def responseGames : KnowledgeExtractionFamily 3 where
  Statement := S
  Witness := Fin L → F
  Context := fun stage => responseContext S F L m d X C B stage
  Message := fun round => responseMessage F L m d X round
  Challenge := fun round => responseChallenge X C B round
  FinalMessage := Unit
  challengeSampleable := fun round =>
    match round with
    | 0 => (inferInstance : SampleableType C)
    | 1 => (inferInstance : SampleableType B)
    | 2 => (inferInstance : SampleableType X)
  statement := fun stage => responseStatement stage
  initialContext := fun s => s
  extend := fun _ ctx message challenge => (ctx, message, challenge)
  statement_initial := fun _ => rfl
  statement_extend := fun _ _ _ _ => rfl
  doomed := fun stage => responseDoomed hash bat f mask ι stage
  extract := fun round => responseExtract hash ι round
  relation := fun s w => Satisfies (K := F) (f s) w
  rejects := fun ctx _ => ¬ responseAccepts hash bat f mask ι ctx

/-- **The extended context determines the challenge**: the transcript records it. -/
theorem responseGames_extend_injective (round : Fin 3)
    (ctx ctx' : (responseGames d hash bat f mask ι).Context round.castSucc)
    (msg msg' : (responseGames d hash bat f mask ι).Message round)
    (ch ch' : (responseGames d hash bat f mask ι).Challenge round)
    (h : (responseGames d hash bat f mask ι).extend round ctx msg ch =
      (responseGames d hash bat f mask ι).extend round ctx' msg' ch') :
    ch = ch' :=
  (Prod.mk.inj (Prod.mk.inj h).2).2

instance responseGames_inhabitedMessage (round : Fin 3) :
    Inhabited ((responseGames d hash bat f mask ι).Message round) :=
  match round with
  | 0 => ⟨fun _ => none⟩
  | 1 => ⟨((0 : Fin m → F), (0 : Fin m → F), (0 : Fin L → F))⟩
  | 2 => ⟨(0 : Fin d → F)⟩

instance responseGames_inhabitedWitness : Inhabited (responseGames d hash bat f mask ι).Witness :=
  ⟨(0 : Fin L → F)⟩

noncomputable instance responseGames_inhabitedChallenge [Nonempty C] [Nonempty B] [Nonempty X]
    (round : Fin 3) : Inhabited ((responseGames d hash bat f mask ι).Challenge round) :=
  match round with
  | 0 => ⟨(inferInstance : Nonempty C).some⟩
  | 1 => ⟨(inferInstance : Nonempty B).some⟩
  | 2 => ⟨(inferInstance : Nonempty X).some⟩

/-- **Round-by-round knowledge of the proof on a committed response.** With constraints of
degree at most `d`, an injective key map `ι` and a hash family that catches nonzero vectors with
`n₀` exceptions, the protocol meets the extensional conditions of round-by-round knowledge with
the errors `responseError`. -/
theorem responseGames_extensionalConditions [Fintype F] [DecidableEq F] [Fintype C] [Fintype B]
    {n0 nb : ℕ} (hhash : CatchesNonzero F hash n0) (hbat : BatchesNonzero bat nb)
    (hf : ∀ s j, (f s j).totalDegree ≤ d)
    (hι : Function.Injective ι) :
    (responseGames d hash bat f mask ι).ExtensionalConditions (responseError X C B n0 nb d) := by
  -- Initial: every statement is doomed. Terminal: a doomed transcript is rejected. Extraction:
  -- round 0 escapes through a bad hash key, round 1 through a `γ` that cancels the line's
  -- violated constraint, round 2 through a key that passes QuickSilver on the line.
  refine ⟨fun _ => trivial, fun _ _ h => h, ?_⟩
  intro round ctx msg hdoom hlt
  by_contra hrel
  refine absurd hlt (not_lt.2 ?_)
  unfold KnowledgeExtractionFamily.sampleChallenge KnowledgeExtractionFamily.escapeEvent
  rcases round with ⟨_ | _ | _ | n, hr⟩
  · -- Round 0: a bad hash key.
    change Pr{let h ← ($ᵗ C : ProbComp _)}[
      ¬ ¬ HashCollinear (hash h) (responseGraph ι msg)] ≤ _
    refine (prEvent_uniformSample_le_of_card_le _ ?_).trans le_rfl
    intro _
    refine (Finset.card_le_card fun h hh => ?_).trans
      (card_hashCollinear_responseGraph_le hhash ι msg)
    classical
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hh ⊢
    exact hh
  · -- Round 1: `γ` cancels the line's violated constraint.
    obtain ⟨s, R, H⟩ := ctx
    change ¬ HashCollinear (hash H) (responseGraph ι R) at hdoom
    change ¬ Satisfies (K := F) (f s) (responseWitness hash ι (s, R, H) msg) at hrel
    change Pr{let b ← ($ᵗ B : ProbComp _)}[
      ¬ (¬ HashCollinear (hash H) (responseGraph ι R) ∧
        MvPolynomial.eval (responseWitness hash ι (s, R, H) msg) (batch (f s) (bat b)) ≠ 0)] ≤ _
    refine (prEvent_uniformSample_le_of_card_le _ ?_).trans le_rfl
    intro _
    refine (Finset.card_le_card fun b hγ => ?_).trans (card_batch_key_eq_zero_le (K := F) hbat hrel)
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hγ ⊢
    by_contra h
    exact hγ ⟨hdoom, by simpa using h⟩
  · -- Round 2: the key passes QuickSilver on the line.
    obtain ⟨⟨s, R, H⟩, ⟨ut, vt, δ⟩, b⟩ := ctx
    obtain ⟨hA, hγ⟩ := hdoom
    change Pr{let x ← ($ᵗ X : ProbComp _)}[
      ¬ ¬ ResponseAccepts (f s) (hash H) (bat b) (mask s) R ut vt δ msg ι x] ≤ _
    refine (prEvent_uniformSample_le_of_card_le _ ?_).trans le_rfl
    intro _
    refine (Finset.card_le_card fun x hx => ?_).trans
      (card_responseAccepts_le (hf s) (mask s) hι hA ut vt δ hγ msg)
    classical
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hx ⊢
    exact hx
  · omega

/-- **EUF-NMA of a VOLE-in-the-head signature on a committed response.**
`Assay.MultiRound.prEvent_nmaExperiment_le` on `responseGames`: if the constraints at
`statement pk message` hold only for witnesses of `r pk`, forgery without signing queries by a
forger making at most `q` random-oracle queries is at most the success of the named
key-recovery solver plus `(q + 3) · ⨆ responseError`. -/
theorem prEvent_nmaExperiment_response_le [Fintype F] [DecidableEq F] [Fintype C] [Fintype B]
    {n0 nb : ℕ} (hhash : CatchesNonzero F hash n0) (hbat : BatchesNonzero bat nb)
    [DecidableEq (responseGames d hash bat f mask ι).FSQuery]
    [∀ context message, Decidable ((responseGames d hash bat f mask ι).rejects context message)]
    (hf : ∀ s j, (f s j).totalDegree ≤ d) (hι : Function.Injective ι)
    {PK M : Type} {r : PK → (Fin L → F) → Bool}
    (hr : GenerableRelation PK (Fin L → F) r) (statement : PK → M → S)
    (hrel : ∀ pk message w, Satisfies (K := F) (f (statement pk message)) w → r pk w = true)
    (forger : PK → OracleComp (unifSpec + (responseGames d hash bat f mask ι).fsSpec)
      (M × (responseGames d hash bat f mask ι).FSProof)) {q : ℕ}
    (hq : ∀ pk, IsQueryBoundP (forger pk) (fun t => t.isRight = true) q) :
    Pr{let b ← nmaExperiment (responseGames d hash bat f mask ι) hr statement forger}[b = true] ≤
      Pr{let b ← hardRelationExperiment hr
          (nmaKeyRecovery (responseGames d hash bat f mask ι) r statement forger)}[b = true] +
        ((q + 3 : ℕ) : ℝ≥0∞) * ⨆ round, responseError X C B n0 nb d round :=
  prEvent_nmaExperiment_le (responseGames d hash bat f mask ι) hr statement hrel
    (responseGames_extensionalConditions hash bat f mask ι hhash hbat hf hι) forger hq

end Assay.MultiRound
