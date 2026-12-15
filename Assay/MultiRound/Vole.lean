/-
  Assay - machine-checked cryptographic reference specifications
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/hatter6822/Orbcrypt/blob/main/LICENSE
-/

module
public import VCVio.CryptoFoundations.RoundByRound
public import VCVio.OracleComp.Constructions.SampleableType.Measure
public import Assay.Vole.Protocol
public import Assay.MultiRound

/-!
# Round-by-round knowledge of the VOLE-in-the-head proof

`Assay.Vole.Protocol` states the VOLE-in-the-head proof of polynomial constraints in the
ideal-VOLE model and counts its accepting challenges. This file packages it as VCVio's
`RoundByRound.KnowledgeExtractionFamily` with three rounds, so that the Fiat–Shamir bounds of
`Assay.MultiRound` apply to any scheme of this shape once it supplies its constraints.

* **Round 0.** The prover sends the commitment `(u, V)`: the bits of each of the `τ`
  repetitions and the tags. The verifier draws the key `h` of the consistency hash `hash h`.
* **Round 1.** The prover sends the hashed values `(ũ, Ṽ)`. The verifier draws `γ`.
* **Round 2.** The prover sends the `d` QuickSilver coefficients. The verifier draws the key
  `x : ∀ e, X e` (a hidden leaf per repetition; the blocks may differ in size), and accepts
  when `Assay.Vole.Accepts` holds, with the statement's QuickSilver masks `mask s`.

A context is the statement followed by the messages and challenges so far, so the extended
context determines the challenge (`voleGames_extend_injective`), which the chained-hashing
bounds of `Assay.MultiRound` ask for. The witness is the first repetition's bits `u₀`, which
every round's extractor reads from the commitment, and the relation is `Satisfies f u₀`.

The doomed contexts are those with a false witness that the challenges have not yet let
through: after round 0, consistent bits or a separating hash; after round 1, inconsistent
bits under a separating hash, or consistent bits whose batched constraint does not vanish;
after round 2, a rejected transcript. `voleGames_extensionalConditions` proves the extensional
round-by-round knowledge conditions with the errors of `Assay.Vole.Protocol`, as fractions of
the challenge spaces:

* round 0: `n₀ / |C|`, the keys that do not separate inconsistent bits, for a hash family
  with `Assay.Vole.CatchesNonzero K hash n₀` (`|K|^-m` for uniform matrices over the bits);
* round 1: `|F|^(c-1) / |F|^c`, the `γ` that cancel a violated constraint;
* round 2: `(d + ⌊|Π_e X e| / k⌋) / |Π_e X e|`, the keys that pass QuickSilver or the
  consistency check, for `k` at most the size of every block (`|X|^-1 + d / |X|^τ` for
  blocks of one size `|X|`).

## Main definitions

* `Assay.MultiRound.voleGames` — the protocol as a `KnowledgeExtractionFamily 3`.
* `Assay.MultiRound.voleError` — its round-by-round knowledge errors.

## Main results

* `Assay.MultiRound.voleGames_extensionalConditions` — the protocol has round-by-round
  knowledge with error `voleError`.
* `Assay.MultiRound.voleGames_extend_injective` — the extended context determines the challenge.
-/

@[expose] public section

open OracleComp RoundByRound Assay.Vole
open scoped ENNReal

namespace Assay.MultiRound

variable (S K F : Type) [Field K] [Field F] [Algebra K F] (τ L m c d : ℕ) (X : Fin τ → Type)
  (C : Type)

/-- The prover's message of each round: the commitment, the hashed values, the QuickSilver
coefficients. -/
def voleMessage : ℕ → Type
  | 0 => (Fin τ → Fin L → K) × (Fin L → F)
  | 1 => (Fin m → F) × (Fin m → F)
  | _ => Fin d → F

/-- The verifier's challenge of each round: the key `h` of the consistency hash, the batching
vector `γ`, the key `x`. -/
def voleChallenge : ℕ → Type
  | 0 => C
  | 1 => Fin c → F
  | _ => ∀ e, X e

/-- The context after `n` rounds: the statement, then each round's message and challenge. -/
def voleContext : ℕ → Type
  | 0 => S
  | n + 1 => voleContext n × voleMessage K F τ L m d n × voleChallenge F τ c X C n

variable {S K F τ L m c d X C}

/-- The statement of a context. -/
def voleStatement : (n : ℕ) → voleContext S K F τ L m c d X C n → S
  | 0, s => s
  | n + 1, ctx => voleStatement n ctx.1

/-- The commitment recorded in a context after at least one round. -/
def voleCommitment : (n : ℕ) → voleContext S K F τ L m c d X C (n + 1) →
    (Fin τ → Fin L → K) × (Fin L → F)
  | 0, ctx => ctx.2.1
  | n + 1, ctx => voleCommitment n ctx.1

variable [NeZero τ] (hash : C → Fin m → Fin L → F) (f : S → Fin c → MvPolynomial (Fin L) F)
  (mask : S → Fin (d - 1) → Fin L → F) (ι : ∀ e, X e → F)

/-- The verifier accepts a complete transcript. -/
def voleAccepts (ctx : voleContext S K F τ L m c d X C 3) : Prop :=
  Accepts (K := K) (f ctx.1.1.1) (hash ctx.1.1.2.2) ctx.1.2.2 (mask ctx.1.1.1) ctx.1.1.2.1.1
    ctx.1.1.2.1.2 ctx.1.2.1.1 ctx.1.2.1.2 ctx.2.1 ι ctx.2.2

/-- The doomed contexts: a false witness that the challenges have not let through. -/
def voleDoomed : (n : ℕ) → voleContext S K F τ L m c d X C n → Prop
  | 0, _ => True
  | 1, ctx => ¬ Satisfies (f ctx.1) (ctx.2.1.1 0) ∧ (Consistent ctx.2.1.1 ∨
      Separates (K := K) (hash ctx.2.2) ctx.2.1.1)
  | 2, ctx =>
      ¬ Satisfies (f ctx.1.1) (ctx.1.2.1.1 0) ∧
        ((¬ Consistent ctx.1.2.1.1 ∧ Separates (K := K) (hash ctx.1.2.2) ctx.1.2.1.1) ∨
          (Consistent ctx.1.2.1.1 ∧
            MvPolynomial.eval (fun i => algebraMap K F (ctx.1.2.1.1 0 i)) (batch (f ctx.1.1) ctx.2.2) ≠ 0))
  | 3, ctx => ¬ voleAccepts hash f mask ι ctx
  | _ + 4, _ => True

/-- The extractor: the first repetition's bits, read from the commitment (the round-0 message,
or the commitment recorded in the context). -/
def voleExtract : (n : ℕ) → voleContext S K F τ L m c d X C n → voleMessage K F τ L m d n →
    Fin L → K
  | 0, _, cm => cm.1 0
  | n + 1, ctx, _ => (voleCommitment n ctx).1 0

/-- The round-by-round knowledge errors: round 0 the hash keys that do not separate inconsistent
bits (at most `n0` of them), round 1 the `γ` that cancel a violated constraint, round 2 the keys that pass QuickSilver or
the consistency check, each as a fraction of the challenge space. -/
noncomputable def voleError (F : Type) [Fintype F] (C : Type) [Fintype C] (n0 c d : ℕ) {τ : ℕ}
    (X : Fin τ → Type) [∀ e, Fintype (X e)] (k : ℕ) (round : Fin 3) : ℝ≥0∞ :=
  match round with
  | 0 => (n0 : ℝ≥0∞) / (Fintype.card C : ℝ≥0∞)
  | 1 => (Fintype.card F ^ (c - 1) : ℕ) / (Fintype.card (Fin c → F) : ℝ≥0∞)
  | 2 => (d + Fintype.card (∀ e, X e) / k : ℕ) / (Fintype.card (∀ e, X e) : ℝ≥0∞)

variable [SampleableType C] [SampleableType F] [∀ e, Fintype (X e)] [∀ e, Nonempty (X e)]

variable (K d) in

/-- **The VOLE-in-the-head proof as a three-round knowledge-extraction family.** -/
noncomputable def voleGames : KnowledgeExtractionFamily 3 where
  Statement := S
  Witness := Fin L → K
  Context := fun stage => voleContext S K F τ L m c d X C stage
  Message := fun round => voleMessage K F τ L m d round
  Challenge := fun round => voleChallenge F τ c X C round
  FinalMessage := Unit
  challengeSampleable := fun round =>
    match round with
    | 0 => (inferInstance : SampleableType C)
    | 1 => (inferInstance : SampleableType (Fin c → F))
    | 2 => SampleableType.piOfFintype X
  statement := fun stage => voleStatement stage
  initialContext := fun s => s
  extend := fun _ ctx message challenge => (ctx, message, challenge)
  statement_initial := fun _ => rfl
  statement_extend := fun _ _ _ _ => rfl
  doomed := fun stage => voleDoomed hash f mask ι stage
  extract := fun round => voleExtract round
  relation := fun s w => Satisfies (f s) w
  rejects := fun ctx _ => ¬ voleAccepts hash f mask ι ctx

/-- **The extended context determines the challenge**: the transcript records it. -/
theorem voleGames_extend_injective (round : Fin 3) (ctx ctx' : (voleGames K d hash f mask ι).Context round.castSucc)
    (msg msg' : (voleGames K d hash f mask ι).Message round) (ch ch' : (voleGames K d hash f mask ι).Challenge round)
    (h : (voleGames K d hash f mask ι).extend round ctx msg ch = (voleGames K d hash f mask ι).extend round ctx' msg' ch') :
    ch = ch' :=
  (Prod.mk.inj (Prod.mk.inj h).2).2

instance voleGames_inhabitedMessage (round : Fin 3) : Inhabited ((voleGames K d hash f mask ι).Message round) :=
  match round with
  | 0 => ⟨((0 : Fin τ → Fin L → K), (0 : Fin L → F))⟩
  | 1 => ⟨((0 : Fin m → F), (0 : Fin m → F))⟩
  | 2 => ⟨(0 : Fin d → F)⟩

instance voleGames_inhabitedWitness : Inhabited (voleGames K d hash f mask ι).Witness :=
  ⟨(0 : Fin L → K)⟩

noncomputable instance voleGames_inhabitedChallenge (round : Fin 3) :
    Inhabited ((voleGames K d hash f mask ι).Challenge round) :=
  match round with
  | 0 => ⟨(inferInstance : Nonempty C).some⟩
  | 1 => ⟨(0 : Fin c → F)⟩
  | 2 => ⟨fun e => (inferInstance : Nonempty (X e)).some⟩

omit [SampleableType C] [SampleableType F] [∀ e, Fintype (X e)] [∀ e, Nonempty (X e)] in
/-- A uniform event bounded by a count: `Pr ≤ n / |α|` when at most `n` samples satisfy it. -/
theorem prEvent_uniformSample_le_of_card_le {α : Type} [SampleableType α] [Fintype α]
    (p : α → Prop) {n : ℕ} (h : ∀ [DecidablePred p], (Finset.univ.filter p).card ≤ n) :
    Pr{let a ← ($ᵗ α : ProbComp α)}[p a] ≤ (n : ℝ≥0∞) / Fintype.card α := by
  classical
  exact (SampleableType.prEvent_uniformSample_le_div_iff p).2 h

/-- **Round-by-round knowledge of the VOLE-in-the-head proof.** With constraints of degree at
most `d`, injective blocks `ι e` and an injective key map `x ↦ Σ_e ι e (x e)`, the protocol meets
the extensional conditions of round-by-round knowledge (initial, terminal, extraction) with the
errors `voleError`. -/
theorem voleGames_extensionalConditions [Fintype F] [DecidableEq F] [Fintype C]
    [∀ e, DecidableEq (X e)] {n0 : ℕ} (hhash : CatchesNonzero K hash n0) (hf : ∀ s j, (f s j).totalDegree ≤ d)
    (hι : ∀ e, Function.Injective (ι e)) (hkey : Function.Injective (keySum ι)) {k : ℕ}
    (hk0 : 0 < k) (hk : ∀ e, k ≤ Fintype.card (X e)) :
    (voleGames K d hash f mask ι).ExtensionalConditions (voleError F C n0 c d X k) := by
  -- Initial: every statement is doomed. Terminal: a doomed transcript is rejected. Extraction:
  -- a doomed context with a false witness escapes with at most the round's error, by the
  -- counts of `Assay.Vole.Protocol`.
  refine ⟨fun _ => trivial, fun _ _ h => h, ?_⟩
  intro round ctx msg hdoom hlt
  by_contra hrel
  refine absurd hlt (not_lt.2 ?_)
  unfold KnowledgeExtractionFamily.sampleChallenge KnowledgeExtractionFamily.escapeEvent
  rcases round with ⟨_ | _ | _ | n, hr⟩
  · -- Round 0: the hash key fails to separate inconsistent bits.
    obtain ⟨u, V⟩ := msg
    change ¬ Satisfies (f ctx) (u 0) at hrel
    change Pr{let h ← ($ᵗ C : ProbComp _)}[
      ¬ (¬ Satisfies (f ctx) (u 0) ∧ (Consistent u ∨ Separates (K := K) (hash h) u))] ≤ _
    refine (prEvent_uniformSample_le_of_card_le _ ?_).trans le_rfl
    intro _
    by_cases hu : Consistent u
    · refine (Finset.card_eq_zero.2 (Finset.filter_eq_empty_iff.2 fun H _ h =>
        h ⟨hrel, Or.inl hu⟩)).le.trans (Nat.zero_le _)
    · refine (Finset.card_le_card fun H hH => ?_).trans (card_not_separates_le hhash hu)
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hH ⊢
      exact fun hs => hH ⟨hrel, Or.inr hs⟩
  · -- Round 1: `γ` cancels the violated constraint of consistent bits.
    obtain ⟨s, ⟨u, V⟩, H⟩ := ctx
    obtain ⟨hsat, hcs⟩ := hdoom
    change Pr{let γ ← ($ᵗ (Fin c → F) : ProbComp _)}[
      ¬ (¬ Satisfies (f s) (u 0) ∧ ((¬ Consistent u ∧ Separates (K := K) (hash H) u) ∨ (Consistent u ∧
        MvPolynomial.eval (fun i => algebraMap K F (u 0 i)) (batch (f s) γ) ≠ 0)))] ≤ _
    refine (prEvent_uniformSample_le_of_card_le _ ?_).trans le_rfl
    intro _
    by_cases hu : Consistent u
    · refine (Finset.card_le_card fun γ hγ => ?_).trans (card_batch_eq_zero_le hsat)
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hγ ⊢
      by_contra h
      exact hγ ⟨hsat, Or.inr ⟨hu, h⟩⟩
    · have hsep : Separates (K := K) (hash H) u := hcs.resolve_left hu
      refine (Finset.card_eq_zero.2 (Finset.filter_eq_empty_iff.2 fun γ _ h =>
        h ⟨hsat, Or.inl ⟨hu, hsep⟩⟩)).le.trans (Nat.zero_le _)
  · -- Round 2: the key passes the consistency check or QuickSilver.
    obtain ⟨⟨s, ⟨u, V⟩, H⟩, ⟨uh, Vh⟩, γ⟩ := ctx
    obtain ⟨-, hcs⟩ := hdoom
    let _ : SampleableType (∀ e, X e) := SampleableType.piOfFintype X
    change Pr{let x ← ($ᵗ (∀ e, X e) : ProbComp _)}[
      ¬ ¬ Accepts (K := K) (f s) (hash H) γ (mask s) u V uh Vh msg ι x] ≤ _
    refine (prEvent_uniformSample_le_of_card_le _ ?_).trans le_rfl
    intro _
    rcases hcs with ⟨_, hsep⟩ | ⟨hu, hγ⟩
    · have hc := (Nat.le_div_iff_mul_le hk0).2 (card_hashPasses_le hsep V uh Vh hι hk)
      refine (Finset.card_le_card fun x hx => ?_).trans (hc.trans (Nat.le_add_left _ _))
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hx ⊢
      exact hx.1
    · refine (Finset.card_le_card fun x hx => ?_).trans
        ((card_qsPasses_le (hf s) (mask s) hu hγ V msg hkey).trans (Nat.le_add_right _ _))
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hx ⊢
      exact hx.2
  · omega

/-- **EUF-NMA of a VOLE-in-the-head signature.** `Assay.MultiRound.prEvent_nmaExperiment_le` on
`voleGames`: if the constraints at `statement pk message` hold only for witnesses of `r pk`,
forgery without signing queries by a forger making at most `q` random-oracle queries is at most
the success of the named key-recovery solver plus `(q + 3) · ⨆ voleError`. -/
theorem prEvent_nmaExperiment_vole_le [Fintype F] [DecidableEq F] [Fintype C]
    [∀ e, DecidableEq (X e)] {n0 : ℕ} (hhash : CatchesNonzero K hash n0) [DecidableEq (voleGames K d hash f mask ι).FSQuery]
    [∀ context message, Decidable ((voleGames K d hash f mask ι).rejects context message)]
    (hf : ∀ s j, (f s j).totalDegree ≤ d) (hι : ∀ e, Function.Injective (ι e))
    (hkey : Function.Injective (keySum ι)) {k : ℕ} (hk0 : 0 < k)
    (hk : ∀ e, k ≤ Fintype.card (X e)) {PK M : Type} {r : PK → (Fin L → K) → Bool}
    (hr : GenerableRelation PK (Fin L → K) r) (statement : PK → M → S)
    (hrel : ∀ pk message w, Satisfies (f (statement pk message)) w → r pk w = true)
    (forger : PK → OracleComp (unifSpec + (voleGames K d hash f mask ι).fsSpec)
      (M × (voleGames K d hash f mask ι).FSProof)) {q : ℕ}
    (hq : ∀ pk, IsQueryBoundP (forger pk) (fun t => t.isRight = true) q) :
    Pr{let b ← nmaExperiment (voleGames K d hash f mask ι) hr statement forger}[b = true] ≤
      Pr{let b ← hardRelationExperiment hr
          (nmaKeyRecovery (voleGames K d hash f mask ι) r statement forger)}[b = true] +
        ((q + 3 : ℕ) : ℝ≥0∞) * ⨆ round, voleError F C n0 c d X k round :=
  prEvent_nmaExperiment_le (voleGames K d hash f mask ι) hr statement hrel
    (voleGames_extensionalConditions hash f mask ι hhash hf hι hkey hk0 hk) forger hq

end Assay.MultiRound
