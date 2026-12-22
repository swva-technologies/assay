/-
  Assay - machine-checked cryptographic reference specifications
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/hatter6822/Orbcrypt/blob/main/LICENSE
-/

module
public import VCVio.CryptoFoundations.RoundByRound

/-!
# Padding the prover's messages of a multi-round protocol

A Fiat–Shamir signature hashes encodings of the prover's messages, and an encoding can carry more
than the protocol's message: the bytes of a commitment rather than the response it binds, a
counter for grinding, or a field the verifier recomputes. To reduce a forger against the real
hash functions to one against the protocol's random oracle, each hash query has to be sent to a
distinct query of the protocol's oracle, so that their answers stay independent. When two
encodings carry the same message, the protocol's own queries cannot keep them apart.

`KnowledgeExtractionFamily.pad games Aux` is the same protocol with each prover message paired
with auxiliary data `Aux round`, which the verifier, the doomed sets and the extractor ignore.
Its queries can then hold the whole encoding (`Aux round := ByteArray`), which makes the
translation of hash queries injective. Padding changes no probability the round-by-round
conditions see, so it keeps them with the same errors (`extensionalConditions_pad`), and an
extended context still determines its challenge (`extend_injective_pad`).

## Main definitions

* `RoundByRound.KnowledgeExtractionFamily.pad` — the protocol with padded prover messages.

## Main results

* `RoundByRound.KnowledgeExtractionFamily.extensionalConditions_pad` — padding keeps the
  extensional round-by-round knowledge conditions, with the same errors.
* `RoundByRound.KnowledgeExtractionFamily.extend_injective_pad` — if an extended context
  determines the challenge that extended it, it still does after padding.
-/

@[expose] public section

open scoped ENNReal

namespace RoundByRound.KnowledgeExtractionFamily

variable {rounds : ℕ} (games : KnowledgeExtractionFamily rounds) (Aux : Fin rounds → Type)

/-- **The protocol with padded prover messages.** Each round's message is the protocol's message
paired with auxiliary data, which extending a context, the doomed sets, the extractor and the
verifier ignore. -/
def pad : KnowledgeExtractionFamily rounds where
  Statement := games.Statement
  Witness := games.Witness
  Context := games.Context
  Message := fun round => games.Message round × Aux round
  Challenge := games.Challenge
  FinalMessage := games.FinalMessage
  challengeSampleable := games.challengeSampleable
  statement := games.statement
  initialContext := games.initialContext
  extend := fun round context message challenge => games.extend round context message.1 challenge
  statement_initial := games.statement_initial
  statement_extend := fun round context message challenge =>
    games.statement_extend round context message.1 challenge
  doomed := games.doomed
  extract := fun round context message => games.extract round context message.1
  relation := games.relation
  rejects := games.rejects

instance inhabitedMessagePad [∀ round, Inhabited (games.Message round)]
    [∀ round, Inhabited (Aux round)] (round : Fin rounds) :
    Inhabited ((games.pad Aux).Message round) :=
  ⟨((default : games.Message round), (default : Aux round))⟩

instance inhabitedChallengePad [∀ round, Inhabited (games.Challenge round)] (round : Fin rounds) :
    Inhabited ((games.pad Aux).Challenge round) :=
  ⟨(default : games.Challenge round)⟩

instance inhabitedWitnessPad [Inhabited games.Witness] : Inhabited (games.pad Aux).Witness :=
  ⟨(default : games.Witness)⟩

/-- Padding samples the same challenges. -/
theorem sampleChallenge_pad (round : Fin rounds) :
    (games.pad Aux).sampleChallenge round = games.sampleChallenge round :=
  rfl

/-- **Padding keeps the round-by-round conditions.** The padded protocol meets the extensional
conditions with the errors of the protocol: its escape events are the protocol's, for the
message without its auxiliary data. -/
theorem extensionalConditions_pad {error : Fin rounds → ℝ≥0∞}
    (h : games.ExtensionalConditions error) : (games.pad Aux).ExtensionalConditions error := by
  -- Every clause of the padded protocol is the protocol's clause at `message.1`.
  obtain ⟨hinit, hterm, hext⟩ := h
  exact ⟨hinit, hterm, fun round context message hdoom hlt =>
    hext round context message.1 hdoom hlt⟩

/-- **An extended padded context determines its challenge**, when an extended context of the
protocol does. -/
theorem extend_injective_pad
    (h : ∀ round context message challenge context' message' challenge',
      games.extend round context message challenge =
        games.extend round context' message' challenge' → challenge = challenge')
    (round : Fin rounds) (context : (games.pad Aux).Context round.castSucc)
    (message : (games.pad Aux).Message round) (challenge : (games.pad Aux).Challenge round)
    (context' : (games.pad Aux).Context round.castSucc)
    (message' : (games.pad Aux).Message round) (challenge' : (games.pad Aux).Challenge round)
    (heq : (games.pad Aux).extend round context message challenge =
      (games.pad Aux).extend round context' message' challenge') : challenge = challenge' :=
  h round context message.1 challenge context' message'.1 challenge' heq

end RoundByRound.KnowledgeExtractionFamily
