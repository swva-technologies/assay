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
# Raw challenges and a coarser statement

A Fiat–Shamir signature reads each challenge out of a hash output: the output has a fixed number
of bytes, and the protocol's challenge is what the verifier parses from them (some bits of it,
a matrix, field elements). It may also hash less than the protocol's statement into its first
challenge: a scheme that hashes the message only at the last round fixes its first challenges
from the public key alone.

`KnowledgeExtractionFamily.reparse games g C f` is the protocol whose statements are those of a
type `S`, read into the protocol's statements by `g`, and whose challenges are raw values in
`C round`, parsed by `f round`. Its contexts hold the statement, the protocol's context for
`g` of it, and the raw challenges so far; extending a context extends the protocol's context with
the parsed challenge. The doomed sets, the extractor and the verifier are the protocol's. When a
uniform raw challenge parses to a uniform challenge, the conditions keep their errors
(`extensionalConditions_reparse`), and an extended context determines its raw challenge
(`extend_injective_reparse`).

## Main definitions

* `RoundByRound.KnowledgeExtractionFamily.reparse` — the protocol with raw challenges and
  statements read through a map.

## Main results

* `RoundByRound.KnowledgeExtractionFamily.extensionalConditions_reparse` — the conditions, with
  the same errors.
* `RoundByRound.KnowledgeExtractionFamily.extend_injective_reparse` — an extended context
  determines its raw challenge.
-/

@[expose] public section

open scoped ENNReal

namespace RoundByRound.KnowledgeExtractionFamily

variable {rounds : ℕ} (games : KnowledgeExtractionFamily rounds) {S : Type}
  (g : S → games.Statement) (C : Fin rounds → Type) [∀ round, SampleableType (C round)]
  (f : (round : Fin rounds) → C round → games.Challenge round)

/-- A context of the reparsed protocol: a statement, a context of the protocol at the statement
`g` reads it as, and the raw challenges so far, newest first. -/
def ReparseContext (stage : Fin (rounds + 1)) : Type :=
  {x : S × games.Context stage × List (Σ round, C round) // games.statement stage x.2.1 = g x.1}

/-- **The protocol with raw challenges and a coarser statement.** -/
def reparse : KnowledgeExtractionFamily rounds where
  Statement := S
  Witness := games.Witness
  Context := games.ReparseContext g C
  Message := games.Message
  Challenge := C
  FinalMessage := games.FinalMessage
  challengeSampleable := inferInstance
  statement _ x := x.1.1
  initialContext s := ⟨(s, games.initialContext (g s), []), games.statement_initial (g s)⟩
  extend round x message c := ⟨(x.1.1, games.extend round x.1.2.1 message (f round c),
    ⟨round, c⟩ :: x.1.2.2), (games.statement_extend _ _ _ _).trans x.2⟩
  statement_initial _ := rfl
  statement_extend _ _ _ _ := rfl
  doomed stage x := games.doomed stage x.1.2.1
  extract round x message := games.extract round x.1.2.1 message
  relation s w := games.relation (g s) w
  rejects x message := games.rejects x.1.2.1 message

variable {g C f}

/-- **Reparsing keeps the round-by-round conditions.** If every event of a parsed uniform raw
challenge has the probability it has for the protocol's challenge, the reparsed protocol meets
the extensional conditions with the protocol's errors. -/
theorem extensionalConditions_reparse {error : Fin rounds → ℝ≥0∞}
    (h : games.ExtensionalConditions error)
    (hf : ∀ round (E : games.Challenge round → Prop),
      Pr{let c ← ($ᵗ C round : ProbComp (C round))}[E (f round c)] =
        Pr{let c ← games.sampleChallenge round}[E c]) :
    (games.reparse g C f).ExtensionalConditions error := by
  -- Each clause is the protocol's at the inner context; the escape probabilities agree by `hf`.
  obtain ⟨hinit, hterm, hext⟩ := h
  refine ⟨fun s => hinit (g s), fun x m hd => hterm x.1.2.1 m hd,
    fun round x message hd hlt => ?_⟩
  have := hext round x.1.2.1 message hd (by
    rw [← hf round fun c => games.escapeEvent round x.1.2.1 message c]
    exact hlt)
  change games.relation (g x.1.1) _
  rw [← x.2]
  exact this

/-- **An extended reparsed context determines its raw challenge.** -/
theorem extend_injective_reparse :
    ∀ round context message challenge context' message' challenge',
      (games.reparse g C f).extend round context message challenge =
        (games.reparse g C f).extend round context' message' challenge' →
          challenge = challenge' := by
  intro round context message challenge context' message' challenge' h
  have h' := congrArg (fun x : (games.reparse g C f).Context round.succ => x.1.2.2.head?) h
  simp only [reparse, List.head?_cons, Option.some.injEq] at h'
  exact eq_of_heq (Sigma.mk.inj h').2

end RoundByRound.KnowledgeExtractionFamily
