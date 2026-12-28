/-
  Assay - machine-checked cryptographic reference specifications
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/hatter6822/Orbcrypt/blob/main/LICENSE
-/

module
public import VCVio.OracleComp.QueryTracking.RandomOracle.Basic

/-!
# Triples for programs that keep a log

A program in `StateT L (OracleComp spec)` keeps a log of type `L` while it queries `spec`; run on
a handler for `spec` with state `S`, it changes both. `Assay.RandomOracle.LogTriple impl pre P
post` says that from every log and handler state satisfying `pre`, every outcome of `P`, with the
final log and handler state, satisfies `post`. The rules below compose such triples along a
program, so an invariant that ties the log to the handler state (such as a log that records the
queries a caching handler answered) is proved once per step.

## Main definitions

* `Assay.RandomOracle.LogTriple` — the triple.

## Main statements

* `Assay.RandomOracle.LogTriple.bind`, `LogTriple.pure`, `LogTriple.map` — sequencing.
* `Assay.RandomOracle.LogTriple.mono`, `LogTriple.frame`, `LogTriple.of_forall_eq` — weakening,
  the frame rule and fixing the starting log.
* `Assay.RandomOracle.LogTriple.forM` — a loop keeps an invariant that each step keeps.
-/

@[expose] public section

open OracleSpec OracleComp

namespace Assay.RandomOracle

section Triple

variable {ι L S : Type} {spec : OracleSpec ι} (impl : QueryImpl spec (StateT S ProbComp))

/-- **A triple for a program with a log**, run on a handler with state: from a log and a state
satisfying `pre`, every outcome, with its log and state, satisfies `post`. -/
def LogTriple {α : Type} (pre : L → S → Prop) (P : StateT L (OracleComp spec) α)
    (post : α → L → S → Prop) : Prop :=
  ∀ l s, pre l s → ∀ z ∈ support ((simulateQ impl (P.run l)).run s), post z.1.1 z.1.2 z.2

variable {impl}

/-- **Sequencing**: a triple for `P` into `mid`, and for each continuation from `mid` into
`post`, give a triple for `P >>= f`. -/
theorem LogTriple.bind {α β : Type} {pre : L → S → Prop} {P : StateT L (OracleComp spec) α}
    {mid : α → L → S → Prop} {f : α → StateT L (OracleComp spec) β}
    {post : β → L → S → Prop} (hP : LogTriple impl pre P mid)
    (hf : ∀ a, LogTriple impl (mid a) (f a) post) : LogTriple impl pre (P >>= f) post := by
  intro l s hpre z hz
  simp only [StateT.run_bind, simulateQ_bind, StateT.run_bind, mem_support_bind_iff] at hz
  obtain ⟨y, hy, hz⟩ := hz
  exact hf y.1.1 _ _ (hP l s hpre y hy) z hz

/-- A returned value satisfies `post` when `pre` implies it. -/
theorem LogTriple.pure {α : Type} {pre : L → S → Prop} {post : α → L → S → Prop} (a : α)
    (h : ∀ l s, pre l s → post a l s) : LogTriple impl pre (Pure.pure a) post := by
  intro l s hpre z hz
  simp only [StateT.run_pure, simulateQ_pure, StateT.run_pure, support_pure,
    Set.mem_singleton_iff] at hz
  subst hz
  exact h l s hpre

/-- **Weakening**: a stronger precondition and a weaker postcondition. -/
theorem LogTriple.mono {α : Type} {pre pre' : L → S → Prop} {P : StateT L (OracleComp spec) α}
    {post post' : α → L → S → Prop} (h : LogTriple impl pre P post)
    (hpre : ∀ l s, pre' l s → pre l s) (hpost : ∀ a l s, post a l s → post' a l s) :
    LogTriple impl pre' P post' :=
  fun l s h' z hz => hpost _ _ _ (h l s (hpre l s h') z hz)

/-- A mapped program satisfies `post` when the program satisfies it after the map. -/
theorem LogTriple.map {α β : Type} {pre : L → S → Prop} {P : StateT L (OracleComp spec) α}
    {post : β → L → S → Prop} (f : α → β) (h : LogTriple impl pre P fun a => post (f a)) :
    LogTriple impl pre (f <$> P) post := by
  rw [map_eq_bind_pure_comp]
  exact h.bind fun a => LogTriple.pure _ fun _ _ h => h

/-- A triple from triples at each fixed starting log. -/
theorem LogTriple.of_forall_eq {α : Type} {pre : L → S → Prop} {P : StateT L (OracleComp spec) α}
    {post : α → L → S → Prop} (h : ∀ l₀, LogTriple impl (fun l s => l = l₀ ∧ pre l s) P post) :
    LogTriple impl pre P post :=
  fun l s hp => h l l s ⟨rfl, hp⟩

/-- **The frame rule**: a proposition true before is true after. -/
theorem LogTriple.frame {α : Type} {pre : L → S → Prop} {P : StateT L (OracleComp spec) α}
    {post : α → L → S → Prop} (h : LogTriple impl pre P post) (C : Prop) :
    LogTriple impl (fun l s => pre l s ∧ C) P (fun a l s => post a l s ∧ C) :=
  fun l s hp z hz => ⟨h l s hp.1 z hz, hp.2⟩

/-- A loop over a list keeps an invariant that each step keeps. -/
theorem LogTriple.forM {β : Type} (xs : List β) {f : β → StateT L (OracleComp spec) Unit}
    {I : L → S → Prop} (h : ∀ b ∈ xs, LogTriple impl I (f b) fun _ => I) :
    LogTriple impl I (xs.forM f) fun _ => I := by
  induction xs with
  | nil => exact LogTriple.pure _ fun _ _ h => h
  | cons b xs ih =>
    change LogTriple impl I (f b >>= fun _ => xs.forM f) _
    exact (h b (List.mem_cons_self ..)).bind fun _ =>
      ih fun b hb => h b (List.mem_cons_of_mem _ hb)

end Triple

end Assay.RandomOracle
