/-
Copyright (c) 2026 Adam Hall. All rights reserved.
Released under the GNU General Public License v3.0 or later; see LICENSE.
Authors: Adam Hall
-/

module

public import Assay.RandomOracle.CmaUntilBad
public import VCVio.OracleComp.QueryTracking.SubSpec

/-!
# A chosen-message game whose signer is a program

When the signer answers each signing query by running a program `prog msg` of a world `progSpec`
against a handler `W` on the game's state, the adversary's run is one program of the oracles
`(unifSpec + hs) + progSpec`, run against `impl + W`: each signing query is replaced by the program,
and the log of signing queries is kept by the program (`inlineSigner`,
`run_simulateQ_cmaImplOn_inline`). Bounds for a single run of a handler, such as VCVio's hazard
bound under a query budget, then apply to the whole game.

## Main definitions

* `Assay.RandomOracle.inlineSigner` — signing queries replaced by the signer's program.

## Main statements

* `Assay.RandomOracle.run_simulateQ_cmaImplOn_inline` — the game is the inlined program's run.
* `Assay.RandomOracle.isQueryBoundP_inlineGame` — the inlined game's query bound: the forger's,
  the signer's per signing query, and the verifier's.
-/

@[expose] public section

open OracleComp OracleSpec

namespace Assay.RandomOracle

variable {ι ι' : Type} {hs : OracleSpec ι} {progSpec : OracleSpec ι'} {σ M S PK SK : Type}

/-- **Signing queries replaced by the signer's program**, the queries logged in the state. -/
def inlineSigner (prog : M → OracleComp progSpec S) :
    QueryImpl ((unifSpec + hs) + (M →ₒ S))
      (StateT (QueryLog (M →ₒ S)) (OracleComp ((unifSpec + hs) + progSpec))) where
  toFun
  | .inl t => liftM
      (query (spec := (unifSpec + hs) + progSpec) (.inl t) :
        OracleComp ((unifSpec + hs) + progSpec) _)
  | .inr msg => StateT.mk fun log =>
      (fun sig => (sig, log ++ [⟨msg, sig⟩])) <$>
        (liftM (prog msg) : OracleComp ((unifSpec + hs) + progSpec) S)

/-- An oracle query of the adversary passes through the inlined signer unchanged. -/
theorem inlineSigner_inl_run (prog : M → OracleComp progSpec S) (t : (unifSpec + hs).Domain)
    (log : QueryLog (M →ₒ S)) :
    ((inlineSigner (hs := hs) prog) (.inl t)).run log =
      (fun u => (u, log)) <$> (query (spec := (unifSpec + hs) + progSpec) (.inl t) :
        OracleComp ((unifSpec + hs) + progSpec) _) := by
  simp [inlineSigner]

/-- A signing query runs the signer's program and logs the message with its signature. -/
theorem inlineSigner_inr_run (prog : M → OracleComp progSpec S) (msg : M)
    (log : QueryLog (M →ₒ S)) :
    ((inlineSigner (hs := hs) prog) (.inr msg)).run log =
      (fun sig => (sig, log ++ [⟨msg, sig⟩])) <$>
        (liftM (prog msg) : OracleComp ((unifSpec + hs) + progSpec) S) := rfl

/-- An oracle query of the game goes to `impl` on the handler state; the log is kept. -/
theorem cmaImplOn_inl_run (impl : QueryImpl (unifSpec + hs) (StateT σ ProbComp))
    (signer : M → σ → ProbComp (S × σ)) (t : (unifSpec + hs).Domain) (s : CmaStateOn σ M S) :
    ((cmaImplOn impl signer) (.inl t)).run s = (fun z => (z.1, (z.2, s.2))) <$> (impl t).run s.1 :=
  rfl

/-- A signing query of the game runs the signer on the handler state and logs the result. -/
theorem cmaImplOn_inr_run (impl : QueryImpl (unifSpec + hs) (StateT σ ProbComp))
    (signer : M → σ → ProbComp (S × σ)) (msg : M) (s : CmaStateOn σ M S) :
    ((cmaImplOn impl signer) (.inr msg)).run s =
      (fun z => (z.1, (z.2, s.2 ++ [⟨msg, z.1⟩]))) <$> signer msg s.1 :=
  rfl

/-- **The game with a programmed signer is the run of the inlined adversary.** -/
theorem run_simulateQ_cmaImplOn_inline (impl : QueryImpl (unifSpec + hs) (StateT σ ProbComp))
    (W : QueryImpl progSpec (StateT σ ProbComp)) (prog : M → OracleComp progSpec S) {α : Type}
    (main : OracleComp ((unifSpec + hs) + (M →ₒ S)) α) (s : σ) (log : QueryLog (M →ₒ S)) :
    (simulateQ (cmaImplOn impl fun msg s => (simulateQ W (prog msg)).run s) main).run (s, log) =
      (fun z => (z.1.1, (z.2, z.1.2))) <$>
        (simulateQ (impl + W) ((simulateQ (inlineSigner prog) main).run log)).run s := by
  induction main using OracleComp.inductionOn generalizing s log with
  | pure a => simp
  | query_bind t k ih =>
    rcases t with t | msg
    · simp only [simulateQ_bind, simulateQ_query, StateT.run_bind, OracleQuery.cont_query,
        OracleQuery.input_query, id_map]
      rw [cmaImplOn_inl_run, inlineSigner_inl_run]
      simp [ih, map_bind, QueryImpl.add_apply_inl]
    · simp only [simulateQ_bind, simulateQ_query, StateT.run_bind, OracleQuery.cont_query,
        OracleQuery.input_query, id_map]
      rw [cmaImplOn_inr_run, inlineSigner_inr_run]
      simp [ih, map_bind, QueryImpl.simulateQ_add_liftM_right]

open scoped Classical in
/-- **The whole game as one program**: the inlined adversary, then the verifier on its forgery,
returning whether the forgery verifies on a message never signed. -/
noncomputable def inlineGame (verify : PK → M → S → OracleComp (unifSpec + hs) Bool)
    (main : PK → OracleComp ((unifSpec + hs) + (M →ₒ S)) (M × S))
    (prog : M → OracleComp progSpec S) (pk : PK) :
    OracleComp ((unifSpec + hs) + progSpec) Bool := do
  let z ← (simulateQ (inlineSigner prog) (main pk)).run []
  let v ← (liftM (verify pk z.1.1 z.1.2) : OracleComp ((unifSpec + hs) + progSpec) Bool)
  pure (!z.2.wasQueried z.1.1 && v)

/-- **The experiment with a programmed signer is a run of one program**, with the final state. -/
theorem cmaFinalOn_inline (impl : QueryImpl (unifSpec + hs) (StateT σ ProbComp))
    (W : QueryImpl progSpec (StateT σ ProbComp)) (init : σ) (keygen : ProbComp (PK × SK))
    (verify : PK → M → S → OracleComp (unifSpec + hs) Bool)
    (prog : PK → SK → M → OracleComp progSpec S)
    (main : PK → OracleComp ((unifSpec + hs) + (M →ₒ S)) (M × S)) :
    cmaFinalOn impl init keygen verify (fun pk sk msg s => (simulateQ W (prog pk sk msg)).run s)
        main = (do
      let k ← keygen
      (simulateQ (impl + W) (inlineGame verify main (prog k.1 k.2) k.1)).run init) := by
  simp only [cmaFinalOn, inlineGame, run_simulateQ_cmaImplOn_inline, simulateQ_bind,
    StateT.run_bind, QueryImpl.simulateQ_add_liftM_left, bind_map_left, simulateQ_pure,
    StateT.run_pure]


/-- **The inlined adversary's queries**: its own queries satisfying `P`, and at most `N` queries
satisfying `Q` for each signing query. -/
theorem isQueryBoundP_run_inlineSigner (prog : M → OracleComp progSpec S)
    {P : (unifSpec + hs).Domain → Bool} {Q : ι' → Bool} {N : ℕ}
    (hprog : ∀ msg, IsQueryBoundP (prog msg) (fun t => Q t = true) N) :
    ∀ {α : Type} (oa : OracleComp ((unifSpec + hs) + (M →ₒ S)) α) {q₁ qS : ℕ},
      IsQueryBoundP oa (fun t => Sum.elim P (fun _ => false) t = true) q₁ →
      IsQueryBoundP oa (fun t => t.isRight = true) qS → ∀ log : QueryLog (M →ₒ S),
      IsQueryBoundP ((simulateQ (inlineSigner prog) oa).run log)
        (fun t => Sum.elim P Q t = true) (q₁ + qS * N) := by
  intro α oa
  induction oa using OracleComp.inductionOn with
  | pure a => intro _ _ _ _ _; trivial
  | query_bind t k ih =>
    intro q₁ qS h₁ hS log
    rw [isQueryBoundP_query_bind_iff] at h₁ hS
    simp only [simulateQ_bind, simulateQ_query, StateT.run_bind, OracleQuery.cont_query,
      OracleQuery.input_query, id_map]
    rcases t with t | msg
    · rw [inlineSigner_inl_run, bind_map_left]
      refine (isQueryBoundP_query_bind_iff _ _ _ _).2 ⟨?_, fun u => ?_⟩
      · rcases h₁.1 with h | h
        · exact Or.inl (by simpa using h)
        · exact Or.inr (by omega)
      · have := ih u (h₁.2 u) (hS.2 u) log
        by_cases hp : P t = true
        · have hq := h₁.1.resolve_left (by simpa using hp)
          simp only [Sum.elim_inl, hp, ↓reduceIte, Sum.isRight_inl, Bool.false_eq_true] at this ⊢
          exact this.mono (by
            obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_lt hq
            omega)
        · simp only [Sum.elim_inl, hp, ↓reduceIte, Sum.isRight_inl, Bool.false_eq_true] at this ⊢
          simpa using this
    · rw [inlineSigner_inr_run, bind_map_left]
      have hqS := hS.1.resolve_left (by simp)
      refine (isQueryBoundP_bind (IsQueryBoundP.liftComp_subSpec (fun _ => Iff.rfl) (hprog msg))
        fun z _ => ih z (by simpa using h₁.2 z) (by simpa using hS.2 z) _).mono ?_
      obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_lt hqS
      simp only [Nat.add_sub_cancel]
      nlinarith

/-- **The inlined game's queries**: the adversary's own queries satisfying `P`, at most `N`
queries satisfying `Q` for each of its at most `qS` signing queries, and the verifier's. -/
theorem isQueryBoundP_inlineGame (verify : PK → M → S → OracleComp (unifSpec + hs) Bool)
    (main : PK → OracleComp ((unifSpec + hs) + (M →ₒ S)) (M × S))
    (prog : M → OracleComp progSpec S) (pk : PK) {P : (unifSpec + hs).Domain → Bool}
    {Q : ι' → Bool} {q₁ qS N v : ℕ}
    (h₁ : IsQueryBoundP (main pk) (fun t => Sum.elim P (fun _ => false) t = true) q₁)
    (hmain : IsQueryBoundP (main pk) (fun t => t.isRight = true) qS)
    (hprog : ∀ msg, IsQueryBoundP (prog msg) (fun t => Q t = true) N)
    (hverify : ∀ msg sig, IsQueryBoundP (verify pk msg sig) (fun t => P t = true) v) :
    IsQueryBoundP (inlineGame verify main prog pk)
      (fun t => Sum.elim P Q t = true) (q₁ + qS * N + v) := by
  unfold inlineGame
  exact isQueryBoundP_bind (isQueryBoundP_run_inlineSigner prog hprog _ h₁ hmain [])
    fun z _ => (isQueryBoundP_bind (IsQueryBoundP.liftComp_subSpec (fun _ => Iff.rfl)
      (hverify z.1.1 z.1.2)) fun _ _ => isQueryBoundP_pure _ _ 0)

end Assay.RandomOracle
