/-
Copyright (c) 2026 Adam Hall. All rights reserved.
Released under the GNU General Public License v3.0 or later; see LICENSE.
Authors: Adam Hall
-/

module

public import Assay.RandomOracle.StatefulCma
public import VCVio.ProgramLogic.Relational.SimulateQ.UntilBadCoupling

/-!
# The chosen-message game on two handlers, identical until a bad event

Two chosen-message games `cmaExperimentOn impl₁ init₁ … signer₁` and
`cmaExperimentOn impl₂ init₂ … signer₂` on handlers with different states. When a relation
`R` between the states holds at the start, and every oracle query and every signing query keeps
it (with equal answers) unless the first game's state turns bad, the second game's winning
probability is at most the first's plus the probability that the first game ends in a bad state,
counting the verifier's queries (`prEvent_cmaExperimentOn_le_add_bad`). Badness must persist.

## Main definitions

* `Assay.RandomOracle.KeepsBad` — a stateful computation keeps a bad state bad.
* `Assay.RandomOracle.CoupledUntilBad` — two stateful computations coupled until a bad state.
* `Assay.RandomOracle.cmaFinalOn` — the chosen-message experiment with its final handler state.

## Main statements

* `Assay.RandomOracle.relTriple_bind_until_bad` — a bind coupled up to a persistent bad event.
* `Assay.RandomOracle.CoupledUntilBad.bind` — the coupling is closed under bind; draws, state
  updates and simulated runs coupled query by query are coupled.
* `Assay.RandomOracle.relTriple_cmaImplOn_until_bad` — one query of the game, coupled.
* `Assay.RandomOracle.inv_of_mem_support_cmaFinalOn` — an invariant of the handler and the signer
  holds at the end of the experiment.
* `Assay.RandomOracle.prEvent_cmaExperimentOn_le_add_bad` — the experiments, up to the bad event.
-/

@[expose] public section

open OracleComp OracleSpec ENNReal
open OracleComp.ProgramLogic OracleComp.ProgramLogic.Relational

namespace Assay.RandomOracle

/-- **A coupling stays on the second computation's support**: its postcondition can be
strengthened by the second output's possibility. -/
theorem relTriple_post_mem_support {α β : Type} {oa : ProbComp α} {ob : ProbComp β}
    {R : RelPost α β} (h : RelTriple oa ob R) :
    RelTriple oa ob (fun a b => R a b ∧ b ∈ support ob) := by
  let : MeasurableSpace α := ⊤
  let : MeasurableSpace β := ⊤
  obtain ⟨c, hc⟩ := relTriple_iff_relWP.1 h
  exact relTriple_iff_relWP.2 ⟨c, by
    filter_upwards [hc, ae_mem_support_prod c] with z h1 h2 using ⟨h1, h2.2⟩⟩

/-- **A bind coupled up to a bad event.** If the first steps are coupled up to `bad₁`, the
continuations are coupled up to `bad₂` from related outputs, and the first continuation keeps
`bad₂` from a `bad₁` output, the binds are coupled up to `bad₂`. -/
theorem relTriple_bind_until_bad {α β γ δ : Type}
    {ma : ProbComp α} {mb : ProbComp β} {f : α → ProbComp γ} {g : β → ProbComp δ}
    {bad₁ : α → Prop} {S : α → β → Prop} {bad₂ : γ → Prop}
    {T : γ → δ → Prop} (h : RelTriple ma mb (fun x y => bad₁ x ∨ S x y))
    (hfg : ∀ x y, S x y → RelTriple (f x) (g y) (fun u v => bad₂ u ∨ T u v))
    (hmono : ∀ x, bad₁ x → ∀ u ∈ support (f x), bad₂ u) :
    RelTriple (ma >>= f) (mb >>= g) (fun u v => bad₂ u ∨ T u v) :=
  relTriple_bind h fun x y (hxy : bad₁ x ∨ S x y) => hxy.elim
    (fun hb => relTriple_post_mono
      (relTriple_prod (P := bad₂) (Q := fun _ => True) (hmono x hb) fun _ _ => trivial)
      fun _ _ h => Or.inl h.1)
    (hfg x y)

/-! ## Stateful computations coupled until a bad state -/

section Stateful

variable {σ σ₁ σ₂ α β : Type}

/-- A stateful computation keeps a bad state bad. -/
def KeepsBad (bad : σ → Prop) (mx : StateT σ ProbComp α) : Prop :=
  ∀ s, bad s → ∀ z ∈ support (mx.run s), bad z.2

/-- **Two stateful computations coupled until a bad state**: the first keeps a bad state bad,
and from states related by `R`, the first not bad, their runs have equal outputs and related
states unless the first ends bad. -/
def CoupledUntilBad (R : σ₁ → σ₂ → Prop) (bad : σ₁ → Prop) (mx : StateT σ₁ ProbComp α)
    (my : StateT σ₂ ProbComp α) : Prop :=
  KeepsBad bad mx ∧ ∀ s₁ s₂, R s₁ s₂ → ¬bad s₁ → RelTriple (mx.run s₁) (my.run s₂)
    (fun z₁ z₂ => bad z₁.2 ∨ (z₁.1 = z₂.1 ∧ R z₁.2 z₂.2))

/-- The runs of coupled computations, from related states with the first not bad. -/
theorem CoupledUntilBad.run {R : σ₁ → σ₂ → Prop} {bad : σ₁ → Prop}
    {mx : StateT σ₁ ProbComp α} {my : StateT σ₂ ProbComp α} (h : CoupledUntilBad R bad mx my)
    (s₁ : σ₁) (s₂ : σ₂) (hR : R s₁ s₂) (hb : ¬bad s₁) :
    RelTriple (mx.run s₁) (my.run s₂) (fun z₁ z₂ => bad z₁.2 ∨ (z₁.1 = z₂.1 ∧ R z₁.2 z₂.2)) :=
  h.2 s₁ s₂ hR hb

/-- Keeping a bad state bad is closed under bind. -/
theorem KeepsBad.bind {bad : σ → Prop} {mx : StateT σ ProbComp α} {f : α → StateT σ ProbComp β}
    (hx : KeepsBad bad mx) (hf : ∀ a, KeepsBad bad (f a)) : KeepsBad bad (mx >>= f) := by
  intro s hs z hz
  simp only [StateT.run_bind, support_bind, Set.mem_iUnion] at hz
  obtain ⟨w, hw, hz⟩ := hz
  exact hf w.1 w.2 (hx s hs w hw) z hz

/-- **Coupling until a bad state is closed under bind.** -/
theorem CoupledUntilBad.bind {R : σ₁ → σ₂ → Prop} {bad : σ₁ → Prop}
    {mx : StateT σ₁ ProbComp α} {my : StateT σ₂ ProbComp α}
    {f : α → StateT σ₁ ProbComp β} {g : α → StateT σ₂ ProbComp β}
    (hx : CoupledUntilBad R bad mx my) (hf : ∀ a, CoupledUntilBad R bad (f a) (g a)) :
    CoupledUntilBad R bad (mx >>= f) (my >>= g) := by
  refine ⟨hx.1.bind fun a => (hf a).1, fun s₁ s₂ hR hb => ?_⟩
  simp only [StateT.run_bind]
  refine relTriple_bind_until_bad (bad₁ := fun z => bad z.2)
    (S := fun z₁ z₂ => z₁.1 = z₂.1 ∧ R z₁.2 z₂.2) (hx.2 s₁ s₂ hR hb) ?_
    fun z hz => (hf z.1).1 z.2 hz
  rintro z₁ z₂ ⟨h₁, h₂⟩
  rw [← h₁]
  by_cases hb' : bad z₁.2
  · exact relTriple_post_mono
      (relTriple_prod (P := fun u => bad u.2) (Q := fun _ => True) ((hf z₁.1).1 z₁.2 hb')
        fun _ _ => trivial) fun _ _ h => Or.inl h.1
  · exact (hf z₁.1).2 z₁.2 z₂.2 h₂ hb'

/-- `pure` is coupled with itself. -/
theorem coupledUntilBad_pure (R : σ₁ → σ₂ → Prop) (bad : σ₁ → Prop) (a : α) :
    CoupledUntilBad R bad (pure a) (pure a) :=
  ⟨fun s hs z hz => by simp_all, fun _ _ hR _ => by
    simp only [StateT.run_pure]
    exact relTriple_pure_pure (Or.inr ⟨rfl, hR⟩)⟩

/-- A lifted draw is coupled with itself. -/
theorem coupledUntilBad_liftM (R : σ₁ → σ₂ → Prop) (bad : σ₁ → Prop) (X : ProbComp α) :
    CoupledUntilBad R bad (liftM X) (liftM X) := by
  refine ⟨fun s hs z hz => ?_, fun s₁ s₂ hR _ => ?_⟩
  · simp only [liftM, monadLift, MonadLift.monadLift, StateT.run_lift, support_bind, support_pure,
      Set.mem_iUnion, Set.mem_singleton_iff] at hz
    obtain ⟨_, -, rfl⟩ := hz
    exact hs
  · simp only [liftM, monadLift, MonadLift.monadLift, StateT.run_lift]
    exact relTriple_bind (relTriple_refl X) fun a b (h : a = b) =>
      relTriple_pure_pure (Or.inr ⟨h, hR⟩)

/-- State updates that keep `R` and keep a bad state bad are coupled. -/
theorem coupledUntilBad_modify {R : σ₁ → σ₂ → Prop} {bad : σ₁ → Prop} (f₁ : σ₁ → σ₁)
    (f₂ : σ₂ → σ₂) (hR : ∀ s₁ s₂, R s₁ s₂ → R (f₁ s₁) (f₂ s₂)) (hbad : ∀ s, bad s → bad (f₁ s)) :
    CoupledUntilBad R bad (modify f₁) (modify f₂) := by
  refine ⟨fun s hs z hz => ?_, fun s₁ s₂ h _ => ?_⟩
  · simp only [StateT.run_modify, support_pure, Set.mem_singleton_iff] at hz
    subst hz
    exact hbad s hs
  · simp only [StateT.run_modify]
    exact relTriple_pure_pure (Or.inr ⟨trivial, hR s₁ s₂ h⟩)

/-- **Simulated runs coupled query by query are coupled until the bad state.** -/
theorem coupledUntilBad_simulateQ {ι' : Type} {spec : OracleSpec ι'}
    (impl₁ : QueryImpl spec (StateT σ₁ ProbComp)) (impl₂ : QueryImpl spec (StateT σ₂ ProbComp))
    (R : σ₁ → σ₂ → Prop) (bad : σ₁ → Prop)
    (himpl : ∀ t s₁ s₂, R s₁ s₂ → ¬bad s₁ → RelTriple ((impl₁ t).run s₁) ((impl₂ t).run s₂)
      (fun p₁ p₂ => bad p₁.2 ∨ (p₁.1 = p₂.1 ∧ R p₁.2 p₂.2)))
    (hmono : ∀ t s, bad s → ∀ z ∈ support ((impl₁ t).run s), bad z.2) (oa : OracleComp spec α) :
    CoupledUntilBad R bad (simulateQ impl₁ oa) (simulateQ impl₂ oa) :=
  ⟨fun s hs z hz => OracleComp.simulateQ_run_preservesInv impl₁ bad
      (fun t s hs w hw => hmono t s hs w hw) oa s hs z hz,
    fun s₁ s₂ hR _ => relTriple_simulateQ_run_until_bad impl₁ impl₂ R bad oa himpl hmono s₁ s₂
      (Or.inr hR)⟩

/-- **One handler beside two, coupled until a bad state of the second's**: queries to `O` are
answered alike on equal states, queries to the right as `W₁` and `W₂` are coupled. -/
theorem coupledUntilBad_parallelStateT_right {τ ι₁ ι₂ : Type} {spec₁ : OracleSpec ι₁}
    {spec₂ : OracleSpec ι₂} (O : QueryImpl spec₁ (StateT τ ProbComp))
    (W₁ : QueryImpl spec₂ (StateT σ₁ ProbComp)) (W₂ : QueryImpl spec₂ (StateT σ₂ ProbComp))
    (R : σ₁ → σ₂ → Prop) (bad : σ₁ → Prop)
    (hW : ∀ t s₁ s₂, R s₁ s₂ → ¬bad s₁ → RelTriple ((W₁ t).run s₁) ((W₂ t).run s₂)
      (fun p₁ p₂ => bad p₁.2 ∨ (p₁.1 = p₂.1 ∧ R p₁.2 p₂.2)))
    (hmono : ∀ t s, bad s → ∀ z ∈ support ((W₁ t).run s), bad z.2)
    (oa : OracleComp (spec₁ + spec₂) α) :
    CoupledUntilBad (fun u v => u.1 = v.1 ∧ R u.2 v.2) (fun u => bad u.2)
      (simulateQ (O.parallelStateT W₁) oa) (simulateQ (O.parallelStateT W₂) oa) := by
  refine coupledUntilBad_simulateQ _ _ _ _ (fun t u v hR hb => ?_) (fun t u hb z hz => ?_) oa
  · obtain ⟨h1, h2⟩ := hR
    rcases t with t | t
    · simp only [QueryImpl.parallelStateT, StateT.run_mk, h1]
      refine relTriple_map (relTriple_post_mono (relTriple_refl _) ?_)
      rintro z w rfl
      exact Or.inr ⟨rfl, rfl, h2⟩
    · simp only [QueryImpl.parallelStateT, StateT.run_mk, h1]
      refine relTriple_map (relTriple_post_mono (hW t u.2 v.2 h2 hb) ?_)
      rintro z w (h | ⟨he, hR'⟩)
      · exact Or.inl h
      · exact Or.inr ⟨he, rfl, hR'⟩
  · rcases t with t | t <;>
      simp only [QueryImpl.parallelStateT, StateT.run_mk, support_map, Set.mem_image] at hz <;>
      obtain ⟨w, hw, rfl⟩ := hz
    · exact hb
    · exact hmono t u.2 hb w hw

end Stateful

variable {ι : Type} {hs : OracleSpec ι} {σ₁ σ₂ M PK SK S : Type}

open scoped Classical in
/-- **The chosen-message experiment with its final state**: the experiment's verdict and the
handler's state after the verifier's queries. -/
noncomputable def cmaFinalOn {σ : Type} (impl : QueryImpl (unifSpec + hs) (StateT σ ProbComp))
    (init : σ) (keygen : ProbComp (PK × SK))
    (verify : PK → M → S → OracleComp (unifSpec + hs) Bool)
    (signer : PK → SK → M → σ → ProbComp (S × σ))
    (main : PK → OracleComp ((unifSpec + hs) + (M →ₒ S)) (M × S)) : ProbComp (Bool × σ) := do
  let (pk, sk) ← keygen
  let z ← (simulateQ (cmaImplOn impl (signer pk sk)) (main pk)).run (init, [])
  let v ← (simulateQ impl (verify pk z.1.1 z.1.2)).run z.2.1
  return (!z.2.2.wasQueried z.1.1 && v.1, v.2)

open scoped Classical in
/-- The experiment is the verdict of `cmaFinalOn`. -/
theorem cmaExperimentOn_eq_map_cmaFinalOn {σ : Type}
    (impl : QueryImpl (unifSpec + hs) (StateT σ ProbComp)) (init : σ)
    (keygen : ProbComp (PK × SK)) (verify : PK → M → S → OracleComp (unifSpec + hs) Bool)
    (signer : PK → SK → M → σ → ProbComp (S × σ))
    (main : PK → OracleComp ((unifSpec + hs) + (M →ₒ S)) (M × S)) :
    cmaExperimentOn impl init keygen verify signer main =
      Prod.fst <$> cmaFinalOn impl init keygen verify signer main := by
  simp [cmaExperimentOn, cmaFinalOn, StateT.run'_eq, map_bind]

open scoped Classical in
/-- The experiment wins exactly when `cmaFinalOn`'s verdict is `true`. -/
theorem prEvent_cmaExperimentOn_eq {σ : Type}
    (impl : QueryImpl (unifSpec + hs) (StateT σ ProbComp)) (init : σ)
    (keygen : ProbComp (PK × SK)) (verify : PK → M → S → OracleComp (unifSpec + hs) Bool)
    (signer : PK → SK → M → σ → ProbComp (S × σ))
    (main : PK → OracleComp ((unifSpec + hs) + (M →ₒ S)) (M × S)) :
    Pr{let b ← cmaExperimentOn impl init keygen verify signer main}[b = true] =
      Pr{let z ← cmaFinalOn impl init keygen verify signer main}[z.1 = true] := by
  rw [cmaExperimentOn_eq_map_cmaFinalOn]
  exact prEvent_map _ _ _

/-- **One query of two chosen-message games, coupled up to a bad state**: oracle queries as the
handlers are coupled, signing queries as the signers are, and the logs stay equal. -/
theorem relTriple_cmaImplOn_until_bad (impl₁ : QueryImpl (unifSpec + hs) (StateT σ₁ ProbComp))
    (impl₂ : QueryImpl (unifSpec + hs) (StateT σ₂ ProbComp))
    (signer₁ : M → σ₁ → ProbComp (S × σ₁)) (signer₂ : M → σ₂ → ProbComp (S × σ₂))
    (R : σ₁ → σ₂ → Prop) (bad : σ₁ → Prop)
    (himpl : ∀ t s₁ s₂, R s₁ s₂ → ¬bad s₁ → RelTriple ((impl₁ t).run s₁) ((impl₂ t).run s₂)
      (fun p₁ p₂ => bad p₁.2 ∨ (p₁.1 = p₂.1 ∧ R p₁.2 p₂.2)))
    (hsign : ∀ msg s₁ s₂, R s₁ s₂ → ¬bad s₁ → RelTriple (signer₁ msg s₁) (signer₂ msg s₂)
      (fun p₁ p₂ => bad p₁.2 ∨ (p₁.1 = p₂.1 ∧ R p₁.2 p₂.2)))
    (t : ((unifSpec + hs) + (M →ₒ S)).Domain) (s₁ : CmaStateOn σ₁ M S)
    (s₂ : CmaStateOn σ₂ M S) (hR : R s₁.1 s₂.1 ∧ s₁.2 = s₂.2) (hb : ¬bad s₁.1) :
    RelTriple (((cmaImplOn impl₁ signer₁) t).run s₁) (((cmaImplOn impl₂ signer₂) t).run s₂)
      (fun p₁ p₂ => bad p₁.2.1 ∨ (p₁.1 = p₂.1 ∧ (R p₁.2.1 p₂.2.1 ∧ p₁.2.2 = p₂.2.2))) := by
  -- Each side maps the coupled step of its handler or signer.
  rcases t with t | msg
  · refine relTriple_map (relTriple_post_mono (himpl t s₁.1 s₂.1 hR.1 hb) ?_)
    rintro p₁ p₂ (h | ⟨h₁, h₂⟩)
    · exact Or.inl h
    · exact Or.inr ⟨h₁, h₂, hR.2⟩
  · refine relTriple_map (relTriple_post_mono (hsign msg s₁.1 s₂.1 hR.1 hb) ?_)
    rintro p₁ p₂ (h | ⟨h₁, h₂⟩)
    · exact Or.inl h
    · exact Or.inr ⟨h₁, h₂, by simp [hR.2, h₁]⟩

open scoped Classical in
/-- **Two chosen-message games, coupled up to a bad state**: the final runs, verifier included,
have equal verdicts unless the first ends in a bad state. -/
theorem relTriple_cmaFinalOn_until_bad (impl₁ : QueryImpl (unifSpec + hs) (StateT σ₁ ProbComp))
    (impl₂ : QueryImpl (unifSpec + hs) (StateT σ₂ ProbComp)) (init₁ : σ₁) (init₂ : σ₂)
    (keygen : ProbComp (PK × SK)) (verify : PK → M → S → OracleComp (unifSpec + hs) Bool)
    (signer₁ : PK → SK → M → σ₁ → ProbComp (S × σ₁))
    (signer₂ : PK → SK → M → σ₂ → ProbComp (S × σ₂))
    (main : PK → OracleComp ((unifSpec + hs) + (M →ₒ S)) (M × S))
    (R : σ₁ → σ₂ → Prop) (bad : σ₁ → Prop) (hinit : R init₁ init₂)
    (himpl : ∀ t s₁ s₂, R s₁ s₂ → ¬bad s₁ → RelTriple ((impl₁ t).run s₁) ((impl₂ t).run s₂)
      (fun p₁ p₂ => bad p₁.2 ∨ (p₁.1 = p₂.1 ∧ R p₁.2 p₂.2)))
    (hsign : ∀ pk sk msg s₁ s₂, R s₁ s₂ → ¬bad s₁ →
      RelTriple (signer₁ pk sk msg s₁) (signer₂ pk sk msg s₂)
        (fun p₁ p₂ => bad p₁.2 ∨ (p₁.1 = p₂.1 ∧ R p₁.2 p₂.2)))
    (hmonoImpl : ∀ t s, bad s → ∀ z ∈ support ((impl₁ t).run s), bad z.2)
    (hmonoSign : ∀ pk sk msg s, bad s → ∀ z ∈ support (signer₁ pk sk msg s), bad z.2) :
    RelTriple (cmaFinalOn impl₁ init₁ keygen verify signer₁ main)
      (cmaFinalOn impl₂ init₂ keygen verify signer₂ main)
      (fun u v => bad u.2 ∨ (u.1 = v.1 ∧ R u.2 v.2)) := by
  -- The same keys; the game's run up to a bad state; then the verifier's run.
  refine relTriple_bind (relTriple_refl keygen) fun kp kp' (hk : kp = kp') => ?_
  subst hk
  refine relTriple_bind_until_bad (bad₁ := fun z => bad z.2.1)
    (S := fun z₁ z₂ => z₁.1 = z₂.1 ∧ (R z₁.2.1 z₂.2.1 ∧ z₁.2.2 = z₂.2.2)) ?_ ?_ ?_
  · refine relTriple_simulateQ_run_until_bad (cmaImplOn impl₁ (signer₁ kp.1 kp.2))
      (cmaImplOn impl₂ (signer₂ kp.1 kp.2)) (fun s₁ s₂ => R s₁.1 s₂.1 ∧ s₁.2 = s₂.2)
      (fun s => bad s.1) _ (fun t s₁ s₂ hR hb => relTriple_cmaImplOn_until_bad impl₁ impl₂
        (signer₁ kp.1 kp.2) (signer₂ kp.1 kp.2) R bad himpl (hsign kp.1 kp.2) t s₁ s₂ hR hb)
      ?_ _ _ (Or.inr ⟨hinit, rfl⟩)
    rintro (t | msg) s hb z hz
    · simp only [cmaImplOn, QueryImpl.add_apply_inl, cmaOracleImplOn, StateT.run_mk,
        support_map, Set.mem_image] at hz
      obtain ⟨w, hw, rfl⟩ := hz
      exact hmonoImpl t s.1 hb w hw
    · simp only [cmaImplOn, QueryImpl.add_apply_inr, cmaSignImplOn, StateT.run_mk,
        support_map, Set.mem_image] at hz
      obtain ⟨w, hw, rfl⟩ := hz
      exact hmonoSign kp.1 kp.2 msg s.1 hb w hw
  · rintro z₁ z₂ ⟨h₁, h₂, h₃⟩
    rw [h₁, h₃]
    refine relTriple_bind_until_bad (bad₁ := fun v => bad v.2)
      (S := fun v₁ v₂ => v₁.1 = v₂.1 ∧ R v₁.2 v₂.2)
      (relTriple_simulateQ_run_until_bad impl₁ impl₂ R bad _ himpl hmonoImpl _ _ (Or.inr h₂))
      (fun v₁ v₂ hv => relTriple_pure_pure (Or.inr ⟨by simp [hv.1], hv.2⟩)) fun v hv u hu => ?_
    simp only [support_pure, Set.mem_singleton_iff] at hu
    subst hu
    exact hv
  · intro z hz u hu
    simp only [support_bind, Set.mem_iUnion, support_pure, Set.mem_singleton_iff] at hu
    obtain ⟨v, hv, rfl⟩ := hu
    exact OracleComp.simulateQ_run_preservesInv impl₁ bad
      (fun t s hs w hw => hmonoImpl t s hs w hw) _ _ hz v hv

open scoped Classical in
/-- **An invariant of the handler and the signer holds at the end** of the experiment, after the
verifier's queries. -/
theorem inv_of_mem_support_cmaFinalOn {σ : Type}
    (impl : QueryImpl (unifSpec + hs) (StateT σ ProbComp)) (init : σ)
    (keygen : ProbComp (PK × SK)) (verify : PK → M → S → OracleComp (unifSpec + hs) Bool)
    (signer : PK → SK → M → σ → ProbComp (S × σ))
    (main : PK → OracleComp ((unifSpec + hs) + (M →ₒ S)) (M × S)) (inv : σ → Prop)
    (hinit : inv init) (himpl : ∀ t s, inv s → ∀ z ∈ support ((impl t).run s), inv z.2)
    (hsign : ∀ pk sk msg s, inv s → ∀ z ∈ support (signer pk sk msg s), inv z.2)
    {z : Bool × σ} (hz : z ∈ support (cmaFinalOn impl init keygen verify signer main)) :
    inv z.2 := by
  simp only [cmaFinalOn, support_bind, Set.mem_iUnion, support_pure,
    Set.mem_singleton_iff] at hz
  obtain ⟨kp, -, w, hw, v, hv, rfl⟩ := hz
  have hw' : inv w.2.1 := OracleComp.simulateQ_run_preservesInv
    (cmaImplOn impl (signer kp.1 kp.2)) (fun s => inv s.1) (fun t s hs y hy => by
      rcases t with t | msg
      · simp only [cmaImplOn, QueryImpl.add_apply_inl, cmaOracleImplOn, StateT.run_mk,
          support_map, Set.mem_image] at hy
        obtain ⟨y', hy', rfl⟩ := hy
        exact himpl t s.1 hs y' hy'
      · simp only [cmaImplOn, QueryImpl.add_apply_inr, cmaSignImplOn, StateT.run_mk,
          support_map, Set.mem_image] at hy
        obtain ⟨y', hy', rfl⟩ := hy
        exact hsign kp.1 kp.2 msg s.1 hs y' hy') _ _ hinit w hw
  exact OracleComp.simulateQ_run_preservesInv impl inv (fun t s hs y hy => himpl t s hs y hy)
    _ _ hw' v hv

open scoped Classical in
/-- **Two chosen-message games, identical until a bad state, for any event of the final runs**:
an event of the second game's verdict and final state is at most the probability that the first
game's final run satisfies a matching event or ends bad. -/
theorem prEvent_cmaFinalOn_le_or_bad
    (impl₁ : QueryImpl (unifSpec + hs) (StateT σ₁ ProbComp))
    (impl₂ : QueryImpl (unifSpec + hs) (StateT σ₂ ProbComp)) (init₁ : σ₁) (init₂ : σ₂)
    (keygen : ProbComp (PK × SK)) (verify : PK → M → S → OracleComp (unifSpec + hs) Bool)
    (signer₁ : PK → SK → M → σ₁ → ProbComp (S × σ₁))
    (signer₂ : PK → SK → M → σ₂ → ProbComp (S × σ₂))
    (main : PK → OracleComp ((unifSpec + hs) + (M →ₒ S)) (M × S))
    (R : σ₁ → σ₂ → Prop) (bad : σ₁ → Prop) (hinit : R init₁ init₂)
    (himpl : ∀ t s₁ s₂, R s₁ s₂ → ¬bad s₁ → RelTriple ((impl₁ t).run s₁) ((impl₂ t).run s₂)
      (fun p₁ p₂ => bad p₁.2 ∨ (p₁.1 = p₂.1 ∧ R p₁.2 p₂.2)))
    (hsign : ∀ pk sk msg s₁ s₂, R s₁ s₂ → ¬bad s₁ →
      RelTriple (signer₁ pk sk msg s₁) (signer₂ pk sk msg s₂)
        (fun p₁ p₂ => bad p₁.2 ∨ (p₁.1 = p₂.1 ∧ R p₁.2 p₂.2)))
    (hmonoImpl : ∀ t s, bad s → ∀ z ∈ support ((impl₁ t).run s), bad z.2)
    (hmonoSign : ∀ pk sk msg s, bad s → ∀ z ∈ support (signer₁ pk sk msg s), bad z.2)
    (E₁ : Bool × σ₁ → Prop) (E₂ : Bool × σ₂ → Prop)
    (hE : ∀ b s₁ s₂, R s₁ s₂ → E₂ (b, s₂) → E₁ (b, s₁)) :
    Pr{let z ← cmaFinalOn impl₂ init₂ keygen verify signer₂ main}[E₂ z] ≤
      Pr{let z ← cmaFinalOn impl₁ init₁ keygen verify signer₁ main}[E₁ z ∨ bad z.2] :=
  prEvent_le_of_relTriple (relTriple_symm (relTriple_cmaFinalOn_until_bad impl₁ impl₂ init₁ init₂
    keygen verify signer₁ signer₂ main R bad hinit himpl hsign hmonoImpl hmonoSign))
    fun v u h hv => h.elim Or.inr fun h => Or.inl (by
      obtain ⟨h₁, h₂⟩ := h
      have := hE v.1 u.2 v.2 h₂ hv
      rw [← h₁] at this
      exact this)

open scoped Classical in
/-- **Two chosen-message games, identical until a bad state.** When the handlers and the
signers keep the relation `R` with equal answers unless the first game's state turns bad, and
badness persists, the second game wins with at most the first's probability plus the
probability that the first game ends in a bad state, after the verifier's queries. -/
theorem prEvent_cmaExperimentOn_le_add_bad
    (impl₁ : QueryImpl (unifSpec + hs) (StateT σ₁ ProbComp))
    (impl₂ : QueryImpl (unifSpec + hs) (StateT σ₂ ProbComp)) (init₁ : σ₁) (init₂ : σ₂)
    (keygen : ProbComp (PK × SK)) (verify : PK → M → S → OracleComp (unifSpec + hs) Bool)
    (signer₁ : PK → SK → M → σ₁ → ProbComp (S × σ₁))
    (signer₂ : PK → SK → M → σ₂ → ProbComp (S × σ₂))
    (main : PK → OracleComp ((unifSpec + hs) + (M →ₒ S)) (M × S))
    (R : σ₁ → σ₂ → Prop) (bad : σ₁ → Prop) (hinit : R init₁ init₂)
    (himpl : ∀ t s₁ s₂, R s₁ s₂ → ¬bad s₁ → RelTriple ((impl₁ t).run s₁) ((impl₂ t).run s₂)
      (fun p₁ p₂ => bad p₁.2 ∨ (p₁.1 = p₂.1 ∧ R p₁.2 p₂.2)))
    (hsign : ∀ pk sk msg s₁ s₂, R s₁ s₂ → ¬bad s₁ →
      RelTriple (signer₁ pk sk msg s₁) (signer₂ pk sk msg s₂)
        (fun p₁ p₂ => bad p₁.2 ∨ (p₁.1 = p₂.1 ∧ R p₁.2 p₂.2)))
    (hmonoImpl : ∀ t s, bad s → ∀ z ∈ support ((impl₁ t).run s), bad z.2)
    (hmonoSign : ∀ pk sk msg s, bad s → ∀ z ∈ support (signer₁ pk sk msg s), bad z.2) :
    Pr{let b ← cmaExperimentOn impl₂ init₂ keygen verify signer₂ main}[b = true] ≤
      Pr{let b ← cmaExperimentOn impl₁ init₁ keygen verify signer₁ main}[b = true] +
        Pr{let z ← cmaFinalOn impl₁ init₁ keygen verify signer₁ main}[bad z.2] := by
  -- The verdicts agree off the bad event; then a union bound.
  rw [prEvent_cmaExperimentOn_eq, prEvent_cmaExperimentOn_eq]
  exact (prEvent_cmaFinalOn_le_or_bad impl₁ impl₂ init₁ init₂ keygen verify signer₁ signer₂ main R
    bad hinit himpl hsign hmonoImpl hmonoSign (fun z => z.1 = true) (fun z => z.1 = true)
    fun _ _ _ _ h => h).trans (prEvent_or_le _ _ _)

end Assay.RandomOracle
