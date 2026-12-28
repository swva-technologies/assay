/-
  Assay - machine-checked cryptographic reference specifications
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/hatter6822/Orbcrypt/blob/main/LICENSE
-/

module
public import Assay.RandomOracle.IdealCipherCommutes
public import Assay.RandomOracle.CacheCollision
public import VCVio.ProgramLogic.Relational.SimulateQ.UntilBadCoupling

/-!
# The ideal cipher's forward queries against a random function

Forward queries to a fresh ideal cipher draw each answer uniformly from the blocks that the key
has not yet used; a random function draws it from all blocks. Couple the two draws so that they
agree whenever the random function's block is unused (`relTriple_uniformSample_uniformIn`). Then
the two runs agree until the random function answers two plaintexts at one key alike, which a
run with `q` forward queries does with probability at most `q² / |B|`. This is the switching
lemma between a random permutation and a random function, once for each key.

## Main definitions

* `Assay.IdealCipher.fwdSpec`, `fwdImpl` — forward queries, answered by the ideal cipher.
* `Assay.IdealCipher.FwdAgree` — a random function's cache and a table give the same forward
  answers.
* `Assay.IdealCipher.FwdCollision` — a random function answers two plaintexts at one key alike.

## Main statements

* `Assay.IdealCipher.relTriple_uniformSample_uniformIn` — a uniform block and a uniform element
  of `s`, coupled to agree unless the block falls outside `s`.
* `Assay.IdealCipher.prEvent_fwdImpl_le_romImpl` — an event of the cipher's run has at most its
  probability in the random function's run, plus that of a collision.
* `Assay.IdealCipher.prEvent_fwdCollision_le` — a collision has probability at most `q² / |B|`.
* `Assay.IdealCipher.prEvent_fwdImpl_le` — the two combined.
-/

@[expose] public section

open OracleComp OracleSpec OracleComp.ProgramLogic.Relational
open scoped ENNReal

namespace Assay.IdealCipher

variable {K B : Type} [DecidableEq B] [Fintype B] [SampleableType B]

/-- A uniform block, and a uniform element of `s` that equals it when it lies in `s`. -/
noncomputable def switchJoint (s : Finset B) (hs : s.Nonempty) : ProbComp (B × s) := do
  let y ← $ᵗ B
  if h : y ∈ s then pure (y, ⟨y, h⟩) else (fun y' => (y, y')) <$> uniformIn s hs

omit [Fintype B] in
/-- The first component of `switchJoint` is a uniform block. -/
theorem evalDistEq_fst_switchJoint (s : Finset B) (hs : s.Nonempty) :
    Prod.fst <$> switchJoint s hs =ᵈ ($ᵗ B : ProbComp B) := by
  -- Every branch returns the drawn block.
  conv_rhs => rw [← bind_pure ($ᵗ B : ProbComp B)]
  rw [switchJoint, map_bind]
  refine EvalDistEq.bind_congr_of_support _ fun y _ => ?_
  split
  · simp only [map_pure]
    exact EvalDistEq.refl _
  · rw [Functor.map_map]
    exact EvalDistEq.of_forall_prEvent_eq fun p => by simp [prEvent_def]

/-- **The second component of `switchJoint` is a uniform element of `s`.** -/
theorem evalDistEq_snd_switchJoint (s : Finset B) (hs : s.Nonempty) :
    Prod.snd <$> switchJoint s hs =ᵈ uniformIn s hs := by
  -- An element of `s` comes from drawing it, or from a draw outside `s` and then it:
  -- `1/|B| + (|B| - |s|)/(|B| |s|) = 1/|s|`.
  refine evalDistEq_of_forall_prEvent_eq_output fun u => ?_
  rw [switchJoint, map_bind, prEvent_bind_eq_tsum, tsum_fintype, prEvent_uniformIn_eq]
  have hterm : ∀ y : B, Pr{let z ← ($ᵗ B : ProbComp B)}[z = y] *
      Pr{let z ← Prod.snd <$>
        (if h : y ∈ s then pure (y, (⟨y, h⟩ : s)) else (fun y' => (y, y')) <$> uniformIn s hs)}[
          z = u] =
      (Fintype.card B : ℝ≥0∞)⁻¹ * ((if y = u.1 then 1 else 0) +
        if y ∈ s then 0 else (s.card : ℝ≥0∞)⁻¹) := by
    intro y
    rw [SampleableType.prEvent_uniformSample_eq_singleton]
    congr 1
    split
    · next h =>
      have : (⟨y, h⟩ : s) = u ↔ y = u.1 := Subtype.ext_iff
      simp [this]
    · next h =>
      have : y ≠ u.1 := fun e => h (e ▸ u.2)
      rw [Functor.map_map]
      simp [this, prEvent_uniformIn_eq]
  simp only [hterm, ← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true]
  have hc : (Finset.univ.filter fun x => x ∉ s).card = Fintype.card B - s.card := by
    rw [Finset.filter_not, Finset.filter_mem_eq_inter, Finset.univ_inter,
      Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ]
  have hs0 : (s.card : ℝ≥0∞) ≠ 0 := by exact_mod_cast hs.card_pos.ne'
  have hle : s.card ≤ Fintype.card B := Finset.card_le_univ s
  rw [Finset.sum_ite, Finset.sum_const_zero, zero_add, Finset.sum_const, nsmul_eq_mul, hc,
    ← ENNReal.mul_inv_cancel hs0 (ENNReal.natCast_ne_top _), ← add_mul, ← Nat.cast_add,
    Nat.add_sub_cancel' hle, ← mul_assoc, ENNReal.inv_mul_cancel
      (by exact_mod_cast (hs.card_pos.trans_le hle).ne') (ENNReal.natCast_ne_top _), one_mul]

/-- **A uniform block against a uniform element of `s`**: they agree unless the block falls
outside `s`. -/
theorem relTriple_uniformSample_uniformIn (s : Finset B) (hs : s.Nonempty) :
    RelTriple ($ᵗ B : ProbComp B) (uniformIn s hs) (fun y y' => y ∉ s ∨ y = y'.1) := by
  -- Read the coupling off the joint draw `switchJoint`.
  have h : RelTriple (Prod.fst <$> switchJoint s hs) (Prod.snd <$> switchJoint s hs)
      (fun y y' => y ∉ s ∨ y = y'.1) := by
    refine relTriple_map (relTriple_refl_of_mem_support _ fun z hz => ?_)
    simp only [switchJoint, support_bind, Set.mem_iUnion] at hz
    obtain ⟨y, -, hz⟩ := hz
    split at hz
    · next h =>
      simp only [support_pure, Set.mem_singleton_iff] at hz
      exact Or.inr (by rw [hz])
    · next h =>
      simp only [support_map, Set.mem_image] at hz
      obtain ⟨y', -, rfl⟩ := hz
      exact Or.inl h
  exact relTriple_of_evalDistEq_right (evalDistEq_snd_switchJoint s hs)
    (relTriple_of_evalDistEq_left (evalDistEq_fst_switchJoint s hs).symm h)

/-! ## Forward queries against a random function -/

variable [DecidableEq K]

variable (K B) in
/-- Forward queries to the cipher: a key and a plaintext, answered by a block. -/
abbrev fwdSpec : OracleSpec (K × B) := fun _ => B

variable (K B) in
/-- **The ideal cipher asked forward queries only**, beside uniform sampling. -/
noncomputable def fwdImpl : QueryImpl (unifSpec + fwdSpec K B) (StateT (Table K B) ProbComp) :=
  (QueryImpl.ofLift unifSpec ProbComp).liftTarget (StateT (Table K B) ProbComp) +
    (⟨fun q => impl K B (q.1, .inl q.2)⟩ : QueryImpl (fwdSpec K B) (StateT (Table K B) ProbComp))

/-- A random function's cache and a table give the same forward answers. -/
def FwdAgree (c : (fwdSpec K B).QueryCache) (t : Table K B) : Prop :=
  ∀ k x, lookupFwd (t.1 k) x = c (k, x)

/-- **Two plaintexts at one key with the same answer** in a random function's cache. -/
def FwdCollision (c : (fwdSpec K B).QueryCache) : Prop :=
  RandomOracle.NodeCollision (fun _ => true) (fun q y => (q.1, y)) c

omit [DecidableEq B] [Fintype B] [SampleableType B] [DecidableEq K] in
/-- A collision stays in a larger cache. -/
theorem FwdCollision.mono {c c' : (fwdSpec K B).QueryCache} (h : FwdCollision c) (hc : c ≤ c') :
    FwdCollision c' := by
  obtain ⟨t₁, t₂, y₁, y₂, hne, g₁, g₂, h₁, h₂, he⟩ := h
  exact ⟨t₁, t₂, y₁, y₂, hne, g₁, g₂, hc h₁, hc h₂, he⟩

omit [Fintype B] [SampleableType B] [DecidableEq K] in
/-- Under agreement, the outputs a key's edges use are the answers cached at that key. -/
theorem mem_map_snd_iff_of_fwdAgree {c : (fwdSpec K B).QueryCache} {t : Table K B}
    (h : FwdAgree c t) (k : K) (y : B) :
    y ∈ (t.1 k).map Prod.snd ↔ ∃ x, c (k, x) = some y := by
  simp only [List.mem_map, Prod.exists, exists_eq_right, ← h k,
    lookupFwd_eq_some_iff (t.2 k)]

/-- **One query**: from agreeing states, the random function and the cipher give the same answer
and keep agreeing, unless the random function's answer makes a collision. -/
theorem relTriple_romImpl_fwdImpl (q : (unifSpec + fwdSpec K B).Domain)
    (c : (fwdSpec K B).QueryCache) (t : Table K B) (h : FwdAgree c t) :
    RelTriple (((fwdSpec K B).romImpl q).run c) ((fwdImpl K B q).run t)
      (fun p₁ p₂ => FwdCollision p₁.2 ∨ (p₁.1 = p₂.1 ∧ FwdAgree p₁.2 p₂.2)) := by
  rcases q with n | ⟨k, x⟩
  · -- Uniform sampling is forwarded on both sides.
    simp only [fwdImpl, unifFwdImpl, QueryImpl.add_apply_inl, QueryImpl.liftTarget_apply,
      StateT.run_liftM, bind_pure_comp]
    exact relTriple_map (relTriple_refl_of_mem_support _ fun _ _ => Or.inr ⟨rfl, h⟩)
  · simp only [randomOracle.run_eq, fwdImpl, QueryImpl.add_apply_inr, impl,
      StateT.run_mk, step]
    have hk : c.toFn (k, x) = lookupFwd (t.1 k) x := (h k x).symm
    rw [hk]
    split <;> split
    · next u hu y hy =>
      cases hu.symm.trans hy
      exact relTriple_pure_pure (Or.inr ⟨rfl, h⟩)
    · next hu hy => cases hu.symm.trans hy
    · next hu y hy => cases hu.symm.trans hy
    · next hu hl =>
      -- A fresh query: the coupled draws agree unless the block is used at the key.
      rw [bind_pure_comp]
      refine relTriple_map (relTriple_post_mono (relTriple_uniformSample_uniformIn _ _) ?_)
      intro u y huy
      rcases huy with hused | rfl
      · obtain ⟨x', hx'⟩ := (mem_map_snd_iff_of_fwdAgree h k u).1
          (by simpa only [mem_unusedOut, not_not] using hused)
        have hne : x' ≠ x := by
          rintro rfl
          rw [hk, hl] at hx'
          cases hx'
        refine Or.inl ⟨(k, x), (k, x'), u, u, by simp [Ne.symm hne], rfl, rfl,
          QueryCache.cacheQuery_self _ _ _, ?_, rfl⟩
        rw [QueryCache.cacheQuery_of_ne _ _ (by simp [hne])]
        exact hx'
      · refine Or.inr ⟨rfl, fun k' x' => ?_⟩
        simp only [Table.addEdge]
        by_cases hk' : k' = k
        · subst hk'
          by_cases hx : x' = x
          · subst hx
            simp [lookupFwd]
          · rw [Function.update_self, lookupFwd_cons_of_ne _ hx,
              QueryCache.cacheQuery_of_ne _ _ (by simp [hx])]
            exact h k' x'
        · rw [Function.update_of_ne hk', QueryCache.cacheQuery_of_ne _ _ (by simp [hk'])]
          exact h k' x'

omit [Fintype B] in
/-- **A collision stays**: a query to the random function only adds to its cache. -/
theorem fwdCollision_of_mem_support_romImpl (q : (unifSpec + fwdSpec K B).Domain)
    (c : (fwdSpec K B).QueryCache) (hc : FwdCollision c) {z}
    (hz : z ∈ support (((fwdSpec K B).romImpl q).run c)) : FwdCollision z.2 := by
  refine hc.mono ?_
  rcases q with n | q
  · rw [unifFwdImpl.snd_eq_of_mem_support_run n c hz]
  · rw [romImpl_apply_inr, randomOracle.run_eq] at hz
    split at hz
    · simp only [support_pure, Set.mem_singleton_iff] at hz
      rw [hz]
    · next hn =>
      simp only [support_bind, support_pure, Set.mem_iUnion, Set.mem_singleton_iff] at hz
      obtain ⟨u, -, rfl⟩ := hz
      exact QueryCache.le_cacheQuery _ hn

/-- **The ideal cipher's forward queries against a random function.** An event of a run with
forward queries to a fresh ideal cipher has at most its probability with a random function in
its place, plus the probability that the random function answers two plaintexts at one key
alike. -/
theorem prEvent_fwdImpl_le_romImpl {α : Type} (oa : OracleComp (unifSpec + fwdSpec K B) α)
    (E : α → Prop) :
    Pr{let z ← (simulateQ (fwdImpl K B) oa).run Table.empty}[E z.1] ≤
      Pr{let z ← (simulateQ (fwdSpec K B).romImpl oa).run ∅}[E z.1] +
        Pr{let z ← (simulateQ (fwdSpec K B).romImpl oa).run ∅}[FwdCollision z.2] :=
  prEvent_simulateQ_run_right_le_add_prEvent_bad (fwdSpec K B).romImpl (fwdImpl K B) FwdAgree
    FwdCollision oa (fun q c t hR _ => relTriple_romImpl_fwdImpl q c t hR)
    (fun q c hc _ hz => fwdCollision_of_mem_support_romImpl q c hc hz) ∅ Table.empty
    (Or.inr fun _ _ => by simp [Table.empty, lookupFwd]) E

/-- **Collisions of a random function**: a run with at most `q` forward queries answers two
plaintexts at one key alike with probability at most `q² / |B|`. -/
theorem prEvent_fwdCollision_le {α : Type} (oa : OracleComp (unifSpec + fwdSpec K B) α)
    {q : ℕ}
    (hq : IsQueryBoundP oa (fun t => Sum.elim (fun _ => false) (fun _ => true) t = true) q) :
    Pr{let z ← (simulateQ (fwdSpec K B).romImpl oa).run ∅}[FwdCollision z.2] ≤
      (q : ℝ≥0∞) ^ 2 * (Fintype.card B : ℝ≥0∞)⁻¹ := by
  -- A fresh answer lands on a given node `(k, y)` with probability `1 / |B|`.
  refine RandomOracle.prEvent_nodeCollision_le _ _ _ ?_ (fun t _ W => ?_) oa hq
  · exact ENNReal.inv_ne_top.2 (by exact_mod_cast Fintype.card_ne_zero)
  · rw [← Nat.card_eq_fintype_card]
    exact RandomOracle.prEvent_uniformSample_apply_mem_le (fun _ _ h => (Prod.mk.inj h).2) W

/-- **The ideal cipher's forward queries are a random function, up to `q² / |B|`**, for a run
with at most `q` forward queries. -/
theorem prEvent_fwdImpl_le {α : Type} (oa : OracleComp (unifSpec + fwdSpec K B) α) (E : α → Prop)
    {q : ℕ}
    (hq : IsQueryBoundP oa (fun t => Sum.elim (fun _ => false) (fun _ => true) t = true) q) :
    Pr{let z ← (simulateQ (fwdImpl K B) oa).run Table.empty}[E z.1] ≤
      Pr{let z ← (simulateQ (fwdSpec K B).romImpl oa).run ∅}[E z.1] +
        (q : ℝ≥0∞) ^ 2 * (Fintype.card B : ℝ≥0∞)⁻¹ :=
  (prEvent_fwdImpl_le_romImpl oa E).trans (add_le_add_right (prEvent_fwdCollision_le oa hq) _)

end Assay.IdealCipher
