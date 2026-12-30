/-
  Assay - machine-checked cryptographic reference specifications
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/hatter6822/Orbcrypt/blob/main/LICENSE
-/

import Assay

/-!
# Headline statement freeze

Each `example` below restates a headline theorem and proves it by the
theorem itself. Propositions are written out in full, never through a named
`Prop` alias, so that weakening the alias also breaks this file. If a pull
request changes what a headline theorem claims, this file stops
compiling, and the edit to this file is where reviewers see the change of
claim. Run with
`lake env lean scripts/HeadlineStatements.lean` (CI does).

Every theorem listed here is **Proved** (no hypotheses beyond its
arguments), in the status vocabulary of `docs/API_SURFACE.md`.
-/

open Assay

-- `SigmaProtocol.parallel` needs a default witness; group witnesses use `1`.
attribute [local instance] Assay.groupInhabited

-- Petrank–Roth style encoder: forward direction, for arbitrary adjacency.
example (m : ℕ) (adj₁ adj₂ : Fin m → Fin m → Bool)
    (h : ∃ σ : Equiv.Perm (Fin m), ∀ i j, adj₁ i j = adj₂ (σ i) (σ j)) :
    ArePermEquivalent (PetrankRoth.prEncode m adj₁) (PetrankRoth.prEncode m adj₂) :=
  PetrankRoth.prEncode_forward m adj₁ adj₂ h

-- Petrank–Roth style encoder: uniform code size.
example (m : ℕ) (adj : Fin m → Fin m → Bool) :
    (PetrankRoth.prEncode m adj).card = PetrankRoth.codeSizePR m :=
  PetrankRoth.prEncode_card m adj

-- Uniform projections: entry `x` reads the adjacency bit `(src, dst)` when
-- `reads` is positive and both are vertices, and is `val₁` when that bit is
-- set and `val₀` otherwise; every term is an arithmetic term in `m` and `x`.
example {k : ℕ} (U : UniformProjection k) (m : ℕ) (adj : Fin m → Fin m → Bool)
    (x : Fin k → ℕ) :
    U.entry m adj x =
      if (if h : 0 < U.reads.eval m x ∧ U.src.eval m x < m ∧ U.dst.eval m x < m then
          adj ⟨_, h.2.1⟩ ⟨_, h.2.2⟩ else false) then U.val₁.eval m x else U.val₀.eval m x := by
  unfold UniformProjection.entry UniformProjection.pos
  split_ifs <;> simp_all

-- The side lengths of a uniform projection are polynomial in `m`.
example {k : ℕ} (U : UniformProjection k) (i : Fin k) :
    ∃ c d : ℕ, ∀ m, U.sideAt m i ≤ c * (m + 1) ^ d :=
  U.polyBounded_sideAt i

-- The cost model: a fixed stack program computes every entry of a uniform projection, with
-- every value it ever holds below `2 ^ (a · (log₂ m + 1) + b)`.
example {k : ℕ} (U : UniformProjection k) (m : ℕ) (adj : Fin m → Fin m → Bool)
    (x : Fin k → ℕ) : StackOp.run m adj x U.entryProgram [] = [U.entry m adj x] :=
  U.run_entryProgram m adj x

example {k : ℕ} (U : UniformProjection k) : ∃ a b : ℕ, ∀ (m : ℕ) (g : Fin m → Fin m → Bool)
    (x : Fin k → ℕ), (∀ i, x i < U.sideAt m i) →
      ∀ st ∈ StackOp.states m g x U.entryProgram [], ∀ v ∈ st,
        v < 2 ^ (a * (Nat.log 2 m + 1) + b) :=
  U.exists_states_lt_pow

-- Petrank–Roth: simple-graph isomorphism reduces to codeword-set
-- permutation equivalence (both directions), by a uniform projection: bit
-- `c` of codeword `r` is `U.entry m adj ![r, c]`, set when positive.
example : ∃ U : UniformProjection 2,
    (∀ m, 0 < U.sideAt m 0) ∧
    (∀ m (G : SimpleGraph (Fin m)), Function.Injective
      fun (r : Fin (U.sideAt m 0)) (c : Fin (U.sideAt m 1)) =>
        decide (0 < U.entry m (adjBool G) ![r.val, c.val])) ∧
    (∀ (m : ℕ) (G₁ G₂ : SimpleGraph (Fin m)),
      Nonempty (G₁ ≃g G₂) ↔
        ArePermEquivalent
          (Finset.univ.image fun (r : Fin (U.sideAt m 0)) (c : Fin (U.sideAt m 1)) =>
            decide (0 < U.entry m (adjBool G₁) ![r.val, c.val]))
          (Finset.univ.image fun (r : Fin (U.sideAt m 0)) (c : Fin (U.sideAt m 1)) =>
            decide (0 < U.entry m (adjBool G₂) ![r.val, c.val]))) :=
  PetrankRoth.petrankRoth_reducesToCodewordSetEquiv

-- Petrank–Roth on simple graphs: isomorphism iff equivalent encodings.
example (m : ℕ) (G₁ G₂ : SimpleGraph (Fin m)) :
    Nonempty (G₁ ≃g G₂) ↔
      ArePermEquivalent (PetrankRoth.prEncodeGraph m G₁) (PetrankRoth.prEncodeGraph m G₂) :=
  PetrankRoth.prEncodeGraph_iff G₁ G₂

-- Petrank–Roth on Boolean matrices: the reverse direction needs symmetric,
-- loopless matrices.
example (m : ℕ) (adj₁ adj₂ : Fin m → Fin m → Bool)
    (h₁ : PetrankRoth.IsSimpleAdj adj₁) (h₂ : PetrankRoth.IsSimpleAdj adj₂)
    (h : ArePermEquivalent (PetrankRoth.prEncode m adj₁) (PetrankRoth.prEncode m adj₂)) :
    ∃ σ : Equiv.Perm (Fin m), ∀ i j, adj₁ i j = adj₂ (σ i) (σ j) :=
  PetrankRoth.prEncode_reverse h₁ h₂ h

-- Petrank–Roth: the encoder forgets self-loops, so no reverse direction
-- holds for directed graphs with loops.
example : ¬ ∀ adj₁ adj₂ : Fin 1 → Fin 1 → Bool,
    ArePermEquivalent (PetrankRoth.prEncode 1 adj₁) (PetrankRoth.prEncode 1 adj₂) →
      ∃ σ : Equiv.Perm (Fin 1), ∀ i j, adj₁ i j = adj₂ (σ i) (σ j) :=
  PetrankRoth.prEncode_not_faithful_on_loops

-- Grochow–Qiao encoder: forward direction at the GL³ level.
example (m : ℕ) (adj₁ adj₂ : Fin m → Fin m → Bool)
    (h : ∃ σ : Equiv.Perm (Fin m), ∀ i j, adj₁ i j = adj₂ (σ i) (σ j)) :
    ∃ g : GL (Fin (GrochowQiao.dimGQ m)) ℚ × GL (Fin (GrochowQiao.dimGQ m)) ℚ ×
        GL (Fin (GrochowQiao.dimGQ m)) ℚ,
      g • GrochowQiao.grochowQiaoEncode m adj₁ = GrochowQiao.grochowQiaoEncode m adj₂ :=
  GrochowQiao.grochowQiaoEncode_forward m adj₁ adj₂ h

-- Grochow–Qiao encoder: non-zero on non-empty graphs.
example (m : ℕ) (h_m : 1 ≤ m) (adj : Fin m → Fin m → Bool) :
    GrochowQiao.grochowQiaoEncode m adj ≠ (fun _ _ _ => 0) :=
  GrochowQiao.grochowQiaoEncode_nonzero_of_pos_dim m h_m adj

-- Albert: an isotopy between unital associative algebras yields an algebra
-- isomorphism.
example {K A B : Type*} [CommSemiring K] [Ring A] [Ring B] [Algebra K A] [Algebra K B]
    (f g h : A ≃ₗ[K] B) (hiso : ∀ x y, f x * g y = h (x * y)) :
    Nonempty (A ≃ₐ[K] B) :=
  nonempty_algEquiv_of_isotopy hiso

-- GL³-isomorphic structure tensors give isomorphic algebras.
example {F A₁ A₂ : Type*} [Field F] [Ring A₁] [Ring A₂] [Algebra F A₁] [Algebra F A₂] {n : ℕ}
    (b₁ : Module.Basis (Fin n) F A₁) (b₂ : Module.Basis (Fin n) F A₂)
    (hT : ∃ g : GL (Fin n) F × GL (Fin n) F × GL (Fin n) F,
      g • (show Tensor3 n F from GrochowQiao.Manin.structureTensor b₁) =
        GrochowQiao.Manin.structureTensor b₂) :
    Nonempty (A₁ ≃ₐ[F] A₂) :=
  nonempty_algEquiv_of_areTensorIsomorphic b₁ b₂ hT

-- Grochow–Qiao reverse direction: a GL³ isomorphism of encodings gives a digraph isomorphism.
example (m : ℕ) (adj₁ adj₂ : Fin m → Fin m → Bool)
    (h : ∃ g : GL (Fin (GrochowQiao.dimGQ m)) ℚ × GL (Fin (GrochowQiao.dimGQ m)) ℚ ×
        GL (Fin (GrochowQiao.dimGQ m)) ℚ,
      g • GrochowQiao.grochowQiaoEncode m adj₁ = GrochowQiao.grochowQiaoEncode m adj₂) :
    ∃ σ : Equiv.Perm (Fin m), ∀ i j, adj₁ i j = adj₂ (σ i) (σ j) :=
  GrochowQiao.grochowQiaoEncode_reverse m adj₁ adj₂ h

-- GI ≤ TI over ℚ, with no hypotheses, by a uniform projection: coefficient
-- `(i, j, k)` is `U.entry m adj ![i, j, k]`, on a cube of side `U.sideAt m 0`.
example : ∃ U : UniformProjection 3,
    (∀ m, 1 ≤ m → ∀ adj : Fin m → Fin m → Bool,
      (fun i j k => (U.entry m adj ![i.val, j.val, k.val] : ℚ) : Tensor3 (U.sideAt m 0) ℚ) ≠
        (fun _ _ _ => 0)) ∧
    (∀ (m : ℕ) (adj₁ adj₂ : Fin m → Fin m → Bool),
      (∃ σ : Equiv.Perm (Fin m), ∀ i j, adj₁ i j = adj₂ (σ i) (σ j)) ↔
      ∃ g : GL (Fin (U.sideAt m 0)) ℚ × GL (Fin (U.sideAt m 0)) ℚ × GL (Fin (U.sideAt m 0)) ℚ,
        g • (show Tensor3 (U.sideAt m 0) ℚ from fun i j k =>
            (U.entry m adj₁ ![i.val, j.val, k.val] : ℚ)) =
          (show Tensor3 (U.sideAt m 0) ℚ from fun i j k =>
            (U.entry m adj₂ ![i.val, j.val, k.val] : ℚ))) :=
  GrochowQiao.grochowQiao_reducesToTI

-- The Grochow–Qiao uniform projection computes the Grochow–Qiao encoder.
example (m : ℕ) (adj : Fin m → Fin m → Bool) :
    (show Tensor3 (GrochowQiao.dimGQ m) ℚ from fun i j k =>
      (GrochowQiao.gqUniform.entry m adj ![i.val, j.val, k.val] : ℚ)) =
      GrochowQiao.grochowQiaoEncode m adj :=
  GrochowQiao.gqUniform_tensor m adj

-- GI ≤ TI for Mathlib simple graphs.
example (m : ℕ) (G₁ G₂ : SimpleGraph (Fin m)) :
    Nonempty (G₁ ≃g G₂) ↔
      ∃ g : GL (Fin (GrochowQiao.dimGQ m)) ℚ × GL (Fin (GrochowQiao.dimGQ m)) ℚ ×
          GL (Fin (GrochowQiao.dimGQ m)) ℚ,
        g • GrochowQiao.grochowQiaoEncode m (adjBool G₁) =
          GrochowQiao.grochowQiaoEncode m (adjBool G₂) :=
  GrochowQiao.grochowQiaoEncode_simpleGraph_iff G₁ G₂

-- Codeword-set equivalence: the set of witnesses is a PAut coset.
example {n : ℕ} {F : Type*} [DecidableEq F] (C₁ C₂ : Finset (Fin n → F))
    (σ : Equiv.Perm (Fin n)) (hσ : ∀ c ∈ C₁, permuteCodeword σ c ∈ C₂)
    (hcard : C₁.card = C₂.card) :
    {ρ : Equiv.Perm (Fin n) | ∀ c ∈ C₁, permuteCodeword ρ c ∈ C₂}
      = {ρ : Equiv.Perm (Fin n) | ∃ τ ∈ PAut C₁, ρ = σ * τ} :=
  paut_equivalence_set_eq_coset C₁ C₂ σ hσ hcard

-- GI ≤ linear permutation code equivalence, over every field.
example (F : Type*) [Field F] (m : ℕ) (G₁ G₂ : SimpleGraph (Fin m)) :
    Nonempty (G₁ ≃g G₂) ↔
      ∃ π : Equiv.Perm (GraphCode.Coord m),
        (GraphCode.code F G₁).map (LinearMap.funLeft F F π.symm) = GraphCode.code F G₂ :=
  GraphCode.code_iff G₁ G₂

-- The same, by a uniform projection to generator matrices: entry `(r, c)` is
-- `U.entry m adj ![r, c]`, cast to `F`.
example (F : Type*) [Field F] : ∃ U : UniformProjection 2,
    ∀ (m : ℕ) (G₁ G₂ : SimpleGraph (Fin m)),
      Nonempty (G₁ ≃g G₂) ↔
        ∃ π : Equiv.Perm (Fin (U.sideAt m 1)),
          (Submodule.span F (Set.range fun (r : Fin (U.sideAt m 0)) (c : Fin (U.sideAt m 1)) =>
              (U.entry m (adjBool G₁) ![r.val, c.val] : F))).map
            (LinearMap.funLeft F F π.symm) =
          Submodule.span F (Set.range fun (r : Fin (U.sideAt m 0)) (c : Fin (U.sideAt m 1)) =>
            (U.entry m (adjBool G₂) ![r.val, c.val] : F)) :=
  GraphCode.graphCode_reducesToLinearCE F

-- GI ≤ monomial code equivalence (the LESS problem), over every field, by the
-- same uniform projection.
example (F : Type*) [Field F] : ∃ U : UniformProjection 2,
    ∀ (m : ℕ) (G₁ G₂ : SimpleGraph (Fin m)),
      Nonempty (G₁ ≃g G₂) ↔
        ∃ (π : Equiv.Perm (Fin (U.sideAt m 1))) (d : Fin (U.sideAt m 1) → Fˣ),
          (Submodule.span F (Set.range fun (r : Fin (U.sideAt m 0)) (c : Fin (U.sideAt m 1)) =>
              (U.entry m (adjBool G₁) ![r.val, c.val] : F))).map (monoCode π d) =
          Submodule.span F (Set.range fun (r : Fin (U.sideAt m 0)) (c : Fin (U.sideAt m 1)) =>
            (U.entry m (adjBool G₂) ![r.val, c.val] : F)) :=
  GraphCode.graphCode_reducesToMonomialCE F

-- Padding a code with zero coordinates preserves and reflects monomial
-- equivalence.
example {F ι κ : Type*} [Field F] [Fintype ι] (f : ι ↪ κ) (C₁ C₂ : Submodule F (ι → F)) :
    (∃ (π : Equiv.Perm κ) (d : κ → Fˣ),
      (C₁.map (padCode f)).map (monoCode π d) = C₂.map (padCode f)) ↔
      ∃ (π : Equiv.Perm ι) (d : ι → Fˣ), C₁.map (monoCode π d) = C₂ :=
  areMonomialEquivalentLinear_padCode_iff f C₁ C₂

-- Sanity lemma: a projection whose output depends only on the isomorphism
-- class satisfies no reduction iff into a reflexive relation (three or more
-- vertices), so an encoder chosen on isomorphism classes is excluded.
example {m : ℕ} {ι α : Type*} (p : AdjProjection m ι α) (hm : 3 ≤ m)
    (hp : ∀ G₁ G₂ : SimpleGraph (Fin m), Nonempty (G₁ ≃g G₂) →
      p.eval (adjBool G₁) = p.eval (adjBool G₂))
    (R : (ι → α) → (ι → α) → Prop) (hR : ∀ y, R y y) :
    ¬ ∀ G₁ G₂ : SimpleGraph (Fin m),
      Nonempty (G₁ ≃g G₂) ↔ R (p.eval (adjBool G₁)) (p.eval (adjBool G₂)) :=
  p.not_iff_of_isoInvariant hm hp R hR

-- The same for uniform projections.
example {k : ℕ} (U : UniformProjection k) {m : ℕ} (hm : 3 ≤ m)
    (hU : ∀ G₁ G₂ : SimpleGraph (Fin m), Nonempty (G₁ ≃g G₂) →
      U.entry m (adjBool G₁) = U.entry m (adjBool G₂))
    (R : ((Fin k → ℕ) → ℕ) → ((Fin k → ℕ) → ℕ) → Prop) (hR : ∀ y, R y y) :
    ¬ ∀ G₁ G₂ : SimpleGraph (Fin m),
      Nonempty (G₁ ≃g G₂) ↔ R (U.entry m (adjBool G₁)) (U.entry m (adjBool G₂)) :=
  U.not_iff_of_isoInvariant hm hU R hR

-- ... whereas the bare iff is kept by precomposing with a chosen class
-- representative.
example {m : ℕ} {β : Type*} (e : SimpleGraph (Fin m) → β) (R : β → β → Prop)
    (h : ∀ G₁ G₂ : SimpleGraph (Fin m), Nonempty (G₁ ≃g G₂) ↔ R (e G₁) (e G₂))
    (G₁ G₂ : SimpleGraph (Fin m)) :
    Nonempty (G₁ ≃g G₂) ↔ R (e (isoClassRep G₁)) (e (isoClassRep G₂)) :=
  iff_comp_isoClassRep e R h G₁ G₂

-- The monomial map in that statement, spelled out.
example {F : Type*} [Field F] {n : ℕ} (π : Equiv.Perm (Fin n)) (d : Fin n → Fˣ)
    (x : Fin n → F) (i : Fin n) : monoCode π d x i = (d i : F) * x (π.symm i) :=
  rfl

-- Group-action Σ-protocol and signature (`Assay`, on VCVio).
section Signatures

open OracleSpec OracleComp
open scoped ENNReal

variable (G : Type) [Group G] [SampleableType G]
variable (X : Type) [MulAction G X] [DecidableEq X]

example : (Assay.gaSigma G X).PerfectlyComplete :=
  Assay.gaSigma_perfectlyComplete G X

example : SigmaProtocol.SpeciallySound (Assay.gaSigma G X) :=
  Assay.gaSigma_speciallySound G X

example : (Assay.gaSigma G X).PerfectHVZK (Assay.gaSimTranscript G X) :=
  Assay.gaSigma_perfectHVZK G X

example [Fintype G] (k : ℕ) (hk : ∀ x : X, Nat.card (MulAction.stabilizer G x) ≤ k) :
    (Assay.gaSigma G X).simCommitPredictability (Assay.gaSimTranscript G X)
      ((k : ℝ≥0∞) / Fintype.card G) :=
  Assay.gaSigma_simCommitPredictability G X k hk

example [Fintype G] (k : ℕ)
    (hk : ∀ x : X, Nat.card (MulAction.stabilizer G x) ≤ k)
    (base : ProbComp X) (M : Type) [DecidableEq M] (t : ℕ)
    (adv : SignatureAlg.UnforgeableAdversary (Assay.gaSignature G X base M t))
    (qS qH : ℕ)
    (hQ : ∀ pk, FiatShamir.signHashQueryBound (M := M) (Commit := Fin t → X)
      (Chal := Fin t → Bool) (S' := (Fin t → X) × (Fin t → G)) (oa := adv.main pk) qS qH) :
    let eps :=
      SignatureAlg.unforgeableAdvantage
          (FiatShamir.runtime (Commit := Fin t → X) (Chal := Fin t → Bool) M) adv -
        (qS : ℝ≥0∞) * (qS + qH) * ((k : ℝ≥0∞) / Fintype.card G) ^ t
    eps * (eps / (qH + 1 : ℝ≥0∞) - ((2 : ℝ≥0∞) ^ t)⁻¹) ≤
      Pr{let b ← hardRelationExperiment (Assay.gaGenerable G X base)
          (FiatShamir.cmaReduction (SigmaProtocol.parallel (Assay.gaSigma G X) t)
            (Assay.gaGenerable G X base) M
            (ChallengeVerifyProtocol.parallelTranscript (Assay.gaSimTranscript G X) t) adv qH)}[
        b = true] :=
  Assay.gaSignature_euf_cma_bound G X k hk base M t adv qS qH hQ

example {a L h q P : ℝ≥0∞} (hq0 : q ≠ 0) (hq : q ≠ ⊤)
    (hfork : (a - L) * ((a - L) / q - h) ≤ P) :
    a ≤ L + q * h + (q * P) ^ (1 / 2 : ℝ) :=
  Assay.le_add_add_rpow_of_forking hq0 hq hfork

example [Fintype G] (k : ℕ)
    (hk : ∀ x : X, Nat.card (MulAction.stabilizer G x) ≤ k)
    (base : ProbComp X) (M : Type) [DecidableEq M] (t : ℕ)
    (adv : SignatureAlg.UnforgeableAdversary (Assay.gaSignature G X base M t))
    (qS qH : ℕ)
    (hQ : ∀ pk, FiatShamir.signHashQueryBound (M := M) (Commit := Fin t → X)
      (Chal := Fin t → Bool) (S' := (Fin t → X) × (Fin t → G)) (oa := adv.main pk) qS qH) :
    SignatureAlg.unforgeableAdvantage
        (FiatShamir.runtime (Commit := Fin t → X) (Chal := Fin t → Bool) M) adv ≤
      (qS : ℝ≥0∞) * (qS + qH) * ((k : ℝ≥0∞) / Fintype.card G) ^ t +
        (qH + 1 : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ t)⁻¹ +
        ((qH + 1 : ℝ≥0∞) *
          Pr{let b ← hardRelationExperiment (Assay.gaGenerable G X base)
              (FiatShamir.cmaReduction (SigmaProtocol.parallel (Assay.gaSigma G X) t)
                (Assay.gaGenerable G X base) M
                (ChallengeVerifyProtocol.parallelTranscript (Assay.gaSimTranscript G X) t)
                adv qH)}[b = true]) ^ (1 / 2 : ℝ) :=
  Assay.gaSignature_unforgeableAdvantage_le G X k hk base M t adv qS qH hQ

end Signatures

-- Parallel repetition of an arbitrary Σ-protocol preserves all four properties
-- (VCVio's results, restated for `SigmaProtocol.parallel`).
section Parallel

open OracleSpec OracleComp
open scoped ENNReal

variable {Stmt Wit C P Ch R : Type} {rel : Stmt → Wit → Bool} [Inhabited Wit]
  [DecidableEq Ch] {σ : SigmaProtocol ProbComp Stmt Wit C P Ch R rel}

example (h : σ.PerfectlyComplete) (t : ℕ) : (SigmaProtocol.parallel σ t).PerfectlyComplete :=
  Assay.parallel_perfectlyComplete h t

example (h : SigmaProtocol.SpeciallySound σ) (t : ℕ) :
    SigmaProtocol.SpeciallySound (SigmaProtocol.parallel σ t) :=
  SigmaProtocol.SpeciallySound.parallel h t

example [SampleableType Ch] {S : Stmt → ProbComp (C × Ch × R)} (h : σ.PerfectHVZK S) (t : ℕ) :
    (SigmaProtocol.parallel σ t).PerfectHVZK (ChallengeVerifyProtocol.parallelTranscript S t) :=
  Assay.parallel_perfectHVZK h t

example {S : Stmt → ProbComp (C × Ch × R)} {β : ℝ≥0∞} (h : σ.simCommitPredictability S β)
    (t : ℕ) :
    (SigmaProtocol.parallel σ t).simCommitPredictability
      (ChallengeVerifyProtocol.parallelTranscript S t) (β ^ t) :=
  Assay.parallel_simCommitPredictability h t

end Parallel

-- Special HVZK, restricted challenges, and the fixed-weight (LESS-style) signature.
section FixedWeight

open OracleSpec OracleComp
open scoped ENNReal

example (G : Type) [Group G] [SampleableType G] (X : Type) [MulAction G X] [DecidableEq X] :
    ChallengeVerifyProtocol.SpecialHVZK (Assay.gaSigma G X).toChallengeVerifyProtocol
      (Assay.gaSpecialSim G X) :=
  Assay.gaSigma_specialHVZK G X

example (t w : ℕ) : Fintype.card (Assay.FixedWeight t w) = t.choose w :=
  Assay.FixedWeight.card

example (G : Type) [Group G] [SampleableType G] (X : Type) [MulAction G X] [DecidableEq X]
    [Fintype G] (k : ℕ) (hk : ∀ x : X, Nat.card (MulAction.stabilizer G x) ≤ k)
    (base : ProbComp X) (M : Type) [DecidableEq M] (t w : ℕ) [Fact (w ≤ t)]
    (adv : SignatureAlg.UnforgeableAdversary (Assay.gaSignatureFixedWeight G X base M t w))
    (qS qH : ℕ)
    (hQ : ∀ pk, FiatShamir.signHashQueryBound (M := M) (Commit := Fin t → X)
      (Chal := Assay.FixedWeight t w) (S' := (Fin t → X) × (Fin t → G))
      (oa := adv.main pk) qS qH) :
    let eps :=
      SignatureAlg.unforgeableAdvantage
          (FiatShamir.runtime (Commit := Fin t → X) (Chal := Assay.FixedWeight t w) M) adv -
        (qS : ℝ≥0∞) * (qS + qH) * ((k : ℝ≥0∞) / Fintype.card G) ^ t
    eps * (eps / (qH + 1 : ℝ≥0∞) - ((t.choose w : ℕ) : ℝ≥0∞)⁻¹) ≤
      Pr{let b ← hardRelationExperiment (Assay.gaGenerable G X base)
          (FiatShamir.cmaReduction
            ((SigmaProtocol.parallel (Assay.gaSigma G X) t).restrictChallenges
              (Assay.FixedWeight.toBits (t := t) (w := w)))
            (Assay.gaGenerable G X base) M
            (ChallengeVerifyProtocol.restrictTranscript
              (ChallengeVerifyProtocol.parallelSpecialSim (Assay.gaSpecialSim G X) t)
              (Assay.FixedWeight.toBits (t := t) (w := w)))
            adv qH)}[b = true] :=
  Assay.gaSignatureFixedWeight_euf_cma_bound G X k hk base M t w adv qS qH hQ

end FixedWeight

section MultiKey

open OracleSpec OracleComp
open scoped ENNReal

example (G : Type) [Group G] [SampleableType G] (X : Type) [MulAction G X] [DecidableEq X]
    (s : ℕ) [NeZero s] : SigmaProtocol.SpeciallySound (Assay.mkSigma G X s) :=
  Assay.mkSigma_speciallySound G X s

example (G : Type) [Group G] [SampleableType G] (X : Type) [MulAction G X] [DecidableEq X]
    (s : ℕ) [NeZero s] :
    (Assay.sigmaRelabel (Assay.mkSigma G X s) (Assay.mkHonest G X s)).PerfectlyComplete :=
  Assay.mkSigma_perfectlyComplete G X s

example (t w n : ℕ) : Fintype.card (Assay.SparseChallenge t w n) = t.choose w * n ^ w :=
  Assay.SparseChallenge.card

example (G : Type) [Group G] [SampleableType G] (X : Type) [MulAction G X] [DecidableEq X]
    (s : ℕ) [NeZero s] [Fact (1 < s)]
    [Fintype G] (k : ℕ) (hk : ∀ x : X, Nat.card (MulAction.stabilizer G x) ≤ k)
    (base : ProbComp X) (M : Type) [DecidableEq M] (t : ℕ)
    (adv : SignatureAlg.UnforgeableAdversary (Assay.mkSignature G X s base M t))
    (qS qH : ℕ)
    (hQ : ∀ pk, FiatShamir.signHashQueryBound (M := M) (Commit := Fin t → X)
      (Chal := Fin t → Fin s) (S' := (Fin t → X) × (Fin t → G)) (oa := adv.main pk) qS qH) :
    let eps :=
      SignatureAlg.unforgeableAdvantage
          (FiatShamir.runtime (Commit := Fin t → X) (Chal := Fin t → Fin s) M) adv -
        (qS : ℝ≥0∞) * (qS + qH) * ((k : ℝ≥0∞) / Fintype.card G) ^ t
    eps * (eps / (qH + 1 : ℝ≥0∞) - ((s : ℝ≥0∞) ^ t)⁻¹) ≤
      Pr{let b ← hardRelationExperiment (Assay.mkGenerable G X s base)
          (FiatShamir.cmaReduction (SigmaProtocol.parallel (Assay.mkSigma G X s) t)
            (Assay.mkGenerable G X s base) M
            (ChallengeVerifyProtocol.restrictTranscript
              (ChallengeVerifyProtocol.parallelSpecialSim (Assay.mkSpecialSim G X s) t) id)
            adv qH)}[b = true] :=
  Assay.mkSignature_euf_cma_bound G X s k hk base M t adv qS qH hQ

example (G : Type) [Group G] [SampleableType G] (X : Type) [MulAction G X] [DecidableEq X]
    (n : ℕ) [NeZero n]
    [Fintype G] (k : ℕ) (hk : ∀ x : X, Nat.card (MulAction.stabilizer G x) ≤ k)
    (base : ProbComp X) (M : Type) [DecidableEq M] (t w : ℕ) [Fact (w ≤ t)]
    (adv : SignatureAlg.UnforgeableAdversary (Assay.mkSignatureSparse G X n base M t w))
    (qS qH : ℕ)
    (hQ : ∀ pk, FiatShamir.signHashQueryBound (M := M) (Commit := Fin t → X)
      (Chal := Assay.SparseChallenge t w n) (S' := (Fin t → X) × (Fin t → G))
      (oa := adv.main pk) qS qH) :
    let eps :=
      SignatureAlg.unforgeableAdvantage
          (FiatShamir.runtime (Commit := Fin t → X) (Chal := Assay.SparseChallenge t w n) M)
          adv -
        (qS : ℝ≥0∞) * (qS + qH) * ((k : ℝ≥0∞) / Fintype.card G) ^ t
    eps * (eps / (qH + 1 : ℝ≥0∞) - ((t.choose w * n ^ w : ℕ) : ℝ≥0∞)⁻¹) ≤
      Pr{let b ← hardRelationExperiment (Assay.mkGenerable G X (n + 1) base)
          (FiatShamir.cmaReduction
            ((SigmaProtocol.parallel (Assay.mkSigma G X (n + 1)) t).restrictChallenges
              (Assay.SparseChallenge.toDigits (t := t) (w := w) (n := n)))
            (Assay.mkGenerable G X (n + 1) base) M
            (ChallengeVerifyProtocol.restrictTranscript
              (ChallengeVerifyProtocol.parallelSpecialSim (Assay.mkSpecialSim G X (n + 1)) t)
              (Assay.SparseChallenge.toDigits (t := t) (w := w) (n := n)))
            adv qH)}[b = true] :=
  Assay.mkSignatureSparse_euf_cma_bound G X n k hk base M t w adv qS qH hQ

end MultiKey

section MultiTarget

open OracleSpec OracleComp
open scoped ENNReal

example (G : Type) [Group G] [SampleableType G] (X : Type) [MulAction G X] [DecidableEq X]
    (s : ℕ) [NeZero s] [Fact (1 < s)] (base : ProbComp X)
    (adv : (Fin s → X) → ProbComp (Fin s → G)) :
    Pr{let r ← hardRelationExperiment (Assay.mkGenerable G X s base) adv}[r = true] ≤
      2 * Pr{let r ← (hardRelationExperiment (Assay.gaGenerable G X base)
        (Assay.mkSelfReduction G X s adv))}[r = true] :=
  Assay.mkSelfReduction_bound G X s base adv

example (G : Type) [Group G] [SampleableType G] (X : Type) [MulAction G X] [DecidableEq X]
    (s : ℕ) [NeZero s] [Fact (1 < s)]
    [Fintype G] (k : ℕ) (hk : ∀ x : X, Nat.card (MulAction.stabilizer G x) ≤ k)
    (base : ProbComp X) (M : Type) [DecidableEq M] (t : ℕ)
    (adv : SignatureAlg.UnforgeableAdversary (Assay.mkSignature G X s base M t))
    (qS qH : ℕ)
    (hQ : ∀ pk, FiatShamir.signHashQueryBound (M := M) (Commit := Fin t → X)
      (Chal := Fin t → Fin s) (S' := (Fin t → X) × (Fin t → G)) (oa := adv.main pk) qS qH) :
    let eps :=
      SignatureAlg.unforgeableAdvantage
          (FiatShamir.runtime (Commit := Fin t → X) (Chal := Fin t → Fin s) M) adv -
        (qS : ℝ≥0∞) * (qS + qH) * ((k : ℝ≥0∞) / Fintype.card G) ^ t
    eps * (eps / (qH + 1 : ℝ≥0∞) - ((s : ℝ≥0∞) ^ t)⁻¹) ≤
      2 * Pr{let b ← (hardRelationExperiment (Assay.gaGenerable G X base)
          (Assay.mkSelfReduction G X s
            (FiatShamir.cmaReduction (SigmaProtocol.parallel (Assay.mkSigma G X s) t)
              (Assay.mkGenerable G X s base) M
              (ChallengeVerifyProtocol.restrictTranscript
                (ChallengeVerifyProtocol.parallelSpecialSim (Assay.mkSpecialSim G X s) t) id)
              adv qH)))}[b = true] :=
  Assay.mkSignature_euf_cma_twoKey_bound G X s k hk base M t adv qS qH hQ

example (G : Type) [Group G] [SampleableType G] (X : Type) [MulAction G X] [DecidableEq X]
    (n : ℕ) [NeZero n]
    [Fintype G] (k : ℕ) (hk : ∀ x : X, Nat.card (MulAction.stabilizer G x) ≤ k)
    (base : ProbComp X) (M : Type) [DecidableEq M] (t w : ℕ) [Fact (w ≤ t)]
    (adv : SignatureAlg.UnforgeableAdversary (Assay.mkSignatureSparse G X n base M t w))
    (qS qH : ℕ)
    (hQ : ∀ pk, FiatShamir.signHashQueryBound (M := M) (Commit := Fin t → X)
      (Chal := Assay.SparseChallenge t w n) (S' := (Fin t → X) × (Fin t → G))
      (oa := adv.main pk) qS qH) :
    let eps :=
      SignatureAlg.unforgeableAdvantage
          (FiatShamir.runtime (Commit := Fin t → X) (Chal := Assay.SparseChallenge t w n) M)
          adv -
        (qS : ℝ≥0∞) * (qS + qH) * ((k : ℝ≥0∞) / Fintype.card G) ^ t
    eps * (eps / (qH + 1 : ℝ≥0∞) - ((t.choose w * n ^ w : ℕ) : ℝ≥0∞)⁻¹) ≤
      2 * Pr{let b ← (hardRelationExperiment (Assay.gaGenerable G X base)
          (Assay.mkSelfReduction G X (n + 1)
            (FiatShamir.cmaReduction
              ((SigmaProtocol.parallel (Assay.mkSigma G X (n + 1)) t).restrictChallenges
                (Assay.SparseChallenge.toDigits (t := t) (w := w) (n := n)))
              (Assay.mkGenerable G X (n + 1) base) M
              (ChallengeVerifyProtocol.restrictTranscript
                (ChallengeVerifyProtocol.parallelSpecialSim (Assay.mkSpecialSim G X (n + 1)) t)
                (Assay.SparseChallenge.toDigits (t := t) (w := w) (n := n)))
              adv qH)))}[b = true] :=
  Assay.mkSignatureSparse_euf_cma_twoKey_bound G X n k hk base M t w adv qS qH hQ

end MultiTarget

section MultiRound

open OracleSpec OracleComp RoundByRound
open scoped ENNReal

example {rounds : ℕ} (games : KnowledgeExtractionFamily rounds) {PK M : Type}
    {r : PK → games.Witness → Bool} [DecidableEq games.FSQuery]
    [∀ context message, Decidable (games.rejects context message)] [Inhabited games.Witness]
    (hr : GenerableRelation PK games.Witness r) (statement : PK → M → games.Statement)
    (hrel : ∀ pk m w, games.relation (statement pk m) w → r pk w = true)
    {error : Fin rounds → ℝ≥0∞} (hgames : games.ExtensionalConditions error)
    (forger : PK → OracleComp (unifSpec + games.fsSpec) (M × games.FSProof)) {q : ℕ}
    (hq : ∀ pk, IsQueryBoundP (forger pk) (fun t => t.isRight = true) q) :
    Pr{let b ← Assay.MultiRound.nmaExperiment games hr statement forger}[b = true] ≤
      Pr{let b ← hardRelationExperiment hr
          (Assay.MultiRound.nmaKeyRecovery games r statement forger)}[b = true] +
        ((q + rounds : ℕ) : ℝ≥0∞) * ⨆ round, error round :=
  Assay.MultiRound.prEvent_nmaExperiment_le games hr statement hrel hgames forger hq

attribute [local instance] KnowledgeExtractionFamily.fsSpec.sampleable in
open KnowledgeExtractionFamily in
example {rounds : ℕ} (games : KnowledgeExtractionFamily rounds) {PK M : Type}
    {r : PK → games.Witness → Bool} [DecidableEq games.FSQuery]
    [∀ context message, Decidable (games.rejects context message)] [Inhabited games.Witness]
    [∀ round, Inhabited (games.Message round)] [∀ round, Inhabited (games.Challenge round)]
    (hr : GenerableRelation PK games.Witness r) (statement : PK → M → games.Statement)
    (hrel : ∀ pk m w, games.relation (statement pk m) w → r pk w = true)
    {error : Fin rounds → ℝ≥0∞} (hgames : games.ExtensionalConditions error)
    (P : games.FSProver games.Witness) (sim : games.Statement → ProbComp games.FSTranscript)
    {ζ β : ℝ≥0∞}
    (hinj : ∀ pk sk, (pk, sk) ∈ support hr.gen → Function.Injective (statement pk))
    (hsim : ∀ pk sk, (pk, sk) ∈ support hr.gen → ∀ msg,
      letI : MeasurableSpace games.FSTranscript := ⊤;
      measureETVDist (P.honestTranscript (statement pk msg) sk) (sim (statement pk msg)) ≤ ζ)
    (hpoint : ∀ pk sk, (pk, sk) ∈ support hr.gen → ∀ msg (round : Fin rounds)
      (query : games.FSQuery),
      Pr{let tr ← P.honestTranscript (statement pk msg) sk}[
        games.fsPoint (statement pk msg) tr.1.messages tr.2 round = query] ≤ β)
    (adv : SignatureAlg.UnforgeableAdversary (fsSignatureAlg P hr.gen statement))
    {qS qH : ℕ} (hQ : ∀ pk, fsCmaQueryBound (adv.main pk) qS qH) :
    SignatureAlg.unforgeableAdvantage (ProbCompRuntime.rom games.fsSpec) adv ≤
      Pr{let b ← hardRelationExperiment hr
          (Assay.MultiRound.nmaKeyRecovery games r statement
            (fsNmaForger sim statement adv.main))}[b = true] +
        ((qH + rounds : ℕ) : ℝ≥0∞) * (⨆ round, error round) +
        (qS * ζ + (qS * qH + qS.choose 2 * rounds) * (rounds * β)) :=
  Assay.MultiRound.unforgeableAdvantage_le games hr statement hrel hgames P sim hinj hsim hpoint
    adv hQ

example {rounds : ℕ} (games : KnowledgeExtractionFamily rounds) {PK M : Type}
    {r : PK → games.Witness → Bool} [DecidableEq games.FSQuery]
    [∀ context message, Decidable (games.rejects context message)]
    [DecidableEq games.ChainKey] [DecidableEq games.ChainQuery] [Inhabited games.Witness]
    (hr : GenerableRelation PK games.Witness r) (statement : PK → M → games.Statement)
    (hrel : ∀ pk m w, games.relation (statement pk m) w → r pk w = true)
    {error : Fin rounds → ℝ≥0∞} (hgames : games.ExtensionalConditions error) {β : ℝ≥0∞}
    (hchallenge : ∀ (round : Fin rounds) (challenge : games.Challenge round),
      Pr{let u ← games.sampleChallenge round}[u = challenge] ≤ β)
    (hextend : ∀ round context message challenge context' message' challenge',
      games.extend round context message challenge =
        games.extend round context' message' challenge' → challenge = challenge')
    (forger : PK → OracleComp (unifSpec + games.chainSpec) (M × games.FSProof)) {q : ℕ}
    (hq : ∀ pk, IsQueryBoundP (forger pk) (fun t => t.isRight = true) q) :
    Pr{let b ← Assay.MultiRound.chainNmaExperiment games hr statement forger}[b = true] ≤
      Pr{let b ← hardRelationExperiment hr
          (Assay.MultiRound.nmaKeyRecovery games r statement
            fun pk => games.chainAdversary (forger pk))}[b = true] +
        ((q + rounds : ℕ) : ℝ≥0∞) * (⨆ round, error round) +
        (((q + rounds : ℕ) : ℝ≥0∞) * β +
          ((q + rounds : ℕ) : ℝ≥0∞) * ((q + rounds : ℕ) : ℝ≥0∞) * (2 * β)) :=
  Assay.MultiRound.prEvent_chainNmaExperiment_le games hr statement hrel hgames hchallenge
    hextend forger hq

attribute [local instance] KnowledgeExtractionFamily.chainSpec.sampleable in
open KnowledgeExtractionFamily in
example {rounds : ℕ} (games : KnowledgeExtractionFamily rounds) {PK M : Type}
    {r : PK → games.Witness → Bool} [DecidableEq games.FSQuery]
    [∀ context message, Decidable (games.rejects context message)]
    [DecidableEq games.ChainKey] [DecidableEq games.ChainQuery] [Inhabited games.Witness]
    [∀ round, Inhabited (games.Message round)] [∀ round, Inhabited (games.Challenge round)]
    (hr : GenerableRelation PK games.Witness r) (statement : PK → M → games.Statement)
    (hrel : ∀ pk m w, games.relation (statement pk m) w → r pk w = true)
    {error : Fin rounds → ℝ≥0∞} (hgames : games.ExtensionalConditions error)
    (P : games.FSProver games.Witness) (sim : games.Statement → ProbComp games.FSTranscript)
    {ζ β δ : ℝ≥0∞}
    (hinj : ∀ pk sk, (pk, sk) ∈ support hr.gen → Function.Injective (statement pk))
    (hsim : ∀ pk sk, (pk, sk) ∈ support hr.gen → ∀ msg,
      letI : MeasurableSpace games.FSTranscript := ⊤;
      measureETVDist (P.honestTranscript (statement pk msg) sk) (sim (statement pk msg)) ≤ ζ)
    (hpoint : ∀ pk sk, (pk, sk) ∈ support hr.gen → ∀ msg (round : Fin rounds)
      (query : games.FSQuery),
      Pr{let tr ← P.honestTranscript (statement pk msg) sk}[
        games.fsPoint (statement pk msg) tr.1.messages tr.2 round = query] ≤ β)
    (hchallenge : ∀ (round : Fin rounds) (challenge : games.Challenge round),
      Pr{let u ← games.sampleChallenge round}[u = challenge] ≤ δ)
    (hextend : ∀ round context message challenge context' message' challenge',
      games.extend round context message challenge =
        games.extend round context' message' challenge' → challenge = challenge')
    (adv : SignatureAlg.UnforgeableAdversary (fsChainSignatureAlg P hr.gen statement))
    {qS qH : ℕ}
    (hH : ∀ pk, (adv.main pk).IsQueryBoundP
      (SignatureAlg.IsHashQuery (hs := games.chainSpec) (M := M) (S := games.FSProof)) qH)
    (hS : ∀ pk, (adv.main pk).IsQueryBoundP
      (SignatureAlg.IsSignQuery (hs := games.chainSpec) (M := M) (S := games.FSProof)) qS) :
    SignatureAlg.unforgeableAdvantage (ProbCompRuntime.rom games.chainSpec) adv ≤
      Pr{let b ← hardRelationExperiment hr
          (Assay.MultiRound.nmaKeyRecovery games r statement
            (fsNmaForger sim statement (chainCmaAdversary P hr.gen statement adv).main))}[
              b = true] +
        ((qH + qS * rounds + rounds : ℕ) : ℝ≥0∞) * (⨆ round, error round) +
        (qS * ζ + (qS * ((qH + qS * rounds : ℕ) : ℝ≥0∞) + qS.choose 2 * rounds) *
          (rounds * β)) +
        (((qH + qS * rounds + rounds : ℕ) : ℝ≥0∞) * δ +
          ((qH + qS * rounds + rounds : ℕ) : ℝ≥0∞) * ((qH + qS * rounds + rounds : ℕ) : ℝ≥0∞) *
            (2 * δ)) :=
  Assay.MultiRound.unforgeableAdvantage_fsChainSignatureAlg_le games hr statement hrel hgames P
    sim hinj hsim hpoint hchallenge hextend adv hH hS

-- The generic VOLE-in-the-head proof has round-by-round knowledge.
example (S K F C : Type) [Field K] [Field F] [Algebra K F] {τ L m c : ℕ} (d : ℕ) [NeZero τ]
    {X : Fin τ → Type} [Fintype F] [DecidableEq F] [Fintype C]
    [∀ e, Fintype (X e)] [∀ e, DecidableEq (X e)] [∀ e, Nonempty (X e)]
    [SampleableType C] [SampleableType F] (hash : C → Fin m → Fin L → F)
    (f : S → Fin c → MvPolynomial (Fin L) F) (mask : S → Fin (d - 1) → Fin L → F)
    (ι : ∀ e, X e → F) {n0 : ℕ}
    (hhash : Assay.Vole.CatchesNonzero K hash n0)
    (hf : ∀ s j, (f s j).totalDegree ≤ d) (hι : ∀ e, Function.Injective (ι e))
    (hkey : Function.Injective (Assay.Vole.keySum ι)) {k : ℕ} (hk0 : 0 < k)
    (hk : ∀ e, k ≤ Fintype.card (X e)) :
    (Assay.MultiRound.voleGames K d hash f mask ι).ExtensionalConditions
      (Assay.MultiRound.voleError F C n0 c d X k) :=
  Assay.MultiRound.voleGames_extensionalConditions hash f mask ι hhash hf hι hkey hk0 hk

-- Round-by-round knowledge of the VOLE-in-the-head proof on a committed response function.
example {S F X C B : Type} [Field F] {L m c d : ℕ} [Fintype F] [DecidableEq F] [Fintype X]
    [Fintype C] [Fintype B] [SampleableType C] [SampleableType B] [SampleableType X]
    (hash : C → Fin m → Fin L → F) (bat : B → Fin c → F)
    (f : S → Fin c → MvPolynomial (Fin L) F) (mask : S → Fin (d - 1) → Fin L → F) (ι : X → F)
    {n0 nb : ℕ} (hhash : Assay.Vole.CatchesNonzero F hash n0)
    (hbat : Assay.Vole.BatchesNonzero bat nb) (hf : ∀ s j, (f s j).totalDegree ≤ d)
    (hι : Function.Injective ι) :
    (Assay.MultiRound.responseGames d hash bat f mask ι).ExtensionalConditions
      (Assay.MultiRound.responseError X C B n0 nb d) :=
  Assay.MultiRound.responseGames_extensionalConditions hash bat f mask ι hhash hbat hf hι

-- FAEST's ZK hash batches constraints: a nonzero vector is cancelled by few keys.
example {F T : Type} [Field F] [Fintype F] [DecidableEq F] [Fintype T] {c : ℕ} (ιT : T → F) :
    Assay.Vole.BatchesNonzero (Assay.Vole.twoPointBatch (c := c) ιT)
      ((c - 1) * Fintype.card F ^ 2 * Fintype.card T + Fintype.card F ^ 2 * Fintype.card T) :=
  Assay.Vole.batchesNonzero_twoPointBatch ιT

-- Counting both points, for an injective second-point map.
example {F T : Type} [Field F] [Fintype F] [DecidableEq F] [Fintype T] {c : ℕ} {ιT : T → F}
    (hιT : Function.Injective ιT) :
    Assay.Vole.BatchesNonzero (Assay.Vole.twoPointBatch (c := c) ιT)
      (Fintype.card F ^ 2 * Fintype.card T + c * (c - 1) * Fintype.card F ^ 2) :=
  Assay.Vole.batchesNonzero_twoPointBatch_of_injective hιT

-- Padding the prover's messages keeps the round-by-round errors.
example {rounds : ℕ} (games : KnowledgeExtractionFamily rounds) (Aux : Fin rounds → Type)
    {error : Fin rounds → ℝ≥0∞} (h : games.ExtensionalConditions error) :
    (games.pad Aux).ExtensionalConditions error :=
  games.extensionalConditions_pad Aux h

-- Extra queries to a lazy random oracle leave the output's law unchanged.
example {ι : Type} [DecidableEq ι] {spec : OracleSpec.{0, 0} ι}
    [∀ t, SampleableType (spec.Range t)] {α : Type} [MeasurableSpace α]
    (extra : (t : (unifSpec + spec).Domain) → OracleComp (unifSpec + spec) Unit)
    (oa : OracleComp (unifSpec + spec) α) (cache : spec.QueryCache) :
    𝒟[(simulateQ spec.romImpl (simulateQ (Assay.RandomOracle.withExtra extra) oa)).run' cache] =
      𝒟[(simulateQ spec.romImpl oa).run' cache] :=
  Assay.RandomOracle.evalDist_run'_simulateQ_withExtra extra oa cache

-- A router whose target points decode to their queries is a traced random oracle.
example {ι ι' τ : Type} [DecidableEq ι] [DecidableEq ι'] {hs : OracleSpec.{0, 0} ι}
    {ht : OracleSpec.{0, 0} ι'} [∀ t, SampleableType (hs.Range t)]
    [∀ t, SampleableType (ht.Range t)]
    (route : Assay.RandomOracle.Mirror hs × τ → (t : ι) →
      Option (Σ t' : ι', ht.Range t' ≃ hs.Range t))
    (record : Assay.RandomOracle.Mirror hs × τ → ι → ι' → τ) (decode : ι' → ι)
    (hdec : ∀ s t t' e, route s t = some ⟨t', e⟩ → decode t' = t) {α : Type}
    (oa : OracleComp (unifSpec + hs) α) (s₀ : Assay.RandomOracle.Mirror hs × τ)
    (c₀ : ht.QueryCache) (h₀ : Assay.RandomOracle.RouteInv decode (s₀, c₀)) :
    (fun z => (z.1.1, z.1.2.1)) <$>
        (simulateQ ht.romImpl
          ((simulateQ (Assay.RandomOracle.routeImpl route record) oa).run s₀)).run c₀ =ᵈ
      (simulateQ (tracedOracleImpl hs) oa).run s₀.1 :=
  Assay.RandomOracle.evalDist_routeImpl_run route record decode hdec oa s₀ c₀ h₀

end MultiRound

section ChosenMessage

open OracleComp OracleSpec
open scoped ENNReal

-- The chosen-message advantage is the stateful experiment with the scheme's own signer.
example {ι : Type} [DecidableEq ι] {hs : OracleSpec.{0, 0} ι} [∀ t, SampleableType (hs.Range t)]
    {M PK SK S : Type} [DecidableEq M]
    (alg : SignatureAlg (OracleComp (unifSpec + hs)) M PK SK S) (keygen : ProbComp (PK × SK))
    (hkeygen : alg.keygen = liftM keygen) (adv : SignatureAlg.UnforgeableAdversary alg) :
    SignatureAlg.unforgeableAdvantage (ProbCompRuntime.rom hs) adv =
      𝒟[Assay.RandomOracle.cmaExperiment keygen alg.verify
        (Assay.RandomOracle.realSigner alg.sign) adv.main] {true} :=
  Assay.RandomOracle.unforgeableAdvantage_eq_cmaExperiment alg keygen hkeygen adv

-- Signers close in total variation, up to a cost per cache entry, give close experiments.
example {ι : Type} [DecidableEq ι] {hs : OracleSpec.{0, 0} ι} [∀ t, SampleableType (hs.Range t)]
    {M PK SK S : Type} [DecidableEq M] (keygen : ProbComp (PK × SK))
    (verify : PK → M → S → OracleComp (unifSpec + hs) Bool)
    (signer₁ signer₂ : PK → SK → M → hs.QueryCache → ProbComp (S × hs.QueryCache))
    {ζ β g : ℝ≥0∞} (R : hs.QueryCache → ℝ≥0∞) (hR0 : R ∅ = 0)
    (hRgrow : ∀ c t u, R (c.cacheQuery t u) ≤ R c + 1)
    (hclose : ∀ pk sk, (pk, sk) ∈ support keygen → ∀ msg c,
      letI : MeasurableSpace (S × hs.QueryCache) := ⊤;
      measureETVDist (signer₁ pk sk msg c) (signer₂ pk sk msg c) ≤ ζ + R c * β)
    (hgrow : ∀ pk sk, (pk, sk) ∈ support keygen → ∀ msg c,
      ∀ z ∈ support (signer₁ pk sk msg c), R z.2 ≤ R c + g)
    (main : PK → OracleComp ((unifSpec + hs) + (M →ₒ S)) (M × S)) {qS qH : ℕ}
    (hS : ∀ pk, (main pk).IsQueryBoundP
      (fun t => Assay.RandomOracle.cmaSignQuery hs M S t = true) qS)
    (hH : ∀ pk, (main pk).IsQueryBoundP
      (fun t => Assay.RandomOracle.cmaHashQuery hs M S t = true) qH) :
    𝒟[Assay.RandomOracle.cmaExperiment keygen verify signer₂ main] {true} ≤
        𝒟[Assay.RandomOracle.cmaExperiment keygen verify signer₁ main] {true} +
          (qS * ζ + (qS * qH + qS.choose 2 * g) * β) ∧
      𝒟[Assay.RandomOracle.cmaExperiment keygen verify signer₁ main] {true} ≤
        𝒟[Assay.RandomOracle.cmaExperiment keygen verify signer₂ main] {true} +
          (qS * ζ + (qS * qH + qS.choose 2 * g) * β) :=
  Assay.RandomOracle.cmaExperiment_le_of_signer_close keygen verify signer₁ signer₂ R hR0 hRgrow
    hclose hgrow main hS hH

-- On any stateful handler (such as random-oracle caches beside an ideal cipher), signers close
-- in total variation, up to a cost per hash query, give close experiments.
example {ι σ : Type} {hs : OracleSpec.{0, 0} ι} {M PK SK S : Type}
    (impl : QueryImpl (unifSpec + hs) (StateT σ ProbComp)) (init : σ)
    (keygen : ProbComp (PK × SK)) (verify : PK → M → S → OracleComp (unifSpec + hs) Bool)
    (signer₁ signer₂ : PK → SK → M → σ → ProbComp (S × σ))
    {ζ β g : ℝ≥0∞} (R : σ → ℝ≥0∞) (hR0 : R init = 0)
    (hRhash : ∀ t s, ∀ z ∈ support ((impl (.inr t)).run s), R z.2 ≤ R s + 1)
    (hRunif : ∀ n s, ∀ z ∈ support ((impl (.inl n)).run s), R z.2 ≤ R s)
    (hclose : ∀ pk sk, (pk, sk) ∈ support keygen → ∀ msg s,
      letI : MeasurableSpace (S × σ) := ⊤;
      measureETVDist (signer₁ pk sk msg s) (signer₂ pk sk msg s) ≤ ζ + R s * β)
    (hgrow : ∀ pk sk, (pk, sk) ∈ support keygen → ∀ msg s,
      ∀ z ∈ support (signer₁ pk sk msg s), R z.2 ≤ R s + g)
    (main : PK → OracleComp ((unifSpec + hs) + (M →ₒ S)) (M × S)) {qS qH : ℕ}
    (hS : ∀ pk, (main pk).IsQueryBoundP
      (fun t => Assay.RandomOracle.cmaSignQuery hs M S t = true) qS)
    (hH : ∀ pk, (main pk).IsQueryBoundP
      (fun t => Assay.RandomOracle.cmaHashQuery hs M S t = true) qH) :
    measureETVDist (Assay.RandomOracle.cmaExperimentOn impl init keygen verify signer₁ main)
      (Assay.RandomOracle.cmaExperimentOn impl init keygen verify signer₂ main) ≤
      qS * ζ + (qS * qH + qS.choose 2 * g) * β :=
  Assay.RandomOracle.measureETVDist_cmaExperimentOn_le impl init keygen verify signer₁ signer₂ R
    hR0 hRhash hRunif hclose hgrow main hS hH

-- Fresh salts: a scheme drawing a uniform salt per signing is close to the signer whose salted
-- oracle is private and fresh.
example {ι : Type} [DecidableEq ι] {hs : OracleSpec.{0, 0} ι} [∀ t, SampleableType (hs.Range t)]
    {R V : Type} [SampleableType R] (c : Assay.RandomOracle.SaltCode V)
    {M PK SK Sig : Type} [DecidableEq M] {N : ℕ} [Inhabited Sig] [SampleableType V] [Fintype V]
    (keygen : ProbComp (PK × SK))
    (verify : PK → M → Sig → OracleComp (unifSpec + Assay.RandomOracle.saltedSpec hs R) Bool)
    {sign saltedSign : PK → SK → M → OracleComp (unifSpec + Assay.RandomOracle.saltedSpec hs R) Sig}
    (hsign : ∀ pk sk msg, sign pk sk msg =
      (liftM ($ᵗ V : ProbComp V) : OracleComp (unifSpec + Assay.RandomOracle.saltedSpec hs R) V) >>=
        fun v => Assay.RandomOracle.fixedSaltSign c saltedSign v pk sk msg)
    (main : PK → OracleComp ((unifSpec + Assay.RandomOracle.saltedSpec hs R) + (M →ₒ Sig)) (M × Sig))
    (hbound : ∀ pk, IsQueryBoundP (main pk)
      (fun t => Assay.RandomOracle.isSignQuery hs R M Sig t = true) N)
    {qH qV : ℕ}
    (hmain : ∀ pk, IsQueryBoundP (main pk)
      (fun t => Assay.RandomOracle.isSaltedCmaQuery hs R M Sig t = true) qH)
    (hverify : ∀ pk msg σ, IsQueryBoundP (verify pk msg σ)
      (fun t => Assay.RandomOracle.isSaltedPubQuery hs R t = true) qV) :
    𝒟[Assay.RandomOracle.cmaExperiment keygen verify (Assay.RandomOracle.realSigner sign) main]
        {true} ≤
      𝒟[Assay.RandomOracle.cmaExperiment keygen verify
          (Assay.RandomOracle.freshSaltSigner saltedSign) main] {true} +
        (qH + qV : ℕ) * (2 * N / Fintype.card V) + N.choose 2 / Fintype.card V :=
  Assay.RandomOracle.cmaExperiment_le_freshSaltSigner c keygen verify hsign main hbound hmain
    hverify

-- A programming signer: the game is the overlay forger's, plus the judge hitting a programmed
-- input.
example {ι₁ ι₂ : Type} {hs₁ : OracleSpec.{0, 0} ι₁} {hs₂ : OracleSpec.{0, 0} ι₂} {M S : Type}
    [DecidableEq ι₁] [DecidableEq ι₂] [∀ t, SampleableType (hs₁.Range t)]
    [∀ t, SampleableType (hs₂.Range t)] [DecidableEq M]
    {PK SK α : Type} (keygen : ProbComp (PK × SK))
    (sim : PK → M → OracleComp (Assay.RandomOracle.SimSpec hs₁ hs₂) S)
    (main : PK → OracleComp ((unifSpec + (hs₁ + hs₂)) + (M →ₒ S)) α)
    (judge : PK → α → QueryLog (M →ₒ S) → OracleComp (unifSpec + hs₁) Bool) :
    Pr{let b ← Assay.RandomOracle.signerGame (hs := hs₁ + hs₂) keygen
        (fun pk _ => Assay.RandomOracle.progSigner (sim pk)) main
        (fun pk a log => simulateQ (Assay.RandomOracle.liftLeft hs₂) (judge pk a log))}[
          b = true] ≤
      Pr{let b ← keygen >>= fun x => (simulateQ hs₁.romImpl (do
          let w ← Assay.RandomOracle.overlayForger (sim x.1) (main x.1)
          judge x.1 w.1 w.2.2)).run' ∅}[b = true] +
      Pr{let z ← keygen >>= fun x =>
          (simulateQ hs₁.romImpl
            (Assay.RandomOracle.overlayJudged (sim x.1) (main x.1) (judge x.1))).run ∅}[
            z.1.1.1 = true ∧ ∃ t, z.1.1.2 t ≠ none ∧ z.1.2.1.1 t ≠ none] :=
  Assay.RandomOracle.signerGame_progSigner_le keygen sim main judge

-- Salt-retry signing: the chosen-message game is the programming simulator's, up to repeated or
-- known salts, hidden rejected digests and the core's simulation distance.
example {R X : Type} [SampleableType R] {ι₂ : Type} [DecidableEq ι₂] {hs₂ : OracleSpec.{0, 0} ι₂}
    [∀ t, SampleableType (hs₂.Range t)] {k K : ℕ} {S PK SK A : Type} (keygen : ProbComp (PK × SK))
    (verify : PK → ByteArray → S →
      OracleComp (unifSpec + Assay.RandomOracle.retrySpec R hs₂) Bool)
    (init : PK → SK → ProbComp A) (attempt : PK → SK → A → R → Option (ProbComp X))
    (enc : X → Assay.RandomOracle.SaltK k → S) (fail : S)
    (draw : PK → ByteArray → ProbComp (S × Option (ByteArray × R))) {δ : ENNReal}
    (hδ : ∀ pk sk, (pk, sk) ∈ support keygen → ∀ msg,
      letI : MeasurableSpace (S × Option (ByteArray × R)) := ⊤
      measureETVDist ((fun z => (z.1, z.2.2)) <$>
        Assay.RandomOracle.retryCore (init pk sk) (attempt pk sk) enc fail K msg)
        (draw pk msg) ≤ δ)
    (main : PK → OracleComp (Assay.RandomOracle.CmaSpec R hs₂ S) (ByteArray × S)) {qS qH qV : ℕ}
    (hS : ∀ pk, (main pk).IsQueryBoundP (fun t =>
      Assay.RandomOracle.cmaSignQuery (Assay.RandomOracle.retrySpec R hs₂) ByteArray S t = true)
        qS)
    (hH : ∀ pk, (main pk).IsQueryBoundP (fun t =>
      Assay.RandomOracle.cmaHashQuery (Assay.RandomOracle.retrySpec R hs₂) ByteArray S t = true)
        qH)
    (hV : ∀ pk msg sig, (verify pk msg sig).IsQueryBoundP (fun t => t.isRight = true) qV) :
    𝒟[Assay.RandomOracle.cmaExperiment keygen verify
        (Assay.RandomOracle.realSigner fun pk sk =>
          Assay.RandomOracle.retrySign (init pk sk) (attempt pk sk) enc fail K) main] {true} ≤
      𝒟[Assay.RandomOracle.cmaExperiment keygen verify
          (fun pk _ => Assay.RandomOracle.progSigner
            (Assay.RandomOracle.retrySim (hs₂ := hs₂) (draw pk))) main] {true} +
        (qS * (K.choose 2 / Fintype.card (Assay.RandomOracle.SaltK k)) +
          (qS * qH + qS.choose 2 * K) * (K / Fintype.card (Assay.RandomOracle.SaltK k))) +
        qS * (K * ((qH + qV + qS) / Fintype.card (Assay.RandomOracle.SaltK k))) + qS * δ :=
  Assay.RandomOracle.cmaExperiment_retrySign_le keygen verify init attempt enc fail draw hδ main
    hS hH hV

-- A retrying core whose attempts return uniform solutions of `f a y = t`, for maps with
-- nonempty fibres of one size, is within the chance that all `K` attempts fail of drawing an
-- accepted attempt directly.
example {R X A S Y : Type} [SampleableType R] [Fintype R] [DecidableEq R] [Fintype Y]
    [SampleableType Y] {k : ℕ} (init : ProbComp A) (f : A → Y → R) (g : A → Y → X)
    (F : A → ℕ) (hF : ∀ a y, (Finset.univ.filter fun y' => f a y' = f a y).card = F a)
    (enc : X → Assay.RandomOracle.SaltK k → S) (fail : S) (K : ℕ) (msg : ByteArray) :
    letI : MeasurableSpace (S × Option (ByteArray × R)) := ⊤
    measureETVDist
        ((fun z => (z.1, z.2.2)) <$> Assay.RandomOracle.retryCore init
          (fun a => Assay.RandomOracle.preimageAttempt (f a) (g a)) enc fail K msg)
        (init >>= fun a => Assay.RandomOracle.acceptedDraw (k := k)
          ((fun y => (g a y, f a y)) <$> ($ᵗ Y : ProbComp Y)) enc msg) ≤
      ∑' a, Pr{let y ← init}[y = a] *
        ((Finset.univ.filter fun t => t ∉ Finset.univ.image (f a)).card /
          (Fintype.card R : ℝ≥0∞)) ^ K :=
  Assay.RandomOracle.measureETVDist_retryCore_preimage_le init f g F hF enc fail K msg

-- A collision among the selected queries of a lazy random oracle has probability at most q² ε.
example {ι N : Type} {spec : OracleSpec.{0, 0} ι} [DecidableEq N] [DecidableEq ι]
    [∀ t, SampleableType (spec.Range t)]
    (graph : ι → Bool) (nodeOut : (t : ι) → spec.Range t → N)
    (ε : ℝ≥0∞) (hε : ε ≠ ⊤)
    (hspread : ∀ t, graph t = true → ∀ W : Finset N,
      Pr{let y ← ($ᵗ spec.Range t : ProbComp (spec.Range t))}[nodeOut t y ∈ W] ≤ W.card * ε)
    {α : Type} (oa : OracleComp (unifSpec + spec) α) {q : ℕ}
    (hq : IsQueryBoundP oa (fun t => Sum.elim (fun _ => false) graph t = true) q) :
    Pr{let z ← (simulateQ spec.romImpl oa).run ∅}[
        Assay.RandomOracle.NodeCollision graph nodeOut z.2] ≤ (q : ℝ≥0∞) ^ 2 * ε :=
  Assay.RandomOracle.prEvent_nodeCollision_le graph nodeOut ε hε hspread oa hq

end ChosenMessage

section Sampling

open OracleComp MeasureTheory
open scoped ENNReal

-- After a common prefix, a bound on the continuations over its support bounds the distance.
example {α β : Type} [MeasurableSpace β] (oa : ProbComp α) (f g : α → ProbComp β) {δ : ℝ≥0∞}
    (h : ∀ a ∈ support oa, measureETVDist (f a) (g a) ≤ δ) :
    measureETVDist (oa >>= f) (oa >>= g) ≤ δ :=
  Assay.RandomOracle.measureETVDist_bind_le_of_mem_support oa f g h

-- The same off an event, plus the event's probability.
example {α β : Type} [MeasurableSpace β] (oa : ProbComp α) (f g : α → ProbComp β)
    (E : α → Prop) {δ : ℝ≥0∞} (h : ∀ a ∈ support oa, ¬ E a → measureETVDist (f a) (g a) ≤ δ) :
    measureETVDist (oa >>= f) (oa >>= g) ≤ Pr{let a ← oa}[E a] + δ :=
  Assay.RandomOracle.measureETVDist_bind_le_prEvent_add oa f g E h

-- A uniform value read injectively as bytes lies in `B` with probability at most `|B| / |V|`.
example {V : Type} [Fintype V] [SampleableType V] (f : V → ByteArray)
    (hf : Function.Injective f) (B : Set ByteArray) :
    Pr{let v ← ($ᵗ V)}[f v ∈ B] ≤ (B.encard : ℝ≥0∞) / Fintype.card V :=
  Assay.RandomOracle.prEvent_uniform_mem_le f hf B

-- The last `n` bytes of a uniform byte string lie in `B` with probability at most `|B| / 2^(8n)`.
example (m n : ℕ) [SampleableType {b : ByteArray // b.size = m + n}] (B : Set ByteArray) :
    Pr{let v ← ($ᵗ {b : ByteArray // b.size = m + n})}[v.1.extract m (m + n) ∈ B] ≤
      (B.encard : ℝ≥0∞) / 2 ^ (8 * n) :=
  Assay.RandomOracle.prEvent_uniform_suffix_mem_le m n B

-- Masking a uniform string of `n` bytes by a fixed `A < 2^(8n)` leaves it uniform.
example (n A : ℕ) (hA : A < 2 ^ (8 * n)) :
    (fun x : {b : ByteArray // b.size = n} => Assay.toLE (A ^^^ Assay.ofLE x.1) n) <$>
        ($ᵗ {b : ByteArray // b.size = n} : ProbComp _) =ᵈ
      Subtype.val <$> ($ᵗ {b : ByteArray // b.size = n} : ProbComp _) :=
  Assay.RandomOracle.uniformBytes_xor_evalDistEq n A hA

end Sampling

section ChallengeOracle

open OracleComp OracleSpec
open scoped ENNReal

-- The challenge game on `D₀` is won at most the challenge advantage more often than on `D₁`.
example {Z R : Type} (D₀ D₁ : Z → ProbComp R)
    (adv : OracleComp (Assay.RandomOracle.ChalSpec Z R) Bool) :
    Pr{let b ← Assay.RandomOracle.chalGame D₀ adv}[b = true] ≤
      Pr{let b ← Assay.RandomOracle.chalGame D₁ adv}[b = true] +
        Assay.RandomOracle.chalAdvantage D₀ D₁ adv :=
  Assay.RandomOracle.prEvent_chalGame_le D₀ D₁ adv

-- A relayed adversary has the same advantage against the families it relays to.
example {Z R Z' R' : Type} (G₀ G₁ : Z' → ProbComp R') (D₀ D₁ : Z → ProbComp R)
    (impl : Z → OracleComp (Assay.RandomOracle.ChalSpec Z' R') R)
    (h₀ : ∀ z, simulateQ (Assay.RandomOracle.chalImpl G₀) (impl z) = D₀ z)
    (h₁ : ∀ z, simulateQ (Assay.RandomOracle.chalImpl G₁) (impl z) = D₁ z)
    (adv : OracleComp (Assay.RandomOracle.ChalSpec Z R) Bool) :
    Assay.RandomOracle.chalAdvantage D₀ D₁ adv =
      Assay.RandomOracle.chalAdvantage G₀ G₁
        (simulateQ (Assay.RandomOracle.chalRelay impl) adv) :=
  Assay.RandomOracle.chalAdvantage_eq_chalRelay G₀ G₁ D₀ D₁ impl h₀ h₁ adv

-- Swapping a sampling signer's distribution costs the advantage of the named reduction.
example {Z R ι M PK SK S T α : Type} [DecidableEq ι] {hs : OracleSpec ι}
    [∀ t, SampleableType (hs.Range t)] (keygen : ProbComp (PK × SK))
    (A : PK → SK → M → hs.QueryCache → ProbComp (Z × T))
    (B : PK → SK → M → T → R → ProbComp (S × hs.QueryCache)) (D₀ D₁ : Z → ProbComp R)
    (main : PK → OracleComp ((unifSpec + hs) + (M →ₒ S)) α)
    (judge : PK → α → QueryLog (M →ₒ S) → OracleComp (unifSpec + hs) Bool) :
    Pr{let b ← Assay.RandomOracle.signerGame keygen
        (Assay.RandomOracle.samplingSigner A B D₀) main judge}[b = true] ≤
      Pr{let b ← Assay.RandomOracle.signerGame keygen
          (Assay.RandomOracle.samplingSigner A B D₁) main judge}[b = true] +
        Assay.RandomOracle.chalAdvantage D₀ D₁
          (Assay.RandomOracle.signerReduction keygen A B main judge) :=
  Assay.RandomOracle.signerGame_le_chalAdvantage keygen A B D₀ D₁ main judge

-- Swapping a signer that samples from a secret-keyed family costs the keyed advantage of the
-- named reduction, which sees only the public key.
example {Z R ι M PK SK S T α : Type} [DecidableEq ι] {hs : OracleSpec ι}
    [∀ t, SampleableType (hs.Range t)] (keygen : ProbComp (PK × SK))
    (A : PK → M → hs.QueryCache → ProbComp (Z × T))
    (B : PK → M → T → R → ProbComp (S × hs.QueryCache)) (D₀ D₁ : PK × SK → Z → ProbComp R)
    (main : PK → OracleComp ((unifSpec + hs) + (M →ₒ S)) α)
    (judge : PK → α → QueryLog (M →ₒ S) → OracleComp (unifSpec + hs) Bool) :
    Pr{let b ← Assay.RandomOracle.signerGame keygen
        (Assay.RandomOracle.keyedSamplingSigner A B D₀) main judge}[b = true] ≤
      Pr{let b ← Assay.RandomOracle.signerGame keygen
          (Assay.RandomOracle.keyedSamplingSigner A B D₁) main judge}[b = true] +
        Assay.RandomOracle.keyedChalAdvantage keygen D₀ D₁
          (Assay.RandomOracle.keyedSignerReduction A B main judge) :=
  Assay.RandomOracle.signerGame_le_keyedChalAdvantage keygen A B D₀ D₁ main judge

-- The views of keyed trees with marked paths look ideal, depth by depth, at the keyed
-- generator's challenge advantages of the named relays.
example {K X Y Z : Type} [SampleableType K] (T : Z → Assay.RandomOracle.KeyedTree K X Y)
    (gen : K → X → Y) (hgen : ∀ z, (T z).gen = gen) (ideal : X → ProbComp Y)
    (hsplit : ∀ z α, (T z).marked α = true → α < (T z).inner →
      (fun o => ((T z).childKeys α o, (T z).reveal α o)) <$> ((T z).points α).mapM ideal =ᵈ
        (do
          let kl ← $ᵗ K
          let kr ← $ᵗ K
          let r ← (T z).reveal α <$> ((T z).points α).mapM ideal
          pure ((kl, kr), r)))
    (adv : OracleComp (Assay.RandomOracle.ChalSpec Z (Assay.RandomOracle.TreeView K Y)) Bool)
    (D : ℕ) :
    Pr{let b ← Assay.RandomOracle.chalGame
        (fun z => do let k ← $ᵗ K; pure ((T z).realView 0 k)) adv}[b = true] ≤
      Pr{let b ← Assay.RandomOracle.chalGame
          (fun z => do let k ← $ᵗ K; (T z).hybridView ideal D k) adv}[b = true] +
        ∑ d ∈ Finset.range D, Assay.RandomOracle.chalAdvantage
          (Assay.RandomOracle.keyedReal gen) (Assay.RandomOracle.keyedIdeal ideal)
          (simulateQ (Assay.RandomOracle.chalRelay
            (Assay.RandomOracle.KeyedTree.treeRelay T ideal d)) adv) :=
  Assay.RandomOracle.KeyedTree.prEvent_chalGame_hybridView_le T gen hgen ideal hsplit adv D

end ChallengeOracle

section SyncEncoding

open OracleComp OracleSpec SyncSignatureAlg in
-- A synchronized signature scheme on encodings of another's keys and signatures: the decoding
-- adversary wins against the other scheme at least as often, with the same signing queries.
example {ι : Type} {spec : OracleSpec ι} {M PK SK S E WPK Raw : Type} [DecidableEq E]
    [DecidableEq M] [DecidableEq S] [DecidableEq Raw]
    (alg : SyncSignatureAlg (OracleComp spec) M PK SK S E)
    (wire : SyncSignatureAlg (OracleComp spec) M WPK SK Raw E)
    (encodePK : PK → WPK) (encode : E → S → Raw) (read : E → Raw → S)
    (hkeygen : wire.keygen = (fun keys => (encodePK keys.1, keys.2)) <$> alg.keygen)
    (hsign : ∀ sk e msg, wire.sign sk e msg = Option.map (encode e) <$> alg.sign sk e msg)
    (hverify : ∀ pk e msg raw, wire.verify (encodePK pk) e msg raw = true →
      raw = encode e (read e raw) ∧ alg.verify pk e msg (read e raw) = true)
    (runtime : ProbCompRuntime (OracleComp spec))
    (adv : UnforgeableAdversary spec WPK E M Raw) :
    wire.strongUnforgeableAdvantage runtime adv ≤
      alg.strongUnforgeableAdvantage runtime
        (Assay.SyncEncoding.reduce encodePK encode read adv) :=
  Assay.SyncEncoding.strongUnforgeableAdvantage_le_reduce alg wire encodePK encode read hkeygen
    hsign hverify runtime adv

end SyncEncoding

section SyncHierarchy

open OracleComp OracleSpec SyncSignatureAlg in
-- Two-level synchronized signatures: an adversary against the scheme whose outer epochs certify
-- seed-derived inner keys wins at most as often as the named outer reduction plus, summed over the
-- outer epochs, the named inner reductions.
example {M PK₁ SK₁ S₁ E₁ PK₂ SK₂ S₂ E₂ R : Type} [SampleableType R] [SampleableType (E₁ → R)]
    [Fintype E₁] [DecidableEq E₁] [DecidableEq E₂] [DecidableEq M] [DecidableEq S₁]
    [DecidableEq PK₂] [DecidableEq S₂]
    (outer : SyncSignatureAlg ProbComp PK₂ PK₁ SK₁ S₁ E₁) (signOuter : SK₁ → E₁ → PK₂ → S₁)
    (inner : SyncSignatureAlg ProbComp M PK₂ SK₂ S₂ E₂) (innerKey : R → PK₂ × SK₂)
    (hsign : ∀ sk e msg, outer.sign sk e msg = pure (some (signOuter sk e msg)))
    (hkey : inner.keygen = innerKey <$> ($ᵗ R))
    (adv : UnforgeableAdversary unifSpec PK₁ (E₁ × E₂) M (S₁ × PK₂ × S₂)) :
    (Assay.SyncHierarchy.scheme outer signOuter inner innerKey).strongUnforgeableAdvantage
        ProbCompRuntime.probComp adv ≤
      outer.strongUnforgeableAdvantage ProbCompRuntime.probComp
          (Assay.SyncHierarchy.outerReduction inner innerKey adv) +
        ∑ guess, inner.strongUnforgeableAdvantage ProbCompRuntime.probComp
          (Assay.SyncHierarchy.innerReduction outer signOuter inner innerKey guess adv) :=
  Assay.SyncHierarchy.strongUnforgeableAdvantage_le outer signOuter inner innerKey hsign hkey adv

end SyncHierarchy

section Canonical

open OracleSpec OracleComp SigmaProtocol
open scoped ENNReal

example (G : Type) [Group G] [SampleableType G] (H : Type) [Group H] (X : Type)
    [MulAction G X] [MulAction H X] [SMulCommClass G H X] [DecidableEq X]
    (cf : Assay.CanonicalForm H X) :
    SpeciallySound (Assay.canonSigma G X cf) :=
  Assay.canonSigma_speciallySound G X cf

example (G : Type) [Group G] [SampleableType G] (H : Type) [Group H] (X : Type)
    [MulAction G X] [MulAction H X] [SMulCommClass G H X] [DecidableEq X]
    (cf : Assay.CanonicalForm H X) :
    (Assay.canonSigma G X cf).PerfectHVZK (Assay.canonSimTranscript G X cf) :=
  Assay.canonSigma_perfectHVZK G X cf

example (G : Type) [Group G] [SampleableType G] (H : Type) [Group H] (X : Type)
    [MulAction G X] [MulAction H X] [SMulCommClass G H X] [DecidableEq X]
    (cf : Assay.CanonicalForm H X)
    [Fintype G] (k : ℕ) (hk : ∀ x : X, Nat.card {g : G // g • x ∈ MulAction.orbit H x} ≤ k)
    (base : ProbComp X) (M : Type) [DecidableEq M] (t : ℕ)
    (adv : SignatureAlg.UnforgeableAdversary (Assay.canonSignature G X cf base M t))
    (qS qH : ℕ)
    (hQ : ∀ pk, FiatShamir.signHashQueryBound (M := M) (Commit := Fin t → X)
      (Chal := Fin t → Bool) (S' := (Fin t → X) × (Fin t → G)) (oa := adv.main pk) qS qH) :
    let eps :=
      SignatureAlg.unforgeableAdvantage
          (FiatShamir.runtime (Commit := Fin t → X) (Chal := Fin t → Bool) M) adv -
        (qS : ℝ≥0∞) * (qS + qH) * ((k : ℝ≥0∞) / Fintype.card G) ^ t
    eps * (eps / (qH + 1 : ℝ≥0∞) - ((2 : ℝ≥0∞) ^ t)⁻¹) ≤
      Pr{let b ← hardRelationExperiment (Assay.canonGenerable G X cf base)
          (FiatShamir.cmaReduction (SigmaProtocol.parallel (Assay.canonSigma G X cf) t)
            (Assay.canonGenerable G X cf base) M
            (ChallengeVerifyProtocol.parallelTranscript (Assay.canonSimTranscript G X cf) t)
            adv qH)}[b = true] :=
  Assay.canonSignature_euf_cma_bound G X cf k hk base M t adv qS qH hQ

example (G : Type) [Group G] [SampleableType G] (H : Type) [Group H] (X : Type)
    [MulAction G X] [MulAction H X] [SMulCommClass G H X] [DecidableEq X]
    (cf : Assay.CanonicalForm H X)
    [Fintype G] (k : ℕ) (hk : ∀ x : X, Nat.card {g : G // g • x ∈ MulAction.orbit H x} ≤ k)
    (base : ProbComp X) (M : Type) [DecidableEq M] (t w : ℕ) [Fact (w ≤ t)]
    (adv : SignatureAlg.UnforgeableAdversary
      (Assay.canonSignatureFixedWeight G X cf base M t w))
    (qS qH : ℕ)
    (hQ : ∀ pk, FiatShamir.signHashQueryBound (M := M) (Commit := Fin t → X)
      (Chal := Assay.FixedWeight t w) (S' := (Fin t → X) × (Fin t → G))
      (oa := adv.main pk) qS qH) :
    let eps :=
      SignatureAlg.unforgeableAdvantage
          (FiatShamir.runtime (Commit := Fin t → X) (Chal := Assay.FixedWeight t w) M) adv -
        (qS : ℝ≥0∞) * (qS + qH) * ((k : ℝ≥0∞) / Fintype.card G) ^ t
    eps * (eps / (qH + 1 : ℝ≥0∞) - ((t.choose w : ℕ) : ℝ≥0∞)⁻¹) ≤
      Pr{let b ← hardRelationExperiment (Assay.canonGenerable G X cf base)
          (FiatShamir.cmaReduction
            ((SigmaProtocol.parallel (Assay.canonSigma G X cf) t).restrictChallenges
              (Assay.FixedWeight.toBits (t := t) (w := w)))
            (Assay.canonGenerable G X cf base) M
            (ChallengeVerifyProtocol.restrictTranscript
              (ChallengeVerifyProtocol.parallelSpecialSim (Assay.canonSpecialSim G X cf) t)
              (Assay.FixedWeight.toBits (t := t) (w := w)))
            adv qH)}[b = true] :=
  Assay.canonSignatureFixedWeight_euf_cma_bound G X cf k hk base M t w adv qS qH hQ

example (G : Type) [Group G] [SampleableType G] (H : Type) [Group H] (X : Type)
    [MulAction G X] [MulAction H X] [SMulCommClass G H X] [DecidableEq X]
    (cf : Assay.CanonicalForm H X) (s : ℕ) [NeZero s] :
    SpeciallySound (Assay.mkCanonSigma G X cf s) :=
  Assay.mkCanonSigma_speciallySound G X cf s

example (G : Type) [Group G] [SampleableType G] (H : Type) [Group H] (X : Type)
    [MulAction G X] [MulAction H X] [SMulCommClass G H X] [DecidableEq X]
    (cf : Assay.CanonicalForm H X) (n : ℕ) [NeZero n]
    [Fintype G] (k : ℕ) (hk : ∀ x : X, Nat.card {g : G // g • x ∈ MulAction.orbit H x} ≤ k)
    (base : ProbComp X) (M : Type) [DecidableEq M] (t w : ℕ) [Fact (w ≤ t)]
    (adv : SignatureAlg.UnforgeableAdversary
      (Assay.mkCanonSignatureSparse G X cf n base M t w))
    (qS qH : ℕ)
    (hQ : ∀ pk, FiatShamir.signHashQueryBound (M := M) (Commit := Fin t → X)
      (Chal := Assay.SparseChallenge t w n) (S' := (Fin t → X) × (Fin t → G))
      (oa := adv.main pk) qS qH) :
    let eps :=
      SignatureAlg.unforgeableAdvantage
          (FiatShamir.runtime (Commit := Fin t → X) (Chal := Assay.SparseChallenge t w n)
            M) adv -
        (qS : ℝ≥0∞) * (qS + qH) * ((k : ℝ≥0∞) / Fintype.card G) ^ t
    eps * (eps / (qH + 1 : ℝ≥0∞) - ((t.choose w * n ^ w : ℕ) : ℝ≥0∞)⁻¹) ≤
      Pr{let b ← hardRelationExperiment (Assay.mkCanonGenerable G X cf (n + 1) base)
          (FiatShamir.cmaReduction
            ((SigmaProtocol.parallel (Assay.mkCanonSigma G X cf (n + 1)) t
              ).restrictChallenges (Assay.SparseChallenge.toDigits (t := t) (w := w) (n := n)))
            (Assay.mkCanonGenerable G X cf (n + 1) base) M
            (ChallengeVerifyProtocol.restrictTranscript
              (ChallengeVerifyProtocol.parallelSpecialSim (Assay.mkCanonSpecialSim G X cf (n + 1)) t)
              (Assay.SparseChallenge.toDigits (t := t) (w := w) (n := n)))
            adv qH)}[b = true] :=
  Assay.mkCanonSignatureSparse_euf_cma_bound G X cf n k hk base M t w adv qS qH hQ

end Canonical

section SeedTree

-- GGM seed tree: re-expanding a published ancestor's seed recovers the leaf seed.
example {S : Type} (expand : S → Bool → S) (root : S) {v ℓ : List Bool} (h : v <+: ℓ) :
    Assay.SeedTree.seedAt expand root ℓ =
      Assay.SeedTree.descend expand
        (Assay.SeedTree.seedAt expand root v) (ℓ.drop v.length) :=
  Assay.SeedTree.seedAt_eq_descend_of_cover expand root h

-- GGM seed tree: in a prefix-free leaf set, every revealed leaf has a published
-- ancestor (cover completeness).
example {L : Set (List Bool)} {P : List Bool → Prop} {ℓ : List Bool}
    (hL : Assay.SeedTree.PrefixFree L) (hℓ : ℓ ∈ L) (hP : P ℓ) :
    ∃ v, Assay.SeedTree.InCover L P v ∧ v <+: ℓ :=
  Assay.SeedTree.exists_inCover_prefix hL hℓ hP

-- GGM seed tree: only revealed leaves have a published ancestor (cover soundness).
example {L : Set (List Bool)} {P : List Bool → Prop} {v ℓ : List Bool}
    (hv : Assay.SeedTree.InCover L P v) (hℓ : ℓ ∈ L) (hpre : v <+: ℓ) : P ℓ :=
  Assay.SeedTree.mem_of_inCover_prefix hv hℓ hpre

-- GGM seed tree: the leaves of a complete tree are prefix-free.
example (d : ℕ) : Assay.SeedTree.PrefixFree (Assay.SeedTree.depthLeaves d) :=
  Assay.SeedTree.prefixFree_depthLeaves d

end SeedTree

section Kat

-- Known-answer-test harness: decoding the hexadecimal encoding of bytes returns the bytes.
example (b : ByteArray) : Assay.Kat.Hex.decode (Assay.Kat.Hex.encode b) = .ok b :=
  Assay.Kat.Hex.decode_encode b

-- Known-answer-test harness: draws from a stream that expands the seed are its consecutive
-- slices.
example (expand : ByteArray → ByteArray) (seed : ByteArray) (m n : Nat) :
    let r := Assay.Kat.Harness.RandomBytes.ofExpansion expand
    let (a, s) := r.draw (r.init seed) m
    let (b, _) := r.draw s n
    a = (expand seed).extract 0 m ∧ b = (expand seed).extract m (m + n) :=
  Assay.Kat.Harness.RandomBytes.draw_ofExpansion expand seed m n

-- Known-answer-test harness: a signed message, in either layout, splits back into the message
-- and the signature it was joined from.
example (l : Assay.Kat.Rsp.SignedLayout) (msg sig : ByteArray) :
    l.message (l.join msg sig) msg.size = msg ∧ l.signature (l.join msg sig) msg.size = sig :=
  ⟨l.message_join msg sig, l.signature_join msg sig⟩

end Kat

section Vole

-- Heap order: a node and its sibling have no common descendant; two ancestors of a node are
-- comparable.
example {c a : ℕ} (hc : 2 ≤ c) (h : Assay.HeapOrder.IsAncestor c a)
    (hs : Assay.HeapOrder.IsAncestor (c ^^^ 1) a) : False :=
  Assay.HeapOrder.not_isAncestor_both hc h hs

example {i j a : ℕ} (hi : Assay.HeapOrder.IsAncestor i a) (hj : Assay.HeapOrder.IsAncestor j a) :
    Assay.HeapOrder.IsAncestor i j ∨ Assay.HeapOrder.IsAncestor j i :=
  Assay.HeapOrder.IsAncestor.total hi hj

-- VOLE from seeds: the verifier's row is the prover's row minus `u` where the hidden leaf's
-- label has bit `j` set.
example {N κ : ℕ} {M : Type} [AddCommGroup M] (label : Fin N → Fin κ → Bool) (r : Fin N → M)
    (δ : Fin N) (j : Fin κ) :
    Assay.Vole.voleQ label r δ j =
      Assay.Vole.voleV label r j - Assay.Vole.bitCoeff (label δ j) • Assay.Vole.voleU r :=
  Assay.Vole.voleQ_eq label r δ j

-- VOLE from seeds: the verifier's row does not depend on the hidden leaf's string.
example {N κ : ℕ} {M : Type} [AddCommGroup M] (label : Fin N → Fin κ → Bool)
    {r r' : Fin N → M} (δ : Fin N) (h : ∀ x, x ≠ δ → r x = r' x) (j : Fin κ) :
    Assay.Vole.voleQ label r δ j = Assay.Vole.voleQ label r' δ j :=
  Assay.Vole.voleQ_congr label δ h j

-- The VOLE correlation `Q = V - u • Δ`.
example {N κ ℓ : ℕ} {A F : Type} [CommRing A] [CommRing F] [Algebra A F] (β : Fin κ → F)
    (label : Fin N → Fin κ → Bool) (r : Fin N → Fin ℓ → A) (δ : Fin N) (i : Fin ℓ) :
    Assay.Vole.key β label r δ i =
      Assay.Vole.tag β label r i - Assay.Vole.voleU r i • Assay.Vole.globalKey β label δ :=
  Assay.Vole.key_eq β label r δ i

-- Linear maps preserve a VOLE correlation.
example {ℓ m : ℕ} {A F : Type} [CommRing A] [CommRing F] [Algebra A F]
    (H : Fin m → Fin ℓ → A) {u : Fin ℓ → A} {V Q : Fin ℓ → F} {Δ : F}
    (hQ : ∀ i, Q i = V i - u i • Δ) (r : Fin m) :
    Assay.Vole.hashTags H Q r = Assay.Vole.hashTags H V r - Assay.Vole.hashBits H u r • Δ :=
  Assay.Vole.hashTags_key H hQ r

example {ℓ m : ℕ} {K : Type} [CommRing K] [IsDomain K] [Fintype K] [DecidableEq K]
    {e : Fin ℓ → K} (he : e ≠ 0) (b : Fin m → K) :
    (Finset.univ.filter fun H : Fin m → Fin ℓ → K => Assay.Vole.hashBits H e = b).card ≤
      Fintype.card K ^ ((ℓ - 1) * m) :=
  Assay.Vole.card_hashBits_eq_le he b

-- The systematic hash `[I | M]` sends a nonzero vector to zero for few `M`.
example {m n : ℕ} {K : Type} [CommRing K] [IsDomain K] [Fintype K] [DecidableEq K]
    {e : Fin (m + n) → K} (he : e ≠ 0) :
    (Finset.univ.filter fun M : Fin m → Fin n → K =>
      Assay.Vole.hashBits (Assay.Vole.identityHash M) e = 0).card ≤
      Fintype.card K ^ ((n - 1) * m) :=
  Assay.Vole.card_identityHash_eq_zero_le he

-- Repetitions with their own bits and blocks of `Δ`.
example {ℓ m τ : ℕ} {A F : Type} [CommRing A] [CommRing F] [Algebra A F]
    (H : Fin m → Fin ℓ → A) {u : Fin τ → Fin ℓ → A} {V Q : Fin ℓ → F} {Δ : Fin τ → F}
    (hQ : ∀ i, Q i = V i - ∑ e, u e i • Δ e) (r : Fin m) :
    Assay.Vole.hashTags H Q r =
      Assay.Vole.hashTags H V r - ∑ e, Assay.Vole.hashBits H (u e) r • Δ e :=
  Assay.Vole.hashTags_blockKey H hQ r

-- A nonzero combination of independent blocks takes a value on few points.
example {K F X : Type} [Ring K] [AddCommGroup F] [Module K F] [DecidableEq F] [Fintype X]
    [DecidableEq X] {L : ℕ} (ι : Fin L → X → F) {l0 : Fin L} (hι : Function.Injective (ι l0))
    (E : Fin L → K) (hE : IsUnit (E l0)) (b : F) :
    (Finset.univ.filter fun g : Fin L → X => ∑ l, E l • ι l (g l) = b).card ≤
      Fintype.card X ^ (L - 1) :=
  Assay.Vole.card_sum_smul_eq_le ι hι E hE b

-- QuickSilver completeness.
example {σ F : Type} [Field F] {f : MvPolynomial σ F} {d : ℕ} (h : f.totalDegree ≤ d)
    {V w : σ → F} (hf : MvPolynomial.eval w f = 0) (Δ : F) :
    Assay.Vole.checkValue f d (fun i => V i + w i * Δ) Δ =
      ∑ j ∈ Finset.range d, (Assay.Vole.checkPoly f d V w).coeff j * Δ ^ j :=
  Assay.Vole.check_complete h hf Δ

-- QuickSilver soundness: a false constraint passes for at most `d` values of `Δ`.
example {σ F : Type} [Field F] [Fintype F] [DecidableEq F] {f : MvPolynomial σ F} {d : ℕ}
    (h : f.totalDegree ≤ d) {V w : σ → F} (hf : MvPolynomial.eval w f ≠ 0) (c : ℕ → F) :
    (Finset.univ.filter fun Δ => Assay.Vole.checkValue f d (fun i => V i + w i * Δ) Δ =
      ∑ j ∈ Finset.range d, c j * Δ ^ j).card ≤ d :=
  Assay.Vole.card_check_le h hf c

-- The algebra of `checkPoly`: sums, products at added bounds, raised bounds, constants,
-- variables, homogeneous constraints.
example {σ F : Type} [Field F] (f g : MvPolynomial σ F) (d : ℕ) (V w : σ → F) :
    Assay.Vole.checkPoly (f + g) d V w =
      Assay.Vole.checkPoly f d V w + Assay.Vole.checkPoly g d V w :=
  Assay.Vole.checkPoly_add f g d V w

example {σ F ι : Type} [Field F] (s : Finset ι) (f : ι → MvPolynomial σ F) (d : ℕ)
    (V w : σ → F) :
    Assay.Vole.checkPoly (∑ i ∈ s, f i) d V w = ∑ i ∈ s, Assay.Vole.checkPoly (f i) d V w :=
  Assay.Vole.checkPoly_sum s f d V w

example {σ F : Type} [Field F] {h : MvPolynomial σ F} {k D : ℕ} (hh : h.IsHomogeneous k)
    (hk : k ≤ D) (V w : σ → F) :
    Assay.Vole.checkPoly h D V w =
      MvPolynomial.aeval (fun i => Assay.Vole.line (V i) (w i)) h * Polynomial.X ^ (D - k) :=
  Assay.Vole.checkPoly_of_isHomogeneous hh hk V w

example {σ F : Type} [Field F] {f g : MvPolynomial σ F} {d e : ℕ} (hf : f.totalDegree ≤ d)
    (hg : g.totalDegree ≤ e) (V w : σ → F) :
    Assay.Vole.checkPoly (f * g) (d + e) V w =
      Assay.Vole.checkPoly f d V w * Assay.Vole.checkPoly g e V w :=
  Assay.Vole.checkPoly_mul hf hg V w

example {σ F : Type} [Field F] {f : MvPolynomial σ F} {d : ℕ} (hf : f.totalDegree ≤ d) (k : ℕ)
    (V w : σ → F) :
    Assay.Vole.checkPoly f (k + d) V w = Polynomial.X ^ k * Assay.Vole.checkPoly f d V w :=
  Assay.Vole.checkPoly_raise hf k V w

example {σ F : Type} [Field F] (c : F) (d : ℕ) (V w : σ → F) :
    Assay.Vole.checkPoly (MvPolynomial.C c) d V w = Polynomial.C c * Polynomial.X ^ d :=
  Assay.Vole.checkPoly_C c d V w

example {σ F : Type} [Field F] (i : σ) (V w : σ → F) :
    Assay.Vole.checkPoly (MvPolynomial.X i) 1 V w = Assay.Vole.line (V i) (w i) :=
  Assay.Vole.checkPoly_X i V w

example {σ F : Type} [Field F] {f : MvPolynomial σ F} (c : F) (d : ℕ) (V w : σ → F) :
    Assay.Vole.checkPoly (MvPolynomial.C c * f) d V w =
      Polynomial.C c * Assay.Vole.checkPoly f d V w :=
  Assay.Vole.checkPoly_C_mul c d V w

-- The verifier's value: raising the bound multiplies by `Δ^k`; renaming reads the keys through it.
example {σ F : Type} [Field F] {f : MvPolynomial σ F} {d : ℕ} (hf : f.totalDegree ≤ d) (k : ℕ)
    (Q : σ → F) (Δ : F) :
    Assay.Vole.checkValue f (k + d) Q Δ = Δ ^ k * Assay.Vole.checkValue f d Q Δ :=
  Assay.Vole.checkValue_raise hf k Q Δ

example {σ τ F : Type} [Field F] (e : σ → τ) (f : MvPolynomial σ F) (d : ℕ) (Q : τ → F) (Δ : F) :
    Assay.Vole.checkValue (MvPolynomial.rename e f) d Q Δ = Assay.Vole.checkValue f d (Q ∘ e) Δ :=
  Assay.Vole.checkValue_rename e f d Q Δ

example {F : Type} [Field F] {c L : ℕ} (f : Fin c → MvPolynomial (Fin L) F) (γ : Fin c → F)
    (d : ℕ) (Q : Fin L → F) (Δ : F) :
    Assay.Vole.checkValue (Assay.Vole.batch f γ) d Q Δ =
      ∑ k, γ k * Assay.Vole.checkValue (f k) d Q Δ :=
  Assay.Vole.checkValue_batch f γ d Q Δ

example {F : Type} [Field F] {c L : ℕ} (f : Fin c → MvPolynomial (Fin L) F) (γ : Fin c → F)
    (d : ℕ) (V w : Fin L → F) :
    Assay.Vole.checkPoly (Assay.Vole.batch f γ) d V w =
      ∑ k, Polynomial.C (γ k) * Assay.Vole.checkPoly (f k) d V w :=
  Assay.Vole.checkPoly_batch f γ d V w

-- One round with a bad first challenge: `Pr[bad] + k / |β|`.
example {α β : Type} [Fintype α] [Fintype β] (P : α × β → Prop) [DecidablePred P]
    (A : α → Prop) [DecidablePred A] {k : ℕ}
    (h : ∀ a, ¬ A a → (Finset.univ.filter fun b => P (a, b)).card ≤ k) :
    (Finset.univ.filter P).card ≤
      (Finset.univ.filter A).card * Fintype.card β + Fintype.card α * k :=
  Assay.Vole.card_filter_prod_le_add P A h


-- The generic VOLE-in-the-head proof is complete.
example {K F : Type} [Field K] [Field F] [Algebra K F] {τ L m c d : ℕ} {X : Fin τ → Type}
    [NeZero τ] (f : Fin c → MvPolynomial (Fin L) F) (hf : ∀ k, (f k).totalDegree ≤ d)
    (A : Fin m → Fin L → F) (γ : Fin c → F) (M : Fin (d - 1) → Fin L → F)
    {u : Fin τ → Fin L → K} (hu : Assay.Vole.Consistent u)
    (hsat : Assay.Vole.Satisfies f (u 0)) (V : Fin L → F) (ι : ∀ e, X e → F) (x : ∀ e, X e) :
    Assay.Vole.Accepts f A γ M u V (Assay.Vole.hashF A (Assay.Vole.liftBits (u 0)))
      (Assay.Vole.hashF A V)
      (fun j : Fin d =>
        (Assay.Vole.checkPoly (Assay.Vole.batch f γ) d V fun i => algebraMap K F (u 0 i)).coeff j +
          (Assay.Vole.maskPoly M V (Assay.Vole.liftBits (u 0))).coeff j)
      ι x :=
  Assay.Vole.accepts_honest f hf A γ M hu hsat V ι x

-- Uniform matrices over the bits catch every nonzero bit vector but a `|K|^-m` share.
example {K F : Type} [Field K] [Field F] [Algebra K F] [Fintype K] [DecidableEq K]
    [DecidableEq F] {L m : ℕ} :
    Assay.Vole.CatchesNonzero K
      (Assay.Vole.matrixHash (F := F) : (Fin m → Fin L → K) → Fin m → Fin L → F)
      (Fintype.card K ^ ((L - 1) * m)) :=
  Assay.Vole.catchesNonzero_matrixHash

-- Inconsistent bits survive a hash family that catches nonzero bits for at most `n` keys.
example {K F C : Type} [Field K] [Field F] [Algebra K F] [DecidableEq F] [Fintype C]
    {τ L m n : ℕ} [NeZero τ] {hash : C → Fin m → Fin L → F}
    (hhash : Assay.Vole.CatchesNonzero K hash n) {u : Fin τ → Fin L → K}
    (hu : ¬ Assay.Vole.Consistent u) :
    (Finset.univ.filter fun h => ¬ Assay.Vole.Separates (hash h) u).card ≤ n :=
  Assay.Vole.card_not_separates_le hhash hu

-- A separating hash lets at most a `1 / k` share of the keys through the consistency check.
example {K F : Type} [Field K] [Field F] [Algebra K F] [DecidableEq F]
    {τ L m : ℕ} {X : Fin τ → Type} [∀ e, Fintype (X e)] [∀ e, DecidableEq (X e)] [NeZero τ]
    {A : Fin m → Fin L → F} {u : Fin τ → Fin L → K} (hsep : Assay.Vole.Separates A u)
    (V : Fin L → F) (uh Vh : Fin m → F) {ι : ∀ e, X e → F}
    (hι : ∀ e, Function.Injective (ι e)) {k : ℕ} (hk : ∀ e, k ≤ Fintype.card (X e)) :
    (Finset.univ.filter fun x : (∀ e, X e) => Assay.Vole.HashPasses A u V uh Vh ι x).card * k ≤
      Fintype.card (∀ e, X e) :=
  Assay.Vole.card_hashPasses_le hsep V uh Vh hι hk

-- A violated constraint vanishes after batching for at most a `|F|^-1` share of `γ`.
example {K F : Type} [Field K] [Field F] [Algebra K F] [Fintype F] [DecidableEq F] {L c : ℕ}
    {f : Fin c → MvPolynomial (Fin L) F} {w : Fin L → K} (hw : ¬ Assay.Vole.Satisfies f w) :
    (Finset.univ.filter fun γ : Fin c → F =>
      MvPolynomial.eval (fun i => algebraMap K F (w i)) (Assay.Vole.batch f γ) = 0).card ≤
      Fintype.card F ^ (c - 1) :=
  Assay.Vole.card_batch_eq_zero_le hw

-- A nonvanishing batched constraint passes masked QuickSilver for at most `d` keys.
example {K F : Type} [Field K] [Field F] [Algebra K F] [Fintype F] [DecidableEq F]
    {τ L c d : ℕ} {X : Fin τ → Type} [∀ e, Fintype (X e)] [NeZero τ] {f : Fin c → MvPolynomial (Fin L) F}
    (hf : ∀ k, (f k).totalDegree ≤ d) {γ : Fin c → F} (M : Fin (d - 1) → Fin L → F)
    {u : Fin τ → Fin L → K} (hu : Assay.Vole.Consistent u)
    (hγ : MvPolynomial.eval (fun i => algebraMap K F (u 0 i)) (Assay.Vole.batch f γ) ≠ 0)
    (V : Fin L → F) (a : Fin d → F) {ι : ∀ e, X e → F}
    (hι : Function.Injective (Assay.Vole.keySum ι)) :
    (Finset.univ.filter fun x : (∀ e, X e) => Assay.Vole.QsPasses f γ M u V a ι x).card ≤ d :=
  Assay.Vole.card_qsPasses_le hf M hu hγ V a hι

-- The odd blocks of size `2 ^ j` hold the leaves whose bit `j` is set.
example {M : Type} [AddCommMonoid M] (g : ℕ → M) (j m : ℕ) :
    ∑ a ∈ Finset.range m, Assay.Vole.blockSum g j (2 * a + 1) =
      ∑ x ∈ Finset.range (2 ^ (j + 1) * m), if x.testBit j then g x else 0 :=
  Assay.Vole.sum_blockSum_odd g j m

-- The verifier's halving on the leaves relabelled around the hidden leaf gives `voleQ`.
example (K : ℕ) (r : Fin (2 ^ K) → ℕ → ZMod 2) (δ : Fin (2 ^ K)) (j : Fin K) :
    Assay.Vole.voleV (Assay.Vole.leafLabel K)
        (fun x => if (x : ℕ) = 0 then 0 else r (Assay.Vole.xorPerm K δ x)) j =
      Assay.Vole.voleQ (Assay.Vole.leafLabel K) r δ j :=
  Assay.Vole.voleV_xorPerm K r δ j

-- Arrays appended one after the other: entry `d` of `A i` sits after the earlier arrays.
example {α : Type} [Inhabited α] (A : ℕ → Array α) (n : ℕ) (acc : Array α) (i : ℕ) (hi : i < n)
    (d : ℕ) (hd : d < (A i).size) :
    ((List.range n).foldl (fun acc i => acc ++ A i) acc)[acc.size +
      ∑ t ∈ Finset.range i, (A t).size + d]! = (A i)[d]! :=
  Assay.getElem!_foldl_append A n acc i hi d hd

-- A polynomial-evaluation hash catches nonzero vectors but a `(N - 1)/|F| + |F|^-m` share.
example {F P : Type} [Field F] [Fintype F] [DecidableEq F] [Fintype P] {N m : ℕ}
    (pt : P → Fin m → F) :
    Assay.Vole.CatchesNonzero F (Assay.Vole.polyHash (N := N) pt)
      ((N - 1) * Fintype.card F ^ m * Fintype.card P + Fintype.card F * Fintype.card P) :=
  Assay.Vole.catchesNonzero_polyHash pt

-- After a lift matrix that keeps nonzero bits nonzero, a family over `F` catches nonzero bits.
example {K F C : Type} [Field K] [Field F] [Algebra K F] [DecidableEq F] [Fintype C]
    {L L' m n : ℕ} {G : C → Fin m → Fin L' → F} (hG : Assay.Vole.CatchesNonzero F G n)
    (M : Fin L' → Fin L → F)
    (hM : ∀ w : Fin L → K, w ≠ 0 → Assay.Vole.hashF M (Assay.Vole.liftBits w) ≠ 0) :
    Assay.Vole.CatchesNonzero K (fun h r i => ∑ j, G h r j * M j i) n :=
  Assay.Vole.catchesNonzero_mul hG M hM

-- Keys read through a bijection keep the bound.
example {K F C D : Type} [Field K] [Field F] [Algebra K F] [DecidableEq F] [Fintype C]
    [Fintype D] {L m n : ℕ} {G : D → Fin m → Fin L → F} (hG : Assay.Vole.CatchesNonzero K G n)
    (e : C ≃ D) : Assay.Vole.CatchesNonzero K (fun c => G (e c)) n :=
  Assay.Vole.catchesNonzero_comp_equiv hG e

-- Packing blocks of bits through independent elements keeps nonzero bits nonzero.
example {K F : Type} [Field K] [Field F] [Algebra K F] {N M k : ℕ} {b : Fin k → F}
    (hb : LinearIndependent K b) {w : Fin (N + M * k) → K} (hw : w ≠ 0) :
    Assay.Vole.hashF (Assay.Vole.packLift (N := N) (M := M) b) (Assay.Vole.liftBits w) ≠ 0 :=
  Assay.Vole.hashF_packLift_ne_zero hb hw

-- The polynomial hash with independent points: about an |F|^-m share of bad keys.
example {F P : Type} [Field F] [Fintype F] [DecidableEq F] [Fintype P] {N m B : ℕ}
    (pt : P → Fin m → F)
    (hB : ∀ w : Fin (N + m) → F, (∃ i : Fin N, w (Fin.castAdd m i) ≠ 0) →
      (∃ s, Assay.Vole.hornerValue w s = 0) →
      (Finset.univ.filter fun p => ∀ r, Assay.Vole.hornerValue w (pt p r) +
        w (Fin.natAdd N r) = 0).card ≤ B) :
    Assay.Vole.CatchesNonzero F (Assay.Vole.polyHash (N := N) pt)
      ((N - 1) * Fintype.card F ^ m * B + Fintype.card F * Fintype.card P) :=
  Assay.Vole.catchesNonzero_polyHash_of_points pt hB

-- With injective points, `B = (N - 1)^m`.
example {F P : Type} [Field F] [Fintype F] [DecidableEq F] [Fintype P] {N m : ℕ}
    {pt : P → Fin m → F} (hpt : Function.Injective pt) :
    Assay.Vole.CatchesNonzero F (Assay.Vole.polyHash (N := N) pt)
      ((N - 1) * Fintype.card F ^ m * (N - 1) ^ m + Fintype.card F * Fintype.card P) :=
  Assay.Vole.catchesNonzero_polyHash_of_injective hpt

-- At most |R|^2 keys of the hash u * s + x are ambiguous between two different s.
example {F R : Type} [Field F] [Fintype F] [DecidableEq F] [Fintype R] (s x : R → F) :
    (Finset.univ.filter fun u : F =>
      ∃ r r', s r ≠ s r' ∧ u * s r + x r = u * s r' + x r').card ≤ Fintype.card R ^ 2 :=
  Assay.Vole.card_affineHash_collision_le s x

-- The hash check on an arbitrary committed response: the passing openings lie on a line.
example {F : Type} [Field F] {L m : ℕ} {A : Fin m → Fin L → F} {S : Finset (F × (Fin L → F))}
    (hS : ∀ p ∈ S, ∀ p' ∈ S, p.1 = p'.1 → p = p') (hA : ¬ Assay.Vole.HashCollinear A S)
    (ut vt : Fin m → F) :
    ∃ u v : Fin L → F, ∀ p ∈ S, Assay.Vole.hashF A p.2 = vt + p.1 • ut → p.2 = v + p.1 • u :=
  Assay.Vole.exists_line_of_not_hashCollinear hS hA ut vt

open Classical in
-- At most `|S|³ · n` hash keys are bad.
example {F C : Type} [Field F] [Fintype C] [DecidableEq F] {L m n : ℕ}
    {hash : C → Fin m → Fin L → F} (hH : Assay.Vole.CatchesNonzero F hash n)
    (S : Finset (F × (Fin L → F))) :
    (Finset.univ.filter fun h => Assay.Vole.HashCollinear (hash h) S).card ≤ S.card ^ 3 * n :=
  Assay.Vole.card_hashCollinear_le hH S

end Vole

section BinaryField

-- The executable product is multiplication in `F₂[x] / (modulus)`.
example (F : Assay.BinaryField) (hF : F.WellFormed) (a b : ℕ) :
    F.elem (F.mul a b) = F.elem a * F.elem b :=
  F.elem_mul hF a b

-- With an irreducible modulus, `inv` is the inverse of a nonzero element.
example (F : Assay.BinaryField) (hF : F.WellFormed) (hirr : Irreducible F.modulus) (a : ℕ)
    (ha : F.elem a ≠ 0) : F.elem a * F.elem (F.inv a) = 1 :=
  F.elem_mul_inv hF hirr a ha

-- The numbers below `2 ^ bits` are exactly the field's elements.
example (F : Assay.BinaryField) (hF : F.WellFormed) :
    Function.Bijective fun a : Fin (2 ^ F.bits) => F.elem a :=
  F.elem_bijective hF

-- The moduli in use are irreducible.
example : Irreducible Assay.BinaryField.field4.modulus := Assay.BinaryField.irreducible_field4
example : Irreducible Assay.BinaryField.field8.modulus := Assay.BinaryField.irreducible_field8
example : Irreducible Assay.BinaryField.field128.modulus := Assay.BinaryField.irreducible_field128
example : Irreducible Assay.BinaryField.field192.modulus := Assay.BinaryField.irreducible_field192
example : Irreducible Assay.BinaryField.field256.modulus := Assay.BinaryField.irreducible_field256
example : Irreducible Assay.BinaryField.field384.modulus := Assay.BinaryField.irreducible_field384
example : Irreducible Assay.BinaryField.field576.modulus := Assay.BinaryField.irreducible_field576
example : Irreducible Assay.BinaryField.field768.modulus := Assay.BinaryField.irreducible_field768

-- Horner's rule in several lanes: lane `j` holds `Σ_{i ≤ k} x_i s_j^(k-i)`.
example (F : Assay.BinaryField) (hF : F.WellFormed) (n : ℕ) (s xs : Array ℕ) (k : ℕ) {j : ℕ}
    (hj : j < n) :
    F.elem (F.hornerFold n s xs k)[j]! =
      ∑ i ∈ Finset.range (k + 1), F.elem xs[i]! * F.elem s[j]! ^ (k - i) :=
  F.hornerFold_spec hF n s xs k hj

-- The Horner loop stays below `2^bits` on inputs below `2^bits`.
example (F : Assay.BinaryField) (hF : F.WellFormed) (n : ℕ) (s xs : Array ℕ)
    (hxs : ∀ i : ℕ, xs[i]! < 2 ^ F.bits) (k j : ℕ) : (F.hornerFold n s xs k)[j]! < 2 ^ F.bits :=
  F.hornerFold_lt hF n s xs hxs k j

-- Byte strings of length `n` are the numbers below `2^(8n)`, little-endian.
example (n : ℕ) : {b : ByteArray // b.size = n} ≃ Fin (2 ^ (8 * n)) := Assay.byteStringEquivFin n
example (b : ByteArray) : Assay.toLE (Assay.ofLE b) b.size = b := Assay.toLE_ofLE b

-- Shift-and-add over the low `n` bits of `a` multiplies `b` by `a mod 2^n`, as polynomials.
example (a b n : ℕ) :
    Assay.toPoly ((List.range n).foldl
      (fun acc d => acc ^^^ ((if a.testBit d then b else 0) <<< d)) 0) =
      Assay.toPoly (a % 2 ^ n) * Assay.toPoly b :=
  Assay.toPoly_foldl_shift a b n

-- Blocks of given widths concatenated from bit `0`: bit `d` of block `k` is bit `d` of `F k`.
example {w F : ℕ → ℕ} {n : ℕ} (hF : ∀ t < n, F t < 2 ^ w t) {k d : ℕ} (hk : k < n)
    (hd : d < w k) :
    (Assay.bitBlocks w F n).testBit (Assay.bitBlockOff w k + d) = (F k).testBit d :=
  Assay.testBit_bitBlocks hF hk hd

end BinaryField

section SecurityLevel

open scoped ENNReal

-- A term within `λ` bits is at most `2^-λ`.
example {level : ℕ} {t : Assay.SecurityLevel.Term} (h : Assay.SecurityLevel.Term.Within level t) :
    t.value ≤ ((2 : ℝ≥0∞) ^ level)⁻¹ :=
  Assay.SecurityLevel.Term.value_le h

-- A bound that meets `λ` bits with any slack is at most `2^-λ`.
example {level s : ℕ} {b : Assay.SecurityLevel.Bound}
    (h : Assay.SecurityLevel.Bound.Meets level s b) :
    b.value ≤ ((2 : ℝ≥0∞) ^ level)⁻¹ :=
  Assay.SecurityLevel.Bound.value_le_of_meets h

-- The check is decided by the kernel: two terms of `2^-130` meet 128 bits with slack 1.
example : Assay.SecurityLevel.Bound.Meets 128 1 [⟨1, 2 ^ 130⟩, ⟨2, 2 ^ 131⟩] := by decide

end SecurityLevel

section Hull

open Matrix

-- For codes with trivial hulls, permutation equivalence is permutation conjugacy of the
-- projection matrices onto the codes along their duals.
example {F ι : Type*} [Field F] [Fintype ι] [DecidableEq ι] {C C' : Submodule F (ι → F)}
    (h : Assay.hull C = ⊥) (h' : Assay.hull C' = ⊥) :
    Assay.ArePermEquivalentLinear C C' ↔ ∃ π : Equiv.Perm ι, ∀ i j,
      LinearMap.toMatrix' (Assay.hullProjection C' h') (π i) (π j) =
        LinearMap.toMatrix' (Assay.hullProjection C h) i j :=
  Assay.arePermEquivalentLinear_iff_of_hull_eq_bot h h'

-- The same for any map preserving the dot product (permutations, signed permutations).
example {F ι : Type*} [Field F] [Fintype ι] {f : (ι → F) ≃ₗ[F] (ι → F)}
    (hf : Assay.IsDotIsometry f) {C C' : Submodule F (ι → F)} (h : Assay.hull C = ⊥)
    (h' : Assay.hull C' = ⊥) :
    C.map (f : (ι → F) →ₗ[F] (ι → F)) = C' ↔
      ∀ x, Assay.hullProjection C' h' x = f (Assay.hullProjection C h (f.symm x)) :=
  Assay.map_eq_iff_hullProjection hf h h'

-- The key check: the hull is trivial iff `G Gᵀ` is invertible.
example {F ι κ : Type*} [Field F] [Fintype ι] [Fintype κ] [DecidableEq κ] (G : Matrix κ ι F)
    (hG : LinearIndependent F G.row) :
    Assay.hull (Assay.spanRows G) = ⊥ ↔ IsUnit (G * Gᵀ).det :=
  Assay.hull_spanRows_eq_bot_iff G hG

end Hull

section MatrixCode

-- For tensors whose slices are linearly independent, matrix code equivalence of the codes
-- spanned by the slices is `GL³` tensor isomorphism.
example {n : ℕ} {F : Type*} [Field F] {T T' : Assay.Tensor3 n F}
    (hT' : LinearIndependent F (Assay.slice T')) :
    Assay.AreMatrixCodeEquivalent (Assay.matrixCode T) (Assay.matrixCode T') ↔
      Assay.AreTensorIsomorphic T T' :=
  Assay.areMatrixCodeEquivalent_iff_areTensorIsomorphic hT'

end MatrixCode

section DiagonalCode

-- The MacWilliams extension theorem: over a finite field, a linear map on a code that
-- preserves Hamming weight is a monomial map.
example {F ι : Type*} [Field F] [Fintype F] [DecidableEq F] [Fintype ι] {C : Submodule F (ι → F)}
    (φ : C →ₗ[F] (ι → F)) (hφ : ∀ c : C, hammingNorm (φ c) = hammingNorm (c : ι → F)) :
    ∃ (π : Equiv.Perm ι) (d : ι → Fˣ), ∀ c : C, Assay.monoCode π d (c : ι → F) = φ c :=
  Assay.exists_monoCode_eq_of_hammingNorm_eq φ hφ

-- Monomial code equivalence is matrix code equivalence of the diagonal codes, over every
-- finite field.
example {F : Type*} [Field F] [Fintype F] {n : ℕ} (C C' : Submodule F (Fin n → F)) :
    Assay.AreMatrixCodeEquivalent (Assay.diagCode C) (Assay.diagCode C') ↔
      Assay.AreMonomialEquivalentLinear C C' :=
  Assay.areMatrixCodeEquivalent_diagCode_iff C C'

-- GI ≤ matrix code equivalence over every finite field.
example (F : Type*) [Field F] [Fintype F] :
    ∃ U : Assay.UniformProjection 2, ∀ (m : ℕ) (G₁ G₂ : SimpleGraph (Fin m)),
      Nonempty (G₁ ≃g G₂) ↔
        Assay.AreMatrixCodeEquivalent (Assay.diagCode (Assay.spanRows (U.rows F m (Assay.adjBool G₁))))
          (Assay.diagCode (Assay.spanRows (U.rows F m (Assay.adjBool G₂)))) :=
  Assay.graphIso_iff_areMatrixCodeEquivalent_diagCode F

end DiagonalCode

section Problems

open OracleSpec OracleComp Matrix
open scoped ENNReal

-- Over a finite field, regular vectors are a fraction `m^w / (w m choose w)` of the vectors of
-- weight `w`.
example (F : Type) [Field F] [DecidableEq F] [Fintype F] (w m : ℕ) :
    (Finset.univ.filter fun x : Fin (w * m) → F => Assay.IsRegular x).card * (w * m).choose w =
      m ^ w * (Finset.univ.filter fun x : Fin (w * m) → F => hammingNorm x = w).card :=
  Assay.card_regular_mul_choose

-- Reduction from syndrome decoding to regular syndrome decoding, for a matrix distribution
-- invariant under column permutations.
example (F : Type) [Field F] [Fintype F] [DecidableEq F] (c w m : ℕ)
    [Nonempty {x : Fin (w * m) → F // Assay.IsRegular x}]
    (μ : ProbComp (Matrix (Fin c) (Fin (w * m)) F))
    (hμ : ∀ π : Equiv.Perm (Fin (w * m)), (fun H => Assay.permColumns H π) <$> μ =ᵈ μ)
    (adv : Matrix (Fin c) (Fin (w * m)) F × (Fin c → F) → ProbComp (Fin (w * m) → F)) :
    ((m ^ w : ℕ) : ℝ≥0∞) / ((w * m).choose w : ℕ) *
        Pr{let r ← hardRelationExperiment (Assay.rsdGenerable F c w m μ) adv}[r = true] ≤
      Pr{let r ← (hardRelationExperiment (Assay.sdGenerable F c w m μ)
        (Assay.sdReduction F c w m adv))}[r = true] :=
  Assay.sdReduction_bound F c w m μ hμ adv

-- SD with uniform `H` reduces to regular SD with systematic `H = [I | R]`, losing also the
-- probability that a uniform `c × c` matrix is invertible.
example (F : Type) [Field F] [Fintype F] [DecidableEq F] [SampleableType F] (c w m : ℕ)
    [Nonempty {x : Fin (w * m) → F // Assay.IsRegular x}] {ρ : Type} [FinEnum ρ]
    (σ : Fin (w * m) ≃ Fin c ⊕ ρ)
    (adv : Matrix (Fin c) (Fin (w * m)) F × (Fin c → F) → ProbComp (Fin (w * m) → F)) :
    ((m ^ w : ℕ) : ℝ≥0∞) / ((w * m).choose w : ℕ) *
        ((Fintype.card {L : Matrix (Fin c) (Fin c) F // IsUnit L.det} : ℝ≥0∞) /
          Fintype.card (Matrix (Fin c) (Fin c) F) *
        Pr{let b ← (hardRelationExperiment
          (Assay.rsdGenerable F c w m (Assay.systematicMatrices σ)) adv)}[b = true]) ≤
      Pr{let b ← (hardRelationExperiment
        (Assay.sdGenerable F c w m ($ᵗ (Matrix (Fin c) (Fin (w * m)) F)))
        (Assay.sdReduction F c w m (Assay.systematicReduction σ adv)))}[b = true] :=
  Assay.sdReduction_systematic_bound F c w m σ adv

-- The SDitH specification's Theorem 5.1 reduction, which drops `r` of `c + r` rows, with the
-- additive collision term `(R - 1) / q^c` in place of the heuristic factor `e^{-1/θ}`.
example (F : Type) [Field F] [Fintype F] [DecidableEq F] [SampleableType F] (c r w m : ℕ)
    [Nonempty {x : Fin (w * m) → F // Assay.IsRegular x}]
    (adv : Matrix (Fin c) (Fin (w * m)) F × (Fin c → F) → ProbComp (Fin (w * m) → F)) :
    ((m ^ w : ℕ) : ℝ≥0∞) / ((w * m).choose w : ℕ) *
        Pr{let b ← (hardRelationExperiment
          (Assay.rsdGenerable F c w m ($ᵗ (Matrix (Fin c) (Fin (w * m)) F))) adv)}[b = true] ≤
      Pr{let b ← (hardRelationExperiment
          (Assay.sdGenerable F (c + r) w m ($ᵗ (Matrix (Fin (c + r)) (Fin (w * m)) F)))
          (Assay.truncReduction F c r w m adv))}[b = true] +
        ((m ^ w : ℕ) : ℝ≥0∞) / ((w * m).choose w : ℕ) *
          (((Fintype.card {x : Fin (w * m) → F // Assay.IsRegular x} - 1 : ℕ) : ℝ≥0∞) *
            ((Fintype.card F ^ c : ℕ) : ℝ≥0∞)⁻¹) :=
  Assay.truncReduction_bound F c r w m adv

-- The number of invertible `c × c` matrices over `F_q`.
example (F : Type) [Field F] [Fintype F] [DecidableEq F] (c : ℕ) :
    Fintype.card {L : Matrix (Fin c) (Fin c) F // IsUnit L.det} =
      ∏ i : Fin c, (Fintype.card F ^ c - Fintype.card F ^ (i : ℕ)) :=
  Assay.card_isUnit_det F c

-- An MCE instance has a solution exactly when its codes are monomially equivalent.
example (F : Type) [Field F] (k n : ℕ) (stmt : Assay.MceInstance F k n) :
    (∃ g, Assay.mceRel F k n stmt g = true) ↔
      AreMonomialEquivalentLinear (spanRows stmt.1) (spanRows stmt.2) :=
  Assay.exists_mceRel_iff F k n stmt

-- Publishing a complete invariant of the `H`-orbits is no easier than publishing the
-- canonical form.
example (G X Y : Type) [Group G] [SampleableType G] [MulAction G X] [DecidableEq X]
    {H : Type} [Group H] [MulAction H X] (cf : Assay.CanonicalForm H X) [DecidableEq Y]
    (f : X → Y) (hf : Assay.IsCompleteInvariant X cf f) (base : ProbComp X)
    (adv : X × Y → ProbComp G) :
    Pr{let b ← hardRelationExperiment (Assay.invariantGenerable G X f base) adv}[b = true] ≤
      Pr{let b ← (hardRelationExperiment (Assay.canonGenerable G X cf base)
        (Assay.translateSolver (fun stmt => (stmt.1, f stmt.2)) (fun _ w => w) adv))}[b = true] :=
  Assay.invariantGenerable_le_canonGenerable G X f hf base adv

-- A monomial map is determined by its image of a matrix with separated columns.
example (F : Type) [Field F] (k n : ℕ) (M : Matrix (Fin k) (Fin n) F)
    (hM : Assay.ColumnsSeparated M) :
    Function.Injective fun g : Assay.MonomialMap F n => Assay.monoRows g M :=
  Assay.monoRows_injective hM

-- With uniform keys, key recovery for a keyed function is VCVio's one-wayness experiment.
example (K X Y : Type) [DecidableEq Y] [SampleableType K] (E : K → X → Y) (x : X)
    (adv : X × Y → ProbComp K) :
    Pr{let b ← (hardRelationExperiment (Assay.cipherOwfGenerable E ($ᵗ K) (pure x))
      adv)}[b = true] = OneWay.owfAdvantage (fun k => E k x) fun y => adv (x, y) :=
  Assay.prEvent_cipherOwfGenerable_pure E x adv

-- Reduction by instance translation.
example {X₁ W₁ X₂ W₂ : Type} {r₁ : X₁ → W₁ → Bool} {r₂ : X₂ → W₂ → Bool}
    (hr₁ : GenerableRelation X₁ W₁ r₁) (hr₂ : GenerableRelation X₂ W₂ r₂) (gx : X₂ → X₁)
    (gw : X₂ → W₁ → W₂) (hdist : (fun p => gx p.1) <$> hr₂.gen =ᵈ Prod.fst <$> hr₁.gen)
    (hrel : ∀ p ∈ support hr₂.gen, ∀ w,
      r₁ (gx p.1) w = true → r₂ p.1 (gw p.1 w) = true)
    (adv : X₁ → ProbComp W₁) :
    Pr{let b ← hardRelationExperiment hr₁ adv}[b = true] ≤
      Pr{let b ← hardRelationExperiment hr₂ (Assay.translateSolver gx gw adv)}[b = true] :=
  Assay.hardRelationExperiment_le_translateSolver hr₁ hr₂ gx gw hdist hrel adv

-- Worst case equals average case within an orbit.
example (G : Type) [Group G] [SampleableType G] (X : Type) [MulAction G X]
    (adv : X × X → ProbComp G) (x₀ : X) (g₁ : G) :
    Pr{let g ← Assay.gaRerandomise G X adv (x₀, g₁ • x₀)}[g • x₀ = g₁ • x₀] =
      Pr{let h ← $ᵗ G; let g ← adv (x₀, h • x₀)}[g • x₀ = h • x₀] :=
  Assay.prEvent_gaRerandomise G X adv x₀ g₁

-- The same modulo a second action with a canonical form.
example (G : Type) [Group G] [SampleableType G] (X : Type) [MulAction G X]
    {H : Type} [Group H] [MulAction H X] [SMulCommClass G H X] (cf : CanonicalForm H X)
    (adv : X × X → ProbComp G) (x₀ x₁ : X) (g₁ : G)
    (hx₁ : cf.canon x₁ = cf.canon (g₁ • x₀)) :
    Pr{let g ← Assay.canonRerandomise G X cf adv (x₀, x₁)}[cf.canon (g • x₀) = cf.canon x₁] =
      Pr{let h ← $ᵗ G; let g ← adv (x₀, cf.canon (h • x₀))}[
        cf.canon (g • x₀) = cf.canon (h • x₀)] :=
  Assay.prEvent_canonRerandomise G X cf adv x₀ x₁ g₁ hx₁

-- Multi-target to two-key, modulo a second action.
example (G : Type) [Group G] [SampleableType G] (X : Type) [MulAction G X] [DecidableEq X]
    {H : Type} [Group H] [MulAction H X] [SMulCommClass G H X] (cf : CanonicalForm H X)
    (s : ℕ) [NeZero s] [Fact (1 < s)] (base : ProbComp X)
    (adv : (Fin s → X) → ProbComp (Fin s → G)) :
    Pr{let r ← hardRelationExperiment (Assay.mkCanonGenerable G X cf s base) adv}[r = true] ≤
      2 * Pr{let r ← (hardRelationExperiment (Assay.canonGenerable G X cf base)
        (Assay.mkCanonSelfReduction G X cf s adv))}[r = true] :=
  Assay.mkCanonSelfReduction_bound G X cf s base adv

end Problems

section TableOracle

open OracleSpec OracleComp Assay.RandomOracle SecretEncoding
open scoped ENNReal

-- A lazy random oracle with private coins is a uniform table drawn first.
example {D R : Type} [DecidableEq D] [Finite D] [SampleableType R] [SampleableType (D → R)]
    {α : Type} (oa : OracleComp (unifSpec + (D →ₒ R)) α) (c : (D →ₒ R).QueryCache) :
    (simulateQ (D →ₒ R).romImpl oa).run' c =ᵈ
      (do let g ← $ᵗ (D → R)
          simulateQ (unifFwdAnswerImpl (QueryImpl.ofFn (tableExtending c g))) oa) :=
  romImpl_run'_evalDistEq_table oa c

-- Real and ideal derivation games differ only once an input is both derived and asked at its
-- encoding.
example {ι : Type} {pub : OracleSpec ι} {S X R : Type} (E : SecretEncoding pub S X R)
    [DecidableEq ι] [DecidableEq X] [∀ t, SampleableType (pub.Range t)] [SampleableType R]
    (s : S) {α : Type} (oa : OracleComp (pub.withDerivations X R) α)
    (P : α × pub.QueryCache → Prop) :
    Pr{let z ← (simulateQ (E.realImpl s) oa).run ∅}[P z] ≤
      Pr{let z ← (simulateQ (idealImpl pub X R) oa).run (∅, ∅)}[
        P (z.1, overlapMerge E s z.2) ∨
          ∃ x, (z.2.2 x).isSome ∧ (z.2.1 (E.enc s x)).isSome] :=
  prEvent_realImpl_le_or_overlap E s oa P

-- Derivations drawn afresh, up to a repeated derivation.
example {ι : Type} [DecidableEq ι] {pub : OracleSpec ι} [∀ t, SampleableType (pub.Range t)]
    {X R : Type} [DecidableEq X] [SampleableType R] {α : Type}
    (oa : OracleComp (pub.withDerivations X R) α) (st : SplitCache pub X R)
    (P : α × SplitCache pub X R → Prop) :
    Pr{let z ← (simulateQ (idealImpl pub X R) oa).run st}[P z] ≤
      Pr{let z ← (simulateQ (freshImpl pub X R) oa).run st}[P z] +
        Pr{let z ← (simulateQ (idealRepeatImpl pub X R) oa).run (st, false)}[z.2.2 = true] :=
  prEvent_idealImpl_le_freshImpl_add oa st P

-- The fresh-derivation game's judge is a table game with derivations drawn fresh.
example {ι : Type} [DecidableEq ι] {hs : OracleSpec ι} [∀ t, SampleableType (hs.Range t)]
    {M S PK SK D R X : Type} [DecidableEq D] [Finite D] [SampleableType R]
    [SampleableType (D → R)] {α : Type} (keygen : ProbComp (PK × SK))
    (signer : PK → SK → M → hs.QueryCache →
      OracleComp ((D →ₒ R).withDerivations X R) (S × hs.QueryCache))
    (main : PK → OracleComp ((unifSpec + (hs + (D →ₒ R))) + (M →ₒ S)) α)
    (judge : PK → α → QueryLog (M →ₒ S) → OracleComp (unifSpec + (hs + (D →ₒ R))) Bool) :
    Pr{let keys ← keygen
       let z ← (simulateQ (domainImpl (D →ₒ R) X R)
        (worldRun ((D →ₒ R).withDerivationsLift X R) (signer keys.1 keys.2) (main keys.1)
          (judge keys.1))).run (∅, ∅)}[z.1 = true] =
      Pr{let b ← (do
          let g ← $ᵗ (D → R)
          signerGame keygen
            (fun pk sk m c => simulateQ (unifFwdAnswerImpl (QueryImpl.ofFn g))
              (simulateQ (freshDeriveImpl (D →ₒ R) X R) (signer pk sk m c)))
            (fun pk => simulateQ (tableAnswerCma hs M S g) (main pk))
            (fun pk a log => simulateQ (tableAnswer hs g) (judge pk a log)))}[b = true] :=
  prEvent_domainImpl_judge_eq_table keygen signer main judge

-- A hybrid view is invariant under changing what one ideally drawn node shows.
example {K X Y : Type} (T : KeyedTree K X Y) (ideal : X → ProbComp Y) (d α₀ : ℕ)
    (φ f : List Y → List Y) (hf : f [] = [])
    (hφ : φ <$> (T.points α₀).mapM ideal =ᵈ (T.points α₀).mapM ideal)
    (hkeys : α₀ < T.inner → ∀ outs, T.childKeys α₀ (φ outs) = T.childKeys α₀ outs)
    (hreveal : ∀ outs, T.reveal α₀ (φ outs) = f (T.reveal α₀ outs)) (k : K)
    (hd : Nat.log 2 (α₀ + 1) < d) :
    TreeView.mapAt α₀ f <$> T.hybridView ideal d k =ᵈ T.hybridView ideal d k :=
  KeyedTree.hybridView_mapAt_evalDistEq T ideal d α₀ φ f hf hφ hkeys hreveal k hd

-- The repeat flag in the signer-swap game: only signing raises it.
example {κ : Type} [DecidableEq κ] {hs : OracleSpec κ} [∀ t, SampleableType (hs.Range t)]
    {M S D R X : Type} [DecidableEq D] [DecidableEq X] [SampleableType R]
    (signer : M → hs.QueryCache → OracleComp ((D →ₒ R).withDerivations X R) (S × hs.QueryCache))
    {α : Type} (main : OracleComp ((unifSpec + (hs + (D →ₒ R))) + (M →ₒ S)) α)
    (judge : α → QueryLog (M →ₒ S) → OracleComp (unifSpec + (hs + (D →ₒ R))) Bool)
    (ρ : hs.QueryCache → ℝ≥0∞) (κ' : (X →ₒ R).QueryCache → ℝ≥0∞) {ζ β g : ℝ≥0∞}
    (hρ : ∀ c t u, ρ (c.cacheQuery t u) ≤ ρ c + 1)
    (hsign : ∀ msg c st,
      Pr{let z ← (simulateQ (idealRepeatImpl (D →ₒ R) X R) (signer msg c)).run (st, false)}[
        z.2.2 = true] ≤ ζ + (ρ c + κ' st.2) * β)
    (hgrow : ∀ msg c st, ∀ z ∈ support ((simulateQ (idealRepeatImpl (D →ₒ R) X R)
      (signer msg c)).run (st, false)), ρ z.1.2 + κ' z.2.1.2 ≤ ρ c + κ' st.2 + g)
    {qS qH : ℕ} (hS : main.IsQueryBoundP (IsWorldSignQuery hs M S D R) qS)
    (hH : main.IsQueryBoundP (IsWorldHashQuery hs M S D R) qH) (st₀ : SplitCache (D →ₒ R) X R) :
    Pr{let z ← (simulateQ (idealRepeatImpl (D →ₒ R) X R)
          (worldRun ((D →ₒ R).withDerivationsLift X R) signer main judge)).run (st₀, false)}[
        z.2.2 = true] ≤
      qS * ζ + (qS * (ρ ∅ + κ' st₀.2) + qS * qH + qS.choose 2 * g) * β :=
  prEvent_worldRun_repeat_le signer main judge ρ κ' hρ hsign hgrow hS hH st₀

end TableOracle

section Multivariate

open Matrix in
example {F n m : Type*} [CommRing F] [Fintype n] (P : m → Matrix n n F)
    (O : Submodule F (n → F)) (hP : ∀ o ∈ O, (fun k => o ⬝ᵥ (P k *ᵥ o)) = 0) (v : n → F)
    {o : n → F} (ho : o ∈ O) {t : m → F}
    (h : (fun k => v ⬝ᵥ ((P k + (P k)ᵀ) *ᵥ o)) = t - fun k => v ⬝ᵥ (P k *ᵥ v)) :
    (fun k => (v + o) ⬝ᵥ (P k *ᵥ (v + o))) = t :=
  Assay.Multivariate.QuadSystem.eval_add_of_polar (P := P) hP v ho h

open Matrix in
example {F v o m : Type*} [CommRing F] [CharP F 2] [Fintype v] [Fintype o] [LinearOrder o]
    (O : Matrix v o F) (P1 : m → Matrix v v F) (P2 : m → Matrix v o F) (y : o → F) :
    (fun k => Sum.elim (O *ᵥ y) y ⬝ᵥ
      (fromBlocks (P1 k) (P2 k) 0 (Assay.Multivariate.upper (Oᵀ * P1 k * O + Oᵀ * P2 k)) *ᵥ
        Sum.elim (O *ᵥ y) y)) = 0 :=
  Assay.Multivariate.publicSystem_vanishesOn O P1 P2 _ (Assay.Multivariate.oilVector_mem O y)

open Matrix in
example {F v o m : Type*} [CommRing F] [CharP F 2] [Fintype v] [Fintype o] [LinearOrder o]
    (O : Matrix v o F) (P1 : m → Matrix v v F) (P2 : m → Matrix v o F) (xv : v → F)
    (y : o → F) (t : m → F)
    (h : ∀ k, xv ⬝ᵥ (((P1 k + (P1 k)ᵀ) * O + P2 k) *ᵥ y) = t k - xv ⬝ᵥ (P1 k *ᵥ xv)) :
    (fun k => (Sum.elim xv 0 + Sum.elim (O *ᵥ y) y) ⬝ᵥ
      (fromBlocks (P1 k) (P2 k) 0 (Assay.Multivariate.upper (Oᵀ * P1 k * O + Oᵀ * P2 k)) *ᵥ
        (Sum.elim xv 0 + Sum.elim (O *ᵥ y) y))) = t :=
  Assay.Multivariate.eval_signature_eq O P1 P2 xv y t h

open Matrix in
example {F v o m ι : Type*} [CommRing F] [CharP F 2] [Fintype v] [Fintype o] [LinearOrder o]
    [Fintype ι] [LinearOrder ι] (O : Matrix v o F) (P1 : m → Matrix v v F)
    (P2 : m → Matrix v o F) (E : ι → ι → (m → F) →ₗ[F] (m → F))
    (e : ι → (m → F) →ₗ[F] (m → F)) (Λ : Matrix m (v ⊕ o) F) (a : ι → v → F)
    (y : ι → o → F) (t : m → F)
    (h : Assay.Multivariate.whippedOilPart O P1 P2 E a y +
        ∑ i, e i (Λ *ᵥ Assay.Multivariate.oilVector O (y i)) =
      t - (Assay.Multivariate.whippedEval (Assay.Multivariate.publicSystem O P1 P2) E
          (fun i => Assay.Multivariate.vinegarVector (a i)) +
        Assay.Multivariate.linearTerm e Λ
          (fun i => Assay.Multivariate.vinegarVector (a i)))) :
    Assay.Multivariate.whippedEval (Assay.Multivariate.publicSystem O P1 P2) E
        (fun i => Assay.Multivariate.signature O (a i) (y i)) +
      Assay.Multivariate.linearTerm e Λ (fun i => Assay.Multivariate.signature O (a i) (y i)) =
      t :=
  Assay.Multivariate.whippedEval_add_linearTerm_signature_eq O P1 P2 E e Λ a y t h

end Multivariate

section Lattice

-- LWE: the phase of a sum of ciphertexts is the sum of their phases.
example {n q : ℕ} (s : Fin n → ZMod q) (c d : Assay.Lattice.LweCiphertext n q) :
    Assay.Lattice.LweCiphertext.phaseOf s (c + d) =
      Assay.Lattice.LweCiphertext.phaseOf s c + Assay.Lattice.LweCiphertext.phaseOf s d :=
  Assay.Lattice.LweCiphertext.phaseOf_add s c d

-- LWE: rounding decryption of `m ⌊q/p⌋ + e` returns `m` within the noise threshold, the
-- truncated pitch included.
example {p q : ℕ} [NeZero q] {m : ℕ} (hm : m < p) {e : ℤ}
    (he : p * (e.natAbs + 1) + (p - 1) * (q % p) ≤ p * (q / (2 * p))) :
    Assay.Lattice.decode p (((m * (q / p) : ℕ) : ZMod q) + (e : ZMod q)) = m :=
  Assay.Lattice.decode_encode_add hm he

-- LWE: an encryption of `m < p` with noise within the threshold decrypts to `m`.
example {n q p : ℕ} [NeZero q] (s a : Fin n → ZMod q) {m : ℕ} (hm : m < p) {e : ℤ}
    (he : p * (e.natAbs + 1) + (p - 1) * (q % p) ≤ p * (q / (2 * p))) :
    Assay.Lattice.LweCiphertext.decrypt p s
      (Assay.Lattice.LweCiphertext.encrypt s a (Assay.Lattice.encode p q m) e) = m :=
  Assay.Lattice.LweCiphertext.decrypt_encrypt s a hm he

-- Lattice moduli: the digits of a decomposition cover every value below the modulus.
example {B : ℕ} (hB : 2 ≤ B) (x : ℕ) : x ≤ B ^ Assay.Lattice.digitCount x B :=
  Assay.Lattice.le_pow_digitCount hB x

-- LWE: modulus switching moves the phase by at most half a step per rounded coordinate.
example {n Q q : ℕ} [NeZero Q] (s : Fin n → ℤ) (c : Assay.Lattice.LweCiphertext n Q)
    (c' : Assay.Lattice.LweCiphertext n q)
    (ha : ∀ i, Assay.Lattice.IsRounding Q q (c.1 i) (c'.1 i))
    (hb : Assay.Lattice.IsRounding Q q c.2 c'.2) (φ : ℤ)
    (hφ : Assay.Lattice.LweCiphertext.phaseOf (fun i => (s i : ZMod Q)) c = φ) :
    ∃ r : ℤ, Assay.Lattice.LweCiphertext.phaseOf (fun i => (s i : ZMod q)) c' = r ∧
      2 * |(Q : ℤ) * r - q * φ| ≤ Q * (1 + ∑ i, |s i|) :=
  Assay.Lattice.LweCiphertext.phaseOf_of_isRounding s c c' ha hb φ hφ

-- LWE: key switching keeps the phase, minus the errors of the selected key rows.
example {n N q : ℕ} [NeZero q] {B d : ℕ} (hB : 0 < B) (hq : q ≤ B ^ d) (s : Fin n → ZMod q)
    (z : Fin N → ZMod q) (K : Fin N → Fin d → ℕ → Assay.Lattice.LweCiphertext n q)
    (err : Fin N → Fin d → ℕ → ZMod q)
    (hK : ∀ i k j, j < B → Assay.Lattice.LweCiphertext.phaseOf s (K i k j) =
      ((j * B ^ (k : ℕ) : ℕ) : ZMod q) * z i + err i k j)
    (c : Assay.Lattice.LweCiphertext N q) :
    Assay.Lattice.LweCiphertext.phaseOf s (Assay.Lattice.LweCiphertext.keySwitch B d K c) =
      Assay.Lattice.LweCiphertext.phaseOf z c -
        ∑ i, ∑ k, err i k (Assay.Lattice.digit B k (c.1 i).val) :=
  Assay.Lattice.LweCiphertext.phaseOf_keySwitch hB hq s z K err hK c

end Lattice

-- Gadget decomposition: without the lowest digit, the signed digits recompose `x - d_0`.
example {Q : ℕ} (g D : ℕ) (hD : 2 ≤ D) (x : ZMod Q) (t : ℤ) (ht : (t : ZMod Q) = x)
    (hw : 0 ≤ t + Assay.Lattice.excessBias g D) :
    ∑ k ∈ Finset.Ico 1 D,
        ((Assay.Lattice.signedDigit g (D - 1) k (t + Assay.Lattice.excessBias g D).toNat : ℤ) :
          ZMod Q) * ((g ^ k : ℕ) : ZMod Q) =
      x - (Assay.Lattice.signedDigit g (D - 1) 0 (t + Assay.Lattice.excessBias g D).toNat :
        ZMod Q) :=
  Assay.Lattice.gadget_approx g D hD x t ht hw

-- RLWE sample extraction: coefficient `k` of the phase is the LWE phase of the extracted sample.
example {n q : ℕ} [NeZero n] [Nontrivial (ZMod q)] (s : Assay.Lattice.Negacyclic (ZMod q) n)
    (c : Assay.Lattice.RlweCiphertext (ZMod q) n) (k : Fin n) :
    Assay.Lattice.LweCiphertext.phaseOf (Assay.Lattice.Negacyclic.coeffs s)
        (Assay.Lattice.RlweCiphertext.sampleExtract c k) =
      Assay.Lattice.Negacyclic.coeffs (Assay.Lattice.RlweCiphertext.phaseOf s c) k :=
  Assay.Lattice.RlweCiphertext.phaseOf_sampleExtract s c k

-- RGSW external product: its phase, exactly.
example {R : Type} [CommRing R] {n : ℕ} {ι : Type} {s m : Assay.Lattice.Negacyclic R n}
    {g e₀ e₁ : ι → Assay.Lattice.Negacyclic R n} {C : Assay.Lattice.RgswCiphertext R n ι}
    (hC : C.Encrypts s m g e₀ e₁) (t : Finset ι) {c : Assay.Lattice.RlweCiphertext R n}
    {da db : ι → Assay.Lattice.Negacyclic R n} {δa δb : Assay.Lattice.Negacyclic R n}
    (ha : ∑ k ∈ t, da k * g k = c.1 - δa) (hb : ∑ k ∈ t, db k * g k = c.2 - δb) :
    Assay.Lattice.RlweCiphertext.phaseOf s (C.extProd t da db) =
      m * Assay.Lattice.RlweCiphertext.phaseOf s c + ∑ k ∈ t, (da k * e₀ k + db k * e₁ k) -
        m * (δb - δa * s) :=
  Assay.Lattice.RgswCiphertext.phaseOf_extProd hC t ha hb

-- Blind rotation: ternary steps compose to the rotation by `X^(∑ x_k s_k)`.
example {R : Type} [CommRing R] {n : ℕ} [NeZero n] (s : Assay.Lattice.Negacyclic R n)
    {f : ℕ → Assay.Lattice.RlweCiphertext R n → Assay.Lattice.RlweCiphertext R n}
    {x : ℕ → ℕ} {si : ℕ → ℤ}
    {e : ℕ → Assay.Lattice.RlweCiphertext R n → Assay.Lattice.Negacyclic R n}
    (hf : ∀ k c, Assay.Lattice.RlweCiphertext.phaseOf s (f k c) =
      Assay.Lattice.Negacyclic.rootZPow n (x k * si k) *
        Assay.Lattice.RlweCiphertext.phaseOf s c + e k c)
    (c : Assay.Lattice.RlweCiphertext R n) (L : ℕ) :
    Assay.Lattice.RlweCiphertext.phaseOf s (Assay.Lattice.stepChain f c L) =
      Assay.Lattice.Negacyclic.rootZPow n (∑ k ∈ Finset.range L, (x k : ℤ) * si k) *
          Assay.Lattice.RlweCiphertext.phaseOf s c +
        ∑ k ∈ Finset.range L,
          Assay.Lattice.Negacyclic.rootZPow n (∑ j ∈ Finset.Ico (k + 1) L, (x j : ℤ) * si j) *
            e k (Assay.Lattice.stepChain f c k) :=
  Assay.Lattice.phaseOf_blindRotate s hf c L

-- The ternary blind-rotation step's phase.
example {R : Type} [CommRing R] {n : ℕ} {ι : Type} {s : Assay.Lattice.Negacyclic R n} {si : ℤ}
    (hsi : si = 0 ∨ si = 1 ∨ si = -1) {g e₀ e₁ e₀' e₁' : ι → Assay.Lattice.Negacyclic R n}
    {C₁ C₂ : Assay.Lattice.RgswCiphertext R n ι}
    (hC₁ : C₁.Encrypts s (if si = 1 then 1 else 0) g e₀ e₁)
    (hC₂ : C₂.Encrypts s (if si = -1 then 1 else 0) g e₀' e₁') (t : Finset ι)
    {c : Assay.Lattice.RlweCiphertext R n} {da db : ι → Assay.Lattice.Negacyclic R n}
    {δa δb : Assay.Lattice.Negacyclic R n}
    (ha : ∑ k ∈ t, da k * g k = c.1 - δa) (hb : ∑ k ∈ t, db k * g k = c.2 - δb)
    {x : ℕ} (hx : x < 2 * n) :
    Assay.Lattice.RlweCiphertext.phaseOf s
        (Assay.Lattice.RgswCiphertext.ternaryStep C₁ C₂ t da db x c) =
      Assay.Lattice.Negacyclic.rootZPow n (x * si) * Assay.Lattice.RlweCiphertext.phaseOf s c +
        Assay.Lattice.RgswCiphertext.ternaryNoise s (if si = 1 then 1 else 0)
          (if si = -1 then 1 else 0) e₀ e₁ e₀' e₁' t da db δa δb x :=
  Assay.Lattice.RgswCiphertext.phaseOf_ternaryStep hsi hC₁ hC₂ t ha hb hx

-- Gate correctness: under the decryption threshold the bootstrapped sample decrypts to `m`.
example {n q : ℕ} [NeZero n] [NeZero q] [Nontrivial (ZMod q)]
    (s : Assay.Lattice.Negacyclic (ZMod q) n)
    {f : ℕ → Assay.Lattice.RlweCiphertext (ZMod q) n → Assay.Lattice.RlweCiphertext (ZMod q) n}
    {x : ℕ → ℕ} {si : ℕ → ℤ}
    {e : ℕ → Assay.Lattice.RlweCiphertext (ZMod q) n → Assay.Lattice.Negacyclic (ZMod q) n}
    (hf : ∀ k c, Assay.Lattice.RlweCiphertext.phaseOf s (f k c) =
      Assay.Lattice.Negacyclic.rootZPow n (x k * si k) *
        Assay.Lattice.RlweCiphertext.phaseOf s c + e k c)
    (c : Assay.Lattice.RlweCiphertext (ZMod q) n) (L : ℕ) {p m : ℕ} (hm : m < p)
    (htest : Assay.Lattice.Negacyclic.rotatedConstant (Assay.Lattice.RlweCiphertext.phaseOf s c)
      ((∑ k ∈ Finset.range L, (x k : ℤ) * si k) % (2 * n : ℤ)).toNat =
        ((m * (q / p) : ℕ) : ZMod q))
    {ε : ℤ} (hnoise : Assay.Lattice.Negacyclic.coeffs (∑ k ∈ Finset.range L,
      Assay.Lattice.Negacyclic.rootZPow n (∑ j ∈ Finset.Ico (k + 1) L, (x j : ℤ) * si j) *
        e k (Assay.Lattice.stepChain f c k)) ⟨0, NeZero.pos n⟩ = (ε : ZMod q))
    (hε : p * (ε.natAbs + 1) + (p - 1) * (q % p) ≤ p * (q / (2 * p))) :
    Assay.Lattice.decode p (Assay.Lattice.LweCiphertext.phaseOf (Assay.Lattice.Negacyclic.coeffs s)
      (Assay.Lattice.RlweCiphertext.sampleExtract (Assay.Lattice.stepChain f c L)
        ⟨0, NeZero.pos n⟩)) = m :=
  Assay.Lattice.decode_sampleExtract_blindRotate s hf c L hm htest hnoise hε

-- Coefficient bounds: a negacyclic product is bounded by `n` times the factors' bounds.
example {n : ℕ} [NeZero n] {q : ℕ} [NeZero q] [Nontrivial (ZMod q)]
    {f g : Assay.Lattice.Negacyclic (ZMod q) n} {B C : ℕ}
    (hf : Assay.Lattice.Negacyclic.CoeffBound f B) (hg : Assay.Lattice.Negacyclic.CoeffBound g C) :
    Assay.Lattice.Negacyclic.CoeffBound (f * g) (n * (B * C)) :=
  hf.mul hg

-- Coefficient bounds: the noise of a ternary blind-rotation step, from the digits, key errors,
-- decomposition error and secret.
example {n : ℕ} [NeZero n] {q : ℕ} [NeZero q] [Nontrivial (ZMod q)] {ι : Type} (t : Finset ι)
    {s m₁ m₂ δa δb : Assay.Lattice.Negacyclic (ZMod q) n}
    {e₀ e₁ e₀' e₁' da db : ι → Assay.Lattice.Negacyclic (ZMod q) n} (hm₁ : m₁ = 0 ∨ m₁ = 1)
    (hm₂ : m₂ = 0 ∨ m₂ = 1) {D E Δ S : ℕ}
    (hda : ∀ k ∈ t, Assay.Lattice.Negacyclic.CoeffBound (da k) D)
    (hdb : ∀ k ∈ t, Assay.Lattice.Negacyclic.CoeffBound (db k) D)
    (he₀ : ∀ k ∈ t, Assay.Lattice.Negacyclic.CoeffBound (e₀ k) E)
    (he₁ : ∀ k ∈ t, Assay.Lattice.Negacyclic.CoeffBound (e₁ k) E)
    (he₀' : ∀ k ∈ t, Assay.Lattice.Negacyclic.CoeffBound (e₀' k) E)
    (he₁' : ∀ k ∈ t, Assay.Lattice.Negacyclic.CoeffBound (e₁' k) E)
    (hδa : Assay.Lattice.Negacyclic.CoeffBound δa Δ)
    (hδb : Assay.Lattice.Negacyclic.CoeffBound δb Δ)
    (hs : Assay.Lattice.Negacyclic.CoeffBound s S) (x : ℕ) :
    Assay.Lattice.Negacyclic.CoeffBound
      (Assay.Lattice.RgswCiphertext.ternaryNoise s m₁ m₂ e₀ e₁ e₀' e₁' t da db δa δb x)
      (4 * (t.card * (2 * (n * (D * E))) + (Δ + n * (Δ * S)))) :=
  Assay.Lattice.RgswCiphertext.coeffBound_ternaryNoise t hm₁ hm₂ hda hdb he₀ he₁ he₀' he₁'
    hδa hδb hs x

-- LWE encryption is CPA-secure for multiple encryptions, from LWE with a sample oracle.
example (n q p : ℕ) [NeZero q] (secretSamp : ProbComp (Fin n → ZMod q))
    (errSamp : ProbComp (ZMod q)) {Λ : Type} [DecidableEq Λ] (leak : Fin p → Λ)
    (adversary : (Assay.NoisyEnc.lweScheme n q p secretSamp errSamp).IND_CPA_Adversary) :
    (Assay.NoisyEnc.lweScheme n q p secretSamp errSamp).IND_CPA_Advantage
        ProbCompRuntime.probComp leak adversary ≤
      Assay.NoisyEnc.sampleAdvantage (Assay.NoisyEnc.lweProblem n q secretSamp errSamp)
          (Assay.NoisyEnc.reduction (Assay.NoisyEnc.lweProblem n q secretSamp errSamp) _ _ leak
            adversary true) +
        Assay.NoisyEnc.sampleAdvantage (Assay.NoisyEnc.lweProblem n q secretSamp errSamp)
          (Assay.NoisyEnc.reduction (Assay.NoisyEnc.lweProblem n q secretSamp errSamp) _ _ leak
            adversary false) :=
  Assay.NoisyEnc.lweScheme_IND_CPA_Advantage_le n q p secretSamp errSamp leak adversary

-- CPA security with a key-dependent hint: CPA plus the two circular-security swap advantages.
example {M K C H : Type} {Λ : Type} [DecidableEq Λ] (encAlg : SymmEncAlg ProbComp M K C)
    (hint : K → ProbComp H) (leak : M → Λ) (adversary : Assay.KeyHint.Adversary encAlg H) :
    Assay.KeyHint.hintedAdvantage encAlg hint leak adversary ≤
      Assay.KeyHint.swapAdvantage encAlg hint leak adversary true +
        encAlg.IND_CPA_Advantage ProbCompRuntime.probComp leak
          (Assay.KeyHint.fakeHintAdversary encAlg hint adversary) +
        Assay.KeyHint.swapAdvantage encAlg hint leak adversary false :=
  Assay.KeyHint.hintedAdvantage_le encAlg hint leak adversary

-- IND-CPA^D with flooded decryption: IND-CPA of the named reduction, `2 qD δ`, and the noise
-- failures at both bits.
example {M PK SK C G V : Type} [DecidableEq M] [AddCommGroup V]
    (encAlg : AsymmEncAlg ProbComp M PK SK C) (hom : Assay.ApproxDec.HomEval M PK SK C G V)
    (flood : ProbComp V) (noiseOK : V → Prop) [DecidablePred noiseOK] {δ : ENNReal}
    (hFlood : ∀ e, noiseOK e →
      letI : MeasurableSpace V := ⊤
      measureETVDist ((e + ·) <$> flood) flood ≤ δ)
    (adversary : Assay.ApproxDec.Adversary M PK C G V) {qD : ℕ}
    (hq : ∀ pk, (adversary pk).IsQueryBoundP
      (fun t => Assay.ApproxDec.isDecryption M C G V t = true) qD) :
    Assay.ApproxDec.IND_CPAD_Advantage encAlg hom flood adversary ≤
      encAlg.IND_CPA_Advantage (Assay.ApproxDec.reduction encAlg hom flood adversary) +
        2 * (qD * δ) + Assay.ApproxDec.noiseFailure encAlg hom flood noiseOK adversary true +
        Assay.ApproxDec.noiseFailure encAlg hom flood noiseOK adversary false :=
  Assay.ApproxDec.IND_CPAD_Advantage_le encAlg hom flood noiseOK hFlood adversary hq

-- Gaussian flooding: a shift by `c` moves `D_σ^n` by at most `(∑ⱼ |cⱼ|) / (σ - 1/2)`.
example {σ : ℝ} (hσ : 1 / 2 < σ) (n : ℕ) (c : Fin n → ℤ) :
    ((Assay.GaussianShift.gaussianVec σ n).map (· + c)).statEDist
        (Assay.GaussianShift.gaussianVec σ n) ≤
      ENNReal.ofReal ((∑ j, (c j).natAbs : ℕ) / (σ - 1 / 2)) :=
  Assay.GaussianShift.statEDist_gaussianVec_map_add_le hσ n c

-- A sampler within `ε` of `D_σ^n`, read modulo `Q`, shifted by noise of centred ℓ1 norm `≤ B`.
example {σ : ℝ} {n Q : ℕ} [NeZero Q] (hσ : 1 / 2 < σ) (sample : ProbComp (Fin n → ℤ))
    {ε : ENNReal} (hsample : 𝒟[sample].statEDist (Assay.GaussianShift.gaussianVec σ n) ≤ ε)
    (e : Fin n → ZMod Q) {B : ℕ} (he : ∑ j, (e j).valMinAbs.natAbs ≤ B) :
    letI : MeasurableSpace (Fin n → ZMod Q) := ⊤
    measureETVDist ((e + ·) <$> ((fun v j => (v j : ZMod Q)) <$> sample))
        ((fun v j => (v j : ZMod Q)) <$> sample) ≤
      ENNReal.ofReal (B / (σ - 1 / 2)) + 2 * ε :=
  Assay.GaussianShift.measureETVDist_add_flood_le hσ sample hsample e he

-- Order-two Rényi divergence: total variation at most `√(R - 1) / 2`.
example {α : Type} [MeasurableSpace α] (oa ob : ProbComp α) :
    measureETVDist oa ob ≤ (Assay.RenyiTwo.renyiTwo oa ob - 1) ^ (1 / 2 : ℝ) / 2 :=
  Assay.RenyiTwo.measureETVDist_le_renyiTwo oa ob

-- A shift by `c` puts `D_σ^n` at divergence exactly `exp (‖c‖² / σ²)` from itself.
example {σ : ℝ} (hσ : 0 < σ) (n : ℕ) (c : Fin n → ℤ) :
    ∑' v, Assay.GaussianShift.gaussianVec σ n {v - c} ^ 2 /
        Assay.GaussianShift.gaussianVec σ n {v} =
      ENNReal.ofReal (Real.exp ((∑ j, c j ^ 2 : ℤ) / σ ^ 2)) :=
  Assay.GaussianRenyi.tsum_gaussianVec_shift_sq_div hσ n c

-- IND-CPA^D in Rényi divergence: CPA + `√(K^qD - 1)` + the noise failures.
example {M PK SK C G V : Type} [DecidableEq M] [AddCommGroup V]
    (encAlg : AsymmEncAlg ProbComp M PK SK C) (hom : Assay.ApproxDec.HomEval M PK SK C G V)
    (flood : ProbComp V) (noiseOK : V → Prop) [DecidablePred noiseOK] {K : ENNReal}
    (hK : 1 ≤ K)
    (hFlood : ∀ e, noiseOK e → Assay.RenyiTwo.renyiTwo ((e + ·) <$> flood) flood ≤ K)
    (adversary : Assay.ApproxDec.Adversary M PK C G V) {qD : ℕ}
    (hq : ∀ pk, (adversary pk).IsQueryBoundP
      (fun t => Assay.ApproxDec.isDecryption M C G V t = true) qD) :
    Assay.ApproxDec.IND_CPAD_Advantage encAlg hom flood adversary ≤
      encAlg.IND_CPA_Advantage (Assay.ApproxDec.reduction encAlg hom flood adversary) +
        (K ^ qD - 1) ^ (1 / 2 : ℝ) +
        Assay.ApproxDec.noiseFailure encAlg hom flood noiseOK adversary true +
        Assay.ApproxDec.noiseFailure encAlg hom flood noiseOK adversary false :=
  Assay.ApproxDec.IND_CPAD_Advantage_le_of_renyiTwo encAlg hom flood noiseOK hK hFlood
    adversary hq

-- A sampler within any relative error `ε > 0` of a full-support distribution on a finite type.
example {V : Type} [Fintype V] [DecidableEq V] (p : V → ENNReal) (hp : ∑ v, p v = 1)
    (hpos : ∀ v, 0 < p v) {ε : ENNReal} (hε : 0 < ε) :
    ∃ sample : ProbComp V, ∀ u, Pr{let x ← sample}[x = u] ≤ (1 + ε) * p u ∧
      p u ≤ (1 + ε) * Pr{let x ← sample}[x = u] :=
  Assay.GaussianRenyi.exists_sampler_close p hp hpos hε

-- IND-CPA^D in Rényi divergence for a flood within `η` of the folded Gaussian in total
-- variation, such as one cut off at its tails: the divergence term at any `ε > 0`, plus
-- `6 qD (η + ε)`.
example {M PK SK C G : Type} [DecidableEq M] {n Q : ℕ} [NeZero Q] {σ : ℝ}
    (encAlg : AsymmEncAlg ProbComp M PK SK C)
    (hom : Assay.ApproxDec.HomEval M PK SK C G (Fin n → ZMod Q)) (hσ : 0 < σ)
    (flood : ProbComp (Fin n → ZMod Q)) {η : ENNReal}
    (hflood : letI : MeasurableSpace (Fin n → ZMod Q) := ⊤
      𝒟[flood].statEDist
        ((Assay.GaussianShift.gaussianVec σ n).map fun v j => (v j : ZMod Q)) ≤ η)
    (B : ℕ) (adversary : Assay.ApproxDec.Adversary M PK C G (Fin n → ZMod Q)) {qD : ℕ}
    (hq : ∀ pk, (adversary pk).IsQueryBoundP
      (fun t => Assay.ApproxDec.isDecryption M C G (Fin n → ZMod Q) t = true) qD)
    {ε : ENNReal} (hε : 0 < ε) (hε' : ε ≠ ⊤) :
    Assay.ApproxDec.IND_CPAD_Advantage encAlg hom flood adversary ≤
      encAlg.IND_CPA_Advantage (Assay.ApproxDec.reduction encAlg hom flood adversary) +
        (((1 + ε) ^ 3 * ENNReal.ofReal (Real.exp (B / σ ^ 2))) ^ qD - 1) ^ (1 / 2 : ℝ) +
        Assay.ApproxDec.noiseFailure encAlg hom flood
          (Assay.GaussianRenyi.NoiseSqWithin B) adversary true +
        Assay.ApproxDec.noiseFailure encAlg hom flood
          (Assay.GaussianRenyi.NoiseSqWithin B) adversary false +
        6 * (qD * (η + ε)) :=
  Assay.GaussianRenyi.IND_CPAD_Advantage_le_of_gaussian_renyi_of_close encAlg hom hσ flood
    hflood B adversary hq hε hε'

-- Karney's Algorithm D with exact Bernoulli trials draws exactly from `D_{σ,μ}`.
example {σ : ℝ} (hσ : 0 < σ) (μ : ℝ) :
    Assay.Karney.karney σ μ = LatticeCrypto.discreteGaussianMeasure σ μ :=
  Assay.Karney.karney_eq_discreteGaussianMeasure hσ μ

-- The same with its trials by von Neumann's method on uniform reals.
example {σ : ℝ} (hσ : 0 < σ) (μ : ℝ) :
    Assay.Karney.karneyUniform σ μ = LatticeCrypto.discreteGaussianMeasure σ μ :=
  Assay.Karney.karneyUniform_eq_discreteGaussianMeasure hσ μ

-- Independent coordinates within `τ` of Karney's sampler: vectors within `n τ` of `D_σ^n`.
example {σ : ℝ} (hσ : 0 < σ) (ν : MeasureTheory.Measure ℤ)
    [MeasureTheory.IsProbabilityMeasure ν] {τ : ENNReal}
    (hν : ν.statEDist (Assay.Karney.karney σ 0) ≤ τ) (n : ℕ) :
    (Assay.Karney.iidVec ν n).statEDist (Assay.GaussianShift.gaussianVec σ n) ≤ n * τ :=
  Assay.Karney.statEDist_iidVec_gaussianVec_le hσ ν hν n

-- Automorphisms: `X ↦ X^g`, then a key switch back to `s`, gives the automorphism of the phase
-- plus the noise `∑ d_r e_r - aut g s · δ`.
example {R : Type} [CommRing R] {n g : ℕ} (hg : Odd g) {ι : Type} {t : Finset ι}
    {k : ι → Assay.Lattice.RlweCiphertext R n} {d : ι → Assay.Lattice.Negacyclic R n}
    {s δ : Assay.Lattice.Negacyclic R n} {gs e : ι → Assay.Lattice.Negacyclic R n}
    (c : Assay.Lattice.RlweCiphertext R n)
    (hk : ∀ r ∈ t, Assay.Lattice.RlweCiphertext.phaseOf s (k r) =
      e r - Assay.Lattice.Negacyclic.aut g hg s * gs r)
    (hd : ∑ r ∈ t, d r * gs r = Assay.Lattice.Negacyclic.aut g hg c.1 + δ) :
    Assay.Lattice.RlweCiphertext.phaseOf s
        (Assay.Lattice.RlweCiphertext.switchKey t k d (Assay.Lattice.Negacyclic.aut g hg c.2)) =
      Assay.Lattice.Negacyclic.aut g hg (Assay.Lattice.RlweCiphertext.phaseOf s c) +
        (∑ r ∈ t, d r * e r - Assay.Lattice.Negacyclic.aut g hg s * δ) :=
  Assay.Lattice.RlweCiphertext.phaseOf_autSwitch hg c hk hd

-- Automorphisms keep coefficient bounds for `g` coprime to `n`.
example {n : ℕ} [NeZero n] {q : ℕ} [Nontrivial (ZMod q)] {g : ℕ} (hg : Odd g)
    (hgn : Nat.Coprime g n) {f : Assay.Lattice.Negacyclic (ZMod q) n} {B : ℕ}
    (hf : Assay.Lattice.Negacyclic.CoeffBound f B) :
    Assay.Lattice.Negacyclic.CoeffBound (Assay.Lattice.Negacyclic.aut g hg f) B :=
  hf.aut hg hgn

-- The automorphism `X ↦ X^g` depends only on `g` modulo `2n`.
example {R : Type*} [CommRing R] {n g g' : ℕ} (hg : Odd g) (hg' : Odd g')
    (h : g % (2 * n) = g' % (2 * n)) :
    Assay.Lattice.Negacyclic.aut (R := R) (n := n) g hg =
      Assay.Lattice.Negacyclic.aut g' hg' :=
  Assay.Lattice.Negacyclic.aut_eq_of_mod hg hg' h

-- `autOf`, defined for every exponent, composes by multiplying odd exponents.
example {R : Type*} [CommRing R] {n g h : ℕ} (hg : Odd g) (hh : Odd h)
    (f : Assay.Lattice.Negacyclic R n) :
    Assay.Lattice.Negacyclic.autOf g (Assay.Lattice.Negacyclic.autOf h f) =
      Assay.Lattice.Negacyclic.autOf (h * g) f :=
  Assay.Lattice.Negacyclic.autOf_autOf hg hh f

-- Every odd residue modulo `2^(k+2)` is `±5^j` for some `j < 2^k`.
example {u : ℕ} (hu : Odd u) (k : ℕ) :
    ∃ j < 2 ^ k, (u : ZMod (2 ^ (k + 2))) = 5 ^ j ∨ (u : ZMod (2 ^ (k + 2))) = -5 ^ j :=
  Assay.Lattice.exists_five_pow_of_odd hu k

-- Integer powers of `X` depend only on the exponent modulo `2n`.
example {R : Type*} [CommRing R] {n : ℕ} [NeZero n] {a b : ℤ}
    (h : (a : ZMod (2 * n)) = b) :
    (Assay.Lattice.Negacyclic.rootZPow n a : Assay.Lattice.Negacyclic R n) =
      Assay.Lattice.Negacyclic.rootZPow n b :=
  Assay.Lattice.Negacyclic.rootZPow_eq_of_intCast_eq h

-- Residue number systems: fast basis extension's CRT sum is `[x]_Q + u Q` with `u < k`.
example {k : ℕ} {q : Fin k → ℕ} (hq : ∀ i, 0 < q i)
    (hcop : Pairwise (Function.onFun Nat.Coprime q)) (hk : 0 < k) (x : ℤ) :
    ∃ u : ℕ, u < k ∧ Assay.Lattice.Rns.fastBConv q (Assay.Lattice.Rns.residues q x) =
      x % Assay.Lattice.Rns.modulus q + u * Assay.Lattice.Rns.modulus q :=
  Assay.Lattice.Rns.fastBConv_residues hq hcop hk x

-- Residue number systems: rescaling the residues of `x` gives those of `⌊x / q_k⌋`.
example {k : ℕ} {q : Fin (k + 1) → ℕ} (hq : ∀ i, 0 < q i)
    (hcop : Pairwise (Function.onFun Nat.Coprime q)) (x : ℤ) (i : Fin k) :
    Assay.Lattice.Rns.rescale q (Assay.Lattice.Rns.residues q x) i =
      x / q (Fin.last k) % q i.castSucc :=
  Assay.Lattice.Rns.rescale_residues hq hcop x i

-- BGV: the tensor product's degree-2 phase is the product of the phases.
example {R : Type} [CommRing R] {n : ℕ} (s : Assay.Lattice.Negacyclic R n)
    (c c' : Assay.Lattice.RlweCiphertext R n) :
    Assay.Lattice.RlweCiphertext.phaseDeg2 s (Assay.Lattice.RlweCiphertext.tensor c c') =
      Assay.Lattice.RlweCiphertext.phaseOf s c * Assay.Lattice.RlweCiphertext.phaseOf s c' :=
  Assay.Lattice.RlweCiphertext.phaseDeg2_tensor s c c'

-- BGV's modulus reduction gives the residues of the exact quotient `(x + t δ) / q_k`.
example {k : ℕ} {q : Fin (k + 1) → ℕ} (hq : ∀ i, 0 < q i)
    (hcop : Pairwise (Function.onFun Nat.Coprime q)) {t : ℕ}
    (ht : Nat.Coprime t (q (Fin.last k))) (x : ℤ) (i : Fin k) :
    Assay.Lattice.Rns.modReduce q t (Assay.Lattice.Rns.residues q x) i =
      (x + t * Assay.Lattice.Rns.modReduceCorrection q t (Assay.Lattice.Rns.residues q x)) /
        q (Fin.last k) % q i.castSucc :=
  Assay.Lattice.Rns.modReduce_residues hq hcop ht x i

-- BFV: scale and round recovers the message modulo `t` from `⌊Q m / t⌋ + e + k Q`.
example {Q t : ℕ} (ht : 0 < t) (m e k : ℤ) (hsmall : 2 * (t * |e| + t) ≤ Q) :
    Assay.Lattice.Bfv.scaleRound Q t ((Q : ℤ) * m / t + e + k * Q) % t = m % t :=
  Assay.Lattice.Bfv.decode_scaleRound ht m e k hsmall

-- BFV in RNS: the rounding of `t [x]_Q / Q` is an integer sum plus a rounded fractional sum.
example {k : ℕ} {q : Fin k → ℕ} (hq : ∀ i, 0 < q i)
    (hcop : Pairwise (Function.onFun Nat.Coprime q)) (t : ℕ) (x : ℤ) :
    Assay.Lattice.Bfv.scaleRound (Assay.Lattice.Rns.modulus q) t
        (x % Assay.Lattice.Rns.modulus q) ≡
      ∑ i, (x % q i) * Assay.Lattice.Bfv.hpsInt q t i +
        ⌊∑ i, ((x % q i * Assay.Lattice.Bfv.hpsFrac q t i : ℤ) : ℚ) / q i + 1 / 2⌋ [ZMOD t] :=
  Assay.Lattice.Bfv.scaleRound_hps hq hcop t x

-- Exact basis switching (HPS) gives the residues of a centred integer in the new basis.
example {k m : ℕ} {q : Fin k → ℕ} (hq : ∀ i, 0 < q i)
    (hcop : Pairwise (Function.onFun Nat.Coprime q)) (p : Fin m → ℕ) {x : ℤ}
    (hlo : -(Assay.Lattice.Rns.modulus q : ℤ) ≤ 2 * x)
    (hhi : 2 * x < Assay.Lattice.Rns.modulus q) :
    Assay.Lattice.Rns.switchBasis q p (Assay.Lattice.Rns.residues q x) =
      Assay.Lattice.Rns.residues p x :=
  Assay.Lattice.Rns.switchBasis_residues hq hcop p hlo hhi

-- BFV multiplication in RNS: the rounding of `t x / Q` modulo each modulus of a second basis.
example {k m : ℕ} {q : Fin k → ℕ} {r : Fin m → ℕ} (hq : ∀ i, 0 < Fin.append q r i)
    (hcop : Pairwise (Function.onFun Nat.Coprime (Fin.append q r))) (t : ℕ) (x : ℤ)
    (j : Fin m) :
    Assay.Lattice.Bfv.scaleRound (Assay.Lattice.Rns.modulus q) t x ≡
      ∑ i, (x % q i) * Assay.Lattice.Bfv.hpsBasisInt q r t i +
        (x % r j) * Assay.Lattice.Bfv.hpsBasisOwn q r t j +
        ⌊∑ i, ((x % q i * Assay.Lattice.Bfv.hpsBasisFrac q r t i : ℤ) : ℚ) / q i + 1 / 2⌋
          [ZMOD r j] :=
  Assay.Lattice.Bfv.scaleRound_hpsBasis hq hcop t x j

-- CKKS rescaling in RNS: rounded division by the last modulus, residue by residue.
example {k : ℕ} {q : Fin (k + 1) → ℕ} (hq : ∀ i, 0 < q i)
    (hcop : Pairwise (Function.onFun Nat.Coprime q)) (x : ℤ) (i : Fin k) :
    Assay.Lattice.Rns.rescaleRound q (Assay.Lattice.Rns.residues q x) i =
      Assay.Lattice.Rns.roundDiv x (q (Fin.last k)) % q i.castSucc :=
  Assay.Lattice.Rns.rescaleRound_residues hq hcop x i

-- CKKS encoding error: rounding the coefficients of `Δ v` moves each slot by at most `n / 2`.
example {n : ℕ} [NeZero n] {ζ : ℂ} (hζ : ζ ^ n + 1 = 0) (hζ1 : ‖ζ‖ = 1) (Δ : ℝ)
    (v : Assay.Lattice.Negacyclic ℝ n) (c : Assay.Lattice.Negacyclic ℤ n)
    (hc : ∀ i, |((Assay.Lattice.Negacyclic.coeffs c i : ℤ) : ℝ) -
      Δ * Assay.Lattice.Negacyclic.coeffs v i| ≤ 1 / 2) :
    ‖Assay.Lattice.Negacyclic.evalAt (Int.castRingHom ℂ) ζ hζ c -
      Δ * Assay.Lattice.Negacyclic.evalAt Complex.ofRealHom ζ hζ v‖ ≤ n / 2 :=
  Assay.Lattice.Negacyclic.norm_evalAt_sub_le hζ hζ1 Δ v c hc

-- A run against a caching handler is replayed by answers agreeing with its final cache.
open OracleSpec OracleComp in
example {ι σ α : Type} {spec : OracleSpec ι} {impl : QueryImpl spec (StateT σ ProbComp)}
    {cacheOf : σ → spec.QueryCache} (himpl : Assay.RandomOracle.Caches impl cacheOf)
    (oa : OracleComp spec α) (s : σ) {z : α × σ} (hz : z ∈ support ((simulateQ impl oa).run s))
    (ans : QueryImpl spec Id) (hans : ∀ t u, cacheOf z.2 t = some u → ans t = u) :
    evalWithAnswerFn ans oa = z.1 ∧ (∀ e ∈ runLog ans oa, cacheOf z.2 e.1 = some e.2) ∧
      cacheOf s ≤ cacheOf z.2 :=
  Assay.RandomOracle.replay_of_mem_support_run himpl oa s hz ans hans

-- The lazily sampled ideal cipher caches its answers in its edges.
example {K B : Type} [DecidableEq K] [DecidableEq B] [Fintype B] :
    Assay.RandomOracle.Caches (Assay.IdealCipher.impl K B) Assay.IdealCipher.cacheOf :=
  Assay.IdealCipher.caches_impl

-- A fresh answer of the ideal cipher lands in a fixed set with probability at most
-- `|T| / (|B| - n)`.
example {K B : Type} [DecidableEq K] [DecidableEq B] [Fintype B]
    (t : Assay.IdealCipher.Table K B) (q : K × (B ⊕ B)) (hq : Assay.IdealCipher.lookup t q = none)
    (T : Finset B) :
    Pr{let z ← (Assay.IdealCipher.impl K B q).run t}[z.1 ∈ T] ≤
      T.card / ((Fintype.card B - (t.1 q.1).length : ℕ) : ENNReal) :=
  Assay.IdealCipher.prEvent_impl_mem_le t q hq T

-- Raw challenges parsed by the verifier, and statements read through a map, keep the
-- round-by-round knowledge errors.
example {rounds : ℕ} (games : RoundByRound.KnowledgeExtractionFamily rounds) {S : Type}
    (g : S → games.Statement) (C : Fin rounds → Type) [∀ round, SampleableType (C round)]
    (f : (round : Fin rounds) → C round → games.Challenge round) {error : Fin rounds → ENNReal}
    (h : games.ExtensionalConditions error)
    (hf : ∀ round (E : games.Challenge round → Prop),
      Pr{let c ← ($ᵗ C round : ProbComp (C round))}[E (f round c)] =
        Pr{let c ← games.sampleChallenge round}[E c]) :
    (games.reparse g C f).ExtensionalConditions error :=
  games.extensionalConditions_reparse h hf

-- A map whose fibres have one size keeps the uniform law.
example {α β : Type} [Fintype α] [Fintype β] [SampleableType α] [Nonempty α] [SampleableType β]
    {f : α → β} {K : ℕ} (h : Assay.EqualFibres f K) (E : β → Prop) :
    Pr{let a ← ($ᵗ α : ProbComp α)}[E (f a)] = Pr{let b ← ($ᵗ β : ProbComp β)}[E b] :=
  h.prEvent_uniformSample_comp E

-- Against a commuting handler, extra computations before each query leave the output's law
-- unchanged.
open OracleSpec OracleComp in
example {ι σ α τ : Type} {spec : OracleSpec.{0, 0} ι} {impl : QueryImpl spec (StateT σ ProbComp)}
    (h : Assay.RandomOracle.Commutes impl) [MeasurableSpace α]
    (extra : τ → (t : spec.Domain) → OracleComp spec τ)
    (record : τ → (t : spec.Domain) → spec.Range t → τ) (oa : OracleComp spec α) (r : τ)
    (s : σ) :
    𝒟[(simulateQ impl
        ((simulateQ (Assay.RandomOracle.withExtraState extra record) oa).run' r)).run' s] =
      𝒟[(simulateQ impl oa).run' s] :=
  h.evalDist_run'_simulateQ_withExtraState extra record oa r s

-- The lazily sampled ideal cipher, on partial injections, commutes.
example {K B : Type} [DecidableEq K] [DecidableEq B] [Fintype B] :
    Assay.RandomOracle.Commutes (Assay.IdealCipher.implFn (K := K) (B := B)) :=
  Assay.IdealCipher.commutes_implFn

-- A router beside a stateful side oracle, read back through its mirror and side state, is a
-- run of the reference handler.
open OracleSpec OracleComp in
example {ι ι' ιc σ ρ α : Type} [DecidableEq ι] [DecidableEq ι'] {hs : OracleSpec.{0, 0} ι}
    {ht : OracleSpec.{0, 0} ι'} {hc : OracleSpec.{0, 0} ιc} [∀ t, SampleableType (hs.Range t)]
    [∀ t, SampleableType (ht.Range t)] (side : (t : ιc) → σ → ProbComp (hc.Range t × σ))
    (obs : σ → (t : ι) → hs.Range t → σ)
    (route : Assay.RandomOracle.Mirror hs × σ × ρ → (t : ι) →
      Option (Σ t' : ι', ht.Range t' ≃ hs.Range t))
    (record : Assay.RandomOracle.Mirror hs × σ × ρ → ι → ι' → ρ) (decode : ι' → ι)
    (hdec : ∀ s t t' e, route s t = some ⟨t', e⟩ → decode t' = t)
    (oa : OracleComp (unifSpec + (hs + hc)) α) (s₀ : Assay.RandomOracle.Mirror hs × σ × ρ)
    (c₀ : ht.QueryCache) (h₀ : Assay.RandomOracle.RouteInv decode (s₀, c₀)) :
    (fun z => (z.1.1, z.1.2.1, z.1.2.2.1)) <$>
        (simulateQ ht.romImpl
          ((simulateQ (Assay.RandomOracle.routeSideImpl side obs route record) oa).run s₀)).run
          c₀ =ᵈ
      (simulateQ (Assay.RandomOracle.sideOracleImpl side obs) oa).run (s₀.1, s₀.2.1) :=
  Assay.RandomOracle.evalDist_routeSideImpl_run side obs route record decode hdec oa s₀ c₀ h₀

-- The graph game on a trace: an answer's node already a node is hit with probability at most
-- `k q² ε`.
open OracleSpec OracleComp in
example {ι σ N α : Type} {spec : OracleSpec ι} [DecidableEq N]
    {impl : QueryImpl spec (StateT σ ProbComp)} {rec : spec.Domain → σ → Bool}
    (nodeIn : spec.Domain → Finset N) (nodeOut : (t : spec.Domain) → spec.Range t → Option N)
    (Inv : σ → ℕ → Prop) {k : ℕ} (hk1 : 1 ≤ k)
    (hk : ∀ t, (nodeIn t).card ≤ k) (ε : ENNReal) (hε : ε ≠ ⊤) (q : ℕ)
    (hstep : ∀ (t : spec.Domain) (s : σ) (n : ℕ), Inv s n →
      (rec t s = false ∧ ∃ samp : ProbComp (spec.Range t),
        (impl t).run s = (fun u => (u, s)) <$> samp) ∨
      (rec t s = true ∧ ∃ (samp : ProbComp (spec.Range t)) (upd : spec.Range t → σ),
        (impl t).run s = (fun u => (u, upd u)) <$> samp ∧ (∀ u, Inv (upd u) (n + 1)) ∧
        (n < q → ∀ W : Finset N,
          Pr{let u ← samp}[∃ m ∈ nodeOut t u, m ∈ W] ≤ W.card * ε)))
    (oa : OracleComp spec α) (s₀ : σ) (hs₀ : Inv s₀ 0) :
    Pr{let z ← (simulateQ (Assay.RandomOracle.traced impl rec) oa).run (s₀, [])}[
      Assay.RandomOracle.NodeFlag nodeIn nodeOut z.2.2 ∧ z.2.2.length ≤ q] ≤
        k * (q : ENNReal) ^ 2 * ε :=
  Assay.RandomOracle.prEvent_nodeFlag_le nodeIn nodeOut Inv hk1 hk ε hε q hstep oa s₀ hs₀
-- A forger's win against the random oracle's value at its output point is `q + 1` times the
-- win of the reduction that embeds a uniform target at a guessed fresh query.
example {D R β : Type} [DecidableEq D] [SampleableType R] (q : ℕ)
    (A : OracleComp (unifSpec + (D →ₒ R)) (D × β))
    (hA : A.IsQueryBoundP (fun t => t.isRight = true) q)
    (win : β → R → Prop) :
    Pr{let z ← (simulateQ (D →ₒ R).romImpl (Assay.RandomOracle.withFinal A)).run' ∅}[
        win z.2.1 z.2.2] =
      (q + 1) * Pr{let r ← Assay.RandomOracle.embedGame q A}[r.2.2 = true ∧ win r.2.1 r.1] :=
  Assay.RandomOracle.prEvent_romImpl_withFinal_eq q A hA win

-- A measure of a stateful run's state grows by at most the run's query bound, when each
-- counted query raises it by at most one and the others not at all.
open OracleComp OracleSpec in
example {ι σ α : Type} {spec : OracleSpec ι} (impl : QueryImpl spec (StateT σ ProbComp))
    (R : σ → ENNReal) (P : ι → Prop) [DecidablePred P]
    (hP : ∀ t s, ∀ z ∈ support ((impl t).run s), R z.2 ≤ R s + if P t then 1 else 0)
    (oa : OracleComp spec α) {q : ℕ} (hq : IsQueryBoundP oa P q) (s : σ) :
    ∀ z ∈ support ((simulateQ impl oa).run s), R z.2 ≤ R s + q :=
  Assay.RandomOracle.le_add_of_mem_support_run_of_isQueryBoundP impl R P hP oa hq s

-- A property of the state kept by every query outside `P` survives a run with no query in `P`.
open OracleComp OracleSpec in
example {ι σ α : Type} {spec : OracleSpec ι} (impl : QueryImpl spec (StateT σ ProbComp))
    (Q : σ → Prop) (P : ι → Prop) [DecidablePred P]
    (hQ : ∀ t, ¬P t → ∀ s, Q s → ∀ z ∈ support ((impl t).run s), Q z.2)
    (oa : OracleComp spec α) (hq : IsQueryBoundP oa P 0) (s : σ) (hs : Q s) :
    ∀ z ∈ support ((simulateQ impl oa).run s), Q z.2 :=
  Assay.RandomOracle.of_mem_support_run_of_isQueryBoundP_zero impl Q P hQ oa hq s hs

-- Two computations commute against a handler whose queries commute on a relation `C`, when one
-- asks only queries in `P`, the other only queries in `Q`, and `C` holds on `P × Q`.
open OracleComp OracleSpec in
example {ι σ α β γ : Type} {spec : OracleSpec.{0, 0} ι} [MeasurableSpace γ]
    {impl : QueryImpl spec (StateT σ ProbComp)} {C : ι → ι → Prop} {P Q : ι → Prop}
    [DecidablePred P] [DecidablePred Q] (h : Assay.RandomOracle.CommutesOn impl C)
    (hPQ : ∀ t t', P t → Q t' → C t t') (oa : OracleComp spec α) (ob : OracleComp spec β)
    (hoa : IsQueryBoundP oa (fun t ↦ ¬P t) 0) (hob : IsQueryBoundP ob (fun t ↦ ¬Q t) 0) (s : σ)
    (f : α → β → σ → ProbComp γ) :
    𝒟[(simulateQ impl oa).run s >>= fun w ↦ (simulateQ impl ob).run w.2 >>= fun v ↦
        f w.1 v.1 v.2] =
      𝒟[(simulateQ impl ob).run s >>= fun v ↦ (simulateQ impl oa).run v.2 >>= fun w ↦
        f w.1 v.1 w.2] :=
  h.simulateQ_run_bind_simulateQ_run_swap hPQ oa ob hoa hob s f

-- The random oracle with the points of `prog` resampled commutes on pairs of queries at
-- different points or at two unresampled points.
open OracleSpec in
example {ι₀ : Type} [DecidableEq ι₀] {spec₀ : OracleSpec.{0, 0} ι₀}
    [∀ t : spec₀.Domain, SampleableType (spec₀.Range t)] (prog : ι₀ → Bool) :
    Assay.RandomOracle.CommutesOn (Assay.RandomOracle.resampleOracle (spec₀ := spec₀) prog)
      (fun t t' => t ≠ t' ∨ (prog t = false ∧ prog t' = false)) :=
  Assay.RandomOracle.commutesOn_resampleOracle prog

-- A map of states that carries the queries in `P` carries every computation asking only them.
open OracleComp OracleSpec in
example {ι σ σ' α : Type} {spec : OracleSpec.{0, 0} ι} {impl : QueryImpl spec (StateT σ ProbComp)}
    {impl' : QueryImpl spec (StateT σ' ProbComp)} {φ : σ → σ'} {P : ι → Prop} [DecidablePred P]
    (h : Assay.RandomOracle.CarriesOn impl impl' φ P) (oa : OracleComp spec α)
    (hoa : IsQueryBoundP oa (fun t ↦ ¬P t) 0) (s : σ) :
    Prod.map id φ <$> (simulateQ impl oa).run s = (simulateQ impl' oa).run (φ s) :=
  h.map_run_simulateQ oa hoa s

-- Writing a value over the cache at `q` carries every resampled-oracle query away from `q`.
open OracleSpec in
example {ι₀ : Type} [DecidableEq ι₀] {spec₀ : OracleSpec.{0, 0} ι₀}
    [∀ t : spec₀.Domain, SampleableType (spec₀.Range t)] (prog : ι₀ → Bool) (q : ι₀)
    (a : spec₀.Range q) :
    Assay.RandomOracle.CarriesOn (Assay.RandomOracle.resampleOracle (spec₀ := spec₀) prog)
      (Assay.RandomOracle.resampleOracle prog) (fun c ↦ c.cacheQuery q a) (· ≠ q) :=
  Assay.RandomOracle.carriesOn_resampleOracle_cacheQuery prog q a

-- A draw that ignores the state moves to the front of a stateful run, in distribution.
example {σ α β γ : Type} [MeasurableSpace (γ × σ)] (m : StateT σ ProbComp α) (s₀ : ProbComp β)
    (k : α → β → StateT σ ProbComp γ) (s : σ) :
    𝒟[(m >>= fun x ↦ (liftM s₀ : StateT σ ProbComp β) >>= fun b ↦ k x b).run s] =
      𝒟[((liftM s₀ : StateT σ ProbComp β) >>= fun b ↦ m >>= fun x ↦ k x b).run s] :=
  Assay.RandomOracle.evalDist_run_bind_liftM_swap m s₀ k s

-- The ideal cipher with two groups of queries on one table is the split run on two tables, up
-- to a key with edges in both.
open OracleComp in
example {K B α : Type} [DecidableEq K] [DecidableEq B] [Fintype B]
    (oa : OracleComp (Assay.IdealCipher.spec K B + Assay.IdealCipher.spec K B) α)
    (sh pr : Assay.IdealCipher.Table K B) (E : α → Prop) :
    Pr{let z ← (simulateQ (Assay.IdealCipher.sharedImpl K B) oa).run (sh.merge pr)}[E z.1] ≤
      Pr{let z ← (simulateQ (Assay.IdealCipher.splitImpl K B) oa).run (sh, pr)}[E z.1] +
        Pr{let z ← (simulateQ (Assay.IdealCipher.splitImpl K B) oa).run (sh, pr)}[
          z.2.1.Overlap z.2.2] :=
  Assay.IdealCipher.prEvent_sharedImpl_le_splitImpl oa sh pr E

-- Forward queries to a fresh ideal cipher are a random function, up to `q² / |B|`.
open OracleComp OracleSpec in
example {K B α : Type} [DecidableEq K] [DecidableEq B] [Fintype B] [SampleableType B]
    (oa : OracleComp (unifSpec + Assay.IdealCipher.fwdSpec K B) α) (E : α → Prop) {q : ℕ}
    (hq : IsQueryBoundP oa (fun t ↦ Sum.elim (fun _ ↦ false) (fun _ ↦ true) t = true) q) :
    Pr{let z ← (simulateQ (Assay.IdealCipher.fwdImpl K B) oa).run
        Assay.IdealCipher.Table.empty}[E z.1] ≤
      Pr{let z ← (simulateQ (Assay.IdealCipher.fwdSpec K B).romImpl oa).run ∅}[E z.1] +
        (q : ENNReal) ^ 2 * (Fintype.card B : ENNReal)⁻¹ :=
  Assay.IdealCipher.prEvent_fwdImpl_le oa E hq

-- Beside another stateful handler, forward queries to a fresh ideal cipher are a random function,
-- up to `q² / |B|`.
open OracleComp OracleSpec in
example {ι σ K B α : Type} {spec' : OracleSpec ι} [DecidableEq K] [DecidableEq B] [Fintype B]
    [SampleableType B] (O : QueryImpl spec' (StateT σ ProbComp))
    (oa : OracleComp (spec' + Assay.IdealCipher.fwdSpec K B) α) (a : σ) (E : α → Prop) {q : ℕ}
    (hq : IsQueryBoundP oa (fun t ↦ t.isRight = true) q) :
    Pr{let z ← (simulateQ (O.parallelStateT (Assay.IdealCipher.fwdOnlyImpl K B)) oa).run
        (a, Assay.IdealCipher.Table.empty)}[E z.1] ≤
      Pr{let z ← (simulateQ (O.parallelStateT (Assay.IdealCipher.fwdSpec K B).randomOracle)
          oa).run (a, ∅)}[E z.1] + (q : ENNReal) ^ 2 * (Fintype.card B : ENNReal)⁻¹ :=
  Assay.IdealCipher.prEvent_beside_fwdOnlyImpl_le O oa a E hq

-- Two chosen-message games on different handlers, coupled query by query until the first one's
-- state turns bad: the second wins at most as often as the first, plus the bad event.
open OracleComp OracleSpec OracleComp.ProgramLogic.Relational in
example {ι σ₁ σ₂ M PK SK S : Type} {hs : OracleSpec ι}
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
    Pr{let b ← Assay.RandomOracle.cmaExperimentOn impl₂ init₂ keygen verify signer₂ main}[
        b = true] ≤
      Pr{let b ← Assay.RandomOracle.cmaExperimentOn impl₁ init₁ keygen verify signer₁ main}[
          b = true] +
        Pr{let z ← Assay.RandomOracle.cmaFinalOn impl₁ init₁ keygen verify signer₁ main}[
          bad z.2] :=
  Assay.RandomOracle.prEvent_cmaExperimentOn_le_add_bad impl₁ impl₂ init₁ init₂ keygen verify
    signer₁ signer₂ main R bad hinit himpl hsign hmonoImpl hmonoSign

-- Draws that are recorded and never read can be made after the run.
open OracleComp in
example {ι σ κ K α : Type} {spec : OracleSpec ι}
    (base : (t : spec.Domain) → σ → ProbComp (spec.Range t × σ × List κ))
    (D : κ → ProbComp K) (oa : OracleComp spec α) (s : σ) (l : List K) :
    (simulateQ (Assay.RandomOracle.recordDrawsImpl base D) oa).run (s, l) =ᵈ (do
      let z ← (simulateQ (Assay.RandomOracle.countImpl base) oa).run (s, [])
      let ks ← z.2.2.mapM D
      pure (z.1, z.2.1, l ++ ks)) :=
  Assay.RandomOracle.run_simulateQ_recordDrawsImpl_evalDistEq base D oa s l

-- Two of `n` independent draws, each hitting a point with probability at most `δ`, are equal
-- with probability at most `C(n, 2) · δ`.
example {κ K : Type} (D : κ → ProbComp K) {δ : ENNReal}
    (h : ∀ i y, Pr{let k ← D i}[k = y] ≤ δ) (L : List κ) :
    Pr{let ks ← L.mapM D}[¬ ks.Nodup] ≤ L.length.choose 2 * δ :=
  Assay.RandomOracle.prEvent_mapM_not_nodup_le D h L

-- Keys answered by handle and by value agree query by query until two keys coincide or a handle
-- is misused.
open OracleComp OracleComp.ProgramLogic.Relational in
example {K B : Type} [DecidableEq K] [DecidableEq B] [Inhabited K] [SampleableType K]
    [SampleableType B] (f : B → K) (t : (Assay.RandomOracle.handleSpec B).Domain)
    (u : Assay.RandomOracle.HandleState B × List K)
    (s : List K × (Assay.IdealCipher.fwdSpec K B).QueryCache)
    (hR : Assay.RandomOracle.HandleAgree u s) (hb : ¬ Assay.RandomOracle.HandleBad u) :
    RelTriple ((Assay.RandomOracle.handleImpl f t).run u)
      ((Assay.RandomOracle.valueImpl f t).run s)
      (fun p q => Assay.RandomOracle.HandleBad p.2 ∨
        (p.1 = q.1 ∧ Assay.RandomOracle.HandleAgree p.2 q.2)) :=
  Assay.RandomOracle.relTriple_handleImpl_valueImpl f t u s hR hb

-- A chosen-message game whose signer runs a program is one run of the inlined program.
open OracleComp OracleSpec in
example {ι ι' σ M S α : Type} {hs : OracleSpec ι} {progSpec : OracleSpec ι'}
    (impl : QueryImpl (unifSpec + hs) (StateT σ ProbComp))
    (W : QueryImpl progSpec (StateT σ ProbComp)) (prog : M → OracleComp progSpec S)
    (main : OracleComp ((unifSpec + hs) + (M →ₒ S)) α) (s : σ) (log : QueryLog (M →ₒ S)) :
    (simulateQ (Assay.RandomOracle.cmaImplOn impl fun msg s => (simulateQ W (prog msg)).run s)
        main).run (s, log) =
      (fun z => (z.1.1, (z.2, z.1.2))) <$>
        (simulateQ (impl + W)
          ((simulateQ (Assay.RandomOracle.inlineSigner prog) main).run log)).run s :=
  Assay.RandomOracle.run_simulateQ_cmaImplOn_inline impl W prog main s log

-- A program whose queries all lie in a region with no cached entry runs against the lazy random
-- oracle as from the empty cache, its entries added to the initial cache.
open OracleComp OracleSpec in
example {ι α : Type} [DecidableEq ι] {spec : OracleSpec ι}
    [∀ t : spec.Domain, SampleableType (spec.Range t)] (P : ι → Prop) [DecidablePred P]
    {oa : OracleComp spec α} (h : oa.AllQueriesSatisfy P) (cache : spec.QueryCache)
    (hfresh : ∀ t, P t → cache t = none) :
    (simulateQ spec.randomOracle oa).run cache =
      Prod.map id (Assay.RandomOracle.overRegion P cache) <$>
        (simulateQ spec.randomOracle oa).run ∅ :=
  Assay.RandomOracle.run_simulateQ_randomOracle_eq_map_empty P h cache hfresh
