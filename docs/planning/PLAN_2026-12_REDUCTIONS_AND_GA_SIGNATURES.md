# Workstream plan: mechanised isomorphism reductions and verified group-action signatures

**Status:** active, adopted 2026-12-11; decisions D1–D5 taken the same day (§ 13).
**Supersedes:** every cipher-oriented plan under `docs/planning/` and the
"Phase 15" C/C++ implementation scope.
**Inputs:** the December 2026 audit of commit `e7e289b` (HGOE is broken; the
probabilistic security chain is vacuous or tautological; two false claims in
`docs/DEVELOPMENT.md`), and a fresh survey of the reduction code done while
writing this plan (§ 2).

---

## 0. Summary

The project stops being a cipher. It becomes two verified-mathematics
deliverables and one case study, all built on the parts of the repository that
are real:

| Track | Deliverable | Target |
|-------|-------------|--------|
| **Phase 0** | Delete the cipher, correct the literature, harden CI, move to the VCVio toolchain | Prerequisite; 1–2 weeks |
| **Phase 1** | GI ≤ TI (Grochow–Qiao) and GI ≤ PCE (code equivalence), **both directions**, with no hypotheses | ITP 2027 or CPP 2028 paper |
| **Phase 2** | Generic group-action signatures on VCVio in the core library (Σ-protocol, multi-key + parallel repetition, Fiat–Shamir EUF-CMA bound, canonical-form compression), with the LESS instance in a separate `lean_lib` of this repository, extracted to a downstream repository at 2H (done) | Paper (CSF / CCS-workshop / CPP) and upstream PRs to VCVio |
| **Phase 3** | Isogeny protocols in a downstream repository: abstract commutative (effective / restricted effective) action, standard assumptions, CSIDH key exchange, CSI-FiSh on the shared Σ-protocol, then threshold and ring signatures; concrete isogeny mathematics as a separate long-term track | Downstream library; ePrint note on the hidden-group assumption (optional) |

### 0.1 Repository structure (Adam, 2026-12-11)

This repository becomes the **core library**: the abstract group-action
interface and assumptions (including effective versus restricted effective
actions), the generic Σ-protocol and Fiat–Shamir results, and the mechanised
isomorphism reductions. Applications live in **downstream repositories** that
depend on it as a Lake package:

| Repository | Contents | When |
|------------|----------|------|
| this repository, `assay` (core, `Assay`) | `GroupAction/*`, `Hardness/*` (reductions), generic `Assay/*` (relations, Σ-protocols, parallel repetition, Fiat–Shamir, canonical forms) | Phases 1–2 |
| Downstream LESS repository: LESS / MEDS specification checking | LESS instance (monomial action on codes, RREF canonical form), later MEDS (matrix-code action), seed trees, byte-level reference specs | Developed here under a separate `lean_lib` (`LESS`) during Phase 2; extracted to its own repository at milestone 2H |
| `assay-isogeny`: isogeny protocols | Abstract commutative action, CSIDH key exchange, CSI-FiSh, threshold and ring signatures, class-revealing encryption case study | Phase 3; starts fresh against a tagged release of the core |

Rules: the core never imports a downstream library; the separate `lean_lib`
for LESS may import the core but not vice versa, so extraction is a file move
plus a `require`; the core is tagged before each extraction or downstream
start, and downstream repositories pin that tag.

Three findings from the survey change the shape of Phase 1 and are the most
important content of this plan:

1. **The Petrank–Roth encoder in the repository cannot satisfy the statement it
   is meant to discharge.** `GIReducesToCE` quantifies over directed graphs with
   self-loops; `prEncode` ignores loops and loses edge orientation. Two explicit
   counterexamples are in § 2.1. The fix is to state the CE reduction over
   simple graphs (Mathlib `SimpleGraph`), which is also the standard statement.
2. **The repository's notion of code equivalence is permutation equivalence of
   codeword *sets*, not of linear codes**, and the `prEncode` codeword set
   spans the whole ambient space over F₂, so it says nothing about *linear*
   code equivalence. A credible "GI ≤ CE" claim needs a new encoder and a
   linear-code statement (§ 6.4).
3. **The Grochow–Qiao reverse direction has a short, elementary proof route**
   that the existing ~20k-line scaffolding does not use: GL³-isomorphism of two
   unital associative structure tensors is an *isotopy*, and isotopic unital
   associative algebras are isomorphic (Albert's trick, ~1 page). The padded
   encoder is exactly the structure tensor of the unital algebra
   `ℚ[Q_G]/J² × ℚᵖ`, so the whole reverse direction reduces to reading the
   quiver off a radical-square-zero algebra up to isomorphism (§ 6.2). The
   estimate for closing GI ≤ TI drops to roughly 2–3k new lines, after which a
   large part of the existing GrochowQiao subtree becomes dead code and is
   deleted.

---

## 1. Context

### 1.1 What the audit established (accepted 2026-12-11)

- HGOE is insecure: a one-ciphertext overlap distinguisher succeeds with
  probability ≈ 0.92 at n = 344, and an affine-hull test needs about n samples.
  Low-degree invariants do not require knowledge of G.
- `ConcreteOIA` quantifies over computationally unbounded distinguishers, so it
  is false for every ε < 1 on any scheme with two distinct orbits.
  Every Quantitative theorem in the old headline table is therefore inhabited
  only at ε = 1.
- `ConcreteHardnessChain` is equivalent to its own conclusion and runs opposite
  to the Karp reductions it names.
- `INT_CTXT` as formalised is tautological.
- `docs/DEVELOPMENT.md` claims that GI on CFI graphs is GI-complete (false: CFI
  pairs are hard for Weisfeiler–Leman, not complete for GI) and that
  quasi-cyclic codes have `(Z/b)^ℓ ≤ PAut` (false for the codes as constructed).

### 1.2 What is real and survives

- `Orbcrypt/GroupAction/*` (657 lines): orbits, canonical forms
  (`CanonicalForm`), lex-min canonical forms, invariants. Reused by Phase 2.
- `Orbcrypt/Hardness/PetrankRoth*` (≈2.3k lines): encoder, forward direction,
  column-weight machinery.
- `Orbcrypt/Hardness/GrochowQiao*` (≈15k lines): encoder, forward direction
  at the GL³ level (`grochowQiao_forwardObligation`, unconditional), the path
  algebra as a Mathlib `Algebra ℚ`, and σ-extraction from algebra
  isomorphisms of path-only subalgebras
  (`pathOnlySubalgebraGraphIsoObligation_discharge`, unconditional).
- `Orbcrypt/Hardness/{CodeEquivalence,TensorAction}.lean`: the problem
  definitions (minus the OIA material).
- The engineering discipline: zero `sorry`, zero axioms, CI gates.

---

## 2. Findings from the survey (new; read before Phase 1)

### 2.1 `prEncode` is not faithful on directed graphs or self-loops

`GIReducesToCE` (in `Hardness/CodeEquivalence.lean`) requires, for **all**
`adj₁ adj₂ : Fin m → Fin m → Bool`,
`(∃ σ, ∀ i j, adj₁ i j = adj₂ (σ i) (σ j)) ↔ ArePermEquivalent (encode m adj₁) (encode m adj₂)`.
The predicate on the left is isomorphism of directed graphs with loops.

- **Loops.** `numEdges m = m * (m - 1)` excludes the diagonal, so `prEncode`
  never reads `adj i i`. At `m = 1`, `adj₁ := fun _ _ => true` and
  `adj₂ := fun _ _ => false` have identical encodings (so the right side holds
  by reflexivity) but are not isomorphic.
- **Orientation.** An edge codeword's vertex part is `{p.1, p.2}`, symmetric in
  the endpoints; orientation is carried only by *which incidence column* is
  used, and incidence columns are interchangeable. Take `m = 3`, `adj₁` the
  directed 3-cycle `0→1→2→0`, `adj₂` the transitive tournament `0→1, 1→2,
  0→2`. The column transposition `inc(2,0) ↔ inc(0,2)` maps `prEncode 3 adj₁`
  onto `prEncode 3 adj₂` (present edge `(2,0)` goes to present edge `(0,2)`,
  absent `(0,2)` goes to absent `(2,0)`, every other codeword is fixed), yet the
  graphs are not isomorphic (out-degrees `1,1,1` vs `2,1,0`).

So the module docstring's claim that the encoder is "direction-faithful" and
that the iff is "provable for arbitrary (possibly asymmetric) adj" is false.
Consequences: Layer 4–7 of the old R-15 plan, as stated, cannot be completed.
This is a formalisation-gap finding (statement/encoder mismatch), not a
security issue, and nothing downstream depended on the false part because the
reverse direction was never proved.

**Fix (Phase 1A).** State GI ≤ CE over Mathlib `SimpleGraph (Fin m)` (symmetric,
irreflexive adjacency). For simple graphs the reverse direction is short: σ is
a bijection between codeword sets, so it preserves codeword weights and column
weights; incidence columns have column weight 1 and non-isolated vertex columns
have weight `1 + 2·deg ≥ 3`; so σ maps the support `{u, v, inc}` of each present
edge to the support of a present edge with vertex columns going to vertex
columns. That yields the vertex bijection on non-isolated vertices; isolated
vertices are matched by counting. Also add a Lean counterexample theorem for
each failure above so the restriction is justified in-tree.

### 2.2 Codeword-set equivalence is not linear code equivalence

`ArePermEquivalent C₁ C₂ := ∃ σ, ∀ c ∈ C₁, σ • c ∈ C₂` on `Finset (Fin n → F)`.
This is permutation equivalence of *sets of words*. The CE problem behind
LESS, Petrank–Roth and Sendrier's support-splitting algorithm is about
**linear codes** (subspaces), presented by generator matrices. For `prEncode`
the F₂-span of the codewords is all of `F₂^{dimPR m}` (the vertex, absent-edge,
marker and sentinel words are unit vectors, and each present-edge word is a unit
vector plus two vertex unit vectors), so the linear codes of any two graphs of
the same order are equal. Phase 1A therefore delivers only "GI ≤ set
equivalence", which is close to trivial. Claiming "GI ≤ CE" in a paper requires
Phase 1D: a linear-code statement with an encoder whose linear span keeps the
graph (§ 6.4).

### 2.3 The Grochow–Qiao reverse direction has an elementary route

Facts checked against the code:

- `grochowQiaoEncode m adj i j k` equals `[a_i · a_j = a_k]` when all three
  slots are path-algebra slots (`pathSlotStructureConstant`), `2` on the
  padding diagonal, and `0` elsewhere. This is exactly the structure tensor
  (coefficient of basis vector `k` in `b_i · b_j`) of the algebra
  `B(adj) := ℚ[Q_adj]/J² × ℚ^{p(adj)}` in the basis
  `{e_v} ∪ {present arrows} ∪ {2·f_k}` where the `f_k` are the primitive idempotents of the padding factor. `B(adj)` is unital and associative
  and `dim B(adj) = m + m²` for every `adj`.
- The GL³ action is `((A,B,C)·T)_{ijk} = Σ A_{ia} B_{jb} C_{kc} T_{abc}`
  (`TensorAction.lean`). If `T₂ = (A,B,C)·T₁` and `μ_T` is the bilinear
  product with structure tensor `T`, then `μ₂(x, y) = C μ₁(Aᵀx, Bᵀy)`, i.e.
  `B(adj₂)` and `B(adj₁)` are **isotopic**.
- **Albert's trick.** If `f, g, h` are linear bijections with
  `f(x)·g(y) = h(x·y)` between unital associative finite-dimensional algebras,
  then `f(1)` and `g(1)` are units (because `h = L_{f(1)} ∘ g = R_{g(1)} ∘ f`
  is bijective) and `φ(x) := f(1)⁻¹ · h(x) · g(1)⁻¹` is an algebra
  isomorphism. One page on paper; a few hundred lines in Lean.
- **Reading the graph off `B(adj)`.** Let `J` be the set of nilpotent
  elements; in `B(adj)` this is the span of the arrows, an ideal with
  `J² = 0`, and every algebra isomorphism maps `J` onto `J`. The composite
  `span{e_v, f_k} → B → B/J ≅ ℚ^{m+p}` makes `φ` induce an injective unital
  algebra endomorphism of `ℚ^N`, which must permute the coordinate idempotents
  (orthogonal non-zero 0/1 vectors summing to 1, counted). Because `J² = 0`,
  `e·x·e' = ε·x·ε'` for `x ∈ J` whenever `e ≡ ε (mod J)`, so `φ` gives linear
  isomorphisms between corners `e_u J e_v` and `ε_{πu} J ε_{πv}`. Corner
  dimensions are `[adj u v]` on vertex idempotents and `0` whenever a padding
  idempotent is involved. Hence π restricted to non-isolated vertices is a
  directed-graph isomorphism of the non-isolated parts (loops included), and
  isolated vertices are matched by counting.

This proves `GrochowQiaoRigidity` outright, for directed graphs with loops (no
restriction needed on the TI side), and with a mild generalisation over any
field of characteristic ≠ 2 (the padding constant `2` must be non-zero; over
characteristic 2 use `1`). It bypasses the Manin tensor-stabiliser route,
Wedderburn–Mal'cev conjugacy and the "Path A / Path B" obligation layering.

---

## 3. Goals and non-goals

**Goals.**

1. Hypothesis-free Lean theorems: `GI ≤ TI` (both directions) and `GI ≤ PCE`
   for linear codes (both directions), stated in Mathlib vocabulary
   (`SimpleGraph`, `≃g`, `Submodule`, `Matrix.GeneralLinearGroup`).
2. A reusable, VCVio-based library of group-action identification and
   signature schemes, with an EUF-CMA bound in the ROM that composes VCVio's
   generic Fiat–Shamir theorem with proven Σ-protocol properties.
3. A repository whose every file serves goal 1 or goal 2, whose documentation
   claims only what Lean proves, and whose CI enforces that.

**Non-goals.**

- Any claim that the reductions give *average-case* hardness for cryptography.
  The reductions are worst-case Karp reductions; signature security rests on an
  average-case group-action assumption stated as an explicit hypothesis.
- Complexity-theoretic formalisation of "polynomial time". A Turing-machine
  cost model stays out of scope (risk R5). Since 2026-12-14 the reduction
  Props instead require *uniform projections* (every output entry a fixed
  function of at most one adjacency bit, with the layout given by arithmetic
  terms in `m` and the entry's position; `Assay/Hardness/Uniform.lean`),
  which excludes encoders chosen on isomorphism classes; that the terms are
  logspace-computable is the one step argued informally.
- Reviving any part of HGOE, the KEM, AEAD, public-key or GAP code.

---

## 4. Repository disposition (Phase 0)

Adam's instruction: *remove code that serves no purpose under the new
roadmap*. Deletion is preferred to quarantine; git history keeps everything.

### 4.1 Lean: delete

| Path | Lines | Reason |
|------|------:|--------|
| `Orbcrypt/Crypto/*` | 1,401 | Cipher syntax, IND-CPA games, `ConcreteOIA` (false for ε < 1) |
| `Orbcrypt/Probability/*` | 1,475 | Only consumers are cipher modules and the OIA parts of the hardness files; Phase 2 uses VCVio's probability layer |
| `Orbcrypt/Theorems/*` | 793 | Cipher correctness and invariant-attack theorems |
| `Orbcrypt/KEM/*` | 1,153 | Cipher KEM |
| `Orbcrypt/Construction/*` | 1,583 | HGOE |
| `Orbcrypt/KeyMgmt/*` | 669 | Cipher key management |
| `Orbcrypt/AEAD/*` | 4,302 | MACs and AEAD on the cipher; `INT_CTXT` tautological. (Carter–Wegman / polynomial MAC proofs are correct but unrelated to the roadmap; VCVio has its own MAC layer) |
| `Orbcrypt/PublicKey/*` | 2,233 | Cipher public-key scaffolding |
| `Orbcrypt/Optimization/*` | 407 | Cipher decryption optimisation |
| `Orbcrypt/Hardness/Reductions.lean` | 861 | `ConcreteHardnessChain` (tautological, wrong direction) |
| `Orbcrypt/Hardness/Encoding.lean` | 143 | Only used by `Reductions.lean` (imported but unused by `GrochowQiao.lean`) |
| OIA sections of `Hardness/CodeEquivalence.lean` and `Hardness/TensorAction.lean` | ≈250 | `ConcreteCEOIA`, `ConcreteTensorOIA`, orbit distributions, `SurrogateTensor`, `punitSurrogate`, `s2Surrogate` |
| `GIReducesToCE_card_nondegeneracy_witness`, `GIReducesToTI_nondegeneracy_witness` | small | Type-level placeholders; replaced by real inhabitants in Phase 1 |

Total ≈ 15k lines deleted, leaving ≈ 20k lines (the hardness subtree plus
`GroupAction`). A second pruning pass happens in Phase 1C after the new GQ
proof lands (expected to remove most of `GrochowQiao/Manin/`,
`WedderburnMalcev`, `WMSigmaExtraction`, `Discharge`, `AlgEquivFromGL3`,
`PathOnlyTensor`, `Rigidity` Prop layering, `TensorIdentityPreservation`,
`RankInvariance` unless used; decided mechanically by the dead-declaration
tool in § 9).

### 4.2 Non-Lean: delete

- `implementation/` (GAP HGOE prototype, benchmarks CSV, test vectors).
- `docs/benchmarks/`, `docs/PARAMETERS.md`, `docs/USE_CASES.md`,
  `docs/MORE_USE_CASES.md`, `docs/PUBLIC_KEY_ANALYSIS.md`, `docs/POE.md`,
  `docs/audits/` (audits of deleted code), and cipher-era plans under
  `docs/planning/` and `docs/dev_history/` (phase plans, workstream plans).
- `scripts/audit_phase_16.lean` (hand-maintained `#print axioms` list over a
  deleted API; replaced by an automatic audit, § 9), `scripts/generate_test_vectors.lean`,
  `scripts/legacy/`, the GAP install in `scripts/setup_lean_env.sh`, and the
  GAP gate in CI.
- `docs/dev_history/WORKSTREAM_CHANGELOG.md` (8k lines of cipher-workstream
  history) is replaced by a short `docs/HISTORY.md` that records the pivot and
  points at the last cipher commit (`e7e289b`) for anyone who needs it.

### 4.3 Literature: rewrite or correct (Adam's request, 2026-12-11)

Every document that survives must describe the new direction and state the
cipher's status honestly.

| Document | Action |
|----------|--------|
| `README.md` | Rewrite: what the project is now (mechanised isomorphism reductions + verified group-action signatures), status table of proved theorems, a short "History: Orbcrypt the cipher" section stating that HGOE is broken and why, with a link to the retrospective |
| `docs/DEVELOPMENT.md` | Replace with a new master specification for the reductions and the signature library. The cipher specification is removed, not corrected |
| `docs/CIPHER_RETROSPECTIVE.md` (new) | The honest record: the scheme, the attacks (overlap distinguisher, affine hull, low-degree invariants), why the formal chain was vacuous (`ConcreteOIA` over unbounded adversaries, tautological chain, tautological `INT_CTXT`), and the two false claims with corrections (CFI is not GI-complete; the QC-code PAut claim is false). Seed for the optional negative-result note |
| `docs/COUNTEREXAMPLE.md` | Folded into the retrospective, then deleted |
| `docs/HARDNESS_ANALYSIS.md` | Rewrite as `docs/REDUCTIONS.md`: the reductions as they are proved, with the LESS/MEDS alignment notes kept only where accurate; remove the CFI-completeness and QC-PAut claims |
| `docs/API_SURFACE.md` | Regenerate for the surviving API; new Status vocabulary (§ 9.4) |
| `docs/VERIFICATION_REPORT.md` | Replace the 200 KB report with a short generated report (build, axioms, sorry, statement freeze) |
| `CLAUDE.md` / `AGENTS.md` | Rewrite project description, layout, status and the release-messaging policy for the new theorems; keep the conventions that still apply; keep the two files byte-identical below the header |
| `docs/research/grochow_qiao_*.md` | Keep; add a note on the isotopy route |
| `docs/research/outer_automorphism_gadgets.md` | Keep if it serves Phase 1D; otherwise delete |
| Paper drafts | `paper/signatures/` holds the 2G signatures draft; the Phase 1E reductions paper is not started |

---

## 5. Phase 0 — cleanup, literature, CI, toolchain

| Step | Content | Exit criterion |
|------|---------|----------------|
| 0.1 | Delete the modules in § 4.1–4.2; strip OIA sections; fix `Orbcrypt.lean` root imports | `lake build` green on current pin |
| 0.2 | Literature rewrite per § 4.3 | No surviving document mentions HGOE except README history + retrospective |
| 0.3 | CI rework (§ 9): automatic axiom audit, statement-freeze file, naming check in CI, remove GAP gate | All gates green |
| 0.4 | Toolchain bump to the VCVio pin (§ 8) | Green on Lean v4.36.0 + Mathlib `fc4f59e` |
| 0.5 | Rename decision (D1) | Recorded |

0.1–0.3 are one PR; 0.4 is its own PR because Mathlib bumps produce noisy
diffs. 0.4 runs after the prune (≈15k fewer lines to port) and can run in
parallel with Phase 1A, which touches only `PetrankRoth*` and is mostly
`Finset` reasoning that ports easily.

---

## 6. Phase 1 — mechanised isomorphism reductions

### 6.0 Shared vocabulary (new module `Assay/Hardness/GraphIso.lean`)

```lean
/-- Isomorphism of directed graphs with loops, as `Bool` adjacency. -/
def DigraphIso (adj₁ adj₂ : Fin m → Fin m → Bool) : Prop :=
  ∃ σ : Equiv.Perm (Fin m), ∀ i j, adj₁ i j = adj₂ (σ i) (σ j)

/-- Bool adjacency of a simple graph. -/
def SimpleGraph.toBoolAdj (G : SimpleGraph (Fin m)) [DecidableRel G.Adj] :
    Fin m → Fin m → Bool := fun i j => decide (G.Adj i j)

theorem digraphIso_toBoolAdj_iff (G₁ G₂ : SimpleGraph (Fin m)) … :
    DigraphIso G₁.toBoolAdj G₂.toBoolAdj ↔ Nonempty (G₁ ≃g G₂)
```

Headline statements are given in both forms: `Nonempty (G₁ ≃g G₂) ↔ …` for
the paper and `DigraphIso` for the TI side, where digraphs with loops are
handled natively.

The existing Props `GIReducesToCE` / `GIReducesToTI` are restated:

```lean
/-- A many-one reduction from simple-graph isomorphism to codeword-set
    permutation equivalence, with uniform positive size. -/
def GIReducesToCodewordSetEquiv : Prop := ∃ dim size encode, … ∧
  ∀ m (G₁ G₂ : SimpleGraph (Fin m)) [DecidableRel G₁.Adj] [DecidableRel G₂.Adj],
    Nonempty (G₁ ≃g G₂) ↔ ArePermEquivalent (encode m G₁) (encode m G₂)

/-- … to permutation equivalence of linear codes over `F`. -/
def GIReducesToLinearCE (F) [Field F] : Prop := …

/-- … from digraph isomorphism to 3-tensor isomorphism over `F`. -/
def DigraphIsoReducesToTI (F) [Field F] : Prop := …   -- current `GIReducesToTI`
```

The old name `GIReducesToCE` is removed, because under its current body it is
not satisfiable by the encoder it was written for, and because "CE" in the
literature means linear codes. (Naming rule: names describe content.)

**Update (2026-12-14).** These bodies only asked for *some* encoder with the
iff, which an encoder chosen on isomorphism classes satisfies. The Props now
ask for a uniform projection (`UniformProjection`): the encoder's output has
a polynomial shape, every entry reads at most one adjacency bit, and the
shape, the bit and the values are arithmetic terms in `m` and the entry's
position. See `docs/REDUCTIONS.md` § 1a.

### 6.1 Phase 1A — Petrank-style codeword-set reduction, both directions

New/changed modules: `Hardness/GraphIso.lean` (new),
`Hardness/PetrankRoth/Reverse.lean` (new), `Hardness/PetrankRoth.lean`
(docstring corrections, iff assembly, inhabitant).

| Theorem | Statement |
|---------|-----------|
| `prEncode_not_faithful_loops` | `∃ adj₁ adj₂ : Fin 1 → Fin 1 → Bool, ¬ DigraphIso adj₁ adj₂ ∧ ArePermEquivalent (prEncode 1 adj₁) (prEncode 1 adj₂)` |
| `prEncode_not_faithful_orientation` | the m = 3 counterexample of § 2.1 |
| `colWeight_prEncode_simple_at_vertex` | `colWeight = 1 + 2 · G.degree v` |
| `permuteCodeword_weight` | σ preserves Hamming weight |
| `arePermEquivalent_bijOn` | with equal cardinalities σ is a bijection of codeword sets (exists as `permuteCodeword_self_bij_of_self_preserving`-style lemmas) |
| `prEncode_reverse` | `ArePermEquivalent (prEncode m G₁) (prEncode m G₂) → Nonempty (G₁ ≃g G₂)` |
| `prEncode_iff` | the iff for simple graphs |
| `petrankRoth_reducesToCodewordSetEquiv` | `GIReducesToCodewordSetEquiv` |

Estimate: 700–1,000 lines, 1–2 weeks. The marker columns become unnecessary
for this version; they are kept for now and revisited in 1D.

**Outcome (2026-12-11, PR #91).** Done in about 400 lines, in
`Hardness/PetrankRoth/Reverse.lean` alone (no `GraphIso.lean` was needed).
The proof does not use the closed-form vertex weight or Hamming-weight
preservation: an edge word has three true coordinates, so its image is a
present-edge word, and the incidence column (weight 1) cannot land on an
endpoint vertex column (weight ≥ 2). The statement takes symmetric,
loopless Boolean matrices (`IsSimpleAdj`) and is wrapped for `SimpleGraph`
and `≃g`. `prEncode_not_faithful_on_loops` is proved; the m = 3 orientation
counterexample stays a documented argument, not a theorem.

### 6.2 Phase 1B — Grochow–Qiao reverse direction via isotopy

New modules (names indicative):

```
Hardness/GrochowQiao/Isotopy.lean          Albert's trick, field-generic
Hardness/GrochowQiao/PaddedAlgebra.lean    B(adj) := pathOnly(adj) × (Fin p → F), basis, encoder = structure tensor
Hardness/GrochowQiao/RadicalSquareZero.lean nilpotent set = J, corners, permutation of primitive idempotents
Hardness/GrochowQiao/RigidityProof.lean    GrochowQiaoRigidity, the hypothesis-free inhabitant
```

Key declarations:

```lean
/-- Structure tensor of a finite-dimensional algebra in a basis. -/
def structureTensor (b : Basis (Fin n) F A) : Tensor3 n F :=
  fun i j k => b.repr (b i * b j) k

/-- GL³ isomorphism of structure tensors is isotopy. -/
theorem isotopy_of_tensorIso (b₁ : Basis (Fin n) F A₁) (b₂ : Basis (Fin n) F A₂)
    (g : GL (Fin n) F × GL (Fin n) F × GL (Fin n) F)
    (h : g • structureTensor b₁ = structureTensor b₂) :
    ∃ f₁ f₂ f₃ : A₂ ≃ₗ[F] A₁, ∀ x y, f₁ x * f₂ y = f₃ (x * y)

/-- Albert: isotopic unital associative finite-dimensional algebras are isomorphic. -/
theorem nonempty_algEquiv_of_isotopy [Ring A₁] [Ring A₂] [Algebra F A₁] [Algebra F A₂]
    [FiniteDimensional F A₁] (f₁ f₂ f₃ : A₂ ≃ₗ[F] A₁) (h : ∀ x y, f₁ x * f₂ y = f₃ (x * y)) :
    Nonempty (A₂ ≃ₐ[F] A₁)

theorem grochowQiaoEncode_eq_structureTensor (adj) :
    grochowQiaoEncode m adj = structureTensor (paddedBasis m adj)

theorem digraphIso_of_algEquiv_padded (φ : paddedAlgebra m adj₁ ≃ₐ[ℚ] paddedAlgebra m adj₂) :
    DigraphIso adj₁ adj₂

theorem grochowQiaoRigidity : GrochowQiaoRigidity

theorem grochowQiao_reducesToTI : DigraphIsoReducesToTI ℚ
theorem grochowQiao_simpleGraph_iff (G₁ G₂ : SimpleGraph (Fin m)) … :
    Nonempty (G₁ ≃g G₂) ↔ AreTensorIsomorphic (grochowQiaoEncode m G₁.toBoolAdj) (grochowQiaoEncode m G₂.toBoolAdj)
```

Proof plan for `digraphIso_of_algEquiv_padded`, avoiding quotient algebras:

1. `mem_nilradical_iff`: in `B(adj)`, `x` is nilpotent iff its coordinates on
   `{e_v, f_k}` vanish (the semisimple projection `s : B → F^N` is an algebra
   hom with nilpotent kernel `J`, and `F^N` is reduced).
2. `φ` maps nilpotents to nilpotents, so `φ(J₁) = J₂` and `s₂ ∘ φ` vanishes on
   `J₁`; it descends to an injective unital algebra hom `ψ : F^N → F^N`.
3. `ψ` sends the coordinate idempotents to pairwise orthogonal non-zero
   idempotents summing to 1; in `F^N` these are indicator vectors of disjoint
   non-empty sets covering `Fin N`; there are N of them, so each is a singleton:
   `ψ = π`-coordinate permutation.
4. For idempotents `e ≡ ε (mod J)` and `x ∈ J`: `e x e' = ε x ε'` (uses
   `J² = 0`). Hence `φ` restricts to linear equivalences
   `ε_i J₁ ε_j ≃ ε_{π i} J₂ ε_{π j}`, so `finrank` of corners is preserved.
5. Corner ranks in `B(adj)`: `[adj u v]` for vertex idempotents `u, v`;
   `0` if either index is a padding idempotent.
6. π maps non-isolated vertices of `adj₁` (some non-zero corner in row or
   column) to non-isolated vertices of `adj₂`; counting gives a bijection of
   isolated vertices; assemble σ and verify `adj₁ i j = adj₂ (σ i) (σ j)`.

Reuse: `pathAlgebraQuotient` and its `Algebra ℚ` instance
(`AlgebraWrapper.lean`), the path-only subalgebra, `presentArrows`,
`slotEquiv`, `liftedSigmaGL` (forward direction).
Estimate: 2–3k lines, 3–5 weeks. The step most likely to cost more than
planned is 1 (bridging `Tensor3`/`Fin (dimGQ m)` indexing to a Mathlib
`Basis` of a product algebra).

**Spike first (2–3 days):** prove `nonempty_algEquiv_of_isotopy` and
`isotopy_of_tensorIso` in isolation. They are field-generic, short, and
de-risk the whole route. If they go through, commit to 1B as planned.

**Outcome (2026-12-11).** Done in about 1,000 lines rather than 2–3k.
`Hardness/Isotopy.lean` and `Hardness/TensorIsotopy.lean` give the isotopy
and Albert steps (PR #95). `Hardness/SquareZeroSplitting.lean` proves steps
1–4 abstractly for any algebra split by orthogonal idempotents over a
square-zero ideal, without quotient algebras and with "corner non-zero" in
place of corner rank. It characterises `J` as `{x | ∀ a, (ax)² = 0}`.
`Hardness/GrochowQiao/EncoderAlgebra.lean` builds `B(adj)` as
`pathOnlyAlgebraSubalgebra × (padding slots → ℚ)`. It proves
`structureTensor_encoderBasis`, computes the link relation, and does
step 6 with `Equiv.extendSubtype`. The headlines are
`grochowQiaoEncode_reverse`, `grochowQiaoRigidity_holds`,
`grochowQiaoEncode_iff_areTensorIsomorphic` and `grochowQiao_reducesToTI`.
The `SimpleGraph` corollary and the rename to a digraph-named `Prop` are
left to Phase 1C.

### 6.3 Phase 1C — prune the GrochowQiao subtree

After 1B, run the dead-declaration tool (§ 9.2) with roots = the Phase 1
headline theorems. Delete every module with no live declaration; inline or
delete dead declarations in live modules. Expected outcome: GrochowQiao
subtree from ≈15k lines to ≈5–7k. Also delete the research-scope Props that
the new proof makes redundant (`GL3InducesArrowPreservingPerm`,
`GL3InducesAlgEquivOnPathSubspace`, `RestrictedGL3OnPathOnlyTensor`,
`PathOnlyAlgEquivObligation`, …) and the `*_under_rigidity` theorems, keeping
only the unconditional inhabitant.

**Outcome (2026-12-11).** The GrochowQiao subtree went from about 15,700 to
4,900 lines, and the axiom audit from 1,349 to 866 constants. 24 modules were
deleted, including the `GrochowQiaoRigidity` Prop and its inhabitant (the
unconditional theorem is `grochowQiaoEncode_reverse`), every research-scope
Prop, the Wedderburn–Mal'cev and Manin tensor-stabilizer chains, and the
`*_under_rigidity` theorems. The live declarations of deleted modules moved to
`GrochowQiao/PresentArrows.lean` and `GrochowQiao/PathOnlyAlgebra.lean`. The
forward direction is now stated once, as `grochowQiaoEncode_forward` in
`GrochowQiao.lean`. A follow-up PR added `Hardness/GraphIso.lean`
(`DigraphIso`, `adjBool`, `digraphIso_adjBool_iff`; § 6.0 used the name
`toBoolAdj`, the existing `adjBool` was kept), renamed `GIReducesToTI` to
`DigraphIsoReducesToTI`, and proved `grochowQiaoEncode_simpleGraph_iff`.

### 6.4 Phase 1D — GI ≤ linear permutation code equivalence

Definitions (`Hardness/LinearCode.lean`, new):

```lean
abbrev LinearCode (F) [Field F] (n : ℕ) := Submodule F (Fin n → F)

def permEquiv (σ : Equiv.Perm (Fin n)) : (Fin n → F) ≃ₗ[F] (Fin n → F) :=
  LinearEquiv.funCongrLeft F F σ.symm

def ArePermEquivalentLinear (C₁ C₂ : LinearCode F n) : Prop :=
  ∃ σ : Equiv.Perm (Fin n), C₁.map (permEquiv σ : _ →ₗ[F] _) = C₂

/-- Codes presented by generator matrices (rows span the code). -/
def codeOfGenerator (M : Matrix (Fin k) (Fin n) F) : LinearCode F n := Submodule.span F (Set.range M)
```

Encoder design is the open research item of Phase 1:

- **Spike 1D.0 (1 week): fix the encoder on paper.** Read Petrank–Roth 1997
  (IEEE Trans. IT 43(5)) for their construction and its reverse direction;
  read Bardet–Otmani–Saeed-Taha (arXiv 1905.00073) and the 2025 survey of CE
  reductions (arXiv 2502.07916) for alternatives. Acceptance criterion: an
  encoder over F₂ (or any F_q) and a reverse-direction proof sketch based on a
  characterisation of the minimum-weight (or fixed-weight) codewords of the
  linear code, so that a coordinate permutation between codes restricts to a
  bijection between those codeword sets, and the 1A argument applies.
- **1D.1** Prove that characterisation in Lean (weight enumeration on a
  `Submodule` over a finite field; expect `Finset.filter` over the code as a
  `Fintype`).
- **1D.2** Forward direction (reuse `liftAut` pattern), reverse via 1A.
- **1D.3** `petrankRoth_reducesToLinearCE : GIReducesToLinearCE (ZMod 2)`.

Estimate: 2–4k lines, 4–8 weeks, the largest uncertainty in Phase 1 (risk R2).
If 1D slips past the paper deadline, the paper narrows to GI ≤ TI plus the
codeword-set result, explicitly labelled as such.

**Outcome (2026-12-11).** Done in about 600 lines, over every field rather
than `ZMod 2`. `Hardness/LinearCode.lean` has the definitions above (with
`permCode π = LinearMap.funLeft F F π.symm`), `arePermEquivalentLinear_reindex_iff`
and `GIReducesToLinearCE`. The encoder (`Hardness/GraphCode.lean`) adds a
weight-4 *vertex row* per vertex to the Petrank–Roth incidence code, and
gives every row three private coordinates. Codewords are combinations of rows
with coefficients read off the private coordinates, so a codeword of weight at
most 5 is a multiple of one row (`exists_support_eq_of_mem_code`). A
coordinate permutation between codes therefore matches vertex rows with
vertex rows and edge rows with edge rows, and an edge row meets exactly the
vertex rows of its endpoints, which gives the isomorphism. The vertex rows
remove the column-weight and isolated-vertex case analysis of 1A. The
headline is `GraphCode.graphCode_reducesToLinearCE : GIReducesToLinearCE F`.
By D4 the ITP 2027 target stands.

A follow-up generalised `exists_vertex_map` to any linear map that moves
supports along a permutation. Monomial maps qualify, so the same encoder
proves `GIReducesToMonomialCE F` (`graphCode_reducesToMonomialCE`): GI reduces
to the code equivalence problem of LESS, over every field, worst case only.

### 6.5 Phase 1E — paper

- Venue: **ITP 2027** if Phase 1D lands by the ITP deadline (historically
  February–March), otherwise **CPP 2028** (historically mid-September 2027).
  Check the calls when they appear; record the dates in project memory.
- Content: (i) the reductions and their statements; (ii) the isotopy route to
  GQ rigidity, which is the mathematical contribution of the formalisation;
  (iii) the two encoder pitfalls of § 2.1–2.2 as a lesson in stating Karp
  reductions; (iv) engineering: size, axioms, statement freeze.
- Artefact: tagged release, Zenodo DOI, reproducible build instructions.
- Location: `paper/reductions/` (LaTeX, `lipics` class for ITP).

---

## 7. Phase 2 — verified group-action signatures on VCVio

### 7.1 Design

Generic over a finite group acting on a set, with an optional commuting
action quotiented out by a canonical form (the LESS "canonical forms"
formulation of Persichetti–Santini, ASIACRYPT 2023).

- Relation (single key): `rel (x₀, x₁) g := decide (g • x₀ = x₁)`.
- Σ-protocol (binary challenge): commit `y := h • x₀` with `h` uniform; on
  `c = 0` respond `h`, on `c = 1` respond `h * g⁻¹`; verify `r • x_c = y`.
- Multi-key (challenge `c ∈ Fin s`, public keys `x_i = g_i • x₀`), relation
  "a `g` with `g • x_i = x_j` for some `i ≠ j`" (special soundness gives
  exactly that); reduce the single-target problem to it by random
  self-reduction (done: `mkSelfReduction_bound`, factor 2).
- Parallel repetition (`t` rounds, challenge `Fin t → Fin s`), and the
  fixed-weight challenge variant used by LESS.
- Canonical-form variant: actions of `G` and `H` on `X` with
  `[SMulCommClass G H X]` and `cf : CanonicalForm H X` (from
  `Assay/GroupAction/Canonical.lean`). Commit `cf.canon (h • x₀)`; verify
  `cf.canon (r • x_c) = commit`; relation
  `rel (x₀, x₁) g := decide (cf.canon (g • x₀) = cf.canon x₁)`.
- Fiat–Shamir: VCVio's `FiatShamir.inROM` and its `euf_cma_bound`
  (`VCVio/CryptoFoundations/FiatShamir/Sigma/Security.lean`), which needs
  special soundness, HVZK with a transcript simulator, and a commitment
  predictability bound β. We prove those three for our protocols and get
  EUF-CMA as a corollary.

### 7.2 Modules (`Assay.Signatures`; see D1)

All modules below are in the core except `Assay/Instances/LinearCode.lean`,
which became the `LESS` library (`LESS/Monomial.lean`, `RREF.lean`,
`Gauss.lean`, `Instance.lean`), now in a downstream repository.

```
Assay/Sigma/Basic.lean     gaRel, gaSigma; completeness, special soundness, perfect HVZK, β bound (done)
Assay/Sigma/MultiKey.lean      s-key variant; honest and multi-target relations; relabelling (done)
Assay/MultiTarget.lean         random self-reduction, two-key ≤ multi-target, factor 2 (done)
Assay/Sigma/Parallel.lean  VCVio's parallel repetition restated for SigmaProtocol.parallel (generic part moved to VCVio)
Assay/Sigma/FixedWeight.lean  fixed-weight challenge sets (LESS) (done)
Assay/Sigma/Canonical.lean     canonical-form quotient variant (done, one key)
Assay/Signature.lean       gaGenerable, gaSignature := FiatShamir.inROM …; gaSignature_euf_cma_bound (done)
Assay/Instances/LinearCode.lean  monomial action on generator matrices mod GL_k; RREF canonical form; LCE relation (done downstream: LESS/Monomial.lean, RREF.lean, Gauss.lean, Instance.lean)
Assay/Instances/Toy.lean       S_n on Fin n → Bool; executable sign/verify at toy sizes (tests only; insecure by design)
```

### 7.3 Headline theorems

```lean
theorem gaSigma_perfectlyComplete : (gaSigma G X).PerfectlyComplete …
theorem gaSigma_speciallySound    : (gaSigma G X).SpeciallySound
theorem gaSigma_perfectHVZK       : (gaSigma G X).PerfectHVZK (gaSimTranscript G X)
theorem gaSigma_simCommitPredictability :
    (gaSigma G X).simCommitPredictability (gaSimTranscript G X) (k / |G|)  -- every |Stab x| ≤ k
theorem parallel_speciallySound (h : σ.SpeciallySound) : (σ.parallel t).SpeciallySound
theorem gaSignature_euf_cma_bound … -- instance of FiatShamir.euf_cma_bound, challenge space s^t
theorem canonicalSigma_* -- same four properties for the quotient variant
theorem lessSignature_euf_cma_bound … -- LESS-style instance, hypothesis = LCE hardness relation
```

The β bound is `max_y Pr[r • x = y] ≤ |Stab(x)| / |G|`. VCVio's
predictability property quantifies over every statement, so the proved form
takes a bound `k` on every stabiliser (`k = 1` for a free action) and gives
`β = k / |G|`.

**Progress (2026-12-11).** `Assay/Sigma/Basic.lean` and
`Assay/Signature.lean` prove the four properties of the one-bit
`gaSigma` and instantiate `FiatShamir.euf_cma_bound`
(`gaSignature_euf_cma_bound`). Statements are pairs `(x₀, x₁)`, so a LESS
public key (base code and its image) is a statement without change.
Generic `t`-fold parallel repetition
(`sigmaParallel`, from `sigmaUnit`, `sigmaProd` and `sigmaMap`; since
2026-12-12 VCVio's `SigmaProtocol.parallel`, `unit`, `prod`, `map`), preserving
all four properties with predictability `β ^ t`; the signature is now the
`t`-round one, with challenge term `2⁻ᵗ`. Fixed-weight challenges are done
for two keys: `FixedWeight t w` restricts `sigmaParallel` through VCVio's
`restrictChallenges`, and special HVZK (now VCVio's `SigmaProtocol/SpecialHVZK.lean`)
supplies the simulator, giving `gaSignatureFixedWeight_euf_cma_bound` with
challenge term `1 / C(t, w)`. The multi-key protocol (`Assay/Sigma/MultiKey.lean`)
and its signatures `mkSignature` (challenge term `s⁻ᵗ`) and `mkSignatureSparse`
(LESS shape, `1 / (C(t, w) · n ^ w)`) are proved against a VCVio patch that
assumes HVZK only on generated keys (`FiatShamir.euf_cma_bound_of_hvzkOn`):
VCVio's single-relation theorem cannot express a protocol whose special
soundness extracts a weaker relation than the prover needs. The patch is
carried by the `swva-technologies/VCVio` fork, which Assay pins until it is
merged upstream (§ 8). `Assay/MultiTarget.lean` proves the random self-reduction:
`mkSelfReduction adv` embeds a two-key instance into `s` keys with random
flags, and `mkSelfReduction_bound` bounds multi-target success by twice its
two-key success, so `mkSignature_euf_cma_twoKey_bound` and
`mkSignatureSparse_euf_cma_twoKey_bound` hold on the same problem as
`gaSignature`. This completes 2B. `Assay/Sigma/Canonical.lean` is the
canonical-form variant (2E): `canonSigma` with its four properties and the
special-HVZK pair, and `canonSignature` / `canonSignatureFixedWeight` with
their EUF-CMA bounds in `Assay/Signature.lean`. The predictability bound
takes `k ≥ |{g | g • x ∈ H • x}|` for every `x`. The `s`-key canonical
variant (the full LESS shape) goes with the linear-code instance (2F).

2F has started in the separate `lean_lib LESS`: `LESS/Monomial.lean` defines
the monomial group `(ι → Fˣ) ⋊ Perm ι`, its action on generator matrices, the
commuting `GL k` action and row spaces; `LESS/Instance.lean` instantiates the
one-key canonical-form signatures (`lessSignature_euf_cma_bound`) and shows
that a key-recovery witness is a monomial code equivalence. The canonical form
is a parameter. The
instance is on full-rank generator matrices (`FullRank`); over all matrices the
predictability hypothesis is vacuous. For full rank, key recovery is exactly
monomial code equivalence (`exists_canonRel_iff_areMonomialEquivalentLinear`).
The `s`-key canonical variant is `Assay/Sigma/CanonicalMultiKey.lean`
(`mkCanonSigma`, keys published as canonical forms), with
`mkCanonSignatureSparse_euf_cma_bound` (the LESS shape) in
`Assay/Signature.lean` and `lessSignatureMultiKey_euf_cma_bound` plus
`exists_mkCanonCollision_iff` (multi-target relation ⇔ two public codes are
monomially equivalent) in `LESS/Instance.lean`. `LESS/RREF.lean` proves the
RREF is a canonical form for `GL k` on full-rank matrices (uniqueness and
existence; `rrefCanonicalForm`, defined by choice). This completes 2F.
After 2F (Adam, 2026-12-11) comes verified Gauss–Jordan elimination
(`LESS/Gauss.lean`): `gaussJordan` is computable and proved to compute `rref`
(`FullRank.gaussJordan_eq_rref`), giving the computable
`gaussJordanCanonicalForm`, the first step toward checking the LESS
reference specification.

2H (2026-12-11): the `LESS` library moved to its own downstream
repository, which requires this repository at a
pinned commit; the paths above now refer to that repository. The core keeps
no `LESS` modules, scripts or CI steps.

### 7.4 Milestones

| Step | Content | Estimate |
|------|---------|----------|
| 2A | Port `GroupAction/*` to the VCVio toolchain (done in 0.4), add `SMulCommClass` lemmas | 2 days |
| 2B | `gaSigma` + four properties (done); multi-key (done, on the VCVio fork until the patch merges); random self-reduction (done) | 2–3 weeks |
| 2C | Parallel repetition (done) + fixed-weight challenges (done, two keys and `n + 1` keys); upstream PRs to VCVio (done on the fork, 2026-12-12: products, parallel repetition and special HVZK moved from `TorsorSig` into VCVio, and the generated-key HVZK patch merged into the fork's main; upstream `Verified-zkEVM/VCV-io` PRs are Adam's to open) | 2–3 weeks |
| 2D | Fiat–Shamir corollary (done for `t` rounds) | 1 week |
| 2E | Canonical-form variant (done, one key and `s` keys) | 1–2 weeks |
| 2F | Linear-code instance (done: monomial action, one-key and `s`-key instances, the code-equivalence iffs, RREF canonical form, verified Gauss–Jordan) | 2–4 weeks |
| 2G | Paper + upstreaming (draft in `paper/signatures/`; upstreaming done on the fork, see 2C) | 3 weeks |
| 2H | Extract the `LESS` `lean_lib` to its own repository, which pins a core commit (done; a release tag can replace the commit pin) | 2–3 days |
| 2I | Reference specification. The generic GGM seed tree (`Assay/SeedTree.lean`: `descend`, the cover `IsFull`/`InCover`, and rebuild correctness — recover exactly the revealed leaves) is done in the core, since it mentions no codes. The LESS-specific layers — the concrete truncated linearised layout, SHAKE expansion with salt and node-index domain separation, byte-level encodings, and the KAT cross-check against the round-2 reference — are the downstream LESS instance. (NIST did not advance LESS or MEDS to round 3, May 2026; we target the frozen round-2 submission and its maintained reference code.) | ongoing |

Response compression (sending only the information-set part of a monomial
matrix) is a byte-level encoding question; treat it as a stretch goal.

**Longer-term target (Adam, 2026-12-11).** The most valuable use of this
library is machine-checking the security arguments of the actual LESS and
MEDS submissions: the Σ-protocol, Fiat–Shamir, canonical-form compression,
seed-tree compression of responses, and verified reference specifications.
Phase 2 should therefore keep its interfaces close to those specs: parameterise
the challenge space by fixed weight as in the submissions, keep the
group action abstract so that the monomial action on codes (LESS) and the
matrix-code action (MEDS) both instantiate it, and leave room for a seed-tree
module and a byte-level spec layer after 2G.

---

## 8. Dependencies and versions

| Dependency | Current | Target | Notes |
|------------|---------|--------|-------|
| Lean | `v4.36.0` (was `v4.30.0-rc1`) | `v4.36.0` | Latest stable release and VCVio's `lean-toolchain` on 2026-12-11; `v4.37.0` is still at release candidates |
| Mathlib | `fc4f59e` (tag `v4.36.0`; was `fa6418a8`) | same | VCVio's manifest pin |
| elan | `v4.5.0` (was `v4.2.1`) | latest release | Pinned with SHA-256 in `scripts/setup_lean_env.sh` |
| VCVio | — | `swva-technologies/VCVio@4bb7054da0ebaab1d670978a14c128af418bea57` (fork main, 2026-12-28): upstream `Verified-zkEVM/VCV-io` main plus the generated-key HVZK patch, the Σ-protocol combinators moved from `TorsorSig`, Rijndael with counter mode (added and XORed counters) and the NIST known-answer-test generator in `VCVio/Algorithms/` (used downstream), and multi-round Fiat–Shamir with its signatures (`FiatShamir/RoundByRound.lean`, `FiatShamir/RoundByRound/Signature.lean`), with chained hashing (`FiatShamir/RoundByRound/Chained.lean`, `FiatShamir/RoundByRound/ChainedSignature.lean`), and random-oracle graph games for collisions and late preimages, on one oracle and on a traced family of oracles (`QueryTracking/RandomOracle/GraphGame.lean`, `QueryTracking/RandomOracle/GraphGameTrace.lean`), and the SUF-CMA bound for SLH-DSA-SHA2 with SHA-256 and SHA-512 as random oracles (`HashSig/SLHDSA/Security/Sha2Bound.lean`) | Pin a commit; bump deliberately. The fork pin is temporary: return to upstream once those changes merge there. VCVio pulls `QuantumFoundations` and `PolyFun` |

Policy: stay on the latest stable Lean and Mathlib release that VCVio
supports, never ahead of VCVio's pin; check at least monthly (Adam,
2026-12-11: only up-to-date, stable dependencies).

**Module system.** Every library file uses Lean's module system, like
Mathlib `v4.36.0`: a `module` header, `public import` for the API it builds
on (plain `import` for proof-only tactics such as `Mathlib.Tactic.Ring`),
and `@[expose] public section` so definitions unfold downstream. Converted
in PR #94 (Adam, 2026-12-11: convert before further work).

The reductions library (Phase 1) does not depend on VCVio; keep it
importable without VCVio so the paper artefact stays small.

Project layout after Phase 0 (two libraries in one Lake package):

```
lean_lib Assay  -- one library (per D1); Assay.Reductions builds without VCVio,
                -- Assay.Signatures requires it
```

---

## 9. Verification and CI strategy

### 9.1 Gates (pre-merge)

1. `lake build` for every library, warnings as errors.
2. **Automatic axiom audit** (`scripts/AxiomAudit.lean`, replaces the 5.5k-line
   hand list): a `#eval`/`run_cmd` meta-program that walks every constant whose
   module is under the project roots, runs `Lean.collectAxioms`, and fails
   unless the set is ⊆ `{propext, Classical.choice, Quot.sound}`. `sorryAx`
   shows up here, so this also subsumes the no-`sorry` grep (the grep stays as
   a cheap early failure).
3. **Statement freeze** (`scripts/HeadlineStatements.lean`): for each headline
   theorem, `example : <exact statement> := @thm`. Weakening a headline
   statement breaks this file, and the diff to it is the review surface for any
   change to what is claimed.
4. Naming rule check in CI (the grep from `CLAUDE.md`, run on the PR diff
   against the base branch).
5. `lake-manifest.json` drift check (kept).
6. Hypothesis-consumption gate (kept).
7. Mathlib style linters (`weak.linter.mathlibStandardSet`) for new code, as
   VCVio does.

### 9.2 Tools

- **Dead-declaration report** (`scripts/DeadDecls.lean`): reachability over the
  constant-dependency graph from the declared headline roots; lists
  unreachable declarations by module. Used in Phase 1C and after each phase.
- **Independent kernel re-check** (nightly or release): `lean4checker` on the
  built `.olean`s; optionally export with `lean4export` and check with an
  external kernel (nanoda / lean4lean) for the paper artefact.

### 9.3 Build environment

Cloud agent sessions cannot reach the Mathlib cache host (403 through the
proxy) or `reservoir.lean-lang.org`; Mathlib builds from source there (only
the modules imported by the target). CI on GitHub Actions uses
`lake exe cache get`. CI is the source of truth for merges.

### 9.4 Status vocabulary (new release-messaging policy)

The cipher-era Standalone / Quantitative / Conditional / Scaffolding labels
are retired. New labels for `docs/API_SURFACE.md`:

- **Proved**: no hypotheses beyond the type-class context.
- **Proved under assumption**: carries a named cryptographic hypothesis
  (e.g. hardness of the group-action relation, ROM). Cite the hypothesis.
- **Statement only**: a `def … : Prop` with no inhabitant yet. Never cited as a
  result.

---

## 10. Risks

| # | Risk | Likelihood | Mitigation |
|---|------|-----------|------------|
| R1 | Mathlib bump to v4.36 breaks large parts of the hardness subtree | Medium | Prune first; bump in a dedicated PR; fix in leaf-first order |
| R2 | No clean linear-code encoder with a formalisable reverse direction | Medium | Spike 1D.0 before committing; fallback is the narrowed paper (§ 6.4) |
| R3 | Isotopy route hits basis/indexing friction (`Tensor3` vs `Basis`) | Medium | Spike in 1B; keep statements field-generic and index-generic |
| R4 | VCVio API churn (very active repository) | High | Pin a commit; upstream generic pieces so they are maintained there (parallel repetition and special HVZK moved, 2026-12-12) |
| R5 | Reviewers object that "Karp reduction" without a cost model is overclaiming | Medium | State them as uniform projection reductions (projections 2026-12-14 with the sanity lemma `AdjProjection.not_iff_of_isoInvariant`; uniform layouts by arithmetic terms the same day); say that logspace evaluation of the terms is not formalised and that no Turing-machine cost is |
| R6 | Pruning deletes something later needed | Low | Git history; dead-declaration report is reviewed before deletion |
| R7 | Average-case vs worst-case confusion in Phase 2 messaging | Medium | Status vocabulary § 9.4; README states the assumption explicitly |
| R8 | Agent sessions cannot run full builds | Certain | CI as gate; targeted `lake build <module>` from source in sessions |

---

## 11. Timeline (focused effort, one maintainer plus agent help)

| Window | Work |
|--------|------|
| Weeks 1–2 | Phase 0 (prune, literature, CI); Phase 1A; isotopy spike |
| Weeks 2–3 | Toolchain bump (0.4); Spike 1D.0 |
| Weeks 3–8 | Phase 1B; Phase 1C prune |
| Weeks 6–14 | Phase 1D |
| Weeks 12–16 | Phase 1E paper |
| Weeks 8–24 | Phase 2 (overlaps Phase 1D/1E) |
| After Phase 2 | Phase 3 case study; optional negative-result note |

---

## 12. Phase 3 — isogeny protocols (downstream repository)

Started after milestone 2H, in a new repository that requires a tagged
release of the core. The cryptography is proved against an abstract
commutative action, so it does not wait on formalised isogeny mathematics.

- **3A Abstract commutative action.** A commutative group acting freely and
  transitively (`CommGroupAction`-style), with effective and restricted
  effective variants (Alamati–De Feo–Montgomery–Patranabis, ASIACRYPT 2020).
  Standard assumptions as `Prop` hypotheses: vectorisation, parallelisation
  (computational and decisional), and weak pseudorandomness.
- **3B CSIDH-style key exchange.** Correctness from commutativity; security
  under the decisional parallelisation assumption, as VCVio games.
- **3C CSI-FiSh.** The core Σ-protocol and Fiat–Shamir results instantiated at
  the commutative action with a known class-group structure; multi-key and
  parallel repetition from the core.
- **3D Threshold and ring signatures.** Threshold CSI-FiSh (De Feo–Meyer) and
  group-action ring signatures (Beullens–Katsumata–Pintore), reusing the
  core Σ-protocol layer.
- **3E Class-revealing encryption case study.** The diagonal action on
  `X × X` with secret orbit labels, IND-style security from weak
  pseudorandomness. A library example, not a paper. Reference sketch:
  https://claude.ai/artifact/RqeDHs3s6YP1FvqbhS9PPH
- **Long-term track: concrete isogeny mathematics.** Supersingular curves over
  `𝔽_p`, the class-group action, and a model of evaluation. Separate from the
  protocol work and not on its critical path.
- **Optional negative-result note.** "Hiding the group does not hide the
  orbit": the overlap distinguisher, the affine-hull test, low-degree
  invariants. Short ePrint note based on `docs/CIPHER_RETROSPECTIVE.md`.

---

## 13. Decisions (taken by Adam, 2026-12-11)

| # | Decision | Outcome |
|---|----------|---------|
| D1 | Rename the Lean library / repository | Project renamed **Torsor** (2026-12-11). Lean library, module root and namespace `TorsorLib`, because Mathlib already has `class Torsor`; downstream repositories `assay-*`; the GitHub repository is renamed by its owner. Renamed again on 2026-12-13 to **Assay**, which becomes the multi-family framework: repository `swva-technologies/assay`, one Lean library with module root and namespace `Assay` (the former `TorsorLib` and `TorsorSig`), scheme repositories `assay-<scheme>` |
| D2 | Does the CE half of the paper require linear codes? | Yes. Phase 1D is in scope; if it slips past the deadline, CE leaves the title |
| D3 | Toolchain bump timing | Right after the Phase 0 cleanup PR, in parallel with Phase 1A |
| D4 | Venue | ITP 2027 if Phase 1D lands in time, else CPP 2028 |
| D5 | Cipher history in-tree | Only `docs/HISTORY.md` and `docs/CIPHER_RETROSPECTIVE.md`; git keeps the rest |
| D6 | One repository or several | Core library here; LESS/MEDS checking and isogeny protocols in downstream repositories (§ 0.1). LESS started here as a separate `lean_lib` and was extracted to its own repository at 2H (done) |

---

## 14. PR sequence

1. This plan (docs only).
2. Phase 0.1–0.3: prune + literature rewrite + CI rework.
3. Phase 1A: simple-graph restatement, counterexamples, reverse direction.
4. Phase 0.4: toolchain bump.
5. Phase 1B spike, then 1B proper.
