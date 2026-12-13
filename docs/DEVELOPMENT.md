# Development specification

This is the master specification for the repository after the December 2026
change of direction. The schedule, estimates and risks are in
`docs/planning/PLAN_2026-12_REDUCTIONS_AND_GA_SIGNATURES.md`; the status of
each reduction is in `docs/REDUCTIONS.md`; the status of each headline
theorem is in `docs/API_SURFACE.md`. The earlier cipher specification was
removed because the cipher is broken; see `docs/CIPHER_RETROSPECTIVE.md`.

## 1. Scope

1. **Reductions.** Hypothesis-free Lean proofs, in both directions, of
   - GI ≤ TI via the Grochow–Qiao path-algebra encoder (directed graphs with
     loops, over ℚ and ideally any field of characteristic ≠ 2);
   - GI ≤ codeword-set equivalence via the Petrank–Roth style encoder
     (simple graphs);
   - GI ≤ permutation and monomial equivalence of linear codes over any
     field (proved, `GraphCode.graphCode_reducesToLinearCE`,
     `GraphCode.graphCode_reducesToMonomialCE`).
2. **Group-action signatures** on VCVio: an identification protocol for a
   finite group acting on a finite set, its multi-key and parallel versions,
   a canonical-form quotient variant, the Fiat–Shamir signature with an
   EUF-CMA bound in the random-oracle model, and a linear-code-equivalence
   instance in the style of LESS.
3. **Case study (later).** Class-revealing encryption from the diagonal
   action of a commutative group action, under a weak-PRF assumption.

## 2. Mathematical content of the reductions

**Grochow–Qiao.** For `adj : Fin m → Fin m → Bool`, the quiver `Q_adj` has
vertices `Fin m` and an arrow `u → v` for each `adj u v`. Let
`A(adj) = ℚ[Q_adj]/J²` with basis `{e_v} ∪ {arrows}`, and
`B(adj) = A(adj) × ℚ^p` with `p = m² − #arrows`, so `dim B(adj) = m + m²`.
The encoder is the structure tensor of `B(adj)` in a fixed slot order.

- Forward: a vertex permutation induces a slot permutation, hence a
  permutation-matrix triple in `GL³` (proved).
- Reverse (proved, `GrochowQiao.grochowQiaoEncode_reverse`): `(A,B,C)·T₁ = T₂` gives an isotopy `μ₂(x,y) = C μ₁(Aᵀx, Bᵀy)`.
  For unital associative finite-dimensional algebras an isotopy
  `f(x)g(y) = h(xy)` yields the isomorphism `x ↦ f(1)⁻¹ h(x) g(1)⁻¹`. In
  `B(adj)` the nilpotent elements are exactly the arrow span `J`
  (`J² = 0`); an isomorphism maps `J` onto `J`, induces a permutation of
  the primitive idempotents of `B/J ≅ ℚ^{m+p}`, and preserves the dimensions
  of the corners `e J e'`, which are `[adj u v]` on vertex idempotents and
  `0` on padding. This recovers the digraph up to isolated vertices, which
  are matched by `Equiv.extendSubtype`.

**Petrank–Roth style (codeword sets), proved.** For simple graphs, a
permutation mapping `prEncode m G` into `prEncode m G'` maps it onto it and
preserves column weights. A present-edge word has three true coordinates,
so its image is a present-edge word; incidence columns have weight 1 and
endpoint vertex columns weight at least 2, so vertex columns go to vertex
columns along edges. Isolated vertices are matched by
`Equiv.extendSubtype`. See `docs/REDUCTIONS.md` § 2.

**Linear codes** (`Assay/Hardness/LinearCode.lean`,
`Assay/Hardness/GraphCode.lean`, proved). A code is a
`Submodule F (ι → F)`; `ArePermEquivalentLinear C₁ C₂` is
`∃ π, C₁.map (permCode π) = C₂`. The encoder spans one weight-4 vertex row
per vertex and one weight-5 edge row per edge, each with three private
coordinates. Codewords of weight at most 5 are multiples of single rows, so a
coordinate permutation between codes matches vertex rows with vertex rows and
edge rows with edge rows, which yields the graph isomorphism. The argument
uses only that the map moves supports along a permutation, so it also covers
monomial maps: `AreMonomialEquivalentLinear` (the LESS problem) is reduced
from GI by the same encoder. See `docs/REDUCTIONS.md` § 3.

## 3. Group-action signatures

The signature library is the part of `Assay` under `Assay.Signatures`, kept
apart from `Assay.Reductions` so that the reductions build without VCVio.

For `[Group G] [SampleableType G] [MulAction G X] [DecidableEq X]`
(`Assay/Sigma/Basic.lean`, `Assay/Signature.lean`):

- relation `gaRel (x₀, x₁) g := decide (g • x₀ = x₁)`;
- `gaSigma`: commit `h • x₀` for uniform `h`; challenge `c : Bool`; respond
  `h` or `h * g⁻¹`; verify `r • x_c = commit`;
- special soundness: two accepting transcripts with different challenges
  give `r₂⁻¹ * r₁` (or `r₁⁻¹ * r₂`);
- perfect HVZK: `gaSimTranscript` samples `c`, `r` uniform and outputs
  `(r • x_c, c, r)`;
- commitment predictability `β = k / |G|`, where `k` bounds the size of every
  stabiliser (`k = 1` for a free action). VCVio's predictability property
  quantifies over every statement, not only valid ones, so the bound is
  stated for all points rather than for `x₀` alone;
- key generation `gaGenerable base`: `x₀ ← base`, `g ← G`, public key
  `(x₀, g • x₀)`;
- `SigmaProtocol.parallel σ t` (VCVio, `CryptoFoundations/SigmaProtocol/Parallel.lean`,
  moved there from this repository): `t` copies of any Σ-protocol, indexed by
  `Fin t`, built by recursion from the trivial protocol `unit`, side-by-side
  composition `prod` and transport `map` along `Fin.consEquiv`. Completeness,
  special soundness and perfect HVZK are preserved; predictability `β` becomes
  `β ^ t`. VCVio states these for the interaction
  `ChallengeVerifyProtocol.parallel`; `Assay/Sigma/Parallel.lean` restates
  them for `SigmaProtocol.parallel σ t`. Its zero-copy extractor returns a
  default witness, which for group witnesses is `1` (`groupInhabited`);
- `gaSignature base M t`: Fiat–Shamir of `SigmaProtocol.parallel (gaSigma G X) t`;
  `gaSignature_euf_cma_bound` is VCVio's `FiatShamir.euf_cma_bound` with
  `ζ_zk = 0`, `β = (k / |G|) ^ t` and challenge term `2⁻ᵗ`.

- special HVZK (VCVio, `CryptoFoundations/SigmaProtocol/SpecialHVZK.lean`):
  a simulator given the challenge reproduces the honest commitment and
  response. It is preserved by `unit`, `prod`, `map` and `parallel`, holds for
  `gaSigma`, and gives perfect HVZK for VCVio's `restrictChallenges` along any
  map, with any uniform challenge set;
- `gaSignatureFixedWeight base M t w`: the challenge is a weight-`w` subset
  of the `t` rounds (`FixedWeight t w`, `C(t, w)` elements), encoded as bits;
  `gaSignatureFixedWeight_euf_cma_bound` has challenge term `1 / C(t, w)`.

- multi-key (`Assay/Sigma/MultiKey.lean`): `s` public keys
  `x_i = g_i • x₀`, challenge `c ∈ Fin s`, response `h * g_c⁻¹`. Special
  soundness extracts only an element carrying `x_{c₁}` to `x_{c₂}` (the
  multi-target relation `mkCollision`), while completeness and HVZK need the
  whole family (`mkHonest`). VCVio's `FiatShamir.euf_cma_bound` takes one
  relation for both, so the bound uses `euf_cma_bound_of_hvzkOn`, which assumes
  HVZK only on generated keys; that theorem is in a VCVio patch, and Assay
  pins VCVio to a fork with the patch until it is merged upstream. `sigmaRelabel` regards a
  protocol as one for another relation, so the parallel-repetition and
  special-HVZK results apply on `mkHonest`;
- `mkSignature` (`t` rounds, challenge term `s⁻ᵗ`) and `mkSignatureSparse`
  (the LESS shape: `n + 1` keys, challenges in `SparseChallenge t w n`, a
  weight-`w` set of rounds each opened against a nonzero key, challenge term
  `1 / (C(t, w) · n ^ w)`).

- the random self-reduction (`Assay/MultiTarget.lean`):
  `mkSelfReduction adv` embeds a two-key instance `(x₀, x₁)` into `s` keys
  `(g_i * g_0⁻¹) • y_i`, where `y_i` is `x₁` for keys with a random flag set
  and `x₀` otherwise. When `x₁ = gsec • x₀` the keys are distributed as
  `mkKeyGen`'s whatever the flags (the family `g` is shifted by a bijection),
  so a collision between keys `i ≠ j` has flags that differ with probability
  `1/2`, and then yields an element carrying `x₀` to `x₁`; the reduction
  tries every ordered pair. `mkSelfReduction_bound` loses a factor `2`, and
  `mkSignature_euf_cma_twoKey_bound` / `mkSignatureSparse_euf_cma_twoKey_bound`
  restate the multi-key bounds on the two-key problem.

- the canonical-form variant (`Assay/Sigma/Canonical.lean`): a second
  action `H` with `[SMulCommClass G H X]` and `cf : CanonicalForm H X`. The
  commitment is `cf.canon (h • x₀)`, verification compares
  `cf.canon (r • x_c)` with it, and the relation `canonRel` asks for `g` with
  `cf.canon (g • x₀) = cf.canon x₁`. Since the actions commute, `G` permutes
  the `H`-orbits (`canon_smul_eq_canon_smul_iff`), which gives all four
  properties; predictability takes `k` bounding `{g | g • x ∈ H • x}` (for
  LESS, the automorphism group of the code). `canonSignature` and
  `canonSignatureFixedWeight` carry the one-key bounds over.

- the LESS instance lives in the downstream repository `assay-less`
  (github.com/swva-technologies/assay-less): the monomial group acting on
  full-rank generator matrices, the reduced row echelon form as the canonical
  form for change of basis, verified Gauss–Jordan elimination, and the proof
  that key recovery is exactly monomial code equivalence.

- the LESS shape (`Assay/Sigma/CanonicalMultiKey.lean`): `mkCanonSigma`
  combines several keys with canonical commitments. The public keys are
  canonical forms `cf.canon (g_i • x₀)` with `g₀ = 1`; the honest relation
  `mkCanonHonest` asks `g_i • x₀ ∈ H • x_i`, and special soundness extracts
  `mkCanonCollision`: `i ≠ j` and `g` with `g • x_i ∈ H • x_j`.
  `mkCanonSignature` and `mkCanonSignatureSparse` (`n + 1` keys, sparse
  challenges) carry the multi-key bounds over, through
  `FiatShamir.euf_cma_bound_of_hvzkOn` as for `mkSignature`. For codes,
  `assay-less` proves that the multi-target relation is exactly "two of the
  public codes are monomially equivalent".

- the seed tree (`Assay/SeedTree.lean`): the fixed-weight signatures open
  only `w` of their `t` rounds and reveal the commitment seeds of the other
  `t - w`. Those seeds are the leaves of a binary GGM tree, a node's two
  children being a deterministic expansion `expand : S → Bool → S` of the
  node's seed. To reveal a set of leaves the signer publishes one seed per
  maximal subtree all of whose leaves are revealed. `seedAt_eq_descend_of_cover`
  shows re-expanding a published node recovers every leaf below it;
  `exists_inCover_prefix` and `mem_of_inCover_prefix` show the published cover
  reaches the revealed leaves and no others. The leaves are any prefix-free
  set of paths (`PrefixFree`): the paths of one length for a complete tree
  (`depthLeaves`), or of several lengths for the truncated trees LESS uses
  when the number of rounds is not a power of two. The module is generic (no codes,
  no concrete expansion): the concrete truncated layout, SHAKE expansion with
  salt and node-index domain separation, and byte encoding are the downstream
  `assay-less` instance. The reference signer bumps a round's leaf seed and
  retries when a degenerate canonical form arises; that bump is not written
  back to the tree, so this idealised model (and the completeness results)
  assumes the expansion never produces a degenerate commitment, an event the
  reference treats as negligible.

Security of any concrete instance is **Proved under assumption**: the
assumption that the group-action relation is hard on average for the chosen
key distribution. The worst-case reductions of § 2 are not evidence for that
assumption.

## 4. Conventions

`CLAUDE.md` holds the coding conventions (no `sorry`, no axioms, explicit
universes, content-describing names, docstrings) and the release-messaging
policy. CI enforces the axiom audit, the headline statement freeze and the
naming rule.
