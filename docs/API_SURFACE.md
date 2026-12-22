# API surface

Headline declarations and their status. A pull request that adds, removes,
or changes the statement of a headline declaration updates this table,
`docs/VERIFICATION_REPORT.md` and `scripts/HeadlineStatements.lean` in the
same diff.

**Status vocabulary.**

- **Proved**: no hypotheses beyond the theorem's explicit arguments and
  type-class context.
- **Proved under assumption**: carries a named hypothesis `Prop` (for
  example a hardness assumption). Every citation
  names the hypothesis.
- **Statement only**: a `def … : Prop` with no inhabitant. Never cited as a
  result.
- **Tested**: executable code checked by `lake exe kat_selftest` or by a
  scheme repository's known-answer tests; not a theorem.
- **Interface**: a structure that scheme repositories fill in.

## Reductions

| Declaration | Module | Status |
|-------------|--------|--------|
| `AdjProjection.not_iff_of_isoInvariant`, `AdjProjection.not_iff_digraphIso_of_isoInvariant` (no projection whose output depends only on the isomorphism class is a reduction, `m ≥ 3`), `AdjProjection.eval_adjBool_eq_of_isoInvariant` | `Hardness/Projection.lean` | Proved |
| `iff_comp_isoClassRep` (the bare iff survives precomposing with a chosen class representative, which is why the statements require projections) | `Hardness/Projection.lean` | Proved |
| `UniformProjection`, `ArithTerm` (layouts as arithmetic terms); `ArithTerm.polyBounded_eval`, `UniformProjection.polyBounded_sideAt` (sides polynomial in `m`); `UniformProjection.eval_toAdjProjection`; `UniformProjection.not_iff_of_isoInvariant` | `Hardness/Uniform.lean` | Proved |
| `StackOp` (a stack machine over `ℕ`: push `m`, a coordinate or a numeral; `+`, `-`, `*`, `/`, `%`, a comparison; read one adjacency bit), `StackOp.run`, `StackOp.states`, `StackOp.length_le_of_mem_states` (no more values held than the program's length), `ArithTerm.compile`, `ArithTerm.run_compile`, `ArithTerm.valueBound`, `ArithTerm.boundedOver_states`, `UniformProjection.entryProgram`, `run_entryProgram` (a fixed program computes every entry), `UniformProjection.exists_states_lt_pow` (every value held is below `2 ^ (a (log₂ m + 1) + b)`), `PolyBounded.exists_lt_two_pow` | `Hardness/UniformCost.lean` | Proved; that the six operations on `O(log m)`-bit numbers, and so the machine, run in logarithmic space on a Turing machine is cited, not proved |
| `arePermEquivalentLinear_padCode_iff`, `areMonomialEquivalentLinear_padCode_iff` (padding with zero coordinates preserves and reflects code equivalence) | `Hardness/CodePadding.lean` | Proved |
| `PetrankRoth.prEncode_forward` | `Hardness/PetrankRoth.lean` | Proved |
| `PetrankRoth.prEncode_card` | `Hardness/PetrankRoth.lean` | Proved |
| `PetrankRoth.colWeight_prEncode_at_vertex` (and `_incid`, `_marker`, `_sentinel`) | `Hardness/PetrankRoth/MarkerForcing.lean` | Proved |
| `PetrankRoth.prEncode_reverse` (simple adjacency: `IsSimpleAdj`) | `Hardness/PetrankRoth/Reverse.lean` | Proved |
| `PetrankRoth.prEncodeGraph_iff` (`SimpleGraph`, `≃g`) | `Hardness/PetrankRoth/Reverse.lean` | Proved |
| `GIReducesToCodewordSetEquiv` (uniform projection reduction) | `Hardness/CodeEquivalence.lean` | Proved by `PetrankRoth.petrankRoth_reducesToCodewordSetEquiv` (via `PetrankRoth.prUniform`) |
| `PetrankRoth.prEncode_not_faithful_on_loops` | `Hardness/PetrankRoth/Reverse.lean` | Proved (the encoder has no reverse direction on graphs with loops) |
| `GraphCode.exists_support_eq_of_mem_code` (codewords of weight ≤ 5 have the support of one generator) | `Hardness/GraphCode.lean` | Proved |
| `GraphCode.code_iff` (`SimpleGraph`, `≃g`, any field) | `Hardness/GraphCode.lean` | Proved |
| `GIReducesToLinearCE F` (every field `F`; uniform projection to generator matrices) | `Hardness/LinearCode.lean` | Proved by `GraphCode.graphCode_reducesToLinearCE` (via `GraphCode.gcUniform`) |
| `GraphCode.code_iff_monomial` (`SimpleGraph`, `≃g`, any field) | `Hardness/GraphCode.lean` | Proved |
| `GIReducesToMonomialCE F` (every field `F`; the LESS problem; uniform projection) | `Hardness/LinearCode.lean` | Proved by `GraphCode.graphCode_reducesToMonomialCE` |
| `GrochowQiao.grochowQiaoEncode_forward` (digraph isomorphism ⇒ `GL³` isomorphism) | `Hardness/GrochowQiao.lean` | Proved |
| `GrochowQiao.grochowQiaoEncode_nonzero_of_pos_dim` | `Hardness/GrochowQiao/StructureTensor.lean` | Proved |
| `nonempty_algEquiv_of_isotopy` (Albert) | `Hardness/Isotopy.lean` | Proved |
| `exists_isotopy_of_areTensorIsomorphic`, `nonempty_algEquiv_of_areTensorIsomorphic` | `Hardness/TensorIsotopy.lean` | Proved |
| `SquareZeroSplitting.exists_equiv_linked_iff` (algebra isomorphisms of radical-square-zero algebras preserve the quiver) | `Hardness/SquareZeroSplitting.lean` | Proved |
| `GrochowQiao.structureTensor_encoderBasis` (the encoder is the structure tensor of `ℚ[Q]/J² × ℚ^p`) | `Hardness/GrochowQiao/EncoderAlgebra.lean` | Proved |
| `GrochowQiao.grochowQiaoEncode_reverse` | `Hardness/GrochowQiao/EncoderAlgebra.lean` | Proved |
| `GrochowQiao.grochowQiaoEncode_iff_areTensorIsomorphic` | `Hardness/GrochowQiao.lean` | Proved |
| `GrochowQiao.gqUniform_entry`, `GrochowQiao.gqUniform_tensor` (the uniform projection `gqUniform` computes the encoding; each coefficient reads at most one adjacency bit) | `Hardness/GrochowQiao.lean` | Proved |
| `DigraphIsoReducesToTI` (over `ℚ`, digraphs with self-loops allowed; uniform projection) | `Hardness/TensorAction.lean` | Proved by `GrochowQiao.grochowQiao_reducesToTI` |
| `GrochowQiao.grochowQiaoEncode_simpleGraph_iff` (`SimpleGraph`, `≃g`) | `Hardness/GrochowQiao.lean` | Proved |

## Supporting structure

| Declaration | Module | Status |
|-------------|--------|--------|
| `DigraphIso`, `adjBool`, `digraphIso_adjBool_iff` (simple graphs are isomorphic iff their adjacency matrices are isomorphic digraphs) | `Hardness/GraphIso.lean` | Proved |
| `monoCode`, `support_monoCode`, `AreMonomialEquivalentLinear`, `areMonomialEquivalentLinear_symm`, `areMonomialEquivalentLinear_reindex_iff` | `Hardness/LinearCode.lean` | Proved |
| `permCode`, `ArePermEquivalentLinear`, `arePermEquivalentLinear_{refl,symm,trans}`, `arePermEquivalentLinear_reindex_iff` | `Hardness/LinearCode.lean` | Proved |
| `ArePermEquivalent`, `arePermEquivalent_{refl,symm,trans}` | `Hardness/CodeEquivalence.lean` | Proved |
| `PAut`, `PAutSubgroup`, `paut_equivalence_set_eq_coset` | `Hardness/CodeEquivalence.lean` | Proved |
| `tensorAction`, `AreTensorIsomorphic`, `areTensorIsomorphic_{refl,symm}` | `Hardness/TensorAction.lean` | Proved |
| `slice`, `matrixCode`, `sandwich` (`M ↦ A M Bᵀ`), `AreMatrixCodeEquivalent`, `slice_smul`, `areMatrixCodeEquivalent_of_areTensorIsomorphic`, `areTensorIsomorphic_of_areMatrixCodeEquivalent`, `areMatrixCodeEquivalent_iff_areTensorIsomorphic` (for tensors whose slices are linearly independent, matrix code equivalence of the codes they span is `GL³` tensor isomorphism) | `Hardness/MatrixCode.lean` | Proved |
| `exists_monoCode_eq_of_hammingNorm_eq` (the MacWilliams extension theorem: over a finite field, a linear map on a code that preserves Hamming weight is a monomial map), `areMonomialEquivalentLinear_iff_exists_isometry`, `card_filter_le_ker_eq`, `card_filter_span_eq` | `Hardness/MacWilliams.lean` | Proved |
| `diagCode`, `sandwich_diagonal_monoCode`, `areMatrixCodeEquivalent_diagCode_of_areMonomialEquivalentLinear` (any field), `areMatrixCodeEquivalent_diagCode_iff` (monomial code equivalence ≤ matrix code equivalence by `C ↦ {diagonal c}`, both directions, finite fields), `graphIso_iff_areMatrixCodeEquivalent_diagCode` (GI ≤ matrix code equivalence over every finite field) | `Hardness/DiagonalCode.lean` | Proved (worst case) |
| `regularSupport`, `IsRegularSupport`, `card_regularSupports` (`m^w` regular supports), `card_perm_regular_mul_choose`, `card_perm_regular_div` (a uniform permutation makes a weight-`w` support regular with probability `m^w / C(w m, w)`) | `Hardness/SyndromeDecoding.lean` | Proved |
| `nonzeroSupport`, `IsRegular`, `hammingNorm_of_isRegular`, `hammingNorm_permCode`, `isRegular_permCode_iff`, `permColumns`, `mulVec_permColumns`, `card_regular_mul_choose` (regular vectors are a fraction `m^w / C(w m, w)` of the weight-`w` vectors) | `Hardness/SyndromeDecoding.lean` | Proved |
| `dualCode`, `hull`, `IsDotIsometry`, `dualCode_map_of_isDotIsometry`, `hull_map_of_isDotIsometry`, `hullProjection` (projection onto `C` along `C^⊥` for a trivial hull), `hullProjection_map` (`P_{f C} = f P_C f⁻¹`), `map_eq_iff_hullProjection`, `arePermEquivalentLinear_iff_of_hull_eq_bot` (permutation equivalence of trivial-hull codes is permutation conjugacy of their hull projection matrices), `isDotIsometry_permEquiv`, `isDotIsometry_monoEquiv` (signed permutations), `hull_spanRows_eq_bot_iff` (trivial hull iff `G Gᵀ` invertible), `card_signScalars_le` | `Hardness/Hull.lean` | Proved (worst case, on the trivial-hull subclass) |
| `CanonicalForm`, `CanonicalForm.ofLexMin` | `GroupAction/Canonical.lean`, `GroupAction/CanonicalLexMin.lean` | Proved |

## Signatures (`Assay.Signatures`, on VCVio)

The LESS instance of these signatures (monomial code equivalence, the RREF
canonical form, Gauss–Jordan elimination) and its headline declarations are
in a downstream scheme repository that is not yet public.

Paths are relative to `Assay/`. The EUF-CMA theorem is an unconditional
bound: forgery probability is bounded by the success probability of an
explicit key-recovery algorithm, with challenge term `2⁻ᵗ` for `t` rounds.
Citing it as *security* of a scheme needs the assumption that key recovery is
hard for the key distribution.

Each `*_euf_cma_bound` sets `ε' = max(0, ε − qS · (qS + qH) · β)` and has the forking factor
`max(0, ε' / (qH + 1) − 1 / |C|)`: subtraction in `ℝ≥0∞` stops at zero, so the bound says
nothing when the forger's advantage `ε` is at most the collision loss, or `ε' / (qH + 1)` at most
the challenge term. Each has a companion `*_unforgeableAdvantage_le` (two-key ones
`*_unforgeableAdvantage_le_twoKey`) with the same content solved for `ε` and no truncation:
`ε ≤ qS · (qS + qH) · β + (qH + 1) / |C| + √((qH + 1) · p)`, `p` the reduction's success
(`le_add_add_rpow_of_forking`).

| Declaration | Module | Status |
|-------------|--------|--------|
| `Assay.gaSigma_perfectlyComplete` | `Sigma/Basic.lean` | Proved |
| `Assay.gaSigma_speciallySound` | `Sigma/Basic.lean` | Proved |
| `Assay.gaSigma_perfectHVZK` (simulator `gaSimTranscript`) | `Sigma/Basic.lean` | Proved |
| `Assay.gaSigma_simCommitPredictability` (`β = k / \|G\|` when every stabiliser has at most `k` elements) | `Sigma/Basic.lean` | Proved |
| Products, transport along equivalences and `t`-fold parallel repetition of Σ-protocols, preserving the four properties (`β ↦ β ^ t`); special HVZK, its preservation, and perfect HVZK for any restricted challenge set (`ChallengeVerifyProtocol.SpecialHVZK.restrictChallenges`) | VCVio `CryptoFoundations/SigmaProtocol/Parallel.lean`, `SpecialHVZK.lean` (moved there from this repository; on the fork) | Proved (in VCVio) |
| `Assay.parallel_perfectlyComplete`, `parallel_perfectHVZK`, `parallel_simCommitPredictability`, `parallel_specialHVZK`, `parallel_specialSimCommitPredictability` (VCVio's results restated for the Σ-protocol `SigmaProtocol.parallel σ t`) | `Sigma/Parallel.lean` | Proved |
| `Assay.gaSigma_specialHVZK`, `gaSpecialSim_specialPredictability` | `Sigma/Basic.lean` | Proved |
| `Assay.FixedWeight.toBits_injective`, `FixedWeight.card` (`t.choose w` challenges) | `Sigma/FixedWeight.lean` | Proved |
| `Assay.gaSignature_perfectlyComplete` (`t` rounds) | `Signature.lean` | Proved |
| `Assay.gaSignature_euf_cma_bound` (`t` rounds, `β = (k / \|G\|) ^ t`, challenge term `2⁻ᵗ`) | `Signature.lean` | Proved (a bound; see above) |
| `Assay.gaSignatureFixedWeight_perfectlyComplete`, `gaSignatureFixedWeight_euf_cma_bound` (weight-`w` challenges, challenge term `1 / C(t, w)`) | `Signature.lean` | Proved (a bound; see above) |
| `Assay.mkSigma_speciallySound` (into the multi-target relation `mkCollision`), `mkSigma_perfectlyComplete`, `mkSigma_specialHVZK` (on honest witnesses `mkHonest`), `mkSpecialSim_specialPredictability` | `Sigma/MultiKey.lean` | Proved |
| `Assay.sigmaRelabel`, `parallel_sigmaRelabel`, `perfectlyCompleteOn_of_sigmaRelabel`, `hvzkOn_of_sigmaRelabel` (relabelling a protocol's relation) | `Sigma/MultiKey.lean` | Proved |
| `Assay.SparseChallenge.toDigits_injective`, `SparseChallenge.card` (`C(t, w) · n ^ w` challenges) | `Sigma/FixedWeight.lean` | Proved |
| `Assay.mkSignature_perfectlyComplete`, `mkSignature_euf_cma_bound` (`s` keys, challenge term `s⁻ᵗ`) | `Signature.lean` | Proved (a bound on the multi-target problem) |
| `Assay.mkSignatureSparse_perfectlyComplete`, `mkSignatureSparse_euf_cma_bound` (LESS shape, challenge term `1 / (C(t, w) · n ^ w)`) | `Signature.lean` | Proved (a bound on the multi-target problem) |
| `Assay.canonSigma_perfectlyComplete`, `canonSigma_speciallySound`, `canonSigma_perfectHVZK`, `canonSigma_simCommitPredictability`, `canonSigma_specialHVZK`, `canonSpecialSim_specialPredictability` (commitments are canonical forms under a second, commuting action `H`; `k` bounds `\|{g \| g • x ∈ H • x}\|`) | `Sigma/Canonical.lean` | Proved |
| `Assay.canonSignature_perfectlyComplete`, `canonSignature_euf_cma_bound` (challenge term `2⁻ᵗ`), `canonSignatureFixedWeight_perfectlyComplete`, `canonSignatureFixedWeight_euf_cma_bound` (challenge term `1 / C(t, w)`); the public key is `(x₀, cf.canon (g • x₀))` | `Signature.lean` | Proved (a bound on finding `g` with `g • x₀ ∈ H • x₁`) |
| `Assay.mkCanonSigma_perfectlyComplete`, `mkCanonSigma_specialHVZK` (on honest witnesses `mkCanonHonest`), `mkCanonSigma_speciallySound` (into `mkCanonCollision`: `i ≠ j` and `g` with `g • x_i ∈ H • x_j`), `mkCanonSpecialSim_specialPredictability`, `mkCanonHonest_of_supportRel` (keys are canonical forms) | `Sigma/CanonicalMultiKey.lean` | Proved |
| `Assay.mkCanonSignature_perfectlyComplete`, `mkCanonSignature_euf_cma_bound` (challenge term `s⁻ᵗ`), `mkCanonSignatureSparse_perfectlyComplete`, `mkCanonSignatureSparse_euf_cma_bound` (the LESS shape: `n + 1` canonical keys, canonical commitments, challenge term `1 / (C(t, w) · n ^ w)`) | `Signature.lean` | Proved (a bound on the multi-target problem modulo `H`) |
| `Assay.mkSelfReduction_bound` (multi-target success ≤ 2 · two-key success of the named reduction `mkSelfReduction`) | `MultiTarget.lean` | Proved |
| `Assay.le_add_add_rpow_of_forking` (`(a − L) · ((a − L) / q − h) ≤ P` in `ℝ≥0∞` implies `a ≤ L + q · h + √(q · P)`); `gaSignature_unforgeableAdvantage_le`, `gaSignatureFixedWeight_unforgeableAdvantage_le`, `mkSignature_unforgeableAdvantage_le`, `mkSignatureSparse_unforgeableAdvantage_le`, `canonSignature_unforgeableAdvantage_le`, `canonSignatureFixedWeight_unforgeableAdvantage_le`, `mkCanonSignature_unforgeableAdvantage_le`, `mkCanonSignatureSparse_unforgeableAdvantage_le` (each `*_euf_cma_bound` solved for the advantage, without truncation) | `Signature.lean` | Proved (bounds, as above) |
| `Assay.mkSignature_euf_cma_twoKey_bound`, `mkSignatureSparse_euf_cma_twoKey_bound` (the multi-key bounds on the two-key problem of `gaGenerable`, factor `2`) | `MultiTarget.lean` | Proved (a bound on the two-key problem, as for `gaSignature`) |
| `Assay.MultiRound.prEvent_nmaExperiment_le` (multi-round Fiat–Shamir signature on a protocol with round-by-round knowledge error `ε`: forgery without signing queries ≤ success of the named key-recovery solver `nmaKeyRecovery` + `(q + rounds) · ⨆ ε`, straight-line, by VCVio's `prEvent_fsExtractionRun_le_of_extensionalConditions`) | `MultiRound.lean` | Proved (a bound on key recovery; no signing queries) |
| `Assay.MultiRound.unforgeableAdvantage_le` (the same signature, signed by a prover `P` on the generated witness, against chosen-message attacks in the random oracle model: advantage ≤ success of the named solver `nmaKeyRecovery r statement (fsNmaForger sim statement adv.main)` + `(qH + rounds) · ⨆ ε` + `qS · ζ + (qS · qH + C(qS, 2) · rounds) · rounds · β`, where `sim` simulates `P`'s transcripts within `ζ` on generated keys, `β` bounds the chance that a round's query of `P`'s transcript is a given point, and `statement pk` is injective; by VCVio's `unforgeableAdvantage_fsSignatureAlg_le`) | `MultiRound.lean` | Proved (a bound on key recovery under the simulation hypotheses) |
| `Assay.MultiRound.voleGames` (the proof of `Assay.Vole.Protocol` as a three-round `KnowledgeExtractionFamily` whose contexts record every message and challenge), `voleError`, `voleGames_extend_injective` (the extended context determines the challenge), `voleGames_extensionalConditions` (round-by-round knowledge with errors `n₀ / |C|` for a hash family `C` that maps a nonzero bit vector to zero for at most `n₀` keys, `|F|^(c-1) / |F|^c`, `(d + ⌊|Π_e X e| / k⌋) / |Π_e X e|` for blocks of at least `k` values), `prEvent_nmaExperiment_vole_le` (its EUF-NMA bound by `prEvent_nmaExperiment_le`) | `MultiRound/Vole.lean` | Proved (in the ideal-VOLE model; a bound on key recovery, no signing queries) |
| `Assay.MultiRound.responseGames` (the proof on a committed response function `R : X → Option (Fin L → F)`, three rounds), `responseError`, `responseGames_extend_injective`, `responseGames_extensionalConditions` (round-by-round knowledge with errors `\|X\|³ n₀ / \|C\|` for a hash family over `F` with `n₀` exceptions, `n_b / \|B\|` for batching vectors `bat : B → Fin c → F` with `BatchesNonzero bat n_b`, `d / \|X\|`; the witness is the line through the openings that pass the hash check), `prEvent_nmaExperiment_response_le` | `MultiRound/ResponseVole.lean` | Proved (the commitment is any partial response function, so binding is the scheme's to prove; a bound on key recovery, no signing queries) |
| `Assay.Vole.responseGraph`, `responseLine`, `ResponseAccepts`, `eq_responseLine` (openings that pass the hash check lie on the line, unless the hash has a bad triple), `card_hashCollinear_responseGraph_le` (at most `\|X\|³ n` bad keys), `card_lineQsPasses_le`, `card_responseAccepts_le` (at most `d` accepting keys when the line's witness, shifted by the prover's correction `δ`, fails the batched constraint), `responseAccepts_honest` (completeness on a VOLE commitment to any values `u`, corrected by `δ = w - u`) | `Vole/ResponseProtocol.lean` | Proved |
| `Assay.uniqueChoice`, `uniqueChoice_eq_some` (the element satisfying a predicate, when exactly one does), `existsUnique_preimage` (a known preimage is unique when the map has no collision among the known inputs) | `Vole/UniqueChoice.lean` | Proved |
| `Assay.MultiRound.prEvent_chainNmaExperiment_le` (the signature with chained hashing, each challenge the oracle's answer at the round, the previous challenge and the round's message: forgery without signing queries ≤ success of the named solver `nmaKeyRecovery r statement (chainAdversary ∘ forger)` + `(q + rounds) · ⨆ ε` + `(q + rounds) · β + (q + rounds)² · 2β`, where `β` bounds the probability of each challenge value and an extended context determines its challenge; by VCVio's `prEvent_fsChainExtractionRun_le`) | `MultiRound.lean` | Proved (a bound on key recovery; no signing queries) |
| `Assay.MultiRound.unforgeableAdvantage_fsChainSignatureAlg_le` (VCVio's `fsChainSignatureAlg`, the signature with chained hashing signing with a prover `P`: an adversary with `qS` signing and `qH` chained hash queries wins with probability ≤ the bound of `unforgeableAdvantage_le` for VCVio's translated adversary `chainCmaAdversary` with `qH + qS · rounds` hash queries, + `Q · δ + Q² · 2δ` for `Q = qH + qS · rounds + rounds`, where `δ` bounds the probability of each challenge value and an extended context determines its challenge; by VCVio's `unforgeableAdvantage_fsChainSignatureAlg_le_chainCmaAdversary`) | `MultiRound.lean` | Proved (a bound on key recovery and the simulator's closeness `ζ`) |
| `RoundByRound.KnowledgeExtractionFamily.pad` (the protocol with each prover message paired with auxiliary data that extending, the doomed sets, the extractor and the verifier ignore, so that hash queries carrying a whole encoding stay distinct), `extensionalConditions_pad` (the same round-by-round errors), `extend_injective_pad` | `MultiRound/Padding.lean` | Proved |
| `Assay.RandomOracle.withExtra` (answer each query `t` after an extra computation `extra t`), `evalDist_run'_simulateQ_withExtra` (in the random-oracle model, extra queries leave the law of the output unchanged), `romImpl_run_bind_simulateQ_run_swap` (a lazy-oracle query commutes with any computation), `isQueryBoundP_simulateQ_withExtra` (at most `k` extra queries per query: `(k + 1) n` queries in all) | `RandomOracle/ExtraQueries.lean` | Proved |
| `Assay.RandomOracle.routeImpl` (a reduction's handler that keeps a mirror of its answers and private data, and answers a fresh query itself or from a target oracle `ht` at a point chosen from its state, through a bijection), `RouteInv`, `evalDist_routeImpl_run` (if each target point decodes to its query, the output and the mirror have the joint law of a traced random-oracle run), `mem_support_routedImpl_run_inr`, `mirror_le_of_mem_support_routedImpl`, `isQueryBoundP_simulateQ_routeImpl_run` (at most one target query per query) | `RandomOracle/Routing.lean` | Proved |
| `Assay.SyncEncoding.strongUnforgeableAdvantage_le_reduce` (a synchronized signature scheme `wire` whose key generation and signing encode those of `alg`, and every signature of which accepted under an encoded public key encodes one that `alg` accepts: under every runtime, the strong unforgeability advantage of an adversary against `wire` is at most that of the named adversary `reduce encodePK encode read adv` against `alg`), `signingQueryBound_reduce` (`reduce` makes the same signing queries) | `SyncEncoding.lean` | Proved |
| `Assay.SyncHierarchy.strongUnforgeableAdvantage_le` (the two-level scheme `scheme outer signOuter inner innerKey`: signing at `(e₁, e₂)` attaches the outer signature at `e₁` of the inner public key derived from the seed of `e₁`; if `outer.sign = pure (some (signOuter …))` and `inner.keygen = innerKey <$> $ᵗ R`, its strong unforgeability advantage is at most that of `outerReduction inner innerKey adv` against `outer` plus `∑ guess`, that of `innerReduction outer signOuter inner innerKey guess adv` against `inner`), `signingQueryBound_outerReduction` (at most `Fintype.card E₁` signing queries), `signingQueryBound_innerReduction` (the adversary's bound), `keygen_scheme_eq_map` (seed-derived keys again, so the bound iterates) | `SyncHierarchy.lean` | Proved |
| `Assay.SeedTree.descend_append`, `seedAt_eq_descend_of_cover`, `exists_inCover_prefix`, `mem_of_inCover_prefix`, `prefixFree_depthLeaves` (GGM seed tree over any prefix-free leaf set, complete or truncated: rebuilding from the published maximal-full-subtree cover recovers the seed of every revealed leaf and of no other leaf) | `SeedTree.lean` | Proved |

No declaration listed here is Statement only.

## Problem library (`Assay.Problems`, on VCVio)

Module paths are relative to `Assay/Problem/`. A problem is a VCVio
`GenerableRelation`; a bound names the solver whose success it bounds. None
of these problems is assumed hard here, and citing a bound as security needs
the assumption that the problem is hard on the stated distribution.

| Declaration | Module | Status |
|-------------|--------|--------|
| `Assay.translateSolver`, `hardRelationExperiment_le_translateSolver` (reduction by instance translation), `prEvent_bind_le`, `prEvent_bind_le_mul` | `Basic.lean` | Proved |
| `Assay.MonomialMap`, `monoRows`, `spanRows_monoRows`, `mceRel`, `exists_mceRel_iff` (a solution exists iff the codes are monomially equivalent), `mceGenerable` (MCE on a key distribution, `M₁` in a code-preserving normal form) | `CodeEquivalence.lean` | Proved; `mceGenerable` is a definition |
| `Assay.sdRel`, `rsdRel`, `sdRel_of_rsdRel`, `sdGenerable`, `rsdGenerable`, `sdReduction`, `prEvent_weightVec_ge`, `sdReduction_bound` (`m^w / C(w m, w) · Pr[adv solves RSD] ≤ Pr[sdReduction adv solves SD]` for a column-permutation-invariant matrix distribution) | `SyndromeDecoding.lean` | Proved |
| `Assay.leftBlock`, `rightBlock`, `assemble`, `blocksEquiv`, `systematicMatrices` (`[I \| R]`, `R` uniform), `systematicReduction`, `sum_systematize`, `prEvent_systematicReduction`, `sdRel_mul_left`, `rsdRel_mul_left`, `rsdGenerable_systematic_bound`, `sdGenerable_systematic_bound` (`p · Pr[adv solves (R)SD on systematic H] ≤ Pr[systematicReduction adv solves it on uniform H]`, `p` the probability that a uniform `c × c` matrix is invertible), `card_isUnit_det` (`∏ (q^c - q^i)` invertible matrices), `permColumns_uniform`, `sdReduction_systematic_bound` (SD on uniform `H` reduces to RSD on systematic `H`, losing `C(w m, w) / m^w` and `1 / p`) | `Problem/Systematic.lean` | Proved |
| `Assay.topRows`, `topSyndrome`, `truncReduction` (the SDitH specification's Theorem 5.1 reduction, which drops `r` of `c + r` parity checks), `plantedExperiment`, `collisionExperiment`, `truncReduction_planted_bound` (exact: `m^w / C(w m, w)` times the probability of returning the planted secret bounds the SD success), `prEvent_rsd_le_planted_add`, `prEvent_collision_le`, `prEvent_mulVec_eq_zero_uniform` (`q^{-c}`), `stackRows`, `topRows_uniform`, `truncReduction_bound` (`m^w / C(w m, w) · (Pr[RSD] - (R - 1) / q^c) ≤ Pr[SD]` for uniform matrices, an additive term in place of the specification's heuristic factor `e^{-1/θ}`) | `Problem/Truncation.lean` | Proved; vacuous when the RSD success is below the collision term |
| `Assay.gaRerandomise`, `prEvent_gaRerandomise`, `canonRerandomise`, `prEvent_canonRerandomise` (for a fixed base point, success on every instance of the orbit equals success on a random one) | `GroupAction.lean` | Proved |
| `Assay.IsCompleteInvariant`, `isCompleteInvariant_canon`, `invariantRel`, `invariantGenerable` (publish `f (g • x₀)`), `invariantGenerable_le_canonGenerable` (for a complete invariant `f` of the `H`-orbits, a solver for the published invariant gives a solver for `canonGenerable` that succeeds as often) | `Leakage.lean` | Proved |
| `Assay.ColumnsSeparated`, `column_monoRows`, `monoRows_injective` (when the columns of `M` are nonzero and pairwise non-proportional, `monoRows g M` determines `g`) | `Leakage.lean` | Proved (information-theoretic: the matrix fixes `g`; no algorithm is stated) |
| `Assay.cipherRel`, `cipherOwfGenerable` (publish `(x, E k x)` for a key from the scheme's key distribution), `hardRelationExperiment_cipherOwfGenerable`, `prEvent_cipherOwfGenerable_pure` (with uniform keys, key recovery is VCVio's one-wayness experiment for `k ↦ E k x`) | `OneWay.lean` | Proved; `cipherOwfGenerable` is a definition |
| `Assay.mkCanonSelfReduction`, `mkCanonSelfReduction_bound` (multi-target modulo `H` ≤ 2 · two-key modulo `H`), `mkCanonSignatureSparse_euf_cma_twoKey_bound` (the LESS shape on the one-key problem of `canonGenerable`) | `GroupAction.lean` | Proved (a bound on the one-key problem modulo `H`) |
| `Assay.mkSignature_unforgeableAdvantage_le_twoKey`, `mkSignatureSparse_unforgeableAdvantage_le_twoKey` (`MultiTarget.lean`), `mkCanonSignatureSparse_unforgeableAdvantage_le_twoKey` (the two-key bounds solved for the advantage, without truncation) | `MultiTarget.lean`, `GroupAction.lean` | Proved (bounds, as above) |

## VOLE in the head (`Assay.Vole`, Mathlib only)

Module paths are relative to `Assay/Vole/`.

| Declaration | Module | Status |
|-------------|--------|--------|
| `Assay.HeapOrder.IsAncestor`, `OnPath`, `IsAncestor.total` (two ancestors of a node are comparable), `IsAncestor.exists_child`, `isAncestor_one`, `sibling_eq`, `sibling_div_two`, `not_isAncestor_both` (a node and its sibling have no common descendant), `OnPath.parent`, `eq_or_eq_sibling_of_div_two`, `not_onPath_leaf` (a leaf outside `H` is off the paths above `H`) (seed-tree nodes in heap order) | `HeapOrder.lean` | Proved |
| `Assay.Vole.voleU`, `voleV`, `voleQ`, `voleQ_eq` (the verifier's row is `v j - [bit j of δ] • u`), `voleQ_congr` (it does not depend on the hidden leaf's string), `voleQ_eq_sum_ne` (characteristic-two form) | `Convert.lean` | Proved |
| `Assay.Vole.tag`, `key`, `globalKey`, `key_eq` (the VOLE correlation `Q i = V i - u i • Δ`), `key_congr` | `Correlation.lean` | Proved |
| `Assay.Vole.hashBits`, `hashTags`, `hashTags_key`, `hashTags_key_eq` (a matrix over the bits preserves the correlation), `card_linearForm_eq_le` (a linear form with a nonzero coefficient takes a given value on at most `|X|^(L-1)` vectors over an injectively embedded `X`), `card_hashBits_eq_le` (a uniformly random `m`-row matrix maps a nonzero vector to a given value with probability at most `|K|^-m`), `identityHash`, `hashBits_identityHash`, `card_identityHash_eq_zero_le` (the same for `[I | M]` and the value zero), `hashTags_blockKey` (repetitions with their own bits and blocks of `Δ`), `card_sum_smul_eq_le` (a nonzero combination of independent blocks takes a value on at most `|X|^(L-1)` points) | `Consistency.lean` | Proved |
| `Assay.Vole.checkValue`, `checkPoly`, `eval_checkPoly`, `natDegree_checkPoly_le`, `coeff_checkPoly` (the verifier's value is a polynomial in `Δ` of degree at most `d` with top coefficient `f (w)`), `check_complete` (QuickSilver completeness), `card_check_le` (soundness: a false constraint of degree at most `d` passes for at most `d` values of `Δ`) | `QuickSilver.lean` | Proved |
| `Assay.Vole.checkPoly_add`, `checkPoly_sum`, `checkPoly_mul` (multiplicative at summed degree bounds), `checkPoly_raise`, `checkPoly_C`, `checkPoly_X`, `checkPoly_C_mul`, `checkPoly_of_isHomogeneous` (the check polynomial of a circuit, operation by operation) | `QuickSilver.lean` | Proved |
| `Assay.Vole.checkValue_eq_eval_checkPoly`, `checkValue_add`, `checkValue_sum`, `checkValue_C_mul`, `checkValue_raise` (raising the bound by `k` multiplies by `Δ^k`), `checkValue_rename` (renamed variables read the keys through the renaming) (the verifier's value, operation by operation) | `QuickSilver.lean` | Proved |
| `Assay.Vole.checkValue_batch` (the value of the batched constraint is the batch of the values) | `Protocol.lean` | Proved |
| `Assay.Vole.blockSum_succ` (a block of `2^(k+1)` leaves is the sum of its halves), `sum_blockSum_odd` (the odd blocks of size `2^j` hold the leaves with bit `j` set), `voleV_xorPerm` (the prover's row on the leaves relabelled by `x ↦ x ⊕ δ`, hidden leaf zero, is the verifier's row), `natBits_xor`, `natBits_injective`, `natBits_apply`, `natBits_ite_xor` (numbers with XOR as bit vectors over `ZMod 2`) (VOLE rows by halving) | `Halving.lean` | Proved |
| `Assay.Vole.card_filter_prod_eq_sum`, `card_filter_prod_le` (if every first challenge leaves at most `k` second challenges, at most `|α| k` pairs), `card_filter_prod_le_right`, `card_filter_prod_le_add` (a bad set of first challenges, else at most `k`: `Pr[bad] + k / |β|`) (counting accepting challenges round by round) | `Rounds.lean` | Proved |
| `Assay.Vole.blockKeys`, `keyBlocks`, `keySum`, `Consistent`, `liftBits`, `hashF` (a linear hash over `F`), `Separates`, `batch`, `Satisfies`, `HashPasses`, `QsPasses` (QuickSilver with `d - 1` linear masks of the keys), `Accepts` (the VOLE-in-the-head proof of polynomial constraints in the ideal-VOLE model), `maskPoly` (the masks as a polynomial in `Δ`), `CatchesNonzero` (a hash family maps each nonzero bit vector to zero for at most `n` keys), `matrixHash` | `Protocol.lean` | Definitions |
| `Assay.Vole.blockKeys_of_consistent` (consistent bits give one VOLE `Q = V + u₀ Δ`), `hashF_blockKeys`, `hashF_liftBits_sub`, `hashF_matrixHash`, `hashF_line`, `eval_maskPoly`, `degree_maskPoly_lt` (the masks stay below degree `d`), `eval_eq_sum_range_of_degree_lt`, `eval_batch`, `totalDegree_batch_le`, `accepts_honest` (completeness), `catchesNonzero_matrixHash` (uniform matrices over the bits: `n = |K|^((L-1)m)`), `catchesNonzero_identityHash` (matrices `[I | M]`, SDitH's shape), `card_not_separates_le` (inconsistent bits survive at most `n` keys of a family with `CatchesNonzero`), `card_sum_smul_eq_mul_le` (a nonzero combination of blocks of different sizes takes a value on at most a `|X e₀|^-1` share of keys), `card_hashPasses_le` (a separating hash lets at most a `1 / k` share of keys through, for blocks of at least `k` values), `card_batch_eq_zero_le` (a violated constraint vanishes after batching for at most a `|F|^-1` share of `γ`), `BatchesNonzero`, `batchesNonzero_id`, `card_batch_key_eq_zero_le` (batching vectors drawn from a family that cancels each nonzero vector for at most `n` keys: a violated constraint vanishes for at most `n` keys; uniform vectors have `n = |F|^(c-1)`), `card_qsPasses_le` (a nonvanishing batched constraint passes masked QuickSilver for at most `d` keys when `x ↦ Δ` is injective) | `Protocol.lean` | Proved |
| `Assay.Vole.hornerValue`, `polyHash` (row `r` under the key `(sd, s₀, p)`: `sd r · P(s₀) + P(pt p r) + x (N + r)`, `P` the polynomial of the first `N` entries, leading first), `hornerPoly` | `PolynomialHash.lean` | Definitions |
| `Assay.Vole.hashF_polyHash`, `catchesNonzero_polyHash` (the family catches nonzero vectors with `(N - 1) \|F\|^m \|P\| + \|F\| \|P\|` exceptions among `\|F\|^(m+1) \|P\|` keys), `hashF_hashF`, `catchesNonzero_mul` (after a lift matrix that keeps nonzero bits nonzero, the same exceptions), `catchesNonzero_comp_equiv` (keys read through a bijection, the same exceptions), `packLift`, `hashF_packLift`, `hashF_packLift_ne_zero` (keeping `N` bits and packing blocks of `k` bits through `K`-independent elements keeps nonzero bits nonzero), `catchesNonzero_polyHash_of_points` (when, for a nonzero polynomial part with a root, at most `B` points make every row vanish, `(N - 1) \|F\|^m B + \|F\| \|P\|` exceptions: with independent points, about a `\|F\|^-m` share), `card_hornerValue_add_eq_zero_le`, `catchesNonzero_polyHash_of_injective` (injective points: `B = (N - 1)^m`), `card_affineHash_collision_le` (at most `\|R\|²` keys of `u · s + x` send two inputs with different `s` to one value), `twoPointBatch`, `batchesNonzero_twoPointBatch` (the batching vector `r₀ s^(c-1-j) + r₁ t^(c-1-j)` of FAEST's ZK hash cancels a nonzero vector for at most `(c - 1) \|F\|² \|T\| + \|F\|² \|T\|` of the `\|F\|³ \|T\|` keys), `batchesNonzero_twoPointBatch_of_injective` (with an injective second-point map, counting both points: at most `\|F\|² \|T\| + c (c - 1) \|F\|²` keys, about `1/\|F\| + c²/(\|F\| \|T\|)`) | `PolynomialHash.lean` | Proved |
| `Assay.Vole.exists_line_of_not_hashCollinear` (for a committed set `S` of openings `(Δ, q)`, at most one per `Δ`, and a hash with no bad triple in `S`, every hashed `(ũ, ṽ)` gives a line `(u, v)` with `q = v + Δ u` for every opening that passes `A q = ṽ + Δ ũ`), `card_hashCollinear_le` (a family that catches nonzero vectors with `n` exceptions has at most `\|S\|³ · n` bad keys), `HashCollinear`, `collinearDefect`, `hashF_sub`, `hashF_smul` | `AffineExtraction.lean` | Proved |

## Binary fields (`Assay.BinaryField`, Mathlib only)

Module paths are relative to `Assay/BinaryField/`. Elements are natural numbers below
`2^bits`; `Basic.lean` imports no Mathlib.

| Declaration | Module | Status |
|-------------|--------|--------|
| `Assay.clmul`, `Assay.BinaryField.reduce`, `mul`, `pow`, `inv`, `ofBytes`, `toBytes` (executable arithmetic and little-endian encoding) | `Basic.lean` | Definitions |
| `Assay.toPoly_clmul` (the carry-less product is the product in `F₂[x]`), `Assay.BinaryField.toPoly_reduce`, `toPoly_mul` (reduction is `%ₘ modulus`), `Assay.adjoinRoot_add_self` (every element of a quotient of `F₂[x]` is its own negative) | `Algebra.lean` | Proved |
| `Assay.BinaryField.elem_xor`, `elem_mul` (XOR and `mul` are addition and multiplication in `AdjoinRoot modulus`), `elem_pow`, `elem_mul_inv` (`pow` is exponentiation; with an irreducible modulus `inv` inverts every nonzero element), `elem_zero`, `elem_one`, `elem_shiftRight_mod_two`, `elem_foldl_xor`, `toPoly_eq_sum_range` (constants, bits, XOR folds as sums, numbers below `2^k` as sums of monomials), `mul_lt`, `mul_eq_mulBits` (products land below `2^bits` and equal the kernel-friendly `mulBits` there), `elem_bijective` (the numbers below `2^bits` are its elements), `nonempty_algEquiv_galoisField` (with an irreducible modulus it is `GaloisField 2 bits`), `irreducible_modulus_of` (Rabin's test from kernel-checked certificates), `irreducible_modulus_of_primes` (only the divisors `n / p`, `p` prime), `squareIter_add`, `squareIter_chain` (the squarings checked through checkpoints, one link at a time) | `Algebra.lean` | Proved |
| `Assay.BinaryField.field8`, `modulus_field8`, `field128`, `field192`, `field256`, `irreducible_field8`, `irreducible_field128`, `irreducible_field192`, `irreducible_field256` (the moduli of AES and of the `F_{2^λ}` of FAEST and SDitH are irreducible), `field384`, `field576`, `field768`, `irreducible_field384`, `irreducible_field576`, `irreducible_field768` (the `F_{2^{3λ}}` of FAEST's leaf commitments, by Rabin's test with the maximal divisors through checkpoints) | `Moduli.lean` | Proved |
| `Assay.uint64_xor_shiftRight`, `uint64_xor_xor_shiftRight` (shifts distribute over XOR of words), `uint64_and_one_beq_one`, `uint64_xor_and_one_beq_one` (the low bit of a word and of a XOR), `toUInt64_xor`, `size_foldl_append`, `getElem!_foldl_append` (arrays appended one after the other), `foldl_push_append`, `getElem!_modify_eq_ite`, `list_sum_map_range`, `id_map_eq_pure`, `forIn_list_rel`, `forIn_range_rel`, `forIn_range_from_rel` (loops in `Id` keep a relation between their states when their bodies do), `foldl_and_iff`, `foldl_xor_init`, `foldl_xor_lt` (folds over lists), `getElem!_map_eq`, `getElem!_extract_eq`, `getElem!_append_eq`, `getElem!_push_lt`, `getElem!_eq_of_ext`, `eq_of_words`, `extract_append_mid` (arrays read by index), `concatBlocks`, `size_concatBlocks`, `getElem!_concatBlocks`, `extract_concatBlocks`, `concatBlocks_extract`, `data_foldl_range_append` (arrays concatenated from equal-length blocks) | `Words.lean` | Proved |
| `Assay.BinaryField.hornerStep`, `hornerFold` (Horner's rule in `n` lanes, on natural numbers), `size_hornerFold`, `hornerFold_spec` (lane `j` holds `Σ_{i ≤ k} x_i s_j^(k-i)`), `hornerFold_lt` (inputs below `2^bits` keep every lane below `2^bits`) | `Horner.lean` | Proved |
| `Assay.testBit_ofLE` (bit `i` of a string's value is bit `i % 8` of byte `i / 8`), `ofLE_lt`, `toLE_spec`, `size_toLE`, `ofLE_toLE`, `toLE_ofLE` (inverse on fixed lengths), `byteStringEquivFin` (strings of length `n` are the numbers below `2^(8n)`), `card_byteString`, `byteStringAppendEquiv` (a string of length `m + n` is a pair), `byteArray_ext_get!`, `byteArray_get!_extract` | `Bytes.lean` | Proved |

## Security levels (`Assay.SecurityLevel`, Mathlib only)

| Declaration | Module | Status |
|-------------|--------|--------|
| `Assay.Category`, `Category.bits` (the five NIST categories and the classical bits of their reference attacks: 128, 128, 192, 192, 256) | `SecurityLevel.lean` | Definitions |
| `Assay.SecurityLevel.Term`, `Term.value`, `Term.Within` (`count · 2^λ ≤ space`, decidable), `Term.value_le` (a term within `λ` bits is at most `2^-λ`), `Term.Within.mono`, `Term.bits`, `Term.within_bits` (a term with a nonzero count reaches `⌊log₂ (space / count)⌋` bits) | `SecurityLevel.lean` | Proved |
| `Assay.SecurityLevel.Bound`, `Bound.value`, `Bound.Meets` (at most `2^s` terms, each within `λ + s` bits, decidable), `Bound.value_le_length_mul`, `Bound.value_le_of_meets` (a bound that meets `λ` is at most `2^-λ`), `Bound.le_of_le_terms` (quantities bounded term by term sum to at most the bound) | `SecurityLevel.lean` | Proved |

## Known-answer-test harness

Module paths are relative to `Assay/Kat/`. The harness imports no Mathlib.

| Declaration | Module | Status |
|-------------|--------|--------|
| `Assay.Kat.Hex.decode`, `encode`, `ofHex`, `toHex`, `nibble_digits`, `decodeAux_flatMap_digits`, `decode_encode` (decoding an encoding returns the bytes) | `Hex.lean` | Proved |
| `Assay.Kat.Bytes.extract_foldl_append_block` (block `i` of a concatenation of `n`-byte blocks is the `i`-th block), `getElem?_flatMap_range` (entry `Σ_{t<i} \|g t\| + j` of the concatenation of `g 0, …, g (n-1)` is entry `j` of `g i`), `length_flatMap_range`, `sum_range_length_mono` | `Bytes.lean` | Proved |
| `Assay.Kat.Rsp.parse`, `Record`, `SignTest`, `SignTest.ofRecord`, `readSignTests`, `render` | `Rsp.lean` | Tested: a rendered file reads back in `lake exe kat_selftest` |
| `Assay.Kat.Harness.draws` (seeds and messages of `PQCgenKAT_sign`), `messageLength`, `nist` | `Harness.lean` | Tested: the seed and message of test 0 of the NIST files in `lake exe kat_selftest` |
| `Assay.Kat.Harness.RandomBytes`, `RandomBytes.ofExpansion`, `RandomBytes.draw_ofExpansion` (draws are consecutive slices of the expansion) | `Harness.lean` | Proved |
| `Assay.Kat.SignatureScheme`, `SignatureLength`, `RejectionCase`, `SignatureScheme.genericRejectionCases` | `Scheme.lean` | Interface |
| `Assay.Kat.Runner.Config`, `Config.fromEnv`, `checkScheme`, `run` | `Runner.lean` | Tested: a toy scheme passes, and each of the injected faults (wrong key, wrong signature, accept-all verifier, wrong declared size, tampered seed) is reported, and `first` skips the checks of earlier tests, in `lake exe kat_selftest` |
| `Assay.Kat.Differential.Reference`, `Reference.ofProcess` (the driver `differential/nist_sign_driver.c`), `Reference.ofScheme`, `Config`, `Config.fromEnv`, `caseGenerator`, `drawTamper`, `compareVerdict`, `checkScheme`, `run` | `Differential.lean` | Tested: a toy model agrees with itself and with its C version through the driver, built with AddressSanitizer and UBSan, and each injected fault (wrong key, wrong signature, a model or a reference that accepts everything, a reference that crashes, an unknown parameter set) is reported, in `lake exe kat_selftest` |
| `Assay.Kat.Acvp.Test` (fields read from a test or its group), `VectorSet.parse`, `VectorSet.load`, `Check`, `Config`, `Config.fromEnv`, `checkVectorSet`, `run` | `Acvp.lean` | Tested: a toy two-group vector set passes, the per-group selection counts are right, and each injected fault (wrong expected value, wrong test count, another header, malformed JSON, unknown parameter set, missing, mistyped or non-hexadecimal field) is reported, in `lake exe kat_selftest` |
