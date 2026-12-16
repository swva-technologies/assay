<!--
  Assay - machine-checked cryptographic reference specifications
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/hatter6822/Orbcrypt/blob/main/LICENSE
-->

# Assay

**Machine-checked cryptographic reference specifications in Lean 4.**

Assay is a Lean 4 / Mathlib framework for checking cryptographic schemes as
their designers specified them: the reference written as executable Lean,
checked byte for byte against the official known-answer tests, with security
theorems stated on the same definitions. Each scheme lives in its own
`assay-<scheme>` repository that pins this one; this repository holds what
they share.

> The project began as Orbcrypt, a symmetric cipher (HGOE) that turned out to
> be broken and was removed in December 2026, and was then named Torsor; see
> [`docs/CIPHER_RETROSPECTIVE.md`](docs/CIPHER_RETROSPECTIVE.md). Nothing in
> this repository should be used to encrypt anything.

The library `Assay` has these parts:

1. **Isomorphism reductions** (`Assay.Reductions`). Machine-checked many-one
   reductions from graph isomorphism (GI) to tensor isomorphism (TI, via
   Grochow–Qiao) and to permutation and monomial equivalence of linear codes
   (CE, via Petrank–Roth style incidence codes), in both directions and
   without hypotheses. Each is stated as a uniform projection reduction:
   every output entry is a fixed function of at most one adjacency bit, and
   the output's size, the bit each entry reads and its values are explicit
   arithmetic terms in the number of vertices and the entry's position. This
   rules out encoders chosen on isomorphism classes. A register-machine cost
   model is proved: a fixed program computes each entry with a constant
   number of registers of `O(log m)` bits. That such a machine runs in
   logarithmic space on a Turing machine is the textbook step left informal.
   They build without VCVio.
2. **Group-action signatures** (`Assay.Signatures`). LESS-style
   identification and signature schemes on group actions, on top of
   [VCVio](https://github.com/Verified-zkEVM/VCV-io): Σ-protocol, multi-key
   and parallel repetition, Fiat–Shamir with an EUF-CMA bound in the
   random-oracle model, canonical-form compression, and the GGM seed tree.
3. **The problem library** (`Assay.Problems`). The hardness assumptions of
   the modelled schemes as search problems on their key distributions:
   monomial code equivalence, syndrome decoding and regular syndrome
   decoding, with the reduction from SD to regular SD, reduction by instance
   translation, and random self-reducibility of group-action problems within
   an orbit. No problem is assumed hard; the worst-case reductions of part 1
   are not evidence that any of them is.
4. **The framework**. The known-answer-test harness (`Assay.Kat`): parsing
   of the NIST `.rsp` files, the harness's AES-256 counter-mode generator, a
   `SignatureScheme` interface and a runner that replays key generation,
   signing, verification and rejection cases, and a runner of NIST ACVP
   vector sets (JSON) for standardized algorithms (it imports no Mathlib). A
   differential runner (`Assay.Kat.Differential`) compares a model with its C
   reference on fresh random and modified inputs, through a driver of the
   NIST signature API (`differential/`) built with the sanitizers. The
   shared CI gates (`gates/` and the reusable workflow
   `.github/workflows/assay-gates.yml`), which this repository runs on
   itself. A template for scheme repositories (`template/`;
   `scripts/new_scheme_repo.sh NAME DEST` creates one pinned to this
   commit). The generic VOLE-in-the-head layer (`Assay.Vole`, on Mathlib
   alone): VOLE from the leaves of a seed tree, the VOLE correlation, linear
   hashing of correlated values, and the QuickSilver degree check with its
   completeness and soundness. Binary fields (`Assay.BinaryField`): executable
   arithmetic in `F_2[x] / (modulus)`, proved to be `GaloisField 2 bits` for
   the moduli of AES and of the `F_{2^λ}` that FAEST and SDitH use.

Each scheme is modelled in its own repository, `assay-<scheme>`, which pins
a commit of this one. Scheme repositories are listed here once they are
public.

The plan of the reductions and the signature library, with milestones,
module structure and risks, is
[`docs/planning/PLAN_2026-12_REDUCTIONS_AND_GA_SIGNATURES.md`](docs/planning/PLAN_2026-12_REDUCTIONS_AND_GA_SIGNATURES.md).

---

## Status

Zero `sorry`, zero custom axioms. Every declaration depends only on
`propext`, `Classical.choice` and `Quot.sound` (checked in CI by
`gates/axiom_audit.sh`).

| Result | Lean | Status |
|--------|------|--------|
| GI ≤ codeword-set equivalence for simple graphs, both directions, by a uniform projection | `PetrankRoth.petrankRoth_reducesToCodewordSetEquiv` | Proved |
| Every uniform projection is computed entry by entry by a fixed stack program over `ℕ` (`+ - * / %`, comparison, one adjacency read) that holds a constant number of values, each below `2 ^ (a (log₂ m + 1) + b)` | `UniformProjection.run_entryProgram`, `UniformProjection.exists_states_lt_pow` | Proved (the Turing-machine logspace step for the six operations is cited) |
| The same encoder on directed graphs with loops | `PetrankRoth.prEncode_not_faithful_on_loops` | Proved that no reverse direction holds (loops are forgotten) |
| GI ≤ permutation equivalence of linear codes, over every field, by a uniform projection | `GraphCode.graphCode_reducesToLinearCE` | Proved |
| GI ≤ monomial equivalence of linear codes (the LESS problem), over every field, by a uniform projection | `GraphCode.graphCode_reducesToMonomialCE` | Proved |
| GI ≤ TI, forward direction at the `GL³` level | `GrochowQiao.grochowQiaoEncode_forward` | Proved |
| `GL³`-isomorphic structure tensors ⇒ isomorphic unital algebras (via Albert's isotopy theorem) | `nonempty_algEquiv_of_areTensorIsomorphic` | Proved |
| GI ≤ TI, reverse direction | `GrochowQiao.grochowQiaoEncode_reverse` | Proved |
| GI ≤ TI over `ℚ` (digraphs with self-loops), both directions, by a uniform projection | `GrochowQiao.grochowQiao_reducesToTI` | Proved |
| The reduction statements cannot be met by an encoder chosen on isomorphism classes: no projection whose output depends only on the class is a reduction | `AdjProjection.not_iff_of_isoInvariant`, `UniformProjection.not_iff_of_isoInvariant` | Proved |
| GI ≤ TI over `ℚ` for Mathlib simple graphs | `GrochowQiao.grochowQiaoEncode_simpleGraph_iff` | Proved |
| Group-action Σ-protocol (one-bit challenge): completeness, special soundness, perfect HVZK, commitment predictability `k / \|G\|` | `Assay.gaSigma_perfectlyComplete`, `gaSigma_speciallySound`, `gaSigma_perfectHVZK`, `gaSigma_simCommitPredictability` | Proved |
| Parallel repetition of any VCVio Σ-protocol keeps all four properties; predictability `β` becomes `β ^ t` | VCVio `SigmaProtocol.parallel` (moved upstream from here; on the fork), restated as `Assay.parallel_*` | Proved |
| Group-action Fiat–Shamir signature with `t` rounds: VCVio's EUF-CMA bound in the random-oracle model, challenge term `2⁻ᵗ` | `Assay.gaSignature_euf_cma_bound` | Proved; it bounds forgery by key recovery, so security is under the assumption that key recovery is hard for the key distribution |
| The same with LESS-style fixed-weight challenges (weight-`w` subsets of `t` rounds), challenge term `1 / C(t, w)`; HVZK via special HVZK | `Assay.gaSignatureFixedWeight_euf_cma_bound` | Proved, with the same caveat |
| Multi-key signatures (`s` public keys, challenges `Fin t → Fin s`), challenge term `s⁻ᵗ`; and the LESS shape (`n + 1` keys, `w` rounds each opened against a nonzero key), challenge term `1 / (C(t, w) · nʷ)` | `Assay.mkSignature_euf_cma_bound`, `mkSignatureSparse_euf_cma_bound` | Proved (VCVio is pinned to a fork carrying the generated-key HVZK patch until it is merged upstream); it bounds forgery by the multi-target problem (find an element carrying one public key to another), so security is under the assumption that this is hard |
| Signatures whose commitments and public keys are canonical forms under a second, commuting action `H` (as LESS commits to a code up to a change of basis), `t` rounds and fixed weight | `Assay.canonSignature_euf_cma_bound`, `canonSignatureFixedWeight_euf_cma_bound` | Proved; security is under the assumption that finding `g` with `g • x₀` in the `H`-orbit of `x₁` is hard for the key distribution |
| The LESS shape: `n + 1` public keys given as canonical forms, canonical commitments, `w` rounds each opened against a nonzero key | `Assay.mkCanonSignatureSparse_euf_cma_bound` | Proved; security is under the assumption that the multi-target problem modulo `H` is hard for the key distribution |
| LESS instance: monomial code equivalence, the RREF canonical form, verified Gauss–Jordan elimination, one-key and multi-key LESS bounds | in a downstream scheme repository | Not yet public |
| Random self-reduction: the multi-target problem is at most twice as easy as the two-key problem (given `(x₀, g • x₀)`, find `g'` with `g' • x₀ = g • x₀`), so the multi-key bounds hold on the same problem as the one-key signature | `Assay.mkSelfReduction_bound`, `mkSignature_euf_cma_twoKey_bound`, `mkSignatureSparse_euf_cma_twoKey_bound` | Proved; security is under the assumption that the two-key problem is hard for the key distribution |
| Problem library: monomial code equivalence on a key distribution (`mceGenerable`), syndrome decoding and regular syndrome decoding (`sdGenerable`, `rsdGenerable`), and reduction by instance translation | `Assay.exists_mceRel_iff`, `hardRelationExperiment_le_translateSolver` | Proved; the problems are definitions, and no hardness is assumed |
| SD reduces to regular SD for a column-permutation-invariant matrix distribution, losing `C(w m, w) / m^w` (Theorem 5.1 of the SDitH specification, with as many parity checks on both sides) | `Assay.sdReduction_bound`, `card_regular_mul_choose` | Proved |
| The specification's own Theorem 5.1 reduction, which drops parity checks: proved with an additive collision term `(R - 1) / q^c` in place of its heuristic factor `e^{-1/θ}`, and exactly against the planted secret | `Assay.truncReduction_bound`, `truncReduction_planted_bound` | Proved; vacuous when the RSD success is below the collision term (about `2^{-10}` for SDitH's sets) |
| SD with uniform `H` reduces to regular SD with systematic `H = [I \| H']`, the form schemes publish, losing also `1 / p` for `p` the probability that a uniform square matrix is invertible (about `3.46` over `F₂`) | `Assay.sdReduction_systematic_bound`, `rsdGenerable_systematic_bound`, `card_isUnit_det` | Proved |
| Matrix code equivalence (`M ↦ A M Bᵀ`, the rank-metric problem) of the codes spanned by the slices of 3-tensors is `GL³` tensor isomorphism when the slices are linearly independent | `Assay.areMatrixCodeEquivalent_iff_areTensorIsomorphic` | Proved |
| The MacWilliams extension theorem: over a finite field, a linear map on a code that preserves Hamming weight is a monomial map | `Assay.exists_monoCode_eq_of_hammingNorm_eq` | Proved |
| Monomial (Hamming-metric) code equivalence reduces to matrix code equivalence: two codes are monomially equivalent iff their codes of diagonal matrices are equivalent, over every finite field; with the graph-code encoder, GI ≤ matrix code equivalence | `Assay.areMatrixCodeEquivalent_diagCode_iff`, `graphIso_iff_areMatrixCodeEquivalent_diagCode` | Proved (worst-case reductions; not evidence of average-case hardness) |
| Weak keys for code equivalence: for codes with a trivial hull (checked by `G Gᵀ` invertible), permutation equivalence is permutation conjugacy of the projection onto the code along its dual, an edge-weighted digraph isomorphism problem; equivalence by signed permutations is conjugacy by a signed permutation matrix | `Assay.arePermEquivalentLinear_iff_of_hull_eq_bot`, `map_eq_iff_hullProjection`, `hull_spanRows_eq_bot_iff` | Proved (a worst-case statement about a subclass of instances) |
| What a public key reveals: publishing any complete invariant of the orbits is no easier than publishing the canonical form; publishing a point of the orbit can fix the secret (a monomial map is determined by its image of a matrix with nonzero, pairwise non-proportional columns) | `Assay.invariantGenerable_le_canonGenerable`, `monoRows_injective` | Proved; the second is information-theoretic and states no algorithm |
| Key recovery for a keyed one-way function (`(x, E k x)` published, the shape of FAEST's assumption); with uniform keys it is VCVio's one-wayness experiment | `Assay.cipherOwfGenerable`, `hardRelationExperiment_cipherOwfGenerable` | Proved; the problem is a definition, and no cipher is assumed one-way |
| Random self-reducibility within an orbit: for a fixed base point, a solver succeeds on every instance as often as on a random one, also modulo a second action; the multi-target problem modulo `H` is at most twice as easy as the one-key problem modulo `H`, so the LESS-shaped bound holds on the one-key problem | `Assay.prEvent_gaRerandomise`, `prEvent_canonRerandomise`, `mkCanonSelfReduction_bound`, `mkCanonSignatureSparse_euf_cma_twoKey_bound` | Proved; security is under the assumption that the one-key problem is hard for the key distribution; the worst-case reductions above are not evidence for it |
| Multi-round Fiat–Shamir signatures (VOLE-in-the-head and MPC-in-the-head shape): with no signing queries, forgery by a `q`-query forger is at most key recovery by a named straight-line solver plus `(q + rounds) · ε`, for round-by-round knowledge error `ε`; with `qS` signing queries answered by a simulator within `ζ`, add `qS · ζ + (qS · qH + C(qS, 2) · rounds) · rounds · β`; with chained hashing, add `Q · δ + Q² · 2δ` for collisions of challenges of probability at most `δ`, where `Q` counts the chained queries (`q + rounds` without signing queries, `qH + qS · rounds + rounds` with them), and with signing queries take the preceding bound with `qH + qS · rounds` hash queries in place of `qH` (in both the `(q + rounds) · ε` and the `qS · qH` terms) | `Assay.MultiRound.prEvent_nmaExperiment_le`, `Assay.MultiRound.unforgeableAdvantage_le`, `Assay.MultiRound.prEvent_chainNmaExperiment_le`, `Assay.MultiRound.unforgeableAdvantage_fsChainSignatureAlg_le` | Proved; security is under the assumption that key recovery is hard for the key distribution and on the simulator's closeness `ζ` |
| GGM seed tree compressing the revealed round seeds, over any prefix-free leaf set (complete or truncated trees): rebuilding from the published maximal-full-subtree cover recovers the seed of every revealed leaf and of no other leaf (generic; the concrete layout, SHAKE expansion and byte encoding are the downstream LESS instance) | `Assay.SeedTree.seedAt_eq_descend_of_cover`, `exists_inCover_prefix`, `mem_of_inCover_prefix` | Proved |
| Stateful (synchronized) signatures on byte encodings: if a scheme's key generation and signing encode another's, and each signature it accepts encodes one the other accepts, an adversary against it is turned into one against the other that makes the same signing queries and wins at least as often (strong unforgeability, every runtime) | `Assay.SyncEncoding.strongUnforgeableAdvantage_le_reduce`, `signingQueryBound_reduce` | Proved |
| Two-level stateful signatures, an outer scheme certifying a fresh inner key pair for each of its epochs (the shape of RFC 8554's HSS): with a deterministic outer signer and inner keys derived from uniform seeds, an adversary's strong unforgeability advantage is at most that of a named adversary against the outer scheme, which signs each outer epoch once, plus, for each outer epoch, that of a named adversary against the inner scheme with the adversary's signing queries | `Assay.SyncHierarchy.strongUnforgeableAdvantage_le`, `signingQueryBound_outerReduction`, `signingQueryBound_innerReduction` | Proved |
| Known-answer-test harness: decoding a hexadecimal encoding returns the bytes; draws from a seed-expansion randomness source are consecutive slices of the expansion | `Assay.Kat.Hex.decode_encode`, `Assay.Kat.Harness.RandomBytes.draw_ofExpansion` | Proved |
| VOLE in the head: the verifier's VOLE rows from all leaves but the hidden one satisfy the VOLE correlation `Q = V - u • Δ` and do not depend on the hidden leaf; linear maps preserve the correlation, also for repetitions with their own bits and blocks of `Δ`, and a random matrix (or a random systematic matrix `[I | M]`) maps a nonzero vector to a given value (to zero) with probability at most `|K|^-m`, a polynomial-evaluation hash (FAEST's shape) with probability at most `(N - 1)/|F| + |F|^-m`; on any committed response with at most one opening per `Δ`, the openings that pass the hash check lie on one line `q = v + Δ u` except for an `|S|³ · n / |C|` share of hash keys; QuickSilver is complete, and a false constraint of degree at most `d` passes for at most `d` values of `Δ`; per-round bounds on uniform challenges chain into one count; rows computed by halving, for leaves labelled by their bits, are the VOLE's | `Assay.Vole.voleQ_eq`, `voleQ_congr`, `key_eq`, `hashTags_key`, `hashTags_blockKey`, `card_hashBits_eq_le`, `card_identityHash_eq_zero_le`, `card_sum_smul_eq_le`, `check_complete`, `card_check_le`, `card_filter_prod_le_add`, `voleV_xorPerm`, `catchesNonzero_polyHash`, `exists_line_of_not_hashCollinear`, `card_hashCollinear_le` | Proved |
| A generic VOLE-in-the-head proof of polynomial constraints (`τ` repetitions, consistency hash, batched and masked QuickSilver) in the ideal-VOLE model: complete, and with round-by-round knowledge errors `n₀ / |C|` (any linear hash family that sends a nonzero bit vector to zero for at most `n₀` of its `|C|` keys; `|K|^-m` for uniform matrices), `|F|^-1` and `1 / k + d / |Π_e X e|` (blocks of at least `k` values, possibly of different sizes), so the multi-round Fiat–Shamir bounds apply to any scheme that supplies its constraints | `Assay.Vole.accepts_honest`, `Assay.MultiRound.voleGames_extensionalConditions`, `prEvent_nmaExperiment_vole_le` | Proved in the ideal-VOLE model (commitment binding is not modelled); security is under the assumption that key recovery is hard for the key distribution |
| The same proof on any committed partial response function (the openings a binding commitment allows at each key), with no ideal-VOLE assumption: the hash check puts the passing openings on a line whose slope is the extracted witness, with round-by-round knowledge errors `\|X\|³ n₀ / \|C\|`, `\|F\|^-1` and `d / \|X\|` | `Assay.Vole.eq_responseLine`, `Assay.MultiRound.responseGames_extensionalConditions`, `prEvent_nmaExperiment_response_le` | Proved; binding of a concrete commitment to such a response function is the scheme's to prove; security is under the assumption that key recovery is hard for the key distribution |
| Binary fields: the executable carry-less product and reduction are polynomial arithmetic modulo the field's modulus, `pow` and `inv` are powers and inverses, its numbers are the elements of `GaloisField 2 bits` when the modulus is irreducible, and the moduli of AES (`F_{2^8}`) and of the `F_{2^128}`, `F_{2^192}`, `F_{2^256}` of FAEST and SDitH, and the `F_{2^384}`, `F_{2^576}`, `F_{2^768}` of FAEST's leaf commitments, are irreducible; executable Horner evaluation in several lanes computes the polynomial at each lane's point; on strings of a fixed length the little-endian encodings are inverse bijections with the numbers below `2^(8n)` | `Assay.BinaryField.elem_mul`, `elem_pow`, `elem_mul_inv`, `elem_bijective`, `nonempty_algEquiv_galoisField`, `irreducible_field8`, `irreducible_field128`, `irreducible_field192`, `irreducible_field256`, `irreducible_field768`, `hornerFold_spec`, `Assay.byteStringEquivFin` | Proved |

| Security levels: a bound written as a list of terms `count / space` (a challenge space, a soundness error, or an assumption's advantage times a reduction's loss) meets `λ` bits when, for some slack `s`, it has at most `2^s` terms each with `count · 2^λ⁺ˢ ≤ space`, a check the kernel decides per parameter set; then the bound is at most `2^-λ` | `Assay.SecurityLevel.Bound.value_le_of_meets`, `Term.value_le` | Proved; the check covers only the terms listed, so a scheme lists every term of the bound it cites |

"Proved" means no hypotheses beyond the theorem's arguments. "Statement
only" means a `Prop` with no inhabitant yet; it is never cited as a result.
See [`docs/API_SURFACE.md`](docs/API_SURFACE.md).

---

## Building

```bash
./scripts/setup_lean_env.sh            # elan + Lean toolchain, SHA-256 verified
source ~/.elan/env
lake exe cache get                     # Mathlib build cache
lake build                             # whole library
lake build Assay.Reductions            # the reductions, without VCVio
lake build Assay.Hardness.PetrankRoth  # one module
lake build Assay.Kat                   # the harness alone, without Mathlib
gates/axiom_audit.sh Assay             # axiom audit
lake env lean scripts/HeadlineStatements.lean  # statement freeze
lake exe kat_selftest                  # harness self-test
```

Toolchain: Lean `v4.36.0`, Mathlib `fc4f59e` (tag `v4.36.0`), the pin
VCVio uses.

## Layout

```
Assay/GroupAction/         orbits, stabilisers, canonical forms, invariants
Assay/Hardness/            codeword-set equivalence, GL³ tensor action,
                           Petrank–Roth and Grochow–Qiao encoders and proofs
Assay/Sigma/, Assay/Signature.lean, Assay/MultiTarget.lean, Assay/SeedTree.lean
                           group-action Σ-protocols and Fiat–Shamir signatures (VCVio)
Assay/MultiRound.lean      multi-round Fiat–Shamir signatures, EUF-NMA by straight-line extraction
Assay/MultiRound/Vole.lean the generic VOLE-in-the-head proof as a round-by-round knowledge family
Assay/MultiRound/ResponseVole.lean  the same proof on a committed response function, no ideal VOLE
Assay/SyncEncoding.lean    stateful signatures on encodings: strong unforgeability carries over
Assay/SyncHierarchy.lean   two-level stateful signatures (HSS shape): strong unforgeability by composition
Assay/Vole/                VOLE-in-the-head layer: VOLE correlation, consistency hash, QuickSilver
Assay/BinaryField/         binary fields F_2[x]/(modulus), executable and proved GaloisField 2 bits
Assay/SecurityLevel.lean   NIST categories; the check that a bound's terms reach 2^-λ
Assay/Kat/                 known-answer-test harness: .rsp files, NIST generator, runner, ACVP vector sets,
                           differential tests against a reference implementation
differential/              driver of the NIST signature API for the differential tests; toy scheme in C
gates/                     shared CI gates; .github/workflows/assay-gates.yml runs them
template/                  scheme-repository template (scripts/new_scheme_repo.sh)
paper/signatures/          draft paper on the signature library
scripts/                   environment setup, axiom audit, statement freeze,
                           hypothesis-consumption gate
docs/                      plan, specification, reductions, API surface,
                           verification report, cipher retrospective
```

## License

MIT; see [`LICENSE`](LICENSE).
