<!--
  Assay - machine-checked cryptographic reference specifications
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/hatter6822/Orbcrypt/blob/main/LICENSE
-->

<p align="center">
  <picture>
    <source media="(prefers-color-scheme: dark)" srcset="assets/Assay_logo_512_dark.png" />
    <img src="assets/Assay_logo_512.png" alt="Assay logo" width="200" />
  </picture>
</p>

<p align="center">
  <a href="https://github.com/swva-technologies/assay/actions/workflows/lean4-build.yml"><img src="https://github.com/swva-technologies/assay/actions/workflows/lean4-build.yml/badge.svg?branch=main" alt="CI" /></a>
  <img src="https://img.shields.io/badge/version-0.17.16-informational" alt="Version 0.17.16" />
  <img src="https://img.shields.io/badge/Lean-v4.36.0-blueviolet" alt="Lean 4" />
  <img src="https://img.shields.io/badge/sorry%20%2F%20axioms-0-brightgreen" alt="Zero sorry, zero axioms" />
  <a href="LICENSE"><img src="https://img.shields.io/badge/license-MIT-blue" alt="License" /></a>
</p>

<p align="center">
  <strong>Machine-checked cryptographic reference specifications in Lean 4.</strong><br />
  The reference as executable Lean, checked byte for byte against the official
  test vectors, with security theorems on the same definitions.
</p>

---

## What is Assay?

Assay is a Lean 4 / Mathlib framework, built on
[VCVio](https://github.com/Verified-zkEVM/VCV-io), for checking cryptographic
schemes as their designers specified them. Each scheme is modelled in its own
`assay-<scheme>` repository that pins a commit of this one; this repository
holds what they share. Scheme repositories are listed here once they are
public.

## Scheme repositories

Each repository's `docs/API_SURFACE.md` gives every theorem's status (Proved, Proved under
assumption, Statement only, Tested); cite results only with it.

| Repository | Scheme | Checked against | Theorems |
|------------|--------|-----------------|----------|
| [assay-faest](https://github.com/swva-technologies/assay-faest) | FAEST, all twelve parameter sets | all 1,200 known-answer tests; differential tests against the reference under the sanitizers (Tested) | honest signatures verify; EUF-CMA of the byte-level signatures, with the hashes as random oracles, reduced to named key-recovery solvers, the PRG's advantages for named reductions and statistical terms (Proved given the CRT tables' gate count, which is Tested; no hardness assumed) |
| [assay-slhdsa](https://github.com/swva-technologies/assay-slhdsa) | SLH-DSA (FIPS 205), all twelve parameter sets, on VCVio's `HashSig.SLHDSA` | all 1,248 NIST ACVP records; differential tests against slhdsa-c under the sanitizers (Tested) | honest signatures verify (Proved); SUF-CMA of the SHAKE sets in pure mode, VCVio's bound restated for the byte functions (Proved under assumption: the random-oracle model and the adversary's query budget) |
| [assay-lms](https://github.com/swva-technologies/assay-lms) | LMS and HSS (RFC 8554, RFC 9858, SP 800-208), every LM-OTS and LMS type | the RFCs' test cases and the NIST ACVP LMS vectors; differential tests against cisco/hash-sigs under the sanitizers (Tested) | honest LM-OTS, LMS and HSS signatures verify; strong unforgeability of the executable LMS and HSS (one to eight levels) functions, bounded by the advantages of named reductions through VCVio's PRF-derived generalized XMSS (Proved; no assumption that the advantages are small) |

> The project began as Orbcrypt, a symmetric cipher that turned out to be
> broken ([retrospective](docs/CIPHER_RETROSPECTIVE.md)). Its code is gone;
> the lattice layer below models other designers' encryption schemes in order
> to check them.

## What's inside

| Part | Module | What it provides |
|------|--------|------------------|
| Isomorphism reductions | `Assay.Reductions` | GI ≤ tensor isomorphism (Grochow–Qiao) and GI ≤ permutation and monomial code equivalence (Petrank–Roth style), both directions, as uniform projections; builds without VCVio |
| Group-action signatures | `Assay.Signatures` | Σ-protocols on group actions, parallel and multi-key repetition, canonical-form commitments, Fiat–Shamir with EUF-CMA bounds (the LESS shape), the GGM seed tree |
| Multi-round Fiat–Shamir | `Assay.MultiRound`, `Assay.RandomOracle` | EUF-NMA and EUF-CMA of VOLE- and MPC-in-the-head signatures in the random-oracle model, with prefix or chained hashing; game hops for a byte-level scheme's chosen-message game |
| VOLE in the head | `Assay.Vole` | VOLE from seed-tree leaves, the VOLE correlation, consistency hashes, QuickSilver, and a generic VOLEitH proof of polynomial constraints |
| Problem library | `Assay.Problems` | Each scheme's assumption as a search problem on its key distribution (MCE, SD, regular SD, keyed OWF), reductions between them, random self-reducibility; CPA security of noisy-learning (LWE) encryption, also with evaluation keys under circular security |
| Stateful signatures | `Assay.SyncEncoding`, `Assay.SyncHierarchy` | Strong unforgeability through byte encodings and two-level (HSS-shaped) hierarchies |
| Binary fields | `Assay.BinaryField` | Executable `F_2[x] / (modulus)`, proved to be `GaloisField 2 bits`, moduli of AES, FAEST and SDitH proved irreducible |
| Multivariate quadratic systems | `Assay.Multivariate` | Quadratic systems, oil spaces and the oil-and-vinegar trapdoor; UOV's compact public keys vanish on their oil space; MAYO's whipped map and its signing system |
| Lattice-based encryption | `Assay.Lattice` | LWE ciphertexts, their phase and noise, slot encoding and rounding decryption with its noise threshold, modulus and key switching, signed gadget decomposition, RLWE ciphertexts with monomial rotation and sample extraction, RGSW and the external product, blind rotation, residue number systems, BGV and BFV decryption: the start of a noise theory for FHE schemes, towards checking OpenFHE ([plan](docs/planning/PLAN_2026-12_LATTICE_FHE.md)) |
| Security levels | `Assay.SecurityLevel` | NIST categories; a kernel-decided check that a bound's terms reach `2^-λ` |
| Test harness | `Assay.Kat` | NIST `.rsp` KATs, ACVP vector sets, and differential tests against a C or C++ reference built under ASan and UBSan, of signature APIs or operation by operation; no Mathlib |
| CI gates and template | `gates/`, `template/` | The reusable workflow every scheme repository runs, and `scripts/new_scheme_repo.sh` to create one |

The design of each part is in [`docs/DEVELOPMENT.md`](docs/DEVELOPMENT.md).

## Status

Zero `sorry`, zero custom axioms: every declaration depends only on `propext`,
`Classical.choice` and `Quot.sound` (`gates/axiom_audit.sh`, run in CI).

| Result | Headline declarations | Status |
|--------|-----------------------|--------|
| GI ≤ codeword-set, linear-code (permutation and monomial, every field) and tensor (over `ℚ`) equivalence, both directions, by uniform projections | `petrankRoth_reducesToCodewordSetEquiv`, `graphCode_reducesToLinearCE`, `graphCode_reducesToMonomialCE`, `grochowQiao_reducesToTI` | Proved (the Turing-machine logspace step is cited) |
| Monomial code equivalence ≤ matrix code equivalence (MacWilliams extension); matrix codes of independent slices ≡ `GL³` tensor isomorphism | `areMatrixCodeEquivalent_diagCode_iff`, `areMatrixCodeEquivalent_iff_areTensorIsomorphic` | Proved (worst case, not evidence of average-case hardness) |
| Group-action Fiat–Shamir signatures: `t` rounds, fixed weight, multi-key, canonical form, the LESS shape | `gaSignature_euf_cma_bound`, `mkSignatureSparse_euf_cma_bound`, `mkCanonSignatureSparse_euf_cma_twoKey_bound` | Proved under assumption: key recovery (or the two-key problem, modulo `H` for canonical forms) is hard for the key distribution |
| Multi-round Fiat–Shamir in the ROM: EUF-NMA and EUF-CMA, prefix and chained hashing | `MultiRound.prEvent_nmaExperiment_le`, `MultiRound.unforgeableAdvantage_fsChainSignatureAlg_le` | Proved under assumption: key recovery is hard, and the signing simulator is `ζ`-close |
| VOLE in the head: correlation, hashes, QuickSilver soundness, generic VOLEitH proof as a round-by-round knowledge family | `Vole.voleQ_eq`, `Vole.card_check_le`, `prEvent_nmaExperiment_vole_le`, `prEvent_nmaExperiment_response_le` | Proved; the protocol bounds hold in the ideal-VOLE model or on a committed response, under the key-recovery assumption |
| Problem library: SD ≤ regular SD (SDitH Thm 5.1, systematic and truncated forms), self-reductions, weak keys, leakage | `sdReduction_bound`, `sdReduction_systematic_bound`, `truncReduction_bound`, `mkCanonSelfReduction_bound` | Proved; no problem is assumed hard |
| Chosen-message game hops in the ROM: fresh salts, signers close in total variation, programming signers via an overlay forger, collisions among answers | `RandomOracle.cmaExperiment_le_freshSaltSigner`, `RandomOracle.cmaExperiment_le_of_signer_close`, `RandomOracle.signerGame_progSigner_le`, `RandomOracle.prEvent_nodeCollision_le` | Proved |
| Salt-retry signing (hash-and-sign with fresh salts until the core accepts): its chosen-message game is the programming simulator's, up to salt collisions, hidden rejected digests and the core's simulation distance | `RandomOracle.cmaExperiment_retrySign_le` | Proved |
| A retrying core whose attempts accept with a fixed law (such as uniform solutions of an affine map) is within the chance that all `K` attempts fail of drawing an accepted attempt directly | `RandomOracle.measureETVDist_retryCore_preimage_le` | Proved |
| Hashes outside the game's cache: uniform tables, derivation games up to an overlap or a repeat, keyed-tree views under shifts | `RandomOracle.signerGame_table_evalDistEq`, `RandomOracle.prEvent_realImpl_le_or_overlap`, `RandomOracle.prEvent_worldRun_repeat_le`, `RandomOracle.KeyedTree.hybridView_mapAt_evalDistEq` | Proved |
| Handlers whose queries commute in pairs (such as a random oracle with resampled points): computations asking unrelated queries commute in distribution, and cache writes move across them | `RandomOracle.CommutesOn.simulateQ_run_bind_simulateQ_run_swap`, `RandomOracle.commutesOn_resampleOracle`, `RandomOracle.carriesOn_resampleOracle_cacheQuery` | Proved |
| The ideal cipher with private queries on a table of their own, up to a key queried on both sides; forward queries against a random function, up to `q² / \|B\|`, also beside other oracles | `IdealCipher.prEvent_sharedImpl_le_splitImpl`, `IdealCipher.prEvent_fwdImpl_le`, `IdealCipher.prEvent_beside_fwdOnlyImpl_le` | Proved |
| Stateful signatures on encodings and in two-level hierarchies | `SyncEncoding.strongUnforgeableAdvantage_le_reduce`, `SyncHierarchy.strongUnforgeableAdvantage_le` | Proved |
| LWE decryption: the phase is linear in the ciphertext; a phase `m ⌊q/p⌋ + e` decrypts to `m` within the noise threshold, truncated pitch included | `Lattice.LweCiphertext.phaseOf_add`, `Lattice.decode_encode_add`, `Lattice.LweCiphertext.decrypt_encrypt` | Proved |
| LWE switching: modulus switching moves the phase by at most half a step per rounded coordinate; key switching with base-`B` digits keeps the phase up to the selected key errors | `Lattice.LweCiphertext.phaseOf_of_isRounding`, `Lattice.LweCiphertext.phaseOf_keySwitch` | Proved |
| Gadget decomposition: signed digits recompose exactly; without the lowest digit the error is that digit, at most `g/2` | `Lattice.sum_signedDigit`, `Lattice.gadget_approx`, `Lattice.signedDigit_bounds` | Proved |
| RLWE in `R[X]/(X^n + 1)`: rotation by `X^m` multiplies the phase by `X^m`; coefficient `k` of the phase is the LWE phase of the extracted sample | `Lattice.RlweCiphertext.phaseOf_rotate`, `Lattice.RlweCiphertext.phaseOf_sampleExtract`, `Lattice.Negacyclic.coeffs_mul` | Proved |
| RGSW: the external product's phase is `m` times the input's phase plus the digits times the row errors, minus `m` times the decomposition error; CMUX selects by its bit | `Lattice.RgswCiphertext.phaseOf_extProd`, `Lattice.RgswCiphertext.phaseOf_cmux` | Proved |
| Blind rotation: ternary CMUX steps rotate the accumulator's phase by `X^(∑ x_k s_k)`, plus the rotated step noise; the sample extracted from it decrypts to the test polynomial's message under a noise threshold | `Lattice.phaseOf_blindRotate`, `Lattice.RgswCiphertext.phaseOf_ternaryStep`, `Lattice.decode_sampleExtract_blindRotate` | Proved |
| The maps `X ↦ X^g` (`g` odd) of `R[X]/(X^n + 1)`, automorphisms for `g` coprime to `n`: they move a ciphertext's phase to the secret `aut g s`, and for `g` coprime to `n` keep coefficient bounds; key switching back to `s` gives the automorphism of the phase plus the noise `∑ d e - aut g s · δ`, bounded from the digits, key errors and secret (for `g` coprime to `n`) | `Lattice.RlweCiphertext.phaseOf_aut`, `Lattice.RlweCiphertext.phaseOf_autSwitch`, `Lattice.RlweCiphertext.coeffBound_autSwitchNoise` | Proved |
| Residue number systems: reconstruction from the residues recovers `x mod Q`; fast basis extension gives the residues of `[x]_Q + u Q` with overshoot `u < k`; rescaling by the last modulus gives the residues of `⌊x / q_k⌋`, and BGV's modulus reduction those of the exact quotient `(x + t δ) / q_k`, which is `q_k⁻¹ x` modulo `t` | `Lattice.Rns.reconstruct_residues`, `Lattice.Rns.fastBConv_residues`, `Lattice.Rns.rescale_residues`, `Lattice.Rns.modReduce_residues`, `Lattice.Rns.mul_modReduceQuotient_modEq` | Proved |
| BGV: a phase coefficient `m + t e` below `Q/2` decodes to `m mod t`; the tensor product's degree-2 phase is the product of the phases; relinearization keeps it up to the key switch's noise | `Lattice.decode_centred`, `Lattice.RlweCiphertext.phaseDeg2_tensor`, `Lattice.RlweCiphertext.phaseOf_relinearize` | Proved |
| BFV: scale and round recovers `m mod t` from `⌊Q m / t⌋ + e` when `2 (t \|e\| + t) ≤ Q`; in RNS it is an integer sum over the residues plus the rounding of a fractional sum (Halevi, Polyakov and Shoup) | `Lattice.Bfv.decode_scaleRound`, `Lattice.Bfv.scaleRound_hps` | Proved |
| BFV multiplication in RNS: exact basis switching recovers a centred integer, and the rounding of `t x / Q` in a second basis is an integer sum plus a rounded fractional sum (Halevi, Polyakov and Shoup) | `Lattice.Rns.switchBasis_residues`, `Lattice.Bfv.scaleRound_hpsBasis` | Proved |
| CKKS: slots are ring homomorphisms to `ℂ`; rounding the coefficients of `Δ v` moves each slot by at most `n / 2`, a phase error of coefficients at most `B` by at most `n B`; rescaling's rounded division (residue by residue, as CKKS computes it) moves each phase coefficient by at most `(1 + ∑ \|sᵢ\|) / 2` | `Lattice.Negacyclic.norm_evalAt_sub_le`, `Lattice.Negacyclic.norm_evalAt_le_of_coeffs`, `Lattice.Rns.rescaleRound_residues`, `Lattice.RlweCiphertext.coeffs_phaseOf_of_isRounding` | Proved |
| Worst-case noise bounds: centred coefficient bounds add, survive rotations and multiply up to a factor `n`; the external product's, the ternary step's and the blind rotation's noise are bounded by the digits', key errors' and secret's bounds | `Lattice.Negacyclic.CoeffBound.mul`, `Lattice.RgswCiphertext.coeffBound_ternaryNoise`, `Lattice.Negacyclic.coeffBound_blindRotateNoise` | Proved |
| LWE encryption is CPA-secure for multiple encryptions, for any secret and error samplers; it decrypts correctly below the noise threshold | `NoisyEnc.IND_CPA_Advantage_le`, `NoisyEnc.lweScheme_IND_CPA_Advantage_le`, `NoisyEnc.lweScheme_complete` | Proved under assumption: LWE with a sample oracle is hard for the named distinguishers |
| CPA security with a key-dependent hint (an FHE evaluation key): at most the scheme's CPA advantage plus the two swap advantages | `KeyHint.hintedAdvantage_le`, `KeyHint.lweScheme_hintedAdvantage_le` | Proved under assumption: the swap advantages are small (circular security of the hint) and, for LWE, LWE with a sample oracle is hard for the named distinguishers |
| IND-CPA^D (Li and Micciancio): with flooded decryption, the advantage is at most the IND-CPA advantage of a named reduction, plus `2 qD δ` for `qD` decryption queries when shifting the flooding distribution by an allowed noise moves it by at most `δ`, plus the probability that a decrypted ciphertext's noise exceeds the allowed set | `ApproxDec.IND_CPAD_Advantage_le` | Proved under assumption: the scheme is IND-CPA against the named reduction; `δ` and the noise probability are terms of the bound, for the scheme to supply |
| Gaussian flooding: shifting the discrete Gaussian `D_σ^n` by `c` moves it by at most `(∑ⱼ \|cⱼ\|) / (σ - 1/2)` in total variation, so IND-CPA^D holds with `δ = B / (σ - 1/2) + 2 ε` for noise of centred ℓ1 norm at most `B` and a flooding sampler within `ε` of `D_σ^n` | `GaussianShift.statEDist_gaussianVec_map_add_le`, `GaussianShift.IND_CPAD_Advantage_le_of_gaussian` | Proved (the shift bound); IND-CPA^D proved under assumption: the scheme is IND-CPA against the named reduction and the sampler is within `ε` of `D_σ^n` |
| Gaussian flooding in Rényi divergence: a shift by `c` puts `D_σ^n` at order-two divergence exactly `exp (‖c‖² / σ²)` from itself; divergences multiply over adaptive queries, so IND-CPA^D holds with `√(((1 + ε)³ exp (B / σ²))^qD - 1)` for noise of squared centred norm at most `B` and a sampler on `ZMod Q` within relative error `ε` of `D_σ^n` read modulo `Q` | `GaussianRenyi.tsum_gaussianVec_shift_sq_div`, `ApproxDec.IND_CPAD_Advantage_le_of_renyiTwo`, `GaussianRenyi.IND_CPAD_Advantage_le_of_gaussian_renyi` | Proved (the divergence and composition); IND-CPA^D proved under assumption: the scheme is IND-CPA against the named reduction and the sampler is within relative error `ε` of `D_σ^n` read modulo `Q` |
| Karney's discrete Gaussian sampler: Algorithm D in exact arithmetic, with its Bernoulli trials by von Neumann's method on uniform reals, draws exactly from `D_{σ,μ}` for every real `σ > 0` and centre `μ`; independent coordinates within `τ` of it in total variation give vectors within `n τ` of `D_σ^n` | `Karney.karney_eq_discreteGaussianMeasure`, `Karney.karneyUniform_eq_discreteGaussianMeasure`, `Karney.statEDist_iidVec_gaussianVec_le` | Proved (in exact arithmetic; floating-point implementations are not covered) |
| Floods close to the Gaussian in total variation: a flood within `η` of `D_σ^n` read modulo `Q`, such as a sampler cut off at its tails, meets the Rényi bound through a built full-support sampler within any relative error `ε > 0`, at an extra `6 qD (η + ε)` | `ApproxDec.IND_CPAD_Advantage_le_of_renyiTwo_of_close`, `GaussianRenyi.exists_sampler_close`, `GaussianRenyi.IND_CPAD_Advantage_le_of_gaussian_renyi_of_close` | Proved (the total-variation step and the sampler); IND-CPA^D proved under assumption: the scheme is IND-CPA against the named reduction and the flood is within `η` of `D_σ^n` read modulo `Q` in total variation |
| Binary fields, GGM seed tree, security-level check, harness encodings | `nonempty_algEquiv_galoisField`, `SeedTree.seedAt_eq_descend_of_cover`, `Bound.value_le_of_meets`, `Hex.decode_encode` | Proved |

Every headline declaration, its module and its exact status are in
[`docs/API_SURFACE.md`](docs/API_SURFACE.md); the reductions and their limits
in [`docs/REDUCTIONS.md`](docs/REDUCTIONS.md). VCVio is pinned to the
[`swva-technologies/VCVio`](https://github.com/swva-technologies/VCVio) fork
(HVZK on generated keys, Σ-protocol combinators, multi-round Fiat–Shamir)
until those changes merge upstream.

## Quick start

```bash
./scripts/setup_lean_env.sh                    # elan + Lean toolchain, SHA-256 verified
source ~/.elan/env
lake exe cache get                             # Mathlib build cache
lake build                                     # the whole library
lake build Assay.Reductions                    # the reductions, without VCVio
lake build Assay.Kat                           # the harness, without Mathlib
gates/axiom_audit.sh Assay                     # axiom audit
lake env lean scripts/HeadlineStatements.lean  # headline statement freeze
lake exe kat_selftest                          # harness self-test
```

Toolchain: Lean `v4.36.0`, Mathlib `fc4f59e` (tag `v4.36.0`), the pin VCVio
uses. The checks CI runs are in
[`docs/VERIFICATION_REPORT.md`](docs/VERIFICATION_REPORT.md); the rules every
contributor follows are in [`CLAUDE.md`](CLAUDE.md).

## Documentation

| Start here | Then |
|------------|------|
| [`docs/DEVELOPMENT.md`](docs/DEVELOPMENT.md): specification of every part | [`docs/planning/PLAN_2026-12_REDUCTIONS_AND_GA_SIGNATURES.md`](docs/planning/PLAN_2026-12_REDUCTIONS_AND_GA_SIGNATURES.md): plan and milestones |
| [`docs/API_SURFACE.md`](docs/API_SURFACE.md): headline declarations and status | [`docs/REDUCTIONS.md`](docs/REDUCTIONS.md): the reductions as proved, with limits |
| [`docs/VERIFICATION_REPORT.md`](docs/VERIFICATION_REPORT.md): CI checks | [`docs/HISTORY.md`](docs/HISTORY.md): project history and pin moves |
| [`CLAUDE.md`](CLAUDE.md): conventions and policies | [`paper/signatures/`](paper/signatures/): draft paper on the signature library |

## Source layout

```
Assay/
├── GroupAction/, Hardness/                Orbits, canonical forms; GI reductions   (no VCVio)
├── Sigma/, Signature.lean                 Group-action Σ-protocols, Fiat–Shamir
├── MultiTarget.lean                       Multi-target to two-key self-reduction
├── SeedTree.lean                          GGM seed tree
├── MultiRound.lean, MultiRound/           Multi-round Fiat–Shamir, VOLEitH family
├── RandomOracle/                          Extra queries, routing, chosen-message game hops
├── SyncEncoding.lean, SyncHierarchy.lean  Stateful signatures
├── Problem/                               The problem library
├── Vole/                                  VOLE in the head                         (Mathlib only)
├── BinaryField/                           Binary fields                            (Mathlib only)
├── Lattice/                               LWE-based encryption, noise              (Mathlib only)
├── SecurityLevel.lean                     Security-level check                     (Mathlib only)
└── Kat/                                   KAT, ACVP and differential harness       (no Mathlib)
differential/                              NIST signature-API driver (C)
gates/                                     Shared CI gates (assay-gates.yml)
template/                                  Scheme-repository template
paper/signatures/                          Draft paper
scripts/, docs/                            Tooling; specification, status, history
```

The import layering in parentheses is checked by `scripts/check_layering.sh`;
the per-file layout is in [`CLAUDE.md`](CLAUDE.md).

## License

MIT; see [`LICENSE`](LICENSE).
