/-
  Assay - machine-checked cryptographic reference specifications
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/hatter6822/Orbcrypt/blob/main/LICENSE
-/

module

public import Assay.Problem.Basic
public import Assay.Problem.CodeEquivalence
public import Assay.Problem.SyndromeDecoding
public import Assay.Problem.Systematic
public import Assay.Problem.Truncation
public import Assay.Problem.GroupAction
public import Assay.Problem.Leakage
public import Assay.Problem.OneWay
public import Assay.Problem.NoisyEncryption
public import Assay.Problem.KeyHint
public import Assay.Problem.ApproxDecryption
public import Assay.Problem.GaussianShift
public import Assay.Problem.RenyiTwo
public import Assay.Problem.GaussianRenyi
public import Assay.Problem.FloodSwap
public import Assay.Problem.GaussianTail
public import Assay.Problem.Karney
public import Assay.Problem.KarneyTrials
public import Assay.Problem.KarneyVec

/-!
# The problem library

The hardness assumptions of the schemes modelled on Assay, stated as search problems on their
key distributions (VCVio `GenerableRelation`s, solved in `hardRelationExperiment`), with the
reductions proved between them. The deterministic definitions they use (linear codes, monomial
maps, regular supports) are in `Assay.Hardness`, which builds without VCVio.

* `Assay.Problem.Basic` — reduction by instance translation (`translateSolver`).
* `Assay.Problem.CodeEquivalence` — monomial code equivalence on a key distribution
  (`mceGenerable`), the problem of LESS-style signatures.
* `Assay.Problem.SyndromeDecoding` — syndrome decoding and regular syndrome decoding
  (`sdGenerable`, `rsdGenerable`) and the reduction from the first to the second
  (`sdReduction_bound`).
* `Assay.Problem.Truncation` — the reduction of the SDitH specification's Theorem 5.1, from SD
  with `c + r` parity checks to RSD with `c`, with an exact bound against the planted secret
  and an additive bound in place of the specification's heuristic factor `e^{-1/θ}`
  (`truncReduction_bound`).
* `Assay.Problem.GroupAction` — random self-reducibility within an orbit (worst case equals
  average case for a fixed base point), with and without canonical forms, and the multi-target
  to two-key reduction modulo a second action.
* `Assay.Problem.Leakage` — what a public key reveals: publishing a complete orbit invariant is
  no easier than publishing the canonical form, while a point of the orbit can fix the secret.
* `Assay.Problem.OneWay` — key recovery for a keyed one-way function (`cipherOwfGenerable`,
  the shape of FAEST's assumption), and its link to VCVio's one-wayness experiment.
* `Assay.Problem.NoisyEncryption` — noisy-learning (LWE) encryption, as FHEW and TFHE encrypt
  their inputs: CPA security for multiple encryptions from the problem with a sample oracle
  (`IND_CPA_Advantage_le`), and LWE's correctness and CPA bound (`lweScheme_complete`,
  `lweScheme_IND_CPA_Advantage_le`).
* `Assay.Problem.KeyHint` — CPA security with a key-dependent hint (an FHE scheme's evaluation
  keys): CPA security of the scheme plus the swap advantages that circular security bounds
  (`hintedAdvantage_le`, `lweScheme_hintedAdvantage_le`).
* `Assay.Problem.ApproxDecryption` — IND-CPA^D, security when decryption results of approximate
  homomorphic encryption (CKKS) are shared: with flooded decryption, IND-CPA plus a
  total-variation term per decryption query and the probability of noise beyond a bound
  (`IND_CPAD_Advantage_le`).
* `Assay.Problem.GaussianShift` — flooding with a discrete Gaussian: a shift by `c` moves `D_σ^n`
  by at most `(∑ⱼ |cⱼ|) / (σ - 1/2)` in total variation, so a sampler within `ε` of `D_σ^n`, read
  modulo `Q`, meets IND-CPA^D's flooding hypothesis with `δ = B / (σ - 1/2) + 2 ε`
  (`statEDist_gaussianVec_map_add_le`, `IND_CPAD_Advantage_le_of_gaussian`).
* `Assay.Problem.RenyiTwo` — the order-two Rényi divergence between computations: total variation
  at most `√(R - 1) / 2`, data processing, and adaptive composition, `R ≤ K^q` over `q` charged
  queries (`measureETVDist_le_renyiTwo`, `renyiTwo_simulateQ_run_le_pow`); with it IND-CPA^D
  costs `√(K^qD - 1)` for a flood within `K` of its shifts (`IND_CPAD_Advantage_le_of_renyiTwo`).
* `Assay.Problem.GaussianRenyi` — a shift by `c` puts `D_σ^n` at divergence exactly
  `exp (‖c‖² / σ²)` from itself, read modulo `Q` at most that, and a sampler on `ZMod Q` within
  relative error `ε` of `D_σ^n` read modulo `Q` at most `(1 + ε)³` times that, so IND-CPA^D costs
  `√(((1 + ε)³ exp (B / σ²))^qD - 1)` for noise of squared norm at most `B`
  (`tsum_gaussianVec_shift_sq_div`, `IND_CPAD_Advantage_le_of_gaussian_renyi`).
* `Assay.Problem.FloodSwap` — floods within `δ` in total variation move every term of the
  IND-CPA^D bound by a multiple of `qD δ`, so the divergence hypothesis may be met by a nearby
  flood (`IND_CPAD_Advantage_le_of_renyiTwo_of_close`).
* `Assay.Problem.GaussianTail` — samplers within any relative error `ε > 0` of a distribution of
  full support, so IND-CPA^D in divergence holds for any flood within `η` of the folded Gaussian
  in total variation, such as one cut off at its tails, at an extra `6 qD (η + ε)`
  (`exists_sampler_close`, `IND_CPAD_Advantage_le_of_gaussian_renyi_of_close`).
* `Assay.Problem.Karney` — Karney's Algorithm D in exact arithmetic, a loop of rounds in the
  measure monad, draws exactly from the discrete Gaussian `D_{σ,μ}`
  (`karney_eq_discreteGaussianMeasure`).
* `Assay.Problem.KarneyTrials` — its Bernoulli trials by von Neumann's method on uniform reals
  succeed with probability `e^(-f x)` (`runLaw_eq_bernoulli`), so the whole sampler on uniform
  reals is exact (`karneyUniform_eq_discreteGaussianMeasure`).
* `Assay.Problem.KarneyVec` — total variation adds over independent coordinates, so coordinates
  within `τ` of Karney's sampler give vectors within `n τ` of `D_σ^n`
  (`statEDist_iidVec_gaussianVec_le`).

No problem here is assumed hard. A security statement names the solver whose success bounds an
adversary's; reading it as security needs the assumption that the problem is hard *on that
distribution*. The worst-case reductions of `Assay.Reductions` are not evidence for any such
assumption.
-/
