# Plan: the lattice layer and fully homomorphic encryption

**Status:** active, adopted 2026-12-23. **Target:** OpenFHE v1.6.2
(github.com/openfheorg/openfhe-development, commit `f87b626`), modelled in a separate scheme
repository that pins this one. This plan covers the generic part, which lives here.

## Summary

FHE correctness is a noise argument, not a known-answer match. The generic part is the noise
theory of LWE, RLWE and RGSW ciphertexts, in `Assay.Lattice` (Mathlib only, like
`Assay.Vole`). Scheme models prove their executable code equal to its definitions and test it
differentially against the library they model.

Decisions, after reading OpenFHE and VCVio:

- **No new ring or NTT layer.** VCVio's `LatticeCrypto` already has the negacyclic ring
  `R[X]/(X^n + 1)` (`NegacyclicQuotient`), NTT certificates, centred norms, the discrete
  Gaussian, and ML-KEM and ML-DSA with ACVP tests. RLWE steps reuse it; facts about the ring
  that are not about encryption go there.
- **Boolean FHE first.** OpenFHE's FHEW/CGGI code works modulo one prime below `2^29`, with
  LWE dimension at most about 1,500 and ring dimension at most 4,096, so its noise analysis is
  exact integer arithmetic and a model runs fast. BGV, BFV and CKKS need the RNS
  (double-CRT) layer first and come after.
- **Differential tests on deterministic operations.** OpenFHE samples through BLAKE2,
  `std::uniform_int_distribution` (implementation-defined) and floating-point Gaussian
  samplers, so sampling is tested in law, not byte for byte. Evaluation (gates, bootstrapping,
  key and modulus switching, decryption) is deterministic once keys and ciphertexts are fixed:
  the driver exports them and the model must reproduce every output. This needs a
  differential runner for deterministic operations in `Assay.Kat`.
- **Correctness in two halves.** Conditional and exact: each operation's output noise as a
  function of its inputs' noise, and noise below the threshold implies correct decryption.
  Probabilistic: the failure probability from tail bounds on the errors, or, if no useful
  bound can be proved at the library's parameters, the library's estimate as a named
  assumption.
- **Security.** IND-CPA of LWE and RLWE encryption reduced to VCVio's decision LWE
  (`NoisyLearning`) by a named reduction; bootstrapping keys under circular security, a named
  `Prop` hypothesis. Parameter security comes from the lattice estimator and is assumed.

## Steps in this repository

Each step is one pull request.

| Step | Content |
|------|---------|
| A1 | `Assay.Lattice.Lwe`: ciphertexts, phase, slot encoding with pitch `⌊q/p⌋`, rounding decryption and its noise threshold, linear operations and the NOT gate. **Done** (PR 185). |
| A2 | `Assay.Lattice.Switching`: modulus switching (rounding error at most `(1 + ‖s‖₁)/2`) and key switching with base-`B` digits (output noise = input noise minus the sum of the selected key errors). **Done** (PR 186). |
| A3 | `Assay.Lattice.Gadget`: signed gadget decomposition by the excess-`H` construction, exact and approximate (lowest digit dropped): the recomposition error is the dropped digit; digit bounds. **Done** (PR 188). |
| A4 | `Assay.Lattice.Rlwe`: RLWE over `AdjoinRoot (X^n + 1)`, definitionally VCVio's `NegacyclicQuotient` (so the layer stays Mathlib only): phase, sample extraction, monomial rotation. **Done** (PR 189). |
| A5 | `Assay.Lattice.Rgsw`: RGSW and the external product (its exact noise, for exact and approximate decomposition); CMUX. **Done** (PR 191). |
| A6 | `Assay.Lattice.BlindRotation`: blind rotation (CGGI with a ternary CMUX) and the bootstrapped LWE output: correctness of a gate given noise bounds. **Done** (PR 192). |
| A6b | `Assay.Lattice.CoeffBound`: centred coefficient bounds in the negacyclic ring (sums, scalars, rotations, products at most `n` times the bounds), and bounds on the external product's, the ternary step's and the blind rotation's noise from bounds on digits, key errors and the secret. **Done** (PR 195). |
| A7 | `Assay.Problem.NoisyEncryption`: noisy-learning encryption for any `NoisyLearning` problem, CPA security for multiple encryptions from the problem with a sample oracle; LWE with any secret and error samplers (ternary, Gaussian), its correctness and CPA bound. Circular security of bootstrapping keys is a hypothesis of the scheme model. **Done** (PR 196). |
| A7b | `Assay.Problem.KeyHint`: CPA security with a key-dependent hint (the evaluation keys): the hinted advantage is at most the scheme's CPA advantage plus two swap advantages, real hint against the hint of an independent key, which circular security bounds; the LWE form. **Done** (PR 197). |
| A7c | `Assay.Lattice.Automorphism`: the automorphisms `X ↦ X^g` of the negacyclic ring (on powers of `X`, coefficients and ciphertexts) and RLWE key switching back to the original secret, with the switched phase and a bound on its noise; the step of the LMKCDEY accumulator. **Done** (PR 198). |
| A8 | `Assay.Kat.Lines`: a differential runner for deterministic operations: a counter stream shared with C and C++ drivers (`differential/stream.h`), the line comparison and the driver run, with an example driver in the self-test. **Done** (PR 200). |
| C1 | `Assay.Lattice.Rns`: CRT reconstruction, fast basis extension and its overshoot `u < k`, rescaling by the last modulus. **Done** (PR 201). |
| C2a | `Assay.Lattice.Bgv` and BGV's modulus reduction in `Assay.Lattice.Rns`: decoding `m + t e`, the tensor product's degree-2 phase, relinearization, the exact quotient `(x + t δ) / q_k`. **Done** (PR 202). |
| C3a | `Assay.Lattice.Bfv`: scale-and-round decryption and its RNS form after Halevi, Polyakov and Shoup (an integer sum plus the rounding of a fractional sum), as OpenFHE's BFV decrypts. **Done** (PR 205). |
| C3b | `Assay.Lattice.Rns` and `Assay.Lattice.Bfv`: exact basis switching (the rounded overshoot) and scale-and-round into a second basis, the two RNS steps of HPS multiplication. **Done** (PR 206). |
| D1a | `Assay.Lattice.Ckks` and rounded rescaling in `Assay.Lattice.Rns`: slots as evaluations at roots of `X^n + 1`, the encoding error and the error a bounded phase error puts in a slot, and rescaling's rounding error per phase coefficient, residue by residue as CKKS computes it. **Done** (PR 207). |
| D1c | `Assay.Problem.ApproxDecryption`: IND-CPA^D (Li and Micciancio) with flooded decryption: IND-CPA of a named reduction, plus a total-variation term per decryption query, plus the probability that a decrypted ciphertext's noise exceeds a bound. **Done** (PR 208). |
| D1d | `Assay.Problem.GaussianShift`: shifting the discrete Gaussian `D_σ^n` by `c` costs at most `(∑ⱼ \|cⱼ\|) / (σ - 1/2)` in total variation, so a sampler within `ε` of `D_σ^n` meets D1c's flooding hypothesis. **Done** (PR 210). |
| D1e | `Assay.Problem.RenyiTwo` and `Assay.Problem.GaussianRenyi`: order-two Rényi divergence between computations, its adaptive composition over query-bounded runs, and the exact divergence `exp (‖c‖² / σ²)` of a shifted discrete Gaussian, so IND-CPA^D costs `√(K^qD - 1)`, with the queries and the noise norm under a square root as in divergence-based flooding analyses. **Done** (PR 215). |
| D1f | `Assay.Problem.FloodSwap` and `Assay.Problem.GaussianTail`: the total-variation step from a flood close to the discrete Gaussian, such as one cut off at its tails, to a full-support sampler within any relative error, so D1e's bound covers samplers as implemented, at `6 qD (η + ε)`. **Done** (PR 220). |
| D1g | `Assay.Problem.Karney`, `Assay.Problem.KarneyTrials` and `Assay.Problem.KarneyVec`: Karney's exact sampler (Algorithm D, the one OpenFHE's `GenerateIntegerKarney` implements) in exact arithmetic, with its Bernoulli trials by von Neumann's method on uniform reals, proved to draw exactly from `D_{σ,μ}`; independent coordinates within `τ` of it give vectors within `n τ` of `D_σ^n`, so the gap to a floating-point implementation is one per-coordinate assumption in the scheme repository. **Done in this PR.** |

The scheme repository then models OpenFHE's FHEW code (parameter sets, LWE operations, the
CGGI, DM and LMKCDEY accumulators, `EvalBinGate`, functional bootstrapping), BGV and BFV, and
CKKS last, which adds approximate error over `ℝ` and IND-CPA^D.

## Risks

- A provable failure-probability bound may be weaker than the library's Gaussian estimate.
- A compiled Lean bootstrap may take seconds per gate, so CI runs a few gates per parameter
  set and the full sweep runs locally.
- Findings about the library (divergences, memory errors) stay out of this public repository
  until they are disclosed.
