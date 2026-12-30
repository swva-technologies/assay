<!--
  Assay - machine-checked cryptographic reference specifications
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/hatter6822/Orbcrypt/blob/main/LICENSE
-->

# CLAUDE.md — Assay project guidance

> This file and `AGENTS.md` must remain byte-identical below this header. When
> updating one, update both in the same commit.

## What this project is

Assay (formerly Torsor, and before that Orbcrypt) is a Lean 4 / Mathlib
framework for machine-checking cryptographic reference specifications: a
scheme's reference written as executable Lean, checked byte for byte against
the official known-answer tests, with security theorems on the same
definitions. The Lean library, module root and namespace are `Assay`.
Mathlib has a `Torsor` class, so never declare anything in a top-level
`Torsor` namespace. Scheme repositories are named `assay-<scheme>` and pin a
commit of this one.

The library has these parts:

1. **Isomorphism reductions** (`Assay.Reductions`: `Assay.GroupAction.*`,
   `Assay.Hardness.*`): hypothesis-free proofs, in both directions, of graph
   isomorphism (GI) ≤ tensor isomorphism (Grochow–Qiao) and GI ≤ permutation
   code equivalence (Petrank–Roth style), each stated as a uniform
   projection reduction (layouts as arithmetic terms), aimed at an ITP/CPP
   paper. They
   build without VCVio.
2. **Group-action signatures** (`Assay.Signatures`: `Assay.Sigma.*`,
   `Assay.Signature`, `Assay.MultiTarget`, `Assay.SeedTree`): LESS-style
   identification and Fiat–Shamir signatures on group actions, on VCVio;
   and `Assay.MultiRound`, multi-round Fiat–Shamir signatures (the
   VOLE-in-the-head shape) bounded through VCVio's round-by-round
   Fiat–Shamir theorem.
3. **The framework**: the known-answer-test harness (`Assay.Kat`: `.rsp`
   parsing, the NIST generator, the `SignatureScheme` interface, the
   runner, and the differential runner against a C reference through the
   driver in `differential/`; it imports no Mathlib) and the shared CI gates (`gates/`, the
   reusable workflow `.github/workflows/assay-gates.yml`), which this
   repository's own CI runs too, and the scheme-repository template
   (`template/`, instantiated by `scripts/new_scheme_repo.sh`).
4. **VOLE in the head** (`Assay.Vole`, Mathlib only): VOLE from seed-tree
   leaves, the VOLE correlation, linear hashing, and the QuickSilver degree
   check (completeness and soundness), shared by the FAEST and SDitH models;
   and the whole proof of polynomial constraints in the ideal-VOLE model
   (`Assay.Vole.Protocol`), with its round-by-round knowledge instance for the
   Fiat–Shamir bounds (`Assay.MultiRound.Vole`, on VCVio).
5. **Binary fields** (`Assay.BinaryField`, Mathlib only; its executable
   arithmetic imports no Mathlib): `F_2[x] / (modulus)` on natural numbers,
   proved to be `GaloisField 2 bits`, with the moduli of AES, FAEST and SDitH
   proved irreducible.
6. **The problem library** (`Assay.Problems`, on VCVio; deterministic parts
   in `Assay.Hardness`): each scheme's hardness assumption as a search problem
   on its key distribution (monomial code equivalence `mceGenerable`, syndrome
   decoding and regular SD), reductions between them (`sdReduction_bound`,
   `hardRelationExperiment_le_translateSolver`), and random
   self-reducibility within an orbit (`prEvent_canonRerandomise`,
   `mkCanonSelfReduction_bound`), and CPA security of noisy-learning (LWE)
   encryption from the problem with a sample oracle (`NoisyEnc.IND_CPA_Advantage_le`,
   `NoisyEnc.lweScheme_IND_CPA_Advantage_le`), also with a key-dependent hint such as
   an evaluation key, under circular security as a named hypothesis
   (`KeyHint.hintedAdvantage_le`), and IND-CPA^D, security when decryption results of
   approximate homomorphic encryption are shared, from IND-CPA with flooded decryption
   (`ApproxDec.IND_CPAD_Advantage_le`), with the flooding term discharged for a sampler
   close to a discrete Gaussian (`GaussianShift.IND_CPAD_Advantage_le_of_gaussian`), and
   in order-two Rényi divergence, where the queries and the noise enter under a square root
   (`ApproxDec.IND_CPAD_Advantage_le_of_renyiTwo`,
   `GaussianRenyi.IND_CPAD_Advantage_le_of_gaussian_renyi`), also for a flood only close to
   the Gaussian in total variation, such as one cut off at its tails
   (`GaussianRenyi.IND_CPAD_Advantage_le_of_gaussian_renyi_of_close`), and Karney's sampler,
   which draws exactly from the discrete Gaussian on uniform reals
   (`Karney.karneyUniform_eq_discreteGaussianMeasure`). No problem is assumed hard.
7. **Security levels** (`Assay.SecurityLevel`, Mathlib only): the NIST
   categories and a bound written as a sum of terms `count / space`, with a
   kernel-decidable check per parameter set that the bound is at most `2^-λ`
   (`Bound.value_le_of_meets`).
8. **Lattice-based encryption** (`Assay.Lattice`, Mathlib only): the noise
   theory that LWE-based FHE schemes share, starting with LWE ciphertexts,
   their phase under a secret, slot encoding with the truncated pitch
   `⌊q/p⌋`, rounding decryption with its noise threshold
   (`decode_encode_add`), and modulus and key switching
   (`phaseOf_of_isRounding`, `phaseOf_keySwitch`), signed gadget decomposition
   (`gadget_approx`), and RLWE ciphertexts in `R[X]/(X^n + 1)` with monomial rotation and
   sample extraction (`phaseOf_sampleExtract`), and RGSW with the external product's exact noise
   and CMUX (`phaseOf_extProd`, `phaseOf_cmux`), and blind rotation with a ternary CMUX and
   gate correctness of the bootstrapped sample (`phaseOf_blindRotate`,
   `decode_sampleExtract_blindRotate`), and centred coefficient bounds that bound that noise
   from the digits, key errors and secret (`CoeffBound.mul`, `coeffBound_ternaryNoise`,
   `coeffBound_blindRotateNoise`), and the ring automorphisms `X ↦ X^g` with key switching
   back to the original secret (`phaseOf_aut`, `phaseOf_autSwitch`,
   `coeffBound_autSwitchNoise`), and residue number systems: CRT reconstruction, fast basis
   extension with its overshoot, exact basis switching and rescaling (`reconstruct_residues`,
   `fastBConv_residues`, `switchBasis_residues`, `rescale_residues`, `modReduce_residues`), and BGV's decoding, tensor product and
   relinearization (`decode_centred`, `phaseDeg2_tensor`, `phaseOf_relinearize`), and BFV's
   scale-and-round decryption and its RNS forms, into `t` and into another basis
   (`decode_scaleRound`, `scaleRound_hps`, `scaleRound_hpsBasis`), and CKKS's slots, encoding
   error and rounded rescaling (`norm_evalAt_sub_le`, `rescaleRound_residues`,
   `coeffs_phaseOf_of_isRounding`). The
   plan, towards checking OpenFHE, is `docs/planning/PLAN_2026-12_LATTICE_FHE.md`.
9. **Multivariate quadratic systems** (`Assay.Multivariate`, Mathlib only):
   quadratic systems, their polar form, oil spaces and the oil-and-vinegar
   trapdoor, and UOV's compact public keys, which vanish on their oil space in
   characteristic two (`publicSystem_vanishesOn`, `eval_signature_eq`), and
   MAYO's whipped map with its linear term, whose signature points solve a linear
   system (`whippedEval_add_linearTerm_signature_eq`), shared by the UOV and MAYO
   models.

**This repository is public.** Never put unpublished findings about a
reference implementation (counterexamples, crashes, vulnerabilities) here;
they stay in the private scheme repository until their disclosure.

Scheme models (LESS, SDitH; FAEST next) live in their own `assay-<scheme>`
repositories, which stay private until published: do not name or link them
in this repository's public documents before then. Nothing here imports a
scheme repository.

The project began as Orbcrypt, a symmetric cipher (HGOE). **The cipher is
broken** and its code was removed in December 2026; see
`docs/CIPHER_RETROSPECTIVE.md`. Do not reintroduce cipher code or describe
the project as an encryption scheme. `Assay.Lattice` models other designers'
encryption schemes in order to check them; it is not the cipher.

**Status.** GI ≤ codeword-set equivalence is proved in both directions for
simple graphs. GI ≤ TI is proved in both directions over `ℚ`
(`GrochowQiao.grochowQiao_reducesToTI`). GI ≤ permutation equivalence of
linear codes, and to their monomial equivalence (the LESS problem), is proved
over every field (`GraphCode.graphCode_reducesToLinearCE`,
`GraphCode.graphCode_reducesToMonomialCE`). The signature part
`Assay.Signatures` (on VCVio) has the group-action Σ-protocol with its four
properties, generic parallel repetition, special HVZK for restricted
challenge sets, and EUF-CMA bounds for the `t`-round and fixed-weight
Fiat–Shamir signatures, with one key or `s` keys (the LESS shape), and a
random self-reduction that puts the `s`-key bounds on the two-key problem, and
the canonical-form variant (commitments modulo a second action, as in LESS),
with one key or `s` keys. The downstream LESS model instantiates these for
linear codes, where key recovery is exactly monomial code equivalence. The
multi-key bounds need a VCVio patch (HVZK on generated keys only) that is
not yet in upstream VCVio; until it is, VCVio is pinned to the
`swva-technologies/VCVio` fork, which carries it. The generic Σ-protocol
combinators (products, parallel repetition, special HVZK) were moved from
this repository into VCVio on that fork. Read the plan before starting work:
`docs/planning/PLAN_2026-12_REDUCTIONS_AND_GA_SIGNATURES.md`.

For state, see:

- `docs/API_SURFACE.md` — headline declarations and their status.
- `docs/REDUCTIONS.md` — the reductions as proved, with known limitations.
- `docs/VERIFICATION_REPORT.md` — the checks CI runs.

## Build and run

```bash
./scripts/setup_lean_env.sh     # elan, Lean toolchain, SHA-256 verified
source ~/.elan/env
lake exe cache get              # Mathlib build cache (blocked in some cloud sessions)
lake build                      # the Assay library
lake build Assay.Reductions     # reductions only, without VCVio
lake build Assay.Hardness.PetrankRoth   # one module
lake build Assay.Kat             # the known-answer-test harness alone, without Mathlib
gates/axiom_audit.sh Assay        # axiom audit
lake env lean scripts/HeadlineStatements.lean
scripts/check_layering.sh         # the import layering below
lake exe kat_selftest             # harness self-test
scripts/new_scheme_repo.sh FAEST ../assay-faest   # a new scheme repository from template/
```

**Toolchain.** Lean `v4.36.0`, Mathlib `fc4f59e` (tag `v4.36.0`), the pin
VCVio uses (see `lean-toolchain`, `lakefile.lean`). VCVio itself is pinned to
the `swva-technologies/VCVio` fork (upstream main plus the generated-key HVZK
patch, the Σ-protocol combinators, Rijndael and the NIST known-answer-test
generator used downstream, multi-round Fiat–Shamir from round-by-round
knowledge, and random-oracle graph games) until those changes merge upstream.

**Cloud agent sessions.** The Mathlib cache host and
`reservoir.lean-lang.org` may be blocked by the session's network policy.
`lake build <Module>` still works by building the Mathlib modules it needs
from source; CI on GitHub Actions is the source of truth for merges.

### Module build verification (mandatory)

Before committing any `.lean` file, build that module:
`lake build <Module.Path>`. `lake build` alone only covers modules reachable
from `Assay.lean`. `Assay.Signatures` and the modules below it import VCVio;
the modules under `Assay/GroupAction/` and `Assay/Hardness/` must never import
VCVio or a signature module, and the modules under `Assay/Kat/` import only
Lean's core, Lean's JSON parser (`Lean.Data.Json`), VCVio's pure algorithms
(`VCVio.Algorithms.*`) and each other
(`scripts/check_layering.sh`); the modules under `Assay/Vole/`,
`Assay/BinaryField/`, `Assay/Lattice/` and `Assay/Multivariate/` import only Mathlib and
each other, and
`Assay/BinaryField/Basic.lean` only Lean's core; `Assay/SecurityLevel.lean`
imports only Mathlib.

## Source layout

```
Assay.lean                          Root import file
Assay/
  Reductions.lean                   Import file of the reductions (no VCVio)
  GroupAction/
    Basic.lean                      Orbits, stabilizers, orbit partition, orbit–stabilizer
    Canonical.lean                  CanonicalForm: definition, uniqueness, idempotence
    CanonicalLexMin.lean            CanonicalForm.ofLexMin constructor
    Invariant.lean                  G-invariant functions, separating invariants
  Hardness/
    GraphIso.lean                   DigraphIso, adjBool, bridge to SimpleGraph isomorphism
    Projection.lean                 Projection reductions (one adjacency bit per output entry), sanity lemmas
    Uniform.lean                    Uniform projections: layouts as arithmetic terms in m and the position
    UniformCost.lean                Stack-machine cost model: fixed program per entry, O(1) registers of O(log m) bits
    CodeEquivalence.lean            Codeword-set permutation equivalence, PAut, GIReducesToCodewordSetEquiv
    LinearCode.lean                 Linear codes, permutation and monomial equivalence, reduction statements
    SyndromeDecoding.lean           Regular supports and vectors, column permutations, the SD/RSD counting
    Hull.lean                       Dual codes, hulls; trivial-hull permutation equivalence is projection-matrix conjugacy
    CodePadding.lean                Padding codes with zero coordinates preserves and reflects equivalence
    GraphCode.lean                  Linear-code encoder of simple graphs, both directions, any field
    TensorAction.lean               Tensor3, GL³ MulAction, AreTensorIsomorphic, DigraphIsoReducesToTI statement
    MatrixCode.lean                 Matrix codes; for bases, their equivalence is GL³ tensor isomorphism
    MacWilliams.lean                MacWilliams extension theorem: linear Hamming isometries of codes are monomial
    DiagonalCode.lean               Monomial code equivalence ≤ matrix code equivalence (diagonal matrices), both ways
    Isotopy.lean                    Isotopy of algebras; Albert: isotopic unital algebras are isomorphic
    TensorIsotopy.lean              GL³-isomorphic structure tensors ⇒ isotopy ⇒ algebra isomorphism
    SquareZeroSplitting.lean        Algebra isomorphisms of radical-square-zero algebras preserve the quiver
    PetrankRoth.lean                Petrank–Roth style encoder, forward direction
    PetrankRoth/                    BitLayout, MarkerForcing (column weights),
                                    Reverse (simple-graph reverse direction, iff)
    GrochowQiao.lean                Grochow–Qiao top level: both directions, grochowQiao_reducesToTI, SimpleGraph form
    GrochowQiao/                    Path algebra, structure tensor, permutation matrices,
                                    encoder algebra ℚ[Q]/J² × ℚ^p and its reverse direction
  Signatures.lean                   Import file of the signatures (requires VCVio)
  Sigma/Basic.lean                  Group-action Σ-protocol: completeness, special soundness, HVZK, β
  Sigma/Parallel.lean               VCVio's parallel-repetition results restated for SigmaProtocol.parallel
  Sigma/FixedWeight.lean            Fixed-weight challenge sets, for one key and for n + 1 keys
  Sigma/MultiKey.lean               Multi-key protocol, honest and multi-target relations, relabelling
  Sigma/Canonical.lean              Protocol modulo a commuting action H: canonical-form commitments
  Sigma/CanonicalMultiKey.lean      Multi-key protocol modulo H: the LESS shape
  Signature.lean                    One-key, multi-key and canonical-form signatures, EUF-CMA bounds
  MultiTarget.lean                  Random self-reduction: two-key problem ≤ multi-target problem
  MultiRound.lean                   Multi-round Fiat–Shamir signatures: EUF-NMA and EUF-CMA ≤ key recovery + (q + rounds) · ε (+ simulation); chained hashing, both (+ collisions)
  MultiRound/Vole.lean              The generic VOLEitH proof as a 3-round KnowledgeExtractionFamily; its EUF-NMA bound
  MultiRound/ResponseVole.lean      The same on a committed response function (no ideal VOLE); its EUF-NMA bound
  MultiRound/Padding.lean           Padded prover messages: same round-by-round errors, the challenge still determined
  MultiRound/Reparse.lean           Raw challenges parsed by the verifier, statements read through a map: same errors
  RandomOracle/ExtraQueries.lean    Extra queries to a lazy random oracle leave the output's law unchanged; their count
  RandomOracle/Routing.lean         A reduction answering through a mirror and a target oracle is a traced random oracle
  RandomOracle/StatefulCma.lean     The chosen-message game on any stateful handler (e.g. caches beside an ideal cipher); its signer swap
  RandomOracle/ChosenMessage.lean   The chosen-message experiment as one stateful run; the signer-swap game and its judge
  RandomOracle/Salt.lean            A fresh uniform salt per signature: the salted oracle is private and fresh
  RandomOracle/SignerHop.lean       Signers close in total variation (cost per cache entry) give close experiments
  RandomOracle/Overlay.lean         A programming signer: the overlay forger, plus the judge hitting a programmed input
  RandomOracle/RetrySalt.lean       Signing by retrying salts: the chosen-message game down to the programming simulator's
  RandomOracle/RetryAccept.lean     Retrying cores that accept with a fixed law: δ ≤ E[(failure chance)^K]; uniform solutions
  RandomOracle/CacheCollision.lean  Collisions among selected random-oracle answers: at most q² ε
  RandomOracle/Sampling.lean        Uniform samples in a set of byte strings; total variation after a common prefix; the slices of a uniform string; a fixed mask keeps it uniform
  RandomOracle/ChallengeOracle.lean Multi-query challenge oracles, also keyed by a key pair; swapping a signer's sampled distribution costs one named reduction's advantage
  RandomOracle/KeyedGenerator.lean  Keyed generators at public points (a fresh key per list of points) as challenge families
  RandomOracle/KeyedTree.lean       GGM trees with marked paths: their views look ideal, depth by depth, at the keyed generator's advantages
  RandomOracle/TableOracle.lean     A random oracle on a finite domain as a uniform table; the signer-swap game as one program in a world
  RandomOracle/DerivationOverlap.lean Real and ideal derivation games differ only once an input is derived and asked at its encoding
  RandomOracle/FreshDerivations.lean Derivations drawn afresh, up to a repeated derivation; the game keeps only the derived inputs
  RandomOracle/KeyedTreeShift.lean  A hybrid view is invariant under changing what one ideally drawn node shows
  RandomOracle/RepeatFlag.lean      A flag raised with state-dependent probability; the repeat flag in the signer-swap game
  RandomOracle/FreshTable.lean      The fresh-derivation game's judge is a table game with derivations drawn fresh
  RandomOracle/CachedRun.lean       A run against a caching handler is replayed by answers read from its final cache
  RandomOracle/IdealCipher.lean     The lazily sampled ideal cipher: forward and inverse queries, caching, fresh-hit bound
  RandomOracle/IdealCipherCommutes.lean The ideal cipher's queries commute (each key's edges as a partial injection)
  RandomOracle/IdealCipherSplit.lean The ideal cipher with two groups of queries on two tables, up to a key in both
  RandomOracle/IdealCipherSwitch.lean Forward queries of the ideal cipher against a random function, up to q² / |B|
  RandomOracle/IdealCipherBeside.lean The split and the switch beside another stateful handler; collisions by the hazard bound
  RandomOracle/CmaUntilBad.lean     Two chosen-message games on different handlers, identical until a bad state
  RandomOracle/CmaInline.lean       A chosen-message game whose signer is a program: one run, one query budget
  RandomOracle/WriteOnlyDraws.lean  Draws recorded and never read are made after the run; their collision bounds
  RandomOracle/KeyHandles.lean      Secret keys behind handles: by value, against an ideal cipher, and drawn by handle
  RandomOracle/FreshRegion.lean     A lazy random oracle on a region nobody asked runs as from the empty cache
  RandomOracle/Commuting.lean       Handlers whose queries commute: extra computations keep the output's law; their query cost
  RandomOracle/CommutingOn.lean     Queries that commute in pairs; maps of states carrying queries; resampled points, cache writes
  RandomOracle/RoutingSide.lean     A router beside a stateful side oracle (an ideal cipher) is a run of the reference handler
  RandomOracle/TracedRun.lean       Handlers with a trace of their fresh queries; the graph game on a trace, won w.p. ≤ k q² ε
  RandomOracle/RunGrowth.lean       A measure of a stateful run's state grows by at most its query bound
  RandomOracle/EqualFibres.lean     Maps whose fibres have one size keep the uniform law; byte strings as bits
  RandomOracle/LogTriple.lean       Triples for programs that keep a log, run on a stateful handler
  RandomOracle/Embed.lean           Embedding a target at a guessed fresh random-oracle query: a forgery's win costs a factor q + 1
  SyncEncoding.lean                 Stateful signatures on encodings of another's keys and signatures: strong unforgeability carries over
  SyncHierarchy.lean                Two-level stateful signatures (outer certifies inner keys): SUF-CMA ≤ outer + Σ over outer epochs of inner
  SeedTree.lean                     GGM seed tree: rebuild from the published cover recovers the revealed leaves
  Problems.lean                     Import file of the problem library (requires VCVio)
  Problem/Basic.lean                Reduction by instance translation
  Problem/CodeEquivalence.lean      Monomial code equivalence on a key distribution
  Problem/SyndromeDecoding.lean     SD and regular SD problems, the reduction from SD to RSD
  Problem/Systematic.lean           Systematic parity-check matrices [I | H']: the SD-to-RSD reduction covers them
  Problem/Truncation.lean           SDitH Thm 5.1 with dropped rows: exact planted bound, additive collision term
  Problem/GroupAction.lean          Rerandomisation within an orbit; multi-target to two-key modulo H
  Problem/Leakage.lean              Complete invariants reveal only the orbit; a point of the orbit can fix the secret
  Problem/OneWay.lean               Key recovery for a keyed one-way function; VCVio's one-wayness experiment
  Problem/NoisyEncryption.lean      Noisy-learning (LWE) encryption: CPA security from the problem with a sample oracle; LWE correctness
  Problem/KeyHint.lean              CPA security with a key-dependent hint (evaluation keys): CPA plus the circular-security swap terms
  Problem/ApproxDecryption.lean     IND-CPA^D with flooded decryption: IND-CPA + 2 qD δ, or √(K^qD - 1) in divergence, + the probability of noise beyond a bound
  Problem/GaussianShift.lean        Shifting D_σ^n by c costs ≤ Σ|c_j| / (σ - 1/2) in total variation; IND-CPA^D with a near-Gaussian flood
  Problem/RenyiTwo.lean             Order-two Rényi divergence of computations: TV ≤ √(R - 1)/2, binds multiply, R ≤ K^q over q queries
  Problem/GaussianRenyi.lean        Shifting D_σ^n by c: divergence exp(‖c‖²/σ²); IND-CPA^D with √(K^qD - 1) for a near-Gaussian flood
  Problem/FloodSwap.lean            Floods within δ in total variation: each IND-CPA^D term moves by qD δ; the divergence bound via a nearby flood
  Problem/GaussianTail.lean         Samplers within any relative error of a full-support distribution; IND-CPA^D for a flood TV-close to the Gaussian
  Problem/Karney.lean               Karney's Algorithm D with exact Bernoulli trials: exactly the discrete Gaussian D_{σ,μ}
  Problem/KarneyTrials.lean         Its trials (Algorithms G, H, B) by von Neumann's method on uniform reals: exact, so the sampler is
  Problem/KarneyVec.lean            Independent coordinates: TV adds; coordinates within τ of Karney give vectors within n τ of D_σ^n
  Kat.lean                          Import file of the known-answer-test harness (no Mathlib)
  Kat/Hex.lean                      Hexadecimal decoding and encoding, decode_encode
  Kat/Bytes.lean                    ByteArray lemmas: folding ++, get! inside and after a prefix, suffixes, block slices, blocks of a concatenation (of arrays and of lists), slices of a concatenation, prefixes and suffixes of known length, cancelling parts of equal length; entries of concatenations and built arrays, folds keeping a size or an invariant, nibbles, blocks of a row-by-row layout; slice updates (pointwise); upper-triangular offsets (triIndex)
  Kat/Rsp.lean                      `.rsp` records, the signature-test fields, signed-message layouts, rendering
  Kat/Harness.lean                  NIST harness seeds and messages; randomness sources, draw_ofExpansion
  Kat/Scheme.lean                   SignatureScheme: sizes, randomness, keygen, sign, verify, rejection cases
  Kat/Runner.lean                   The runner: layout, keys, signatures, verification, rejection; env config
  Kat/Acvp.lean                     NIST ACVP vector sets (JSON): header and count checks, per-test checks, env config
  Kat/Differential.lean             Differential tests: the model against its C reference on random and modified inputs
  Kat/Lines.lean                    Line-by-line differential tests of deterministic operations: a counter stream, driver lines against the model's
  Vole.lean                         Import file of the VOLE-in-the-head layer (Mathlib only)
  Vole/HeapOrder.lean               Seed-tree nodes in heap order: ancestors, siblings, paths above hidden leaves
  Vole/Halving.lean                 Rows by halving for leaves labelled by their bits; the relabelling x ⊕ δ; bit vectors over ZMod 2
  Vole/Convert.lean                 VOLE from seed-tree leaves: q = v - [bit of δ] • u, independent of the hidden leaf
  Vole/Correlation.lean             The rows as field elements: the VOLE correlation Q = V - u • Δ
  Vole/Consistency.lean             Linear maps (the consistency check's hash) preserve the correlation; the hash is sound
  Vole/QuickSilver.lean             QuickSilver degree check: completeness, soundness (at most d passing Δ)
  Vole/Rounds.lean                  Counting accepting challenge pairs round by round (a bad first challenge, else at most k)
  Vole/Protocol.lean                The whole VOLEitH proof in the ideal-VOLE model: completeness, accepting challenges per round
  Vole/PolynomialHash.lean          Polynomial-evaluation hashes catch nonzero vectors (a (N-1)/|F| + |F|^-m share); lift matrices
  Vole/AffineExtraction.lean        The hash check on any committed response: passing openings lie on a line q = v + Δ u
  Vole/ResponseProtocol.lean        The VOLEitH proof on a committed partial response function: completeness, counts
  Vole/UniqueChoice.lean            The unique element satisfying a predicate, if there is one (for extractors)
  BinaryField.lean                  Import file of the binary-field layer (Mathlib only)
  BinaryField/Basic.lean            Executable F_2[x]/(modulus) on natural numbers, byte encodings (no Mathlib)
  BinaryField/Algebra.lean          It is polynomial arithmetic, GaloisField 2 bits; Rabin's test with certificates
  BinaryField/Moduli.lean           The fields of UOV, AES, FAEST and SDitH, moduli proved irreducible
  BinaryField/Words.lean            UInt64 XOR, shifts and low bits; arrays built by folds or Array.modify; sums along List.range'
  BinaryField/Horner.lean           Horner's rule in several lanes at once, on natural numbers; what it computes
  BinaryField/Bytes.lean            Little-endian ofLE / toLE: bits, bounds, inverse bijections on fixed lengths
  Multivariate.lean                 Import file of the multivariate layer (Mathlib only)
  Multivariate/Quadratic.lean       Quadratic systems, polar forms, oil spaces and the trapdoor; upper-triangular forms
  Multivariate/OilVinegar.lean      UOV's compact keys: the public system vanishes on {(O y, y)}; the signing identity, block by block
  Multivariate/Whipped.lean         MAYO's whipped map P* and linear term; at signature points, linear in the oil parts
  Lattice.lean                      Import file of the lattice layer (Mathlib only)
  Lattice/Automorphism.lean         Automorphisms X ↦ X^g: on powers, coefficients and ciphertexts; key switching back, its noise
  Lattice/Bfv.lean                  BFV: scale-and-round decryption; its RNS forms (Halevi–Polyakov–Shoup), into t and another basis
  Lattice/Bgv.lean                  BGV: decoding m + t e, the tensor product's degree-2 phase, relinearization
  Lattice/BlindRotation.lean        Blind rotation: ternary CMUX steps rotate the phase by X^(∑ x s); the extracted sample decrypts
  Lattice/Ckks.lean                 CKKS: slots as evaluations at roots of X^n+1, encoding error, rescaling's rounding error
  Lattice/CoeffBound.lean           Centred coefficient bounds: sums, rotations, products ≤ n·B·C; bootstrapping noise bounds
  Lattice/Gadget.lean               Signed gadget decomposition (excess-H): exact, and approximate without the lowest digit
  Lattice/Lwe.lean                  LWE ciphertexts: phase, slot encoding, rounding decryption and its noise threshold
  Lattice/Modulus.lean              NTT-friendly primes as a search returns them; digit counts of decompositions
  Lattice/Rgsw.lean                 RGSW: the external product and its exact noise, CMUX; coefficient-wise digits
  Lattice/Rlwe.lean                 RLWE in R[X]/(X^n+1): coefficients, the negacyclic product, rotation, sample extraction
  Lattice/Rns.lean                  Residue number systems: CRT reconstruction, fast and exact basis extension, rescaling (floor and rounded), BGV modulus reduction
  Lattice/Switching.lean            Modulus switching (rounding error per coordinate) and key switching with base-B digits
  SecurityLevel.lean                NIST categories; a bound as terms count / space; the check that it is at most 2^-λ
differential/                       Driver of the NIST signature API for the differential tests; toy scheme in C;
                                    stream.h (the line runner's counter stream for C and C++ drivers), an example line driver
gates/                              Shared CI gates (also used by scheme repositories)
  check_no_sorry.sh                 Comment-aware no-sorry grep
  check_no_axiom_decls.sh           No axiom declarations
  check_manifest_drift.py           lakefile.lean pins agree with lake-manifest.json
  audit_hypothesis_consumption.py   Hypothesis-consumption gate
  axiom_audit.sh                    Axiom audit over every constant under the given roots
  check_naming.sh                   Naming rule on declarations added since a base commit
scripts/
  setup_lean_env.sh                 Lean environment setup
  HeadlineStatements.lean           Headline statement freeze
  check_layering.sh                 Import layering of the reductions and the harness
  KatSelfTest.lean                  Harness self-test (`lake exe kat_selftest`)
  new_scheme_repo.sh                Create an assay-<scheme> repository from template/
  test_template.sh                  Instantiate the template and run its build, tests and gates
template/                           The scheme-repository template (placeholders SCHEMENAME, ASSAYREV)
.github/workflows/
  assay-gates.yml                   The shared gates as a reusable workflow
  lean4-build.yml                   This repository's CI: the gates, layering, self-test
paper/
  signatures/                       Draft paper on the signature library (LaTeX, acmart)
docs/
  planning/PLAN_2026-12_REDUCTIONS_AND_GA_SIGNATURES.md   The plan
  planning/PLAN_2026-12_LATTICE_FHE.md                    The lattice and FHE plan
  DEVELOPMENT.md                    Specification
  REDUCTIONS.md                     Reductions as proved
  API_SURFACE.md                    Headline declarations and status
  VERIFICATION_REPORT.md            CI checks
  CIPHER_RETROSPECTIVE.md           Why the original cipher is broken
  HISTORY.md                        Project history
  research/                         Grochow–Qiao reading notes
```

## Conventions

### Style and structure

- **`autoImplicit := false`** is enforced in `lakefile.lean`.
- **Maximal Mathlib reuse.** Never redefine what Mathlib provides. Import
  only the Mathlib modules needed, never `import Mathlib`.
- **Import discipline.** Use full project paths
  (`public import Assay.GroupAction.Basic`) and add new modules to
  `Assay/Reductions.lean`.
- **Module system.** Every file under `Assay/` starts (after the licence
  comment) with `module`, imports its API with `public import` (proof-only
  tactics such as `Mathlib.Tactic.Ring` with plain `import`), and opens
  `@[expose] public section` after the imports. A `private` declaration
  cannot be used in the body of an exposed definition; make it public
  instead. `scripts/*.lean` are not modules.
- **Git practices.** One commit per completed work unit; every commit builds.
- **No `axiom` / no `sorry`.** Hardness and cryptographic assumptions are
  `Prop`-valued hypotheses, never `axiom`s.
- **State in Mathlib vocabulary.** Headline statements use `SimpleGraph`,
  `≃g`, `Submodule`, `Matrix.GeneralLinearGroup`, `AlgEquiv` where they
  apply.

### Naming conventions

- Theorems and lemmas: `snake_case` (Mathlib style) — `orbit_disjoint_or_eq`,
  `prEncode_forward`.
- Structures, classes, namespaces: `CamelCase` — `CanonicalForm`,
  `GrochowQiao`.
- Type variables: capital letters by role — `G` (groups), `X` (spaces), `F`
  (fields), `A` (algebras).
- Type class instances: bracket notation — `[Group G]`, `[MulAction G X]`.
- Hypothesis names: `h`-prefixed descriptors — `hInv`, `hSep`, `hDistinct`.

**Names describe content, never provenance.** A declaration's identifier
(name of a `def` / `theorem` / `structure` / `class` / `instance` / `abbrev`
/ `lemma` / namespace) must describe *what the declaration is or proves*,
never *where in the development process it was added*. Forbidden tokens
include, non-exhaustively:

- workstream labels — `workstream`, `ws`, `wu`, and letter prefixes like
  `a1`, `b1c`, `e8a` (even embedded, e.g. `workstreamB_perQueryBound`);
- phase labels — `phase`, `phase1`, `phaseOf_12`, `stretch`;
- audit finding ids — `audit`, `f02`, `f_15`, `finding`, `cve`;
- sub-task / work-unit numbers — `3_4`, `step1`, `task2`, `wu4a`;
- session / PR / branch references — `pr23`, `claude_`, `session_`,
  `revision2`;
- temporal markers — `old`, `new`, `v2`, `legacy`, `deprecated`, `temp`,
  `tmp`, `foo`, `bar`, `baz`, `todo`, `fixme`.

The rule applies to the full identifier, including any namespace qualifier:
`WorkstreamB.perQueryAdvantage`, `Phase4.correctness`, and
`Audit2026.hasAdvantageDistinct` are all disallowed even though their last
component reads normally. A declaration that should be private to a scope
uses `private` / `section`, not a process-marker prefix.

*Rationale.* Process markers rot: workstreams close, audits are superseded,
phases get renumbered, but the declarations persist. Downstream users reading
`perQueryAdvantage_bound_of_concreteOIA` learn what the theorem proves;
reading `b3_e8_bound_f02` they learn nothing and must chase a changelog.
Mathlib enforces the same discipline.

*Where process references are allowed.* In `/-- ... -/` docstrings as
traceability notes ("audit F-02 / Workstream B1" is fine in a docstring); in
`-- ====` section banners that group related declarations; in commit
messages, branch names, PR titles, and planning documents under
`docs/planning/`; in `CLAUDE.md` / `AGENTS.md` / `docs/dev_history/` change
logs. The boundary is sharp: the docstring may say "added in Workstream B3";
the identifier may not.

*Enforcement at review time.* Before landing any new declaration, grep the
diff for forbidden tokens:

```bash
git diff --cached -U0 -- '*.lean' \
  | grep -E '^\+(def|theorem|structure|class|instance|abbrev|lemma|noncomputable)' \
  | grep -iE 'workstream|\bws[0-9_a-z]*|\bwu[0-9_a-z]*|\bphase[0-9_]|audit|\bf[0-9]{2}\b|\bstep[0-9]|\btmp\b|\btodo\b|\bfixme\b|claude_|session_'
```

A non-empty result is a review-blocking naming violation.

### Proof style

- Prefer tactic mode for non-trivial proofs.
- Use `calc` blocks for equational reasoning chains.
- Use `have` for intermediate steps with descriptive names.
- Comment proof strategy at the top of each theorem.
- Avoid `decide` on large finite types (performance trap).

### Documentation style

- Every `.lean` file begins with a `/-! ... -/` module docstring (not
  `/-- ... -/`).
- Every public definition and theorem has a `/-- ... -/` docstring.
- Axioms include a `-- Justification: ...` comment block. (The release
  surface has zero `axiom`s; this rule applies to any future addition.)

## Absolute policies

### Security-by-docstring prohibition

If an identifier names a cryptographic primitive or security property (for
example `euf_cma`, `hvzk`, `speciallySound`, `universalHash`), the Lean code
for that identifier **must prove the advertised property** or carry it as an
explicit hypothesis. Naming an identifier after a security property and
disclaiming it in a docstring is not acceptable; rename it to describe what
is proved. The same applies to reductions: a declaration named as a
reduction must prove both directions, or its name must say which direction
it proves.

### Release messaging policy

Every external claim about a Lean result (README, paper, talk, blog post)
must state the result's status from `docs/API_SURFACE.md`:

- **Proved** — may be cited as proved.
- **Proved under assumption** — cite only with the assumption named, e.g.
  "assuming the group-action relation is
  hard for the key distribution".
- **Statement only** — never cited as a result.

Worst-case reductions must never be presented as evidence of average-case
cryptographic hardness. A PR that changes a headline statement or its
status updates `docs/API_SURFACE.md`, `docs/VERIFICATION_REPORT.md` (if the
checks change) and `scripts/HeadlineStatements.lean` in the same diff.

### Pull request authoring policy

**Forbidden in PR descriptions, bodies, and review comments:** session URLs
of the shape `https://claude.ai/code/session_*` or any equivalent
agent-harness session permalink. Session URLs point at private workspace
artefacts (the PR reader cannot open them), they rot quickly, they leak
authoring-tool internals, and they violate the names-describe-content
discipline applied to release-facing prose.

**Cite instead:**

- the audit / planning document under `docs/planning/` or
  `docs/dev_history/` (e.g.
  `docs/dev_history/PLAN_R_01_07_08_14_16.md` § R-07);
- the headline theorem name + file path (e.g.
  `graphCode_reducesToLinearCE` in
  `Assay/Hardness/GraphCode.lean`);
- the `WORKSTREAM_CHANGELOG.md` or `VERIFICATION_REPORT.md` entry that
  records the work;
- the relevant audit-script entry in `scripts/audit_phase_16.lean`.

**Scope.** Forbidden in PR bodies, PR review comments, and PR-edit `body`
arguments to `mcp__github__update_pull_request` /
`mcp__github__add_issue_comment` /
`mcp__github__add_reply_to_pull_request_comment`. Out of scope: local
commit messages (which live only in `git log`).

**Enforcement.**

1. Before invoking `mcp__github__create_pull_request` or
   `mcp__github__update_pull_request`, scan the prepared `body` string for
   the regex
   `https?://(?:www\.)?claude\.ai/code/session_[A-Za-z0-9]+` (or any
   equivalent agent-harness session-permalink shape). Strip every match
   before submission.
2. If a session URL is discovered in an already-open PR, update the body
   via `mcp__github__update_pull_request` to remove the offending
   substring. Preserve the rest of the description verbatim.
3. The scan applies on every PR-body edit, even for unrelated edits.
   Removing pre-existing session URLs is a free cleanup; never reintroduce
   them.

Earlier PRs may carry session URLs as historical artefacts; the rule is
forward-looking and not subject to retroactive scrubbing.

## Working with files

### Reading large files

Page through large files with `offset` and `limit` in chunks of at most 500
lines. The largest Lean files are
`Assay/Hardness/GrochowQiao/AlgebraWrapper.lean` (~1,500 lines) and
`Assay/Hardness/PetrankRoth.lean` (~1,000 lines). When editing, read only the region around
the target lines.

### Editing existing files

- **Always prefer Edit over Write** for existing files. Edit only carries the
  diff; it never times out, regardless of file size.
- **Read before you Edit.** The `old_string` must match exactly, including
  whitespace and indentation.
- **One logical change per Edit call.** If three sections change, make three
  Edit calls anchored to distinct context.

### Creating or rewriting large files

The Write tool has a content-size timeout. To avoid it:

- **Never pass more than ~100 lines of content in a single Write call.**
- **For new files >100 lines**, either:
  - build incrementally: write an under-100-line skeleton, then append
    sections via successive Edit calls (each ≤80 lines), anchored to the
    previously written content; or
  - use a Bash heredoc (`cat <<'EOF' > path/to/file`) — Bash has no
    equivalent size limit.
- **Verify after writing.** `wc -l` to confirm the line count; Read the last
  few lines to confirm nothing was truncated or duplicated.
- **If a Write call times out**, do not retry with the same large content.
  Switch to incremental Edits or a heredoc.

### Handling large search and command output

Constrain output upfront — large results trigger truncation and context
pressure.

- **Grep:** use `head_limit` (e.g. `head_limit=30`); paginate with `offset`.
  Prefer `output_mode: "files_with_matches"` first to identify files, then
  switch to `content` on specific files.
- **Glob:** narrow with `path` rather than searching the whole repo.
- **Bash commands** (`lake build`, etc.): pipe through `head` or `tail` for
  likely-large output (`lake build 2>&1 | tail -80`). For very large output,
  redirect to a temp file and read it in chunks:
  ```bash
  lake build 2>&1 > /tmp/build.log
  ```
  then `Read("/tmp/build.log", offset=1, limit=500)`.

Rule of thumb: if a command or search might return more than ~100 lines, cap
it upfront.

### Background agent file-change protection

Background agents (launched via Agent with `run_in_background: true`) run
concurrently and may finish *after* the foreground agent has already
modified the same files. Stale background writes silently overwrite
foreground progress. To prevent this:

1. **Never delegate file writes to a background agent for files the
   foreground agent may also edit.** Identify every file the background
   agent might create or modify before launching. If there is any chance of
   overlap, run the agent in the foreground or restructure the work.
2. **Partition files strictly when parallel work is genuinely needed.**
   Assign each agent a disjoint set of files and document the partition in
   the prompt (e.g. "you own `Foo.lean` and `Bar.lean` only — do not modify
   any other file"). The foreground must not touch those files until the
   background agent completes.
3. **Safe background uses.** Read-only research, builds, tests, searches, or
   writes to files the foreground will not edit during this session.
4. **After a background agent returns**, check whether it touched files the
   foreground has since modified. If so, discard the background version and
   redo on top of the current foreground state.

When in doubt, run in the foreground. Sequential correctness beats parallel
speed.

## Pre-merge checks

CI (`.github/workflows/lean4-build.yml`) runs the shared gates
(`.github/workflows/assay-gates.yml`, scripts under `gates/`) on `Assay`, then
this repository's own checks:

1. `lake build Assay`, with no warnings.
2. Comment-aware no-`sorry` grep (`gates/check_no_sorry.sh`).
3. No `axiom` declarations (`gates/check_no_axiom_decls.sh`).
4. `lake-manifest.json` drift check (`gates/check_manifest_drift.py`).
5. Hypothesis-consumption gate (`gates/audit_hypothesis_consumption.py`).
6. Axiom audit (`gates/axiom_audit.sh Assay`): every `Assay.*` constant
   depends only on `propext`, `Classical.choice`, `Quot.sound`.
7. Headline statement freeze (`lake env lean scripts/HeadlineStatements.lean`).
8. Naming rule on declarations added by the pull request
   (`gates/check_naming.sh`).
9. Import layering (`scripts/check_layering.sh`): the reductions import only
   Mathlib and each other; the harness only Lean's core, Lean's JSON parser,
   VCVio's pure algorithms and itself; the VOLE, binary-field, lattice and multivariate layers only
   Mathlib and themselves, the executable binary-field arithmetic only Lean's core, the
   security-level check only Mathlib.
10. Harness self-test (`lake exe kat_selftest`), built with no warnings.
11. Template test (`scripts/test_template.sh`): a repository created from
    `template/` builds without warnings and passes its tests and the gates.

## Reference documents

| File | Purpose |
|------|---------|
| `docs/planning/PLAN_2026-12_REDUCTIONS_AND_GA_SIGNATURES.md` | Plan: phases, modules, risks, decisions |
| `docs/planning/PLAN_2026-12_LATTICE_FHE.md` | Plan: the lattice layer and FHE, towards OpenFHE |
| `docs/DEVELOPMENT.md` | Specification of the reductions and the signature library |
| `docs/REDUCTIONS.md` | Reductions as proved, with known limitations |
| `docs/API_SURFACE.md` | Headline declarations and status (canonical) |
| `docs/VERIFICATION_REPORT.md` | CI checks |
| `docs/CIPHER_RETROSPECTIVE.md` | Why the original cipher is broken |
| `docs/HISTORY.md` | Project history |

### Cross-document update rules

When a change affects behaviour, theorems or status, update in the same PR:
`docs/API_SURFACE.md` and `scripts/HeadlineStatements.lean` (headline
statements or status), `docs/REDUCTIONS.md` (reduction status),
`docs/DEVELOPMENT.md` (design), `README.md` (status table), and `CLAUDE.md`
together with `AGENTS.md` (guidance; keep them byte-identical).

## Mathlib integration

The formalization depends heavily on Mathlib's group action library.
Familiarity with these definitions is essential.

| Mathlib name | Type | Role here |
|--------------|------|------------------|
| `MulAction.orbit G x` | `Set X` | Orbit of `x` under `G` |
| `MulAction.stabilizer G x` | `Subgroup G` | Stabilizer of `x` |
| `MulAction.orbitRel G X` | `Setoid X` | Orbits as equivalence classes |
| `MulAction.orbit_eq_iff` | theorem | `orbit G x = orbit G y ↔ x ∈ orbit G y` |
| `MulAction.mem_orbit_iff` | theorem | `y ∈ orbit G x ↔ ∃ g, g • x = y` |
| `MulAction.card_orbit_mul_card_stabilizer_eq_card_group` | theorem | Orbit–stabilizer: `|orbit| * |stab| = |G|` |
| `Equiv.Perm` | type | Permutations (symmetric group) |

**Version strategy.** Pin a specific Mathlib commit in `lakefile.lean` and
`lake-manifest.json`. The current pin is
`leanprover-community/mathlib4 @ fc4f59e` with Lean `v4.36.0`, which is
VCVio's pin. Follow VCVio's pin, never ahead of it.

## Mathematical context

| Concept | Definition |
|---------|------------|
| Group action | `• : G × X → X` with `1 • x = x` and `(g * h) • x = g • (h • x)` |
| Canonical form | `canon : X → X` with `canon x ∈ G • x` and `canon x = canon y ↔ G • x = G • y` |
| Graph isomorphism | `∃ σ, ∀ i j, adj₁ i j = adj₂ (σ i) (σ j)` |
| Codeword-set equivalence | `∃ σ, ∀ c ∈ C₁, σ • c ∈ C₂` (not linear code equivalence) |
| Tensor isomorphism | `∃ (A,B,C) ∈ GL(n,F)³, (A,B,C) • T₁ = T₂` |
| Isotopy | linear bijections `f, g, h` with `f(x)·g(y) = h(x·y)` |
| Σ-protocol | commit, challenge, response; completeness, special soundness, HVZK |

## Vulnerability reporting

If you discover a possible software vulnerability that could reasonably
warrant a CVE designation, you **must** immediately report it to the user
before continuing. This applies to vulnerabilities found in:

- **Cryptographic design** — flaws in the group-action identification or
  signature schemes, their parameters or hardness assumptions, or any other
  issue that could lead to a complete or partial scheme break.
- **Formalization gaps** — cases where Lean 4 fails to capture a
  security-relevant property, creating a false-assurance gap. Examples: an
  over-strong axiom making security proofs vacuous, or a definition that
  diverges from `docs/DEVELOPMENT.md`.
- **Dependencies and toolchain** — known or suspected vulnerabilities in
  Lean, Lake, elan, Mathlib, or any library encountered during builds.
- **Build and CI infrastructure** — insecure script patterns (e.g. command
  injection, unsafe file permissions) exploitable in a dev or CI
  environment.

**What to report.**

1. **Summary** — concise description of the vulnerability.
2. **Location** — file path(s) and line number(s).
3. **Severity estimate** — Critical / High / Medium / Low and exploitability.
4. **Reproduction or evidence** — how the issue manifests or could be
   triggered.
5. **Suggested remediation** — if apparent, a recommended fix or mitigation.

**How to report.** Stop current work and surface the finding in your response
immediately. Do **not** silently fix a CVE-worthy vulnerability — always
flag it explicitly so it can be tracked, triaged, and disclosed
appropriately. If the vulnerability is in a third-party dependency, note
whether an upstream advisory already exists.
