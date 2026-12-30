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
3. **The framework**: the known-answer-test harness, the shared CI gates, the
   contract of a scheme repository and its template (§ 4), and the generic
   VOLE-in-the-head layer (§ 5), with multi-round Fiat–Shamir signatures in
   the random-oracle model (`Assay.MultiRound`) and stateful signatures on
   encodings and in two-level hierarchies (`Assay.SyncEncoding`,
   `Assay.SyncHierarchy`).
4. **Supporting libraries**: binary fields (§ 6), the problem library of
   the schemes' hardness assumptions (§ 7) and security levels (§ 7a).
5. **Case study (later).** Class-revealing encryption from the diagonal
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

**Reduction statements as uniform projections** (`Assay/Hardness/Uniform.lean`,
`Assay/Hardness/Projection.lean`). The headline Props ask for a uniform
projection (Immerman's quantifier-free projections, the uniform version of
Skyum–Valiant's): codewords, generator-matrix entries or tensor coefficients,
each a fixed function of at most one adjacency bit, where the output's sides,
the bit an entry reads and its two values are arithmetic terms
(`ArithTerm`: `m`, the entry's position, numerals, `+ - * / %` and a
comparison) in `m` and the entry's position (`UniformProjection`). The sides
are then polynomial in `m`. All three encoders have this form, with base-`m`
numbering: Petrank–Roth edge codewords read the bit of their slot
(`prUniform`); graph-code pair rows `m + m·u + v` read bit `(u, v)` when
`u < v` and are zero otherwise (`gcUniform`; its code is the graph code
padded with zero coordinates, and padding preserves and reflects code
equivalence, `Assay/Hardness/CodePadding.lean`); a Grochow–Qiao coefficient
with two distinct arrow slots is `0`, so each coefficient reads the bit of
its first arrow slot (`gqUniform`). Requiring a projection is what excludes
encoders chosen on isomorphism classes
(`AdjProjection.not_iff_of_isoInvariant`); a bare iff does not
(`iff_comp_isoClassRep`). No Turing-machine cost model is formalised; see
`docs/REDUCTIONS.md` § 1a.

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
  Its `ε' = max(0, ε - qS · (qS + qH) · β)` and forking factor
  `max(0, ε' / (qH + 1) - 2⁻ᵗ)` are truncated subtractions in `ℝ≥0∞`, so it says
  nothing when `ε` is at most the collision loss or `ε' / (qH + 1)` at most `2⁻ᵗ`;
  `gaSignature_unforgeableAdvantage_le` states the same bound solved for `ε`,
  `ε ≤ qS · (qS + qH) · β + (qH + 1) · 2⁻ᵗ + √((qH + 1) · p)`, through
  `le_add_add_rpow_of_forking`, and every other group-action bound has such a
  companion (`*_unforgeableAdvantage_le`, `*_unforgeableAdvantage_le_twoKey`).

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
  `canonSignatureFixedWeight` carry the one-key bounds over. Their key
  generation `canonGenerable` publishes `(x₀, cf.canon (g • x₀))`: only the
  `H`-orbit of `g • x₀` is public. Publishing `g • x₀` itself would make the
  one-key problem trivial for the LESS action, since the columns of
  `g • M₀` are the columns of `M₀` permuted and scaled.

- the LESS instance lives in a downstream scheme repository (not yet
  public): the monomial group acting on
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
  the downstream instance proves that the multi-target relation is exactly "two of the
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
  LESS instance. The reference signer bumps a round's leaf seed and
  retries when a degenerate canonical form arises; that bump is not written
  back to the tree, so this idealised model (and the completeness results)
  assumes the expansion never produces a degenerate commitment, an event the
  reference treats as negligible.

- multi-round Fiat–Shamir signatures (`Assay/MultiRound.lean`): a public-coin
  protocol with any number of rounds, given as VCVio's
  `RoundByRound.KnowledgeExtractionFamily`, signs a message by proving the
  statement `statement pk message`; each challenge is the random oracle's
  answer at the round, the whole context before it and the prover's message
  (VCVio's `FiatShamir/RoundByRound.lean`). `prEvent_nmaExperiment_le` bounds
  forgery without signing queries by the success of the named solver
  `nmaKeyRecovery` on the key distribution, plus `(q + rounds) · ⨆ ε` for a
  `q`-query forger and round-by-round knowledge error `ε`. The solver runs the
  forger and the verifier once and tests the extractor's candidate at each of
  the verifier's contexts, so the bound has no forking loss.
  `unforgeableAdvantage_le` adds signing queries: VCVio's
  `unforgeableAdvantage_fsSignatureAlg_le` replaces the signer by a simulator
  `sim` whose transcript is programmed into the oracle, at a cost of
  `qS · ζ + (qS · qH + C(qS, 2) · rounds) · rounds · β` (`ζ` the simulator's
  distance from the prover's transcripts, `β` the chance that a round's query
  is a given point), and turns the adversary into the no-message forger
  `fsNmaForger`, which keeps the programmed points in a private table; the
  statement map must be injective in the message.
  `prEvent_chainNmaExperiment_le` covers chained hashing, as schemes publish
  it: each challenge hashes the previous challenge and the round's message
  (VCVio's `chainSpec`). VCVio's `prEvent_fsChainExtractionRun_le` runs the
  chained forger against the whole-context oracle through the named translator
  `chainAdversary`, which remembers the context each challenge extends, at a
  cost of `(q + rounds) · β + (q + rounds)² · 2β` for a fresh challenge that
  equals a key or challenge already used (`β` the largest probability of one
  challenge value); the bound needs the extended context to determine its
  challenge. With signing queries, `unforgeableAdvantage_fsChainSignatureAlg_le`
  bounds the chained scheme `fsChainSignatureAlg` the same way: VCVio's
  `chainCmaAdversary` forwards each signing query to the whole-context signer and
  reads the proof's challenges back from the oracle into its table, so it makes
  `qH + qS · rounds` hash queries, and `unforgeableAdvantage_le` applies to it;
  the collision term counts `qH + qS · rounds + rounds` chained queries.
  `Assay/MultiRound/Vole.lean` instantiates these bounds for the generic
  VOLE-in-the-head proof of § 5.

Security of any concrete instance is **Proved under assumption**: the
assumption that the group-action relation is hard on average for the chosen
key distribution. The worst-case reductions of § 2 are not evidence for that
assumption.

## 4. The framework

Assay checks executable Lean models of cryptographic schemes against their
references and keeps the checks of every scheme repository identical. This
section describes the known-answer-test harness (`Assay.Kat`), the gates, and
what a scheme repository provides.

### 4.1 The pin chain

```
Mathlib, VCVio  →  assay  →  assay-<scheme>
```

A scheme repository requires this repository at a commit and receives Mathlib
and VCVio through it. To move Mathlib or VCVio, bump this repository's pins,
then each scheme's pin; `lean-toolchain` is the same everywhere. The harness
imports no Mathlib module (only Lean's core and VCVio's pure
`VCVio.Algorithms.*`), so a scheme's known-answer-test executable stays small
and `lake build Assay.Kat` builds in a minute.

### 4.2 The harness

The NIST harness of the post-quantum processes, `PQCgenKAT_sign.c`, does the same thing
for every signature submission:

1. Seed the AES-256 counter-mode generator with the bytes `0, 1, …, 47`.
2. For test `i`, draw a 48-byte seed and a message of `33 (i + 1)` bytes.
3. Reseed `randombytes` with the test's seed, run key generation, then sign the message.
4. Write `count`, `seed`, `mlen`, `msg`, `pk`, `sk`, `smlen` and `sm` to the `.rsp` file.
   `sm` is the output of `crypto_sign`: the message followed by its signature for most
   submissions, the signature followed by the message for some (MAYO). A scheme declares which
   with `SignatureScheme.signedLayout`, and `Assay.Kat.Rsp.SignedLayout` joins and splits
   signed messages accordingly (`message_join`, `signature_join`).

`Assay.Kat.Harness.draws` replays steps 1 and 2 with VCVio's generator, so every seed and message
of a file is checked without the reference's C code. `Assay.Kat.Harness.RandomBytes` models the
stream of step 3: `Assay.Kat.Harness.nist` is the standard generator, and
`RandomBytes.ofExpansion` covers submissions that replace it with an expansion of the seed
(LESS uses SHAKE).

A scheme's key generation receives the freshly seeded stream and returns the state it leaves;
signing continues from that state. This is the order of the reference harness, and it is why
`Assay.Kat.SignatureScheme.keygen` returns the state.

### 4.3 The runner

`Assay.Kat.Runner.checkScheme` reads one `.rsp` file and checks, for each test, the layout (test
number, message length, key sizes, signature length, the message inside the signed message) and the
harness's draws; for the first `keygenTests` tests the keys; for the first `signTests` the
signed messages; for the first `verifyTests` acceptance of the signature; and for the first
`rejectTests` refusal of modified inputs, generic and scheme-specific. The counts come from
`KAT_KEYGEN_TESTS`, `KAT_SIGN_TESTS`, `KAT_VERIFY_TESTS` and `KAT_REJECT_TESTS`,
`KAT_FIRST` starts those checks at a later test (so a long full run can be split across
processes), and `KAT_FILES` selects parameter sets by name, so a CI run can check a subset and
a local run everything.

Signatures may have a fixed length or a maximum (`Assay.Kat.SignatureLength`). Checks that only
one scheme needs (LESS's canonical-form agreement, a block-cipher vector) stay in that
scheme's `scripts/KnownAnswerTests.lean`, before or after `Assay.Kat.Runner.run`.

### 4.3a ACVP vector sets

Standardized algorithms (FIPS 205 SLH-DSA, SP 800-208 LMS, and the like) are validated by NIST's
Automated Cryptographic Validation Protocol rather than by `.rsp` files. The ACVP-Server
repository publishes, for each algorithm and mode, a vector set in
`gen-val/json-files/<name>/internalProjection.json`: a header (`algorithm`, `mode`,
`revision`) and groups of tests, each group carrying attributes its tests share (a parameter
set, an interface, a public key).

`Assay.Kat.Acvp.run` replays them. A scheme describes each vector set it answers by an
`Assay.Kat.Acvp.Check` (directory, expected header, test count, a test's parameter-set name,
and a per-test procedure that raises an error on a mismatch); `Assay.Kat.Acvp.Test` reads a
field from the test or, failing that, its group. The header and the test count are checked on
every run, so vector sets fetched at another revision fail at once. `ACVP_TESTS` (tests per
group), `ACVP_FIRST` (the first test of each group) and `ACVP_SETS` (parameter-set names) bound
or split a run. The scheme repository fetches the vector sets at a pinned ACVP-Server commit and
checks each file's SHA-256.

### 4.3b Differential tests against the reference

The known-answer tests fix a model's outputs on the 100 inputs of each `.rsp` file, all drawn
the same way. `Assay.Kat.Differential` compares the model with the reference implementation
itself on as many fresh inputs as a run asks for, with the reference running beside it as a
separate process.

The reference side is `differential/nist_sign_driver.c`, a driver for the NIST signature API
(`crypto_sign_keypair`, `crypto_sign`, `crypto_sign_open` from the reference's `api.h`). A
scheme repository compiles it with the reference's sources and runs it. It reads one request
per line and writes one answer per line, with bytes in hexadecimal. `S <seed> <msg>` seeds the
reference's `randombytes` and then generates keys and signs, as `PQCgenKAT_sign` does, and
`V <pk> <sm>` runs `crypto_sign_open`. By default the driver seeds the reference with
`randombytes_init(seed, NULL, 256)`; a reference with another generator defines
`ASSAY_SEED_RANDOMBYTES(seed)`. `Assay.Kat.Differential.Reference.ofProcess` talks to the
driver, and `Reference.ofScheme` makes a reference of a Lean model, for tests.

For each case, `Assay.Kat.Differential.checkScheme` draws a 48-byte seed and a message of 0
bytes, of up to 64 bytes, or of up to `maxMessageBytes`. It draws them from the NIST generator,
seeded with the run's seed and the parameter set's name, so a run is reproducible from
`DIFF_SEED`. Then:

* The model and the reference must produce the same keys and the same signed message (the
  message and the signature, in the scheme's `signedLayout`), or both must fail.
* Verification must give the same verdict in the model and in `crypto_sign_open`. It is
  checked on the honest signature, on the scheme's own and the generic rejection cases, and
  on `tamper` random modifications: a flipped bit of the signature, the message or the public
  key, a replaced signature byte, a truncated or extended signature, a random signature, and
  the last case's signature. An accepting `crypto_sign_open` must return the message.

The repository should build the reference with AddressSanitizer and UBSan. A memory error then
ends the driver, and the runner reports the request it died on, which it also writes to
`.lake/differential/<set>.request` so the error can be replayed. `DIFF_CASES`, `DIFF_TAMPER`,
`DIFF_SEED`, `DIFF_MAX_MLEN` and `DIFF_FILES` bound a run. The self-test checks the runner
against a toy scheme written in C (`differential/toy/`), built with the sanitizers.

### 4.3c Line-by-line differential tests of deterministic operations

A library without known-answer tests or a signature API, such as an FHE library, is checked
operation by operation. `Assay.Kat.Lines` runs a driver that calls the library's operations on
inputs it draws itself and prints one line per output, and compares those lines with the lines
the model renders for the same inputs. Both sides draw from one counter stream: word `idx` of
stream `tag` under `seed` is splitmix64's finalizer applied to
`seed · 0x9e3779b97f4a7c15 + tag · 0xd1b54a32d192ed03 + idx` modulo `2^64`
(`Lines.draw`), and `differential/stream.h` computes the same words for C and C++ drivers, so
no inputs need to be passed between the processes. `Lines.compare` counts the lines, the
rejected inputs (lines ending in ` -` by default, which the model must reject too), the
differing lines and a length difference, and keeps the first few mismatches; `Lines.run` runs
the driver, fails if it exits with a nonzero status (a sanitizer report), and returns the exit
code of the comparison. `Lines.envNat` reads a run's bounds from the environment. The
self-test checks the stream against the header at fixed points and runs an example driver
(`differential/lines_example.c`), built with AddressSanitizer and UBSan, against its model, with
a wrong line and an out-of-bounds read injected.

A mismatch or a crash found this way is a finding about the reference. It goes to the
scheme's maintainers privately, and stays out of this public repository until it is
disclosed.

### 4.4 The gates

`gates/` holds the checks every repository runs, and `.github/workflows/assay-gates.yml` runs
them as a reusable workflow:

| Gate | Script | What it rejects |
| --- | --- | --- |
| Build without warnings | workflow step | any `warning:` in the build log |
| No `sorry` | `check_no_sorry.sh` | `sorry` outside comments and docstrings |
| No `axiom` | `check_no_axiom_decls.sh` | `axiom` declarations |
| Manifest drift | `check_manifest_drift.py` | a lakefile pin that `lake-manifest.json` does not match |
| Hypothesis consumption | `audit_hypothesis_consumption.py` | a theorem whose proof ignores a named hypothesis |
| Axiom audit | `axiom_audit.sh` | a constant depending on anything but `propext`, `Classical.choice`, `Quot.sound` |
| Headline freeze | workflow step | a changed headline statement without an edit to `scripts/HeadlineStatements.lean` |
| Naming | `check_naming.sh` | a new declaration named after a process (workstream, phase, step, session) |
| Tests | workflow input | whatever the repository's test command finds, such as a known-answer mismatch |
| Differential tests | workflow input `differential-command` | a disagreement with the reference implementation, or a crash of it (§ 4.3b) |

A scheme repository's workflow is a few lines:

```yaml
jobs:
  gates:
    uses: swva-technologies/assay/.github/workflows/assay-gates.yml@<Assay commit>
    with:
      roots: SDitH
      test-command: ./scripts/fetch_kat.sh && lake build kat && KAT_SIGN_TESTS=1 lake exe kat
```

The workflow reads the scripts from `.lake/packages/assay`, so they are those of the Assay
commit in the lakefile; pin the workflow to the same commit. Assay runs the same
workflow on itself (`assay-path: "."`), followed by its layering check and the harness
self-test `lake exe kat_selftest`.

### 4.5 What a scheme repository provides

A scheme joins the framework when its repository has:

1. **A pinned target**: the reference's repository, tag and commit, and the specification's
   version, recorded in its plan.
2. **The pinned chain**: Assay at a commit, and `lean-toolchain` equal to Assay's.
3. **Parameter sets as data**, with sizes proved equal to the specification's tables.
4. **Executable key generation, signing and verification** on byte arrays, using shared
   primitives from VCVio.
5. **All official known-answer tests reproduced** through `Assay.Kat.Runner`, or for an
   algorithm validated by NIST ACVP, all its ACVP vectors through `Assay.Kat.Acvp`.
6. **Recorded specification quirks**: each place where the document, the reference code and
   the model disagree, and which one the model follows.
7. **Bridge theorems**: each executable function proved equal to a mathematical
   specification, or listed as tested only.
8. **Correctness**: honest signatures verify, for every parameter set.
9. **Security**: the scheme's notion as a bound on a named reduction, under named
   `Prop`-valued assumptions.
10. **The shared gates** in CI, through `assay-gates.yml`.
11. **Differential tests** against the reference implementation, through
    `Assay.Kat.Differential`, on fresh inputs and modified ones, with the reference built under
    the sanitizers.

Items 1–5, 10 and 11 make a checked reference; items 6–9 make it a verified one.

### 4.6 The template

`template/` is a scheme repository with placeholders, and
`scripts/new_scheme_repo.sh NAME DEST` makes a repository from it: the Lean
library and namespace `NAME`, the repository name `assay-<name>` and Lake
package `assay<Name>`, Assay pinned at this checkout's commit (or `--rev`) in
`lakefile.lean`, in a `lake-manifest.json` that matches it and in the CI
workflow, and the toolchain, setup script and inherited dependency pins
taken from that commit (so the repository locks the same dependency graph as
the Assay commit it pins). The result builds and passes the gates as it is: a `ParamSet`
structure with no parameter sets yet, a `scripts/KnownAnswerTests.lean` that
maps each parameter set to an `Assay.Kat.SignatureScheme`, a
`scripts/fetch_kat.sh` to pin to the reference's commit, an empty headline
freeze, the guidance files, and `docs/PLAN.md` with the contract of § 4.5 as a
checklist. `scripts/test_template.sh` checks all of this in CI.

## 5. VOLE in the head

`Assay.Vole` is the part of a VOLE-in-the-head proof that does not depend on the scheme. It
imports only Mathlib. FAEST and SDitH round 3 both commit to their witness with a VOLE built
from the leaves of a GGM tree, check its consistency with a hash drawn by Fiat–Shamir, and
check the witness's polynomial constraints with QuickSilver; the parts below are those three
steps, stated once.

- **Heap order** (`Vole/HeapOrder.lean`). Both schemes store the seed tree in heap order:
  node `1` is the root and node `i` has children `2i` and `2i + 1`. `IsAncestor i a` says
  `i = a / 2^k` for some `k`, and `OnPath H i` that `i` lies on the path from a node of `H`
  to the root, the nodes an opening of the hidden leaves `H` keeps secret. A node and its
  sibling `c ^^^ 1` have no common descendant (`not_isAncestor_both`), two ancestors of a node
  are comparable (`IsAncestor.total`), and a proper ancestor is the parent of an ancestor
  (`IsAncestor.exists_child`).
- **VOLE from seeds** (`Vole/Convert.lean`). The `N` leaf strings `r x` of a repetition lie
  in any additive group, and each leaf carries a label in `Fin κ → Bool`. The prover's `u` is
  the sum of the strings, its row `v j` the sum of those whose label has bit `j` set
  (`voleU`, `voleV`). The verifier's row for a hidden leaf `δ` weights each string by the
  difference of its label bit and `δ`'s (`voleQ`). `voleQ_eq` proves
  `q j = v j - [bit j of δ] • u` and `voleQ_congr` that `q j` does not depend on `r δ`;
  `voleQ_eq_sum_ne` gives the characteristic-two form the references compute (the strings
  at leaves whose label differs from `δ`'s in bit `j`). The labelling is a parameter: FAEST
  labels leaf `x` by its bits, SDitH walks the leaves in Gray-code order.
- **The correlation** (`Vole/Correlation.lean`). Reading the `κ` rows at a position through
  a family `β` of elements of an `A`-algebra `F` (a basis of `F_{2^κ}` over `F₂`) gives the
  prover's tag, the verifier's key and the global key; `key_eq` is the VOLE correlation
  `Q i = V i - u i • Δ`.
- **Linear hashing** (`Vole/Consistency.lean`). `hashTags_key`: a matrix over `A` applied to
  correlated bits, tags and keys keeps the correlation. This is the completeness of the
  consistency check and of opening a linear function of the committed values. The hash
  itself is sound: a uniformly random matrix with `m` rows maps a nonzero vector to any
  given value with probability at most `|K|^-m` (`card_hashBits_eq_le`, from
  `card_linearForm_eq_le`, which counts the solutions of one linear equation), and so is the
  systematic hash `[I | M]` (`identityHash`) that SDitH draws: a random `M` sends a nonzero
  vector to zero with probability at most `|K|^-m` (`card_identityHash_eq_zero_le`). For a
  VOLE merged from `τ` repetitions whose bits may differ, `hashTags_blockKey` writes the
  hashed keys with one term per repetition and block of `Δ`; when the prover's claimed hashed
  bits differ from some repetition's, the check is a nonzero combination of independent
  blocks, which holds for at most a `|X|^-1` share of them (`card_sum_smul_eq_le`). These
  are the two halves of the check's soundness; a scheme puts them together on its own VOLE
  layout.
- **QuickSilver** (`Vole/QuickSilver.lean`). For a constraint `f` of total degree at most
  `d` over a field and committed values with `Q i = V i + w i * Δ`, the verifier's value
  `∑ k ≤ d, f_k (Q) Δ ^ (d - k)` is the value at `Δ` of a polynomial of degree at most `d`
  whose top coefficient is `f (w)` (`checkPoly`, `eval_checkPoly`,
  `natDegree_checkPoly_le`, `coeff_checkPoly`). Hence completeness (`check_complete`) and
  soundness: if `f (w) ≠ 0`, whatever `d` coefficients the prover sends, at most `d` values
  of `Δ` pass (`card_check_le`). QuickSilver's sign convention is `Q = V + w Δ`; the
  correlation of `key_eq` is the same with global key `-Δ`.
  The verifier's value is linear in the constraint (`checkValue_sum`, `checkValue_C_mul`,
  `checkValue_batch`), raising its bound by `k` multiplies it by `Δ^k` (`checkValue_raise`), and
  renaming a constraint's variables reads the keys through the renaming (`checkValue_rename`):
  a scheme's verifier that evaluates each constraint at its own degree and on its own wires
  computes the value of the batched system at the common degree.
- **Halving** (`Vole/Halving.lean`). References that label leaf `x` by the bits of `x` compute
  the rows by halving: at each level they add neighbouring strings, and row `v j` is the sum
  of the odd neighbours at level `j`. After `j` levels entry `idx` is the sum of the block of
  `2 ^ j` leaves from `2 ^ j · idx` (`blockSum_succ`), and the odd blocks hold the leaves with
  bit `j` set (`sum_blockSum_odd`), so the halving computes `voleV` with labels `leafLabel`.
  The verifier relabels the leaves by `x ↦ x ⊕ δ` and zeroes the hidden one, which computes
  `voleQ` (`voleV_xorPerm`). Numbers with XOR are read as vectors over `ZMod 2` by `natBits`.
- **Rounds** (`Vole/Rounds.lean`). A multi-round soundness bound for uniform challenges is a
  count over challenge tuples, taken one round at a time: if every first challenge outside a
  bad set `A` leaves at most `k` accepting second challenges, at most
  `|A| |β| + |α| k` pairs accept (`card_filter_prod_le_add`), that is
  `Pr[A] + k / |β|`; `card_filter_prod_le` and `card_filter_prod_le_right` are the cases
  without a bad set. A scheme chains its per-round bounds with these.
- **The proof** (`Vole/Protocol.lean`). The steps above, put together once, in the ideal-VOLE
  model: the prover commits to the bits `u e` of `τ` repetitions (after the corrections) and
  the tags `V`; the verifier's keys are `Q i = V i + Σ_e u e i • Δ_e` with blocks
  `Δ_e = ι e (x e)` of the key `x : ∀ e, X e` drawn last (the blocks may differ in
  size, as FAEST's trees of two depths do) and `Δ = Σ_e Δ_e` (`blockKeys`,
  `keySum`). The verifier draws a key `h` of a linear hash family over `F` (`hash h`, a
  matrix over `F`; `hashF`) and checks `hash h · Q = Ṽ + ũ • Δ` (`HashPasses`),
  draws `γ` and runs QuickSilver on the batched constraint `Σ_k γ_k f_k` against the prover's
  `d` coefficients, masked by `d - 1` linear forms of the keys as FAEST and SDitH mask it
  (`batch`, `QsPasses`; the masks are a polynomial of degree below `d` in `Δ`, `maskPoly`,
  so they leave QuickSilver's top coefficient alone). The extracted witness is the first repetition's
  bits. `accepts_honest` is completeness. Soundness is four counts, one per way through:
  inconsistent bits survive at most `n₀` keys of a family that maps each nonzero bit vector
  to zero for at most `n₀` keys (`CatchesNonzero`, `card_not_separates_le`; uniform matrices
  over the bits give `n₀ / |C| = |K|^-m`, `catchesNonzero_matrixHash`, and FAEST's
  polynomial-evaluation hash its own share) and a separating hash lets a `1 / k` share of keys through, for blocks of at least `k` values
  (`card_hashPasses_le`); a violated
  constraint vanishes after batching for a `|F|^-1` share of `γ` (`card_batch_eq_zero_le`)
  and otherwise passes QuickSilver for at most `d` keys when `x ↦ Δ` is injective
  (`card_qsPasses_le`). `Assay/MultiRound/Vole.lean` (on VCVio) packages this as a
  three-round `KnowledgeExtractionFamily` (`voleGames`) whose contexts record every message
  and challenge, proves the extensional round-by-round knowledge conditions with those
  shares as errors (`voleGames_extensionalConditions`), and applies the EUF-NMA bound of
  `Assay.MultiRound` to it (`prEvent_nmaExperiment_vole_le`).
- **Polynomial-evaluation hashes** (`Vole/PolynomialHash.lean`). FAEST's VOLE hash reads the
  first `N` entries of a vector as a polynomial `P` (leading coefficient first) and outputs,
  under the key `(sd, s₀, p)`, the rows `sd r · P(s₀) + P(pt p r) + x (N + r)` (`polyHash`,
  `hashF_polyHash`). It catches nonzero vectors (`catchesNonzero_polyHash`): a zero `P` leaves a
  nonzero mask row; otherwise a passing key has `s₀` among the at most `N - 1` roots or has
  `sd` fixed by `(s₀, p)`, a `(N - 1)/|F| + |F|^-m` share of uniform keys. The scheme hashes
  field elements that are lifts of the committed bits; `catchesNonzero_mul` turns a family over
  `F` into one over the bits, given a lift matrix that keeps nonzero bits nonzero; `packLift`,
  which keeps some bits and packs blocks of bits through a basis (the masks), is one
  (`hashF_packLift_ne_zero`). A scheme that decodes the key from uniform bytes keeps the bound
  when the decoding is a bijection (`catchesNonzero_comp_equiv`).
- **Affine extraction** (`Vole/AffineExtraction.lean`). The consistency check is a KOS check:
  it accepts the opening `(Δ, q)` when `A q = ṽ + Δ ũ`. The commitment need not be a VOLE: for
  any finite set `S` of openings with at most one `q` per `Δ` (the graph of whatever the
  commitment can be opened to), a hash `A` under which no three non-collinear openings of `S`
  have collinear images sends every `(ũ, ṽ)` to a line `q = v + Δ u` through all the passing
  openings (`exists_line_of_not_hashCollinear`), and at most `|S|³ · n` keys of a family that
  catches nonzero vectors with `n` exceptions are bad (`card_hashCollinear_le`). This is how a
  commitment whose openings are not affine in `Δ` (FAEST's CRT-generated masks) is reduced to a
  VOLE correlation.
- **The proof on a committed response** (`Vole/ResponseProtocol.lean`,
  `MultiRound/ResponseVole.lean`). The ideal-VOLE model assumes that the verifier's keys are
  `V + u Δ`. A real commitment binds the prover only to a partial response function
  `R : X → Option (Fin L → F)`, the opening at each key `x` (`Δ = ι x`), whatever its shape.
  After the hash check, unless the hash key is bad (`|X|³ n₀` of them), the openings that pass
  lie on the line `responseLine`, whose `u`, shifted by the prover's correction `δ` (sent with
  `ũ`, `ṽ`; FAEST's `d`), is the witness (`eq_responseLine`); a false witness survives the batching for a small share of keys and then at most `d` keys
  (`card_responseAccepts_le`). The batching vector is drawn from a family `bat : B → Fin c → F`
  that cancels each nonzero vector for at most `n_b` keys (`BatchesNonzero`): uniform vectors
  (`batchesNonzero_id`, `n_b = |F|^(c-1)`) or FAEST's ZK hash, whose vector
  `r₀ s^(c-1-j) + r₁ t^(c-1-j)` comes from a key `(r₀, r₁, s, t)` (`twoPointBatch`,
  `batchesNonzero_twoPointBatch`, about a `c / |F|` share; with an injective second-point map,
  `batchesNonzero_twoPointBatch_of_injective`, about `1/|F| + c²/(|F| |T|)`).
- **Reducing byte-level hash functions to the protocol's oracle** (`MultiRound/Padding.lean`,
  `RandomOracle/ExtraQueries.lean`, `RandomOracle/Routing.lean`). A scheme's verifier hashes
  byte strings with several hash functions; the bounds above are for the protocol's chained
  oracle. A reduction answers the forger's hash queries itself (`routeImpl`): it mirrors its
  answers and, at a fresh query that carries a round's message, asks the protocol's oracle at a
  point it builds from its state, and reads the answer back through a bijection. Every such
  point determines the query it was asked for, so it is fresh, and the run is a random-oracle
  run of the byte-level hash functions (`evalDist_routeImpl_run`). Two encodings of one message
  must reach distinct points, so each round's message is padded with the bytes of its hash input
  (`KnowledgeExtractionFamily.pad`, which keeps the round-by-round errors). An extractor that
  needs hash values the forger has not asked for gets them by extra queries before the query
  that needs them (`withExtra`), which change no output's law
  (`evalDist_run'_simulateQ_withExtra`) and multiply the query count by a constant
  (`isQueryBoundP_simulateQ_withExtra`).
  `responseGames` packages this as a `KnowledgeExtractionFamily 3`, so the multi-round
  Fiat–Shamir bounds apply (`prEvent_nmaExperiment_response_le`). The `|X|³` factor needs a hash
  that catches nonzero vectors with about `|F|^-m` exceptions: the polynomial hash with
  independent points has that (`catchesNonzero_polyHash_of_points`, counting points only for
  rows whose polynomial part is nonzero and has a root; with injective points
  `catchesNonzero_polyHash_of_injective` takes `B = (N - 1)^m`); a scheme proves its
  commitment binds to such an `R`. For a leaf commitment `u · s + x` keyed by a random `u`, at most
  `|R|²` keys let two inputs with different seeds `s` share a commitment
  (`card_affineHash_collision_le`).
- **Chosen-message game hops for a byte-level scheme** (`RandomOracle/ChosenMessage.lean`,
  `RandomOracle/Salt.lean`, `RandomOracle/SignerHop.lean`, `RandomOracle/Overlay.lean`,
  `RandomOracle/CacheCollision.lean`, `RandomOracle/Sampling.lean`,
  `RandomOracle/RetrySalt.lean`). The chosen-message experiment is one stateful run
  (`cmaExperiment`): hash queries from the random oracle's cache, signing queries by a signer on
  that cache (`unforgeableAdvantage_eq_cmaExperiment` for the scheme's own signer). It is the
  game of `RandomOracle/StatefulCma.lean` on the handler `hs.romImpl`: there the oracle queries
  go to any stateful handler (`cmaImplOn`, `cmaExperimentOn`), such as random-oracle caches
  beside an ideal cipher's table, and the signer swap holds for a measure of the handler's state
  that a hash query grows by at most one (`measureETVDist_cmaExperimentOn_le`). Three hops
  bring a scheme's signer down to a simulator that never sees the secret key. A uniform salt per
  signature makes the salted oracle private and fresh
  (`cmaExperiment_le_freshSaltSigner`). Signers close in total variation, up to a cost per
  cache entry, give close experiments (`cmaExperiment_le_of_signer_close`), which programs the
  challenges. A simulator that programs the random oracle (`progSigner`) is run by the forger
  against its own overlay of programmed points (`overlayForger`): the game is that forger's
  no-message game, plus the chance that the judge accepts after asking a programmed input
  (`signerGame_progSigner_le`). A scheme bounds that chance by a collision among the answers on
  the way to the programmed point (`prEvent_nodeCollision_le`, at most `q² ε`). The step from
  the scheme's signer to the simulator (zero knowledge) is the scheme's to prove or assume. A
  signer that retries fresh salts until its core accepts, at most `K` times
  (`retrySign`), reaches the programming simulator's experiment given only that its core is
  close to the simulator per signature (`cmaExperiment_retrySign_le`): its salted digests look fresh unless a salt repeats or hits
  the cache, its rejected digests become writes at hidden salts, and those matter only when a
  query asks one (a split state with an answer tape and a flag). The core's distance from the
  simulator is bounded once each attempt accepts with some chance and then draws from a fixed
  law: up to `K` attempts are within the chance that all `K` fail
  (`RandomOracle/RetryAccept.lean`, `measureETVDist_retryCore_le`). An attempt that returns a
  uniform solution of `f y = t`, for `f` with nonempty fibres of one size such as an affine map,
  accepts on the image and then returns a uniform input (`attemptStep_preimageAttempt`). For
  that step, a challenge oracle answers each query at a public input `z` with a fresh sample of
  `D z` (`RandomOracle/ChallengeOracle.lean`: `chalGame`, `chalAdvantage`, multi-query and
  adaptive). A signer that draws one sample of `D z` per signature (`samplingSigner`) is swapped
  for the same signer on `D'` at the cost of the challenge advantage of a named reduction that
  runs the whole game (`signerGame_le_chalAdvantage`), with no hybrid over the signatures.
  When the family uses the secret key, as an honest signer's draws do, the keyed challenge game
  draws the key pair and gives the adversary only the public key (`keyedChalGame`), and the
  signer finishing without the secret key (`keyedSamplingSigner`) is swapped at the cost of the
  keyed advantage of a reduction that never sees it (`signerGame_le_keyedChalAdvantage`). Its
  advantage is the quantity a many-sample decisional assumption on signatures makes small.
  Relaying challenges (`chalAdvantage_eq_chalRelay`) and chaining families
  (`prEvent_chalGame_le_sum`) move between generators, such as a generator's levels.
  For a GGM tree punctured at hidden leaves (`RandomOracle/KeyedTree.lean`), the view the
  signer reads (the keys just off the marked paths and part of the marked nodes' outputs) is
  close to the view with ideal outputs on the marked paths: the hybrids replace the marked
  nodes depth by depth, each step is the keyed generator's multi-key challenge
  (`RandomOracle/KeyedGenerator.lean`: `keyedReal`, `keyedIdeal`) through the named relay
  `treeRelay`, and the steps add up (`prEvent_chalGame_hybridView_le`). The tree's only
  obligation is that a marked node's ideal outputs give its children fresh keys.
- **A hash outside the game's cache** (`RandomOracle/TableOracle.lean`,
  `RandomOracle/DerivationOverlap.lean`, `RandomOracle/FreshDerivations.lean`,
  `RandomOracle/RepeatFlag.lean`, `RandomOracle/FreshTable.lean`,
  `RandomOracle/KeyedTreeShift.lean`). A scheme may evaluate a hash on a finite domain as a
  plain function. In the random-oracle model it is a uniform table, which a lazy oracle with
  private coins reproduces (`romImpl_run'_evalDistEq_table`), and the signer-swap game runs as one
  program in a world that holds the oracle (`worldRun`, `signerGame_table_evalDistEq`). When the
  signer reads some points through VCVio's secret encodings, the real derivation game and the
  ideal one (an independent table) differ only once an input is both derived and asked at its
  encoding (`prEvent_realImpl_le_or_overlap`). Derivations drawn afresh replace the ideal table up
  to a repeated derivation (`prEvent_idealImpl_le_freshImpl_add`), and the fresh game keeps only
  the derived inputs (`domainImpl`), so derived answers can move under any map that keeps the
  uniform law. Only signing raises the repeat flag in the signer-swap game
  (`prEvent_worldRun_repeat_le`, with VCVio's state-dependent slack), and the fresh game's judge
  is a table game again (`prEvent_domainImpl_judge_eq_table`). In a keyed tree's hybrid view, what
  an ideally drawn node shows can be changed by any map that keeps its outputs' law and the
  children's keys (`hybridView_mapAt_evalDistEq`).
- **Runs replayed from the cache** (`RandomOracle/CachedRun.lean`). A handler caches its answers
  when each answer is cached at its query and cached entries never change (`Caches`); the lazy
  random oracle does (`caches_randomOracle`), and two such handlers side by side cache in the
  pair of their caches (`Caches.parallelStateT`). A run against such a handler returns what the run
  with fixed answers agreeing with its final cache returns, and each query of that run is cached
  (`replay_of_mem_support_run`). A verifier written once with its hash calls as queries is then,
  on an accepting run in the random-oracle model, the deterministic verifier on the hash functions
  read from the final cache.
- **The ideal cipher** (`RandomOracle/IdealCipher.lean`). Independent uniform permutations of
  the blocks, one per key, with forward and inverse queries, sampled lazily: the state keeps each
  key's edges, with distinct inputs and outputs, and a fresh query draws a uniform block that no
  edge of its key uses (`IdealCipher.impl`). The edges form a cache in which the handler caches
  its answers (`caches_impl`), so runs against it replay from the final table, and a fresh answer
  lands in a set `T` with probability at most `|T| / (|B| - n)` (`prEvent_impl_mem_le`), which
  VCVio's hazard bound sums over a query-bounded run.
- **Commuting handlers** (`RandomOracle/Commuting.lean`, `RandomOracle/IdealCipherCommutes.lean`).
  A stateful handler commutes when two queries in either order give their answers and the final
  state one joint law (`Commutes`). The lazy random oracle commutes, and so does the ideal cipher
  once each key's edges are read as a partial injection (`commutes_implFn`; the list cipher maps
  onto it, `map_step_run`). Against a commuting handler, extra computations run before each query
  (`withExtraState`) leave the law of the output unchanged
  (`Commutes.evalDist_run'_simulateQ_withExtraState`), so a reduction can fix values, such as the
  cipher calls behind a commitment, before its adversary would.
- **The ideal cipher split by keys, and against a random function**
  (`RandomOracle/IdealCipherSplit.lean`, `RandomOracle/IdealCipherSwitch.lean`). A query reads and
  writes its own key's edges only (`step_eq_edgeStep`), so a program with public and private
  queries can answer the private ones from a table of its own: the two tables, merged key by key,
  are the cipher's one table until some key has edges in both
  (`prEvent_sharedImpl_le_splitImpl`). Forward queries to a fresh table draw uniform unused
  blocks; coupled with a random function's uniform blocks, they agree unless the random function
  answers two plaintexts at one key alike (`prEvent_fwdImpl_le_romImpl`), which `q` forward
  queries do with probability at most `q² / |B|` (`prEvent_fwdCollision_le`). A seed tree whose
  hidden keys nobody else queries then expands to independent uniform blocks.
  Both hold beside any other stateful handler combined with the cipher by `parallelStateT`
  (`RandomOracle/IdealCipherBeside.lean`), as in an experiment that also answers random oracles:
  the other handler's queries are answered alike and leave the tables alone, and the random
  function's collisions are bounded by VCVio's hazard bound (`prEvent_beside_fwdCollision_le`).
- **Games coupled until a bad state, inlined signers and keys behind handles**
  (`RandomOracle/CmaUntilBad.lean`, `RandomOracle/CmaInline.lean`,
  `RandomOracle/WriteOnlyDraws.lean`, `RandomOracle/KeyHandles.lean`). Two chosen-message games
  on handlers with different states, coupled query by query by a relation until the first state
  turns bad, win alike up to the bad event (`prEvent_cmaExperimentOn_le_add_bad`). A signer that
  runs a program against a handler on the game's state can be inlined, so the whole game is one
  run with one query budget (`run_simulateQ_cmaImplOn_inline`, `isQueryBoundP_inlineGame`), and
  single-run bounds such as VCVio's hazard bound apply to it. A signer that keys a random function
  with secret keys can ask for them by handle (`handleSpec`): answered by value the handles read
  their keys, answered by handle the keys are drawn and only recorded, and the two agree until two
  keys coincide or a handle is misused (`relTriple_handleImpl_valueImpl`). Recorded draws that
  nothing reads can be made after the run (`run_simulateQ_recordDrawsImpl_evalDistEq`), where
  their collisions and hits on a fixed set are bounded directly (`prEvent_mapM_not_nodup_le`,
  `prEvent_mapM_exists_mem_le`). The random function by key stands for a fresh ideal cipher's
  forward queries until it answers two points of one key alike
  (`relTriple_valueImpl_valueIdealImpl`, `prEvent_fwdCollision_le_of_step`). A program whose
  random-oracle queries all lie in a region with no cached entry, such as a signer asking the
  function only at handles it has just created, runs as from the empty cache, its entries added to
  the initial cache afterwards (`run_simulateQ_randomOracle_eq_map_empty`, also beside another
  handler, `RandomOracle/FreshRegion.lean`): its answers are a fresh random function, independent
  of every earlier query.
- **Queries that commute in pairs** (`RandomOracle/CommutingOn.lean`). A handler commutes on a
  relation `C` when every related pair of queries commutes (`CommutesOn`); two computations whose
  queries lie in `P` and `Q`, with `C` on `P × Q`, then commute in distribution
  (`CommutesOn.simulateQ_run_bind_simulateQ_run_swap`). The random oracle with some points
  resampled (each answer a fresh draw written over the cache, as a programming signer does)
  commutes unless both queries ask one resampled point (`commutesOn_resampleOracle`), and a cache
  write carries every query away from its entry (`carriesOn_resampleOracle_cacheQuery`,
  `CarriesOn.map_run_simulateQ`), so a signer can ask its later challenges before its commitment.
- **A trace of the fresh queries** (`RandomOracle/TracedRun.lean`). `traced impl rec` records the
  queries that `rec` selects, with their answers and in order, beside the handler's state; it keeps
  a handler caching and records at most the program's query bound. Read as a graph game
  (`NodeFlag`: an answer whose node was already a node of an earlier query, or of its own), it is
  won with probability at most `k q² ε` when each fresh answer lands in a set `W` of nodes with
  probability at most `|W| · ε` (`prEvent_nodeFlag_le`), a hypothesis stated through an invariant
  on the handler's own state, so that it covers the ideal cipher's non-uniform answers.
- **State growth from a query bound** (`RandomOracle/RunGrowth.lean`). A run against a stateful
  handler changes the state only through its queries: if each query satisfying `P` raises a
  measure of the state by at most one and the others not at all, a run with at most `q` such
  queries raises it by at most `q` (`le_add_of_mem_support_run_of_isQueryBoundP`), which bounds
  the cache entries a signer adds for the slack of the signer swap in
  `RandomOracle/StatefulCma.lean`; and a property kept by every query outside `P` survives a run
  with none in `P` (`of_mem_support_run_of_isQueryBoundP_zero`).
- **A router beside a side oracle** (`RandomOracle/RoutingSide.lean`). The router of
  `RandomOracle/Routing.lean` beside a stateful handler for a third family of oracles, with an
  observer that writes each fresh hash answer into the side state, so that one trace holds the
  answers of both; read back through its mirror and side state, its run is a run of the reference
  handler (`evalDist_routeSideImpl_run`).
- **Supporting lemmas.** `RandomOracle/LogTriple.lean` composes triples for programs that keep a
  log while they query a stateful handler; `RandomOracle/EqualFibres.lean` shows that a parse with
  fibres of one size keeps the uniform law; `MultiRound/Reparse.lean` gives a protocol raw
  challenges, parsed by the verifier, and statements read through a map, with the same
  round-by-round errors.
- **Embedding a target at a guessed query** (`RandomOracle/Embed.lean`). A forger whose output
  `(x, b)` wins against the oracle's value at `x` (a hash-and-sign forgery: a message and salt,
  and a preimage of their digest) becomes a solver for a uniform target `y`: the reduction numbers
  the fresh random-oracle points, guesses the number `i` of the point `x` among the `q + 1`
  queries of the forger and a final query at `x`, and answers point number `i` by `y`
  (`embedImpl`, `embedReduction`). Drawing `y` before the run has the law of the lazy oracle
  (`evalDist_bind_run_simulateQ_embedImpl`), and without embedding the numbered oracle is VCVio's
  `romImpl` (`map_run_simulateQ_embedImpl_none`), so the forger's probability is exactly
  `q + 1` times the reduction's (`prEvent_romImpl_withFinal_eq`).

A scheme fits the generic proof by giving its field, its blocks `ι` (the leaf labels read
through its basis) and its constraint polynomials, and by proving that its reference
verifier accepts only when `Accepts` holds and its relation follows from `Satisfies`. What
remains for a full VOLE-in-the-head bound: zero knowledge from the masking values, the
binding of the seed commitments (the ideal-VOLE model takes the committed bits as given), and
the scheme's refinement proof above.

## 6. Binary fields

`Assay.BinaryField` is the arithmetic of `F_2[x] / (x^bits + low)` that the schemes compute
with: AES's `F_{2^8}` and the `F_{2^λ}` of FAEST and SDitH. Elements are natural numbers
(bit `i` the coefficient of `x^i`), encoded little-endian in bytes.

- **Executable** (`BinaryField/Basic.lean`, no Mathlib, so a test executable can use it): the
  carry-less product four bits at a time, reduction by folding the bits above `bits` with the
  modulus (a fuelled recursion), multiplication, powers and inverses, and the byte encodings.
- **Its meaning** (`BinaryField/Algebra.lean`). `toPoly` reads a number as a polynomial over
  `F₂`; XOR is addition, the carry-less product is the polynomial product (`toPoly_clmul`),
  reduction is `%ₘ modulus`, and `mul` is multiplication in `AdjoinRoot modulus`
  (`elem_mul`), `pow` is exponentiation (`elem_pow`), and with an irreducible modulus `inv`
  inverts every nonzero element (`elem_mul_inv`, by `x^(q-1) = 1`). The numbers below `2^bits` are exactly its elements (`elem_bijective`), and
  with an irreducible modulus it is `GaloisField 2 bits`. Irreducibility is Rabin's test,
  with `x^(2^bits) = x` checked by repeated squaring and one Bézout certificate per proper
  divisor of `bits`, all evaluated by the kernel (`irreducible_modulus_of`); the divisors
  `bits / p` for primes `p` suffice (`irreducible_modulus_of_primes`), and long squarings are
  checked through checkpoints, one link per declaration (`squareIter_chain`), which bounds the
  kernel's memory.
- **The fields in use** (`BinaryField/Moduli.lean`): `field4` (`x^4 + x + 1`, the `GF(16)` of
  UOV and MAYO), `field8` (`x^8 + x^4 + x^3 + x + 1`, also UOV's `GF(256)`),
  `field128` and `field192` (`x^λ + x^7 + x^2 + x + 1`) and `field256`
  (`x^256 + x^10 + x^5 + x^2 + 1`), and the fields `F_{2^{3λ}}` of FAEST's leaf commitments,
  `field384` (`x^384 + x^12 + x^3 + x^2 + 1`), `field576` (`x^576 + x^13 + x^4 + x^3 + 1`) and
  `field768` (`x^768 + x^19 + x^17 + x^4 + 1`), each with its modulus proved irreducible. The
  wide fields' check is the slowest module (about six minutes).
- **Words and arrays** (`BinaryField/Words.lean`): what the core operations of executable bit
  code do. Shifts distribute over XOR of `UInt64` words, `w &&& 1 == 1` reads bit `0`, and the
  low word of a XOR of naturals is the XOR of the low words; an array built by appending
  `A 0, …, A (n-1)` has entry `d` of `A i` at offset `Σ_{t<i} |A t| + d`. Scheme models use
  these to prove what their word-level helpers compute.
- **Horner's rule** (`BinaryField/Horner.lean`): `hornerFold F n s xs k` evaluates, in lanes
  `0, …, n - 1` at once, the polynomial with coefficients `x_0, …, x_k` (leading first) at the
  lane's point `s_j`, as universal hashes compute it; `hornerFold_spec` says lane `j` holds
  `Σ_{i ≤ k} x_i s_j^(k-i)`, and on inputs below `2^bits` every lane stays below `2^bits`
  (`hornerFold_lt`).
- **Byte encodings** (`BinaryField/Bytes.lean`): bit `i` of `ofLE b` is bit `i % 8` of byte
  `i / 8`, so `ofLE b < 2^(8 · size)`; on strings of length `n`, `ofLE` and `toLE · n` are inverse
  bijections with the numbers below `2^(8n)` (`byteStringEquivFin`), and a string of length
  `m + n` is a pair of strings (`byteStringAppendEquiv`). Scheme models count challenges read
  from uniform bytes through these.

## 6b. Multivariate quadratic systems

`Assay.Multivariate` is the algebra that the oil-and-vinegar signatures (UOV, MAYO, and later
QR-UOV and SNOVA) share, over any commutative ring, on Mathlib alone.

- **Quadratic systems** (`Multivariate/Quadratic.lean`). A system is one matrix per output
  coordinate, `P(x)ₖ = xᵀ Aₖ x`; its polar form `P'(x, y)ₖ = xᵀ (Aₖ + Aₖᵀ) y` is bilinear and
  `P(x + y) = P(x) + P(y) + P'(x, y)`. An oil space is a subspace on which `P` vanishes; then
  `P'` vanishes on pairs of oil vectors, and `P(x + o) = P(x) + P'(x, o)`, linear in `o`. So a
  preimage of `t` is found by fixing a vinegar point `v` and solving the linear system
  `P'(v, o) = t - P(v)` over the oil space (`eval_add_of_polar`). References store a form by
  its upper-triangular matrix (`upper`), which defines the same form.
- **UOV's compact keys** (`Multivariate/OilVinegar.lean`). With `v` vinegar and `o` oil
  variables, the secret `O : Matrix v o F` has oil space `{(O y, y)}`. The public system is,
  per coordinate, `[[P₁, P₂], [0, P₃]]` with `P₃ = upper(Oᵀ P₁ O + Oᵀ P₂)`; at `(O y, y)` its
  value is `c + c` for `c = (Oy)ᵀ P₁ (Oy) + (Oy)ᵀ P₂ y`, zero in characteristic two
  (`publicSystem_vanishesOn`). Signing fixes the vinegar vector `x_v` and solves
  `(x_vᵀ Sₖ) y = tₖ - x_vᵀ P₁ₖ x_v` with `Sₖ = (P₁ₖ + P₁ₖᵀ) O + P₂ₖ`; the signature
  `(x_v + O y, y)` is then a preimage of `t` (`eval_signature_eq`); block by block, the three
  terms of `[[P₁ₖ, P₂ₖ], [0, P₃ₖ]]` at the signature sum to `tₖ` when `y` solves
  `(x_vᵀ Sₖ) y = x_vᵀ P₁ₖ x_v + tₖ` (`eval_signature_blocks_eq`). This is exactly the
  computation of the UOV reference's `ov_sign`; the byte-level bridge belongs to the scheme
  model.
- **MAYO's whipped map** (`Multivariate/Whipped.lean`). MAYO evaluates the public system at
  `k` points and mixes the values by linear maps `E i j` of the output space:
  `P*(s) = Σ_{i ≤ j} E i j (u i j)`, `u i i = P(sᵢ)`, `u i j = P'(sᵢ, sⱼ)` (`whippedEval`),
  plus round 3's linear term `Σᵢ e i (Λ sᵢ)` (`linearTerm`). At signature points
  `sᵢ = (vᵢ + O xᵢ, xᵢ)`, in characteristic two, the oil-oil parts vanish, so the value is the
  value at the vinegar points `(vᵢ, 0)` plus `whippedOilPart`, linear in the `xᵢ`, plus
  `Σᵢ e i (Λ (O xᵢ, xᵢ))` (`whippedEval_signature`, `linearTerm_signature`); oil parts solving
  that linear system give a preimage of `t` (`whippedEval_add_linearTerm_signature_eq`). For
  symmetric `E` (MAYO's), `whippedOilPart` is the full double sum `Σ_{i,j} E i j (vⱼᵀ Sₖ xᵢ)ₖ`
  (`whippedOilPart_eq_sum`), the columns of the reference's system `A`.

## 6a. Lattice-based encryption

`Assay.Lattice` is the noise theory that LWE-based encryption schemes share, in the order of
the plan in `docs/planning/PLAN_2026-12_LATTICE_FHE.md`: LWE first, then modulus and key
switching, gadget decomposition, RLWE and RGSW, and blind rotation, which together give the
correctness of FHEW/TFHE bootstrapping. It imports only Mathlib. Scheme models (OpenFHE's
first) prove their executable code equal to these definitions and test it differentially
against the library.

- **LWE ciphertexts** (`Lattice/Lwe.lean`). A ciphertext is a pair `(a, b)` in
  `(ZMod q)^n × ZMod q`, a product of additive groups, so sums, negation and scalar
  multiples are componentwise. Its phase under the secret `s` is `b - ⟨a, s⟩`, a
  `ZMod q`-linear map (`phaseLinear`): every homomorphic operation that is linear in the
  ciphertexts acts on phases the same way (`phaseOf_add`, `phaseOf_smul`), and the NOT gate
  `(-a, μ - b)` sends the phase `x` to `μ - x` (`phaseOf_negAdd`). An encryption with mask `a`,
  plaintext `μ` and noise `e` has phase `μ + e` (`phaseOf_encrypt`).
- **Slots and decryption.** A message `m < p` is encoded as `m ⌊q/p⌋`, and decryption adds half
  a slot, `⌊q/(2p)⌋`, and returns `⌊p · x / q⌋` on the representative `x ∈ [0, q)`, as OpenFHE's
  FHEW code does. When `p` does not divide `q`, the slot of `m` lies `m (q mod p) / p` below
  its ideal centre. `decode_encode_add` proves decryption correct for noise `e` with
  `p (|e| + 1) + (p - 1)(q mod p) ≤ p ⌊q/(2p)⌋`, a sufficient condition that charges the
  truncation at its worst message `p - 1`; for `p ∣ q` it is the usual `|e| < ⌊q/(2p)⌋`
  (`decode_encode_add_of_dvd`). A sum of encodings that passes `p` slots wraps with a
  correction of `q mod p` per wrap (`natCast_mul_div_eq`), which is exact when `p ∣ q`.
- **Moduli and digits** (`Lattice/Modulus.lean`). Libraries choose an NTT-friendly prime by
  searching down from `2^bits` in steps of `m = 2N`. `IsLastPrime bits m Q` is what the search
  returns with an exact primality test; `not_prime_of_candidates` reduces "no prime in between"
  to the finitely many values `Q + m j`, so a scheme model proves it per parameter set with
  `norm_num`. `digitCount x B` is the number of base-`B` digits of the values below `x`, and
  `le_pow_digitCount` the cover `x ≤ B ^ digitCount x B` that decompositions need.
- **Modulus switching** (`Lattice/Switching.lean`). A coordinate `x` modulo `Q` may become any
  `y` modulo `q` with an integer lift `k` such that `|Q k - q x| ≤ Q/2` (`IsRounding`). This
  covers the nearest-integer rounding (`roundTo`, ties upwards) and the other neighbour at an
  exact tie, which is how OpenFHE balances the rounding error of its key-independent tie rule.
  With an integer secret `s`, a phase `φ` becomes a phase `r` with
  `2 |Q r - q φ| ≤ Q (1 + ∑ |s i|)` (`phaseOf_of_isRounding`): one half step for the body and
  one per mask coordinate, weighted by the secret. The statement is about integers, so it
  holds for every representative of the phase the caller chooses, typically the centred noise.
- **Key switching.** The mask coordinates `a i < q ≤ B^d` are written with `d` digits in base
  `B` (`digit`, `sum_digit_mul_pow`). The key row `K i k j` encrypts `j B^k z i` under `s` with
  an error; subtracting the rows the digits select from `(0, b)` gives a phase under `s` equal
  to the input's phase under `z` minus the selected errors (`phaseOf_keySwitch`). The theorem
  is an equation, so a distributional bound on the errors becomes a bound on the output noise
  without further algebra. A digit `0` selects a row of phase `0` (OpenFHE stores none).
- **Gadget decomposition** (`Lattice/Gadget.lean`). RGSW external products decompose a
  coefficient into signed digits in a base `g`. The excess-`H` construction adds the bias
  `H = ∑_{k<D} (g/2) g^k` to a representative `t`, reads the base-`g` windows of `w = t + H`
  (the top one keeping every higher digit, so no carry is lost) and subtracts `g/2` from each
  (`signedDigit`); the digits recompose `t` exactly (`sum_signedDigit`). Approximate
  decomposition drops the lowest digit, and then the kept digits recompose `t - d_0`
  (`sum_signedDigit_drop`, `gadget_approx` modulo `Q`): the error is the dropped digit itself,
  in `[-g/2, g - g/2)` (`signedDigit_bounds`). Below the top every digit has that range; the
  top digit is bounded by the size of `w` (`signedDigit_top_lt`).
- **RLWE** (`Lattice/Rlwe.lean`). The ring is `AdjoinRoot (X^n + 1)` (`Negacyclic R n`), which
  is definitionally VCVio's `NegacyclicQuotient R n`: theorems here apply to VCVio's ring and
  its executable backends without a conversion, while the layer still imports only Mathlib.
  Coefficients are coordinates in the basis `1, X, …, X^(n-1)` (Mathlib's power basis,
  reindexed by `natDegree (X^n + 1) = n`), and `coeffs_mul` is the negacyclic product rule
  stated with `i + j = k` and `i + j = k + n` rather than `mod n`, so that index arithmetic
  stays linear. Monomial rotation multiplies the phase by `X^m` (`phaseOf_rotate`). Sample
  extraction uses OpenFHE's mask layout (`extractMask`), and `phaseOf_sampleExtract` says the
  extracted LWE ciphertext's phase under the coefficient vector of `s` is coefficient `k` of
  the RLWE phase, exactly, so noise bounds on RLWE coefficients carry over.
- **RGSW** (`Lattice/Rgsw.lean`). An RGSW ciphertext is two families of RLWE rows over digit
  positions `ι`: `Encrypts s m g e₀ e₁` says the mask rows have phase `e₀ k - m g_k s` and the
  body rows `e₁ k + m g_k` (the gadget multiple added to the mask or to the body, as OpenFHE's
  `RGSWEncrypt` does). The external product takes digits as arguments, with the hypotheses
  `∑ a_k g_k = a - δ_a` and `∑ b_k g_k = b - δ_b`, so exact and approximate decompositions are
  the same theorem (approximate: the index set without the dropped digit, `δ` that digit).
  `phaseOf_extProd` is an equation: `m · phase + ∑ (a_k e₀ k + b_k e₁ k) - m (δ_b - δ_a s)`;
  bounds on norms come from bounds on the digits and errors without further algebra.
  `sum_mul_algebraMap_eq` turns per-coefficient digit equations (as `gadget_approx` gives,
  with constant gadget values) into the ring equation the theorem needs.
- **Blind rotation** (`Lattice/BlindRotation.lean`). Rotations are integer powers of `X`
  (`rootZPow`, through `X^(2n) = 1`), so products of rotations add their exponents
  (`prod_rootZPow`). A ternary step (`ternaryStep`) adds `(X^x - 1)` and `(X^(-x) - 1)` times the
  external products with keys encrypting `[s = 1]` and `[s = -1]`; `ternary_factor` and
  `phaseOf_extProd` make its phase `X^(x s)` times the accumulator's plus `ternaryNoise`, exactly
  (`phaseOf_ternaryStep`). `phaseOf_stepChain` composes any steps of the form `μ_k φ + e_k`, with
  each noise term evaluated at the ciphertext its step saw, so the digits may depend on the
  accumulator; `phaseOf_blindRotate` specialises it to rotations. Coefficient `0` of `X^m t` is
  `rotatedConstant t m`, and `decode_sampleExtract_blindRotate` combines extraction with
  `decode_encode_add`: under its threshold, the bootstrapped sample decrypts to the message the
  test polynomial holds at the rotation.
- **Coefficient bounds** (`Lattice/CoeffBound.lean`). Noise is measured by the centred
  representative `ZMod.valMinAbs` of each coefficient: `CoeffBound f B` says each is at most `B`
  in absolute value. Mathlib's `natAbs_valMinAbs_add_le` gives subadditivity, and
  `natAbs_valMinAbs_mul_le` the same for products. Multiplying by `X` permutes the coefficients up
  to sign (`coeffs_root_mul`), so every rotation keeps a bound, and a product, written as
  `∑ f_i X^i g`, is bounded by `n B C` (`CoeffBound.mul`). On these, the noise terms of the exact
  theorems above get bounds: the external product's `∑ (da e₀ + db e₁)` by `2 |t| n D E`
  (`coeffBound_extProdNoise`), `ternaryNoise` by four times that plus the decomposition error
  `Δ + n Δ S` (`coeffBound_ternaryNoise`), and the blind rotation's rotated sum by the sum of the
  steps' bounds (`coeffBound_blindRotateNoise`). The bounds are worst-case; a failure-probability
  bound for random digits is separate.
- **Automorphisms** (`Lattice/Automorphism.lean`). For odd `g`, `X^g` is a root of `X^n + 1`, so
  `AdjoinRoot.liftAlgHom` gives the algebra map `aut g` with `X ↦ X^g`; it sends `X^k` to
  `X^(k g)` (also for integer `k`, through `rootZPow`) and `aut g ∘ aut h = aut (h g)`. Coefficient
  `k` of `aut g f` is the signed sum of the `f_i` with `i g ≡ k (mod n)` (`coeffs_aut`); for `g`
  coprime to `n` at most one `i` qualifies, so bounds are kept (`CoeffBound.aut`). On a ciphertext
  the phase under `s` becomes `aut g` of the phase, under `aut g s` (`phaseOf_aut`). Key switching
  is stated for any gadget: rows with phases `e_r - s' g_r` under `s` and digits with
  `∑ d_r g_r = a + δ` give `(0, b) + ∑ d_r • row_r` the phase of `(a, b)` under `s'`, minus
  `s' δ`, plus `∑ d_r e_r` (`phaseOf_switchKey`). After an automorphism this is
  `aut g φ + (∑ d_r e_r - aut g s · δ)` (`phaseOf_autSwitch`), the step of the LMKCDEY
  accumulator, with noise at most `|t| n D E + n S Δ` (`coeffBound_autSwitchNoise`). The map
  depends only on `g mod 2n` (`aut_eq_of_mod`), and `autOf` extends it to every `g` (the identity
  for even `g`), so a schedule's composed automorphism is `autOf` of the product of its exponents
  (`autOf_autOf`). Modulo `2^(k+2)`, `5` has order `2^k`, and every odd residue is `±5^j`
  (`exists_five_pow_of_odd`, from the order of `5` among the units modulo `2^(k+2)`): the
  decomposition behind LMKCDEY's discrete-log table.
- **Residue number systems** (`Lattice/Rns.lean`). An integer modulo `Q = ∏ qᵢ`, for pairwise
  coprime `qᵢ > 0`, is held as its residues `xᵢ = x mod qᵢ`. With `q̂ᵢ = ∏_{j ≠ i} qⱼ` and
  `q̂ᵢ⁻¹` its inverse modulo `qᵢ` (from `ZMod`), the CRT sum `S = ∑ [xᵢ q̂ᵢ⁻¹]_{qᵢ} q̂ᵢ` is
  `x` modulo every `qᵢ` and hence modulo `Q` (`fastBConv_modEq_modulus`), so `S mod Q` recovers
  `x mod Q` (`reconstruct_residues`). Fast basis extension reduces `S` modulo another basis
  without reducing it modulo `Q`; each term lies in `[0, Q)`, so `S = [x]_Q + u Q` with
  `0 ≤ u < k` (`fastBConv_residues`), one `u` for every new modulus (`extend_residues`): the
  overshoot that BEHZ corrects with an extra modulus and HPS with a floating-point estimate of
  `u`. Rescaling by the last modulus, `(xᵢ - x_k) q_k⁻¹ mod qᵢ`, gives the residues of
  `⌊x / q_k⌋` (`rescale_residues`); rounding is the same on `x + ⌊q_k / 2⌋`. The statements are
  on integers; on polynomials they apply coefficient by coefficient. BGV's modulus reduction adds
  `t δ` with `δ = [x_k (-t⁻¹)]_{q_k}`, centred as OpenFHE takes it, before dividing, so that the
  quotient is exact (`dvd_add_mul_modReduceCorrection`) and keeps `x` modulo `t` up to the factor
  `q_k⁻¹` (`add_mul_modReduceCorrection_modEq`, `mul_modReduceQuotient_modEq`); `modReduce_residues`
  computes it residue by residue. Exact basis switching (Halevi, Polyakov and Shoup) subtracts
  the rounded overshoot instead: `S / Q = ∑ [xᵢ q̂ᵢ⁻¹]_{qᵢ} / qᵢ` (`roundCount_eq_floor`), and
  for `-Q ≤ 2 x < Q`, `S - ⌊S / Q + 1/2⌋ Q` is `x` itself (`fastBConv_sub_roundCount`), so
  reducing it modulo another basis gives the residues of the centred `x`
  (`switchBasis_residues`). Implementations compute the sum of fractions in floating point.
- **BGV** (`Lattice/Bgv.lean`). The message `m` modulo `t` sits in the phase `m + t e`; a
  coefficient whose integer value `m + t e` satisfies `2 |m + t e| < Q` has that value as its
  centred representative, which is `m` modulo `t` (`decode_centred`). The tensor product
  `(b b', a b' + a' b, a a')` has the degree-2 phase `d₀ - d₁ s + d₂ s²` equal to the product
  of the phases (`phaseDeg2_tensor`), and relinearization, `(d₁, d₀)` plus a key switch with rows
  for `s²` and digits recomposing `-d₂ + δ`, keeps that phase up to `-s² δ + ∑ d_r e_r`
  (`phaseOf_relinearize`, from `phaseOf_switchKey`).
- **BFV** (`Lattice/Bfv.lean`). The message `m` modulo `t` sits in the phase `⌊Q m / t⌋ + e`;
  decryption rounds `t x / Q` half up, `scaleRound Q t x = ⌊(2 t x + Q) / (2 Q)⌋`, which on
  `⌊Q m / t⌋ + e + k Q` with `2 (t |e| + t) ≤ Q` is `m + t k` (`scaleRound_delta_add`), so `m`
  modulo `t` (`decode_scaleRound`). In RNS (Halevi, Polyakov and Shoup) write
  `t [q̂ᵢ⁻¹]_{qᵢ} = Iᵢ qᵢ + Fᵢ`; then the rounding of `t [x]_Q / Q` is
  `∑ xᵢ Iᵢ + ⌊∑ xᵢ Fᵢ / qᵢ + 1/2⌋` modulo `t` (`scaleRound_hps`), because the unreduced CRT sum
  `∑ xᵢ [q̂ᵢ⁻¹]_{qᵢ} q̂ᵢ` is `[x]_Q + v Q` and `t v` vanishes modulo `t`. The fractional sum is
  exact here; implementations compute it in floating point, so a model of one copies its
  rounding. Multiplication scales a tensor product by `t / Q` into a second basis `r` before
  switching back: with residues of `x` modulo `q` and `r`, `ŝ` the cofactors in the joint basis
  and `t R [ŝᵢ⁻¹]_{qᵢ} = Iᵢ qᵢ + Fᵢ`, the rounding of `t x / Q` is
  `∑ xᵢ Iᵢ + x_{rⱼ} Oⱼ + ⌊∑ xᵢ Fᵢ / qᵢ + 1/2⌋` modulo `rⱼ`, with
  `Oⱼ = t (R / rⱼ) [ŝ_{rⱼ}⁻¹]_{rⱼ}` (`scaleRound_hpsBasis`): the terms of the other `r_l` and the
  multiple `t R v` of the overshoot vanish modulo `rⱼ`.
- **CKKS** (`Lattice/Ckks.lean`). A plaintext `m ∈ ℤ[X]/(X^n + 1)` carries the complex numbers
  `m(ζⱼ) / Δ` for roots `ζⱼ` of `X^n + 1` and the scaling factor `Δ`. Evaluation at a root is a
  ring homomorphism to `ℂ` (`evalAt`, the sum of the coefficients times the powers of `ζ`,
  `evalAt_eq_sum`), so slots add and multiply with the plaintexts. On the unit circle a slot is
  at most the sum of the coefficients' sizes (`norm_evalAt_le`): a phase `Δ m + e` with
  coefficients of `e` at most `B` decodes within `n B / Δ` of `m`'s slots
  (`norm_evalAt_le_of_coeffs`), and encoding, which rounds the coefficients of `Δ v` for the
  inverse embedding `v` of the input, is off by at most `n / 2` before scaling back
  (`norm_evalAt_sub_le`). These are worst-case bounds; the canonical-embedding error is usually
  near `√n` times the coefficient size. Rescaling divides by the last modulus rounding to the
  nearest integer: `roundDiv x L = (x - [x]_L) / L` with the centred residue, computed residue
  by residue as `(xᵢ - [x_k]_{q_k}) q_k⁻¹` (`rescaleRound_residues`); it rounds from `q L` to
  `q` (`isRounding_roundDiv`), so through sample extraction and the LWE bound each phase
  coefficient `φ` becomes `r` with `2 |L r - φ| ≤ L (1 + ∑ |sᵢ|)`
  (`coeffs_phaseOf_of_isRounding`).

## 7. The problem library

`Assay.Problems` (on VCVio) states the hardness assumptions of the modelled
schemes as search problems on their key distributions, and proves the
reductions between them. The deterministic definitions they use live in
`Assay.Hardness`, which builds without VCVio.

- **Problems as `GenerableRelation`s.** A problem is a VCVio
  `GenerableRelation`: a computation drawing an instance with a witness, and
  the relation an answer must satisfy. `hardRelationExperiment hr adv` runs a
  solver on a drawn instance. No problem is assumed hard: a theorem names the
  solver whose success bounds an adversary's, and reading it as security is
  the assumption that the problem is hard on that distribution.
- **Reduction by instance translation** (`Problem/Basic.lean`):
  `hardRelationExperiment_le_translateSolver` turns a solver of one problem
  into a solver of another when instances translate with the right
  distribution and answers translate back. Scheme repositories use it to
  move a signature's key-recovery problem onto a problem stated here.
- **Monomial code equivalence** (`Problem/CodeEquivalence.lean`):
  `mceGenerable base nf hnf` draws `M₀ ← base` and a uniform monomial map
  `g`, and publishes `(M₀, nf (g • M₀))` for a normal form `nf` that keeps
  the code. The normal form is part of the problem: with `nf = id` the
  columns reveal `g`. `exists_mceRel_iff`: an instance has a solution exactly
  when its codes are monomially equivalent.
- **Syndrome decoding** (`Hardness/SyndromeDecoding.lean`,
  `Problem/SyndromeDecoding.lean`): SD (`x` of weight `w` with `H x = y`)
  and regular SD (one nonzero position in each of `w` blocks of `m`), on a
  matrix distribution `μ`. `sdReduction_bound`: if `μ` is invariant under
  column permutations, an RSD solver gives an SD solver (`sdReduction`:
  permute the columns at random, solve, permute back) losing a factor
  `C(w m, w) / m^w`. The counting is `card_regular_mul_choose` (regular
  vectors are a fraction `m^w / C(w m, w)` of the weight-`w` vectors) and
  `card_perm_regular_mul_choose` (a random permutation makes a weight-`w`
  support regular with that probability). This is Theorem 5.1 of the SDitH
  specification with the same number of parity checks on both sides; the
  specification's own version drops rows (next item). A systematic-form `H = [I | H']`, as in SDitH, is not
  permutation-invariant, so the bound applies to SD with uniform `H`;
  `Problem/Systematic.lean` closes that gap. Multiplying an instance on the
  left by an invertible matrix keeps its solutions, so `systematicReduction`
  brings a uniform `H` with invertible left block `L` to `(L⁻¹ H, L⁻¹ y)`,
  whose matrix is `[I | L⁻¹ R]` with `L⁻¹ R` again uniform
  (`sum_systematize`). Hence `rsdGenerable_systematic_bound`: RSD on
  systematic `H` is at least as hard as RSD on uniform `H` (a solver for
  systematic matrices solves uniform ones), up to the probability
  `p = ∏_{i < c} (1 - q^{i - c})` that `L` is invertible (`card_isUnit_det`;
  about `0.289` over `F₂`), and `sdReduction_systematic_bound`: SD on uniform
  `H` reduces to RSD on systematic `H`, losing `C(w m, w) / m^w · 1 / p`.
- **Truncated instances** (`Problem/Truncation.lean`): Theorem 5.1 of the
  SDitH specification reduces SD with `c + r` rows (at the Gilbert–Varshamov
  bound) to RSD with `c` rows: permute the columns, keep the first `c` rows,
  solve, and check the answer against all rows (`truncReduction`). The answer
  passes when it is the planted secret. The specification multiplies by the
  probability `≈ e^{-1/θ}` that the RSD solution is unique, a step it calls
  heuristic; a solver's success may depend on how many solutions an instance
  has, so that factor is not proved for arbitrary solvers. Proved instead:
  `truncReduction_planted_bound` (exact: `m^w / C(w m, w)` times the
  probability of returning the planted secret is at most the SD success),
  `prEvent_rsd_le_planted_add` (RSD success ≤ planted success + the
  probability `δ` that another regular vector has the planted syndrome),
  `prEvent_collision_le` with `prEvent_mulVec_eq_zero_uniform` (`δ ≤ (R - 1)
  / q^c` for uniform matrices, `R` regular vectors), and together
  `truncReduction_bound`: `m^w / C(w m, w) · (Pr[RSD] - δ) ≤ Pr[SD]`. The
  additive `δ` replaces the factor `e^{-1/θ}`; the bound says nothing for RSD
  success below `δ`, which for SDitH's parameter sets is about `2^{-10}` to
  `2^{-12}`. The same-size reduction `sdReduction_bound` has no `δ` at all, at
  the price of an SD instance with `c` rows, above the Gilbert–Varshamov
  bound.
- **Weak keys for code equivalence** (`Hardness/Hull.lean`): when a code's
  hull `C ∩ C^⊥` is trivial, `C` and `C^⊥` are complementary and the
  projection `P_C` onto `C` along `C^⊥` depends only on the code. Maps
  preserving the dot product (`IsDotIsometry`: permutations, and monomial
  maps whose scalars square to `1`) carry `P_C` to `f P_C f⁻¹`, and a code is
  the range of its projection, so
  `arePermEquivalentLinear_iff_of_hull_eq_bot`: permutation equivalence of
  trivial-hull codes is permutation conjugacy of the projection matrices, an
  isomorphism problem for complete edge-weighted digraphs that invariant
  refinement (as in support splitting) handles in practice. For signed
  permutations it is conjugacy by a signed permutation matrix instead,
  which is not a plain weighted-digraph isomorphism. The key check is
  `hull_spanRows_eq_bot_iff` (`G Gᵀ` invertible). Random codes have a
  trivial hull with probability about `1 - 1/q`, which is why permutation
  equivalence is a weak basis for a scheme. Monomial maps with other scalars
  do not preserve the hull; uniform scalars are all signs with probability
  at most `(2 / (q - 1))^n` (`card_signScalars_le`), so MCE as LESS samples
  it is outside this subclass.
- **Matrix codes** (`Hardness/MatrixCode.lean`): a matrix code is a subspace
  of `n × n` matrices, and two are equivalent when `M ↦ A M Bᵀ` carries one
  onto the other for invertible `A`, `B` (the rank-metric equivalence problem
  of MEDS-style schemes). A 3-tensor spans the code of its slices
  `j k ↦ T i j k`, and `slice_smul` computes the slices of `(L, A, B) • T`:
  `L`-combinations of the sandwiched slices of `T`. So isomorphic tensors give
  equivalent codes, and when the slices of the target tensor are linearly
  independent the converse holds too
  (`areMatrixCodeEquivalent_iff_areTensorIsomorphic`): `L` is read off as the
  change of basis between the two families of slices. Hamming-metric
  code equivalence reduces to it (next item).
- **Hamming metric to rank metric** (`Hardness/MacWilliams.lean`,
  `Hardness/DiagonalCode.lean`): the MacWilliams extension theorem
  (`exists_monoCode_eq_of_hammingNorm_eq`): over a finite field, a linear map
  on a code that preserves Hamming weight is monomial. The proof counts
  coordinate functionals: weight sums over each subspace `U` count the
  functionals not vanishing on `U`, and the subspaces `C` and `ker ξ` show
  that both families meet every line with the same multiplicity. Since
  `rank (diagonal c)` is the weight of `c`, a sandwich between the diagonal
  matrix codes `diagCode C`, `diagCode C'` is such an isometry, so
  `areMatrixCodeEquivalent_diagCode_iff`: monomial code equivalence is matrix
  code equivalence of the diagonal codes, over every finite field, with no
  condition on the codes.
- **Keyed one-way functions** (`Problem/OneWay.lean`): `cipherOwfGenerable E
  keyGen inGen` publishes `(x, E k x)`, the shape of the assumption of
  signatures in the head of a block cipher (FAEST). The key distribution is a
  parameter because schemes reject some keys; with uniform keys the
  experiment is VCVio's `OneWay.owfExperiment` for `k ↦ E k x`
  (`hardRelationExperiment_cipherOwfGenerable`). The hash properties that
  hash-based signatures rest on (tweakable-hash SM-DT-TCR, DSPR, PRE) are
  VCVio's (`VCVio/CryptoFoundations/HardnessAssumptions/TweakableHash/`) and
  are not restated here.
- **Noisy-learning encryption** (`Problem/NoisyEncryption.lean`): for any
  VCVio `NoisyLearning.Problem`, `scheme` encrypts `μ` as a fresh noisy sample
  `(a, f(s, a) + e)` with `encode μ` added. The assumption is the problem with
  a sample oracle (`sampleAdvantage`): one secret, and on each query a fresh
  real sample or a fresh reference sample; with one query it is VCVio's
  decision game (`sampleAdvantage_oneSample`). The two named distinguishers
  `reduction … b` answer each left-or-right query with a sample plus the
  selected message: with real samples this is the CPA experiment at `b`
  (`sampleRealExperiment_reduction`), with reference samples the ciphertexts no
  longer depend on `b` when the reference value is translation-invariant
  (`evalDist_ideal_eq`), so `IND_CPA_Advantage_le` bounds the CPA advantage by
  their two advantages, with no query bound. `lweScheme` is LWE encryption
  modulo `p` with the pitch `⌊q/p⌋`, any secret and error samplers (ternary or
  Gaussian), and rounding decryption: it is `LweCiphertext.encrypt` with a
  uniform mask (`lweScheme_encrypt`), correct when the error sampler's support
  meets `decode_encode_add`'s threshold (`lweScheme_complete`), and CPA-secure
  from LWE with a sample oracle (`lweScheme_IND_CPA_Advantage_le`). Circular
  security of published bootstrapping keys concerns a scheme's keys, and is a
  hypothesis of the scheme model that publishes them.
- **CPA security with a hint** (`Problem/KeyHint.lean`): an FHE scheme publishes
  evaluation keys that encrypt its own secret. `hintedAdvantage` is the CPA
  advantage of an adversary that first receives `hint k` for the key `k`. The
  named assumption is `swapAdvantage` at each bit: in that game, replace the
  real hint by the hint of an independent fresh key; circular security is the
  assumption that the adversary barely notices. When the hint is fake, the game
  is the plain CPA game of `fakeHintAdversary`, which draws its own key and hint
  (`swapExperiment_false`), so `hintedAdvantage_le` bounds the hinted advantage
  by the two swap advantages plus that CPA advantage, and
  `lweScheme_hintedAdvantage_le` replaces the last by LWE with a sample oracle.
  The scheme model supplies the hint: a bootstrapping-key generator.
- **IND-CPA^D** (`Problem/ApproxDecryption.lean`): Li and Micciancio's notion for
  approximate homomorphic encryption, whose decrypted values carry their noise.
  The adversary has left-or-right encryption, evaluation of circuits on the
  ciphertexts so far (the game applies the circuit to both plaintext lists), and
  decryption of a ciphertext whose two plaintexts agree. A scheme is a VCVio
  `AsymmEncAlg` with a `HomEval`; decryption is flooded, the raw value plus a
  sample of `flood`. `IND_CPAD_Advantage_le` bounds the advantage by the IND-CPA
  advantage of `reduction`, which answers decryptions with the noiseless value
  plus flooding, plus `2 qD δ` and `noiseFailure` at both bits. Two hops: answers
  whose noise lies in `noiseOK` are swapped at `δ` each (VCVio's query-bounded
  budget), and the rest are identical until a flag that such a query raises
  (VCVio's identical-until-bad lemma). The bound is in total variation; a
  per-query `δ` near `2^-λ` needs flooding noise near `2^λ` times the noise, more
  than divergence-based analyses ask.
- **Gaussian flooding** (`Problem/GaussianShift.lean`): the flooding term of
  IND-CPA^D for a discrete Gaussian. The weights of `D_σ` increase up to `0` and
  decrease after it, so the positive parts of `p(x - 1) - p(x)` telescope to
  `p(0) = 1/S`, and a unit shift moves `D_σ` by at most `1/S`; a shift by `c`
  costs `|c|/S` by the triangle inequality, and `S ≥ ⌊σ⌋ + 1/2 > σ - 1/2`. The
  product `gaussianVec σ n` is built coordinate by coordinate, and a shift by a
  vector costs the sum over coordinates. A real sampler is a `ProbComp`, which
  cannot be an exact discrete Gaussian, so it enters as a hypothesis that it lies
  within `ε` of `D_σ^n`; reading modulo `Q` and lifting the noise to centred
  integers gives `δ = B/(σ - 1/2) + 2ε` for noise of centred ℓ1 norm at most `B`
  (`IND_CPAD_Advantage_le_of_gaussian`). The true unit-shift distance is about
  `1/(√(2π) σ)`, so the bound is loose by a factor near 2.5.
- **Flooding in Rényi divergence** (`Problem/RenyiTwo.lean`,
  `Problem/GaussianRenyi.lean`): the order-two divergence `R(P‖Q) = ∑ P²/Q` on
  the output masses of finite-support computations. Cauchy–Schwarz gives
  `TV ≤ √(R - 1)/2`; binds multiply divergences, so a stateful run whose handlers
  are within `K` on each of `q` charged queries, and equal elsewhere, is within
  `K^q` (`renyiTwo_simulateQ_run_le_pow`). For the discrete Gaussian the
  divergence is exact: `ρ(z - c)²/ρ(z) = exp(c²/σ²) ρ(z - 2c)`, and summing over
  the integers gives `exp(c²/σ²)`, coordinate by coordinate `exp(‖c‖²/σ²)`.
  Reading modulo `Q` merges masses, so by Sedrakyan's inequality on each residue
  class the folded Gaussian (`foldedMass`) is within the same bound. A sampler on
  `Fin n → ZMod Q` whose masses are within a factor `1 + ε` of the folded
  Gaussian's both ways costs `(1 + ε)³` more (a pointwise condition, as for
  samplers with relative-error guarantees, rather than a total-variation one).
  The condition is on the residues because a `ProbComp` has finite support: no
  sampler on the integers is within a relative error of `D_σ^n`, while a sampler
  with full support modulo `Q` can be. A sampler truncated in the integers misses
  residue classes, and its shift is then at infinite divergence from it; it needs
  a total-variation step to a full-support sampler first (below). IND-CPA^D then costs
  `√(((1 + ε)³ exp(B/σ²))^qD - 1) ≈ √(qD B/σ²)` for noise of squared centred
  norm at most `B` (`IND_CPAD_Advantage_le_of_gaussian_renyi`): the queries and
  the noise norm enter under the square root, as in Li, Micciancio, Schultz and
  Sorrell's analysis (CRYPTO 2022), so `σ ≈ √(qD) 2^λ ‖e‖` suffices for
  advantage `2^-λ`, against `qD 2^λ ‖e‖₁` from the total-variation bound. In bit
  security, whose squared advantage is what that analysis targets,
  `σ ≈ √(qD) 2^(λ/2) ‖e‖` suffices.
- **Floods close in total variation** (`Problem/FloodSwap.lean`,
  `Problem/GaussianTail.lean`): a decryption answer reads the flood once, so floods
  within `δ` in total variation give games within `qD δ` at each bit, and the same for
  the reduction's experiments and the noise failures; the divergence bound for one
  flood then covers the other at `6 qD δ`
  (`IND_CPAD_Advantage_le_of_renyiTwo_of_close`). The nearby flood is built: weights
  `⌊N p(v)⌋ + 1` on the residue vectors, drawn uniformly from `Σ v, Fin (w v)`, are
  within relative error `ε` of a full-support `p` once `N ≥ |V|/ε` and
  `N ≥ 1/(ε p(v))` for every `v` (`exists_sampler_close`), and relative error `ε`
  gives total variation at most `ε`. So a flood within `η` of the folded Gaussian in
  total variation, for instance a sampler cut off at its tails (`η` its missing
  mass, plus its own error), meets the divergence bound at relative error `ε` for
  every `ε > 0`, at an extra `6 qD (η + ε)`
  (`IND_CPAD_Advantage_le_of_gaussian_renyi_of_close`). The extra term is linear in
  `qD`, so `η` must be well below `1/qD`; for a cut-off at `t σ` it is at most about
  `n e^(-t²/2)`.
- **Karney's sampler** (`Problem/Karney.lean`, `Problem/KarneyTrials.lean`): Karney's
  Algorithm D (ACM TOMS 2016), the exact sampler OpenFHE uses for wide Gaussians, written
  in Mathlib's measure monad. A round draws `k` geometric of ratio `e^(-1/2)`, accepts
  with probability `e^(-k(k-1)/2)`, a sign `s` and `j < ⌈σ⌉`, and accepts
  `x = (⌈σk + sμ⌉ - σk - sμ + j)/σ < 1` with probability `e^(-x(2k+x)/2)`; each integer
  is the output of exactly one accepted choice (`accepts_output_iff`), so a round
  outputs `i` with probability `(1 - e^(-1/2))/(2⌈σ⌉) · e^(-(i-μ)²/(2σ²))`
  (`round_singleton`), and the loop, the sum over rejected rounds, is `D_{σ,μ}`
  (`karney_eq_discreteGaussianMeasure`). The trials are von Neumann's: from state `x`,
  draw uniform `z` and `r` while `z < y` and `r < f`; at least `m` passes happen with
  probability `(f x)^m/m!` (`passes_eq`, by iterated interval integrals), so the parity
  of the number of passes is a Bernoulli trial of probability `e^(-f x)`
  (`runLaw_eq_bernoulli`), and the sampler on uniform reals is exact
  (`karneyUniform_eq_discreteGaussianMeasure`). Implementations compute in floating
  point; that gap is not modelled here, but a per-coordinate total-variation bound `τ`
  against Algorithm D gives vectors within `n τ` of `D_σ^n`, since total variation adds
  over independent coordinates (`statEDist_iidVec_gaussianVec_le`), which is the
  hypothesis of the flooding bounds for floods close to the Gaussian.
- **Random self-reducibility** (`Problem/GroupAction.lean`):
  `prEvent_gaRerandomise` and `prEvent_canonRerandomise`: for a fixed base
  point, a solver that succeeds with probability `ε` on random instances of
  the orbit succeeds with probability `ε` on every instance, in any
  presentation modulo `H`. This is where worst case and average case meet;
  it says nothing about the base-point distribution.
  `mkCanonSelfReduction_bound` is the canonical-form analogue of
  `mkSelfReduction_bound` (multi-target modulo `H` ≤ 2 · two-key modulo
  `H`), and `mkCanonSignatureSparse_euf_cma_twoKey_bound` puts the
  LESS-shaped signature on the one-key problem of `canonGenerable`, which
  for LESS is monomial code equivalence on the scheme's key distribution.
- **What a public key reveals** (`Problem/Leakage.lean`): a key generator
  that publishes `f (g • x₀)` for a complete invariant `f` of the
  `H`-orbits (`IsCompleteInvariant`) has a key-recovery problem no easier
  than `canonGenerable`'s (`invariantGenerable_le_canonGenerable`), so a
  scheme may publish any complete invariant in place of the canonical form.
  Publishing a point of the orbit can reveal the secret: for monomial maps on
  generator matrices, `monoRows g M` determines `g` when the columns of `M`
  are nonzero and pairwise non-proportional (`monoRows_injective`), which is
  why LESS-shaped key generators publish a canonical form under `GL_k`.

## 7a. Security levels

`Assay/SecurityLevel.lean` (Mathlib only) states once the check each scheme
repository made by hand: that a proved bound, evaluated at a parameter set,
reaches the set's security category. A bound is a list of terms, each a
count over the size of a space (`Term`): a challenge space (`1 / C(t, w) rʷ`
for LESS), a soundness error (`d / 2^(κτ)` for VOLE in the head), or an
assumption's advantage times a reduction's loss (a `λ'`-bit assumption read
as `1 / 2^λ'`, times the loss as the count). `Term.Within λ t` is the
statement `count · 2^λ ≤ space` on natural numbers, which `decide +kernel`
settles at the sizes of real parameter sets (write `Nat.choose n k` as
`Nat.descFactorial n k / k !`, since the kernel evaluates Pascal's rule in
exponential time). `Term.value_le` turns it into `count / space ≤ 2^-λ` in
`ℝ≥0∞`. `Bound.Meets λ s` asks for at most `2^s` terms, each within `λ + s`
bits, and `Bound.value_le_of_meets` concludes that the sum is at most
`2^-λ`; `Bound.le_of_le_terms` connects a scheme's proved sum to the terms.
`Term.bits` computes the bits a term reaches (`⌊log₂ (space / count)⌋`).

`Category` lists the five NIST categories with the classical cost of their
reference attacks (`Category.bits`: 128, 128, 192, 192, 256 bits). The check
is only as complete as the list of terms: a bound whose forking loss or
collision term is left out of the list says nothing about it, so a scheme
states every term of the theorem it cites.

## 8. Conventions

`CLAUDE.md` holds the coding conventions (no `sorry`, no axioms, explicit
universes, content-describing names, docstrings) and the release-messaging
policy. CI enforces the axiom audit, the headline statement freeze and the
naming rule.
