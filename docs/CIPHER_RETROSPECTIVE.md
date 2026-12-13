# Retrospective: Orbcrypt the cipher (HGOE)

**Status: broken and removed.** This document records what the scheme was,
why it fails, why the formal development did not catch the failure, and
which claims in the old design document were false. It is the seed for an
optional short negative-result note (plan § 12, Phase 3B). The last commit
containing the cipher is `e7e289b`.

## 1. The scheme

*Hidden-Group Orbit Encryption* (HGOE). A secret permutation group
`G ≤ S_n` acts on bitstrings `{0,1}^n`. Each message `m` has a public
representative `x_m`, with representatives in distinct `G`-orbits. Encryption
outputs `g · x_m` for uniform `g ∈ G`; decryption computes a canonical form
under `G` and looks it up. The hope was that without `G` the orbits are
indistinguishable (the "Orbit Indistinguishability Assumption", OIA), and
that this reduced to graph isomorphism on Cai–Fürer–Immerman (CFI) graphs or
to permutation code equivalence.

## 2. Attacks

All three attacks use only public information.

**One-ciphertext overlap distinguisher.** Let the coordinate orbits of `G`
be `O`, and `f_O(x)` the weight of `x` on `O`. The expected overlap of a
ciphertext `c = g · x_b` with its own representative is
`Σ_O f_O(x_b)² / |O|`, and with the other representative
`Σ_O f_O(x_0) f_O(x_1) / |O|`. By Cauchy–Schwarz the first is larger
whenever the block-weight vectors differ. Guessing the representative with
larger overlap succeeded in 91.8% of trials at `n = 344`, block size 8,
with a fresh secret conjugation of the blocks in each trial.

**Affine-hull test.** The orbit of a representative lies in an affine
subspace whose codimension is at least the number of coordinate orbits.
Given encryptions of `m₀`, test whether the challenge lies in their affine
hull. Success is certain once the sample count exceeds the hull dimension
(about 280 at the proposed parameters).

**Low-degree invariants in general.** Any group small enough to leave many
orbits is far from k-homogeneous, so its orbits are separated by low-degree
polynomial statistics that can be estimated from samples. The original
`COUNTEREXAMPLE.md` (Hamming weight, graph statistics) described the
degree-1 instances of this and the design patched them one at a time; the
general obstruction cannot be patched while the action is a noiseless
permutation action with one secret reused across samples.

## 3. Why the formalisation did not catch it

- **`ConcreteOIA` was false for every ε < 1.** It quantified over all
  Boolean functions `D : X → Bool`. Since distinct messages lie in distinct
  orbits, the indicator of the orbit of `x_{m₀}` has advantage exactly 1.
  Every "Quantitative" theorem built on it was therefore inhabited only at
  ε = 1, and the same applied to `ConcreteCEOIA`, `ConcreteTensorOIA` and
  `IsPRF` as formalised.
- **`ConcreteHardnessChain` was equivalent to its conclusion.** From any
  `ConcreteOIA scheme ε` one could build a chain with dimension-0 encoders,
  and the chain ran opposite to the Karp reductions it named. It carried no
  hardness information.
- **`INT_CTXT` was a tautology.** It said that a pair differing from every
  honest encapsulation is rejected, which holds by the injectivity of MAC
  verification, with no key, probability or adversary in the statement.
- **The Lean proofs were correct.** Zero `sorry` and zero axioms. The
  failure was in what was stated, not in what was proved.

## 4. False claims in the old design document

- **"GI on CFI instances is polynomial-time equivalent to general GI."**
  False. CFI pairs are hard for the Weisfeiler–Leman hierarchy, but CFI
  graphs have bounded degree and colour classes of size 4, and such graphs
  admit polynomial-time (indeed linear-time) canonical labelling. They are
  not GI-complete, so the "GI-OIA" instantiation anchored on an easy
  problem.
- **"Quasi-cyclic codes have `(Z/bZ)^ℓ ≤ PAut`."** False. A quasi-cyclic
  code is invariant under the *simultaneous* cyclic shift of all blocks, a
  group of order `b`, not under independent per-block shifts. `|PAut|` is
  typically about 8, not `2^129`. The GAP prototype's key generation always
  returned a public fallback group (block shifts in standard position plus
  one block swap), which its own comment labelled as not cryptographically
  valid.

## 5. What survived

The canonical-form layer (`Assay/GroupAction/`) and the hardness
reductions (`Assay/Hardness/`) are mathematically independent of the
cipher and form the base of the current roadmap. A secure encryption
functionality with a related flavour (class-revealing encryption via the
diagonal action of a commutative group action, under a weak-PRF assumption)
is planned only as a library case study (plan § 12, Phase 3A).
