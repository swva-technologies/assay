# Isomorphism reductions: problems, encoders, and what is proved

This document describes the reductions as they stand in Lean. It is updated
in the same pull request as any change to their status. Statuses use the
vocabulary of `docs/API_SURFACE.md` (Proved / Proved under assumption /
Statement only).

## 1. Problems

| Problem | Instance | Question | Lean |
|---------|----------|----------|------|
| Digraph isomorphism | `adj₁ adj₂ : Fin m → Fin m → Bool` | `∃ σ, ∀ i j, adj₁ i j = adj₂ (σ i) (σ j)` (loops count) | `DigraphIso` |
| Graph isomorphism (GI) | `G₁ G₂ : SimpleGraph (Fin m)` | `Nonempty (G₁ ≃g G₂)` | Mathlib `≃g`; `digraphIso_adjBool_iff` links it to `DigraphIso` |
| Codeword-set permutation equivalence | `C₁ C₂ : Finset (Fin n → F)` | `∃ σ, ∀ c ∈ C₁, σ • c ∈ C₂` | `ArePermEquivalent` |
| Permutation code equivalence (PCE) | linear codes `C₁ C₂ ≤ F^n` | `∃ σ, σ • C₁ = C₂` | `ArePermEquivalentLinear` |
| Monomial (linear) code equivalence (LCE, the LESS problem) | linear codes `C₁ C₂ ≤ F^n` | `∃ σ D, D σ • C₁ = C₂`, `D` diagonal invertible | `AreMonomialEquivalentLinear` |
| Tensor isomorphism (TI) | `T₁ T₂ : Tensor3 n F` | `∃ (A,B,C) ∈ GL(n,F)³, (A,B,C) • T₁ = T₂` | `AreTensorIsomorphic` |

Codeword-set equivalence is weaker than PCE: two sets of words can be
inequivalent while spanning the same linear code. The cryptographic CE
problem (LESS, support splitting) is PCE or its monomial variant on linear
codes.

Known relations used for context, not formalised: GI ≤ PCE (Petrank–Roth
1997); PCE ≤ GI when hulls are trivial (Bardet–Otmani–Saeed-Taha 2019);
GI ≤ TI and TI-completeness of many isomorphism problems (Grochow–Qiao
2021/2023); reductions among CE variants (arXiv 2502.07916).

## 1a. What a reduction statement asserts (`Assay/Hardness/Uniform.lean`, `Assay/Hardness/Projection.lean`)

Each headline Prop (`GIReducesToCodewordSetEquiv`, `GIReducesToLinearCE F`,
`GIReducesToMonomialCE F`, `DigraphIsoReducesToTI`) asserts a **uniform
projection reduction**: a quantifier-free first-order projection with
arithmetic in the sense of Immerman (*Descriptive Complexity*, § 11.2), the
uniform version of the projections of Skyum and Valiant (J. ACM 1985). The
Prop quantifies over a `UniformProjection`, which is data: finitely many
arithmetic terms (`ArithTerm`: the number of vertices `m`, the entry's
coordinates, numerals, `+`, truncated `-`, `*`, `/`, `%`, and
`if a < b then c else d`) giving

- the side lengths of the output (codewords, a generator matrix, a tensor) as
  terms in `m`, hence polynomial in `m` (`ArithTerm.polyBounded_eval`,
  `UniformProjection.polyBounded_sideAt`);
- for each output entry `x`, whether it reads an adjacency bit (`reads`),
  which one (`src`, `dst`), and its value when that bit is `false` and when
  it is `true` (`val₀`, `val₁`), all as terms in `m` and `x`;

and the iff: two graphs are isomorphic iff their outputs are equivalent (for
codes: the codes spanned by the rows, `spanRows`). Every output entry is
therefore a fixed function of **at most one** adjacency bit, and the bit and
the function are computed from `m` and the entry's position by the terms
(`UniformProjection.eval_toAdjProjection`: at each `m` it is an
`AdjProjection`).

Why the projection constraint is there. An iff alone, with only a fixed
output dimension, holds for an encoder chosen on isomorphism classes, such
as a known reduction applied to `Quotient.out` of the class
(`iff_comp_isoClassRep`). Such a statement says nothing about the cost of
the encoder. A projection cannot do this: one whose output depends only on
the isomorphism class of a simple graph on three or more vertices is
constant (`AdjProjection.eval_adjBool_eq_of_isoInvariant`), so it fails every
reduction iff into a reflexive relation
(`AdjProjection.not_iff_of_isoInvariant`,
`AdjProjection.not_iff_digraphIso_of_isoInvariant` for digraphs, and
`UniformProjection.not_iff_of_isoInvariant`).

Why the uniformity. A non-uniform family of projections (one chosen for each
`m`) may hide its numbering in choice: an earlier version of these statements
numbered rows and coordinates with `Fintype.equivFin` and picked edge
representatives with `Quot.out`. In the uniform version the layout is
explicit arithmetic. The three encoders use base-`m` numbering:

| Encoder | Layout |
|---------|--------|
| Petrank–Roth (`prUniform`) | `m + 4m(m−1) + 1` codewords of the same length; codeword `r` is `true` at column `r`; edge codeword `m + e` reads the bit of slot `e`, whose source is `e / (m−1)` and target the `(e % (m−1))`-th other vertex, and is also `true` at their vertex columns when the bit is set |
| Graph code (`gcUniform`) | rows `0, …, m−1` for the vertices and `m + m·u + v` for the ordered pairs; the pair row reads bit `(u, v)` when `u < v` and is zero otherwise; columns `3r, 3r+1, 3r+2` are private to row `r` and `3(m + m²) + w` is the shared column of vertex `w` |
| Grochow–Qiao (`gqUniform`) | slots `0, …, m−1` for the vertices and `m + m·u + v` for the arrows; a coefficient reads the bit of its first arrow slot |

The graph-code layout has private columns for every ordered pair, including
`u ≥ v`, so its code is the code of `Assay/Hardness/GraphCode.lean` padded
with coordinates that are zero in every codeword (`spanRows_gcUniform`).
Padding preserves and reflects permutation and monomial equivalence
(`arePermEquivalentLinear_padCode_iff`, `areMonomialEquivalentLinear_padCode_iff`
in `Assay/Hardness/CodePadding.lean`): a monomial map of the padded codes
keeps the support of the first code inside the original coordinates, and
`Equiv.extendSubtype` completes it to a permutation of those.

What is and is not formalised. The terms are data and their values are
computable functions of `m` and the position; the sizes are polynomial; the
outputs are proved equal to the encoders. `Assay/Hardness/UniformCost.lean`
adds a cost model: a stack machine over `ℕ` whose instructions push `m`, a
coordinate or a numeral, apply `+`, `-`, `*`, `/`, `%` or a comparison to the
top values, or read one adjacency bit. Every uniform projection has a fixed
program that computes each entry (`run_entryProgram`), never holds more
values than its length (`StackOp.length_le_of_mem_states`), and, at every
entry inside the output, holds only values below `2 ^ (a (log₂ m + 1) + b)`
for constants `a`, `b` of the projection (`exists_states_lt_pow`). So each
entry takes a constant number of operations on a constant number of
registers of `O(log m)` bits, and the output is enumerated by counters below
the sides, which are polynomial. Not formalised is the bit-level step: that
the six operations on `O(log m)`-bit binary numbers, and so such a machine,
run in logarithmic space on a Turing machine; with it these are logspace
(hence polynomial-time) reductions. Mathlib's `Turing.TM2ComputableInPolyTime`
has no composition or arithmetic library that would make that step
practical.

| Statement | Status |
|-----------|--------|
| `ArithTerm.polyBounded_eval`, `UniformProjection.polyBounded_sideAt`: the sides of a uniform projection are polynomial in `m` | Proved |
| `UniformProjection.eval_toAdjProjection`: at every `m` a uniform projection is a projection | Proved |
| `AdjProjection.eval_adjBool_eq_of_isoInvariant`: an isomorphism-invariant projection is constant (`m ≥ 3`) | Proved |
| `AdjProjection.not_iff_of_isoInvariant`, `not_iff_digraphIso_of_isoInvariant`, `UniformProjection.not_iff_of_isoInvariant`: no isomorphism-invariant projection is a reduction | Proved |
| `iff_comp_isoClassRep`: the bare iff survives precomposition with a chosen class representative | Proved |
| `arePermEquivalentLinear_padCode_iff`, `areMonomialEquivalentLinear_padCode_iff`: padding with zero coordinates preserves and reflects code equivalence | Proved |

## 2. Petrank–Roth style encoder (`Assay/Hardness/PetrankRoth*`)

`prEncode m adj` is a set of `m + 4·m(m−1) + 1` words of length
`m + 4·m(m−1) + 1` over `Bool`: one unit vector per vertex, one word per
ordered pair `(u, v)` with `u ≠ v` (the incidence unit vector, plus the two
vertex unit vectors if the edge is present), three marker unit vectors per
pair, and a sentinel.

| Statement | Status |
|-----------|--------|
| `prEncode_card`: uniform size | Proved |
| `prEncode_forward`: digraph isomorphism ⇒ codeword-set equivalence | Proved |
| Reverse direction for directed graphs with loops | **False** for this encoder (see below) |
| `prEncode_reverse`, `prEncodeGraph_iff`: reverse direction and iff for simple graphs | Proved |
| `prUniform_boolRows`: the uniform projection `prUniform` computes the codewords, row `r` being the codeword that owns column `r`; each bit is a constant or reads the bit of its edge slot | Proved |
| `petrankRoth_reducesToCodewordSetEquiv`: inhabits `GIReducesToCodewordSetEquiv` (simple graphs, `≃g`; sizes `≤ 5 (m + 1)²`) | Proved |
| GI ≤ PCE for linear codes | Not by this encoder (the F₂-span of `prEncode m adj` is all of `F₂^n`); see § 3 |

**Why the directed statement fails.** Self-loops are never read
(`numEdges m = m(m−1)`), so at `m = 1` the looped and loopless graphs encode
identically (`prEncode_not_faithful_on_loops`). Orientation lives only in which incidence column a word uses,
and incidence columns are interchangeable: at `m = 3` the directed cycle and
the transitive tournament have encodings related by swapping the incidence
columns of `(2,0)` and `(0,2)` (argued here, not formalised).

**Proof of the simple-graph reverse direction**
(`Assay/Hardness/PetrankRoth/Reverse.lean`). A coordinate permutation `π`
mapping one encoding into the other maps it onto it (equal sizes), so it
preserves column weights. For an edge `{u, v}` the word of slot `(u, v)` has
three true coordinates; its image is therefore the word of a present slot
`(a, b)`. Its incidence column has weight 1, while the vertex columns of `a`
and `b` have weight at least 2, so `π` sends the vertex columns of `u, v`
to those of `a, b`. This defines a bijection on non-isolated vertices (its
inverse comes from `π⁻¹`), which `Equiv.extendSubtype` extends to a
permutation of all vertices; that permutation is an isomorphism.

## 3. Linear-code encoder (`Assay/Hardness/GraphCode.lean`)

`GraphCode.code F G` is a linear code over any field `F` with coordinates
`(RowIndex m × Fin 3) ⊕ Fin m`, where `RowIndex m = Fin m ⊕ Sym2 (Fin m)`:
three private coordinates for each vertex and each unordered pair, and one
shared coordinate per vertex, so length `3·(m + m(m+1)/2) + m`. It is spanned
by a *vertex row* for each vertex `v` (private coordinates of `v` and the
shared coordinate of `v`; weight 4) and an *edge row* for each edge
`s(a, b)` of `G` (private coordinates of the pair and the shared coordinates
of `a` and `b`; weight 5). It is the Petrank–Roth incidence code with the
vertex rows added.

| Statement | Status |
|-----------|--------|
| `eq_sum_of_mem_code`: every codeword is the combination of the rows with coefficients read off the private coordinates | Proved |
| `exists_support_eq_of_mem_code`: a non-zero codeword of weight ≤ 5 has the support of a single row | Proved |
| `arePermEquivalentLinear_of_iso`: graph isomorphism ⇒ permutation-equivalent codes | Proved |
| `nonempty_iso_of_arePermEquivalentLinear`: the converse | Proved |
| `code_iff`: GI ≤ PCE over every field | Proved |
| `spanRows_gcUniform`: the rows of the uniform projection `gcUniform` (a zero row for each ordered pair that is not an edge `u < v`) span the code padded with zero coordinates | Proved |
| `graphCode_reducesToLinearCE`: inhabits `GIReducesToLinearCE F` (`m + #Sym2 (Fin m)` rows, length `3 (m + #Sym2 (Fin m)) + m`, both `≤ 7 (m + 1)²`) | Proved |
| `nonempty_iso_of_areMonomialEquivalentLinear`, `code_iff_monomial`, `graphCode_reducesToMonomialCE`: GI ≤ LCE (monomial equivalence) over every field | Proved |

**Proof of the reverse direction.** Two rows with non-zero coefficients
give six non-zero private coordinates, so a codeword of weight at most 5 is
a multiple of one row. A coordinate permutation `π` between the codes
preserves weight, so it maps the support of each vertex row onto the support
of a vertex row (weight 4), which defines a vertex map `τ`, and the support
of each edge row onto that of an edge row (weight 5). The edge row of
`s(a, b)` meets exactly the vertex rows of `a` and `b`, so `τ` maps edges to
edges. The same argument for `π⁻¹` gives `τ'` with `τ' ∘ τ = id` (vertex
rows have distinct supports), so `τ` is a graph isomorphism. Unlike the
codeword-set proof there are no column-weight or isolated-vertex cases: the
vertex rows identify every vertex, isolated or not.

The argument only uses that the map sends `code G₁` into `code G₂` and moves
supports along `π` (`exists_vertex_map` takes any such linear map). A
monomial map (permute, then scale each coordinate by a unit) has this
property (`support_monoCode`), so the same encoder also reduces GI to
monomial code equivalence, the problem LESS assumes hard. This is a
worst-case statement and says nothing about LESS's average-case
assumption.

## 4. Grochow–Qiao encoder (`Assay/Hardness/GrochowQiao*`)

`grochowQiaoEncode m adj : Tensor3 (m + m²) ℚ` has entry `[a_i · a_j = a_k]`
on path-algebra slots (vertices and present arrows of the radical-square-zero
path algebra `ℚ[Q_adj]/J²`), `2` on the diagonal of padding slots, and `0`
elsewhere. Loops and orientation are encoded faithfully.

| Statement | Status |
|-----------|--------|
| `grochowQiaoEncode_nonzero_of_pos_dim` | Proved |
| `grochowQiaoEncode_forward`: digraph isomorphism ⇒ `GL³` isomorphism | Proved |
| `nonempty_algEquiv_of_isotopy`: isotopic unital algebras are isomorphic (Albert) | Proved |
| `nonempty_algEquiv_of_areTensorIsomorphic`: `GL³`-isomorphic structure tensors ⇒ algebra isomorphism | Proved |
| `SquareZeroSplitting.exists_equiv_linked_iff`: an algebra isomorphism of radical-square-zero algebras induces a bijection of idempotents preserving `e_u J e_v ≠ 0` | Proved |
| `structureTensor_encoderBasis`: the encoder is the structure tensor of `B(adj) = ℚ[Q_adj]/J² × ℚ^p` | Proved |
| `grochowQiaoEncode_reverse`: `GL³` isomorphism ⇒ digraph isomorphism | Proved |
| `grochowQiaoEncode_iff_areTensorIsomorphic`: digraph isomorphism ≤ TI over `ℚ` | Proved |
| `gqUniform_entry`, `gqUniform_tensor`: the uniform projection `gqUniform` computes the encoding; every coefficient reads at most one adjacency bit (coefficients with two distinct arrow slots are `0`) | Proved |
| `grochowQiao_reducesToTI`: inhabits `DigraphIsoReducesToTI` over `ℚ` (side `m + m² ≤ 2 (m + 1)²`) | Proved |
| `grochowQiaoEncode_simpleGraph_iff`: the same for `SimpleGraph` and `≃g` | Proved |

**Proof of the reverse direction**
(`Assay/Hardness/GrochowQiao/EncoderAlgebra.lean`). The encoder is the
structure tensor of `B(adj) = ℚ[Q_adj]/J² × ℚ^p` in a basis made of the
path-algebra basis and `2·δ_q` on each padding factor. A `GL³` isomorphism of
structure tensors is an isotopy `f(x)·g(y) = h(x·y)`, and for unital
associative algebras `φ(x) = f(1)⁻¹ h(x) g(1)⁻¹` is an algebra isomorphism
(Albert). `B(adj)` is split by the vertex and padding idempotents over the
square-zero ideal `J` spanned by the arrows. `J` is intrinsic
(`x ∈ J ↔ ∀ a, (ax)² = 0`), so `φ(J) = J`. Comparing coefficients modulo `J`
shows `φ(e_i) ≡ e_{τ(i)}` for a bijection `τ`, and then
`e_u J e_v ≠ 0 ↔ e_{τu} J e_{τv} ≠ 0`. On vertices this relation is the
adjacency relation and on padding factors it is empty, so `τ` restricts to an
isomorphism between the non-isolated parts of the two digraphs, which
`Equiv.extendSubtype` extends to the isolated vertices.

The earlier conditional route (a `GrochowQiaoRigidity` hypothesis discharged
through Wedderburn–Mal'cev conjugacy and Manin's tensor-stabilizer theorem) was
deleted once this proof landed; it remains in the git history.

## 5. What these results do not say

They are worst-case many-one reductions by uniform projections (§ 1a). They
say nothing about the average-case hardness that a cryptographic scheme
needs. The cost model of § 1a stops at a register machine with a constant
number of `O(log m)`-bit registers; that its six operations run in logspace on
a Turing machine is the textbook fact cited there, not a Lean theorem.

## 6. A reduction the other way on a subclass: trivial hulls (`Assay/Hardness/Hull.lean`)

The reductions above put graph isomorphism below code equivalence. On codes
whose hull `C ∩ C^⊥` is trivial, code equivalence also sits below a graph
problem: `arePermEquivalentLinear_iff_of_hull_eq_bot` says two such codes are
permutation equivalent exactly when their projection matrices (onto the code
along its dual) are conjugate by a permutation, that is, when two complete
edge-weighted digraphs on the coordinates are isomorphic. For monomial maps
whose scalars square to `1` (`map_eq_iff_hullProjection` with
`isDotIsometry_monoEquiv`), equivalence is conjugacy of the projection
matrices by a signed permutation matrix, which is not a plain weighted-digraph
isomorphism (over `F₅`, the codes spanned by `(1, 1)` and `(1, -1)` are related
by `diag(1, -1)`, but no permutation conjugates their projections). The condition is checkable:
`hull_spanRows_eq_bot_iff` (`G Gᵀ` invertible). This identifies weak
instances; it is not a polynomial-time algorithm in Lean, and it says
nothing about monomial equivalence with general scalars.

## 7. Matrix codes and tensors (`Assay/Hardness/MatrixCode.lean`)

A 3-tensor `T` over a field spans the matrix code of its slices
`j k ↦ T i j k`, and matrix codes are equivalent when `M ↦ A M Bᵀ` carries one
onto the other for invertible `A`, `B`.
`areMatrixCodeEquivalent_iff_areTensorIsomorphic` proves that, for tensors
whose slices are linearly independent, the codes are equivalent exactly when
the tensors are `GL³`-isomorphic; one direction
(`areMatrixCodeEquivalent_of_areTensorIsomorphic`) holds for all tensors.
With § 4 this would place graph isomorphism below matrix code equivalence for
the Grochow–Qiao encoder's tensors only where their slices are independent,
which is not proved here; § 8 gives a direct route.

## 8. Hamming metric to rank metric (`Assay/Hardness/MacWilliams.lean`, `Assay/Hardness/DiagonalCode.lean`)

A linear code `C ⊆ F^n` gives the matrix code `diagCode C` of the matrices
`diagonal c`, `c ∈ C`, whose rank is the Hamming weight of `c`.
`areMatrixCodeEquivalent_diagCode_iff` proves, over every finite field, that
`diagCode C` and `diagCode C'` are equivalent matrix codes exactly when `C`
and `C'` are monomially equivalent, with no hypothesis on the codes.

* Monomial to matrix (any field): `x ↦ D P x` becomes `M ↦ (D P) M Pᵀ`
  (`sandwich_diagonal_monoCode`).
* Matrix to monomial: a sandwich carrying `diagCode C` onto `diagCode C'`,
  read on the diagonal, is a linear bijection `C → C'` that preserves rank,
  hence Hamming weight. The MacWilliams extension theorem
  (`exists_monoCode_eq_of_hammingNorm_eq`) makes it monomial. Its proof
  counts: summing weights over a subspace `U` of `C` counts the coordinate
  functionals that do not vanish on `U` (`card_filter_le_ker_eq`); taking
  `U = C` and the hyperplanes `U = ker ξ` shows that the coordinate
  functionals of `C` and of its image fall on the same lines with the same
  multiplicities (`card_filter_span_eq`), and matching them line by line
  gives the permutation and the scalars.

So `C ↦ diagCode C` reduces monomial code equivalence (LESS's problem) to
matrix code equivalence (MEDS's problem). Composed with the graph-code encoder
it gives `graphIso_iff_areMatrixCodeEquivalent_diagCode`: GI ≤ matrix code
equivalence over every finite field. The composite is not restated as a
uniform projection of matrix entries, though each entry of `diagonal c` is an
entry of `c` or zero. Finiteness of the field is used only by the extension
theorem. Like the rest of this file, these are worst-case
reductions and say nothing about the hardness of either problem on a
scheme's key distribution.
