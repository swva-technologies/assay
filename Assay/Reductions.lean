/-
  Assay - machine-checked cryptographic reference specifications
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/hatter6822/Orbcrypt/blob/main/LICENSE
-/

module

public import Assay.GroupAction.Basic
public import Assay.GroupAction.Canonical
public import Assay.GroupAction.CanonicalLexMin
public import Assay.GroupAction.Invariant
public import Assay.Hardness.GraphIso
public import Assay.Hardness.Projection
public import Assay.Hardness.Uniform
public import Assay.Hardness.UniformCost
public import Assay.Hardness.CodeEquivalence
public import Assay.Hardness.LinearCode
public import Assay.Hardness.SyndromeDecoding
public import Assay.Hardness.Hull
public import Assay.Hardness.CodePadding
public import Assay.Hardness.GraphCode
public import Assay.Hardness.TensorAction
public import Assay.Hardness.MatrixCode
public import Assay.Hardness.MacWilliams
public import Assay.Hardness.DiagonalCode
public import Assay.Hardness.Isotopy
public import Assay.Hardness.TensorIsotopy
public import Assay.Hardness.SquareZeroSplitting
public import Assay.Hardness.PetrankRoth.BitLayout
public import Assay.Hardness.PetrankRoth
public import Assay.Hardness.PetrankRoth.MarkerForcing
public import Assay.Hardness.PetrankRoth.Reverse
public import Assay.Hardness.GrochowQiao.PathAlgebra
public import Assay.Hardness.GrochowQiao.AlgebraWrapper
public import Assay.Hardness.GrochowQiao.StructureTensor
public import Assay.Hardness.GrochowQiao.Forward
public import Assay.Hardness.GrochowQiao.PermMatrix
public import Assay.Hardness.GrochowQiao.Manin.StructureTensor
public import Assay.Hardness.GrochowQiao.PresentArrows
public import Assay.Hardness.GrochowQiao.PathOnlyAlgebra
public import Assay.Hardness.GrochowQiao.EncoderAlgebra
public import Assay.Hardness.GrochowQiao

/-!
# The isomorphism reductions

Import file of the group-action and hardness part of `Assay`, which imports no VCVio module,
so `lake build Assay.Reductions` builds the reductions alone. It contains:

* `Assay.GroupAction.*` — orbits, stabilisers, canonical forms and
  invariants for finite group actions (reused by the planned group-action
  signature library).
* `Assay.Hardness.GraphIso` — digraph isomorphism (`DigraphIso`) and its
  bridge to Mathlib's `SimpleGraph` isomorphism.
* `Assay.Hardness.CodeEquivalence`, `Assay.Hardness.TensorAction` —
  codeword-set permutation equivalence, the `GL³` action on 3-tensors, and
  the statements of the reductions from graph isomorphism.
* `Assay.Hardness.MatrixCode` — matrix codes and their equivalence
  `M ↦ A M Bᵀ`; for tensors whose slices are bases, matrix code equivalence
  is `GL³` tensor isomorphism.
* `Assay.Hardness.MacWilliams`, `Assay.Hardness.DiagonalCode` — the
  MacWilliams extension theorem (a linear Hamming isometry between codes is
  monomial, over a finite field), and with it monomial code equivalence ≤
  matrix code equivalence by diagonal matrices, both directions.
* `Assay.Hardness.LinearCode`, `Assay.Hardness.GraphCode` — linear
  codes, permutation and monomial code equivalence,
  `graphCode_reducesToLinearCE` and `graphCode_reducesToMonomialCE` (GI ≤
  permutation and monomial equivalence of linear codes over every field).
* `Assay.Hardness.PetrankRoth*` — the Petrank–Roth style encoder, both
  directions for simple graphs, and `petrankRoth_reducesToCodewordSetEquiv`.
* `Assay.Hardness.Isotopy`, `Assay.Hardness.TensorIsotopy`,
  `Assay.Hardness.SquareZeroSplitting` — tensor isomorphism of structure
  tensors gives an algebra isomorphism, and algebra isomorphisms of
  radical-square-zero algebras preserve the quiver.
* `Assay.Hardness.GrochowQiao*` — the Grochow–Qiao path-algebra encoder,
  both directions, `grochowQiao_reducesToTI` (GI ≤ TI over `ℚ`) and its
  `SimpleGraph` form `grochowQiaoEncode_simpleGraph_iff`.

The project began as Orbcrypt, a symmetric encryption scheme (HGOE), and was then named
Torsor. That scheme is broken and its code has been removed; see
`docs/CIPHER_RETROSPECTIVE.md`.
-/
