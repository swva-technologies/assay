/-
  Assay - machine-checked cryptographic reference specifications
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/hatter6822/Orbcrypt/blob/main/LICENSE
-/

module

public import Assay.Vole.HeapOrder
public import Assay.Vole.Convert
public import Assay.Vole.Halving
public import Assay.Vole.Correlation
public import Assay.Vole.Consistency
public import Assay.Vole.QuickSilver
public import Assay.Vole.Rounds
public import Assay.Vole.Protocol
public import Assay.Vole.PolynomialHash
public import Assay.Vole.AffineExtraction
public import Assay.Vole.UniqueChoice
public import Assay.Vole.ResponseProtocol

/-!
# VOLE in the head

Import file of the generic VOLE-in-the-head layer, shared by the FAEST and SDitH models.
It imports only Mathlib.

* `Assay.Vole.HeapOrder` — seed-tree nodes in heap order (node `1` the root, children `2i`
  and `2i + 1`): ancestors, siblings and the nodes on the paths above a set of hidden leaves.
* `Assay.Vole.Convert` — VOLE from the leaf strings of a seed tree: the verifier's rows are
  the prover's rows shifted by `u` where the hidden leaf's label has a bit set, and do not
  depend on the hidden leaf.
* `Assay.Vole.Halving` — the rows computed by halving, for leaves labelled by their bits, and
  the verifier's relabelling `x ↦ x ⊕ δ`; numbers as bit vectors over `ZMod 2`.
* `Assay.Vole.Correlation` — the rows read as field elements: the VOLE correlation
  `Q = V - u • Δ` (in characteristic two, `Q = V + u Δ`).
* `Assay.Vole.Consistency` — linear maps preserve the correlation, which is what the
  consistency check and the opening of linear functions use.
* `Assay.Vole.QuickSilver` — the QuickSilver check of a polynomial constraint on committed
  values: completeness, and soundness (a false constraint passes for at most `d` values of
  `Δ`, where `d` bounds its degree).
* `Assay.Vole.Rounds` — counting accepting challenge pairs round by round, to chain the
  per-round bounds of a multi-round protocol.
* `Assay.Vole.Protocol` — the whole proof of polynomial constraints in the ideal-VOLE model
  (commitment, consistency hash, batched QuickSilver): completeness, and the count of accepting
  challenges round by round. Its round-by-round knowledge instance, for Fiat–Shamir, is
  `Assay.MultiRound.Vole` (on VCVio).
* `Assay.Vole.PolynomialHash` — polynomial-evaluation hashes (FAEST's VOLE hash shape) catch
  nonzero vectors with a `(N - 1)/|F| + |F|^-m` share of keys; composition with a lift matrix.
* `Assay.Vole.AffineExtraction` — the VOLE hash check (KOS) on an arbitrary committed response:
  the passing openings lie on one line `q = v + Δ u`, except for `|S|³ n` hash keys.
* `Assay.Vole.ResponseProtocol` — the proof on a committed partial response function (what a
  binding commitment can be opened to at each key), not an ideal VOLE: the line's witness, and
  the counts of accepting challenges. Its knowledge instance is `Assay.MultiRound.ResponseVole`.
* `Assay.Vole.UniqueChoice` — the unique element satisfying a predicate, if there is one: what a
  straight-line extractor reads back (a unique known preimage, a unique seed).

The correlation of `Assay.Vole.Correlation` has the form `Q = V - u • Δ`; QuickSilver's is
`Q = V + w Δ`, which is the same correlation with the global key `-Δ`.
-/
