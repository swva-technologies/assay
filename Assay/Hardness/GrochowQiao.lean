/-
  Assay - machine-checked cryptographic reference specifications
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/hatter6822/Orbcrypt/blob/main/LICENSE
-/

module

public import Assay.Hardness.GrochowQiao.PermMatrix
public import Assay.Hardness.GrochowQiao.EncoderAlgebra
public import Assay.Hardness.TensorAction

@[expose] public section

/-!
# Grochow–Qiao: GI ≤ TI over `ℚ`

The Grochow–Qiao encoder `grochowQiaoEncode m adj : Tensor3 (m + m²) ℚ` is
the structure tensor of `ℚ[Q_adj]/J² × ℚ^p`, the radical-square-zero path
algebra of the quiver of `adj` times one copy of `ℚ` per padding slot. Two
digraphs (self-loops allowed) are isomorphic exactly when their encodings
are `GL³`-isomorphic.

* Forward (`grochowQiaoEncode_forward`): a vertex permutation lifts to a
  permutation-matrix triple (`Assay/Hardness/GrochowQiao/PermMatrix.lean`).
* Reverse (`grochowQiaoEncode_reverse`,
  `Assay/Hardness/GrochowQiao/EncoderAlgebra.lean`): a tensor isomorphism
  of structure tensors gives an algebra isomorphism (Albert's isotopy
  argument), which preserves the quiver.

## Main results

* `GrochowQiao.grochowQiaoEncode_iff_areTensorIsomorphic`.
* `GrochowQiao.grochowQiao_reducesToTI : @DigraphIsoReducesToTI ℚ _`.
* `GrochowQiao.grochowQiaoEncode_simpleGraph_iff`: the same for Mathlib
  `SimpleGraph`s and `≃g`.

## References

* J. A. Grochow, Y. Qiao, *On the complexity of isomorphism problems for
  tensors, groups, and polynomials I*, SIAM J. Comput. 52 (2023).
-/

namespace Assay
namespace GrochowQiao

open Assay

/-- **Forward direction.** A digraph isomorphism `σ` gives a `GL³`
isomorphism of the encodings: the triple of permutation matrices of the
slot permutation lifted from `σ⁻¹`. -/
theorem grochowQiaoEncode_forward (m : ℕ) (adj₁ adj₂ : Fin m → Fin m → Bool)
    (h : DigraphIso adj₁ adj₂) :
    AreTensorIsomorphic (grochowQiaoEncode m adj₁) (grochowQiaoEncode m adj₂) := by
  obtain ⟨σ, hσ⟩ := h
  exact ⟨(liftedSigmaGL m σ⁻¹, liftedSigmaGL m σ⁻¹, liftedSigmaGL m σ⁻¹),
    grochowQiaoEncode_gl_isomorphic m adj₁ adj₂ σ hσ⟩

/-- **The Grochow–Qiao encoder is a Karp reduction (iff).** Two digraphs
(self-loops allowed) are isomorphic exactly when their encodings are
`GL³`-isomorphic. -/
theorem grochowQiaoEncode_iff_areTensorIsomorphic (m : ℕ) (adj₁ adj₂ : Fin m → Fin m → Bool) :
    DigraphIso adj₁ adj₂ ↔
    AreTensorIsomorphic (grochowQiaoEncode m adj₁) (grochowQiaoEncode m adj₂) :=
  ⟨grochowQiaoEncode_forward m adj₁ adj₂, grochowQiaoEncode_reverse m adj₁ adj₂⟩

/-- **GI ≤ TI over `ℚ`.** `DigraphIsoReducesToTI` is inhabited by the Grochow–Qiao
encoder, with no hypotheses. -/
theorem grochowQiao_reducesToTI : @DigraphIsoReducesToTI ℚ _ :=
  ⟨dimGQ, grochowQiaoEncode, grochowQiaoEncode_nonzero_of_pos_dim,
    grochowQiaoEncode_iff_areTensorIsomorphic⟩

/-- **GI ≤ TI for simple graphs.** Two simple graphs on `Fin m` are
isomorphic exactly when the Grochow–Qiao encodings of their adjacency
matrices are `GL³`-isomorphic. -/
theorem grochowQiaoEncode_simpleGraph_iff {m : ℕ} (G₁ G₂ : SimpleGraph (Fin m)) :
    Nonempty (G₁ ≃g G₂) ↔
      AreTensorIsomorphic (grochowQiaoEncode m (adjBool G₁))
        (grochowQiaoEncode m (adjBool G₂)) :=
  (digraphIso_adjBool_iff G₁ G₂).symm.trans
    (grochowQiaoEncode_iff_areTensorIsomorphic m (adjBool G₁) (adjBool G₂))

end GrochowQiao
end Assay
