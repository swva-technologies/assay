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
public import Assay.Hardness.Projection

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
* `GrochowQiao.grochowQiaoEncode_local`, `GrochowQiao.gqProjection_tensor`: every
  coefficient of the encoding reads at most one adjacency bit, so the encoder is
  a projection.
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

/-- The adjacency bit a slot reads: none for a vertex slot, the arrow's own bit for
an arrow slot. -/
def slotBit {m : ℕ} : SlotKind m → Option (Fin m × Fin m)
  | .vertex _ => none
  | .arrow u v => some (u, v)

/-- The adjacency bit a coefficient reads: that of its first arrow slot, if any. -/
def gqBit {m : ℕ} (x : Fin (dimGQ m) × Fin (dimGQ m) × Fin (dimGQ m)) : Option (Fin m × Fin m) :=
  (slotBit (slotEquiv m x.1)).orElse fun _ =>
    (slotBit (slotEquiv m x.2.1)).orElse fun _ => slotBit (slotEquiv m x.2.2)

/-- **Each coefficient of the encoding reads one bit.** Coefficient
`(i, j, k)` depends on `adj` only through the bit `gqBit (i, j, k)`.

A coefficient with two distinct arrow slots is `0` for every graph (the
product of arrows vanishes in `ℚ[Q]/J²`, and the padding pattern lives on
the diagonal); a coefficient with one arrow slot reads only that arrow's
bit; a coefficient of vertex slots reads none. -/
theorem grochowQiaoEncode_local {m : ℕ} (i j k : Fin (dimGQ m)) (adj adj' : Fin m → Fin m → Bool)
    (h : ∀ q, gqBit (i, j, k) = some q → adj q.1 q.2 = adj' q.1 q.2) :
    grochowQiaoEncode m adj i j k = grochowQiaoEncode m adj' i j k := by
  -- Case on the three slot kinds; `simp` closes the cases with at most one
  -- arrow slot, and the three cases with two or three arrow slots split on
  -- whether the arrows coincide.
  obtain ⟨a, rfl⟩ := (slotEquiv m).symm.surjective i
  obtain ⟨b, rfl⟩ := (slotEquiv m).symm.surjective j
  obtain ⟨c, rfl⟩ := (slotEquiv m).symm.surjective k
  simp only [gqBit, Equiv.apply_symm_apply] at h
  unfold grochowQiaoEncode pathSlotStructureConstant ambientSlotStructureConstant
  simp only [Equiv.apply_symm_apply, (slotEquiv m).symm.injective.eq_iff]
  rcases a with v₁ | ⟨u₁, v₁⟩ <;> rcases b with v₂ | ⟨u₂, v₂⟩ <;>
    rcases c with v₃ | ⟨u₃, v₃⟩ <;>
    simp only [slotBit, Option.orElse, Option.some.injEq, forall_eq'] at h <;>
    simp [slotToArrow, h]
  · -- (vertex, arrow, arrow): non-zero only when both arrows agree.
    by_cases e : u₂ = u₃ ∧ v₂ = v₃
    · obtain ⟨rfl, rfl⟩ := e; simp [h]
    · have hne : QuiverArrow.edge u₂ v₂ ≠ QuiverArrow.edge u₃ v₃ := by
        intro he; injection he with h1 h2; exact e ⟨h1, h2⟩
      split_ifs <;> simp [hne]
  · -- (arrow, vertex, arrow): likewise.
    by_cases e : u₁ = u₃ ∧ v₁ = v₃
    · obtain ⟨rfl, rfl⟩ := e; simp [h]
    · have hne : QuiverArrow.edge u₁ v₁ ≠ QuiverArrow.edge u₃ v₃ := by
        intro he; injection he with h1 h2; exact e ⟨h1, h2⟩
      split_ifs <;> simp [hne]
  · -- (arrow, arrow, arrow): the padding diagonal, read by the first arrow.
    by_cases e : (u₁ = u₂ ∧ v₁ = v₂) ∧ u₂ = u₃ ∧ v₂ = v₃
    · obtain ⟨⟨rfl, rfl⟩, rfl, rfl⟩ := e; simp [h]
    · simp only [e, ite_false]; split_ifs <;> rfl


/-- **The Grochow–Qiao encoder as a projection.** -/
def gqProjection (m : ℕ) : AdjProjection m (Fin (dimGQ m) × Fin (dimGQ m) × Fin (dimGQ m)) ℚ :=
  AdjProjection.ofLocal gqBit fun x adj => grochowQiaoEncode m adj x.1 x.2.1 x.2.2

/-- The projection computes the Grochow–Qiao encoding. -/
theorem gqProjection_tensor (m : ℕ) (adj : Fin m → Fin m → Bool) :
    (gqProjection m).tensor adj = grochowQiaoEncode m adj := by
  funext i j k
  exact congrFun (AdjProjection.eval_ofLocal
    (fun x adj adj' h => grochowQiaoEncode_local x.1 x.2.1 x.2.2 adj adj' h) adj) (i, j, k)

/-- The side is `m + m² ≤ 2 (m + 1)²`. -/
theorem dimGQ_le (m : ℕ) : dimGQ m ≤ 2 * (m + 1) ^ 2 := by
  have hsq : m * m ≤ (m + 1) ^ 2 := by
    rw [sq]; exact Nat.mul_le_mul (Nat.le_succ m) (Nat.le_succ m)
  have hm : m + 1 ≤ (m + 1) ^ 2 := Nat.le_self_pow (by decide) _
  unfold dimGQ
  generalize (m + 1) ^ 2 = t at hsq hm
  generalize m * m = q at hsq ⊢
  omega

/-- **GI ≤ TI over `ℚ`.** `DigraphIsoReducesToTI` is inhabited by the Grochow–Qiao
encoder, a projection to tensors of side `dimGQ m = m + m²`, with no
hypotheses. -/
theorem grochowQiao_reducesToTI : @DigraphIsoReducesToTI ℚ _ :=
  ⟨dimGQ, gqProjection, ⟨2, 2, dimGQ_le⟩, fun m hm adj => by
      rw [gqProjection_tensor]; exact grochowQiaoEncode_nonzero_of_pos_dim m hm adj,
    fun m adj₁ adj₂ => by
      rw [gqProjection_tensor, gqProjection_tensor]
      exact grochowQiaoEncode_iff_areTensorIsomorphic m adj₁ adj₂⟩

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
