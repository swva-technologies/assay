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
* `GrochowQiao.gqUniform`, `GrochowQiao.gqUniform_tensor`: the encoding is a
  uniform projection; every coefficient reads at most one adjacency bit, at a
  position given by arithmetic terms (coefficients with two distinct arrow
  slots are `0`).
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

open ArithTerm

/-- `1` on arrow slots (index at least `m`), `0` on vertex slots. -/
def arrT (t : ArithTerm 3) : ArithTerm 3 := const 1 - ltT t size
/-- Source vertex of an arrow slot. -/
def srcT (t : ArithTerm 3) : ArithTerm 3 := (t - size) / size
/-- Target vertex of an arrow slot. -/
def dstT (t : ArithTerm 3) : ArithTerm 3 := (t - size) % size

/-- **The Grochow–Qiao encoder as a uniform projection.** Slot `t < m` is
the vertex `t`; slot `m + m·u + v` is the arrow `(u, v)`. A coefficient with
an arrow slot reads the bit of its first arrow slot. -/
def gqUniform : UniformProjection 3 where
  side _ := size + size * size
  reads := ltT (const 0) (arrT (var 0) + arrT (var 1) + arrT (var 2))
  src := ite (const 0) (arrT (var 0)) (srcT (var 0))
    (ite (const 0) (arrT (var 1)) (srcT (var 1)) (srcT (var 2)))
  dst := ite (const 0) (arrT (var 0)) (dstT (var 0))
    (ite (const 0) (arrT (var 1)) (dstT (var 1)) (dstT (var 2)))
  val₀ := (const 1 - arrT (var 0)) * (const 1 - arrT (var 1)) * (const 1 - arrT (var 2)) *
      eqT (var 0) (var 1) * eqT (var 1) (var 2) +
    const 2 * arrT (var 0) * arrT (var 1) * arrT (var 2) * eqT (var 0) (var 1) * eqT (var 1) (var 2)
  val₁ := (const 1 - arrT (var 0)) * arrT (var 1) * arrT (var 2) * eqT (var 1) (var 2) *
      eqT (var 0) (srcT (var 1)) +
    arrT (var 0) * (const 1 - arrT (var 1)) * arrT (var 2) * eqT (var 0) (var 2) *
      eqT (dstT (var 0)) (var 1)

/-- The number of the vertex slot of `v` is `v`. -/
theorem slot_vertex_val {m : ℕ} (v : Fin m) : ((slotEquiv m).symm (.vertex v)).val = v.val := rfl
/-- The number of the arrow slot of `(u, v)` is `m + u·m + v`. -/
theorem slot_arrow_val {m : ℕ} (u v : Fin m) :
    ((slotEquiv m).symm (.arrow u v)).val = m + u.val * m + v.val := rfl

/-- The source of an arrow slot number. -/
theorem arrow_div {m : ℕ} (u v : Fin m) : (m + u.val * m + v.val - m) / m = u.val := by
  have hv := v.isLt
  rw [show m + u.val * m + v.val - m = v.val + u.val * m by omega,
    Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt hv, Nat.zero_add]
/-- The target of an arrow slot number. -/
theorem arrow_mod {m : ℕ} (u v : Fin m) : (m + u.val * m + v.val - m) % m = v.val := by
  rw [show m + u.val * m + v.val - m = v.val + u.val * m by omega,
    Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt v.isLt]

/-- Arrow slot numbers are at least `m`. -/
theorem arrow_not_lt {m : ℕ} (u v : Fin m) : ¬ (m + u.val * m + v.val < m) := by omega
/-- Vertex and arrow slot numbers differ. -/
theorem vertex_ne_arrow {m : ℕ} (w u v : Fin m) : w.val ≠ m + u.val * m + v.val := by
  have := w.isLt; omega
/-- Arrow slot numbers are equal iff the arrows are. -/
theorem arrow_eq_iff {m : ℕ} (u v u' v' : Fin m) :
    m + u.val * m + v.val = m + u'.val * m + v'.val ↔ u = u' ∧ v = v' := by
  constructor
  · intro h
    have h1 := congrArg (fun t => (t - m) / m) h
    have h2 := congrArg (fun t => (t - m) % m) h
    simp only [arrow_div, arrow_mod] at h1 h2
    exact ⟨Fin.ext h1, Fin.ext h2⟩
  · rintro ⟨rfl, rfl⟩; rfl

/-- **The uniform projection computes the Grochow–Qiao encoding.** -/
theorem gqUniform_entry {m : ℕ} (adj : Fin m → Fin m → Bool) (i j k : Fin (dimGQ m)) :
    (gqUniform.entry m adj ![i.val, j.val, k.val] : ℚ) = grochowQiaoEncode m adj i j k := by
  obtain ⟨a, rfl⟩ := (slotEquiv m).symm.surjective i
  obtain ⟨b, rfl⟩ := (slotEquiv m).symm.surjective j
  obtain ⟨c, rfl⟩ := (slotEquiv m).symm.surjective k
  unfold grochowQiaoEncode pathSlotStructureConstant ambientSlotStructureConstant
  simp only [Equiv.apply_symm_apply, (slotEquiv m).symm.injective.eq_iff]
  rcases a with v₁ | ⟨u₁, v₁⟩ <;> rcases b with v₂ | ⟨u₂, v₂⟩ <;>
    rcases c with v₃ | ⟨u₃, v₃⟩ <;>
    simp [UniformProjection.entry, UniformProjection.pos, gqUniform, arrT, srcT, dstT,
      slot_vertex_val, slot_arrow_val, arrow_div, arrow_mod, slotToArrow, arrow_not_lt,
      vertex_ne_arrow, (vertex_ne_arrow _ _ _).symm, arrow_eq_iff, Fin.val_inj]
  all_goals (try intro _)
  all_goals (split_ifs <;> simp_all)

/-- The side of `gqUniform` is `dimGQ m = m + m²`. -/
theorem gqUniform_sideAt (m : ℕ) : gqUniform.sideAt m 0 = dimGQ m := rfl

/-- The tensor of the uniform projection is the Grochow–Qiao encoding. -/
theorem gqUniform_tensor (m : ℕ) (adj : Fin m → Fin m → Bool) :
    gqUniform.tensor ℚ m adj = grochowQiaoEncode m adj :=
  funext fun i => funext fun j => funext fun k => gqUniform_entry adj i j k

/-- **GI ≤ TI over `ℚ`.** `DigraphIsoReducesToTI` is inhabited by the Grochow–Qiao
encoder, the uniform projection `gqUniform` to tensors of side
`dimGQ m = m + m²`, with no hypotheses. -/
theorem grochowQiao_reducesToTI : @DigraphIsoReducesToTI ℚ _ :=
  ⟨gqUniform, fun m hm adj => by
      rw [gqUniform_tensor]; exact grochowQiaoEncode_nonzero_of_pos_dim m hm adj,
    fun m adj₁ adj₂ => by
      rw [gqUniform_tensor, gqUniform_tensor]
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
