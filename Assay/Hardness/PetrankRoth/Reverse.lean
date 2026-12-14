/-
  Assay - machine-checked cryptographic reference specifications
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/hatter6822/Orbcrypt/blob/main/LICENSE
-/

module

public import Assay.Hardness.GraphIso
public import Mathlib.Logic.Equiv.Fintype
public import Assay.Hardness.PetrankRoth.MarkerForcing

@[expose] public section

/-!
# Petrank–Roth reverse direction for simple graphs

If the encodings `prEncode m adj₁` and `prEncode m adj₂` of two simple
graphs (symmetric, loopless adjacency) are permutation-equivalent codeword
sets, then the graphs are isomorphic. Together with `prEncode_forward` this
gives a hypothesis-free reduction from simple-graph isomorphism to
codeword-set permutation equivalence, `petrankRoth_reducesToCodewordSetEquiv`.
Each codeword bit is a constant or the adjacency bit of its edge slot, at
positions given by arithmetic terms, so the encoder is a uniform projection
(`prUniform`, `prUniform_boolRows`).

## Proof outline

Let `π` map every codeword of `C₁ = prEncode m adj₁` into
`C₂ = prEncode m adj₂`. Both codes have `codeSizePR m` words, so `π` maps
`C₁` onto `C₂` and preserves column weights.

1. For an edge `{u, v}` of `adj₁`, the edge codeword of the slot `(u, v)` is
   true at three coordinates: the vertex columns of `u` and `v` and its
   incidence column. Its image is a word of `C₂` with three true coordinates,
   so it is the edge codeword of a present slot `(a, b)` of `adj₂`
   (`exists_present_edge_of_two_true`).
2. The incidence column has weight 1 in `C₁`, while the vertex columns of
   `a` and `b` have weight at least 2 in `C₂`
   (`one_lt_colWeight_of_present`). So `π` sends the incidence column to the
   incidence column, and the vertex columns of `u, v` to those of `a, b`
   (`exists_adj_of_mapsTo`).
3. On non-isolated vertices this defines a bijection, with inverse obtained
   from `π⁻¹`. Isolated vertices are matched arbitrarily by
   `Equiv.extendSubtype`, and the resulting permutation is an isomorphism
   (`prEncode_reverse`).

## Scope

The encoder ignores self-loops and edge orientation (see `PetrankRoth.lean`,
"Faithfulness"); `prEncode_not_faithful_on_loops` records the one-vertex
counterexample. The reverse direction is therefore stated for simple graphs.
-/

namespace Assay

namespace PetrankRoth

/-- A Boolean adjacency matrix is *simple* when it is symmetric and has no
self-loops. -/
structure IsSimpleAdj {m : ℕ} (adj : Fin m → Fin m → Bool) : Prop where
  /-- The matrix is symmetric. -/
  symm : ∀ i j, adj i j = adj j i
  /-- The diagonal is `false`. -/
  loopless : ∀ i, adj i i = false

/-- The Boolean adjacency matrix of a simple graph is symmetric and loopless. -/
theorem isSimpleAdj_adjBool {m : ℕ} (G : SimpleGraph (Fin m)) :
    IsSimpleAdj (adjBool G) where
  symm i j := decide_eq_decide.2 (G.adj_comm i j)
  loopless i := by simp [adjBool]

/-- Distinct coordinate kinds occupy distinct coordinates. -/
theorem prCoord_injective (m : ℕ) : Function.Injective (prCoord m) := by
  intro a b h
  have h' := congrArg (prCoordKind m) h
  rwa [prCoordKind_prCoord, prCoordKind_prCoord] at h'

/-- Distinct coordinates have distinct kinds. -/
theorem prCoordKind_injective (m : ℕ) : Function.Injective (prCoordKind m) := by
  intro a b h
  have h' := congrArg (prCoord m) h
  rwa [prCoord_prCoordKind, prCoord_prCoordKind] at h'

/-- The vertex codeword of `v` is true exactly at the vertex column of `v`. -/
theorem vertexCodeword_eq_true_iff (m : ℕ) (v : Fin m) (i : Fin (dimPR m)) :
    vertexCodeword m v i = true ↔ prCoordKind m i = .vertex v := by
  simp [vertexCodeword]

/-- The marker codeword of `(e, k)` is true exactly at the marker column
`(e, k)`. -/
theorem markerCodeword_eq_true_iff (m : ℕ) (e : Fin (numEdges m)) (k : Fin 3)
    (i : Fin (dimPR m)) :
    markerCodeword m e k i = true ↔ prCoordKind m i = .marker e k := by
  simp [markerCodeword]

/-- The sentinel codeword is true exactly at the sentinel column. -/
theorem sentinelCodeword_eq_true_iff (m : ℕ) (i : Fin (dimPR m)) :
    sentinelCodeword m i = true ↔ prCoordKind m i = .sentinel := by
  simp [sentinelCodeword]

/-- The true coordinates of an edge codeword: its incidence column, and, when
the edge is present, the vertex columns of its two endpoints. -/
theorem edgeCodeword_eq_true_iff (m : ℕ) (adj : Fin m → Fin m → Bool)
    (e : Fin (numEdges m)) (i : Fin (dimPR m)) :
    edgeCodeword m adj e i = true ↔
      prCoordKind m i = .incid e ∨
      (edgePresent m adj e = true ∧
        (prCoordKind m i = .vertex (edgeEndpoints m e).1 ∨
         prCoordKind m i = .vertex (edgeEndpoints m e).2)) := by
  obtain ⟨k, rfl⟩ : ∃ k, prCoord m k = i :=
    ⟨prCoordKind m i, prCoord_prCoordKind m i⟩
  rw [prCoordKind_prCoord]
  cases k with
  | vertex v => simp
  | incid e' => simp; exact eq_comm
  | marker e' k => simp
  | sentinel => simp

/-- A codeword of `prEncode m adj` that is true at two distinct coordinates is
the edge codeword of a present edge slot. Vertex, marker and sentinel words,
and absent-edge words, each have exactly one true coordinate. -/
theorem exists_present_edge_of_two_true (m : ℕ) (adj : Fin m → Fin m → Bool)
    (c : Fin (dimPR m) → Bool) (hc : c ∈ prEncode m adj)
    (i j : Fin (dimPR m)) (hij : i ≠ j) (hi : c i = true) (hj : c j = true) :
    ∃ e, edgePresent m adj e = true ∧ c = edgeCodeword m adj e := by
  -- Strategy: in every family except present edges, `c x = true` pins down
  -- `prCoordKind m x`, so `i` and `j` would have the same kind.
  have hsame : prCoordKind m i = prCoordKind m j → False :=
    fun h => hij (prCoordKind_injective m h)
  rw [mem_prEncode] at hc
  rcases hc with ⟨v, rfl⟩ | ⟨e, rfl⟩ | ⟨e, k, rfl⟩ | rfl
  · rw [vertexCodeword_eq_true_iff] at hi hj
    exact (hsame (hi.trans hj.symm)).elim
  · refine ⟨e, ?_, rfl⟩
    by_contra hp
    rw [Bool.not_eq_true] at hp
    rw [edgeCodeword_eq_true_iff, hp] at hi hj
    rcases hi with hi | ⟨hf, _⟩
    · rcases hj with hj | ⟨hf, _⟩
      · exact hsame (hi.trans hj.symm)
      · exact Bool.false_ne_true hf
    · exact Bool.false_ne_true hf
  · rw [markerCodeword_eq_true_iff] at hi hj
    exact (hsame (hi.trans hj.symm)).elim
  · rw [sentinelCodeword_eq_true_iff] at hi hj
    exact (hsame (hi.trans hj.symm)).elim

/-- An endpoint of a present edge has vertex-column weight at least 2: both
its vertex codeword and the edge codeword are true there. -/
theorem one_lt_colWeight_of_present (m : ℕ) (adj : Fin m → Fin m → Bool)
    (e : Fin (numEdges m)) (hp : edgePresent m adj e = true) (a : Fin m)
    (ha : a = (edgeEndpoints m e).1 ∨ a = (edgeEndpoints m e).2) :
    1 < colWeight (prEncode m adj) (prCoord m (.vertex a)) := by
  unfold colWeight
  rw [Finset.one_lt_card]
  refine ⟨vertexCodeword m a, ?_, edgeCodeword m adj e, ?_,
    vertexCodeword_ne_edgeCodeword m adj a e⟩
  · rw [Finset.mem_filter, mem_prEncode]
    exact ⟨Or.inl ⟨a, rfl⟩, by simp⟩
  · rw [Finset.mem_filter, mem_prEncode]
    refine ⟨Or.inr (Or.inl ⟨e, rfl⟩), ?_⟩
    rw [edgeCodeword_at_vertex, hp]
    rcases ha with rfl | rfl <;> simp

/-- A coordinate permutation mapping `prEncode m adj₁` into `prEncode m adj₂`
maps it onto `prEncode m adj₂`: both have `codeSizePR m` words. -/
theorem image_permuteCodeword_prEncode (m : ℕ) (adj₁ adj₂ : Fin m → Fin m → Bool)
    (π : Equiv.Perm (Fin (dimPR m)))
    (hπ : ∀ c ∈ prEncode m adj₁, permuteCodeword π c ∈ prEncode m adj₂) :
    (prEncode m adj₁).image (permuteCodeword π) = prEncode m adj₂ := by
  apply Finset.eq_of_subset_of_card_le
  · intro c hc
    rw [Finset.mem_image] at hc
    obtain ⟨c₀, h₀, rfl⟩ := hc
    exact hπ _ h₀
  · rw [Finset.card_image_of_injective _ (permuteCodeword_injective π),
      prEncode_card, prEncode_card]

/-- **Edge transfer.** Let `π` map `prEncode m adj₁` into `prEncode m adj₂`,
with `adj₁` loopless and `adj₂` symmetric. Then `π` sends the vertex columns
of every edge `u v` of `adj₁` to the vertex columns of an edge `u' v'` of
`adj₂`. -/
theorem exists_adj_of_mapsTo {m : ℕ} {adj₁ adj₂ : Fin m → Fin m → Bool}
    (h₁ : ∀ i, adj₁ i i = false) (h₂ : ∀ i j, adj₂ i j = adj₂ j i)
    (π : Equiv.Perm (Fin (dimPR m)))
    (hπ : ∀ c ∈ prEncode m adj₁, permuteCodeword π c ∈ prEncode m adj₂)
    {u v : Fin m} (huv : adj₁ u v = true) :
    ∃ u' v', π (prCoord m (.vertex u)) = prCoord m (.vertex u') ∧
      π (prCoord m (.vertex v)) = prCoord m (.vertex v') ∧ adj₂ u' v' = true := by
  -- Strategy: push the edge codeword of `(u, v)` through `π`; it lands on a
  -- present edge codeword of `adj₂` (three true coordinates), and column
  -- weights force the incidence column onto the incidence column.
  have hvu : v ≠ u := by
    rintro rfl
    rw [h₁] at huv
    exact Bool.false_ne_true huv
  set e := edgeIndex m u v hvu with he
  have hend : edgeEndpoints m e = (u, v) := edgeEndpoints_edgeIndex m u v hvu
  have hpres : edgePresent m adj₁ e = true := by
    simp only [edgePresent, hend]
    exact huv
  set c := edgeCodeword m adj₁ e with hcdef
  have hc : c ∈ prEncode m adj₁ := (mem_prEncode m adj₁ c).2 (Or.inr (Or.inl ⟨e, rfl⟩))
  set c' := permuteCodeword π c with hc'def
  have hc' : c' ∈ prEncode m adj₂ := hπ c hc
  have hval : ∀ x, c' (π x) = c x := fun x => by
    simp [hc'def, permuteCodeword_apply]
  have hcu : c (prCoord m (.vertex u)) = true := by
    simp [hcdef, hpres, hend]
  have hcv : c (prCoord m (.vertex v)) = true := by
    simp [hcdef, hpres, hend]
  have hci : c (prCoord m (.incid e)) = true := by
    simp [hcdef]
  have hne1 : π (prCoord m (.vertex u)) ≠ π (prCoord m (.incid e)) := by
    intro h
    have := prCoord_injective m (π.injective h)
    cases this
  obtain ⟨e', hp', hc'eq⟩ := exists_present_edge_of_two_true m adj₂ c' hc' _ _ hne1
    (by rw [hval]; exact hcu) (by rw [hval]; exact hci)
  -- The incidence column keeps weight 1.
  have hwi : colWeight (prEncode m adj₂) (π (prCoord m (.incid e))) = 1 := by
    rw [← image_permuteCodeword_prEncode m adj₁ adj₂ π hπ,
      colWeight_permuteCodeword_image, colWeight_prEncode_at_incid]
  -- The true coordinates of `c'`.
  have hclass : ∀ x, c' x = true →
      x = prCoord m (.incid e') ∨
      x = prCoord m (.vertex (edgeEndpoints m e').1) ∨
      x = prCoord m (.vertex (edgeEndpoints m e').2) := by
    intro x hx
    rw [hc'eq, edgeCodeword_eq_true_iff] at hx
    rcases hx with hk | ⟨_, hk | hk⟩
    · exact Or.inl (by rw [← hk, prCoord_prCoordKind])
    · exact Or.inr (Or.inl (by rw [← hk, prCoord_prCoordKind]))
    · exact Or.inr (Or.inr (by rw [← hk, prCoord_prCoordKind]))
  have hI : π (prCoord m (.incid e)) = prCoord m (.incid e') := by
    rcases hclass _ (by rw [hval]; exact hci) with h | h | h
    · exact h
    · have hw := one_lt_colWeight_of_present m adj₂ e' hp' _ (Or.inl rfl)
      rw [← h, hwi] at hw
      exact absurd hw (lt_irrefl 1)
    · have hw := one_lt_colWeight_of_present m adj₂ e' hp' _ (Or.inr rfl)
      rw [← h, hwi] at hw
      exact absurd hw (lt_irrefl 1)
  have hvert : ∀ w, c (prCoord m (.vertex w)) = true →
      ∃ w', π (prCoord m (.vertex w)) = prCoord m (.vertex w') ∧
        (w' = (edgeEndpoints m e').1 ∨ w' = (edgeEndpoints m e').2) := by
    intro w hw
    rcases hclass _ (by rw [hval]; exact hw) with h | h | h
    · rw [← hI] at h
      have := prCoord_injective m (π.injective h)
      cases this
    · exact ⟨_, h, Or.inl rfl⟩
    · exact ⟨_, h, Or.inr rfl⟩
  obtain ⟨u', hu', hu'e⟩ := hvert u hcu
  obtain ⟨v', hv', hv'e⟩ := hvert v hcv
  have hne : u' ≠ v' := by
    rintro rfl
    rw [← hv'] at hu'
    have := prCoord_injective m (π.injective hu')
    injection this with h
    exact hvu h.symm
  have hp'' : adj₂ (edgeEndpoints m e').1 (edgeEndpoints m e').2 = true := hp'
  refine ⟨u', v', hu', hv', ?_⟩
  rcases hu'e with rfl | rfl <;> rcases hv'e with rfl | rfl
  · exact absurd rfl hne
  · exact hp''
  · rw [h₂]; exact hp''
  · exact absurd rfl hne

/-- The vertex named by a coordinate kind, or `d` for a non-vertex column. -/
def PRCoordKind.vertexOr {m : ℕ} (d : Fin m) : PRCoordKind m → Fin m
  | .vertex w => w
  | _ => d

/-- **Reverse direction for simple graphs.** If the Petrank–Roth encodings
of two simple adjacency matrices are permutation-equivalent codeword sets,
the matrices are isomorphic. -/
theorem prEncode_reverse {m : ℕ} {adj₁ adj₂ : Fin m → Fin m → Bool}
    (h₁ : IsSimpleAdj adj₁) (h₂ : IsSimpleAdj adj₂)
    (hCE : ArePermEquivalent (prEncode m adj₁) (prEncode m adj₂)) :
    ∃ σ : Equiv.Perm (Fin m), ∀ i j, adj₁ i j = adj₂ (σ i) (σ j) := by
  -- Strategy: read a vertex map `f` off `π` and its inverse `g` off `π⁻¹`
  -- on non-isolated vertices (`exists_adj_of_mapsTo`), extend to a
  -- permutation with `Equiv.extendSubtype`, and check adjacency both ways.
  classical
  obtain ⟨π, hπ⟩ := hCE
  have hπinv : ∀ c ∈ prEncode m adj₂, permuteCodeword π⁻¹ c ∈ prEncode m adj₁ := by
    intro c hc
    rw [← image_permuteCodeword_prEncode m adj₁ adj₂ π hπ, Finset.mem_image] at hc
    obtain ⟨c₀, h₀, rfl⟩ := hc
    rwa [permuteCodeword_inv_apply]
  let f : Fin m → Fin m := fun u => (prCoordKind m (π (prCoord m (.vertex u)))).vertexOr u
  let g : Fin m → Fin m := fun u => (prCoordKind m (π⁻¹ (prCoord m (.vertex u)))).vertexOr u
  have key_f : ∀ u u', π (prCoord m (.vertex u)) = prCoord m (.vertex u') → f u = u' := by
    intro u u' h
    simp only [f, h, prCoordKind_prCoord, PRCoordKind.vertexOr]
  have key_g : ∀ u u', π⁻¹ (prCoord m (.vertex u)) = prCoord m (.vertex u') → g u = u' := by
    intro u u' h
    simp only [g, h, prCoordKind_prCoord, PRCoordKind.vertexOr]
  let N₁ : Fin m → Prop := fun u => ∃ v, adj₁ u v = true
  let N₂ : Fin m → Prop := fun u => ∃ v, adj₂ u v = true
  have hfN : ∀ u, N₁ u → π (prCoord m (.vertex u)) = prCoord m (.vertex (f u)) ∧ N₂ (f u) := by
    rintro u ⟨v, huv⟩
    obtain ⟨u', v', hu', -, hadj⟩ := exists_adj_of_mapsTo h₁.loopless h₂.symm π hπ huv
    rw [key_f u u' hu']
    exact ⟨hu', v', hadj⟩
  have hgN : ∀ u, N₂ u →
      π⁻¹ (prCoord m (.vertex u)) = prCoord m (.vertex (g u)) ∧ N₁ (g u) := by
    rintro u ⟨v, huv⟩
    obtain ⟨u', v', hu', -, hadj⟩ := exists_adj_of_mapsTo h₂.loopless h₁.symm π⁻¹ hπinv huv
    rw [key_g u u' hu']
    exact ⟨hu', v', hadj⟩
  have hgf : ∀ u, N₁ u → g (f u) = u := by
    intro u hu
    apply key_g
    rw [← (hfN u hu).1]
    simp
  have hfg : ∀ u, N₂ u → f (g u) = u := by
    intro u hu
    apply key_f
    rw [← (hgN u hu).1]
    simp
  let eN : {u // N₁ u} ≃ {u // N₂ u} :=
    { toFun := fun u => ⟨f u, (hfN u u.2).2⟩
      invFun := fun u => ⟨g u, (hgN u u.2).2⟩
      left_inv := fun u => Subtype.ext (hgf u u.2)
      right_inv := fun u => Subtype.ext (hfg u u.2) }
  let σ : Equiv.Perm (Fin m) := eN.extendSubtype
  have hσN : ∀ u (hu : N₁ u), σ u = f u := fun u hu => by
    simp only [σ]
    rw [Equiv.extendSubtype_apply_of_mem eN u hu]
    rfl
  have hσN' : ∀ u, N₂ (σ u) → N₁ u := by
    intro u hu
    by_contra hn
    exact Equiv.extendSubtype_not_mem eN u hn hu
  refine ⟨σ, fun i j => ?_⟩
  cases hij : adj₁ i j with
  | true =>
    have hNi : N₁ i := ⟨j, hij⟩
    have hNj : N₁ j := ⟨i, by rw [h₁.symm]; exact hij⟩
    obtain ⟨u', v', hu', hv', hadj⟩ := exists_adj_of_mapsTo h₁.loopless h₂.symm π hπ hij
    rw [hσN i hNi, hσN j hNj, key_f i u' hu', key_f j v' hv', hadj]
  | false =>
    symm
    by_contra hne
    rw [Bool.not_eq_false] at hne
    have hNi : N₁ i := hσN' i ⟨σ j, hne⟩
    have hNj : N₁ j := hσN' j ⟨σ i, by rw [h₂.symm]; exact hne⟩
    rw [hσN i hNi, hσN j hNj] at hne
    obtain ⟨a, b, ha, hb, hab⟩ := exists_adj_of_mapsTo h₂.loopless h₁.symm π⁻¹ hπinv hne
    have hi' : π⁻¹ (prCoord m (.vertex (f i))) = prCoord m (.vertex i) := by
      rw [← (hfN i hNi).1]
      simp
    have hj' : π⁻¹ (prCoord m (.vertex (f j))) = prCoord m (.vertex j) := by
      rw [← (hfN j hNj).1]
      simp
    rw [hi'] at ha
    rw [hj'] at hb
    have hia := prCoord_injective m ha
    have hjb := prCoord_injective m hb
    injection hia with hia
    injection hjb with hjb
    rw [← hia, ← hjb, hij] at hab
    exact Bool.false_ne_true hab

/-- Petrank–Roth for simple adjacency matrices: isomorphism iff
permutation-equivalent encodings. -/
theorem prEncode_iff {m : ℕ} {adj₁ adj₂ : Fin m → Fin m → Bool}
    (h₁ : IsSimpleAdj adj₁) (h₂ : IsSimpleAdj adj₂) :
    (∃ σ : Equiv.Perm (Fin m), ∀ i j, adj₁ i j = adj₂ (σ i) (σ j)) ↔
      ArePermEquivalent (prEncode m adj₁) (prEncode m adj₂) :=
  ⟨prEncode_forward m adj₁ adj₂, prEncode_reverse h₁ h₂⟩

/-- The Petrank–Roth encoding of a simple graph. -/
noncomputable def prEncodeGraph (m : ℕ) (G : SimpleGraph (Fin m)) :
    Finset (Fin (dimPR m) → Bool) :=
  prEncode m (adjBool G)

/-- Two simple graphs are isomorphic iff their Petrank–Roth encodings are
permutation-equivalent codeword sets. -/
theorem prEncodeGraph_iff {m : ℕ} (G₁ G₂ : SimpleGraph (Fin m)) :
    Nonempty (G₁ ≃g G₂) ↔
      ArePermEquivalent (prEncodeGraph m G₁) (prEncodeGraph m G₂) :=
  (digraphIso_adjBool_iff G₁ G₂).symm.trans
    (prEncode_iff (isSimpleAdj_adjBool G₁) (isSimpleAdj_adjBool G₂))

-- ============================================================================
-- The encoder as a uniform projection
-- ============================================================================

/-- The codewords of the Petrank–Roth encoding, indexed by kind: vertex,
edge slot, marker, sentinel. -/
abbrev PRWord (m : ℕ) :=
  Fin m ⊕ Fin (numEdges m) ⊕ (Fin (numEdges m) × Fin 3) ⊕ Unit

/-- There are `codeSizePR m` codeword indices. -/
theorem card_prWord (m : ℕ) : Fintype.card (PRWord m) = codeSizePR m := by
  simp only [Fintype.card_sum, Fintype.card_fin, Fintype.card_prod, Fintype.card_unit,
    codeSizePR]
  omega

/-- The codeword with a given index. -/
noncomputable def prWord (m : ℕ) (adj : Fin m → Fin m → Bool) :
    PRWord m → Fin (dimPR m) → Bool
  | .inl v => vertexCodeword m v
  | .inr (.inl e) => edgeCodeword m adj e
  | .inr (.inr (.inl (e, k))) => markerCodeword m e k
  | .inr (.inr (.inr ())) => sentinelCodeword m

/-- The indexed codewords are the encoding. -/
theorem image_prWord (m : ℕ) (adj : Fin m → Fin m → Bool) :
    Finset.univ.image (prWord m adj) = prEncode m adj := by
  ext c
  rw [mem_prEncode, Finset.mem_image]
  constructor
  · rintro ⟨w, -, rfl⟩
    rcases w with v | e | ⟨e, k⟩ | ⟨⟩
    · exact Or.inl ⟨v, rfl⟩
    · exact Or.inr (Or.inl ⟨e, rfl⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨e, k, rfl⟩))
    · exact Or.inr (Or.inr (Or.inr rfl))
  · rintro (⟨v, rfl⟩ | ⟨e, rfl⟩ | ⟨e, k, rfl⟩ | rfl)
    · exact ⟨.inl v, Finset.mem_univ _, rfl⟩
    · exact ⟨.inr (.inl e), Finset.mem_univ _, rfl⟩
    · exact ⟨.inr (.inr (.inl (e, k))), Finset.mem_univ _, rfl⟩
    · exact ⟨.inr (.inr (.inr ())), Finset.mem_univ _, rfl⟩

/-- Distinct indices give distinct codewords: the encoding has as many
words as there are indices (`prEncode_card`). -/
theorem prWord_injective (m : ℕ) (adj : Fin m → Fin m → Bool) :
    Function.Injective (prWord m adj) := by
  have hcard : (Finset.univ.image (prWord m adj)).card = (Finset.univ : Finset (PRWord m)).card := by
    rw [image_prWord, prEncode_card, Finset.card_univ, card_prWord]
  intro a b hab
  exact Finset.card_image_iff.1 hcard (Finset.mem_coe.2 (Finset.mem_univ a))
    (Finset.mem_coe.2 (Finset.mem_univ b)) hab

open ArithTerm

/-- The source of edge slot `e` is `e / (m - 1)`. -/
theorem edgeEndpoints_fst_val (m : ℕ) (e : Fin (numEdges m)) :
    (edgeEndpoints m e).1.val = e.val / (m - 1) := rfl

/-- The target of edge slot `e` is the `(e % (m - 1))`-th vertex other than
its source. -/
theorem edgeEndpoints_snd_val (m : ℕ) (e : Fin (numEdges m)) :
    (edgeEndpoints m e).2.val =
      if e.val % (m - 1) < e.val / (m - 1) then e.val % (m - 1) else e.val % (m - 1) + 1 := by
  have h1 : ((edgeSlotEquiv m) e).1.val = e.val / (m - 1) := rfl
  have h2 : ((edgeSlotEquiv m) e).2.val = e.val % (m - 1) := rfl
  show (otherVertex m _ _).val = _
  unfold otherVertex
  simp only [h1, h2]
  split_ifs <;> simp

/-- The number of edge slots, as a term. -/
def numEdgesT : ArithTerm 2 := size * (size - const 1)
/-- `[codeword r is an edge codeword]`. -/
def isEdgeT : ArithTerm 2 := ltT (var 0) (size + numEdgesT) * (const 1 - ltT (var 0) size)
/-- The source of the edge slot of row `r`: `(r - m) / (m - 1)`. -/
def srcPRT : ArithTerm 2 := (var 0 - size) / (size - const 1)
/-- The position of the target among the other vertices: `(r - m) % (m - 1)`. -/
def slotPRT : ArithTerm 2 := (var 0 - size) % (size - const 1)
/-- The target of the edge slot of row `r`: the slot position, skipping
the source. -/
def dstPRT : ArithTerm 2 := ite slotPRT srcPRT slotPRT (slotPRT + const 1)

/-- **The Petrank–Roth encoder as a uniform projection.** Codeword `r` is
the codeword owning column `r` (`rowWord`): it is `true` at column `r`, and
the edge codeword of slot `r - m` is also `true` at the vertex columns of the
slot's endpoints when the slot's adjacency bit is set. -/
def prUniform : UniformProjection 2 where
  side _ := size + const 4 * (size * (size - const 1)) + const 1
  reads := isEdgeT
  src := srcPRT
  dst := dstPRT
  val₀ := eqT (var 1) (var 0)
  val₁ := eqT (var 1) (var 0) +
    isEdgeT * ltT (var 1) size * (eqT (var 1) srcPRT + eqT (var 1) dstPRT)

/-- The column a codeword owns. -/
def wordKind (m : ℕ) : PRWord m → PRCoordKind m
  | .inl v => .vertex v
  | .inr (.inl e) => .incid e
  | .inr (.inr (.inl (e, k))) => .marker e k
  | .inr (.inr (.inr ())) => .sentinel

/-- A row that is not an edge row is the indicator of its own column. -/
theorem prUniform_entry_of_not_edge (m : ℕ) (adj : Fin m → Fin m → Bool) (r c : ℕ)
    (h : r < m ∨ m + numEdges m ≤ r) :
    prUniform.entry m adj ![r, c] = if c = r then 1 else 0 := by
  have hpos : prUniform.pos m ![r, c] = none := by
    unfold UniformProjection.pos
    refine dite_eq_right_iff.2 fun hc => absurd hc ?_
    simp only [prUniform, isEdgeT, numEdgesT, ArithTerm.eval_mul, ArithTerm.eval_ltT,
      ArithTerm.eval_sub, ArithTerm.eval_add, ArithTerm.eval_size, ArithTerm.eval_const,
      ArithTerm.eval_var, Matrix.cons_val_zero]
    unfold numEdges at h
    rintro ⟨h1, -⟩
    rcases h with h | h
    · simp [h] at h1
    · have : ¬ r < m + m * (m - 1) := by omega
      simp [this] at h1
  rw [UniformProjection.entry, hpos]
  simp [prUniform]

/-- Edge row `m + e` reads the adjacency bit of the endpoints of slot `e`. -/
theorem prUniform_pos_edge (m : ℕ) (e : Fin (numEdges m)) (c : ℕ) :
    prUniform.pos m ![m + e.val, c] = some (edgeEndpoints m e) := by
  have he := e.isLt
  have h1 := (edgeEndpoints m e).1.isLt
  have h2 := (edgeEndpoints m e).2.isLt
  rw [edgeEndpoints_fst_val] at h1
  rw [edgeEndpoints_snd_val] at h2
  unfold numEdges at he
  unfold UniformProjection.pos
  split_ifs with hcond
  · refine congrArg some (Prod.ext (Fin.ext ?_) (Fin.ext ?_)) <;>
      simp [prUniform, srcPRT, dstPRT, slotPRT, edgeEndpoints_fst_val, edgeEndpoints_snd_val]
  · refine absurd ?_ hcond
    simp only [prUniform, isEdgeT, numEdgesT, srcPRT, dstPRT, slotPRT, ArithTerm.eval_mul,
      ArithTerm.eval_ltT, ArithTerm.eval_sub, ArithTerm.eval_add, ArithTerm.eval_size,
      ArithTerm.eval_const, ArithTerm.eval_var, ArithTerm.eval_div, ArithTerm.eval_mod,
      ArithTerm.eval_ite, Matrix.cons_val_zero, Nat.add_sub_cancel_left]
    refine ⟨?_, h1, h2⟩
    have : ¬ m + e.val < m := by omega
    simp [he, this]

/-- The entries of edge row `m + e`. -/
theorem prUniform_entry_edge (m : ℕ) (adj : Fin m → Fin m → Bool) (e : Fin (numEdges m))
    (c : ℕ) :
    prUniform.entry m adj ![m + e.val, c] =
      (if c = m + e.val then 1 else 0) +
        if edgePresent m adj e ∧ c < m then
          (if c = (edgeEndpoints m e).1.val then 1 else 0) +
            (if c = (edgeEndpoints m e).2.val then 1 else 0)
        else 0 := by
  have he := e.isLt
  unfold numEdges at he
  have hne : ¬ m + e.val < m := by omega
  simp only [UniformProjection.entry, prUniform_pos_edge, Option.elim_some, edgePresent]
  by_cases hadj : adj (edgeEndpoints m e).1 (edgeEndpoints m e).2 <;>
    by_cases hc : c < m <;>
    simp [hadj, hc, prUniform, isEdgeT, numEdgesT, srcPRT, dstPRT, slotPRT, he, hne,
      edgeEndpoints_fst_val, edgeEndpoints_snd_val]
  split_ifs <;> simp_all

/-- A bit of a row that is not an edge row is set exactly at the row's own
column. -/
theorem prUniform_entry_pos_iff_of_not_edge (m : ℕ) (adj : Fin m → Fin m → Bool) (r c : ℕ)
    (h : r < m ∨ m + numEdges m ≤ r) :
    0 < prUniform.entry m adj ![r, c] ↔ c = r := by
  rw [prUniform_entry_of_not_edge m adj r c h]
  by_cases hc : c = r <;> simp [hc]

/-- The set bits of edge row `m + e`: its own column, and the endpoint
columns when the slot is present. -/
theorem prUniform_entry_pos_iff_edge (m : ℕ) (adj : Fin m → Fin m → Bool)
    (e : Fin (numEdges m)) (c : ℕ) :
    0 < prUniform.entry m adj ![m + e.val, c] ↔
      c = m + e.val ∨ (edgePresent m adj e = true ∧ c < m ∧
        (c = (edgeEndpoints m e).1.val ∨ c = (edgeEndpoints m e).2.val)) := by
  rw [prUniform_entry_edge]
  by_cases h0 : c = m + e.val <;> by_cases hp : edgePresent m adj e <;>
    by_cases hc : c < m <;> by_cases ha : c = (edgeEndpoints m e).1.val <;>
    by_cases hb : c = (edgeEndpoints m e).2.val <;> simp [h0, hp, hc, ha, hb] <;> simp_all

/-- Row `prCoord (wordKind w)` of the uniform projection is the codeword `w`. -/
theorem prUniform_entry_pos_iff_word (m : ℕ) (adj : Fin m → Fin m → Bool) (w : PRWord m)
    (K : PRCoordKind m) :
    0 < prUniform.entry m adj ![(prCoord m (wordKind m w)).val, (prCoord m K).val] ↔
      prWord m adj w (prCoord m K) = true := by
  rcases w with v | e | ⟨e, k⟩ | ⟨⟩
  · have := v.isLt
    rw [show (prCoord m (wordKind m (.inl v))).val = v.val from rfl,
      prUniform_entry_pos_iff_of_not_edge m adj v.val _ (Or.inl v.isLt)]
    rcases K with ⟨v', hv'⟩ | ⟨e', he'⟩ | ⟨⟨e', he'⟩, ⟨k', hk'⟩⟩ | _ <;>
      simp [prWord, Fin.ext_iff] <;> omega
  · have := e.isLt
    rw [show (prCoord m (wordKind m (.inr (.inl e)))).val = m + e.val from rfl,
      prUniform_entry_pos_iff_edge]
    rcases K with ⟨v', hv'⟩ | ⟨e', he'⟩ | ⟨⟨e', he'⟩, ⟨k', hk'⟩⟩ | _ <;>
      simp [prWord, Fin.ext_iff] <;>
      first | omega | (cases edgePresent m adj e <;> simp <;> omega)
  · have := e.isLt
    have := k.isLt
    rw [show (prCoord m (wordKind m (.inr (.inr (.inl (e, k)))))).val =
        m + numEdges m + 3 * e.val + k.val from rfl,
      prUniform_entry_pos_iff_of_not_edge m adj _ _ (Or.inr (by omega))]
    rcases K with ⟨v', hv'⟩ | ⟨e', he'⟩ | ⟨⟨e', he'⟩, ⟨k', hk'⟩⟩ | _ <;>
      simp [prWord, Fin.ext_iff] <;> omega
  · rw [show (prCoord m (wordKind m (.inr (.inr (.inr ()))))).val = m + 4 * numEdges m from rfl,
      prUniform_entry_pos_iff_of_not_edge m adj _ _ (Or.inr (by omega))]
    rcases K with ⟨v', hv'⟩ | ⟨e', he'⟩ | ⟨⟨e', he'⟩, ⟨k', hk'⟩⟩ | _ <;>
      simp [prWord] <;> omega

/-- The codeword of each column kind. -/
def kindWord (m : ℕ) : PRCoordKind m → PRWord m
  | .vertex v => .inl v
  | .incid e => .inr (.inl e)
  | .marker e k => .inr (.inr (.inl (e, k)))
  | .sentinel => .inr (.inr (.inr ()))

/-- Codewords and column kinds correspond. -/
def wordKindEquiv (m : ℕ) : PRWord m ≃ PRCoordKind m where
  toFun := wordKind m
  invFun := kindWord m
  left_inv w := by rcases w with v | e | ⟨e, k⟩ | ⟨⟩ <;> rfl
  right_inv K := by cases K <;> rfl

/-- Row `r` of the uniform projection is the codeword owning column `r`. -/
def rowWord (m : ℕ) : Fin (dimPR m) ≃ PRWord m :=
  (prCoordEquiv m).symm.trans (wordKindEquiv m).symm

/-- There are `dimPR m` codewords of length `dimPR m`. -/
theorem prUniform_sideAt (m : ℕ) (i : Fin 2) : prUniform.sideAt m i = dimPR m := rfl

/-- The uniform projection computes the Petrank–Roth codewords, row `r` being
the codeword that owns column `r`. -/
theorem prUniform_boolRows (m : ℕ) (adj : Fin m → Fin m → Bool) (r : Fin (dimPR m))
    (c : Fin (dimPR m)) :
    prUniform.boolRows m adj r c = prWord m adj (rowWord m r) c := by
  have hr : r = prCoord m (wordKind m (rowWord m r)) := by
    simp [rowWord, wordKindEquiv, prCoordEquiv, show ∀ K, wordKind m (kindWord m K) = K by
      intro K; cases K <;> rfl, prCoord_prCoordKind]
  have hc : c = prCoord m (prCoordKind m c) := (prCoord_prCoordKind m c).symm
  unfold UniformProjection.boolRows
  rw [Bool.eq_iff_iff, decide_eq_true_iff]
  conv_lhs => rw [show r.val = (prCoord m (wordKind m (rowWord m r))).val from congrArg _ hr,
    show c.val = (prCoord m (prCoordKind m c)).val from congrArg _ hc]
  rw [prUniform_entry_pos_iff_word, ← hc]

/-- **Petrank–Roth reduction.** Simple-graph isomorphism reduces to
codeword-set permutation equivalence by the uniform projection `prUniform`,
with `dimPR m = m + 4 m (m - 1) + 1` codewords of length `dimPR m`.
Hypothesis-free. -/
theorem petrankRoth_reducesToCodewordSetEquiv : GIReducesToCodewordSetEquiv := by
  have hrows : ∀ m (adj : Fin m → Fin m → Bool),
      prUniform.boolRows m adj = fun r => prWord m adj (rowWord m r) := fun m adj =>
    funext fun r => funext fun c => prUniform_boolRows m adj r c
  have himage : ∀ m (adj : Fin m → Fin m → Bool),
      Finset.univ.image (prUniform.boolRows m adj) = prEncode m adj := by
    intro m adj
    have h : Finset.univ.image (fun r => prWord m adj (rowWord m r)) = prEncode m adj := by
      rw [← image_prWord]
      refine Finset.ext fun c => ?_
      simp only [Finset.mem_image, Finset.mem_univ, true_and]
      exact (rowWord m).exists_congr_left.trans (by simp)
    rw [hrows]
    exact h
  refine ⟨prUniform, fun m => ?_, fun m G => ?_, fun m G₁ G₂ => ?_⟩
  · rw [prUniform_sideAt]; unfold dimPR; omega
  · rw [hrows]
    exact (prWord_injective m _).comp (rowWord m).injective
  · rw [himage, himage]
    exact prEncodeGraph_iff G₁ G₂

-- ============================================================================
-- Directed graphs with self-loops: the encoder is not faithful.
-- ============================================================================

/-- On one vertex there are no edge slots, so the encoding forgets the
self-loop. -/
theorem prEncode_one_eq (adj₁ adj₂ : Fin 1 → Fin 1 → Bool) :
    prEncode 1 adj₁ = prEncode 1 adj₂ := by
  have : IsEmpty (Fin (numEdges 1)) := by
    rw [show numEdges 1 = 0 from rfl]
    infer_instance
  unfold prEncode
  congr 3

/-- The encoder does not reduce isomorphism of directed graphs with
self-loops: the one-vertex graphs with and without a loop are not
isomorphic but have equal encodings. -/
theorem prEncode_not_faithful_on_loops :
    ¬ ∀ adj₁ adj₂ : Fin 1 → Fin 1 → Bool,
      ArePermEquivalent (prEncode 1 adj₁) (prEncode 1 adj₂) →
        ∃ σ : Equiv.Perm (Fin 1), ∀ i j, adj₁ i j = adj₂ (σ i) (σ j) := by
  intro h
  obtain ⟨σ, hσ⟩ := h (fun _ _ => true) (fun _ _ => false) (by
    rw [prEncode_one_eq (fun _ _ => true) (fun _ _ => false)]
    exact arePermEquivalent_refl _)
  exact Bool.noConfusion (hσ 0 0)

end PetrankRoth
end Assay
