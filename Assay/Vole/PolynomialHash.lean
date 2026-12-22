/-
  Assay - machine-checked cryptographic reference specifications
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/hatter6822/Orbcrypt/blob/main/LICENSE
-/

module
public import Assay.Vole.Protocol
public import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Tactic.LinearCombination

/-!
# Polynomial-evaluation hashes for the consistency check

FAEST's VOLE hash is not a uniform matrix: it reads the first `N` entries of a vector as the
coefficients of a polynomial and evaluates it at points drawn from the challenge. Row `r` of the
hash of `x : Fin (N + m) → F`, under the key `(sd, s₀, p)`, is

  `sd r · P(s₀) + P(pt p r) + x (N + r)`,  `P(t) = Σ_{i < N} x i · t^(N - 1 - i)`

(`polyHash`): the Horner value at `s₀`, weighted by `sd r`, plus the Horner value at a point
`pt p r` of the row, plus a mask entry. The family catches nonzero vectors: if the polynomial
part is nonzero, the keys with every row zero either have `s₀` a root (at most `N - 1` of
them) or have `sd` fixed by `(s₀, p)`; if it is zero, some mask entry is nonzero and no key
passes. Under a uniform key the probability is at most `(N - 1)/|F| + |F|^-m`.

The schemes apply such a hash to field elements that are themselves `K`-linear images of the
committed bits (FAEST's masks are lifts of bits). `catchesNonzero_mul` composes: a family over
`F` that catches nonzero vectors, after a lift matrix that keeps nonzero bits nonzero, catches
nonzero bits. `packLift` is such a matrix: it keeps `N` bits and packs blocks of `k` bits
into field elements through independent elements `b` (a basis of `F` over `K`, as for VOLE
masks), and it keeps nonzero bits nonzero (`hashF_packLift_ne_zero`).

## Main definitions

* `Assay.Vole.hornerValue`, `Assay.Vole.polyHash`, `Assay.Vole.packLift`.

## Main results

* `Assay.Vole.hashF_polyHash` — row `r` of the hash, as above.
* `Assay.Vole.catchesNonzero_polyHash` — the family catches nonzero vectors with
  `(N - 1) |F|^m |P| + |F| |P|` exceptions among `|F|^(m+1) |P|` keys.
* `Assay.Vole.catchesNonzero_mul` — composition with a lift matrix.
* `Assay.Vole.catchesNonzero_comp_equiv` — keys read through a bijection (such as keys decoded
  from bytes) keep the bound.
* `Assay.Vole.hashF_packLift_ne_zero` — packing blocks of bits through elements independent
  over the bits' field keeps nonzero bits nonzero, as `catchesNonzero_mul` needs.
* `Assay.Vole.batchesNonzero_twoPointBatch` — the batching vector of FAEST's ZK hash,
  `r₀ s^(c-1-j) + r₁ t^(c-1-j)` (`twoPointBatch`), cancels a nonzero vector for at most
  `(c - 1) |F|² |T| + |F|² |T|` of the `|F|³ |T|` keys `(r₀, r₁, s, t)`; with an injective
  `ιT`, for at most `|F|² |T| + c (c - 1) |F|²` (`batchesNonzero_twoPointBatch_of_injective`).
-/

@[expose] public section

namespace Assay.Vole

open Finset Polynomial

variable {F : Type*} [Field F] {N m : ℕ}

/-- The polynomial with coefficients `x 0, …, x (N-1)` (leading first), at `t`:
`Σ_{i < N} x i · t^(N - 1 - i)`. -/
def hornerValue (x : Fin (N + m) → F) (t : F) : F :=
  ∑ i : Fin N, x (Fin.castAdd m i) * t ^ (N - 1 - (i : ℕ))

/-- The polynomial-evaluation hash under the key `(sd, s₀, p)`: row `r` has coefficient
`sd r · s₀^(N-1-i) + (pt p r)^(N-1-i)` at position `i < N` and `1` at the mask position
`N + r`. -/
def polyHash {P : Type*} (pt : P → Fin m → F) (k : (Fin m → F) × F × P) (r : Fin m) :
    Fin (N + m) → F :=
  Fin.addCases (fun i : Fin N => k.1 r * k.2.1 ^ (N - 1 - (i : ℕ)) + pt k.2.2 r ^ (N - 1 - (i : ℕ)))
    (fun j => if j = r then 1 else 0)

/-- Row `r` of the polynomial hash: `sd r · P(s₀) + P(pt p r) + x (N + r)`. -/
theorem hashF_polyHash {P : Type*} (pt : P → Fin m → F) (k : (Fin m → F) × F × P)
    (x : Fin (N + m) → F) (r : Fin m) :
    hashF (polyHash pt k) x r =
      k.1 r * hornerValue x k.2.1 + hornerValue x (pt k.2.2 r) + x (Fin.natAdd N r) := by
  -- Split the positions into the polynomial part and the masks.
  simp only [hashF, polyHash, hornerValue, Fin.sum_univ_add, Fin.addCases_left,
    Fin.addCases_right, add_mul, Finset.sum_add_distrib, Finset.mul_sum, ite_mul, one_mul,
    zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  congr 1
  congr 1 <;> exact Finset.sum_congr rfl fun i _ => by ring

/-- The polynomial whose value `hornerValue` computes. -/
noncomputable def hornerPoly (x : Fin (N + m) → F) : F[X] :=
  ∑ i : Fin N, C (x (Fin.castAdd m i)) * X ^ (N - 1 - (i : ℕ))

/-- `hornerPoly x` evaluates to `hornerValue x`. -/
theorem eval_hornerPoly (x : Fin (N + m) → F) (t : F) :
    (hornerPoly x).eval t = hornerValue x t := by
  simp [hornerPoly, hornerValue, eval_finsetSum]

/-- `hornerPoly x` has degree at most `N - 1`. -/
theorem natDegree_hornerPoly_le (x : Fin (N + m) → F) : (hornerPoly x).natDegree ≤ N - 1 := by
  -- Each term has degree at most `N - 1 - i ≤ N - 1`.
  refine natDegree_sum_le_of_forall_le _ _ fun i _ => (natDegree_C_mul_X_pow_le _ _).trans ?_
  omega

/-- The coefficient of `t^(N-1-i)` in `hornerPoly x` is `x i`. -/
theorem coeff_hornerPoly (x : Fin (N + m) → F) (i : Fin N) :
    (hornerPoly x).coeff (N - 1 - (i : ℕ)) = x (Fin.castAdd m i) := by
  -- Only the term of `i` has exponent `N - 1 - i`.
  rw [hornerPoly, finsetSum_coeff, Finset.sum_eq_single i (fun j _ hj => by
    rw [coeff_C_mul_X_pow, ite_eq_right_iff]
    intro h
    exact absurd (Fin.ext (by omega)) hj) (by simp)]
  simp

/-- A nonzero coefficient makes `hornerPoly x` nonzero. -/
theorem hornerPoly_ne_zero {x : Fin (N + m) → F} {i : Fin N} (hi : x (Fin.castAdd m i) ≠ 0) :
    hornerPoly x ≠ 0 := fun h => hi (by rw [← coeff_hornerPoly x i, h, coeff_zero])

/-- Hashing after a lift matrix is hashing with the product matrix. -/
theorem hashF_hashF {L L' : ℕ} (G : Fin m → Fin L' → F) (M : Fin L' → Fin L → F)
    (v : Fin L → F) :
    hashF (fun r i => ∑ j, G r j * M j i) v = hashF G (hashF M v) := by
  -- Swap the two sums.
  funext r
  simp only [hashF, Finset.sum_mul, Finset.mul_sum, mul_assoc]
  exact Finset.sum_comm

/-- **Composition with a lift matrix.** A family over `F` that catches nonzero vectors, applied
after a matrix `M` that maps nonzero bits (read in `F`) to nonzero vectors, catches nonzero bits
with the same number of exceptions. -/
theorem catchesNonzero_mul [DecidableEq F] {K : Type*} [Field K] [Algebra K F] {C : Type*}
    [Fintype C] {L L' : ℕ} {G : C → Fin m → Fin L' → F} {n : ℕ} (hG : CatchesNonzero F G n)
    (M : Fin L' → Fin L → F) (hM : ∀ w : Fin L → K, w ≠ 0 → hashF M (liftBits w) ≠ 0) :
    CatchesNonzero K (fun h r i => ∑ j, G h r j * M j i) n := by
  -- A key that kills `w` kills its nonzero lift `M w`.
  intro w hw
  refine (Finset.card_le_card fun h hh => ?_).trans (hG _ (hM w hw))
  simp only [mem_filter, mem_univ, true_and, hashF_hashF] at hh ⊢
  exact hh

/-- **Reindexing the keys.** A family that catches nonzero vectors still does, with the same
number of exceptions, when its keys are read through an equivalence (for example, keys parsed
from uniform challenge bytes). -/
theorem catchesNonzero_comp_equiv [DecidableEq F] {K : Type*} [Field K] [Algebra K F]
    {C D : Type*} [Fintype C] [Fintype D] {L : ℕ} {G : D → Fin m → Fin L → F} {n : ℕ}
    (hG : CatchesNonzero K G n) (e : C ≃ D) : CatchesNonzero K (fun c => G (e c)) n := by
  classical
  -- The keys of `C` that kill `w` are mapped injectively to keys of `D` that kill `w`.
  intro w hw
  refine (Finset.card_le_card_of_injOn e (fun c hc => ?_) e.injective.injOn).trans (hG w hw)
  simpa using hc

/-! ## Packing bits into field elements -/

/-- The lift that keeps `N` bits as they are and packs `M` blocks of `k` bits into field
elements through `b`: output `N + a` is `Σ_c b c · w (N + k a + c)` (blocks indexed by
`finProdFinEquiv`). -/
def packLift {M k : ℕ} (b : Fin k → F) (o : Fin (N + M)) (i : Fin (N + M * k)) : F :=
  Fin.addCases (fun o' : Fin N => Fin.addCases (fun i' : Fin N => if i' = o' then 1 else 0)
      (fun _ => 0) i)
    (fun a : Fin M => Fin.addCases (fun _ => 0)
      (fun j => if (finProdFinEquiv.symm j).1 = a then b (finProdFinEquiv.symm j).2 else 0) i) o

/-- The packed vector: the first `N` entries unchanged, then block `a` packed through `b`. -/
theorem hashF_packLift {M k : ℕ} (b : Fin k → F) (v : Fin (N + M * k) → F) :
    hashF (packLift (N := N) (M := M) b) v =
      Fin.addCases (fun o : Fin N => v (Fin.castAdd _ o))
        (fun a : Fin M => ∑ c, b c * v (Fin.natAdd N (finProdFinEquiv (a, c)))) := by
  -- Positions outside the output's block contribute nothing.
  funext o
  refine Fin.addCases (fun o => ?_) (fun a => ?_) o
  · simp [hashF, packLift, Fin.sum_univ_add, ite_mul, Finset.sum_ite_eq']
  · simp only [hashF, packLift, Fin.sum_univ_add, Fin.addCases_left, Fin.addCases_right, zero_mul,
      Finset.sum_const_zero, zero_add, ite_mul]
    rw [← finProdFinEquiv.sum_comp, Fintype.sum_prod_type]
    simp

/-- **Packing through independent elements keeps nonzero bits nonzero.** If `b` is linearly
independent over `K`, a nonzero bit vector packs to a nonzero vector. -/
theorem hashF_packLift_ne_zero {K : Type*} [Field K] [Algebra K F] {M k : ℕ} {b : Fin k → F}
    (hb : LinearIndependent K b) {w : Fin (N + M * k) → K} (hw : w ≠ 0) :
    hashF (packLift (N := N) (M := M) b) (liftBits w) ≠ 0 := by
  -- A nonzero kept bit shows directly; a nonzero packed bit makes its block's combination
  -- nonzero by independence.
  intro h
  apply hw
  funext i
  refine Fin.addCases (fun i => ?_) (fun j => ?_) i
  · have := congrFun h (Fin.castAdd M i)
    simp only [hashF_packLift, Fin.addCases_left, Pi.zero_apply, liftBits] at this
    rw [Pi.zero_apply]
    exact (algebraMap K F).injective (by rw [this, map_zero])
  · obtain ⟨⟨a, c⟩, rfl⟩ := finProdFinEquiv.surjective j
    have := congrFun h (Fin.natAdd N a)
    simp only [hashF_packLift, Fin.addCases_right, Pi.zero_apply] at this
    have hsum : ∑ c', w (Fin.natAdd N (finProdFinEquiv (a, c'))) • b c' = 0 := by
      rw [← this]
      exact Finset.sum_congr rfl fun c' _ => by rw [Algebra.smul_def, mul_comm]; rfl
    exact Fintype.linearIndependent_iff.1 hb _ hsum c

variable [Fintype F] [DecidableEq F]

/-- **The polynomial hash catches nonzero vectors**: for `x ≠ 0`, at most
`(N - 1) |F|^m |P| + |F| |P|` keys `(sd, s₀, p)` hash `x` to zero, among `|F|^(m+1) |P|`. -/
theorem catchesNonzero_polyHash {P : Type*} [Fintype P] (pt : P → Fin m → F) :
    CatchesNonzero F (polyHash (N := N) pt)
      ((N - 1) * Fintype.card F ^ m * Fintype.card P + Fintype.card F * Fintype.card P) := by
  classical
  -- Either the polynomial part is zero (then a mask entry is nonzero and no key passes), or
  -- a passing key has `s₀` a root, or has `sd` fixed by `(s₀, p)`.
  intro w hw
  have hlift : liftBits (F := F) w = w := funext fun i => rfl
  rw [hlift]
  by_cases ha : ∀ i : Fin N, w (Fin.castAdd m i) = 0
  · -- Some mask entry is nonzero.
    obtain ⟨r, hr⟩ : ∃ r : Fin m, w (Fin.natAdd N r) ≠ 0 := by
      by_contra h
      push Not at h
      exact hw (funext fun i => Fin.addCases (fun i => ha i) (fun r => h r) i)
    have hzero : ∀ t, hornerValue w t = 0 := fun t => by
      simp [hornerValue, ha]
    refine (Finset.card_eq_zero.2 (Finset.filter_eq_empty_iff.2 fun k _ hk => hr ?_)).le.trans
      (Nat.zero_le _)
    have := congrFun hk r
    rwa [hashF_polyHash, hzero, hzero, mul_zero, zero_add, zero_add] at this
  push Not at ha
  obtain ⟨i, hi⟩ := ha
  have hP := hornerPoly_ne_zero hi
  set roots := univ.filter fun s : F => hornerValue w s = 0 with hroots
  have hcard : roots.card ≤ N - 1 := by
    calc roots.card ≤ (hornerPoly w).roots.toFinset.card := by
          refine Finset.card_le_card fun s hs => ?_
          simp only [hroots, mem_filter, mem_univ, true_and] at hs
          simp [Multiset.mem_toFinset, mem_roots hP, IsRoot, eval_hornerPoly, hs]
      _ ≤ Multiset.card (hornerPoly w).roots := Multiset.toFinset_card_le _
      _ ≤ (hornerPoly w).natDegree := card_roots' _
      _ ≤ N - 1 := natDegree_hornerPoly_le w
  -- The key `sd` that a pair `(s₀, p)` with `P(s₀) ≠ 0` forces.
  let sdOf : F × P → Fin m → F := fun y r =>
    -(hornerValue w (pt y.2 r) + w (Fin.natAdd N r)) / hornerValue w y.1
  have hsub : (univ.filter fun k : (Fin m → F) × F × P => hashF (polyHash pt k) w = 0) ⊆
      (univ ×ˢ (roots ×ˢ univ)) ∪
        (univ : Finset (F × P)).image fun y => (sdOf y, y.1, y.2) := by
    intro k hk
    simp only [mem_filter, mem_univ, true_and] at hk
    by_cases h0 : hornerValue w k.2.1 = 0
    · exact mem_union_left _ (by simp [hroots, h0])
    · refine mem_union_right _ (mem_image.2 ⟨(k.2.1, k.2.2), mem_univ _, ?_⟩)
      obtain ⟨sd, s0, p⟩ := k
      simp only [Prod.mk.injEq, and_true]
      funext r
      have := congrFun hk r
      rw [hashF_polyHash, Pi.zero_apply] at this
      simp only at this h0 ⊢
      rw [show sdOf (s0, p) r = -(hornerValue w (pt p r) + w (Fin.natAdd N r)) /
        hornerValue w s0 from rfl, div_eq_iff h0]
      linear_combination -this
  refine (Finset.card_le_card hsub).trans ((card_union_le _ _).trans (add_le_add ?_ ?_))
  · rw [card_product, card_product, card_univ, card_univ, Fintype.card_fun, Fintype.card_fin]
    calc Fintype.card F ^ m * (roots.card * Fintype.card P)
        ≤ Fintype.card F ^ m * ((N - 1) * Fintype.card P) := by gcongr
      _ = (N - 1) * Fintype.card F ^ m * Fintype.card P := by ring
  · exact card_image_le.trans (by rw [card_univ, Fintype.card_prod])

/-- **The polynomial hash catches nonzero vectors, with the points' randomness**: if at most `B`
of the points `p` make every row's polynomial part `P(pt p r) + x (N + r)` vanish, for every
nonzero polynomial part `P` with a root (so not constant), then for `x ≠ 0` at most `(N - 1) |F|^m B + |F| |P|` keys hash `x`
to zero. With `m` independent uniform points, `B` is about `(N - 1)^m |P| / |F|^m`, so the share
of bad keys is about `|F|^-m`, as for a uniform matrix. -/
theorem catchesNonzero_polyHash_of_points {P : Type*} [Fintype P] (pt : P → Fin m → F) {B : ℕ}
    (hB : ∀ w : Fin (N + m) → F, (∃ i : Fin N, w (Fin.castAdd m i) ≠ 0) →
      (∃ s, hornerValue w s = 0) →
      (univ.filter fun p => ∀ r, hornerValue w (pt p r) + w (Fin.natAdd N r) = 0).card ≤ B) :
    CatchesNonzero F (polyHash (N := N) pt)
      ((N - 1) * Fintype.card F ^ m * B + Fintype.card F * Fintype.card P) := by
  classical
  -- As `catchesNonzero_polyHash`, but a key with `P(s₀) = 0` must also have points on which
  -- every row's polynomial part vanishes: at most `B` of them.
  intro w hw
  have hlift : liftBits (F := F) w = w := funext fun i => rfl
  rw [hlift]
  by_cases ha : ∀ i : Fin N, w (Fin.castAdd m i) = 0
  · -- Some mask entry is nonzero.
    obtain ⟨r, hr⟩ : ∃ r : Fin m, w (Fin.natAdd N r) ≠ 0 := by
      by_contra h
      push Not at h
      exact hw (funext fun i => Fin.addCases (fun i => ha i) (fun r => h r) i)
    have hzero : ∀ t, hornerValue w t = 0 := fun t => by
      simp [hornerValue, ha]
    refine (Finset.card_eq_zero.2 (Finset.filter_eq_empty_iff.2 fun k _ hk => hr ?_)).le.trans
      (Nat.zero_le _)
    have := congrFun hk r
    rwa [hashF_polyHash, hzero, hzero, mul_zero, zero_add, zero_add] at this
  push Not at ha
  have hBw := hB w ha
  obtain ⟨i, hi⟩ := ha
  have hP := hornerPoly_ne_zero hi
  set roots := univ.filter fun s : F => hornerValue w s = 0 with hroots
  set good := univ.filter fun p => ∀ r, hornerValue w (pt p r) + w (Fin.natAdd N r) = 0
    with hgood
  have hcard : roots.card ≤ N - 1 := by
    calc roots.card ≤ (hornerPoly w).roots.toFinset.card := by
          refine Finset.card_le_card fun s hs => ?_
          simp only [hroots, mem_filter, mem_univ, true_and] at hs
          simp [Multiset.mem_toFinset, mem_roots hP, IsRoot, eval_hornerPoly, hs]
      _ ≤ Multiset.card (hornerPoly w).roots := Multiset.toFinset_card_le _
      _ ≤ (hornerPoly w).natDegree := card_roots' _
      _ ≤ N - 1 := natDegree_hornerPoly_le w
  let sdOf : F × P → Fin m → F := fun y r =>
    -(hornerValue w (pt y.2 r) + w (Fin.natAdd N r)) / hornerValue w y.1
  have hsub : (univ.filter fun k : (Fin m → F) × F × P => hashF (polyHash pt k) w = 0) ⊆
      (univ ×ˢ (roots ×ˢ good)) ∪
        (univ : Finset (F × P)).image fun y => (sdOf y, y.1, y.2) := by
    intro k hk
    simp only [mem_filter, mem_univ, true_and] at hk
    by_cases h0 : hornerValue w k.2.1 = 0
    · refine mem_union_left _ (by
        simp only [mem_product, mem_univ, true_and, hroots, hgood, mem_filter]
        refine ⟨h0, fun r => ?_⟩
        have := congrFun hk r
        rwa [hashF_polyHash, h0, mul_zero, zero_add] at this)
    · refine mem_union_right _ (mem_image.2 ⟨(k.2.1, k.2.2), mem_univ _, ?_⟩)
      obtain ⟨sd, s0, p⟩ := k
      simp only [Prod.mk.injEq, and_true]
      funext r
      have := congrFun hk r
      rw [hashF_polyHash, Pi.zero_apply] at this
      simp only at this h0 ⊢
      rw [show sdOf (s0, p) r = -(hornerValue w (pt p r) + w (Fin.natAdd N r)) /
        hornerValue w s0 from rfl, div_eq_iff h0]
      linear_combination -this
  refine (Finset.card_le_card hsub).trans ((card_union_le _ _).trans (add_le_add ?_ ?_))
  · rw [card_product, card_product, card_univ, Fintype.card_fun, Fintype.card_fin]
    rcases roots.eq_empty_or_nonempty with he | ⟨s, hs⟩
    · simp [he]
    · have hgood : good.card ≤ B := hBw ⟨s, by simpa [hroots] using hs⟩
      calc Fintype.card F ^ m * (roots.card * good.card)
          ≤ Fintype.card F ^ m * ((N - 1) * B) := by gcongr
        _ = (N - 1) * Fintype.card F ^ m * B := by ring
  · exact card_image_le.trans (by rw [card_univ, Fintype.card_prod])

/-- A polynomial part that is nonzero and has a root is not constant, so every shift of it has at
most `N - 1` roots. -/
theorem card_hornerValue_add_eq_zero_le {x : Fin (N + m) → F} (hx : ∃ i : Fin N, x (Fin.castAdd m i) ≠ 0)
    (hroot : ∃ s, hornerValue x s = 0) (c : F) :
    (univ.filter fun t => hornerValue x t + c = 0).card ≤ N - 1 := by
  classical
  -- The shifted polynomial `hornerPoly x + C c` is nonzero: otherwise `hornerPoly x` would be the
  -- constant `-c`, which vanishes at the root, so `hornerPoly x = 0`.
  obtain ⟨i, hi⟩ := hx
  obtain ⟨s, hs⟩ := hroot
  have hP := hornerPoly_ne_zero hi
  have hQ : hornerPoly x + C c ≠ 0 := by
    intro h
    have hc : c = 0 := by
      have := congrArg (eval s) h
      rwa [eval_add, eval_hornerPoly, hs, eval_C, zero_add, eval_zero] at this
    exact hP (by simpa [hc] using h)
  calc (univ.filter fun t => hornerValue x t + c = 0).card
      ≤ (hornerPoly x + C c).roots.toFinset.card := by
        refine Finset.card_le_card fun t ht => ?_
        simp only [mem_filter, mem_univ, true_and] at ht
        simp [Multiset.mem_toFinset, mem_roots hQ, IsRoot, eval_hornerPoly, ht]
    _ ≤ Multiset.card (hornerPoly x + C c).roots := Multiset.toFinset_card_le _
    _ ≤ (hornerPoly x + C c).natDegree := card_roots' _
    _ ≤ N - 1 := (natDegree_add_le _ _).trans (max_le (natDegree_hornerPoly_le x)
        (by rw [natDegree_C]; exact Nat.zero_le _))

/-- **Independent points**: when the points `pt` are injective in the key's last part, at most
`(N - 1)^m` of them make every row's polynomial part vanish, so the hash catches nonzero vectors
with `(N - 1) |F|^m (N - 1)^m + |F| |P|` exceptions. -/
theorem catchesNonzero_polyHash_of_injective {P : Type*} [Fintype P] {pt : P → Fin m → F}
    (hpt : Function.Injective pt) :
    CatchesNonzero F (polyHash (N := N) pt)
      ((N - 1) * Fintype.card F ^ m * (N - 1) ^ m + Fintype.card F * Fintype.card P) := by
  classical
  -- Each point `pt p r` is a root of a shift of the polynomial part: map the good keys
  -- injectively into the product of those root sets.
  refine catchesNonzero_polyHash_of_points pt fun w hw hroot => ?_
  let R : Fin m → Finset F := fun r =>
    univ.filter fun t => hornerValue w t + w (Fin.natAdd N r) = 0
  calc (univ.filter fun p => ∀ r, hornerValue w (pt p r) + w (Fin.natAdd N r) = 0).card
      ≤ (Fintype.piFinset R).card := by
        refine Finset.card_le_card_of_injOn pt (fun p hp => ?_) hpt.injOn
        simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hp
        simp [R, hp]
    _ = ∏ r, (R r).card := Fintype.card_piFinset R
    _ ≤ ∏ _r : Fin m, (N - 1) := Finset.prod_le_prod (fun r _ =>
        card_hornerValue_add_eq_zero_le hw hroot _)
    _ = (N - 1) ^ m := by simp

/-- **Ambiguous keys of the hash `u · s + x`**: for inputs `(s r, x r)` indexed by `r`, at most
`|R|²` keys `u` send two inputs with different `s` to the same value. Each such pair fixes the
key `u = (x r' - x r) / (s r - s r')`. -/
theorem card_affineHash_collision_le {R : Type*} [Fintype R]
    (s x : R → F) :
    (univ.filter fun u : F => ∃ r r', s r ≠ s r' ∧ u * s r + x r = u * s r' + x r').card ≤
      Fintype.card R ^ 2 := by
  classical
  -- The bad keys lie in the image of the pairs under the key they fix.
  have hsub : (univ.filter fun u : F => ∃ r r', s r ≠ s r' ∧ u * s r + x r = u * s r' + x r') ⊆
      (univ : Finset (R × R)).image fun q => (x q.2 - x q.1) / (s q.1 - s q.2) := by
    intro u hu
    simp only [mem_filter, mem_univ, true_and] at hu
    obtain ⟨r, r', hne, heq⟩ := hu
    refine mem_image.2 ⟨(r, r'), mem_univ _, ?_⟩
    rw [div_eq_iff (sub_ne_zero.2 hne)]
    linear_combination -heq
  calc _ ≤ _ := card_le_card hsub
    _ ≤ (univ : Finset (R × R)).card := card_image_le
    _ = Fintype.card R ^ 2 := by rw [card_univ, Fintype.card_prod, sq]

/-- The batching vector of FAEST's ZK hash under the key `(r₀, r₁, s, t)`: entry `j` is
`r₀ s^(c-1-j) + r₁ (ιT t)^(c-1-j)`, so the batched value of `v` is `r₀ P(s) + r₁ P(ιT t)` for the
polynomial `P` with coefficients `v` (leading first). The second point ranges over a set `T`
read in `F` by `ιT` (64-bit words in FAEST). -/
def twoPointBatch {c : ℕ} {T : Type*} (ιT : T → F) (k : F × F × F × T) (j : Fin c) : F :=
  k.1 * k.2.2.1 ^ (c - 1 - (j : ℕ)) + k.2.1 * ιT k.2.2.2 ^ (c - 1 - (j : ℕ))

/-- **The ZK hash's batching vectors cancel few vectors**: a nonzero `v` is cancelled by at most
`(c - 1) |F|² |T| + |F|² |T|` keys `(r₀, r₁, s, t)`, among `|F|³ |T|`: either `s` is a root of
`P`, or `r₀` is fixed by `(r₁, s, t)`. -/
theorem batchesNonzero_twoPointBatch {c : ℕ} {T : Type*} [Fintype T] (ιT : T → F) :
    BatchesNonzero (twoPointBatch (c := c) ιT)
      ((c - 1) * Fintype.card F ^ 2 * Fintype.card T + Fintype.card F ^ 2 * Fintype.card T) := by
  classical
  intro v hv
  obtain ⟨i, hi⟩ : ∃ i, v i ≠ 0 := by
    by_contra h
    push Not at h
    exact hv (funext h)
  -- The batched value is `r₀ P(s) + r₁ P(ιT t)`, with `P = hornerValue v` (no mask entries).
  let x : Fin (c + 0) → F := v
  have hval : ∀ k : F × F × F × T, ∑ j, twoPointBatch ιT k j * v j =
      k.1 * hornerValue x k.2.2.1 + k.2.1 * hornerValue x (ιT k.2.2.2) := by
    intro k
    simp only [twoPointBatch, hornerValue, add_mul, Finset.sum_add_distrib, Finset.mul_sum]
    congr 1 <;> exact Finset.sum_congr rfl fun j _ => by
      rw [show x (Fin.castAdd 0 j) = v j from rfl]; ring
  have hP := hornerPoly_ne_zero (x := x) (i := i) (by simpa [x] using hi)
  set roots := univ.filter fun s : F => hornerValue x s = 0 with hroots
  have hcard : roots.card ≤ c - 1 := by
    calc roots.card ≤ (hornerPoly x).roots.toFinset.card := by
          refine Finset.card_le_card fun s hs => ?_
          simp only [hroots, mem_filter, mem_univ, true_and] at hs
          simp [Multiset.mem_toFinset, mem_roots hP, IsRoot, eval_hornerPoly, hs]
      _ ≤ Multiset.card (hornerPoly x).roots := Multiset.toFinset_card_le _
      _ ≤ (hornerPoly x).natDegree := card_roots' _
      _ ≤ c - 1 := natDegree_hornerPoly_le x
  -- The `r₀` that `(r₁, s, t)` with `P(s) ≠ 0` forces.
  let r0Of : F × F × T → F := fun y => -(y.1 * hornerValue x (ιT y.2.2)) / hornerValue x y.2.1
  have hsub : (univ.filter fun k : F × F × F × T => ∑ j, twoPointBatch ιT k j * v j = 0) ⊆
      (univ ×ˢ (univ ×ˢ (roots ×ˢ univ))) ∪
        (univ : Finset (F × F × T)).image fun y => (r0Of y, y.1, y.2.1, y.2.2) := by
    intro k hk
    simp only [mem_filter, mem_univ, true_and, hval] at hk
    by_cases h0 : hornerValue x k.2.2.1 = 0
    · exact mem_union_left _ (by simp [hroots, h0])
    · refine mem_union_right _ (mem_image.2 ⟨(k.2.1, k.2.2.1, k.2.2.2), mem_univ _, ?_⟩)
      obtain ⟨r0, r1, s0, t⟩ := k
      simp only [Prod.mk.injEq, and_true] at h0 hk ⊢
      rw [show r0Of (r1, s0, t) = -(r1 * hornerValue x (ιT t)) / hornerValue x s0 from rfl,
        div_eq_iff h0]
      linear_combination -hk
  refine (Finset.card_le_card hsub).trans ((card_union_le _ _).trans (add_le_add ?_ ?_))
  · simp only [card_product, card_univ]
    calc Fintype.card F * (Fintype.card F * (roots.card * Fintype.card T))
        ≤ Fintype.card F * (Fintype.card F * ((c - 1) * Fintype.card T)) := by gcongr
      _ = (c - 1) * Fintype.card F ^ 2 * Fintype.card T := by ring
  · exact card_image_le.trans
      (by rw [card_univ, Fintype.card_prod, Fintype.card_prod]; ring_nf; rfl)

/-- **The ZK hash's batching vectors cancel few vectors, counting both points**: for an
injective `ιT`, a nonzero `v` is cancelled by at most `|F|² |T| + c (c - 1) |F|²` keys
`(r₀, r₁, s, t)`, among `|F|³ |T|`: either `r₁` is fixed by `(r₀, s, t)`, or `ιT t` is one of
the at most `c - 1` roots of `P` and then `r₀ = 0` or `s` is a root too. As a share, about
`|F|^-1 + c² / (|F| |T|)`. -/
theorem batchesNonzero_twoPointBatch_of_injective {c : ℕ} {T : Type*} [Fintype T] {ιT : T → F}
    (hιT : Function.Injective ιT) :
    BatchesNonzero (twoPointBatch (c := c) ιT)
      (Fintype.card F ^ 2 * Fintype.card T + c * (c - 1) * Fintype.card F ^ 2) := by
  classical
  intro v hv
  obtain ⟨i, hi⟩ : ∃ i, v i ≠ 0 := by
    by_contra h
    push Not at h
    exact hv (funext h)
  -- The batched value is `r₀ P(s) + r₁ P(ιT t)`, with `P = hornerValue v` (no mask entries).
  let x : Fin (c + 0) → F := v
  have hval : ∀ k : F × F × F × T, ∑ j, twoPointBatch ιT k j * v j =
      k.1 * hornerValue x k.2.2.1 + k.2.1 * hornerValue x (ιT k.2.2.2) := by
    intro k
    simp only [twoPointBatch, hornerValue, add_mul, Finset.sum_add_distrib, Finset.mul_sum]
    congr 1 <;> exact Finset.sum_congr rfl fun j _ => by
      rw [show x (Fin.castAdd 0 j) = v j from rfl]; ring
  have hP := hornerPoly_ne_zero (x := x) (i := i) (by simpa [x] using hi)
  set roots := univ.filter fun s : F => hornerValue x s = 0 with hroots
  have hcard : roots.card ≤ c - 1 := by
    calc roots.card ≤ (hornerPoly x).roots.toFinset.card := by
          refine Finset.card_le_card fun s hs => ?_
          simp only [hroots, mem_filter, mem_univ, true_and] at hs
          simp [Multiset.mem_toFinset, mem_roots hP, IsRoot, eval_hornerPoly, hs]
      _ ≤ Multiset.card (hornerPoly x).roots := Multiset.toFinset_card_le _
      _ ≤ (hornerPoly x).natDegree := card_roots' _
      _ ≤ c - 1 := natDegree_hornerPoly_le x
  set rootsT := univ.filter fun t : T => hornerValue x (ιT t) = 0 with hrootsT
  have hcardT : rootsT.card ≤ c - 1 := by
    refine le_trans ?_ hcard
    rw [← Finset.card_image_of_injective _ hιT]
    refine Finset.card_le_card fun s hs => ?_
    obtain ⟨t, ht, rfl⟩ := mem_image.1 hs
    simpa [hroots, hrootsT] using ht
  -- The `r₁` that `(r₀, s, t)` with `P(ιT t) ≠ 0` forces.
  let r1Of : F × F × T → F := fun y => -(y.1 * hornerValue x y.2.1) / hornerValue x (ιT y.2.2)
  have hsub : (univ.filter fun k : F × F × F × T => ∑ j, twoPointBatch ιT k j * v j = 0) ⊆
      ((univ : Finset (F × F × T)).image fun y => (y.1, r1Of y, y.2.1, y.2.2)) ∪
        (({0} ×ˢ (univ ×ˢ (univ ×ˢ rootsT))) ∪ (univ ×ˢ (univ ×ˢ (roots ×ˢ rootsT)))) := by
    intro k hk
    simp only [mem_filter, mem_univ, true_and, hval] at hk
    obtain ⟨r0, r1, s0, t⟩ := k
    by_cases ht : hornerValue x (ιT t) = 0
    · refine mem_union_right _ ?_
      simp only [ht, mul_zero, add_zero, mul_eq_zero] at hk
      rcases hk with h0 | h0
      · exact mem_union_left _ (by simp [hrootsT, ht, h0])
      · exact mem_union_right _ (by simp [hrootsT, hroots, ht, h0])
    · refine mem_union_left _ (mem_image.2 ⟨(r0, s0, t), mem_univ _, ?_⟩)
      simp only [Prod.mk.injEq, true_and, and_true]
      rw [show r1Of (r0, s0, t) = -(r0 * hornerValue x s0) / hornerValue x (ιT t) from rfl,
        div_eq_iff ht]
      linear_combination -hk
  refine (Finset.card_le_card hsub).trans ((card_union_le _ _).trans (add_le_add ?_ ?_))
  · exact card_image_le.trans
      (by rw [card_univ, Fintype.card_prod, Fintype.card_prod]; ring_nf; rfl)
  · refine (card_union_le _ _).trans ?_
    simp only [card_product, card_univ, card_singleton]
    calc 1 * (Fintype.card F * (Fintype.card F * rootsT.card)) +
          Fintype.card F * (Fintype.card F * (roots.card * rootsT.card))
        ≤ 1 * (Fintype.card F * (Fintype.card F * (c - 1))) +
          Fintype.card F * (Fintype.card F * ((c - 1) * (c - 1))) := by gcongr
      _ ≤ c * (c - 1) * Fintype.card F ^ 2 := by
        rcases Nat.eq_zero_or_pos c with rfl | hc
        · simp
        · obtain ⟨c', rfl⟩ : ∃ c', c = c' + 1 := ⟨c - 1, by omega⟩
          simp only [Nat.add_sub_cancel]
          ring_nf
          rfl

end Assay.Vole
