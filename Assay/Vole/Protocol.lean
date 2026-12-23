/-
  Assay - machine-checked cryptographic reference specifications
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/hatter6822/Orbcrypt/blob/main/LICENSE
-/

module
public import Assay.Vole.Consistency
public import Assay.Vole.QuickSilver
import Mathlib.RingTheory.MvPolynomial.Basic
import Mathlib.Tactic.LinearCombination

/-!
# A VOLE-in-the-head proof of polynomial constraints

VOLE-in-the-head signatures (FAEST, SDitH) prove that committed bits satisfy polynomial
constraints with the same three challenges. This file states that proof once, in the ideal-VOLE
model, and counts its accepting challenges.

* **Commitment.** The prover commits to `τ` repetitions of a VOLE of length `L`: bits
  `u e : Fin L → K` per repetition (after the corrections) and tags `V : Fin L → F`. The
  verifier will hold, for a key `x : ∀ e, X e` drawn last (one hidden leaf per repetition), the keys
  `Q i = V i + Σ_e u e i • Δ_e`, with `Δ_e = ι e (x e)` and the global key
  `Δ = Σ_e Δ_e` (`blockKeys`, `keySum`). An honest prover's bits agree across the
  repetitions (`Consistent`), and then `Q i = V i + u₀ i • Δ`.
* **Consistency check.** The verifier draws a key `h` of a linear hash family, a matrix
  `A = hash h : Fin m → Fin L → F` applied to the bits read in `F` (`liftBits`, `hashF`); the
  prover answers with `ũ` and `Ṽ` in `F^m`, and the verifier checks `A Q = Ṽ + ũ Δ`
  (`HashPasses`). The family is any one that catches nonzero bits (`CatchesNonzero`): uniform
  matrices over the bits (`catchesNonzero_matrixHash`), systematic ones `[I | M]` as SDitH
  draws (`catchesNonzero_identityHash`), or FAEST's polynomial-evaluation hash over `F`.
* **Constraint check.** The verifier draws `γ : Fin c → F` and batches the constraints
  `f : Fin c → MvPolynomial (Fin L) F` of degree at most `d` into `Σ_k γ_k f_k` (`batch`); the
  prover answers with `d` coefficients `a`, and the verifier runs QuickSilver at `Δ`, masked
  by `d - 1` linear forms `M` of the keys as FAEST and SDitH do (`QsPasses`, `maskPoly`).

The bits `u₀` of the first repetition, read in `F`, are the extracted witness; the statement is
`Satisfies f u₀`, every constraint vanishing. Two kinds of cheating are counted:

* inconsistent bits: the hash fails to separate the repetitions for at most the share of keys
  the family allows (`card_not_separates_le`; `|K|^-m` for uniform matrices), and a separating
  hash lets at most a `1 / k` share
  of the keys through the consistency check, whatever the prover answers, when every block
  `X e` has at least `k` values (`card_hashPasses_le`, from `card_sum_smul_eq_mul_le`);
* consistent bits that violate a constraint: the batched constraint vanishes for at most a
  `|F|^-1` share of the `γ` (`card_batch_eq_zero_le`), and a nonvanishing one passes QuickSilver
  for at most `d` keys when `x ↦ Δ` is injective (`card_qsPasses_le`), a `d / |Π_e X e|` share.

The blocks may have different sizes, as FAEST's trees of two depths do.

`accepts_honest` is completeness: consistent satisfying bits with the honest answers pass both
checks for every challenge. A scheme fits this file by giving its constraints and its blocks
`ι`, and by showing that its verifier accepts only when `Accepts` holds; the round-by-round
knowledge instance for Fiat–Shamir is `Assay.MultiRound.Vole`.

## Main definitions

* `Assay.Vole.blockKeys`, `keySum`, `liftBits`, `hashF`, `Consistent`, `Separates`, `batch`,
  `Satisfies`, `HashPasses`, `QsPasses`, `Accepts`, `maskPoly`, `CatchesNonzero`, `matrixHash`,
  `BatchesNonzero`.

## Main results

* `Assay.Vole.blockKeys_of_consistent` — consistent bits give one VOLE `Q = V + u₀ Δ`.
* `Assay.Vole.accepts_honest` — completeness.
* `Assay.Vole.checkPoly_batch` — QuickSilver's polynomial of a batch is the batch of theirs.
* `Assay.Vole.catchesNonzero_matrixHash`, `catchesNonzero_identityHash` — uniform matrices and
  systematic matrices over the bits catch nonzero bits.
* `Assay.Vole.card_sum_smul_eq_mul_le` — a nonzero combination of blocks of different sizes.
* `Assay.Vole.card_not_separates_le`, `card_hashPasses_le`, `card_batch_eq_zero_le`,
  `card_qsPasses_le` — the counts of accepting challenges, round by round;
  `card_batch_key_eq_zero_le` for batching vectors drawn from a family (`BatchesNonzero`).
-/

@[expose] public section

namespace Assay.Vole

open Finset

variable {K F : Type*} [Field K] [Field F] [Algebra K F] {τ L m c : ℕ} {X : Fin τ → Type*}

/-! ## The proof -/

/-- The verifier's keys: `V i + Σ_e u e i • Δ e`. -/
def blockKeys (u : Fin τ → Fin L → K) (V : Fin L → F) (Δ : Fin τ → F) (i : Fin L) : F :=
  V i + ∑ e, u e i • Δ e

/-- The blocks of the key `x`, `Δ_e = ι e (x e)`. -/
def keyBlocks (ι : ∀ e, X e → F) (x : ∀ e, X e) (e : Fin τ) : F := ι e (x e)

/-- The global key `Δ = Σ_e ι e (x e)`. -/
def keySum (ι : ∀ e, X e → F) (x : ∀ e, X e) : F := ∑ e, keyBlocks ι x e

/-- The repetitions' bits agree. -/
def Consistent [NeZero τ] (u : Fin τ → Fin L → K) : Prop := ∀ e, u e = u 0

/-- Bits read in `F`. -/
def liftBits (w : Fin L → K) (i : Fin L) : F := algebraMap K F (w i)

/-- A hash matrix over `F` applied to a vector over `F`: row `r` is `Σ_i A r i * v i`. -/
def hashF (A : Fin m → Fin L → F) (v : Fin L → F) (r : Fin m) : F := ∑ i, A r i * v i

/-- The hash matrix `A` separates the repetitions: some repetition's bits hash differently from
the first's. -/
def Separates [NeZero τ] (A : Fin m → Fin L → F) (u : Fin τ → Fin L → K) : Prop :=
  ∃ e, hashF A (liftBits (u e)) ≠ hashF A (liftBits (u 0))

/-- The constraints batched by `γ`: `Σ_k γ_k f_k`. -/
noncomputable def batch (f : Fin c → MvPolynomial (Fin L) F) (γ : Fin c → F) :
    MvPolynomial (Fin L) F :=
  ∑ k, MvPolynomial.C (γ k) * f k

/-- `checkPoly` of a batch is the batch of the polynomials' `checkPoly`. -/
theorem checkPoly_batch (f : Fin c → MvPolynomial (Fin L) F) (γ : Fin c → F) (d : ℕ)
    (V w : Fin L → F) :
    checkPoly (batch f γ) d V w = ∑ k, Polynomial.C (γ k) * checkPoly (f k) d V w := by
  -- `checkPoly` is additive and commutes with constants.
  simp only [batch, checkPoly_sum, checkPoly_C_mul]

/-- The verifier's value of the batched constraint is the batch of the constraints' values. -/
theorem checkValue_batch (f : Fin c → MvPolynomial (Fin L) F) (γ : Fin c → F) (d : ℕ)
    (Q : Fin L → F) (Δ : F) :
    checkValue (batch f γ) d Q Δ = ∑ k, γ k * checkValue (f k) d Q Δ := by
  -- `checkValue` is linear.
  simp only [batch, checkValue_sum, checkValue_C_mul]

/-- The bits `w`, read in `F`, satisfy every constraint. -/
def Satisfies (f : Fin c → MvPolynomial (Fin L) F) (w : Fin L → K) : Prop :=
  ∀ k, MvPolynomial.eval (fun i => algebraMap K F (w i)) (f k) = 0

/-- The consistency check: `A Q = Ṽ + ũ Δ` on every row. -/
def HashPasses (A : Fin m → Fin L → F) (u : Fin τ → Fin L → K) (V : Fin L → F)
    (uh Vh : Fin m → F) (ι : ∀ e, X e → F) (x : ∀ e, X e) : Prop :=
  ∀ r, hashF A (blockKeys u V (keyBlocks ι x)) r = Vh r + uh r * keySum ι x

/-- The constraint check: QuickSilver on the batched constraint at degree `d`, plus the masks
`Σ_j (M Q)_j Δ^j` (linear forms `M` of the keys, below degree `d`), against the prover's
coefficients `a`. FAEST and SDitH mask the check this way; `M = 0` is the unmasked check. -/
def QsPasses {d : ℕ} (f : Fin c → MvPolynomial (Fin L) F) (γ : Fin c → F)
    (M : Fin (d - 1) → Fin L → F) (u : Fin τ → Fin L → K) (V : Fin L → F) (a : Fin d → F)
    (ι : ∀ e, X e → F) (x : ∀ e, X e) : Prop :=
  checkValue (batch f γ) d (blockKeys u V (keyBlocks ι x)) (keySum ι x) +
      ∑ j, hashF M (blockKeys u V (keyBlocks ι x)) j * keySum ι x ^ (j : ℕ) =
    ∑ j, a j * keySum ι x ^ (j : ℕ)

/-- The verifier accepts: both checks pass. -/
def Accepts {d : ℕ} (f : Fin c → MvPolynomial (Fin L) F) (A : Fin m → Fin L → F)
    (γ : Fin c → F) (M : Fin (d - 1) → Fin L → F) (u : Fin τ → Fin L → K) (V : Fin L → F)
    (uh Vh : Fin m → F) (a : Fin d → F) (ι : ∀ e, X e → F) (x : ∀ e, X e) : Prop :=
  HashPasses A u V uh Vh ι x ∧ QsPasses f γ M u V a ι x

open Polynomial in
/-- The masks as a polynomial in `Δ`, on keys `Q = V + w Δ`: `Σ_j ((M w)_j Δ + (M V)_j) Δ^j`.
The prover computes it from its values and tags. -/
noncomputable def maskPoly {n : ℕ} (M : Fin n → Fin L → F) (V w : Fin L → F) : F[X] :=
  ∑ j, (C (hashF M w j) * Polynomial.X + C (hashF M V j)) * Polynomial.X ^ (j : ℕ)

/-- A family of hash matrices `hash h`, `h : C`, catches nonzero bits: for every nonzero bit
vector, at most `n` of the keys `h` hash it to zero. For uniform `h`, inconsistent bits then
survive the consistency check's first challenge with probability at most `n / |C|`. -/
def CatchesNonzero (K : Type*) [Field K] [Algebra K F] {C : Type*} [Fintype C] [DecidableEq F]
    (hash : C → Fin m → Fin L → F) (n : ℕ) : Prop :=
  ∀ w : Fin L → K, w ≠ 0 →
    (univ.filter fun h => hashF (hash h) (liftBits (F := F) w) = 0).card ≤ n

/-- A matrix over the bits, read in `F`. -/
def matrixHash (H : Fin m → Fin L → K) (r : Fin m) (i : Fin L) : F := algebraMap K F (H r i)

/-! ## One VOLE, and completeness -/

/-- **Consistent bits give one VOLE**: `Q i = V i + u₀ i Δ`. -/
theorem blockKeys_of_consistent [NeZero τ] {u : Fin τ → Fin L → K} (hu : Consistent u)
    (V : Fin L → F) (ι : ∀ e, X e → F) (x : ∀ e, X e) (i : Fin L) :
    blockKeys u V (keyBlocks ι x) i = V i + algebraMap K F (u 0 i) * keySum ι x := by
  -- Every repetition's bit is `u₀ i`; pull it out of the sum.
  simp only [blockKeys, keySum, hu _, Finset.mul_sum, Algebra.smul_def]

/-- The hashed keys: `A Q = A V + Σ_e (A u_e) Δ_e`. -/
theorem hashF_blockKeys (A : Fin m → Fin L → F) (u : Fin τ → Fin L → K) (V : Fin L → F)
    (Δ : Fin τ → F) (r : Fin m) :
    hashF A (blockKeys u V Δ) r = hashF A V r + ∑ e, hashF A (liftBits (u e)) r * Δ e := by
  -- Expand position by position and swap the sums.
  simp only [hashF, blockKeys, liftBits, mul_add, Finset.sum_add_distrib, Finset.mul_sum,
    Finset.sum_mul, Algebra.smul_def, mul_assoc]
  rw [Finset.sum_comm]

/-- The hash of a difference of bit vectors is the difference of the hashes. -/
theorem hashF_liftBits_sub (A : Fin m → Fin L → F) (a b : Fin L → K) (r : Fin m) :
    hashF A (liftBits (a - b)) r = hashF A (liftBits a) r - hashF A (liftBits b) r := by
  simp only [hashF, liftBits, Pi.sub_apply, map_sub, mul_sub, Finset.sum_sub_distrib]

/-- A matrix over the bits, read in `F`, hashes bits as `hashBits` does, read in `F`. -/
theorem hashF_matrixHash (H : Fin m → Fin L → K) (w : Fin L → K) (r : Fin m) :
    hashF (matrixHash H) (liftBits (F := F) w) r = algebraMap K F (hashBits H w r) := by
  simp only [hashF, matrixHash, liftBits, hashBits, map_sum, map_mul]

/-- A linear hash of keys `V + w Δ` is the hash of `V` plus `Δ` times the hash of `w`. -/
theorem hashF_line {n : ℕ} (M : Fin n → Fin L → F) (V w : Fin L → F) (Δ : F) (j : Fin n) :
    hashF M (fun i => V i + w i * Δ) j = hashF M V j + hashF M w j * Δ := by
  simp only [hashF, mul_add, Finset.sum_add_distrib, Finset.sum_mul, mul_assoc]

open Polynomial in
/-- The mask polynomial at `Δ` is the masks' value on the keys `Q = V + w Δ`. -/
theorem eval_maskPoly {n : ℕ} (M : Fin n → Fin L → F) (V w : Fin L → F) (Δ : F) :
    (maskPoly M V w).eval Δ = ∑ j, hashF M (fun i => V i + w i * Δ) j * Δ ^ (j : ℕ) := by
  simp only [maskPoly, eval_finsetSum, eval_mul, eval_add, eval_C, eval_X, eval_pow, hashF_line]
  exact Finset.sum_congr rfl fun j _ => by ring

open Polynomial in
/-- The masks stay below degree `d`: there are `d - 1` of them, each of degree one in `Δ`. -/
theorem degree_maskPoly_lt {d : ℕ} (M : Fin (d - 1) → Fin L → F) (V w : Fin L → F) :
    (maskPoly M V w).degree < d := by
  -- Term `j` has degree at most `j + 1 < d`.
  refine (degree_sum_le _ _).trans_lt ((Finset.sup_lt_iff (WithBot.bot_lt_coe d)).2 fun j _ => ?_)
  have hj : (j : ℕ) + 1 < d := by have := j.isLt; omega
  refine (degree_le_of_natDegree_le (natDegree_mul_le.trans ?_)).trans_lt
    (WithBot.coe_lt_coe.2 hj)
  rw [natDegree_X_pow, add_comm]
  exact Nat.add_le_add_left natDegree_linear_le _

open Polynomial in
/-- A polynomial of degree below `d` is the sum of its first `d` coefficients. -/
theorem eval_eq_sum_range_of_degree_lt {d : ℕ} {P : F[X]} (h : P.degree < d) (Δ : F) :
    P.eval Δ = ∑ j ∈ range d, P.coeff j * Δ ^ j := by
  by_cases hP : P = 0
  · simp [hP]
  · exact eval_eq_sum_range' ((natDegree_lt_iff_degree_lt hP).2 h) Δ

/-- The batched constraint at `w` is `Σ_k γ_k f_k (w)`. -/
theorem eval_batch (f : Fin c → MvPolynomial (Fin L) F) (γ : Fin c → F) (w : Fin L → F) :
    MvPolynomial.eval w (batch f γ) = ∑ k, γ k * MvPolynomial.eval w (f k) := by
  simp [batch]

/-- The batched constraint has degree at most `d` when every constraint has. -/
theorem totalDegree_batch_le (f : Fin c → MvPolynomial (Fin L) F) (γ : Fin c → F) {d : ℕ}
    (hf : ∀ k, (f k).totalDegree ≤ d) : (batch f γ).totalDegree ≤ d := by
  -- A sum of constants times polynomials of degree at most `d`.
  refine (MvPolynomial.totalDegree_finsetSum_le fun k _ => ?_)
  refine (MvPolynomial.totalDegree_mul _ _).trans ?_
  rw [MvPolynomial.totalDegree_C, zero_add]
  exact hf k

/-- **Completeness.** Consistent bits that satisfy the constraints, with the honest answers
`ũ = A u₀`, `Ṽ = A V` and the `d` lower coefficients of the QuickSilver polynomial plus the mask
polynomial, pass both checks for every challenge. -/
theorem accepts_honest [NeZero τ] {d : ℕ} (f : Fin c → MvPolynomial (Fin L) F)
    (hf : ∀ k, (f k).totalDegree ≤ d) (A : Fin m → Fin L → F) (γ : Fin c → F)
    (M : Fin (d - 1) → Fin L → F) {u : Fin τ → Fin L → K} (hu : Consistent u)
    (hsat : Satisfies f (u 0)) (V : Fin L → F) (ι : ∀ e, X e → F) (x : ∀ e, X e) :
    Accepts f A γ M u V (hashF A (liftBits (u 0))) (hashF A V)
      (fun j : Fin d => (checkPoly (batch f γ) d V fun i => algebraMap K F (u 0 i)).coeff j +
        (maskPoly M V (liftBits (u 0))).coeff j)
      ι x := by
  refine ⟨fun r => ?_, ?_⟩
  · -- Every repetition hashes to `A u₀`, and the blocks sum to `Δ`.
    rw [hashF_blockKeys]
    simp only [hu _]
    rw [← Finset.mul_sum]
    rfl
  · -- One VOLE `Q = V + u₀ Δ` and a vanishing batched constraint: QuickSilver completeness.
    have hkeys : blockKeys u V (keyBlocks ι x) =
        fun i => V i + algebraMap K F (u 0 i) * keySum ι x :=
      funext (blockKeys_of_consistent hu V ι x)
    have hzero : MvPolynomial.eval (fun i => algebraMap K F (u 0 i)) (batch f γ) = 0 := by
      rw [eval_batch]
      exact Finset.sum_eq_zero fun k _ => by rw [hsat k, mul_zero]
    simp only [QsPasses]
    rw [hkeys, check_complete (totalDegree_batch_le f γ hf) hzero]
    have hmask := eval_maskPoly M V (liftBits (u 0)) (keySum ι x)
    rw [eval_eq_sum_range_of_degree_lt (degree_maskPoly_lt M V _)] at hmask
    simp only [liftBits] at hmask
    rw [← hmask, ← Finset.sum_add_distrib]
    rw [← Fin.sum_univ_eq_sum_range (fun j => _ * keySum ι x ^ j +  _ * keySum ι x ^ j) d]
    exact Finset.sum_congr rfl fun j _ => by ring

/-! ## Decidability of the checks -/

instance [NeZero τ] [DecidableEq K] (u : Fin τ → Fin L → K) : Decidable (Consistent u) := by
  unfold Consistent
  infer_instance

instance [NeZero τ] [DecidableEq F] (A : Fin m → Fin L → F) (u : Fin τ → Fin L → K) :
    Decidable (Separates A u) := by
  unfold Separates
  infer_instance

instance [DecidableEq F] (A : Fin m → Fin L → F) (u : Fin τ → Fin L → K) (V : Fin L → F)
    (uh Vh : Fin m → F) (ι : ∀ e, X e → F) (x : ∀ e, X e) :
    Decidable (HashPasses A u V uh Vh ι x) := by
  unfold HashPasses
  infer_instance

noncomputable instance [DecidableEq F] {d : ℕ} (f : Fin c → MvPolynomial (Fin L) F) (γ : Fin c → F)
    (M : Fin (d - 1) → Fin L → F) (u : Fin τ → Fin L → K) (V : Fin L → F) (a : Fin d → F)
    (ι : ∀ e, X e → F) (x : ∀ e, X e) : Decidable (QsPasses f γ M u V a ι x) := by
  unfold QsPasses
  infer_instance

/-! ## Counting accepting challenges -/

section Counting

variable [Fintype F] [DecidableEq F]

omit [Fintype F] in
/-- **Uniform matrices over the bits catch nonzero bits**: at most `|K|^((L-1) m)` of the
`|K|^(L m)` matrices hash a nonzero bit vector to zero. -/
theorem catchesNonzero_matrixHash [Fintype K] [DecidableEq K] :
    CatchesNonzero K (matrixHash (F := F) : (Fin m → Fin L → K) → Fin m → Fin L → F)
      (Fintype.card K ^ ((L - 1) * m)) := by
  -- `algebraMap` is injective, so the hash is zero exactly when `hashBits` is.
  intro w hw
  refine (card_le_card fun H hH => ?_).trans (card_hashBits_eq_le hw 0)
  simp only [mem_filter, mem_univ, true_and] at hH ⊢
  funext r
  have := congrFun hH r
  rw [hashF_matrixHash, Pi.zero_apply] at this
  exact (algebraMap K F).injective (by rw [this, Pi.zero_apply, map_zero])

omit [Fintype F] in
/-- **Uniform systematic matrices `[I | M]` catch nonzero bits**, as SDitH draws them: at most
`|K|^((n-1) m)` of the `|K|^(n m)` matrices `M`. -/
theorem catchesNonzero_identityHash [Fintype K] [DecidableEq K] {n : ℕ} :
    CatchesNonzero K (fun M : Fin m → Fin n → K => matrixHash (F := F) (identityHash M))
      (Fintype.card K ^ ((n - 1) * m)) := by
  -- As for `catchesNonzero_matrixHash`, through `card_identityHash_eq_zero_le`.
  intro w hw
  refine (card_le_card fun M hM => ?_).trans (card_identityHash_eq_zero_le hw)
  simp only [mem_filter, mem_univ, true_and] at hM ⊢
  funext r
  have := congrFun hM r
  rw [hashF_matrixHash, Pi.zero_apply] at this
  exact (algebraMap K F).injective (by rw [this, Pi.zero_apply, map_zero])

omit [Fintype F] in
/-- **Round one, inconsistent bits.** For a hash family that catches nonzero bits with `n`
exceptions, if the repetitions' bits differ, at most `n` keys fail to separate them. -/
theorem card_not_separates_le [NeZero τ] {C : Type*} [Fintype C] {hash : C → Fin m → Fin L → F}
    {n : ℕ} (hhash : CatchesNonzero K hash n) {u : Fin τ → Fin L → K} (hu : ¬ Consistent u) :
    (univ.filter fun h => ¬ Separates (hash h) u).card ≤ n := by
  -- Some difference `u e - u₀` is nonzero, and a non-separating key hashes it to zero.
  classical
  obtain ⟨e, he⟩ : ∃ e, u e ≠ u 0 := by
    by_contra h
    push Not at h
    exact hu h
  refine (card_le_card fun h hh => ?_).trans (hhash _ (sub_ne_zero.2 he))
  simp only [mem_filter, mem_univ, true_and, Separates, not_exists, not_not] at hh ⊢
  funext r
  rw [hashF_liftBits_sub, hh e, sub_self, Pi.zero_apply]

omit [Fintype F] in
/-- **A nonzero combination of independent blocks of different sizes takes a value on few
points.** If `ι e₀` is injective and `E e₀` is a unit, the keys `x` with `Σ_e E e • ι e (x e) = b`
are at most a `|X e₀|^-1` share of all keys. -/
theorem card_sum_smul_eq_mul_le {R : Type*} [Ring R] [Module R F] [∀ e, Fintype (X e)]
    [∀ e, DecidableEq (X e)] (ι : ∀ e, X e → F) {e0 : Fin τ} (hι : Function.Injective (ι e0))
    (E : Fin τ → R) (hE : IsUnit (E e0)) (b : F) :
    (univ.filter fun x : (∀ e, X e) => ∑ e, E e • ι e (x e) = b).card * Fintype.card (X e0) ≤
      Fintype.card (∀ e, X e) := by
  -- Two solutions that agree off `e₀` agree at `e₀`: restrict to the other blocks, whose
  -- product has `|Π X| / |X e₀|` elements.
  classical
  have hcard : Fintype.card ((e : {e // e ≠ e0}) → X e) * Fintype.card (X e0) =
      Fintype.card (∀ e, X e) := by
    rw [Fintype.card_pi, Fintype.card_pi,
      ← Finset.prod_subtype (univ.erase e0) (fun e => by simp) (fun e => Fintype.card (X e)),
      Finset.prod_erase_mul _ _ (mem_univ e0)]
  rw [← hcard]
  refine Nat.mul_le_mul_right _ ?_
  rw [← Finset.card_univ]
  refine Finset.card_le_card_of_injOn (fun x e => x e.1) (fun _ _ => Finset.mem_univ _) ?_
  intro x hx x' hx' hxx
  simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hx hx'
  have hoff : ∀ e, e ≠ e0 → x e = x' e := fun e he => congrFun hxx ⟨e, he⟩
  have hsplit : ∀ y : (∀ e, X e), ∑ e, E e • ι e (y e) =
      E e0 • ι e0 (y e0) + ∑ e ∈ Finset.univ.erase e0, E e • ι e (y e) := fun y =>
    (Finset.add_sum_erase _ _ (Finset.mem_univ e0)).symm
  have hrest : ∑ e ∈ Finset.univ.erase e0, E e • ι e (x e) =
      ∑ e ∈ Finset.univ.erase e0, E e • ι e (x' e) :=
    Finset.sum_congr rfl fun e he => by rw [hoff e (Finset.ne_of_mem_erase he)]
  have h0 : x e0 = x' e0 := by
    apply hι
    have := hx.trans hx'.symm
    rw [hsplit x, hsplit x', hrest, add_left_inj] at this
    exact hE.smul_left_cancel.1 this
  funext e
  by_cases he : e = e0
  · subst he
    exact h0
  · exact hoff e he

omit [Fintype F] in
/-- **Round three, inconsistent bits.** For a hash that separates the repetitions, whatever
`ũ` and `Ṽ` the prover sends, the keys that pass the consistency check are at most a `1 / k`
share of all keys, when every `ι e` is injective and every block has at least `k` values. -/
theorem card_hashPasses_le [∀ e, Fintype (X e)] [∀ e, DecidableEq (X e)]
    [NeZero τ] {A : Fin m → Fin L → F} {u : Fin τ → Fin L → K}
    (hsep : Separates A u) (V : Fin L → F) (uh Vh : Fin m → F)
    {ι : ∀ e, X e → F} (hι : ∀ e, Function.Injective (ι e)) {k : ℕ}
    (hk : ∀ e, k ≤ Fintype.card (X e)) :
    (univ.filter fun x : (∀ e, X e) => HashPasses A u V uh Vh ι x).card * k ≤
      Fintype.card (∀ e, X e) := by
  -- On a row where some repetition's coefficient `H u_e - ũ` is nonzero, the check is a
  -- nonzero combination of the blocks taking a fixed value.
  classical
  obtain ⟨e1, he1⟩ := hsep
  obtain ⟨r, hr⟩ : ∃ r, hashF A (liftBits (u e1)) r - hashF A (liftBits (u 0)) r ≠ 0 := by
    by_contra h
    push Not at h
    exact he1 (funext fun r => sub_eq_zero.1 (h r))
  obtain ⟨e0, he0⟩ : ∃ e0, hashF A (liftBits (u e0)) r - uh r ≠ 0 := by
    by_contra h
    push Not at h
    apply hr
    rw [← sub_sub_sub_cancel_right _ _ (uh r), h e1, h 0, sub_zero]
  have hset : (univ.filter fun x : (∀ e, X e) => HashPasses A u V uh Vh ι x) ⊆
      univ.filter fun x : (∀ e, X e) =>
        ∑ e, (hashF A (liftBits (u e)) r - uh r) • ι e (x e) = Vh r - hashF A V r := by
    intro x hx
    rw [mem_filter] at hx ⊢
    have := hx.2 r
    rw [hashF_blockKeys, keySum, Finset.mul_sum] at this
    simp only [smul_eq_mul, sub_mul, Finset.sum_sub_distrib, keyBlocks] at this ⊢
    exact ⟨mem_univ _, by linear_combination this⟩
  exact (Nat.mul_le_mul (card_le_card hset) (hk e0)).trans
    (card_sum_smul_eq_mul_le ι (hι e0) _ (isUnit_iff_ne_zero.2 he0) _)

/-- **Round two, a violated constraint.** If the bits `w` violate a constraint, at most
`|F|^(c-1)` of the `|F|^c` batching vectors make the batched constraint vanish at `w`: a uniform
`γ` does so with probability at most `|F|^-1`. -/
theorem card_batch_eq_zero_le {f : Fin c → MvPolynomial (Fin L) F} {w : Fin L → K}
    (hw : ¬ Satisfies f w) :
    (univ.filter fun γ : Fin c → F =>
      MvPolynomial.eval (fun i => algebraMap K F (w i)) (batch f γ) = 0).card ≤
      Fintype.card F ^ (c - 1) := by
  -- The batched value is a linear form in `γ` with the nonzero coefficient `f_k (w)`.
  classical
  obtain ⟨k, hk⟩ : ∃ k, MvPolynomial.eval (fun i => algebraMap K F (w i)) (f k) ≠ 0 := by
    by_contra h
    push Not at h
    exact hw h
  have := card_linearForm_eq_le (X := F) id Function.injective_id
    (fun k => MvPolynomial.eval (fun i => algebraMap K F (w i)) (f k)) hk 0
  simpa only [eval_batch, id] using this

omit [Fintype F] in
/-- A family of batching vectors `bat b`, `b : B`, cancels each nonzero vector for at most `n`
keys: for `v ≠ 0`, at most `n` of the `b` have `Σ_k bat b k · v k = 0`. Uniform vectors do, with
`n = |F|^(c-1)` (`batchesNonzero_id`); so does a hash that draws its vector from a short key,
as FAEST's ZK hash does (`Assay.Vole.batchesNonzero_twoPointBatch`). -/
def BatchesNonzero {B : Type*} [Fintype B] (bat : B → Fin c → F) (n : ℕ) :
    Prop :=
  ∀ v : Fin c → F, v ≠ 0 → (univ.filter fun b => ∑ k, bat b k * v k = 0).card ≤ n

/-- Uniform batching vectors cancel a nonzero vector for `|F|^(c-1)` of the `|F|^c` keys. -/
theorem batchesNonzero_id :
    BatchesNonzero (id : (Fin c → F) → Fin c → F) (Fintype.card F ^ (c - 1)) := by
  -- A nonzero vector gives a linear form in the batching vector with a nonzero coefficient.
  classical
  intro v hv
  obtain ⟨k, hk⟩ : ∃ k, v k ≠ 0 := by
    by_contra h
    push Not at h
    exact hv (funext h)
  have := card_linearForm_eq_le (X := F) id Function.injective_id v hk 0
  simpa only [id] using this

omit [Fintype F] in
/-- **Round two, a violated constraint, batched by a family.** If the bits `w` violate a
constraint and the family `bat` cancels nonzero vectors for at most `n` keys, at most `n` keys
make the batched constraint vanish at `w`. -/
theorem card_batch_key_eq_zero_le {B : Type*} [Fintype B] {bat : B → Fin c → F} {n : ℕ}
    (hbat : BatchesNonzero bat n) {f : Fin c → MvPolynomial (Fin L) F} {w : Fin L → K}
    (hw : ¬ Satisfies f w) :
    (univ.filter fun b =>
      MvPolynomial.eval (fun i => algebraMap K F (w i)) (batch f (bat b)) = 0).card ≤ n := by
  -- The batched value is `Σ_k bat b k · f_k (w)`, and the vector `f_k (w)` is nonzero.
  have hv : (fun k => MvPolynomial.eval (fun i => algebraMap K F (w i)) (f k)) ≠ 0 :=
    fun h => hw fun k => congrFun h k
  simpa only [eval_batch] using hbat _ hv

open Polynomial in
/-- **Round three, consistent bits.** For consistent bits whose batched constraint does not
vanish, whatever masks and `d` coefficients the prover sends, at most `d` keys pass QuickSilver
when `x ↦ Δ` is injective: a uniform key passes with probability at most `d / |Π_e X e|`. -/
theorem card_qsPasses_le [∀ e, Fintype (X e)] [NeZero τ] {d : ℕ}
    {f : Fin c → MvPolynomial (Fin L) F} (hf : ∀ k, (f k).totalDegree ≤ d) {γ : Fin c → F}
    (M : Fin (d - 1) → Fin L → F) {u : Fin τ → Fin L → K} (hu : Consistent u)
    (hγ : MvPolynomial.eval (fun i => algebraMap K F (u 0 i)) (batch f γ) ≠ 0) (V : Fin L → F)
    (a : Fin d → F) {ι : ∀ e, X e → F} (hι : Function.Injective (keySum ι)) :
    (univ.filter fun x : (∀ e, X e) => QsPasses f γ M u V a ι x).card ≤ d := by
  -- On one VOLE the masks are a polynomial of degree below `d` in `Δ`; moved to the prover's
  -- side, the check is QuickSilver against the coefficients of `Σ_j a_j Δ^j - masks`. Then
  -- `x ↦ Δ` maps the passing keys injectively into the passing values of `Δ`, of which
  -- QuickSilver soundness leaves at most `d`.
  classical
  set P : F[X] := (∑ j : Fin d, C (a j) * Polynomial.X ^ (j : ℕ)) -
    maskPoly M V (liftBits (u 0))
  have hP : P.degree < d :=
    (degree_sub_le _ _).trans_lt (max_lt (degree_sum_fin_lt a) (degree_maskPoly_lt M V _))
  refine (card_le_card_of_injOn (keySum ι) (fun x hx => ?_) hι.injOn).trans
    (card_check_le (totalDegree_batch_le f γ hf) (V := V) hγ P.coeff)
  have hx' : QsPasses f γ M u V a ι x := by simpa using hx
  rw [Finset.mem_coe, mem_filter]
  refine ⟨mem_univ _, ?_⟩
  have hkeys := funext (blockKeys_of_consistent hu V ι x)
  simp only [QsPasses, hkeys] at hx'
  rw [← eval_eq_sum_range_of_degree_lt hP]
  simp only [P, eval_sub, eval_finsetSum, eval_mul, eval_C, eval_pow, eval_X, eval_maskPoly,
    liftBits]
  rw [← hx']
  ring

end Counting

end Assay.Vole
