/-
  Assay - machine-checked cryptographic reference specifications
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/hatter6822/Orbcrypt/blob/main/LICENSE
-/

module

public import Assay.Hardness.Projection
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Uniform projections: quantifier-free arithmetic terms

A *uniform projection* describes a family of projections, one for every
number of vertices `m`, by finitely many arithmetic terms. The terms are
built from `m`, the coordinates `x₀, …, x_{k-1}` of an output entry, numerals,
`+`, truncated `-`, `*`, `/`, `%` and the conditional `if a < b then c else d`
(`ArithTerm`). The side lengths of the output are terms in `m`; for each
entry, terms say whether it reads an adjacency bit, which one (`src`, `dst`),
and its value when the bit is `false` and when it is `true`.

This is the class of quantifier-free first-order projections with arithmetic
(Immerman, *Descriptive Complexity*, Ch. 11), the standard uniform version of
the projections of `Assay/Hardness/Projection.lean`. Every term is evaluated
by a fixed circuit of arithmetic operations on numbers of `O(log m)` bits, so
a uniform projection is computable in logarithmic space and in polynomial
time. `Assay/Hardness/UniformCost.lean` proves the machine-level part: a
fixed stack program computes every entry, holding a constant number of values,
each below `2 ^ (a (log₂ m + 1) + b)`. What is cited and not formalised is the
bit level: that `+`, `-`, `*`, `/`, `%` and comparison of `O(log m)`-bit
binary numbers, and so that machine, run in logarithmic space on a Turing
machine. Everything else is: the terms are data, the side lengths are
polynomially bounded (`ArithTerm.polyBounded_eval`), and the output of every
uniform projection is an `AdjProjection` (`UniformProjection.eval_toAdjProjection`),
so the sanity lemmas of `Assay/Hardness/Projection.lean` apply to it.

## Main definitions

* `Assay.ArithTerm k` — arithmetic terms in `m` and `k` index variables, and
  their value `ArithTerm.eval`.
* `Assay.UniformProjection k` — side lengths, the bit read and the two values,
  as terms.
* `Assay.UniformProjection.entry` — entry `x` of the output on an adjacency
  matrix.
* `Assay.UniformProjection.rows`, `boolRows`, `tensor` — the output read as a
  matrix over a semiring, as Boolean codewords, or as a 3-tensor.

## Main results

* `ArithTerm.polyBounded_eval`: a term in `m` alone is bounded by a
  polynomial in `m`.
* `UniformProjection.eval_toAdjProjection`: a uniform projection is a
  projection at every `m`.
* `UniformProjection.not_iff_of_isoInvariant`: the sanity lemma for uniform
  projections.

## References

* N. Immerman, *Descriptive Complexity*, Springer (1999), § 11.2
  (quantifier-free projections).
* S. Skyum, L. G. Valiant, *A complexity theory based on Boolean algebra*,
  J. ACM 32(2) (1985), 484–502.
-/

namespace Assay

/-- Arithmetic terms in the number of vertices `m` and `k` index variables:
numerals, `+`, truncated `-`, `*`, `/`, `%` (with `n / 0 = 0` and
`n % 0 = n`), and the conditional `if a < b then c else d`. -/
inductive ArithTerm (k : ℕ) : Type where
  /-- The number of vertices `m`. -/
  | size : ArithTerm k
  /-- Index variable `i`. -/
  | var : Fin k → ArithTerm k
  /-- A numeral. -/
  | const : ℕ → ArithTerm k
  /-- Sum. -/
  | add : ArithTerm k → ArithTerm k → ArithTerm k
  /-- Truncated difference. -/
  | sub : ArithTerm k → ArithTerm k → ArithTerm k
  /-- Product. -/
  | mul : ArithTerm k → ArithTerm k → ArithTerm k
  /-- Quotient. -/
  | div : ArithTerm k → ArithTerm k → ArithTerm k
  /-- Remainder. -/
  | mod : ArithTerm k → ArithTerm k → ArithTerm k
  /-- `ite a b c d` is `c` if `a < b` and `d` otherwise. -/
  | ite : ArithTerm k → ArithTerm k → ArithTerm k → ArithTerm k → ArithTerm k

namespace ArithTerm

variable {k : ℕ}

/-- The value of a term at `m` vertices and index `x`. -/
def eval (m : ℕ) (x : Fin k → ℕ) : ArithTerm k → ℕ
  | size => m
  | var i => x i
  | const n => n
  | add a b => a.eval m x + b.eval m x
  | sub a b => a.eval m x - b.eval m x
  | mul a b => a.eval m x * b.eval m x
  | div a b => a.eval m x / b.eval m x
  | mod a b => a.eval m x % b.eval m x
  | ite a b c d => if a.eval m x < b.eval m x then c.eval m x else d.eval m x

instance : Add (ArithTerm k) := ⟨add⟩
instance : Sub (ArithTerm k) := ⟨sub⟩
instance : Mul (ArithTerm k) := ⟨mul⟩
instance : Div (ArithTerm k) := ⟨div⟩
instance : Mod (ArithTerm k) := ⟨mod⟩

section EvalLemmas

variable (m : ℕ) (x : Fin k → ℕ) (a b c d : ArithTerm k)

/-- The size term evaluates to the input size `m`. -/
@[simp] theorem eval_size : (size : ArithTerm k).eval m x = m := rfl
/-- A position variable evaluates to its coordinate of the position. -/
@[simp] theorem eval_var (i : Fin k) : (var i).eval m x = x i := rfl
/-- A constant evaluates to itself. -/
@[simp] theorem eval_const (n : ℕ) : (const n : ArithTerm k).eval m x = n := rfl
/-- Addition of terms evaluates to addition of values. -/
@[simp] theorem eval_add : (a + b).eval m x = a.eval m x + b.eval m x := rfl
/-- Subtraction of terms evaluates to truncated subtraction of values. -/
@[simp] theorem eval_sub : (a - b).eval m x = a.eval m x - b.eval m x := rfl
/-- Multiplication of terms evaluates to multiplication of values. -/
@[simp] theorem eval_mul : (a * b).eval m x = a.eval m x * b.eval m x := rfl
/-- Division of terms evaluates to natural-number division of values (`n / 0 = 0`). -/
@[simp] theorem eval_div : (a / b).eval m x = a.eval m x / b.eval m x := rfl
/-- Remainder of terms evaluates to natural-number remainder of values (`n % 0 = n`). -/
@[simp] theorem eval_mod : (a % b).eval m x = a.eval m x % b.eval m x := rfl
/-- The comparison `ite a b c d` evaluates to `c` when `a < b` and to `d` otherwise. -/
@[simp] theorem eval_ite :
    (ite a b c d).eval m x = if a.eval m x < b.eval m x then c.eval m x else d.eval m x := rfl

end EvalLemmas

/-- The indicator `[a < b]`. -/
def ltT (a b : ArithTerm k) : ArithTerm k := ite a b (const 1) (const 0)

/-- The indicator `[a = b]`. -/
def eqT (a b : ArithTerm k) : ArithTerm k :=
  ite a b (const 0) (ite b a (const 0) (const 1))

/-- `ltT a b` evaluates to `1` when `a < b` and to `0` otherwise. -/
@[simp] theorem eval_ltT (m : ℕ) (x : Fin k → ℕ) (a b : ArithTerm k) :
    (ltT a b).eval m x = if a.eval m x < b.eval m x then 1 else 0 := rfl

/-- `eqT a b` evaluates to `1` when `a = b` and to `0` otherwise. -/
@[simp] theorem eval_eqT (m : ℕ) (x : Fin k → ℕ) (a b : ArithTerm k) :
    (eqT a b).eval m x = if a.eval m x = b.eval m x then 1 else 0 := by
  simp only [eqT, eval_ite, eval_const]
  split_ifs <;> omega

/-- **Terms in `m` alone are polynomially bounded.** No term can grow faster
than a polynomial: the operations are `+`, `-`, `*`, `/`, `%` and a
conditional, with no exponentiation or recursion. -/
theorem polyBounded_eval (t : ArithTerm 0) : PolyBounded fun m => t.eval m Fin.elim0 := by
  -- Induction on the term, bounding each value by `c * (m + 1) ^ d`; sums and
  -- conditionals take the larger degree, products add degrees.
  have hpow : ∀ m d e : ℕ, d ≤ e → (m + 1) ^ d ≤ (m + 1) ^ e := fun m d e h =>
    Nat.pow_le_pow_right (Nat.succ_pos m) h
  induction t with
  | size => exact ⟨1, 1, fun m => by simp [eval]⟩
  | var i => exact i.elim0
  | const n => exact ⟨n, 0, fun m => by simp [eval]⟩
  | add a b ha hb =>
    obtain ⟨c₁, d₁, h₁⟩ := ha; obtain ⟨c₂, d₂, h₂⟩ := hb
    refine ⟨c₁ + c₂, max d₁ d₂, fun m => ?_⟩
    have e₁ := Nat.mul_le_mul_left c₁ (hpow m d₁ (max d₁ d₂) (le_max_left _ _))
    have e₂ := Nat.mul_le_mul_left c₂ (hpow m d₂ (max d₁ d₂) (le_max_right _ _))
    simp only [eval]
    have g₁ := h₁ m; have g₂ := h₂ m; beta_reduce at g₁ g₂
    rw [Nat.add_mul]; omega
  | sub a b ha hb =>
    obtain ⟨c, d, h⟩ := ha
    exact ⟨c, d, fun m => (Nat.sub_le _ _).trans (h m)⟩
  | mul a b ha hb =>
    obtain ⟨c₁, d₁, h₁⟩ := ha; obtain ⟨c₂, d₂, h₂⟩ := hb
    refine ⟨c₁ * c₂, d₁ + d₂, fun m => ?_⟩
    calc a.eval m Fin.elim0 * b.eval m Fin.elim0
        ≤ (c₁ * (m + 1) ^ d₁) * (c₂ * (m + 1) ^ d₂) := Nat.mul_le_mul (h₁ m) (h₂ m)
      _ = c₁ * c₂ * (m + 1) ^ (d₁ + d₂) := by rw [pow_add]; ring
  | div a b ha hb =>
    obtain ⟨c, d, h⟩ := ha
    exact ⟨c, d, fun m => (Nat.div_le_self _ _).trans (h m)⟩
  | mod a b ha hb =>
    obtain ⟨c, d, h⟩ := ha
    exact ⟨c, d, fun m => (Nat.mod_le _ _).trans (h m)⟩
  | ite a b c d _ _ hc hd =>
    obtain ⟨c₁, d₁, h₁⟩ := hc; obtain ⟨c₂, d₂, h₂⟩ := hd
    refine ⟨c₁ + c₂, max d₁ d₂, fun m => ?_⟩
    have e₁ := Nat.mul_le_mul_left c₁ (hpow m d₁ (max d₁ d₂) (le_max_left _ _))
    have e₂ := Nat.mul_le_mul_left c₂ (hpow m d₂ (max d₁ d₂) (le_max_right _ _))
    have g₁ := h₁ m; have g₂ := h₂ m; beta_reduce at g₁ g₂
    simp only [eval]
    rw [Nat.add_mul]
    split_ifs <;> omega

end ArithTerm

/-- A **uniform projection** with `k`-dimensional output: the side lengths
are terms in `m`; for an entry with coordinates `x`, `reads` is positive
when the entry reads an adjacency bit, `src` and `dst` name the bit, and
`val₀`, `val₁` are its value when the bit is `false` and `true`. -/
structure UniformProjection (k : ℕ) where
  /-- The side lengths, as terms in `m`. -/
  side : Fin k → ArithTerm 0
  /-- Positive when the entry reads an adjacency bit. -/
  reads : ArithTerm k
  /-- The row of the bit read. -/
  src : ArithTerm k
  /-- The column of the bit read. -/
  dst : ArithTerm k
  /-- The value when the bit is `false`, or when no bit is read. -/
  val₀ : ArithTerm k
  /-- The value when the bit is `true`. -/
  val₁ : ArithTerm k

namespace UniformProjection

variable {k : ℕ} (U : UniformProjection k)

/-- Side `i` at `m` vertices. -/
def sideAt (m : ℕ) (i : Fin k) : ℕ := (U.side i).eval m Fin.elim0

/-- The side lengths are polynomially bounded in `m`. -/
theorem polyBounded_sideAt (i : Fin k) : PolyBounded fun m => U.sideAt m i :=
  (U.side i).polyBounded_eval

/-- The adjacency bit entry `x` reads, if any: `(src, dst)` when `reads` is
positive and both are vertices. -/
def pos (m : ℕ) (x : Fin k → ℕ) : Option (Fin m × Fin m) :=
  if h : 0 < U.reads.eval m x ∧ U.src.eval m x < m ∧ U.dst.eval m x < m then
    some (⟨_, h.2.1⟩, ⟨_, h.2.2⟩)
  else none

/-- Entry `x` at `m` vertices: `val₁` if it reads a bit and that bit is set,
`val₀` otherwise. -/
def entry (m : ℕ) (adj : Fin m → Fin m → Bool) (x : Fin k → ℕ) : ℕ :=
  if (U.pos m x).elim false fun q => adj q.1 q.2 then U.val₁.eval m x else U.val₀.eval m x

/-- The projection a uniform projection describes at `m` vertices. -/
def toAdjProjection (m : ℕ) : AdjProjection m (Fin k → ℕ) ℕ where
  pos := U.pos m
  val x b := if b then U.val₁.eval m x else U.val₀.eval m x

/-- **A uniform projection is a projection** at every `m`. -/
theorem eval_toAdjProjection (m : ℕ) (adj : Fin m → Fin m → Bool) :
    (U.toAdjProjection m).eval adj = U.entry m adj := rfl

/-- **Sanity lemma for uniform projections.** On three or more vertices, a
uniform projection whose entries depend only on the isomorphism class of a
simple graph satisfies no reduction iff into a reflexive relation. -/
theorem not_iff_of_isoInvariant {m : ℕ} (hm : 3 ≤ m)
    (hU : ∀ G₁ G₂ : SimpleGraph (Fin m), Nonempty (G₁ ≃g G₂) →
      U.entry m (adjBool G₁) = U.entry m (adjBool G₂))
    (R : ((Fin k → ℕ) → ℕ) → ((Fin k → ℕ) → ℕ) → Prop) (hR : ∀ y, R y y) :
    ¬ ∀ G₁ G₂ : SimpleGraph (Fin m),
      Nonempty (G₁ ≃g G₂) ↔ R (U.entry m (adjBool G₁)) (U.entry m (adjBool G₂)) :=
  (U.toAdjProjection m).not_iff_of_isoInvariant hm hU R hR

/-- The output of a two-dimensional uniform projection as a matrix over a
semiring `S`: `sideAt m 0` rows of length `sideAt m 1`, entries cast from `ℕ`. -/
def rows (S : Type*) [AddMonoidWithOne S] (U : UniformProjection 2) (m : ℕ)
    (adj : Fin m → Fin m → Bool) : Fin (U.sideAt m 0) → Fin (U.sideAt m 1) → S :=
  fun r c => (U.entry m adj ![r.val, c.val] : S)

/-- The output of a two-dimensional uniform projection as Boolean codewords:
a bit is set when the entry is positive. -/
def boolRows (U : UniformProjection 2) (m : ℕ) (adj : Fin m → Fin m → Bool) :
    Fin (U.sideAt m 0) → Fin (U.sideAt m 1) → Bool :=
  fun r c => decide (0 < U.entry m adj ![r.val, c.val])

/-- The output of a three-dimensional uniform projection as a cube of side
`sideAt m 0` over a semiring `S`, entries cast from `ℕ` (the reduction to
tensor isomorphism uses equal sides). -/
def tensor (S : Type*) [AddMonoidWithOne S] (U : UniformProjection 3) (m : ℕ)
    (adj : Fin m → Fin m → Bool) :
    Fin (U.sideAt m 0) → Fin (U.sideAt m 0) → Fin (U.sideAt m 0) → S :=
  fun i j k => (U.entry m adj ![i.val, j.val, k.val] : S)

end UniformProjection

end Assay
