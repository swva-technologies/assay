/-
  Assay - machine-checked cryptographic reference specifications
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/hatter6822/Orbcrypt/blob/main/LICENSE
-/

module

public import Assay.Vole.Convert
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Data.ZMod.Defs
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# VOLE rows by halving, and bit strings as vectors

References that label leaf `x` of a seed tree by the bits of `x` (FAEST) compute the VOLE
rows by halving: at level `j` they add the strings of each pair of neighbours, `2 · idx` and
`2 · idx + 1`, and the row `v j` is the sum of the odd neighbours. After `j` levels entry
`idx` is the sum of the block of `2 ^ j` leaves starting at `2 ^ j · idx` (`blockSum_succ`),
so the sum of the odd blocks is the sum of the leaves whose bit `j` is set
(`sum_blockSum_odd`): the row `Assay.Vole.voleV` with the labels `leafLabel`.

The verifier relabels the leaves by `x ↦ x ⊕ δ`, so that the hidden leaf `δ` is leaf `0`,
and runs the same halving with leaf `0` zero. That computes the verifier's row
`Assay.Vole.voleQ` (`voleV_xorPerm`).

The references store bit strings as natural numbers, with XOR as addition; `natBits` reads
one as a vector over `ZMod 2`, a group homomorphism from XOR (`natBits_xor`).

## Main definitions

* `Assay.Vole.natBits` — a number as its vector of bits over `ZMod 2`.
* `Assay.Vole.blockSum` — the sum of a block of `2 ^ k` consecutive leaves.
* `Assay.Vole.leafLabel` — leaf `x` labelled by the bits of `x`.
* `Assay.Vole.xorPerm` — the relabelling `x ↦ x ⊕ δ` of the leaves.

## Main results

* `Assay.Vole.blockSum_succ` — a block is the sum of its two halves.
* `Assay.Vole.sum_blockSum_odd` — the odd blocks of size `2 ^ j` hold the leaves with bit `j`.
* `Assay.Vole.voleV_xorPerm` — the prover's row on the relabelled leaves, with the hidden leaf
  zero, is the verifier's row.
-/

@[expose] public section

namespace Assay.Vole

open Finset

/-! ## Bit strings as vectors -/

/-- A bit in `ZMod 2`. -/
def bitZ (b : Bool) : ZMod 2 := if b then 1 else 0

/-- A number as its vector of bits over `ZMod 2`: coordinate `j` is bit `j`. -/
def natBits (n : ℕ) : ℕ → ZMod 2 := fun j => bitZ (n.testBit j)

/-- XOR of bits is addition. -/
theorem bitZ_xor (a b : Bool) : bitZ (a ^^ b) = bitZ a + bitZ b := by
  -- Four cases.
  cases a <;> cases b <;> decide

/-- AND of bits is multiplication. -/
theorem bitZ_and (a b : Bool) : bitZ (a && b) = bitZ a * bitZ b := by
  -- Four cases.
  cases a <;> cases b <;> decide

/-- `bitZ` is injective. -/
theorem bitZ_injective : Function.Injective bitZ := by
  -- Four cases.
  intro a b h
  cases a <;> cases b <;> first | rfl | exact absurd h (by decide)

/-- XOR of numbers is addition of their bit vectors. -/
theorem natBits_xor (a b : ℕ) : natBits (a ^^^ b) = natBits a + natBits b := by
  -- Bit by bit.
  funext j
  simp [natBits, Nat.testBit_xor, bitZ_xor]

/-- The bit vector of `0`. -/
theorem natBits_zero : natBits 0 = 0 := by
  -- No bit is set.
  funext j
  simp [natBits, bitZ]

/-- Coordinate `x` of `natBits a` is bit `x` of `a`. -/
theorem natBits_apply (a x : ℕ) : natBits a x = bitZ (a.testBit x) := rfl

/-- A conditional XOR as a bit times a vector. -/
theorem natBits_ite_xor (b : Bool) (q c : ℕ) :
    natBits (if b then q ^^^ c else q) = natBits q + bitZ b • natBits c := by
  -- Case on the bit: `bitZ false = 0`, `bitZ true = 1`.
  cases b
  · funext j; simp [bitZ]
  · simp [natBits_xor, bitZ]

/-- A number is determined by its bit vector. -/
theorem natBits_injective : Function.Injective natBits :=
  fun _ _ h => Nat.eq_of_testBit_eq fun j => bitZ_injective (congrFun h j)

/-- Vectors over `ZMod 2` have characteristic two. -/
theorem add_self_eq_zero (m : ℕ → ZMod 2) : m + m = 0 := by
  -- Coordinate by coordinate, over the two elements of `ZMod 2`.
  funext j
  simp only [Pi.add_apply, Pi.zero_apply]
  generalize m j = a
  fin_cases a <;> decide

/-- The XOR of the values `f a` along a list, as a sum of bit vectors. -/
theorem natBits_foldl_xor (f : ℕ → ℕ) (c : ℕ) (l : List ℕ) :
    natBits (l.foldl (fun x a => x ^^^ f a) c) = natBits c + (l.map fun a => natBits (f a)).sum := by
  -- One element at a time.
  induction l generalizing c with
  | nil => simp
  | cons a l ih => simp [ih, natBits_xor, add_assoc]

/-- A bit as an integer coefficient acts on bit vectors as the bit in `ZMod 2`. -/
theorem bitCoeff_smul_eq (b : Bool) (m : ℕ → ZMod 2) : bitCoeff b • m = bitZ b • m := by
  -- Coordinate by coordinate, in both cases of the bit.
  funext j
  cases b <;> simp [bitCoeff, bitZ]

/-- A bit as an integer coefficient keeps or drops a vector. -/
theorem bitCoeff_smul_eq_ite (b : Bool) (m : ℕ → ZMod 2) :
    bitCoeff b • m = if b then m else 0 := by
  -- Both cases of the bit.
  cases b <;> simp [bitCoeff]

/-! ## Halving -/

section Halving

variable {M : Type*} [AddCommMonoid M]

/-- The sum of the block of `2 ^ k` consecutive leaves starting at `2 ^ k · idx`. -/
def blockSum (g : ℕ → M) (k idx : ℕ) : M := ∑ y ∈ range (2 ^ k), g (2 ^ k * idx + y)

/-- Blocks of size one are the leaves. -/
theorem blockSum_zero (g : ℕ → M) (idx : ℕ) : blockSum g 0 idx = g idx := by
  -- One term.
  simp [blockSum]

/-- A block of size `2 ^ (k + 1)` is the sum of its two halves. -/
theorem blockSum_succ (g : ℕ → M) (k idx : ℕ) :
    blockSum g (k + 1) idx = blockSum g k (2 * idx) + blockSum g k (2 * idx + 1) := by
  -- Split the range in two halves of `2 ^ k`.
  unfold blockSum
  rw [pow_succ, mul_two, sum_range_add]
  congr 1
  · refine sum_congr rfl fun y _ => ?_
    congr 1; ring
  · refine sum_congr rfl fun y _ => ?_
    congr 1; ring

/-- A sum over `range (n * m)` in `m` blocks of `n`. -/
theorem sum_range_mul_blocks (f : ℕ → M) (n m : ℕ) :
    ∑ x ∈ range (n * m), f x = ∑ a ∈ range m, ∑ b ∈ range n, f (n * a + b) := by
  -- One block at a time.
  induction m with
  | zero => simp
  | succ m ih => rw [Nat.mul_succ, sum_range_add, ih, sum_range_succ]

/-- Bit `j` of `2 ^ (j + 1) · a + b`, for `b < 2 ^ (j + 1)`, is bit `j` of `b`. -/
theorem testBit_two_pow_succ_mul_add {j a b : ℕ} (hb : b < 2 ^ (j + 1)) :
    (2 ^ (j + 1) * a + b).testBit j = b.testBit j := by
  -- The multiple of `2 ^ (j + 1)` adds an even number to the quotient by `2 ^ j`.
  have := hb
  rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq]
  congr 2
  have h : 2 ^ (j + 1) * a = 2 ^ j * (2 * a) := by ring
  rw [h, Nat.add_comm, Nat.add_mul_div_left _ _ (by positivity)]
  omega

/-- The odd blocks of size `2 ^ j` hold exactly the leaves whose bit `j` is set. -/
theorem sum_blockSum_odd (g : ℕ → M) (j m : ℕ) :
    ∑ a ∈ range m, blockSum g j (2 * a + 1) =
      ∑ x ∈ range (2 ^ (j + 1) * m), if x.testBit j then g x else 0 := by
  -- Cut the range into blocks of `2 ^ (j + 1)`: the lower half of each has bit `j` clear, the
  -- upper half set.
  rw [sum_range_mul_blocks]
  refine sum_congr rfl fun a _ => ?_
  have hr : range (2 ^ (j + 1)) = range (2 ^ j + 2 ^ j) := by rw [pow_succ, mul_two]
  rw [hr, sum_range_add]
  have hlow : ∑ b ∈ range (2 ^ j), (if (2 ^ (j + 1) * a + b).testBit j
      then g (2 ^ (j + 1) * a + b) else 0) = 0 := by
    refine sum_eq_zero fun b hb => ?_
    have hb' : b < 2 ^ (j + 1) := by
      have := mem_range.1 hb; rw [pow_succ]; omega
    rw [testBit_two_pow_succ_mul_add hb', Nat.testBit_lt_two_pow (mem_range.1 hb)]
    rfl
  rw [hlow, zero_add, blockSum]
  refine sum_congr rfl fun y hy => ?_
  have hy' : 2 ^ j + y < 2 ^ (j + 1) := by
    have := mem_range.1 hy; rw [pow_succ]; omega
  rw [testBit_two_pow_succ_mul_add hy', Nat.testBit_two_pow_add_eq,
    Nat.testBit_lt_two_pow (mem_range.1 hy)]
  simp only [Bool.not_false, ite_true]
  congr 1; ring

end Halving

/-! ## Leaves labelled by their bits -/

/-- Leaf `x` of a tree of depth `K` labelled by the bits of `x`. -/
def leafLabel (K : ℕ) (x : Fin (2 ^ K)) (j : Fin K) : Bool := (x : ℕ).testBit j

/-- The relabelling `x ↦ x ⊕ δ` of the leaves, which puts the hidden leaf `δ` at `0`. -/
def xorPerm (K : ℕ) (δ : Fin (2 ^ K)) : Equiv.Perm (Fin (2 ^ K)) where
  toFun x := ⟨x ^^^ δ, Nat.xor_lt_two_pow x.2 δ.2⟩
  invFun x := ⟨x ^^^ δ, Nat.xor_lt_two_pow x.2 δ.2⟩
  left_inv x := by ext; simp [Nat.xor_assoc]
  right_inv x := by ext; simp [Nat.xor_assoc]

/-- The verifier's row from the halving: the prover's row on the leaves relabelled by
`x ↦ x ⊕ δ`, with the hidden leaf (now leaf `0`) zero, is the verifier's row `q j`. -/
theorem voleV_xorPerm (K : ℕ) (r : Fin (2 ^ K) → ℕ → ZMod 2) (δ : Fin (2 ^ K)) (j : Fin K) :
    voleV (leafLabel K) (fun x => if (x : ℕ) = 0 then 0 else r (xorPerm K δ x)) j =
      voleQ (leafLabel K) r δ j := by
  -- Substitute `y = x ⊕ δ`: bit `j` of `x` is set exactly when `y` and `δ` differ in bit `j`.
  rw [voleQ_eq_sum_ne add_self_eq_zero, voleV]
  refine Fintype.sum_equiv (xorPerm K δ) _ _ fun x => ?_
  simp only [bitCoeff_smul_eq, leafLabel, xorPerm, Equiv.coe_fn_mk, Nat.testBit_xor]
  by_cases hx : (x : ℕ) = 0
  · funext i; simp [hx, bitZ]
  · have hne : (x : ℕ) ^^^ δ ≠ δ := by
      intro h; apply hx
      have := congrArg (· ^^^ (δ : ℕ)) h; simpa [Nat.xor_assoc] using this
    funext i
    by_cases hb : (x : ℕ).testBit j <;> simp [hx, hb, bitZ]

end Assay.Vole
