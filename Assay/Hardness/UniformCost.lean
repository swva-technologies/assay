/-
  Assay - machine-checked cryptographic reference specifications
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/hatter6822/Orbcrypt/blob/main/LICENSE
-/

module
public import Assay.Hardness.Uniform
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# A register-machine cost model for uniform projections

`Assay/Hardness/Uniform.lean` describes the graph-isomorphism encoders by arithmetic terms and
cites the textbook fact that such terms are evaluated in logarithmic space. This file makes
the machine explicit and proves its resource bounds, leaving only the bit-level step.

The machine is a stack machine over `ℕ` (`StackOp`): push `m`, a coordinate of the entry or a
numeral; replace the top values by their sum, truncated difference, product, quotient,
remainder or a comparison `if a < b then c else d`; and read one adjacency bit. A term compiles
to a program of its own size (`ArithTerm.compile`, `ArithTerm.run_compile`), and an entry of a
uniform projection to a fixed program (`UniformProjection.entryProgram`,
`UniformProjection.run_entryProgram`). On every input:

* the program has a fixed length, so each entry takes a constant number of operations;
* the stack never holds more values than the program's length
  (`length_le_of_mem_states`), a constant number of registers;
* at every position inside the output's sides, every value ever on the stack is below
  `2 ^ (a · (log₂ m + 1) + b)` for constants `a` and `b` of the projection
  (`UniformProjection.exists_states_lt_pow`): every register has `O(log m)` bits.

So an output entry is computed with a constant number of registers of `O(log m)` bits by a
constant number of operations `+`, `-`, `*`, `/`, `%`, `<` and one input read, and the output is
enumerated by counters below the sides, which are polynomial in `m`. What remains informal is
the bit level: that these six operations on `O(log m)`-bit binary numbers, and such a machine
with a constant number of `O(log m)`-bit registers, run in logarithmic space on a Turing
machine. No Turing-machine model is formalised.

## Main definitions

* `Assay.StackOp`, `Assay.StackOp.step`, `Assay.StackOp.run`, `Assay.StackOp.states`.
* `Assay.ArithTerm.compile`, `Assay.ArithTerm.valueBound`.
* `Assay.UniformProjection.entryProgram`.

## Main results

* `Assay.ArithTerm.run_compile`, `Assay.UniformProjection.run_entryProgram` — correctness.
* `Assay.StackOp.length_le_of_mem_states` — registers.
* `Assay.UniformProjection.exists_states_lt_pow` — register width.
-/

@[expose] public section

namespace Assay

/-- Instructions of the stack machine over `ℕ` with `k` index coordinates. -/
inductive StackOp (k : ℕ) : Type where
  /-- Push the number of vertices `m`. -/
  | size : StackOp k
  /-- Push coordinate `i` of the entry. -/
  | var : Fin k → StackOp k
  /-- Push a numeral. -/
  | const : ℕ → StackOp k
  /-- Replace `b, a` (top first) by `a + b`. -/
  | add : StackOp k
  /-- Replace `b, a` by `a - b` (truncated). -/
  | sub : StackOp k
  /-- Replace `b, a` by `a * b`. -/
  | mul : StackOp k
  /-- Replace `b, a` by `a / b`. -/
  | div : StackOp k
  /-- Replace `b, a` by `a % b`. -/
  | mod : StackOp k
  /-- Replace `d, c, b, a` by `c` if `a < b` and `d` otherwise. -/
  | ite : StackOp k
  /-- Replace `v, u` by the adjacency bit `(u, v)` as `1` or `0` (`0` outside the vertices). -/
  | adj : StackOp k

namespace PolyBounded

/-- Powers of `N + 1` grow with the exponent. -/
theorem pow_le_pow_of_le (N d e : ℕ) (h : d ≤ e) : (N + 1) ^ d ≤ (N + 1) ^ e :=
  Nat.pow_le_pow_right (Nat.succ_pos N) h

/-- Sums of polynomially bounded functions are polynomially bounded. -/
theorem add {f g : ℕ → ℕ} (hf : PolyBounded f) (hg : PolyBounded g) :
    PolyBounded fun N => f N + g N := by
  obtain ⟨c₁, d₁, h₁⟩ := hf; obtain ⟨c₂, d₂, h₂⟩ := hg
  refine ⟨c₁ + c₂, max d₁ d₂, fun N => ?_⟩
  have e₁ := Nat.mul_le_mul_left c₁ (pow_le_pow_of_le N d₁ (max d₁ d₂) (le_max_left _ _))
  have e₂ := Nat.mul_le_mul_left c₂ (pow_le_pow_of_le N d₂ (max d₁ d₂) (le_max_right _ _))
  have g₁ := h₁ N; have g₂ := h₂ N
  show f N + g N ≤ _
  rw [Nat.add_mul]; omega

/-- `(f + 1)(g + 1)` is polynomially bounded with `f` and `g`. -/
theorem succ_mul_succ {f g : ℕ → ℕ} (hf : PolyBounded f) (hg : PolyBounded g) :
    PolyBounded fun N => (f N + 1) * (g N + 1) := by
  obtain ⟨c₁, d₁, h₁⟩ := hf; obtain ⟨c₂, d₂, h₂⟩ := hg
  refine ⟨(c₁ + 1) * (c₂ + 1), d₁ + d₂, fun N => ?_⟩
  have p₁ : 1 ≤ (N + 1) ^ d₁ := Nat.one_le_pow _ _ (Nat.succ_pos N)
  have p₂ : 1 ≤ (N + 1) ^ d₂ := Nat.one_le_pow _ _ (Nat.succ_pos N)
  show (f N + 1) * (g N + 1) ≤ _
  calc (f N + 1) * (g N + 1)
      ≤ ((c₁ + 1) * (N + 1) ^ d₁) * ((c₂ + 1) * (N + 1) ^ d₂) := by
        apply Nat.mul_le_mul
        · have := h₁ N; nlinarith
        · have := h₂ N; nlinarith
    _ = (c₁ + 1) * (c₂ + 1) * (N + 1) ^ (d₁ + d₂) := by rw [pow_add]; ring

/-- Finite sums of polynomially bounded functions are polynomially bounded. -/
theorem sum {ι : Type*} (s : Finset ι) {f : ι → ℕ → ℕ} (hf : ∀ i, PolyBounded (f i)) :
    PolyBounded fun N => ∑ i ∈ s, f i N := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0, 0, fun N => by simp⟩
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (hf i).add ih

/-- A polynomial bound of a polynomially bounded argument is polynomially bounded. -/
theorem comp {f g : ℕ → ℕ} (c d : ℕ) (hfc : ∀ N, f N ≤ c * (N + 1) ^ d)
    (hg : PolyBounded g) : PolyBounded fun m => f (g m) := by
  obtain ⟨c', d', hg⟩ := hg
  refine ⟨c * (c' + 1) ^ d, d * d', fun m => (hfc (g m)).trans ?_⟩
  have h1 : g m + 1 ≤ (c' + 1) * (m + 1) ^ d' := by
    have := hg m
    have : 1 ≤ (m + 1) ^ d' := Nat.one_le_pow _ _ (Nat.succ_pos m)
    nlinarith
  calc c * (g m + 1) ^ d ≤ c * ((c' + 1) * (m + 1) ^ d') ^ d :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h1 d)
    _ = c * (c' + 1) ^ d * (m + 1) ^ (d * d') := by rw [mul_pow, ← pow_mul, mul_comm d' d]; ring

/-- **Width.** A polynomially bounded value has `O(log m)` bits: it is below
`2 ^ (a · (log₂ m + 1) + b)` for constants `a`, `b`. -/
theorem exists_lt_two_pow {f : ℕ → ℕ} (hf : PolyBounded f) :
    ∃ a b : ℕ, ∀ m, f m < 2 ^ (a * (Nat.log 2 m + 1) + b) := by
  obtain ⟨c, d, h⟩ := hf
  refine ⟨d, c, fun m => ?_⟩
  have hm : m + 1 ≤ 2 ^ (Nat.log 2 m + 1) := Nat.lt_pow_succ_log_self (by norm_num) m
  have hX : (m + 1) ^ d ≤ 2 ^ (d * (Nat.log 2 m + 1)) := by
    rw [pow_mul']; exact Nat.pow_le_pow_left hm d
  have hX1 : 1 ≤ (m + 1) ^ d := Nat.one_le_pow _ _ (Nat.succ_pos m)
  have hc : c < 2 ^ c := Nat.lt_two_pow_self
  calc f m ≤ c * (m + 1) ^ d := h m
    _ < 2 ^ c * (m + 1) ^ d := Nat.mul_lt_mul_of_pos_right hc hX1
    _ ≤ 2 ^ c * 2 ^ (d * (Nat.log 2 m + 1)) := Nat.mul_le_mul_left _ hX
    _ = 2 ^ (d * (Nat.log 2 m + 1) + c) := by rw [← pow_add, add_comm]

end PolyBounded

namespace StackOp

variable {k : ℕ}

/-- One instruction at `m` vertices, adjacency `g` and entry coordinates `x`. An instruction
that finds too few values leaves the stack unchanged. -/
def step (m : ℕ) (g : Fin m → Fin m → Bool) (x : Fin k → ℕ) : StackOp k → List ℕ → List ℕ
  | size, s => m :: s
  | var i, s => x i :: s
  | const n, s => n :: s
  | add, b :: a :: s => (a + b) :: s
  | sub, b :: a :: s => (a - b) :: s
  | mul, b :: a :: s => (a * b) :: s
  | div, b :: a :: s => (a / b) :: s
  | mod, b :: a :: s => (a % b) :: s
  | ite, d :: c :: b :: a :: s => (if a < b then c else d) :: s
  | adj, v :: u :: s =>
      (if h : u < m ∧ v < m then (if g ⟨u, h.1⟩ ⟨v, h.2⟩ then 1 else 0) else 0) :: s
  | _, s => s

/-- Run a program from a stack. -/
def run (m : ℕ) (g : Fin m → Fin m → Bool) (x : Fin k → ℕ) (p : List (StackOp k))
    (s : List ℕ) : List ℕ :=
  p.foldl (fun s op => step m g x op s) s

/-- The stacks a run passes through, the initial and final ones included. -/
def states (m : ℕ) (g : Fin m → Fin m → Bool) (x : Fin k → ℕ) :
    List (StackOp k) → List ℕ → List (List ℕ)
  | [], s => [s]
  | op :: p, s => s :: states m g x p (step m g x op s)

variable (m : ℕ) (g : Fin m → Fin m → Bool) (x : Fin k → ℕ)

/-- Running a concatenation runs its parts in turn. -/
@[simp] theorem run_append (p q : List (StackOp k)) (s : List ℕ) :
    run m g x (p ++ q) s = run m g x q (run m g x p s) := by
  simp [run, List.foldl_append]

/-- Running a program that starts with `op`. -/
@[simp] theorem run_cons (op : StackOp k) (p : List (StackOp k)) (s : List ℕ) :
    run m g x (op :: p) s = run m g x p (step m g x op s) := rfl

/-- Running the empty program. -/
@[simp] theorem run_nil (s : List ℕ) : run m g x [] s = s := rfl

/-- Running one instruction is a step. -/
@[simp] theorem run_singleton (op : StackOp k) (s : List ℕ) :
    run m g x [op] s = step m g x op s := rfl

/-- The initial stack is among the states. -/
theorem mem_states_self (p : List (StackOp k)) (s : List ℕ) : s ∈ states m g x p s := by
  cases p <;> simp [states]

/-- The states of a concatenation are those of its first part and those of its second part
from where the first ends. -/
theorem mem_states_append {p q : List (StackOp k)} {s st : List ℕ} :
    st ∈ states m g x (p ++ q) s ↔ st ∈ states m g x p s ∨ st ∈ states m g x q (run m g x p s) := by
  induction p generalizing s with
  | nil =>
    simp only [List.nil_append, states, List.mem_singleton, run, List.foldl_nil]
    constructor
    · exact Or.inr
    · rintro (rfl | h)
      · exact mem_states_self m g x q st
      · exact h
  | cons op p ih =>
    simp only [List.cons_append, states, List.mem_cons, ih, run, List.foldl_cons]
    tauto

/-- One instruction pushes at most one value. -/
theorem length_step_le (op : StackOp k) (s : List ℕ) :
    (step m g x op s).length ≤ s.length + 1 := by
  rcases op with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ <;>
    rcases s with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _⟩⟩⟩⟩ <;> simp [step]

/-- **Registers.** No stack a run passes through is longer than the initial stack plus the
program. -/
theorem length_le_of_mem_states {p : List (StackOp k)} {s st : List ℕ}
    (h : st ∈ states m g x p s) : st.length ≤ s.length + p.length := by
  induction p generalizing s with
  | nil => simp only [states, List.mem_singleton] at h; subst h; simp
  | cons op p ih =>
    simp only [states, List.mem_cons] at h
    rcases h with rfl | h
    · simp
    · have := ih h
      have := length_step_le m g x op s
      simp only [List.length_cons]; omega

end StackOp

namespace ArithTerm

variable {k : ℕ}

/-- The program of a term, in postfix order. -/
def compile : ArithTerm k → List (StackOp k)
  | size => [.size]
  | var i => [.var i]
  | const n => [.const n]
  | add a b => a.compile ++ b.compile ++ [.add]
  | sub a b => a.compile ++ b.compile ++ [.sub]
  | mul a b => a.compile ++ b.compile ++ [.mul]
  | div a b => a.compile ++ b.compile ++ [.div]
  | mod a b => a.compile ++ b.compile ++ [.mod]
  | ite a b c d => a.compile ++ b.compile ++ c.compile ++ d.compile ++ [.ite]

variable (m : ℕ) (g : Fin m → Fin m → Bool) (x : Fin k → ℕ)

/-- **Correctness.** Running a term's program pushes its value. -/
theorem run_compile (t : ArithTerm k) (s : List ℕ) :
    StackOp.run m g x t.compile s = t.eval m x :: s := by
  induction t generalizing s with
  | size => rfl
  | var i => rfl
  | const n => rfl
  | add a b ha hb => simp [compile, ha, hb, StackOp.step, eval]
  | sub a b ha hb => simp [compile, ha, hb, StackOp.step, eval]
  | mul a b ha hb => simp [compile, ha, hb, StackOp.step, eval]
  | div a b ha hb => simp [compile, ha, hb, StackOp.step, eval]
  | mod a b ha hb => simp [compile, ha, hb, StackOp.step, eval]
  | ite a b c d ha hb hc hd => simp [compile, ha, hb, hc, hd, StackOp.step, eval]

/-- A bound on every value met while evaluating a term, when `m` and the coordinates are at
most `N`: sums for `+`, `-`, `/`, `%` and the conditional, and `(A + 1)(B + 1)` for `*`. -/
def valueBound (N : ℕ) : ArithTerm k → ℕ
  | size => N
  | var _ => N
  | const n => n
  | add a b => a.valueBound N + b.valueBound N
  | sub a b => a.valueBound N + b.valueBound N
  | mul a b => (a.valueBound N + 1) * (b.valueBound N + 1)
  | div a b => a.valueBound N + b.valueBound N
  | mod a b => a.valueBound N + b.valueBound N
  | ite a b c d => a.valueBound N + b.valueBound N + c.valueBound N + d.valueBound N

/-- The value of a term is within its bound. -/
theorem eval_le_valueBound {N : ℕ} (hm : m ≤ N) (hx : ∀ i, x i ≤ N) (t : ArithTerm k) :
    t.eval m x ≤ t.valueBound N := by
  induction t with
  | size => exact hm
  | var i => exact hx i
  | const n => exact le_rfl
  | add a b ha hb => simp only [eval, valueBound]; omega
  | sub a b ha hb => simp only [eval, valueBound]; omega
  | mul a b ha hb =>
    simp only [eval, valueBound]
    exact (Nat.mul_le_mul ha hb).trans (Nat.mul_le_mul (Nat.le_succ _) (Nat.le_succ _))
  | div a b ha hb =>
    simp only [eval, valueBound]; have := Nat.div_le_self (a.eval m x) (b.eval m x); omega
  | mod a b ha hb =>
    simp only [eval, valueBound]; have := Nat.mod_le (a.eval m x) (b.eval m x); omega
  | ite a b c d _ _ hc hd => simp only [eval, valueBound]; split_ifs <;> omega

/-- Every value on `st` is from `s` or at most `V`. -/
def BoundedOver (s : List ℕ) (V : ℕ) (st : List ℕ) : Prop := ∀ v ∈ st, v ∈ s ∨ v ≤ V

/-- A larger bound. -/
theorem BoundedOver.mono {s : List ℕ} {V W : ℕ} {st : List ℕ} (h : BoundedOver s V st)
    (hVW : V ≤ W) : BoundedOver s W st := fun v hv => (h v hv).imp_right (·.trans hVW)

/-- Over `u :: s` with `u ≤ V` is over `s`. -/
theorem BoundedOver.of_cons {s : List ℕ} {u V : ℕ} {st : List ℕ} (hu : u ≤ V)
    (h : BoundedOver (u :: s) V st) : BoundedOver s V st := fun v hv => by
  rcases h v hv with h | h
  · simp only [List.mem_cons] at h
    rcases h with rfl | h
    · exact Or.inr hu
    · exact Or.inl h
  · exact Or.inr h

/-- The values of `vs ++ s` are bounded over `s` when those of `vs` are at most `V`. -/
theorem boundedOver_append {s vs : List ℕ} {V : ℕ} (h : ∀ v ∈ vs, v ≤ V) :
    BoundedOver s V (vs ++ s) := fun v hv => by
  rcases List.mem_append.mp hv with hv | hv
  · exact Or.inr (h v hv)
  · exact Or.inl hv

/-- The two-argument case: the states of `a.compile ++ b.compile ++ [op]`, for an instruction
replacing `eval b, eval a` by a value at most `V`. -/
theorem boundedOver_states_binary {N V : ℕ} (hm : m ≤ N) (hx : ∀ i, x i ≤ N)
    (a b : ArithTerm k) (op : StackOp k)
    (ha : ∀ s, ∀ st ∈ StackOp.states m g x a.compile s, BoundedOver s (a.valueBound N) st)
    (hb : ∀ s, ∀ st ∈ StackOp.states m g x b.compile s, BoundedOver s (b.valueBound N) st)
    (haV : a.valueBound N ≤ V) (hbV : b.valueBound N ≤ V)
    (hop : ∀ s, ∃ r ≤ V, StackOp.step m g x op (b.eval m x :: a.eval m x :: s) = r :: s)
    (s : List ℕ) :
    ∀ st ∈ StackOp.states m g x (a.compile ++ b.compile ++ [op]) s, BoundedOver s V st := by
  have hea := (eval_le_valueBound m x hm hx a).trans haV
  have heb := (eval_le_valueBound m x hm hx b).trans hbV
  intro st h
  simp only [StackOp.mem_states_append, StackOp.run_append, run_compile] at h
  rcases h with (h | h) | h
  · exact (ha s st h).mono haV
  · exact ((hb _ st h).mono hbV).of_cons hea
  · obtain ⟨r, hr, hstep⟩ := hop s
    simp only [StackOp.states, List.mem_cons, List.not_mem_nil,
      or_false] at h
    rcases h with rfl | rfl
    · exact boundedOver_append (vs := [b.eval m x, a.eval m x]) (by simp [hea, heb])
    · rw [hstep]; exact boundedOver_append (vs := [r]) (by simp [hr])

/-- **Register width for a term.** Every stack a run of `t.compile` passes through holds the
initial values and values at most `t.valueBound N`. -/
theorem boundedOver_states {N : ℕ} (hm : m ≤ N) (hx : ∀ i, x i ≤ N) (t : ArithTerm k)
    (s : List ℕ) :
    ∀ st ∈ StackOp.states m g x t.compile s, BoundedOver s (t.valueBound N) st := by
  have hev := eval_le_valueBound m x hm hx
  induction t generalizing s with
  | size =>
    intro st h
    simp only [compile, StackOp.states, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl
    · exact fun v hv => Or.inl hv
    · exact boundedOver_append (vs := [_]) (by simpa [StackOp.step] using hev size)
  | var i =>
    intro st h
    simp only [compile, StackOp.states, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl
    · exact fun v hv => Or.inl hv
    · exact boundedOver_append (vs := [_]) (by simpa [StackOp.step] using hev (var i))
  | const n =>
    intro st h
    simp only [compile, StackOp.states, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl
    · exact fun v hv => Or.inl hv
    · exact boundedOver_append (vs := [_]) (by simpa [StackOp.step] using hev (const n))
  | add a b ha hb =>
    exact boundedOver_states_binary m g x hm hx a b .add ha hb (by simp [valueBound])
      (by simp [valueBound]) (fun s => ⟨_, hev (add a b), rfl⟩) s
  | sub a b ha hb =>
    exact boundedOver_states_binary m g x hm hx a b .sub ha hb (by simp [valueBound])
      (by simp [valueBound]) (fun s => ⟨_, hev (sub a b), rfl⟩) s
  | mul a b ha hb =>
    exact boundedOver_states_binary m g x hm hx a b .mul ha hb
      (by simp only [valueBound]; nlinarith) (by simp only [valueBound]; nlinarith)
      (fun s => ⟨_, hev (mul a b), rfl⟩) s
  | div a b ha hb =>
    exact boundedOver_states_binary m g x hm hx a b .div ha hb (by simp [valueBound])
      (by simp [valueBound]) (fun s => ⟨_, hev (div a b), rfl⟩) s
  | mod a b ha hb =>
    exact boundedOver_states_binary m g x hm hx a b .mod ha hb (by simp [valueBound])
      (by simp [valueBound]) (fun s => ⟨_, hev (mod a b), rfl⟩) s
  | ite a b c d ha hb hc hd =>
    have hva : a.valueBound N ≤ (ite a b c d).valueBound N := by simp only [valueBound]; omega
    have hvb : b.valueBound N ≤ (ite a b c d).valueBound N := by simp only [valueBound]; omega
    have hvc : c.valueBound N ≤ (ite a b c d).valueBound N := by simp only [valueBound]; omega
    have hvd : d.valueBound N ≤ (ite a b c d).valueBound N := by simp only [valueBound]; omega
    have hea := (hev a).trans hva
    have heb := (hev b).trans hvb
    have hec := (hev c).trans hvc
    intro st h
    simp only [compile, StackOp.mem_states_append, StackOp.run_append, run_compile] at h
    rcases h with (((h | h) | h) | h) | h
    · exact (ha s st h).mono hva
    · exact ((hb _ st h).mono hvb).of_cons hea
    · exact (((hc _ st h).mono hvc).of_cons heb).of_cons hea
    · exact ((((hd _ st h).mono hvd).of_cons hec).of_cons heb).of_cons hea
    · simp only [StackOp.states, List.mem_cons, List.not_mem_nil,
        or_false] at h
      rcases h with rfl | rfl
      · exact boundedOver_append
          (vs := [d.eval m x, c.eval m x, b.eval m x, a.eval m x])
          (by simp [hea, heb, hec, (hev d).trans hvd])
      · exact boundedOver_append (vs := [_]) (by simpa [StackOp.step] using hev (ite a b c d))

/-- The value bound grows with `N`. -/
theorem valueBound_mono (t : ArithTerm k) {N N' : ℕ} (h : N ≤ N') :
    t.valueBound N ≤ t.valueBound N' := by
  induction t with
  | size | var => exact h
  | const => exact le_rfl
  | add a b ha hb | sub a b ha hb | div a b ha hb | mod a b ha hb =>
    simp only [valueBound]; omega
  | mul a b ha hb =>
    simp only [valueBound]; exact Nat.mul_le_mul (by omega) (by omega)
  | ite a b c d ha hb hc hd => simp only [valueBound]; omega

/-- The value bound is polynomial in `N`. -/
theorem polyBounded_valueBound (t : ArithTerm k) : PolyBounded t.valueBound := by
  induction t with
  | size | var => exact ⟨1, 1, fun N => by simp [valueBound]⟩
  | const n => exact ⟨n, 0, fun N => by simp [valueBound]⟩
  | add a b ha hb | sub a b ha hb | div a b ha hb | mod a b ha hb => exact ha.add hb
  | mul a b ha hb => exact ha.succ_mul_succ hb
  | ite a b c d ha hb hc hd => exact ((ha.add hb).add hc).add hd

end ArithTerm

namespace StackOp

variable {k : ℕ} (m : ℕ) (g : Fin m → Fin m → Bool) (x : Fin k → ℕ)

/-- The final stack is among the states. -/
theorem run_mem_states (p : List (StackOp k)) (s : List ℕ) : run m g x p s ∈ states m g x p s := by
  induction p generalizing s with
  | nil => simp [run, states]
  | cons op p ih => exact List.mem_cons_of_mem _ (ih _)

/-- A bound kept by both parts of a program is kept by the whole. -/
theorem le_of_mem_states_append {V : ℕ} {p q : List (StackOp k)}
    (hp : ∀ s, (∀ v ∈ s, v ≤ V) → ∀ st ∈ states m g x p s, ∀ v ∈ st, v ≤ V)
    (hq : ∀ s, (∀ v ∈ s, v ≤ V) → ∀ st ∈ states m g x q s, ∀ v ∈ st, v ≤ V)
    (s : List ℕ) (hs : ∀ v ∈ s, v ≤ V) :
    ∀ st ∈ states m g x (p ++ q) s, ∀ v ∈ st, v ≤ V := by
  intro st h
  rcases (mem_states_append m g x).mp h with h | h
  · exact hp s hs st h
  · exact hq _ (hp s hs _ (run_mem_states m g x p s)) st h

/-- Pushing numerals at most `V`, reading adjacency bits and comparisons keep every value at
most `V`, for `V ≥ 1`. -/
theorem le_of_mem_states_of_select {V : ℕ} (hV : 1 ≤ V) (p : List (StackOp k))
    (hp : ∀ op ∈ p, op = .adj ∨ op = .ite ∨ ∃ n ≤ V, op = .const n)
    (s : List ℕ) (hs : ∀ v ∈ s, v ≤ V) : ∀ st ∈ states m g x p s, ∀ v ∈ st, v ≤ V := by
  induction p generalizing s with
  | nil => simp only [states, List.mem_singleton]; rintro st rfl; exact hs
  | cons op p ih =>
    have hstep : ∀ v ∈ step m g x op s, v ≤ V := by
      rcases hp op List.mem_cons_self with rfl | rfl | ⟨n, hn, rfl⟩
      · rcases s with _ | ⟨_, _ | ⟨_, _⟩⟩ <;> simp only [step] <;> try exact hs
        intro v hv
        simp only [List.mem_cons] at hv
        rcases hv with rfl | hv
        · split_ifs <;> omega
        · exact hs v (by simp [hv])
      · rcases s with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _⟩⟩⟩⟩ <;> simp only [step] <;> try exact hs
        intro v hv
        simp only [List.mem_cons] at hv
        rcases hv with rfl | hv
        · split_ifs <;> exact hs _ (by simp)
        · exact hs v (by simp [hv])
      · intro v hv
        simp only [step, List.mem_cons] at hv
        rcases hv with rfl | hv
        · exact hn
        · exact hs v hv
    intro st h
    simp only [states, List.mem_cons] at h
    rcases h with rfl | h
    · exact hs
    · exact ih (fun op hop => hp op (List.mem_cons_of_mem _ hop)) _ hstep st h

end StackOp

namespace ArithTerm

variable {k : ℕ} (m : ℕ) (g : Fin m → Fin m → Bool) (x : Fin k → ℕ)

/-- Started from values at most `V ≥ valueBound N t`, a term's program keeps every value at
most `V`. -/
theorem le_of_mem_states {N V : ℕ} (hm : m ≤ N) (hx : ∀ i, x i ≤ N) (t : ArithTerm k)
    (hV : t.valueBound N ≤ V) (s : List ℕ) (hs : ∀ v ∈ s, v ≤ V) :
    ∀ st ∈ StackOp.states m g x t.compile s, ∀ v ∈ st, v ≤ V := fun st h v hv =>
  ((boundedOver_states m g x hm hx t s st h).mono hV v hv).elim (hs v) id

end ArithTerm

namespace UniformProjection

variable {k : ℕ} (U : UniformProjection k)

/-- The program of one output entry: compute `g = [0 < reads] · bit(src, dst)` and select
`val₁` if `0 < g`, `val₀` otherwise. -/
def entryProgram : List (StackOp k) :=
  [.const 0, .const 0] ++ U.reads.compile ++ U.src.compile ++ U.dst.compile ++
    [.adj, .const 0, .ite] ++ U.val₁.compile ++ U.val₀.compile ++ [.ite]

/-- **Correctness.** The entry program computes the entry. -/
theorem run_entryProgram (m : ℕ) (g : Fin m → Fin m → Bool) (x : Fin k → ℕ) :
    StackOp.run m g x U.entryProgram [] = [U.entry m g x] := by
  simp only [entryProgram, StackOp.run_append, ArithTerm.run_compile, StackOp.run_cons,
    StackOp.run_nil, StackOp.step]
  simp only [entry, pos]
  by_cases hr : 0 < U.reads.eval m x <;> by_cases hs : U.src.eval m x < m <;>
    by_cases hd : U.dst.eval m x < m <;> simp_all <;> split_ifs <;> simp_all

/-- **Registers.** Computing an entry never holds more values than the entry program's
length, a constant of the projection. -/
theorem length_le_of_mem_states (m : ℕ) (g : Fin m → Fin m → Bool) (x : Fin k → ℕ)
    {st : List ℕ} (h : st ∈ StackOp.states m g x U.entryProgram []) :
    st.length ≤ U.entryProgram.length := by
  simpa using StackOp.length_le_of_mem_states m g x h

/-- A bound on the coordinates of an entry inside the output, and on `m`: `m` plus the
sides. -/
def coordBound (m : ℕ) : ℕ := m + ∑ i, U.sideAt m i

/-- A bound on every value met while computing an entry inside the output. -/
def entryBound (m : ℕ) : ℕ :=
  U.reads.valueBound (U.coordBound m) + U.src.valueBound (U.coordBound m) +
    U.dst.valueBound (U.coordBound m) + U.val₁.valueBound (U.coordBound m) +
    U.val₀.valueBound (U.coordBound m) + 1

/-- Every value met while computing an entry inside the output is at most `entryBound`. -/
theorem le_entryBound_of_mem_states (m : ℕ) (g : Fin m → Fin m → Bool) (x : Fin k → ℕ)
    (hx : ∀ i, x i < U.sideAt m i) {st : List ℕ}
    (h : st ∈ StackOp.states m g x U.entryProgram []) : ∀ v ∈ st, v ≤ U.entryBound m := by
  have hm : m ≤ U.coordBound m := Nat.le_add_right _ _
  have hxN : ∀ i, x i ≤ U.coordBound m := fun i =>
    (hx i).le.trans ((Finset.single_le_sum (fun j _ => Nat.zero_le (U.sideAt m j))
      (Finset.mem_univ i)).trans (Nat.le_add_left _ _))
  have hV : 1 ≤ U.entryBound m := Nat.le_add_left _ _
  have term : ∀ t : ArithTerm k, t.valueBound (U.coordBound m) ≤ U.entryBound m →
      ∀ s, (∀ v ∈ s, v ≤ U.entryBound m) →
        ∀ st ∈ StackOp.states m g x t.compile s, ∀ v ∈ st, v ≤ U.entryBound m :=
    fun t ht => ArithTerm.le_of_mem_states m g x hm hxN t ht
  have sel : ∀ p : List (StackOp k), (∀ op ∈ p, op = .adj ∨ op = .ite ∨
      ∃ n ≤ U.entryBound m, op = .const n) → ∀ s, (∀ v ∈ s, v ≤ U.entryBound m) →
        ∀ st ∈ StackOp.states m g x p s, ∀ v ∈ st, v ≤ U.entryBound m :=
    fun p hp => StackOp.le_of_mem_states_of_select m g x hV p hp
  have hsel₁ := sel [.const 0, .const 0] (by simp)
  have hsel₂ := sel [.adj, .const 0, .ite] (by simp)
  have hsel₃ := sel [.ite] (by simp)
  simp only [entryBound] at term
  have hr := term U.reads (by omega)
  have hs := term U.src (by omega)
  have hd := term U.dst (by omega)
  have h₁ := term U.val₁ (by omega)
  have h₀ := term U.val₀ (by omega)
  simp only [entryBound] at hsel₁ hsel₂ hsel₃ ⊢
  unfold entryProgram at h
  refine StackOp.le_of_mem_states_append m g x ?_ hsel₃ [] (by simp) st h
  refine StackOp.le_of_mem_states_append m g x ?_ h₀
  refine StackOp.le_of_mem_states_append m g x ?_ h₁
  refine StackOp.le_of_mem_states_append m g x ?_ hsel₂
  refine StackOp.le_of_mem_states_append m g x ?_ hd
  refine StackOp.le_of_mem_states_append m g x ?_ hs
  exact StackOp.le_of_mem_states_append m g x hsel₁ hr

/-- The coordinate bound is polynomial in `m`. -/
theorem polyBounded_coordBound : PolyBounded U.coordBound :=
  (show PolyBounded fun m => m from ⟨1, 1, fun m => by simp⟩).add
    (PolyBounded.sum Finset.univ fun i => U.polyBounded_sideAt i)

/-- The entry bound is polynomial in `m`. -/
theorem polyBounded_entryBound : PolyBounded U.entryBound := by
  have term : ∀ t : ArithTerm k, PolyBounded fun m => t.valueBound (U.coordBound m) := by
    intro t
    obtain ⟨c, d, h⟩ := t.polyBounded_valueBound
    exact PolyBounded.comp c d h U.polyBounded_coordBound
  exact (((((term _).add (term _)).add (term _)).add (term _)).add (term _)).add
    ⟨1, 0, fun m => by simp⟩

/-- **Register width.** There are constants `a` and `b` such that, at every `m`, every
adjacency matrix and every entry inside the output, every value met while computing the entry
is below `2 ^ (a · (log₂ m + 1) + b)`: registers of `O(log m)` bits. -/
theorem exists_states_lt_pow : ∃ a b : ℕ, ∀ (m : ℕ) (g : Fin m → Fin m → Bool)
    (x : Fin k → ℕ), (∀ i, x i < U.sideAt m i) →
      ∀ st ∈ StackOp.states m g x U.entryProgram [], ∀ v ∈ st,
        v < 2 ^ (a * (Nat.log 2 m + 1) + b) := by
  obtain ⟨a, b, h⟩ := U.polyBounded_entryBound.exists_lt_two_pow
  exact ⟨a, b, fun m g x hx st hst v hv =>
    (U.le_entryBound_of_mem_states m g x hx hst v hv).trans_lt (h m)⟩

end UniformProjection

end Assay
