/-
  Assay - machine-checked cryptographic reference specifications
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/hatter6822/Orbcrypt/blob/main/LICENSE
-/

module
public import Assay.RandomOracle.RetrySalt
public import VCVio.OracleComp.Constructions.UniformPreimage

/-!
# Retrying cores that accept with a fixed law

`cmaExperiment_retrySign_le` asks for `δ`, the distance between a salt-retrying core and a
draw of an accepted attempt. When one attempt, on a fresh digest, accepts with some chance and
then draws its output from a fixed law, up to `K` attempts are within the chance that all `K`
fail of drawing that law directly (`measureETVDist_coreOut_le`), and averaged over the core's
first draw (`measureETVDist_retryCore_le`).

An attempt that returns a uniform solution of `f y = t` (`preimageAttempt`) is such an attempt
when the nonempty fibres of `f` have one size, as for affine maps (`card_filter_affine_eq`): it
accepts when the digest lies in the image and then returns a uniform input
(`attemptStep_preimageAttempt`), so the core is within the chance that `K` digests all miss the
image (`measureETVDist_retryCore_preimage_le`).
-/

@[expose] public section

open OracleComp OracleSpec MeasureTheory ENNReal

namespace Assay.RandomOracle

variable {R X A S : Type} [SampleableType R] {k : ℕ}

noncomputable section

/-- **One attempt**: a fresh digest and, on acceptance, the signature part drawn for it, with the
digest. -/
def attemptStep (attempt : R → Option (ProbComp X)) : ProbComp (Option (X × R)) := do
  let t ← ($ᵗ R : ProbComp R)
  match attempt t with
  | some px => (fun x => some (x, t)) <$> px
  | none => pure none

/-- The signature and the accepted salted digest of up to `n` attempts. -/
def coreOut (attempt : R → Option (ProbComp X)) (enc : X → SaltK k → S) (fail : S)
    (msg : ByteArray) (n : ℕ) : ProbComp (S × Option (ByteArray × R)) :=
  (fun z => (z.1.elim fail fun z => enc z.1 z.2, z.2.2)) <$> coreLoop (k := k) attempt msg n

/-- **An accepted attempt drawn directly**: a uniform salt and a draw of `D`, the signature
part and its digest. -/
def acceptedDraw (D : ProbComp (X × R)) (enc : X → SaltK k → S) (msg : ByteArray) :
    ProbComp (S × Option (ByteArray × R)) := do
  let ρ ← ($ᵗ SaltK k : ProbComp (SaltK k))
  let w ← D
  pure (enc w.1 ρ, some (msg ++ ρ.val, w.2))

/-- One more attempt: a salt, an attempt, and the remaining attempts on rejection. -/
theorem coreOut_succ (attempt : R → Option (ProbComp X)) (enc : X → SaltK k → S) (fail : S)
    (msg : ByteArray) (n : ℕ) :
    coreOut attempt enc fail msg (n + 1) = (do
      let ρ ← ($ᵗ SaltK k : ProbComp (SaltK k))
      let o ← attemptStep attempt
      match o with
      | some w => pure (enc w.1 ρ, some (msg ++ ρ.val, w.2))
      | none => coreOut attempt enc fail msg n) := by
  simp only [coreOut, coreLoop, attemptStep, map_bind, bind_assoc]
  refine bind_congr fun ρ => bind_congr fun t => ?_
  rcases attempt t with _ | px <;> simp

/-- **Attempts that accept with a fixed law**: if one attempt accepts when a coin comes up true
and then draws `D`, up to `n` attempts are within `Pr[coin = false]^n` of drawing an accepted
attempt directly. -/
theorem measureETVDist_coreOut_le (attempt : R → Option (ProbComp X)) (enc : X → SaltK k → S)
    (fail : S) (msg : ByteArray) (coin : ProbComp Bool) (D : ProbComp (X × R))
    (hstep : attemptStep attempt =ᵈ
      (do let b ← coin; if b then some <$> D else pure none)) (n : ℕ) :
    letI : MeasurableSpace (S × Option (ByteArray × R)) := ⊤
    measureETVDist (coreOut attempt enc fail msg n) (acceptedDraw (k := k) D enc msg) ≤
      Pr{let b ← coin}[b = false] ^ n := by
  let _ : MeasurableSpace (S × Option (ByteArray × R)) := ⊤
  -- Proof strategy: induction on `n`. Both sides draw a salt and the coin; on `true` they agree,
  -- on `false` the left side runs the remaining attempts and the right side draws afresh.
  induction n with
  | zero => simpa using measureETVDist_le_one _ _
  | succ n ih =>
    set G : SaltK k → X × R → ProbComp (S × Option (ByteArray × R)) :=
      fun ρ w => pure (enc w.1 ρ, some (msg ++ ρ.val, w.2))
    have hleft : coreOut attempt enc fail msg (n + 1) =ᵈ (do
        let ρ ← ($ᵗ SaltK k : ProbComp (SaltK k))
        let b ← coin
        if b then D >>= G ρ else coreOut attempt enc fail msg n) := by
      rw [coreOut_succ]
      refine EvalDistEq.bind_right _ fun ρ => ?_
      refine (EvalDistEq.bind_left hstep _).trans (EvalDistEq.of_evalDist_eq ?_)
      simp only [bind_assoc]
      refine congrArg _ (bind_congr fun b => ?_)
      cases b <;> simp [G]
    have hright : acceptedDraw (k := k) D enc msg =ᵈ (do
        let ρ ← ($ᵗ SaltK k : ProbComp (SaltK k))
        let b ← coin
        if b then D >>= G ρ else acceptedDraw (k := k) D enc msg) := by
      refine (OracleComp.EvalDistEq.bind_const coin (acceptedDraw (k := k) D enc msg)).symm.trans
        ?_
      have h1 : (coin >>= fun _ => acceptedDraw (k := k) D enc msg) =
          (coin >>= fun b => if b then acceptedDraw (k := k) D enc msg
            else acceptedDraw (k := k) D enc msg) := by
        refine bind_congr fun b => ?_; cases b <;> rfl
      rw [h1]
      refine (EvalDistEq.bind_right coin fun b => ?_).trans
        (OracleComp.EvalDistEq.bind_bind_swap coin ($ᵗ SaltK k : ProbComp (SaltK k)) _)
      cases b
      · exact (OracleComp.EvalDistEq.bind_const _ _).symm
      · exact EvalDistEq.of_evalDist_eq (by simp [acceptedDraw, G])
    rw [measureETVDist_congr_left_of_evalDistEq _ hleft,
      measureETVDist_congr_right_of_evalDistEq _ hright]
    refine (measureETVDist_bind_left_le_tsum _ _ _).trans ?_
    have hinner : ∀ ρ : SaltK k, measureETVDist
        (coin >>= fun b => if b then D >>= G ρ else coreOut attempt enc fail msg n)
        (coin >>= fun b => if b then D >>= G ρ else acceptedDraw (k := k) D enc msg) ≤
        Pr{let b ← coin}[b = false] ^ (n + 1) := by
      intro ρ
      refine (measureETVDist_bind_left_le_tsum _ _ _).trans ?_
      rw [tsum_bool]
      simp only [Bool.false_eq_true, ↓reduceIte, measureETVDist_self, mul_zero, add_zero]
      rw [pow_succ']
      exact mul_le_mul_right ih _
    calc ∑' ρ, Pr{let y ← ($ᵗ SaltK k : ProbComp (SaltK k))}[y = ρ] * _
        ≤ ∑' ρ, Pr{let y ← ($ᵗ SaltK k : ProbComp (SaltK k))}[y = ρ] *
            Pr{let b ← coin}[b = false] ^ (n + 1) :=
          tsum_le_tsum fun ρ => mul_le_mul_right (hinner ρ) _
      _ ≤ Pr{let b ← coin}[b = false] ^ (n + 1) := by
          rw [ENNReal.tsum_mul_right, tsum_prEvent_eq_one, one_mul]

/-- The retrying core, without its rejected digests, is its first draw followed by the attempts. -/
theorem retryCore_map_eq (init : ProbComp A) (attempt : A → R → Option (ProbComp X))
    (enc : X → SaltK k → S) (fail : S) (K : ℕ) (msg : ByteArray) :
    (fun z => (z.1, z.2.2)) <$> retryCore init attempt enc fail K msg =
      init >>= fun a => coreOut (attempt a) enc fail msg K := by
  simp [retryCore, coreOut, map_bind]

/-- **The retrying core against accepted draws**: if, for each first draw `a`, one attempt
accepts when `coin a` comes up true and then draws `D a`, the retrying core is within
`E_a[Pr[coin a = false]^K]` of drawing `a` and then an accepted attempt directly. This is the
per-key `δ` of `cmaExperiment_retrySign_le`. -/
theorem measureETVDist_retryCore_le (init : ProbComp A) (attempt : A → R → Option (ProbComp X))
    (enc : X → SaltK k → S) (fail : S) (K : ℕ) (msg : ByteArray) (coin : A → ProbComp Bool)
    (D : A → ProbComp (X × R))
    (hstep : ∀ a, attemptStep (attempt a) =ᵈ
      (do let b ← coin a; if b then some <$> D a else pure none)) :
    letI : MeasurableSpace (S × Option (ByteArray × R)) := ⊤
    measureETVDist ((fun z => (z.1, z.2.2)) <$> retryCore init attempt enc fail K msg)
        (init >>= fun a => acceptedDraw (k := k) (D a) enc msg) ≤
      ∑' a, Pr{let y ← init}[y = a] * Pr{let b ← coin a}[b = false] ^ K := by
  let _ : MeasurableSpace (S × Option (ByteArray × R)) := ⊤
  rw [retryCore_map_eq]
  refine (measureETVDist_bind_left_le_tsum _ _ _).trans ?_
  exact tsum_le_tsum fun a =>
    mul_le_mul_right (measureETVDist_coreOut_le _ enc fail msg (coin a) (D a) (hstep a) K) _


/-! ## Uniform solutions of a map with fibres of one size -/

/-- **Affine maps have fibres of one size**: the inputs that an injective encoding of
`y ↦ c + φ y` sends to the value at `y` are as many as the kernel of `φ`. -/
theorem card_filter_affine_eq {G H Z : Type} [AddGroup G] [AddGroup H] [Fintype G]
    [DecidableEq H] [DecidableEq Z] (φ : G →+ H) (c : H) (h : H → Z)
    (hh : Function.Injective h) (y : G) :
    (Finset.univ.filter fun y' => h (c + φ y') = h (c + φ y)).card =
      (Finset.univ.filter fun z => φ z = 0).card := by
  -- Proof strategy: `z ↦ z + y` maps the kernel onto the fibre, with inverse `y' ↦ y' - y`.
  refine Finset.card_bij' (fun y' _ => y' - y) (fun z _ => z + y) ?_ ?_ ?_ ?_
  · intro y' hy'
    have := add_left_cancel (hh (Finset.mem_filter.1 hy').2)
    simp [map_sub, this]
  · intro z hz
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz ⊢
    rw [map_add, hz, zero_add]
  · intro y' _; simp
  · intro z _; simp

section Preimage

open UniformPreimage

variable {Y : Type} [Fintype R] [DecidableEq R] [Fintype Y] [SampleableType Y]

/-- **Resampling inside the image**: if every nonempty fibre of `f` has the same size, a uniform
`t` is, in distribution, a uniform `s` replaced by `f y` for a uniform `y` whenever `s` lies in the
image. -/
theorem uniformSample_evalDistEq_resample (f : Y → R) (F : ℕ)
    (hF : ∀ y, (Finset.univ.filter fun y' => f y' = f y).card = F) :
    ($ᵗ R : ProbComp R) =ᵈ (do
      let s ← ($ᵗ R : ProbComp R)
      let y ← ($ᵗ Y : ProbComp Y)
      pure (if s ∈ Finset.univ.image f then f y else s)) := by
  classical
  -- Proof strategy: compare the probability of each output `t`. Both are `1 / |R|`: on the right,
  -- the image contributes `|image| · F / |Y| = 1` when `t` is in it, and `s = t` otherwise.
  refine evalDistEq_of_forall_prEvent_eq_output fun t => ?_
  rw [prEvent_bind_eq_tsum, tsum_fintype]
  have hinner : ∀ s : R, Pr{let x ← (do
      let y ← ($ᵗ Y : ProbComp Y)
      pure (if s ∈ Finset.univ.image f then f y else s))}[x = t] =
      Pr{let y ← ($ᵗ Y : ProbComp Y)}[(if s ∈ Finset.univ.image f then f y else s) = t] := by
    intro s; simp
  simp only [hinner, SampleableType.prEvent_uniformSample]
  set im := Finset.univ.image f
  have hcnt : ∀ x, (Finset.univ.filter fun y => (if x ∈ im then f y else x) = t).card =
      if x ∈ im then (Finset.univ.filter fun y => f y = t).card
      else if x = t then Fintype.card Y else 0 := by
    intro x
    by_cases hx : x ∈ im
    · simp only [hx, ite_true]
    · by_cases hxt : x = t
      · subst hxt; simp [hx]
      · simp [hx, hxt]
  have hsum : ∑ x, (Finset.univ.filter fun y => (if x ∈ im then f y else x) = t).card =
      Fintype.card Y := by
    simp only [hcnt]
    rw [Finset.sum_ite, Finset.sum_const, smul_eq_mul]
    by_cases ht : t ∈ im
    · obtain ⟨y₀, -, rfl⟩ := Finset.mem_image.1 ht
      have hzero : ∑ x ∈ Finset.univ.filter (fun x => x ∉ im),
          (if x = f y₀ then Fintype.card Y else 0) = 0 :=
        Finset.sum_eq_zero fun x hx => by
          rw [ite_eq_right_iff.2]; rintro rfl; exact absurd ht (Finset.mem_filter.1 hx).2
      have hY : Fintype.card Y = im.card * F := by
        rw [← Finset.card_univ, Finset.card_eq_sum_card_image f Finset.univ,
          Finset.sum_congr rfl (g := fun _ => F) fun a ha => by
            obtain ⟨y, -, rfl⟩ := Finset.mem_image.1 ha; exact hF y,
          Finset.sum_const, smul_eq_mul]
      rw [hzero, add_zero, hF, hY]
      rw [Finset.filter_mem_eq_inter, Finset.univ_inter]
    · have hempty : (Finset.univ.filter fun y => f y = t).card = 0 := by
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro y _ hy; exact ht (hy ▸ Finset.mem_image_of_mem f (Finset.mem_univ y))
      rw [hempty, mul_zero, zero_add, Finset.sum_ite_eq']
      simp [ht]
  have hn : (Fintype.card Y : ℝ≥0∞) ≠ 0 := by simp
  simp only [Finset.filter_eq', Finset.mem_univ, ite_true, Finset.card_singleton, Nat.cast_one]
  rw [← Finset.mul_sum]
  simp_rw [div_eq_mul_inv (b := (Fintype.card Y : ℝ≥0∞))]
  rw [← Finset.sum_mul, ← Nat.cast_sum, hsum, ENNReal.mul_inv_cancel hn (by simp), mul_one]

/-- **An attempt that solves `f y = t`**: if the digest `t` has a solution, it accepts and returns
`g` of a uniform one. -/
def preimageAttempt (f : Y → R) (g : Y → X) (t : R) : Option (ProbComp X) :=
  if h : t ∈ Finset.univ.image f then
    some (g <$> sampleUniformPreimage f t (by
      obtain ⟨y, -, hy⟩ := Finset.mem_image.1 h; exact ⟨⟨y, hy⟩⟩))
  else none

/-- **Uniform solutions are uniform inputs**: if every nonempty fibre of `f` has the same size,
an attempt that solves `f y = t` for a fresh digest accepts when the digest lies in the image and
then returns `g y` and `f y` for a uniform `y`. This is the hypothesis of
`measureETVDist_coreOut_le`. -/
theorem attemptStep_preimageAttempt (f : Y → R) (g : Y → X) (F : ℕ)
    (hF : ∀ y, (Finset.univ.filter fun y' => f y' = f y).card = F) :
    attemptStep (preimageAttempt f g) =ᵈ (do
      let b ← (fun t => decide (t ∈ Finset.univ.image f)) <$> ($ᵗ R : ProbComp R)
      if b then some <$> ((fun y => (g y, f y)) <$> ($ᵗ Y : ProbComp Y)) else pure none) := by
  -- Proof strategy: resample the digest inside the image as `f y` for a uniform `y`
  -- (`uniformSample_evalDistEq_resample`); a uniform solution of `f y' = f y` is then a uniform
  -- input (`bind_uniform_fiber_observe`), and outside the image the attempt rejects.
  unfold attemptStep
  refine (EvalDistEq.bind_left (uniformSample_evalDistEq_resample f F hF) _).trans ?_
  rw [bind_map_left]
  simp only [bind_assoc, pure_bind]
  refine EvalDistEq.bind_right _ fun s => ?_
  by_cases hs : s ∈ Finset.univ.image f
  · simp only [hs, ↓reduceIte, decide_true]
    have hmem : ∀ y, f y ∈ Finset.univ.image f := fun y =>
      Finset.mem_image_of_mem f (Finset.mem_univ y)
    simp only [preimageAttempt, hmem, ↓reduceDIte]
    let _ : MeasurableSpace (Option (X × R)) := ⊤
    refine EvalDistEq.of_evalDist_eq ?_
    have := bind_uniform_fiber_observe (C := Option (X × R)) f
      (fun a y' => pure (some (g y', a)))
    convert this using 2
    · refine bind_congr fun y => ?_
      rw [Functor.map_map, map_eq_bind_pure_comp]; rfl
    · rw [Functor.map_map, map_eq_bind_pure_comp]; rfl
  · simp only [hs, ↓reduceIte, decide_false, preimageAttempt, ↓reduceDIte]
    exact OracleComp.EvalDistEq.bind_const _ _

/-- **Retrying an attempt that solves `f a y = t`**: if, for each first draw `a`, the nonempty
fibres of `f a` have one size, the retrying core is within `E_a[(1 - |image of f a| / |R|)^K]`,
written with the digests outside the image, of drawing `a`, a uniform salt and a uniform `y`. -/
theorem measureETVDist_retryCore_preimage_le (init : ProbComp A) (f : A → Y → R)
    (g : A → Y → X) (F : A → ℕ)
    (hF : ∀ a y, (Finset.univ.filter fun y' => f a y' = f a y).card = F a)
    (enc : X → SaltK k → S) (fail : S) (K : ℕ) (msg : ByteArray) :
    letI : MeasurableSpace (S × Option (ByteArray × R)) := ⊤
    measureETVDist
        ((fun z => (z.1, z.2.2)) <$>
          retryCore init (fun a => preimageAttempt (f a) (g a)) enc fail K msg)
        (init >>= fun a => acceptedDraw (k := k)
          ((fun y => (g a y, f a y)) <$> ($ᵗ Y : ProbComp Y)) enc msg) ≤
      ∑' a, Pr{let y ← init}[y = a] *
        ((Finset.univ.filter fun t => t ∉ Finset.univ.image (f a)).card /
          (Fintype.card R : ℝ≥0∞)) ^ K := by
  refine (measureETVDist_retryCore_le init _ enc fail K msg
    (fun a => (fun t => decide (t ∈ Finset.univ.image (f a))) <$> ($ᵗ R : ProbComp R)) _
    fun a => attemptStep_preimageAttempt (f a) (g a) (F a) (hF a)).trans_eq ?_
  refine tsum_congr fun a => ?_
  congr 2
  rw [prEvent_map]
  simp

end Preimage

end

end Assay.RandomOracle
