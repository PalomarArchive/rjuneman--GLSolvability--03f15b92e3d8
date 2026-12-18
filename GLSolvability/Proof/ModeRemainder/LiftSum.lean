/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GLSolvability.Proof.Fourier.Lift
public import GLSolvability.Proof.Elliptic.AnnulusDirichlet
public import GLSolvability.Preliminaries.Analysis.InnerProductSpace.PolarRepresentation

/-!
# Finite sums of mode lifts

Node D2 of `BLUEPRINT.md` (Section 7(e) of the note).

`liftSum U m N = ∑_{k=m}^N (modeLift k 1 (U k 1) + modeLift k 2 (U k 2))` is a finite angular sum
with modes `m ≤ |j| ≤ N` (explicit coefficients `liftCoeff`), and a function that is a finite
angular sum with modes `≥ m` is the `liftSum` of its own mode coefficients (reconstruction).

## Main definitions

* `posAmp`
* `negAmp`
* `liftSum`
* `liftCoeff`

## Main results

* `modeProfile_eq_exp`
* `liftSum_polar`
* `isFiniteAngularSum_liftSum`
* `hasModesAtLeast_liftSum`
* `norm_liftSum_le`
* `liftSum_eq_zero`
* `eq_liftSum_modeCoeff`
-/

@[expose] public section

open Real Set
open EuclideanSpace (polar)

noncomputable section

namespace GLSolvability.ModeSum

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

/-- The amplitude of `e^{ikθ}` in `modeProfile k l v`. -/
def posAmp : ModeType → ℝ² → ℂ
  | .one, v => ((v 0 + v 1) / 2 : ℝ)
  | .two, v => ((v 1 - v 0) / 2 : ℝ) * Complex.I

/-- The amplitude of `e^{−ikθ}` in `modeProfile k l v`. -/
def negAmp : ModeType → ℝ² → ℂ
  | .one, v => ((v 0 - v 1) / 2 : ℝ)
  | .two, v => ((v 0 + v 1) / 2 : ℝ) * Complex.I

/-- The positive-frequency amplitude is continuous. -/
theorem continuous_posAmp (l : ModeType) : Continuous (posAmp l) := by
  cases l
  · exact Complex.continuous_ofReal.comp (by fun_prop)
  · exact (Complex.continuous_ofReal.comp (by fun_prop)).mul continuous_const

/-- The negative-frequency amplitude is continuous. -/
theorem continuous_negAmp (l : ModeType) : Continuous (negAmp l) := by
  cases l
  · exact Complex.continuous_ofReal.comp (by fun_prop)
  · exact (Complex.continuous_ofReal.comp (by fun_prop)).mul continuous_const

private theorem exp_nat (k : ℕ) (θ : ℝ) :
    Complex.exp (((k : ℤ) : ℂ) * θ * Complex.I) =
      (cos (k * θ) : ℂ) + (sin (k * θ) : ℂ) * Complex.I := by
  rw [show ((k : ℤ) : ℂ) * (θ : ℂ) = ((k * θ : ℝ) : ℂ) by push_cast; ring,
    Complex.exp_mul_I, Complex.ofReal_cos, Complex.ofReal_sin]

private theorem exp_neg_nat (k : ℕ) (θ : ℝ) :
    Complex.exp (((-(k : ℤ) : ℤ) : ℂ) * θ * Complex.I) =
      (cos (k * θ) : ℂ) - (sin (k * θ) : ℂ) * Complex.I := by
  rw [show ((-(k : ℤ) : ℤ) : ℂ) * (θ : ℂ) = ((-(k * θ) : ℝ) : ℂ) by push_cast; ring,
    Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, cos_neg, sin_neg,
    Complex.ofReal_neg, neg_mul, sub_eq_add_neg]

/-- A mode profile in exponentials (a public form of a private lemma of
`Proof/Fourier/Modes.lean`). -/
theorem modeProfile_eq_exp (k : ℕ) (l : ModeType) (v : ℝ²) (θ : ℝ) :
    modeProfile k l v θ = posAmp l v * Complex.exp (((k : ℤ) : ℂ) * θ * Complex.I) +
      negAmp l v * Complex.exp (((-(k : ℤ) : ℤ) : ℂ) * θ * Complex.I) := by
  rw [exp_nat, exp_neg_nat]
  cases l <;> apply Complex.ext <;>
    simp [posAmp, negAmp, modeProfile, Complex.mul_re, Complex.mul_im] <;> ring

/-- The sum of the lifts of `U k l` over `m ≤ k ≤ N` and both types. -/
def liftSum (U : ℕ → ModeType → ℝ → ℝ²) (m N : ℕ) (x : ℝ²) : ℂ :=
  ∑ k ∈ Finset.Icc m N, (modeLift k .one (U k .one) x + modeLift k .two (U k .two) x)

/-- The coefficient of `e^{ijθ}` in `liftSum U m N` at radius `r`. -/
def liftCoeff (U : ℕ → ModeType → ℝ → ℝ²) (m N : ℕ) (j : ℤ) (r : ℝ) : ℂ :=
  ∑ k ∈ Finset.Icc m N,
    ((if j = (k : ℤ) then posAmp .one (U k .one r) + posAmp .two (U k .two r) else 0) +
      (if j = -(k : ℤ) then negAmp .one (U k .one r) + negAmp .two (U k .two r) else 0))

variable {U : ℕ → ModeType → ℝ → ℝ²} {m N : ℕ}

/-- `liftSum` in polar coordinates, as a finite angular sum. -/
theorem liftSum_polar (hm : 1 ≤ m) {r : ℝ} (hr : 0 < r) (θ : ℝ) :
    liftSum U m N (polar r θ) =
      ∑ j ∈ Finset.Icc (-(N : ℤ)) N, liftCoeff U m N j r * Complex.exp (j * θ * Complex.I) := by
  simp only [liftCoeff, Finset.sum_mul]
  rw [Finset.sum_comm]
  unfold liftSum
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hk' := Finset.mem_Icc.mp hk
  have hkm : (k : ℤ) ≠ -(k : ℤ) := by omega
  simp only [add_mul, ite_mul, zero_mul, Finset.sum_add_distrib, Finset.sum_ite_eq',
    Finset.mem_Icc]
  rw [ite_eq_left ⟨by omega, by omega⟩, ite_eq_left ⟨by omega, by omega⟩, modeLift_polar k _ _ hr,
    modeLift_polar k _ _ hr, modeProfile_eq_exp, modeProfile_eq_exp]
  ring

/-- The coefficients of `liftSum` are continuous where the `U k l` are. -/
theorem continuousOn_liftCoeff {s : Set ℝ}
    (hU : ∀ k ∈ Finset.Icc m N, ∀ l, ContinuousOn (U k l) s) (j : ℤ) :
    ContinuousOn (liftCoeff U m N j) s := by
  unfold liftCoeff
  refine continuousOn_finsetSum _ fun k hk ↦ ?_
  have hp := ((continuous_posAmp .one).comp_continuousOn (hU k hk .one)).add
    ((continuous_posAmp .two).comp_continuousOn (hU k hk .two))
  have hn := ((continuous_negAmp .one).comp_continuousOn (hU k hk .one)).add
    ((continuous_negAmp .two).comp_continuousOn (hU k hk .two))
  refine ContinuousOn.add ?_ ?_
  · by_cases h : j = (k : ℤ)
    · simp only [h, ite_true]; exact hp
    · simp only [h, ite_false]; exact continuousOn_const
  · by_cases h : j = -(k : ℤ)
    · simp only [h, ite_true]; exact hn
    · simp only [h, ite_false]; exact continuousOn_const

/-- The coefficients of `liftSum` vanish below `m`. -/
theorem liftCoeff_eq_zero {j : ℤ} (hj : |j| < m) (r : ℝ) : liftCoeff U m N j r = 0 := by
  obtain ⟨h1, h2⟩ := abs_lt.mp hj
  refine Finset.sum_eq_zero fun k hk ↦ ?_
  have hk' := Finset.mem_Icc.mp hk
  rw [ite_eq_right (by omega), ite_eq_right (by omega), add_zero]

/-- The coefficients of `liftSum` at `±k` for `m ≤ k ≤ N`. -/
theorem liftCoeff_natCast (hm : 1 ≤ m) {k : ℕ} (hk : k ∈ Finset.Icc m N) (r : ℝ) :
    liftCoeff U m N k r = posAmp .one (U k .one r) + posAmp .two (U k .two r) ∧
      liftCoeff U m N (-(k : ℤ)) r = negAmp .one (U k .one r) + negAmp .two (U k .two r) := by
  have hk' := Finset.mem_Icc.mp hk
  constructor
  · rw [liftCoeff, Finset.sum_eq_single_of_mem k hk fun i hi hik ↦ ?_]
    · rw [ite_eq_left rfl, ite_eq_right (by omega), add_zero]
    · have hi' := Finset.mem_Icc.mp hi
      rw [ite_eq_right (by omega), ite_eq_right (by omega), add_zero]
  · rw [liftCoeff, Finset.sum_eq_single_of_mem k hk fun i hi hik ↦ ?_]
    · rw [ite_eq_right (by omega), ite_eq_left rfl, zero_add]
    · have hi' := Finset.mem_Icc.mp hi
      rw [ite_eq_right (by omega), ite_eq_right (by omega), add_zero]

/-- **`liftSum` is a finite angular sum.** -/
theorem isFiniteAngularSum_liftSum (hm : 1 ≤ m) {s : Set ℝ} (hs : s ⊆ Ioi 0)
    (hU : ∀ k ∈ Finset.Icc m N, ∀ l, ContinuousOn (U k l) s) :
    IsFiniteAngularSum (liftSum U m N) N s :=
  ⟨liftCoeff U m N, continuousOn_liftCoeff hU, fun _r hr θ ↦ liftSum_polar hm (hs hr) θ⟩

/-- **`liftSum` has modes `≥ m`.** -/
theorem hasModesAtLeast_liftSum (hm : 1 ≤ m) {s : Set ℝ} (hs : s ⊆ Ioi 0) :
    HasModesAtLeast (liftSum U m N) m s := fun r hr j hj ↦ by
  rw [angularMode_eq_of_finiteSum (fun θ ↦ liftSum_polar hm (hs hr) θ) j]
  split_ifs
  · exact liftCoeff_eq_zero hj r
  · rfl

/-- `|liftSum U m N x| ≤ ∑_k (|U k 1 (|x|)| + |U k 2 (|x|)|)`. -/
theorem norm_liftSum_le (x : ℝ²) :
    ‖liftSum U m N x‖ ≤ ∑ k ∈ Finset.Icc m N, (‖U k .one ‖x‖‖ + ‖U k .two ‖x‖‖) :=
  (norm_sum_le _ _).trans (Finset.sum_le_sum fun _k _ ↦ (norm_add_le _ _).trans
    (add_le_add (norm_modeLift_le _ _ _ _) (norm_modeLift_le _ _ _ _)))

/-- `liftSum` vanishes on the circle `|x| = R` where all the `U k l` vanish. -/
theorem liftSum_eq_zero {R : ℝ} (hU : ∀ k ∈ Finset.Icc m N, ∀ l, U k l R = 0) {x : ℝ²}
    (hx : ‖x‖ = R) : liftSum U m N x = 0 := by
  refine Finset.sum_eq_zero fun k hk ↦ ?_
  simp [modeLift, hx, hU k hk]

/-- The modes of a function continuous on the circle of radius `r` in terms of its real
coefficients. -/
theorem amp_modeCoeff {q : ℝ² → ℂ} {r : ℝ} (hr : 0 < r)
    (hq : ContinuousOn q (Metric.sphere 0 r)) {k : ℕ} (hk : 1 ≤ k) :
    posAmp .one (modeCoeff q k .one r) + posAmp .two (modeCoeff q k .two r) =
        angularMode q k r ∧
      negAmp .one (modeCoeff q k .one r) + negAmp .two (modeCoeff q k .two r) =
        angularMode q (-(k : ℤ)) r := by
  obtain ⟨h1, h2⟩ := modeCoeff_eq_angularMode hr hq hk
  rw [h1, h2]
  constructor <;> apply Complex.ext <;>
    simp [posAmp, negAmp, Complex.mul_re, Complex.mul_im] <;> ring

/-- **Reconstruction.** A function continuous off the origin that is a finite angular sum with
modes `m ≤ |j| ≤ N` on the radii `s ⊆ (0, ∞)` is the sum of the lifts of its mode coefficients
there. -/
theorem eq_liftSum_modeCoeff {q : ℝ² → ℂ} (hm : 1 ≤ m) {s : Set ℝ} (hs : s ⊆ Ioi 0)
    (hq : ∀ x : ℝ², x ≠ 0 → ContinuousAt q x) (hf : IsFiniteAngularSum q N s)
    (hmod : HasModesAtLeast q m s) {x : ℝ²} (hx : ‖x‖ ∈ s) :
    q x = liftSum (fun k l ↦ modeCoeff q k l) m N x := by
  obtain ⟨θ, hθ⟩ := EuclideanSpace.exists_polar x
  set r := ‖x‖ with hrdef
  have hr : 0 < r := hs hx
  obtain ⟨c, -, hc⟩ := hf
  have hsph : ContinuousOn q (Metric.sphere 0 r) := fun y hy ↦
    (hq y (by
      rintro rfl
      simp only [mem_sphere_iff_norm, sub_zero, norm_zero] at hy
      exact hr.ne' hy.symm)).continuousWithinAt
  rw [← hθ, hc r hx θ, liftSum_polar hm hr θ]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hjN : |j| ≤ N := abs_le.mpr (Finset.mem_Icc.mp hj)
  have hcj : c j r = angularMode q j r := by
    rw [angularMode_eq_of_finiteSum (hc r hx) j, ite_eq_left hjN]
  congr 1
  rw [hcj]
  by_cases hjm : |j| < m
  · rw [hmod r hx j hjm, liftCoeff_eq_zero hjm]
  · have hab : (j.natAbs : ℤ) = |j| := Int.natCast_natAbs j
    have hk : j.natAbs ∈ Finset.Icc m N := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    obtain ⟨e1, e2⟩ := liftCoeff_natCast (U := fun k l ↦ modeCoeff q k l) hm hk r
    obtain ⟨a1, a2⟩ := amp_modeCoeff hr hsph (k := j.natAbs) (by omega)
    rcases Int.natAbs_eq j with h | h
    · rw [h, e1, a1]
    · rw [h, e2, a2]

end GLSolvability.ModeSum
