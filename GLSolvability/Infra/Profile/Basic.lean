/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
import GLSolvability.Statements.IsVortexProfile

/-!
# Basic facts about vortex profiles

Elementary consequences of `GLSolvability.IsVortexProfile`, used throughout chapter V of
`BLUEPRINT.md`: smoothness and differentiability at every `r > 0`, the profile equation (1.3)
solved for `w''`, and continuity at `0` from the right.

## Main results

* `IsVortexProfile.contDiffAt`, `IsVortexProfile.hasDerivAt`, `IsVortexProfile.hasDerivAt_deriv`
* `IsVortexProfile.deriv_deriv_eq`: `w'' = w / r² - w' / r - (1 - w²) w` for `r > 0`.
-/

open Set Filter Topology

namespace GLSolvability

namespace IsVortexProfile

variable {w : ℝ → ℝ}

/-- A profile is `C²` near every `r > 0`. -/
theorem contDiffAt (hw : IsVortexProfile w) {r : ℝ} (hr : 0 < r) : ContDiffAt ℝ 2 w r := by
  exact hw.contDiffOn.contDiffAt (Ioi_mem_nhds hr)

/-- A profile is differentiable at every `r > 0`. -/
theorem differentiableAt (hw : IsVortexProfile w) {r : ℝ} (hr : 0 < r) :
    DifferentiableAt ℝ w r := by
  exact (hw.contDiffAt hr).differentiableAt (by norm_num)

/-- A profile is continuous at every `r > 0`. -/
theorem continuousAt (hw : IsVortexProfile w) {r : ℝ} (hr : 0 < r) : ContinuousAt w r := by
  exact (hw.contDiffAt hr).continuousAt

/-- At every `r > 0`, `w` has derivative `deriv w r`. -/
theorem hasDerivAt (hw : IsVortexProfile w) {r : ℝ} (hr : 0 < r) :
    HasDerivAt w (deriv w r) r := by
  exact (hw.differentiableAt hr).hasDerivAt

/-- The derivative of a profile is differentiable at every `r > 0`. -/
theorem differentiableAt_deriv (hw : IsVortexProfile w) {r : ℝ} (hr : 0 < r) :
    DifferentiableAt ℝ (deriv w) r := by
  have hd : ContDiffOn ℝ 1 (deriv w) (Ioi 0) :=
    hw.contDiffOn.deriv_of_isOpen isOpen_Ioi (by norm_num)
  exact (hd.contDiffAt (Ioi_mem_nhds hr)).differentiableAt (by norm_num)

/-- At every `r > 0`, `deriv w` has derivative `deriv (deriv w) r`. -/
theorem hasDerivAt_deriv (hw : IsVortexProfile w) {r : ℝ} (hr : 0 < r) :
    HasDerivAt (deriv w) (deriv (deriv w) r) r := by
  exact (hw.differentiableAt_deriv hr).hasDerivAt

/-- The derivative of a profile is continuous on `(0, ∞)`. -/
theorem continuousOn_deriv (hw : IsVortexProfile w) : ContinuousOn (deriv w) (Ioi 0) := by
  exact fun _ hr => (hw.differentiableAt_deriv hr).continuousAt.continuousWithinAt

/-- The second derivative of a profile is continuous on `(0, ∞)`. -/
theorem continuousOn_deriv_deriv (hw : IsVortexProfile w) :
    ContinuousOn (deriv (deriv w)) (Ioi 0) := by
  have hd : ContDiffOn ℝ 1 (deriv w) (Ioi 0) :=
    hw.contDiffOn.deriv_of_isOpen isOpen_Ioi (by norm_num)
  exact hd.continuousOn_deriv_of_isOpen isOpen_Ioi le_rfl

/-- The profile equation (1.3) of the paper, solved for the second derivative. -/
theorem deriv_deriv_eq (hw : IsVortexProfile w) {r : ℝ} (hr : 0 < r) :
    deriv (deriv w) r = w r / r ^ 2 - deriv w r / r - (1 - w r ^ 2) * w r := by
  have he := hw.ode r hr
  simp only [div_eq_mul_inv] at he ⊢
  linear_combination he

/-- A profile is continuous at `0` from the right, with value `0`. -/
theorem tendsto_nhdsWithin_zero (hw : IsVortexProfile w) : Tendsto w (𝓝[≥] 0) (𝓝 0) := by
  have h := hw.continuousOn 0 (by simp)
  rw [ContinuousWithinAt, hw.apply_zero] at h
  exact h

/-- The derivative of `m = w √r` (the Liouville substitution of the mode systems). -/
theorem hasDerivAt_mul_sqrt (hw : IsVortexProfile w) {r : ℝ} (hr : 0 < r) :
    HasDerivAt (fun s ↦ w s * √s) (deriv w r * √r + w r / (2 * √r)) r := by
  refine ((hw.hasDerivAt hr).mul (Real.hasDerivAt_sqrt hr.ne')).congr_deriv ?_
  ring

/-- `m'' = (3/(4r²) − (1 − w²)) m` for `m = w √r`: the profile equation (1.3). -/
theorem hasDerivAt_deriv_mul_sqrt (hw : IsVortexProfile w) {r : ℝ} (hr : 0 < r) :
    HasDerivAt (fun s ↦ deriv w s * √s + w s / (2 * √s))
      ((3 / (4 * r ^ 2) - (1 - w r ^ 2)) * (w r * √r)) r := by
  have ht : 0 < √r := Real.sqrt_pos.2 hr
  have h := ((hw.hasDerivAt_deriv hr).mul (Real.hasDerivAt_sqrt hr.ne')).add
    ((hw.hasDerivAt hr).div ((Real.hasDerivAt_sqrt hr.ne').const_mul 2) (by positivity))
  refine h.congr_deriv ?_
  rw [hw.deriv_deriv_eq hr]
  have hsq : √r ^ 2 = r := Real.sq_sqrt hr.le
  generalize √r = t at ht hsq ⊢
  subst hsq
  field_simp
  ring

end IsVortexProfile

end GLSolvability
