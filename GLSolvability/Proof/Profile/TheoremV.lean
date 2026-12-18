/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GLSolvability.Proof.Profile.Positivity
public import GLSolvability.Statements.Vortex

/-!
# Theorem V and Corollary V′

Node V14 of `BLUEPRINT.md` (Corollary V′): for a profile `w`, the vortex `W = vortex w`
satisfies `|W(x)| = w(|x|) > 0` for `x ≠ 0`. Node V13 (Theorem V) will be added here later.

## Main results

* `GLSolvability.norm_vortex`: `‖vortex w x‖ = |w ‖x‖|` for `x ≠ 0`, for any `w`.
* `GLSolvability.IsVortexProfile.norm_vortex_eq`: `‖vortex w x‖ = w ‖x‖` for a profile.
* `GLSolvability.IsVortexProfile.vortex_ne_zero`: `vortex w x ≠ 0` for `x ≠ 0`.
-/

@[expose] public section

open Set

namespace GLSolvability

/-- Away from the origin, the vortex has modulus `|w(|x|)|`: `W(x) = w(|x|) (x₁ + i x₂) / |x|`
and `|x₁ + i x₂| = |x|`. -/
theorem norm_vortex (w : ℝ → ℝ) {x : EuclideanSpace ℝ (Fin 2)} (hx : x ≠ 0) :
    ‖vortex w x‖ = |w ‖x‖| := by
  have hnorm : ‖(x 0 : ℂ) + (x 1 : ℂ) * Complex.I‖ = ‖x‖ := by
    rw [Complex.norm_add_mul_I, EuclideanSpace.norm_eq, Fin.sum_univ_two]
    simp only [Real.norm_eq_abs, sq_abs]
  rw [vortex, ite_eq_right hx, norm_div, norm_mul, hnorm]
  simp only [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg x)]
  exact mul_div_cancel_right₀ _ (norm_ne_zero_iff.mpr hx)

namespace IsVortexProfile

variable {w : ℝ → ℝ}

/-- **Blueprint V14.** For a profile, `|W(x)| = w(|x|)` away from the origin. -/
theorem norm_vortex_eq (hw : IsVortexProfile w) {x : EuclideanSpace ℝ (Fin 2)} (hx : x ≠ 0) :
    ‖vortex w x‖ = w ‖x‖ := by
  rw [norm_vortex w hx, abs_of_pos (hw.pos (norm_pos_iff.mpr hx))]

/-- **Blueprint V14.** For a profile, the vortex vanishes only at the origin. -/
theorem vortex_ne_zero (hw : IsVortexProfile w) {x : EuclideanSpace ℝ (Fin 2)} (hx : x ≠ 0) :
    vortex w x ≠ 0 := by
  apply norm_ne_zero_iff.mp
  rw [hw.norm_vortex_eq hx]
  exact (hw.pos (norm_pos_iff.mpr hx)).ne'

end IsVortexProfile

end GLSolvability
