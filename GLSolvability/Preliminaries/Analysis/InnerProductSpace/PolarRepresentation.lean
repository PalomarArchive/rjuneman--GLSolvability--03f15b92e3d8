/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GLSolvability.Preliminaries.Analysis.InnerProductSpace.LaplacianPolar
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg

/-!
# Every point of the plane in polar coordinates

Every `x : EuclideanSpace ℝ (Fin 2)` is `polar ‖x‖ θ` for some angle `θ` (the argument of
`x₀ + i x₁`). Several files of the library used private copies of this fact.

## Main results

* `EuclideanSpace.exists_polar`, `EuclideanSpace.exists_polar_of_ne_zero`
-/

@[expose] public section

namespace EuclideanSpace

/-- Every point of the plane is `polar ‖x‖ θ` for some angle `θ`. -/
theorem exists_polar (x : EuclideanSpace ℝ (Fin 2)) : ∃ θ : ℝ, polar ‖x‖ θ = x := by
  let z : ℂ := (x 0 : ℂ) + (x 1 : ℂ) * Complex.I
  have hz : ‖z‖ = ‖x‖ := by
    rw [Complex.norm_add_mul_I, EuclideanSpace.norm_eq, Fin.sum_univ_two]
    simp only [Real.norm_eq_abs, sq_abs]
  refine ⟨Complex.arg z, ?_⟩
  ext i
  fin_cases i
  · change ‖x‖ * Real.cos (Complex.arg z) = x 0
    rw [← hz, Complex.norm_mul_cos_arg]
    simp [z]
  · change ‖x‖ * Real.sin (Complex.arg z) = x 1
    rw [← hz, Complex.norm_mul_sin_arg]
    simp [z]

/-- Every nonzero point of the plane is `polar r θ` with `r > 0`. -/
theorem exists_polar_of_ne_zero {x : EuclideanSpace ℝ (Fin 2)} (hx : x ≠ 0) :
    ∃ r θ : ℝ, 0 < r ∧ polar r θ = x :=
  let ⟨θ, hθ⟩ := exists_polar x
  ⟨‖x‖, θ, norm_pos_iff.mpr hx, hθ⟩

end EuclideanSpace
