/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GLSolvability.Preliminaries.Analysis.InnerProductSpace.LaplacianPolar
public import Mathlib.Analysis.Complex.Isometry

/-!
# Rotations and the reflection of the Euclidean plane

Used by node G1 of `BLUEPRINT.md`. The rotation `R_t` by the angle `t` and the reflection
`S(x₁, x₂) = (x₁, -x₂)` of `EuclideanSpace ℝ (Fin 2)`, as linear isometry equivalences,
transported from `rotation` and `Complex.conjLIE` on `ℂ` through
`Complex.orthonormalBasisOneI.repr : ℂ ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2)`.

## Main definitions

* `EuclideanSpace.planeRotation t`, `EuclideanSpace.planeReflection`

## Main results

* `EuclideanSpace.planeRotation_apply`, `EuclideanSpace.planeReflection_apply`
* `EuclideanSpace.planeRotation_polar`: `R_t (r e^{iθ}) = r e^{i(θ + t)}`
* `EuclideanSpace.planeRotation_add`, `EuclideanSpace.planeRotation_symm`
* `EuclideanSpace.continuous_planeRotation_apply`
-/

@[expose] public section

open Real

noncomputable section

namespace EuclideanSpace

/-- The rotation `R_t` of the plane by the angle `t`. -/
def planeRotation (t : ℝ) : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2) :=
  (Complex.orthonormalBasisOneI.repr.symm.trans (rotation (Circle.exp t))).trans
    Complex.orthonormalBasisOneI.repr

/-- The reflection `S(x₁, x₂) = (x₁, -x₂)` of the plane. -/
def planeReflection : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2) :=
  (Complex.orthonormalBasisOneI.repr.symm.trans Complex.conjLIE).trans
    Complex.orthonormalBasisOneI.repr

/-- `R_t (x₁, x₂) = (x₁ cos t - x₂ sin t, x₁ sin t + x₂ cos t)`. -/
theorem planeRotation_apply (t : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    planeRotation t x = !₂[cos t * x 0 - sin t * x 1, sin t * x 0 + cos t * x 1] := by
  rw [planeRotation, LinearIsometryEquiv.trans_apply, LinearIsometryEquiv.trans_apply,
    rotation_apply, Circle.coe_exp, Complex.exp_mul_I, Complex.orthonormalBasisOneI_repr_symm_apply]
  ext i
  rw [Complex.orthonormalBasisOneI_repr_apply]
  fin_cases i <;>
    simp [Complex.cos_ofReal_re, Complex.sin_ofReal_re, Complex.mul_re, Complex.mul_im]
  exact add_comm _ _

/-- `S (x₁, x₂) = (x₁, -x₂)`. -/
theorem planeReflection_apply (x : EuclideanSpace ℝ (Fin 2)) :
    planeReflection x = !₂[x 0, -x 1] := by
  rw [planeReflection, LinearIsometryEquiv.trans_apply, LinearIsometryEquiv.trans_apply,
    Complex.conjLIE_apply, Complex.orthonormalBasisOneI_repr_symm_apply]
  ext i
  rw [Complex.orthonormalBasisOneI_repr_apply]
  fin_cases i <;> simp [Complex.mul_re, Complex.mul_im]

/-- The rotation `R_t` adds `t` to the polar angle. -/
theorem planeRotation_polar (t r θ : ℝ) : planeRotation t (polar r θ) = polar r (θ + t) := by
  rw [planeRotation_apply]
  unfold polar
  ext i
  fin_cases i <;> simp [cos_add, sin_add] <;> ring

/-- `R_{s + t} x = R_s (R_t x)`. -/
theorem planeRotation_add (s t : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    planeRotation (s + t) x = planeRotation s (planeRotation t x) := by
  simp only [planeRotation, LinearIsometryEquiv.trans_apply, rotation_apply,
    LinearIsometryEquiv.symm_apply_apply, Circle.exp_add, Circle.coe_mul, mul_assoc]

/-- `R_t⁻¹ = R_{-t}`. -/
theorem planeRotation_symm (t : ℝ) : (planeRotation t).symm = planeRotation (-t) := by
  apply LinearIsometryEquiv.ext
  intro x
  apply (planeRotation t).injective
  rw [LinearIsometryEquiv.apply_symm_apply, ← planeRotation_add, add_neg_cancel]
  simp [planeRotation]

/-- The orbit `t ↦ R_t x` is continuous. -/
theorem continuous_planeRotation_apply (x : EuclideanSpace ℝ (Fin 2)) :
    Continuous fun t ↦ planeRotation t x := by
  simp only [planeRotation, LinearIsometryEquiv.trans_apply, rotation_apply, Circle.coe_exp]
  fun_prop

/-- Rotating by `−t` shifts the angle by `−t`. -/
theorem planeRotation_neg_polar (t r θ : ℝ) :
    planeRotation (-t) (polar r θ) = polar r (θ - t) := by
  rw [planeRotation_polar, sub_eq_add_neg]

end EuclideanSpace

end
