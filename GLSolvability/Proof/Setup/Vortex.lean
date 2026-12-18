/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GLSolvability.Preliminaries.Analysis.InnerProductSpace.PlaneRotation
public import GLSolvability.Statements.Vortex

/-!
# Polar form and symmetries of the vortex

Node G1 of `BLUEPRINT.md`: for any real `w`, the vortex `W = vortex w` satisfies
`W(r e^{iθ}) = w(r) e^{iθ}` for `r > 0`, `W(R_t x) = e^{it} W(x)` and `W(S x) = conj W(x)`, where
`R_t` is the rotation by `t` and `S(x₁, x₂) = (x₁, -x₂)`. The remaining part of G1, `W ≠ 0` off
the origin for a profile `w`, is `GLSolvability.IsVortexProfile.vortex_ne_zero`
(`GLSolvability/Proof/Profile/TheoremV.lean`).

## Main results

* `GLSolvability.vortex_polar`
* `GLSolvability.vortex_planeRotation`
* `GLSolvability.vortex_planeReflection`
-/

@[expose] public section

open scoped ComplexConjugate

namespace GLSolvability

/-- **Polar form of the vortex** (blueprint G1): `W(r e^{iθ}) = w(r) e^{iθ}` for `r > 0`. -/
theorem vortex_polar (w : ℝ → ℝ) {r : ℝ} (hr : 0 < r) (θ : ℝ) :
    vortex w (EuclideanSpace.polar r θ) = w r * Complex.exp (θ * Complex.I) := by
  have hn : ‖EuclideanSpace.polar r θ‖ = r :=
    (EuclideanSpace.norm_polar r θ).trans (abs_of_pos hr)
  have hx : EuclideanSpace.polar r θ ≠ 0 := norm_ne_zero_iff.mp (hn.trans_ne hr.ne')
  rw [vortex, ite_eq_right hx, hn, Complex.exp_mul_I]
  simp only [EuclideanSpace.polar, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one, Complex.ofReal_mul, Complex.ofReal_cos, Complex.ofReal_sin]
  apply (div_eq_iff (Complex.ofReal_ne_zero.mpr hr.ne')).2
  ring

/-- **Rotation covariance of the vortex** (blueprint G1): `W(R_t x) = e^{it} W(x)`. -/
theorem vortex_planeRotation (w : ℝ → ℝ) (t : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    vortex w (EuclideanSpace.planeRotation t x) = Complex.exp (t * Complex.I) * vortex w x := by
  by_cases hx : x = 0
  · subst x
    rw [map_zero, vortex, ite_eq_left rfl, mul_zero]
  have hRx : EuclideanSpace.planeRotation t x ≠ 0 :=
    fun h => hx ((EuclideanSpace.planeRotation t).map_eq_zero_iff.mp h)
  rw [vortex, ite_eq_right hRx, vortex, ite_eq_right hx, (EuclideanSpace.planeRotation t).norm_map,
    ← Complex.orthonormalBasisOneI_repr_symm_apply, EuclideanSpace.planeRotation]
  simp only [LinearIsometryEquiv.trans_apply, LinearIsometryEquiv.symm_apply_apply,
    rotation_apply, Circle.coe_exp, Complex.orthonormalBasisOneI_repr_symm_apply]
  ring

/-- **Reflection symmetry of the vortex** (blueprint G1): `W(S x) = conj W(x)`. -/
theorem vortex_planeReflection (w : ℝ → ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    vortex w (EuclideanSpace.planeReflection x) = conj (vortex w x) := by
  by_cases hx : x = 0
  · subst x
    rw [map_zero, vortex, ite_eq_left rfl, map_zero]
  have hSx : EuclideanSpace.planeReflection x ≠ 0 :=
    fun h => hx (EuclideanSpace.planeReflection.map_eq_zero_iff.mp h)
  rw [vortex, ite_eq_right hSx, vortex, ite_eq_right hx, EuclideanSpace.planeReflection.norm_map]
  simp only [← Complex.orthonormalBasisOneI_repr_symm_apply, EuclideanSpace.planeReflection,
    LinearIsometryEquiv.trans_apply, LinearIsometryEquiv.symm_apply_apply, Complex.conjLIE_apply,
    map_div₀, map_mul, Complex.conj_ofReal]

end GLSolvability
