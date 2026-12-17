/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GLSolvability.Proof.Profile.Basic

/-!
# The profile in the logarithmic variable, and its reflection

Step 3 of node V6 of `BLUEPRINT.md`. For a profile `w`, `φ(t) = w(e^t)` is `C²` on `ℝ` and solves
`φ'' = φ - e^{2t} (1 - φ²) φ` (Hervé–Hervé (5) with `q = 1`): multiply (1.3) by `r²`. Its
reflection `ψ(t) = -φ(2T₀ - t)` across `T₀` solves `ψ'' = ψ - e^{4T₀ - 2t} (1 - ψ²) ψ`. These are
the two equations of the reflection comparison (blueprint V15).

## Main definitions

* `GLSolvability.logProfile w t = w (exp t)`
* `GLSolvability.reflect φ T₀ t = -φ (2 T₀ - t)`

## Main results

* `IsVortexProfile.contDiff_logProfile`, `IsVortexProfile.deriv_deriv_logProfile`
* `contDiff_reflect`, `deriv_reflect`, `deriv_deriv_reflect`
-/

@[expose] public section

open Set Filter Topology

noncomputable section

namespace GLSolvability

/-- A function of `r > 0` in the logarithmic variable `t = log r`: `t ↦ w (exp t)`. -/
def logProfile (w : ℝ → ℝ) (t : ℝ) : ℝ := w (Real.exp t)

/-- The reflection of `φ` across `T₀` (blueprint V6, step 3): `t ↦ -φ (2 T₀ - t)`. -/
def reflect (φ : ℝ → ℝ) (T₀ : ℝ) (t : ℝ) : ℝ := -φ (2 * T₀ - t)

namespace IsVortexProfile

variable {w : ℝ → ℝ}

/-- For a profile `w`, `t ↦ w (exp t)` is `C²` on `ℝ`. -/
theorem contDiff_logProfile (hw : IsVortexProfile w) : ContDiff ℝ 2 (logProfile w) :=
  hw.contDiffOn.comp_contDiff Real.contDiff_exp fun t => Real.exp_pos t

/-- The derivative of `t ↦ w (exp t)` is `t ↦ exp t * w' (exp t)`. -/
theorem deriv_logProfile (hw : IsVortexProfile w) (t : ℝ) :
    deriv (logProfile w) t = Real.exp t * deriv w (Real.exp t) := by
  have hd := (hw.hasDerivAt (Real.exp_pos t)).comp t (Real.hasDerivAt_exp t)
  rw [mul_comm]
  exact hd.deriv

/-- **The profile equation in the logarithmic variable** (Hervé–Hervé (5) with `q = 1`):
`φ'' = φ - e^{2t} (1 - φ²) φ` for `φ = logProfile w`. -/
theorem deriv_deriv_logProfile (hw : IsVortexProfile w) (t : ℝ) :
    deriv (deriv (logProfile w)) t =
      logProfile w t - Real.exp (2 * t) * (1 - logProfile w t ^ 2) * logProfile w t := by
  have hderiv : deriv (logProfile w) = fun s => Real.exp s * deriv w (Real.exp s) :=
    funext hw.deriv_logProfile
  have hd := (hw.hasDerivAt_deriv (Real.exp_pos t)).comp t (Real.hasDerivAt_exp t)
  have hm : deriv (fun s => Real.exp s * deriv w (Real.exp s)) t =
      Real.exp t * deriv w (Real.exp t) +
        Real.exp t * (deriv (deriv w) (Real.exp t) * Real.exp t) :=
    ((Real.hasDerivAt_exp t).mul hd).deriv
  rw [hderiv, hm, logProfile, hw.deriv_deriv_eq (Real.exp_pos t)]
  rw [show Real.exp (2 * t) = Real.exp t ^ 2 by
    rw [two_mul, Real.exp_add, pow_two]]
  field_simp [Real.exp_ne_zero]
  ring

end IsVortexProfile

/-- The reflection of a `C²` function is `C²`. -/
theorem contDiff_reflect {φ : ℝ → ℝ} (hφ : ContDiff ℝ 2 φ) (T₀ : ℝ) :
    ContDiff ℝ 2 (reflect φ T₀) :=
  (hφ.comp (contDiff_const.sub contDiff_id)).neg

/-- The derivative of the reflection: `(reflect φ T₀)' t = φ' (2 T₀ - t)`. -/
theorem deriv_reflect {φ : ℝ → ℝ} (hφ : ContDiff ℝ 2 φ) (T₀ t : ℝ) :
    deriv (reflect φ T₀) t = deriv φ (2 * T₀ - t) := by
  have hd := (hφ.differentiable (by norm_num) (2 * T₀ - t)).hasDerivAt
  have hreflect := (hd.comp t ((hasDerivAt_id t).const_sub (2 * T₀))).neg
  have he : deriv (reflect φ T₀) t = -(deriv φ (2 * T₀ - t) * (-1)) :=
    hreflect.deriv
  simpa only [mul_neg, mul_one, neg_neg] using he

/-- **The reflected equation** (blueprint V6, step 3): if `φ'' = φ - e^{2t} (1 - φ²) φ` on `ℝ`,
then `ψ = reflect φ T₀` satisfies `ψ'' = ψ - e^{4T₀ - 2t} (1 - ψ²) ψ`. -/
theorem deriv_deriv_reflect {φ : ℝ → ℝ} (hφ : ContDiff ℝ 2 φ)
    (hφ_ode : ∀ t, deriv (deriv φ) t = φ t - Real.exp (2 * t) * (1 - φ t ^ 2) * φ t)
    (T₀ t : ℝ) :
    deriv (deriv (reflect φ T₀)) t =
      reflect φ T₀ t - Real.exp (4 * T₀ - 2 * t) * (1 - reflect φ T₀ t ^ 2) * reflect φ T₀ t := by
  have hderiv : deriv (reflect φ T₀) = fun s => deriv φ (2 * T₀ - s) :=
    funext (deriv_reflect hφ T₀)
  have hc : ContDiff ℝ 1 (deriv φ) :=
    (contDiff_succ_iff_deriv.mp (show ContDiff ℝ (1 + 1) φ from hφ)).2.2
  have hd := (hc.differentiable (by norm_num) (2 * T₀ - t)).hasDerivAt
  have hreflect := (hd.comp t ((hasDerivAt_id t).const_sub (2 * T₀))).deriv
  simp only [Function.comp_def, mul_neg, mul_one] at hreflect
  rw [hderiv, hreflect, hφ_ode, reflect, show 2 * (2 * T₀ - t) = 4 * T₀ - 2 * t by ring]
  ring

end GLSolvability

end
