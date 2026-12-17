/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GLSolvability.Proof.Setup.Vortex
public import GLSolvability.Proof.Profile.Smooth
public import GLSolvability.Proof.Profile.TheoremV
public import GLSolvability.Preliminaries.Analysis.InnerProductSpace.LaplacianPolar
public import GLSolvability.Statements.Psi

/-!
# Translation derivatives of the vortex

Node G2 of `BLUEPRINT.md`. The kernel elements `∂₁W`, `∂₂W` of `L` in polar coordinates
`x = r e^{iθ}`, `r > 0`:
`∂₁W = iW (−r⁻¹ sin θ − i (w'/w) cos θ)` and `∂₂W = iW (r⁻¹ cos θ − i (w'/w) sin θ)`,
so `∂ⱼW/(iW)` has real part `∓ r⁻¹ (sin θ, cos θ)` and imaginary part `−(w'/w)(cos θ, sin θ)`.
(At infinity these coefficients are `O(r⁻¹)` and `O(r⁻³)` by V12.)

From `∂_r W = w' e^{iθ}` and `∂_θ W = iW` (G1 and M6), since
`e₁ = cos θ e_r − (sin θ / r) τ` and `e₂ = sin θ e_r + (cos θ / r) τ` with
`e_r = (cos θ, sin θ)`, `τ = (−r sin θ, r cos θ)`.

## Main results

* `GLSolvability.IsVortexProfile.fderiv_vortex_single_zero`,
  `GLSolvability.IsVortexProfile.fderiv_vortex_single_one`
* `GLSolvability.IsVortexProfile.psi_fderiv_vortex_single_zero`,
  `GLSolvability.IsVortexProfile.psi_fderiv_vortex_single_one`
-/

@[expose] public section

open Set Real
open EuclideanSpace (polar)

namespace GLSolvability

variable {w : ℝ → ℝ}

/-- `e₁ = cos θ e_r − (sin θ / r) τ`. -/
private theorem single_zero_eq {r : ℝ} (hr : r ≠ 0) (θ : ℝ) :
    (EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 2)) =
      cos θ • !₂[cos θ, sin θ] + (-(sin θ / r)) • !₂[-(r * sin θ), r * cos θ] := by
  ext i
  fin_cases i
  · simp
    field_simp
    linarith [sin_sq_add_cos_sq θ]
  · simp
    field_simp
    ring

/-- `e₂ = sin θ e_r + (cos θ / r) τ`. -/
private theorem single_one_eq {r : ℝ} (hr : r ≠ 0) (θ : ℝ) :
    (EuclideanSpace.single 1 1 : EuclideanSpace ℝ (Fin 2)) =
      sin θ • !₂[cos θ, sin θ] + (cos θ / r) • !₂[-(r * sin θ), r * cos θ] := by
  ext i
  fin_cases i
  · simp
    field_simp
    ring
  · simp
    field_simp
    linarith [sin_sq_add_cos_sq θ]

private theorem I_mul_vortex_polar_ne_zero (hw : IsVortexProfile w) {r : ℝ} (hr : 0 < r)
    (θ : ℝ) : Complex.I * vortex w (polar r θ) ≠ 0 := by
  have hx : polar r θ ≠ 0 := by
    rw [← norm_ne_zero_iff, EuclideanSpace.norm_polar, abs_of_pos hr]
    exact hr.ne'
  exact mul_ne_zero Complex.I_ne_zero (hw.vortex_ne_zero hx)

/-- **`∂₁W` in polar coordinates** (blueprint G2):
`∂₁W(r e^{iθ}) = iW (−r⁻¹ sin θ − i (w'/w) cos θ)` for `r > 0`. -/
theorem IsVortexProfile.fderiv_vortex_single_zero (hw : IsVortexProfile w) {r : ℝ} (hr : 0 < r)
    (θ : ℝ) :
    fderiv ℝ (vortex w) (polar r θ) (EuclideanSpace.single 0 1) =
      Complex.I * vortex w (polar r θ) *
        (((-(sin θ / r) : ℝ) : ℂ) - Complex.I * ((deriv w r / w r * cos θ : ℝ) : ℂ)) := by
  have hw0 : (w r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hw.pos hr).ne'
  rw [single_zero_eq hr.ne', map_add, map_smul, map_smul, fderiv_vortex_radial hw hr,
    fderiv_vortex_angular hw hr, vortex_polar w hr, Complex.real_smul, Complex.real_smul]
  push_cast
  field_simp
  ring_nf
  rw [Complex.I_sq]
  ring

/-- **`∂₂W` in polar coordinates** (blueprint G2):
`∂₂W(r e^{iθ}) = iW (r⁻¹ cos θ − i (w'/w) sin θ)` for `r > 0`. -/
theorem IsVortexProfile.fderiv_vortex_single_one (hw : IsVortexProfile w) {r : ℝ} (hr : 0 < r)
    (θ : ℝ) :
    fderiv ℝ (vortex w) (polar r θ) (EuclideanSpace.single 1 1) =
      Complex.I * vortex w (polar r θ) *
        (((cos θ / r : ℝ) : ℂ) - Complex.I * ((deriv w r / w r * sin θ : ℝ) : ℂ)) := by
  have hw0 : (w r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hw.pos hr).ne'
  rw [single_one_eq hr.ne', map_add, map_smul, map_smul, fderiv_vortex_radial hw hr,
    fderiv_vortex_angular hw hr, vortex_polar w hr, Complex.real_smul, Complex.real_smul]
  push_cast
  field_simp
  ring_nf
  rw [Complex.I_sq]
  ring

/-- `∂₁W/(iW) = −r⁻¹ sin θ − i (w'/w) cos θ` at `r e^{iθ}`, `r > 0` (blueprint G2). -/
theorem IsVortexProfile.psi_fderiv_vortex_single_zero (hw : IsVortexProfile w) {r : ℝ}
    (hr : 0 < r) (θ : ℝ) :
    psi w (fun y ↦ fderiv ℝ (vortex w) y (EuclideanSpace.single 0 1)) (polar r θ) =
      ((-(sin θ / r) : ℝ) : ℂ) - Complex.I * ((deriv w r / w r * cos θ : ℝ) : ℂ) := by
  rw [psi, fderiv_vortex_single_zero hw hr θ,
    mul_div_cancel_left₀ _ (I_mul_vortex_polar_ne_zero hw hr θ)]

/-- `∂₂W/(iW) = r⁻¹ cos θ − i (w'/w) sin θ` at `r e^{iθ}`, `r > 0` (blueprint G2). -/
theorem IsVortexProfile.psi_fderiv_vortex_single_one (hw : IsVortexProfile w) {r : ℝ}
    (hr : 0 < r) (θ : ℝ) :
    psi w (fun y ↦ fderiv ℝ (vortex w) y (EuclideanSpace.single 1 1)) (polar r θ) =
      ((cos θ / r : ℝ) : ℂ) - Complex.I * ((deriv w r / w r * sin θ : ℝ) : ℂ) := by
  rw [psi, fderiv_vortex_single_one hw hr θ,
    mul_div_cancel_left₀ _ (I_mul_vortex_polar_ne_zero hw hr θ)]

end GLSolvability
