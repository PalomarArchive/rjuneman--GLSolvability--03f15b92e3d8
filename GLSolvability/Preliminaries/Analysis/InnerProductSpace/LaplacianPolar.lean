/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.InnerProductSpace.Laplacian
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# The Laplacian in polar coordinates

Node M6 of `BLUEPRINT.md`. For `u` twice differentiable near the point `x = (r cos θ, r sin θ)`
of the plane, `r ≠ 0`, with `U(r, θ) = u(r cos θ, r sin θ)`:
`Δu(x) = U_rr + U_r / r + U_θθ / r²`.

The proof uses `laplacian_eq_iteratedFDeriv_orthonormalBasis` with the rotating orthonormal frame
`e_r = (cos θ, sin θ)`, `e_θ = (-sin θ, cos θ)`: `U_r = Du(e_r)`, `U_rr = D²u(e_r, e_r)`, and
`U_θθ = r² D²u(e_θ, e_θ) - r Du(e_r)`.

The codomain `F` is any real normed space, so the results apply to complex-valued functions.

## Main definitions

* `EuclideanSpace.polar r θ`: the point `(r cos θ, r sin θ)` of `EuclideanSpace ℝ (Fin 2)`.

## Main results

* `EuclideanSpace.norm_polar`: `‖polar r θ‖ = |r|`.
* `hasDerivAt_comp_polar_radial`, `hasDerivAt_comp_polar_angular`: `U_r` and `U_θ`.
* `laplacian_eq_polar`: the Laplacian in polar coordinates.
-/

@[expose] public section

open Real
open scoped Laplacian Topology ContDiff

noncomputable section

/-- The point of the plane with polar coordinates `(r, θ)`: `(r cos θ, r sin θ)`. -/
def EuclideanSpace.polar (r θ : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  !₂[r * cos θ, r * sin θ]

/-- The point with polar coordinates `(r, θ)` has norm `|r|`. -/
theorem EuclideanSpace.norm_polar (r θ : ℝ) : ‖EuclideanSpace.polar r θ‖ = |r| := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
  simp only [EuclideanSpace.polar, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one, Real.norm_eq_abs, sq_abs]
  rw [show (r * cos θ) ^ 2 + (r * sin θ) ^ 2 = r ^ 2 by
    rw [mul_pow, mul_pow, ← mul_add, cos_sq_add_sin_sq, mul_one], Real.sqrt_sq_eq_abs]

/-- A point with polar coordinates `(r, θ)`, `r > 0`, has norm `r`. -/
theorem EuclideanSpace.norm_polar_of_pos {r : ℝ} (hr : 0 < r) (θ : ℝ) :
    ‖EuclideanSpace.polar r θ‖ = r :=
  (EuclideanSpace.norm_polar r θ).trans (abs_of_pos hr)

/-- Polar coordinates are continuous in both variables. -/
theorem EuclideanSpace.continuous_polar : Continuous (Function.uncurry EuclideanSpace.polar) := by
  change Continuous
    (fun p : ℝ × ℝ ↦ (!₂[p.1 * cos p.2, p.1 * sin p.2] : EuclideanSpace ℝ (Fin 2)))
  fun_prop

/-- Polar coordinates are continuous in the angle. -/
theorem EuclideanSpace.continuous_polar_angle (r : ℝ) : Continuous (EuclideanSpace.polar r) := by
  unfold EuclideanSpace.polar
  fun_prop

/-- Polar coordinates are smooth in the radius. -/
theorem EuclideanSpace.contDiff_polar_radial (θ : ℝ) :
    ContDiff ℝ ∞ (fun s ↦ EuclideanSpace.polar s θ) := by
  refine contDiff_euclidean.mpr fun i ↦ ?_
  fin_cases i <;> simp [EuclideanSpace.polar] <;> fun_prop

/-- Polar coordinates are smooth in the angle. -/
theorem EuclideanSpace.contDiff_polar_angular (r : ℝ) : ContDiff ℝ ∞ (EuclideanSpace.polar r) := by
  refine contDiff_euclidean.mpr fun i ↦ ?_
  fin_cases i <;> simp [EuclideanSpace.polar] <;> fun_prop

private abbrev Plane := EuclideanSpace ℝ (Fin 2)

/-- The radial unit vector at angle `θ`. -/
private def radial (θ : ℝ) : Plane := !₂[cos θ, sin θ]

/-- The angular unit vector at angle `θ`. -/
private def angular (θ : ℝ) : Plane := !₂[-sin θ, cos θ]

/-- The two coordinate derivatives give the derivative of a planar curve. -/
private theorem hasDerivAt_plane {f g : ℝ → ℝ} {a b t : ℝ}
    (hf : HasDerivAt f a t) (hg : HasDerivAt g b t) :
    HasDerivAt (fun s ↦ (!₂[f s, g s] : Plane)) !₂[a, b] t := by
  have h : HasDerivAt (fun s ↦ ![f s, g s]) ![a, b] t := by
    apply hasDerivAt_pi.mpr
    intro i
    fin_cases i
    · exact hf
    · exact hg
  exact (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 ↦ ℝ)).symm.toContinuousLinearMap
    |>.hasFDerivAt.comp_hasDerivAt t h

/-- The radial coordinate curve has constant velocity. -/
private theorem hasDerivAt_polar_radial (r θ : ℝ) :
    HasDerivAt (fun s ↦ EuclideanSpace.polar s θ) (radial θ) r := by
  simpa [EuclideanSpace.polar, radial] using
    hasDerivAt_plane ((hasDerivAt_id r).mul_const (cos θ)) ((hasDerivAt_id r).mul_const (sin θ))

/-- The angular velocity in Cartesian components. -/
private theorem smul_angular (r θ : ℝ) :
    r • angular θ = (!₂[-(r * sin θ), r * cos θ] : Plane) := by
  ext i
  fin_cases i <;> simp [angular, mul_neg]

/-- The angular coordinate curve has velocity given by the angular unit vector times the radius. -/
private theorem hasDerivAt_polar_angular (r θ : ℝ) :
    HasDerivAt (EuclideanSpace.polar r) (r • angular θ) θ := by
  rw [smul_angular]
  change HasDerivAt (fun s ↦ (!₂[r * cos s, r * sin s] : Plane))
    !₂[-(r * sin θ), r * cos θ] θ
  simpa only [mul_neg] using
    hasDerivAt_plane ((hasDerivAt_cos θ).const_mul r) ((hasDerivAt_sin θ).const_mul r)

/-- The derivative of the angular unit vector is minus the radial unit vector. -/
private theorem hasDerivAt_angular (θ : ℝ) :
    HasDerivAt angular (-radial θ) θ := by
  have hvec : (!₂[-cos θ, -sin θ] : Plane) = -radial θ := by
    ext i
    fin_cases i <;> rfl
  rw [← hvec]
  exact hasDerivAt_plane (hasDerivAt_sin θ).neg (hasDerivAt_cos θ)

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- **The radial derivative in polar coordinates** (blueprint M6):
`∂_r u(r cos θ, r sin θ) = Du(x) (cos θ, sin θ)`. -/
theorem hasDerivAt_comp_polar_radial {u : EuclideanSpace ℝ (Fin 2) → F} {r θ : ℝ}
    (hu : DifferentiableAt ℝ u (EuclideanSpace.polar r θ)) :
    HasDerivAt (fun s ↦ u (EuclideanSpace.polar s θ))
      (fderiv ℝ u (EuclideanSpace.polar r θ) !₂[cos θ, sin θ]) r :=
  hu.hasFDerivAt.comp_hasDerivAt r (hasDerivAt_polar_radial r θ)

/-- **The angular derivative in polar coordinates** (blueprint M6):
`∂_θ u(r cos θ, r sin θ) = Du(x) (-r sin θ, r cos θ)`. -/
theorem hasDerivAt_comp_polar_angular {u : EuclideanSpace ℝ (Fin 2) → F} {r θ : ℝ}
    (hu : DifferentiableAt ℝ u (EuclideanSpace.polar r θ)) :
    HasDerivAt (fun φ ↦ u (EuclideanSpace.polar r φ))
      (fderiv ℝ u (EuclideanSpace.polar r θ) !₂[-(r * sin θ), r * cos θ]) θ := by
  rw [← smul_angular]
  exact hu.hasFDerivAt.comp_hasDerivAt θ (hasDerivAt_polar_angular r θ)

/-- The rotating radial and angular unit vectors form an orthonormal basis. -/
private theorem orthonormal_polar (θ : ℝ) :
    Orthonormal ℝ (![radial θ, angular θ] : Fin 2 → Plane) := by
  rw [orthonormal_iff_ite]
  intro i j
  rw [PiLp.inner_apply, Fin.sum_univ_two]
  fin_cases i <;> fin_cases j <;>
    simp [radial, angular, RCLike.inner_apply] <;>
    nlinarith [cos_sq_add_sin_sq θ]

/-- The second radial derivative evaluates the Hessian on two radial vectors. -/
private theorem deriv_radial_twice {u : Plane → F} {r θ : ℝ}
    (hu : ContDiffAt ℝ 2 u (EuclideanSpace.polar r θ)) :
    deriv (deriv fun s ↦ u (EuclideanSpace.polar s θ)) r =
      fderiv ℝ (fderiv ℝ u) (EuclideanSpace.polar r θ) (radial θ) (radial θ) := by
  have hdiff := (hu.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hc := hasDerivAt_polar_radial r θ
  have hd := hdiff.hasFDerivAt.comp_hasDerivAt r hc
  have he : (deriv fun s ↦ u (EuclideanSpace.polar s θ)) =ᶠ[𝓝 r]
      (fun s ↦ fderiv ℝ u (EuclideanSpace.polar s θ) (radial θ)) := by
    filter_upwards [hc.continuousAt.eventually (hu.eventually (by norm_num))] with s hs
    exact (hasDerivAt_comp_polar_radial (hs.differentiableAt (by norm_num))).deriv
  rw [he.deriv_eq]
  simpa using (hd.clm_apply (hasDerivAt_const r (radial θ))).deriv

/-- Angular acceleration contributes a radial term to the second angular derivative. -/
private theorem deriv_angular_twice {u : Plane → F} {r θ : ℝ}
    (hu : ContDiffAt ℝ 2 u (EuclideanSpace.polar r θ)) :
    deriv (deriv fun φ ↦ u (EuclideanSpace.polar r φ)) θ =
      r ^ 2 • fderiv ℝ (fderiv ℝ u) (EuclideanSpace.polar r θ) (angular θ) (angular θ) -
        r • fderiv ℝ u (EuclideanSpace.polar r θ) (radial θ) := by
  have hdiff := (hu.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hc := hasDerivAt_polar_angular r θ
  have hd := hdiff.hasFDerivAt.comp_hasDerivAt θ hc
  have he : (deriv fun φ ↦ u (EuclideanSpace.polar r φ)) =ᶠ[𝓝 θ]
      (fun φ ↦ fderiv ℝ u (EuclideanSpace.polar r φ) (r • angular φ)) := by
    filter_upwards [hc.continuousAt.eventually (hu.eventually (by norm_num))] with φ hφ
    exact ((hφ.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt φ
      (hasDerivAt_polar_angular r φ)).deriv
  have h := (hd.clm_apply ((hasDerivAt_angular θ).const_smul r)).deriv
  simp only [Function.comp_def, Pi.smul_apply] at h
  rw [he.deriv_eq, h]
  simp [smul_smul, pow_two, sub_eq_add_neg]

/-- **The Laplacian in polar coordinates** (blueprint M6). If `u` is `C²` near
`x = (r cos θ, r sin θ)` with `r ≠ 0`, then `Δu(x) = U_rr + U_r / r + U_θθ / r²`, where
`U(r, θ) = u(r cos θ, r sin θ)`. -/
theorem laplacian_eq_polar {u : EuclideanSpace ℝ (Fin 2) → F} {r θ : ℝ} (hr : r ≠ 0)
    (hu : ContDiffAt ℝ 2 u (EuclideanSpace.polar r θ)) :
    Δ u (EuclideanSpace.polar r θ) =
      deriv (deriv fun s ↦ u (EuclideanSpace.polar s θ)) r +
        r⁻¹ • deriv (fun s ↦ u (EuclideanSpace.polar s θ)) r +
        (r ^ 2)⁻¹ • deriv (deriv fun φ ↦ u (EuclideanSpace.polar r φ)) θ := by
  let v : Fin 2 → Plane := ![radial θ, angular θ]
  have hv : Orthonormal ℝ v := orthonormal_polar θ
  let e := OrthonormalBasis.mk hv
    (hv.linearIndependent.span_eq_top_of_card_eq_finrank (by simp)).ge
  have he : ⇑e = v := OrthonormalBasis.coe_mk _ _
  rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis u e]
  simp only [Fin.sum_univ_two, iteratedFDeriv_two_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one, he, v]
  rw [deriv_radial_twice hu, deriv_angular_twice hu,
    (hasDerivAt_comp_polar_radial (hu.differentiableAt (by norm_num))).deriv]
  change _ = _ + r⁻¹ • fderiv ℝ u (EuclideanSpace.polar r θ) (radial θ) + _
  rw [smul_sub, smul_smul, smul_smul, inv_mul_cancel₀ (pow_ne_zero 2 hr), one_smul,
    show (r ^ 2)⁻¹ * r = r⁻¹ by field_simp]
  abel

end
