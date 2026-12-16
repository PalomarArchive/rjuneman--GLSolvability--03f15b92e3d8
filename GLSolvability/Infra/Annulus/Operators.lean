/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GLSolvability.Infra.Fourier.Reduction
public import GLSolvability.Infra.Profile.Estimates

/-!
# The scalar annular operators

Node R1 of `BLUEPRINT.md` ((5.6) and (5.10) of the paper). The real and imaginary parts of
`L(iWψ) = iW (Δψ + 2(w'/w)∂_rψ + 2ir⁻²∂_θψ − 2iw²ψ₂)` (F1) are
`D₀ψ₁ − 2r⁻²∂_θψ₂` and `D₂ψ₂ + 2r⁻²∂_θψ₁` ((5.4)–(5.5)), with the scalar operators
`D₀ = Δ + b·∇` and `D₂ = D₀ − 2w²`, where `b(x) = 2(w'/w)(|x|) x/|x|` is the Cartesian drift.
They are written in the form of the maximum principle M8, `Δv + Dv(b) + c v` with `c = −m w²`
(`m = 0` for `D₀`, `m = 2` for `D₂`). Bounds: `r|b| < 2`, `|b| ≤ C r⁻³` for `r ≥ 1` (V12), and
`−2 ≤ −2w² ≤ 0`.

## Main definitions

* `GLSolvability.annularDrift w x`: the drift `b(x) = 2 (w'/w)(|x|) x/|x|`.
* `GLSolvability.annularScalarOp w m v`: `Δv + Dv(b) − m w² v`.

## Main results

* `GLSolvability.IsVortexProfile.mul_norm_annularDrift_lt`
* `GLSolvability.IsVortexProfile.exists_norm_annularDrift_le`,
  `GLSolvability.IsVortexProfile.norm_annularDrift_le`
* `GLSolvability.annularScalarOp_polar`
* `GLSolvability.IsVortexProfile.annularPotential_mem_Icc`
* `GLSolvability.reducedOp_re_eq_annularScalarOp`, `GLSolvability.reducedOp_im_eq_annularScalarOp`
-/

@[expose] public section

open Set
open scoped Laplacian

namespace GLSolvability

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

/-- The Cartesian drift `b(x) = 2 (w'/w)(|x|) x/|x|` of the annular operators ((5.6) of the
paper); it is `2(w'/w) e_r`, so `b·∇v = 2(w'/w)∂_r v`. -/
noncomputable def annularDrift (w : ℝ → ℝ) (x : ℝ²) : ℝ² :=
  (2 * (deriv w ‖x‖ / w ‖x‖) / ‖x‖) • x

/-- The scalar annular operator `Δv + b·∇v − m w² v` ((5.6), (5.10) of the paper): `D₀` for
`m = 0` and `D₂` for `m = 2`. -/
noncomputable def annularScalarOp (w : ℝ → ℝ) (m : ℝ) (v : ℝ² → ℝ) (x : ℝ²) : ℝ :=
  Δ v x + fderiv ℝ v x (annularDrift w x) + -(m * w ‖x‖ ^ 2) * v x

variable {w : ℝ → ℝ}

/-- `|b(x)| = 2 (w'/w)(|x|)` off the origin. -/
theorem IsVortexProfile.norm_annularDrift (hw : IsVortexProfile w) {x : ℝ²} (hx : x ≠ 0) :
    ‖annularDrift w x‖ = 2 * (deriv w ‖x‖ / w ‖x‖) := by
  have hr : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hβ := hw.logDeriv_pos hr
  rw [annularDrift, norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity),
    div_mul_cancel₀ _ hr.ne']

/-- `|x| |b(x)| < 2` off the origin (blueprint R1; V12 `0 < w'/w < 1/r`). -/
theorem IsVortexProfile.mul_norm_annularDrift_lt (hw : IsVortexProfile w) {x : ℝ²}
    (hx : x ≠ 0) : ‖x‖ * ‖annularDrift w x‖ < 2 := by
  have hr : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have h := hw.logDeriv_lt_inv hr
  rw [lt_div_iff₀ hr] at h
  rw [IsVortexProfile.norm_annularDrift hw hx]
  linarith

/-- `|b(x)| ≤ C |x|⁻³` for `|x| ≥ 1` (blueprint R1; V12). -/
theorem IsVortexProfile.exists_norm_annularDrift_le (hw : IsVortexProfile w) :
    ∃ C : ℝ, ∀ x : ℝ², 1 ≤ ‖x‖ → ‖annularDrift w x‖ ≤ C / ‖x‖ ^ 3 := by
  obtain ⟨C, -, hC⟩ := hw.exists_logDeriv_bounds
  refine ⟨2 * C, fun x hx ↦ ?_⟩
  have hx0 : x ≠ 0 := norm_pos_iff.mp (one_pos.trans_le hx)
  have h := (hC ‖x‖ hx).1
  rw [IsVortexProfile.norm_annularDrift hw hx0, mul_div_assoc]
  exact mul_le_mul_of_nonneg_left ((le_abs_self _).trans h) zero_le_two

/-- `|b(x)| ≤ 2/ρ` for `|x| ≥ ρ > 0`: the bound on annuli that the maximum principle M8 and the
estimates E3, E7 need (blueprint R1). -/
theorem IsVortexProfile.norm_annularDrift_le (hw : IsVortexProfile w) {ρ : ℝ} (hρ : 0 < ρ)
    {x : ℝ²} (hx : ρ ≤ ‖x‖) : ‖annularDrift w x‖ ≤ 2 / ρ := by
  have hx0 : x ≠ 0 := norm_pos_iff.mp (hρ.trans_le hx)
  rw [le_div_iff₀ hρ, mul_comm]
  exact (mul_le_mul_of_nonneg_right hx (norm_nonneg _)).trans
    (IsVortexProfile.mul_norm_annularDrift_lt hw hx0).le

/-- The potential `−2w²` of `D₂` lies in `[−2, 0]` (blueprint R1). -/
theorem IsVortexProfile.annularPotential_mem_Icc (hw : IsVortexProfile w) (x : ℝ²) :
    -(2 * w ‖x‖ ^ 2) ∈ Icc (-2 : ℝ) 0 := by
  have h : w ‖x‖ ^ 2 ≤ 1 := by
    rcases (norm_nonneg x).eq_or_lt with h0 | hpos
    · rw [← h0, hw.apply_zero]; norm_num
    · have := hw.abs_lt_one hpos
      rw [← sq_abs]
      nlinarith [abs_nonneg (w ‖x‖)]
  constructor <;> nlinarith [sq_nonneg (w ‖x‖)]

private theorem laplacian_re {ψ : ℝ² → ℂ} {x : ℝ²} (hψ : ContDiffAt ℝ 2 ψ x) :
    Δ (fun y ↦ (ψ y).re) x = (Δ ψ x).re :=
  hψ.laplacian_CLM_comp_left (l := Complex.reCLM)

private theorem laplacian_im {ψ : ℝ² → ℂ} {x : ℝ²} (hψ : ContDiffAt ℝ 2 ψ x) :
    Δ (fun y ↦ (ψ y).im) x = (Δ ψ x).im :=
  hψ.laplacian_CLM_comp_left (l := Complex.imCLM)

private theorem fderiv_re_apply {ψ : ℝ² → ℂ} {x : ℝ²} (hψ : DifferentiableAt ℝ ψ x) (v : ℝ²) :
    fderiv ℝ (fun y ↦ (ψ y).re) x v = (fderiv ℝ ψ x v).re := by
  have h := (Complex.reCLM.hasFDerivAt.comp x hψ.hasFDerivAt).fderiv
  exact congrArg (fun L : ℝ² →L[ℝ] ℝ ↦ L v) h

private theorem fderiv_im_apply {ψ : ℝ² → ℂ} {x : ℝ²} (hψ : DifferentiableAt ℝ ψ x) (v : ℝ²) :
    fderiv ℝ (fun y ↦ (ψ y).im) x v = (fderiv ℝ ψ x v).im := by
  have h := (Complex.imCLM.hasFDerivAt.comp x hψ.hasFDerivAt).fderiv
  exact congrArg (fun L : ℝ² →L[ℝ] ℝ ↦ L v) h

private theorem fderiv_annularDrift (ψ : ℝ² → ℂ) (x : ℝ²) :
    fderiv ℝ ψ x (annularDrift w x) =
      ((2 * (deriv w ‖x‖ / w ‖x‖) : ℝ) : ℂ) * radialDeriv ψ x := by
  rw [annularDrift, radialDeriv, map_smul, map_smul, Complex.real_smul, Complex.real_smul,
    ← mul_assoc, div_eq_mul_inv _ ‖x‖]
  push_cast
  ring

/-- **Real part of the reduced operator** (blueprint R1): for `ψ` of class `C²` at `x`,
`Re(reducedOp (w'/w) w² ψ) = D₀ ψ₁ − 2 r⁻² Im ∂_θψ` (off the origin this is (5.4) of the
paper). -/
theorem reducedOp_re_eq_annularScalarOp {ψ : ℝ² → ℂ} {x : ℝ²} (hψ : ContDiffAt ℝ 2 ψ x) :
    (reducedOp (fun r ↦ deriv w r / w r) (fun r ↦ w r ^ 2) ψ x).re =
      annularScalarOp w 0 (fun y ↦ (ψ y).re) x - 2 * (‖x‖ ^ 2)⁻¹ * (angularDeriv ψ x).im := by
  rw [reducedOp_re, annularScalarOp, laplacian_re hψ,
    fderiv_re_apply (hψ.differentiableAt (by norm_num)), fderiv_annularDrift,
    Complex.re_ofReal_mul]
  ring

/-- **Imaginary part of the reduced operator** (blueprint R1): for `ψ` of class `C²` at `x`,
`Im(reducedOp (w'/w) w² ψ) = D₂ ψ₂ + 2 r⁻² Re ∂_θψ` (off the origin this is (5.5) of the
paper). -/
theorem reducedOp_im_eq_annularScalarOp {ψ : ℝ² → ℂ} {x : ℝ²} (hψ : ContDiffAt ℝ 2 ψ x) :
    (reducedOp (fun r ↦ deriv w r / w r) (fun r ↦ w r ^ 2) ψ x).im =
      annularScalarOp w 2 (fun y ↦ (ψ y).im) x + 2 * (‖x‖ ^ 2)⁻¹ * (angularDeriv ψ x).re := by
  rw [reducedOp_im, annularScalarOp, laplacian_im hψ,
    fderiv_im_apply (hψ.differentiableAt (by norm_num)), fderiv_annularDrift,
    Complex.im_ofReal_mul]
  ring

/-- **The annular operator in polar coordinates** (blueprint R1): with `V(s, φ) = v(polar s φ)`,
`D v = V_rr + (1/r + 2w'/w) V_r + r⁻² V_θθ − m w² V` at `polar r θ`, `r > 0`. -/
theorem annularScalarOp_polar (w : ℝ → ℝ) (m : ℝ) {v : ℝ² → ℝ} {r θ : ℝ} (hr : 0 < r)
    (hv : ContDiffAt ℝ 2 v (EuclideanSpace.polar r θ)) :
    annularScalarOp w m v (EuclideanSpace.polar r θ) =
      deriv (deriv fun s ↦ v (EuclideanSpace.polar s θ)) r +
        (r⁻¹ + 2 * (deriv w r / w r)) * deriv (fun s ↦ v (EuclideanSpace.polar s θ)) r +
        (r ^ 2)⁻¹ * deriv (deriv fun φ ↦ v (EuclideanSpace.polar r φ)) θ -
        m * w r ^ 2 * v (EuclideanSpace.polar r θ) := by
  have hn : ‖EuclideanSpace.polar r θ‖ = r :=
    (EuclideanSpace.norm_polar r θ).trans (abs_of_pos hr)
  have h1 := hv.differentiableAt (by norm_num)
  have hb : annularDrift w (EuclideanSpace.polar r θ) =
      (2 * (deriv w r / w r)) • !₂[Real.cos θ, Real.sin θ] := by
    rw [annularDrift, hn, div_eq_mul_inv _ r, mul_smul]
    congr 1
    ext i
    fin_cases i <;> simp [EuclideanSpace.polar, hr.ne']
  rw [annularScalarOp, laplacian_eq_polar hr.ne' hv, hb, map_smul,
    ← (hasDerivAt_comp_polar_radial h1).deriv, hn]
  simp only [smul_eq_mul]
  ring

end GLSolvability
