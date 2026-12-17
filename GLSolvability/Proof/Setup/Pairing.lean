/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GLSolvability.Proof.Setup.Norms
public import GLSolvability.Proof.Setup.PartialVortex
public import GLSolvability.Statements.SatisfiesOrthogonality
public import GLSolvability.Preliminaries.Analysis.InnerProductSpace.PolarRepresentation
public import Mathlib.Analysis.SpecialFunctions.JapaneseBracket

/-!
# Integrability of the real pairing

Node G3 of `BLUEPRINT.md` (Note §4). For `h` with `H = ‖h‖_** < ∞` the real pairing integrand
`⟪h, ∂ⱼW⟫_ℝ = Re(h ∂ⱼW̄)` of the orthogonality conditions (1.12) is bounded by
`C H (1 + |x|)⁻³`: near the origin `|h| ≤ H` and `∂ⱼW` is bounded; for `|x| ≥ 2`, writing
`h = iW ψ` and `∂ⱼW = iW φ` (G2), the integrand is `w² (ψ₁φ₁ + ψ₂φ₂)` with `|ψ₁| ≤ H r⁻²`,
`|ψ₂| ≤ H`, `|φ₁| ≤ r⁻¹` and `|φ₂| ≤ |w'/w| ≤ C r⁻³`. Hence it is integrable on `ℝ²` (for
measurable `h`) and `|⟨h, ∂ⱼW⟩| ≤ C H`.

## Main results

* `GLSolvability.IsVortexProfile.inner_fderiv_vortex_single_zero_polar`, `_one_polar`
* `GLSolvability.IsVortexProfile.exists_abs_inner_fderiv_vortex_le`
* `GLSolvability.IsVortexProfile.integrable_inner_fderiv_vortex`
* `GLSolvability.IsVortexProfile.exists_abs_integral_inner_fderiv_vortex_le`
* `GLSolvability.IsVortexProfile.satisfiesOrthogonality_iff`
-/

@[expose] public section

open MeasureTheory
open scoped InnerProductSpace

namespace GLSolvability

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

variable {w : ℝ → ℝ}

/-- `⟪c a, c b⟫_ℝ = |c|² ⟪a, b⟫_ℝ` in `ℂ`. -/
private theorem inner_mul_mul (c a b : ℂ) : ⟪c * a, c * b⟫_ℝ = ‖c‖ ^ 2 * ⟪a, b⟫_ℝ := by
  rw [Complex.inner, Complex.inner, map_mul]
  have e : c * b * ((starRingEnd ℂ) c * (starRingEnd ℂ) a) =
      (c * (starRingEnd ℂ) c) * (b * (starRingEnd ℂ) a) := by ring
  rw [e, Complex.mul_conj, Complex.re_ofReal_mul, Complex.normSq_eq_norm_sq]

/-- `⟪a, b⟫_ℝ = a₁ b₁ + a₂ b₂` in `ℂ`. -/
private theorem inner_eq_re_add_im (a b : ℂ) : ⟪a, b⟫_ℝ = a.re * b.re + a.im * b.im := by
  rw [Complex.inner]
  simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im]
  ring

/-- `∂ⱼW / (iW)` at `polar r θ`, `r > 0`: real part bounded by `1/r`, imaginary part by
`|w'/w|`. -/
private theorem fderiv_vortex_eq (hw : IsVortexProfile w) {r : ℝ} (hr : 0 < r) (θ : ℝ)
    (j : Fin 2) : ∃ φ : ℂ, |φ.re| ≤ 1 / r ∧ |φ.im| ≤ |deriv w r / w r| ∧
      fderiv ℝ (vortex w) (EuclideanSpace.polar r θ) (EuclideanSpace.single j 1) =
        Complex.I * vortex w (EuclideanSpace.polar r θ) * φ := by
  have hs : |Real.sin θ / r| ≤ 1 / r := by
    rw [abs_div, abs_of_pos hr]
    exact div_le_div_of_nonneg_right (Real.abs_sin_le_one θ) hr.le
  have hc : |Real.cos θ / r| ≤ 1 / r := by
    rw [abs_div, abs_of_pos hr]
    exact div_le_div_of_nonneg_right (Real.abs_cos_le_one θ) hr.le
  have hL : ∀ t : ℝ, |t| ≤ 1 → |deriv w r / w r * t| ≤ |deriv w r / w r| := fun t ht ↦ by
    rw [abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) ht
  fin_cases j
  · refine ⟨_, ?_, ?_, hw.fderiv_vortex_single_zero hr θ⟩
    · simp only [Complex.sub_re, Complex.ofReal_re, Complex.I_mul_re, Complex.ofReal_im, neg_zero,
        sub_zero, abs_neg]
      exact hs
    · simp only [Complex.sub_im, Complex.ofReal_im, Complex.I_mul_im, Complex.ofReal_re, zero_sub,
        abs_neg]
      exact hL _ (Real.abs_cos_le_one θ)
  · refine ⟨_, ?_, ?_, hw.fderiv_vortex_single_one hr θ⟩
    · simp only [Complex.sub_re, Complex.ofReal_re, Complex.I_mul_re, Complex.ofReal_im, neg_zero,
        sub_zero]
      exact hc
    · simp only [Complex.sub_im, Complex.ofReal_im, Complex.I_mul_im, Complex.ofReal_re, zero_sub,
        abs_neg]
      exact hL _ (Real.abs_sin_le_one θ)

/-- `(1 + r)^(-3) = 1 / (1 + r)^3`. -/
private theorem one_add_rpow_neg_three (r : ℝ) (hr : 0 ≤ r) :
    (1 + r) ^ (-3 : ℝ) = 1 / (1 + r) ^ 3 := by
  rw [Real.rpow_neg (by positivity), show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast,
    one_div]

/-- `(1 + |x|)⁻³` is integrable on `ℝ²`. -/
private theorem integrable_one_add_norm_rpow_neg_three :
    Integrable (fun x : ℝ² ↦ (1 + ‖x‖) ^ (-3 : ℝ)) :=
  integrable_one_add_norm (by rw [finrank_euclideanSpace_fin]; norm_num)

/-- **Polar form of the pairing with `∂₁W`** (blueprint G3; for F7): at `polar r θ`, `r > 0`,
`⟪h, ∂₁W⟫_ℝ = w² (ψ₁ (−sin θ / r) − ψ₂ (w'/w) cos θ)` with `ψ = h/(iW)`. -/
theorem IsVortexProfile.inner_fderiv_vortex_single_zero_polar (hw : IsVortexProfile w)
    (h : ℝ² → ℂ) {r : ℝ} (hr : 0 < r) (θ : ℝ) :
    ⟪h (EuclideanSpace.polar r θ),
        fderiv ℝ (vortex w) (EuclideanSpace.polar r θ) (EuclideanSpace.single 0 1)⟫_ℝ =
      w r ^ 2 * ((psi w h (EuclideanSpace.polar r θ)).re * (-(Real.sin θ / r)) -
        (psi w h (EuclideanSpace.polar r θ)).im * (deriv w r / w r * Real.cos θ)) := by
  have hn : ‖EuclideanSpace.polar r θ‖ = r :=
    (EuclideanSpace.norm_polar r θ).trans (abs_of_pos hr)
  have hx0 : EuclideanSpace.polar r θ ≠ 0 := norm_ne_zero_iff.mp (hn.trans_ne hr.ne')
  have hIW : Complex.I * vortex w (EuclideanSpace.polar r θ) ≠ 0 :=
    mul_ne_zero Complex.I_ne_zero (hw.vortex_ne_zero hx0)
  have hhx : h (EuclideanSpace.polar r θ) =
      Complex.I * vortex w (EuclideanSpace.polar r θ) * psi w h (EuclideanSpace.polar r θ) := by
    rw [psi, mul_div_cancel₀ _ hIW]
  rw [hw.fderiv_vortex_single_zero hr θ, hhx, inner_mul_mul, inner_eq_re_add_im, norm_mul,
    Complex.norm_I, one_mul, hw.norm_vortex_eq hx0, hn]
  simp only [Complex.sub_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
    Complex.ofReal_im, Complex.sub_im, Complex.mul_im]
  ring

/-- **Polar form of the pairing with `∂₂W`** (blueprint G3; for F7): at `polar r θ`, `r > 0`,
`⟪h, ∂₂W⟫_ℝ = w² (ψ₁ cos θ / r − ψ₂ (w'/w) sin θ)` with `ψ = h/(iW)`. -/
theorem IsVortexProfile.inner_fderiv_vortex_single_one_polar (hw : IsVortexProfile w)
    (h : ℝ² → ℂ) {r : ℝ} (hr : 0 < r) (θ : ℝ) :
    ⟪h (EuclideanSpace.polar r θ),
        fderiv ℝ (vortex w) (EuclideanSpace.polar r θ) (EuclideanSpace.single 1 1)⟫_ℝ =
      w r ^ 2 * ((psi w h (EuclideanSpace.polar r θ)).re * (Real.cos θ / r) -
        (psi w h (EuclideanSpace.polar r θ)).im * (deriv w r / w r * Real.sin θ)) := by
  have hn : ‖EuclideanSpace.polar r θ‖ = r :=
    (EuclideanSpace.norm_polar r θ).trans (abs_of_pos hr)
  have hx0 : EuclideanSpace.polar r θ ≠ 0 := norm_ne_zero_iff.mp (hn.trans_ne hr.ne')
  have hIW : Complex.I * vortex w (EuclideanSpace.polar r θ) ≠ 0 :=
    mul_ne_zero Complex.I_ne_zero (hw.vortex_ne_zero hx0)
  have hhx : h (EuclideanSpace.polar r θ) =
      Complex.I * vortex w (EuclideanSpace.polar r θ) * psi w h (EuclideanSpace.polar r θ) := by
    rw [psi, mul_div_cancel₀ _ hIW]
  rw [hw.fderiv_vortex_single_one hr θ, hhx, inner_mul_mul, inner_eq_re_add_im, norm_mul,
    Complex.norm_I, one_mul, hw.norm_vortex_eq hx0, hn]
  simp only [Complex.sub_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
    Complex.ofReal_im, Complex.sub_im, Complex.mul_im]
  ring

/-- **Pointwise bound of the pairing integrand** (blueprint G3):
`|⟪h, ∂ⱼW⟫_ℝ| ≤ C ‖h‖_** (1 + |x|)⁻³`. -/
theorem IsVortexProfile.exists_abs_inner_fderiv_vortex_le (hw : IsVortexProfile w) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ h : ℝ² → ℂ, normStarStar w h ≠ ⊤ → ∀ (j : Fin 2) (x : ℝ²),
      |⟪h x, fderiv ℝ (vortex w) x (EuclideanSpace.single j 1)⟫_ℝ| ≤
        C * (normStarStar w h).toReal * (1 + ‖x‖) ^ (-3 : ℝ) := by
  have hcont : Continuous (fderiv ℝ (vortex w)) :=
    hw.contDiff_vortex.continuous_fderiv (by simp)
  obtain ⟨C₀, hC₀⟩ := (isCompact_closedBall (0 : ℝ²) 2).exists_bound_of_continuousOn
    hcont.continuousOn
  obtain ⟨C₁, -, hC₁⟩ := hw.exists_logDeriv_bounds
  refine ⟨27 * (|C₀| + 1 + |C₁|), by positivity, fun h hh j x ↦ ?_⟩
  set H := (normStarStar w h).toReal with hH
  have hH0 : 0 ≤ H := ENNReal.toReal_nonneg
  rw [one_add_rpow_neg_three _ (norm_nonneg x)]
  have hpos : 0 < (1 + ‖x‖) ^ 3 := by positivity
  rcases le_or_gt ‖x‖ 2 with hx | hx
  · -- near the origin
    have hD : ‖fderiv ℝ (vortex w) x (EuclideanSpace.single j 1)‖ ≤ |C₀| := by
      refine ((fderiv ℝ (vortex w) x).le_opNorm _).trans ?_
      rw [show ‖(EuclideanSpace.single j (1 : ℝ) : ℝ²)‖ = 1 by simp, mul_one]
      exact (hC₀ x (by simpa using hx)).trans (le_abs_self _)
    have h1 : |⟪h x, fderiv ℝ (vortex w) x (EuclideanSpace.single j 1)⟫_ℝ| ≤ H * |C₀| :=
      (abs_real_inner_le_norm _ _).trans
        (mul_le_mul (_root_.GLSolvability.norm_le_of_normStarStar hh hx) hD (norm_nonneg _) hH0)
    have h3 : (1 + ‖x‖) ^ 3 ≤ 27 := by
      have : 1 + ‖x‖ ≤ 3 := by linarith
      calc (1 + ‖x‖) ^ 3 ≤ 3 ^ 3 := by gcongr
        _ = 27 := by norm_num
    refine h1.trans ?_
    rw [← mul_div_assoc, mul_one, le_div_iff₀ hpos]
    have : H * |C₀| * (1 + ‖x‖) ^ 3 ≤ H * |C₀| * 27 :=
      mul_le_mul_of_nonneg_left h3 (by positivity)
    nlinarith [abs_nonneg C₀, abs_nonneg C₁]
  · -- away from the origin
    have hx2 : 2 ≤ ‖x‖ := hx.le
    set r := ‖x‖ with hr
    have hr0 : 0 < r := by linarith
    have hx0 : x ≠ 0 := norm_pos_iff.mp hr0
    obtain ⟨θ, hθ⟩ := EuclideanSpace.exists_polar x
    obtain ⟨φ, hφ1, hφ2, hφ⟩ := fderiv_vortex_eq hw hr0 θ j
    rw [hθ] at hφ
    have hIW : Complex.I * vortex w x ≠ 0 :=
      mul_ne_zero Complex.I_ne_zero (hw.vortex_ne_zero hx0)
    have hhx : h x = Complex.I * vortex w x * psi w h x := by
      rw [psi, mul_div_cancel₀ _ hIW]
    have hnorm : ‖Complex.I * vortex w x‖ = w r := by
      rw [norm_mul, Complex.norm_I, one_mul, hw.norm_vortex_eq hx0]
    have hw0 : 0 < w r := hw.pos hr0
    have hw1 : w r < 1 := hw.lt_one hr0
    have hψ1 := abs_re_psi_le_of_normStarStar hh hx2
    have hψ2 := abs_im_psi_le_of_normStarStar hh hx2
    have hL : |deriv w r / w r| ≤ |C₁| / r ^ 3 :=
      ((hC₁ r (by linarith)).1).trans (div_le_div_of_nonneg_right (le_abs_self _) (by positivity))
    rw [hφ, hhx, inner_mul_mul, hnorm, inner_eq_re_add_im]
    set a := (psi w h x).re
    set b := (psi w h x).im
    have hsum : |a * φ.re + b * φ.im| ≤ (1 + |C₁|) * H / r ^ 3 := by
      calc |a * φ.re + b * φ.im| ≤ |a| * |φ.re| + |b| * |φ.im| := by
            rw [← abs_mul, ← abs_mul]; exact abs_add_le _ _
        _ ≤ H / r ^ 2 * (1 / r) + H * (|C₁| / r ^ 3) :=
            add_le_add (mul_le_mul hψ1 hφ1 (abs_nonneg _) (by positivity))
              (mul_le_mul hψ2 (hφ2.trans hL) (abs_nonneg _) hH0)
        _ = (1 + |C₁|) * H / r ^ 3 := by
            field_simp
    have hfac : |w r ^ 2 * (a * φ.re + b * φ.im)| ≤ |a * φ.re + b * φ.im| := by
      rw [abs_mul, abs_of_nonneg (sq_nonneg _)]
      exact mul_le_of_le_one_left (abs_nonneg _) (by nlinarith)
    have hgeom : 1 / r ^ 3 ≤ 27 / 8 * (1 / (1 + r) ^ 3) := by
      have h1 : (1 + r) ^ 3 ≤ (3 * r / 2) ^ 3 := by
        gcongr
        linarith
      have h2 : 1 / (3 * r / 2) ^ 3 ≤ 1 / (1 + r) ^ 3 :=
        one_div_le_one_div_of_le (by positivity) h1
      calc 1 / r ^ 3 = 27 / 8 * (1 / (3 * r / 2) ^ 3) := by field_simp; ring
        _ ≤ 27 / 8 * (1 / (1 + r) ^ 3) := by gcongr
    refine hfac.trans (hsum.trans ?_)
    have hK : 0 ≤ (1 + |C₁|) * H := by positivity
    calc (1 + |C₁|) * H / r ^ 3 = (1 + |C₁|) * H * (1 / r ^ 3) := by ring
      _ ≤ (1 + |C₁|) * H * (27 / 8 * (1 / (1 + r) ^ 3)) :=
          mul_le_mul_of_nonneg_left hgeom hK
      _ ≤ 27 * (|C₀| + 1 + |C₁|) * H * (1 / (1 + r) ^ 3) := by
          have h0 : 0 ≤ H * (1 / (1 + r) ^ 3) := by positivity
          nlinarith [abs_nonneg C₀, abs_nonneg C₁]

/-- **Integrability of the pairing integrand** (blueprint G3, Note §4): for measurable `h` with
`‖h‖_** < ∞`, `x ↦ ⟪h x, ∂ⱼW x⟫_ℝ` is integrable on `ℝ²`. -/
theorem IsVortexProfile.integrable_inner_fderiv_vortex (hw : IsVortexProfile w) {h : ℝ² → ℂ}
    (hm : AEStronglyMeasurable h volume) (hh : normStarStar w h ≠ ⊤) (j : Fin 2) :
    Integrable (fun x ↦ ⟪h x, fderiv ℝ (vortex w) x (EuclideanSpace.single j 1)⟫_ℝ) := by
  obtain ⟨C, -, hC⟩ := IsVortexProfile.exists_abs_inner_fderiv_vortex_le hw
  have hcont : Continuous fun x ↦ fderiv ℝ (vortex w) x (EuclideanSpace.single j 1) :=
    (hw.contDiff_vortex.continuous_fderiv (by simp)).clm_apply continuous_const
  refine (integrable_one_add_norm_rpow_neg_three.const_mul
    (C * (normStarStar w h).toReal)).mono' (hm.inner hcont.aestronglyMeasurable)
    (ae_of_all _ fun x ↦ ?_)
  rw [Real.norm_eq_abs]
  exact hC h hh j x

/-- **Bound of the pairing** (blueprint G3): `|⟨h, ∂ⱼW⟩| ≤ C ‖h‖_**`. -/
theorem IsVortexProfile.exists_abs_integral_inner_fderiv_vortex_le (hw : IsVortexProfile w) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ h : ℝ² → ℂ, normStarStar w h ≠ ⊤ → ∀ j : Fin 2,
      |∫ x, ⟪h x, fderiv ℝ (vortex w) x (EuclideanSpace.single j 1)⟫_ℝ| ≤
        C * (normStarStar w h).toReal := by
  obtain ⟨C, hC0, hC⟩ := IsVortexProfile.exists_abs_inner_fderiv_vortex_le hw
  set I := ∫ x : ℝ², (1 + ‖x‖) ^ (-3 : ℝ) with hI
  have hI0 : 0 ≤ I := integral_nonneg fun x ↦ Real.rpow_nonneg (by positivity) _
  refine ⟨C * I, mul_nonneg hC0 hI0, fun h hh j ↦ ?_⟩
  rw [← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le
    (integrable_one_add_norm_rpow_neg_three.const_mul (C * (normStarStar w h).toReal))
    (ae_of_all _ fun x ↦ ?_)).trans (le_of_eq ?_)
  · rw [Real.norm_eq_abs]
    exact hC h hh j x
  · rw [integral_const_mul, ← hI]
    ring

/-- For measurable `h` with `‖h‖_** < ∞` the integrability part of (1.12) is automatic: the
orthogonality conditions say exactly that both pairings vanish (blueprint G3). -/
theorem IsVortexProfile.satisfiesOrthogonality_iff (hw : IsVortexProfile w) {h : ℝ² → ℂ}
    (hm : AEStronglyMeasurable h volume) (hh : normStarStar w h ≠ ⊤) :
    SatisfiesOrthogonality w h ↔
      ∀ j : Fin 2, ∫ x, ⟪h x, fderiv ℝ (vortex w) x (EuclideanSpace.single j 1)⟫_ℝ = 0 := by
  exact ⟨fun H j ↦ (H j).2, fun H j ↦
    ⟨hw.integrable_inner_fderiv_vortex hm hh j, H j⟩⟩

end GLSolvability
