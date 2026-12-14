/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
import GLSolvability.Infra.Fourier.Lift
import GLSolvability.Mathlib.Analysis.Fourier.Circle

/-!
# The mode equations

Node F3 of `BLUEPRINT.md` ((1.23)–(1.26) of the paper). If `ψ` is `C²` on the annulus
`{x | |x| ∈ I}` (`I ⊆ (0, ∞)` open) and `reducedOp β γ ψ = g` there, then the real mode
coefficients `u = modeCoeff ψ k l` (and `modeZeroCoeff ψ` for mode `0`) solve the radial system of
F4 with right-hand side the coefficients of `g`:
`u'' + (1/r + 2β) u' − r⁻² modeCoupling k σ (γ r²) u = modeCoeff g k l`, `σ = l.sign`, with
`u' = modeCoeff (radialDeriv ψ) k l`. The instances are `L` (`β = w'/w`, `γ = w²`, via F1) and
the model operator (5.20) of the paper (`β = 1/r`, `γ = 0`).

The coefficients are differentiated under the integral sign in `r` (M4) and the angular
derivatives are integrated by parts on the circle (M4), using the polar form of `reducedOp` (F1).

## Main results

* `GLSolvability.hasDerivAt_modeCoeff_of_reducedOp`
* `GLSolvability.hasDerivAt_modeZeroCoeff_of_reducedOp`
-/

open Real Set Filter Topology MeasureTheory
open EuclideanSpace (polar)
open scoped ContDiff

noncomputable section

namespace GLSolvability

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

/-! ### Polar coordinates -/

private theorem continuous_polar₂ : Continuous (fun p : ℝ × ℝ ↦ polar p.1 p.2) := by
  change Continuous (fun p : ℝ × ℝ ↦ (!₂[p.1 * cos p.2, p.1 * sin p.2] : ℝ²))
  fun_prop

private theorem norm_polar_of_pos {r : ℝ} (hr : 0 < r) (θ : ℝ) : ‖polar r θ‖ = r :=
  (EuclideanSpace.norm_polar r θ).trans (abs_of_pos hr)

private theorem polar_add_two_pi (r θ : ℝ) : polar r (θ + 2 * π) = polar r θ := by
  simp only [EuclideanSpace.polar, cos_add_two_pi, sin_add_two_pi]

private theorem contDiff_polar_angular (r : ℝ) : ContDiff ℝ ∞ (polar r) := by
  refine contDiff_euclidean.mpr fun i ↦ ?_
  fin_cases i <;> simp [EuclideanSpace.polar] <;> fun_prop

/-- A function continuous on the annulus `{|x| ∈ I}` is continuous on each circle `r ∈ I`. -/
private theorem continuous_slice {X : Type*} [TopologicalSpace X] {h : ℝ² → X} {I : Set ℝ}
    (hI₀ : I ⊆ Ioi 0) (hh : ContinuousOn h {x | ‖x‖ ∈ I}) {r : ℝ} (hr : r ∈ I) :
    Continuous (fun θ ↦ h (polar r θ)) :=
  hh.comp_continuous (continuous_polar₂.comp (continuous_const.prodMk continuous_id))
    fun θ ↦ by
      change ‖polar r θ‖ ∈ I
      rw [norm_polar_of_pos (hI₀ hr)]
      exact hr

/-! ### Regularity of the radial derivative -/

private theorem contDiffAt_radialDeriv {ψ : ℝ² → ℂ} {x : ℝ²} (hx : x ≠ 0)
    (hψ : ContDiffAt ℝ 2 ψ x) : ContDiffAt ℝ 1 (radialDeriv ψ) x := by
  have h1 : ContDiffAt ℝ 1 (fderiv ℝ ψ) x := hψ.fderiv_right (by norm_num)
  have h2 : ContDiffAt ℝ 1 (fun y : ℝ² ↦ ‖y‖⁻¹ • y) x :=
    ((contDiffAt_norm ℝ hx).inv (norm_ne_zero_iff.mpr hx)).smul contDiffAt_id
  exact h1.clm_apply h2

private theorem continuousAt_radialDeriv {F : ℝ² → ℂ} {x : ℝ²} (hx : x ≠ 0)
    (hF : ContDiffAt ℝ 1 F x) : ContinuousAt (radialDeriv F) x := by
  have h1 : ContDiffAt ℝ 0 (fderiv ℝ F) x := hF.fderiv_right (by norm_num)
  have h2 : ContDiffAt ℝ 0 (fun y : ℝ² ↦ ‖y‖⁻¹ • y) x :=
    ((contDiffAt_norm ℝ hx).inv (norm_ne_zero_iff.mpr hx)).smul contDiffAt_id
  exact (h1.clm_apply h2).continuousAt

/-! ### Differentiation under the integral sign -/

/-- If `F` is `C¹` on the annulus `{|x| ∈ I}`, then `s ↦ ∫_{-π}^{π} P(F(s e^{iθ})) c(θ) dθ` has
derivative `∫ P(∂_r F(r e^{iθ})) c(θ) dθ` at each `r ∈ I`. -/
private theorem hasDerivAt_integral_polar {F : ℝ² → ℂ} {I : Set ℝ} (hI : IsOpen I)
    (hI₀ : I ⊆ Ioi 0) (hF : ∀ x : ℝ², ‖x‖ ∈ I → ContDiffAt ℝ 1 F x) (P : ℂ →L[ℝ] ℝ)
    {c : ℝ → ℝ} (hc : Continuous c) {r : ℝ} (hr : r ∈ I) :
    HasDerivAt (fun s ↦ ∫ θ in -π..π, P (F (polar s θ)) * c θ)
      (∫ θ in -π..π, P (radialDeriv F (polar r θ)) * c θ) r := by
  have hU : IsOpen {x : ℝ² | ‖x‖ ∈ I} := hI.preimage continuous_norm
  have hFU : ContDiffOn ℝ 1 F {x : ℝ² | ‖x‖ ∈ I} := fun x hx ↦ (hF x hx).contDiffWithinAt
  have hDF : ContinuousOn (fderiv ℝ F) {x : ℝ² | ‖x‖ ∈ I} :=
    hFU.continuousOn_fderiv_of_isOpen hU le_rfl
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hI r hr
  have hJ : Icc (r - ε / 2) (r + ε / 2) ∈ 𝓝 r := Icc_mem_nhds (by linarith) (by linarith)
  have hJI : Icc (r - ε / 2) (r + ε / 2) ⊆ I := fun s hs ↦ hball (by
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    constructor <;> linarith [hs.1, hs.2])
  let D (p : ℝ × ℝ) : ℝ := P (fderiv ℝ F (polar p.1 p.2) !₂[cos p.2, sin p.2]) * c p.2
  have hmem (s : ℝ) (hs : s ∈ I) (θ : ℝ) : ‖polar s θ‖ ∈ I := by
    rw [norm_polar_of_pos (hI₀ hs)]
    exact hs
  have hmaps : MapsTo (fun p : ℝ × ℝ ↦ polar p.1 p.2) (I ×ˢ univ) {x : ℝ² | ‖x‖ ∈ I} :=
    fun p hp ↦ hmem p.1 hp.1 p.2
  have hD : ContinuousOn D (I ×ˢ univ) := by
    have h1 : ContinuousOn (fun p : ℝ × ℝ ↦ fderiv ℝ F (polar p.1 p.2)) (I ×ˢ univ) :=
      hDF.comp continuous_polar₂.continuousOn hmaps
    have h2 : Continuous (fun p : ℝ × ℝ ↦ (!₂[cos p.2, sin p.2] : ℝ²)) := by fun_prop
    exact (P.continuous.comp_continuousOn (h1.clm_apply h2.continuousOn)).mul
      (hc.comp continuous_snd).continuousOn
  obtain ⟨B, hB⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn
    (hD.mono (show Icc (r - ε / 2) (r + ε / 2) ×ˢ Icc (-π) π ⊆ I ×ˢ univ from
      fun p hp ↦ ⟨hJI hp.1, mem_univ _⟩))
  have hslice (s : ℝ) (hs : s ∈ I) : Continuous (fun θ ↦ P (F (polar s θ)) * c θ) :=
    (P.continuous.comp (continuous_slice hI₀ hFU.continuousOn hs)).mul hc
  have hderiv (s : ℝ) (hs : s ∈ I) (θ : ℝ) :
      HasDerivAt (fun t ↦ P (F (polar t θ)) * c θ) (D (s, θ)) s := by
    have hd : DifferentiableAt ℝ F (polar s θ) :=
      (hF (polar s θ) (hmem s hs θ)).differentiableAt (by norm_num)
    exact (P.hasFDerivAt.comp_hasDerivAt s (hasDerivAt_comp_polar_radial hd)).mul_const (c θ)
  have hθ : -π ≤ π := (neg_lt_self pi_pos).le
  have hsliceD : Continuous (fun θ ↦ D (r, θ)) :=
    hD.comp_continuous (continuous_const.prodMk continuous_id) fun θ ↦ ⟨hr, mem_univ θ⟩
  have hi := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume) (a := -π) (b := π) (F := fun s θ ↦ P (F (polar s θ)) * c θ)
    (F' := fun s θ ↦ D (s, θ)) (bound := fun _ ↦ B) hJ
    (by filter_upwards [hJ] with s hs using (hslice s (hJI hs)).aestronglyMeasurable)
    ((hslice r hr).intervalIntegrable _ _) hsliceD.aestronglyMeasurable
    (ae_of_all _ fun θ hθ' s hs ↦ by
      rw [uIoc_of_le hθ] at hθ'
      exact hB (s, θ) ⟨hs, Ioc_subset_Icc_self hθ'⟩)
    intervalIntegrable_const
    (ae_of_all _ fun θ _ s hs ↦ hderiv s (hJI hs) θ)
  have hpt (θ : ℝ) : P (radialDeriv F (polar r θ)) * c θ = D (r, θ) := by
    rw [radialDeriv_polar F (hI₀ hr)]
  simp_rw [hpt]
  exact hi.2

/-! ### Integration by parts on the circle -/

private theorem integral_deriv_mul_cos {p p' : ℝ → ℝ} (hp : ∀ θ, HasDerivAt p (p' θ) θ)
    (hp' : Continuous p') (hper : p π = p (-π)) (k : ℕ) :
    ∫ θ in -π..π, p' θ * cos (k * θ) = k * ∫ θ in -π..π, p θ * sin (k * θ) := by
  have hv (θ : ℝ) : HasDerivAt (fun θ ↦ cos (k * θ)) (-(k * sin (k * θ))) θ := by
    convert ((hasDerivAt_id' θ).const_mul (k : ℝ)).cos using 1
    ring
  have h := intervalIntegral.integral_mul_deriv_eq_deriv_mul (a := -π) (b := π)
    (fun θ _ ↦ hp θ) (fun θ _ ↦ hv θ) (hp'.intervalIntegrable _ _)
    ((by fun_prop : Continuous fun θ : ℝ ↦ -(k * sin (k * θ))).intervalIntegrable _ _)
  have hcos : cos (k * -π) = cos (k * π) := by rw [mul_neg, cos_neg]
  rw [hper, hcos, sub_self, zero_sub] at h
  have hl : ∫ θ in -π..π, p θ * -(k * sin (k * θ)) =
      -(k * ∫ θ in -π..π, p θ * sin (k * θ)) := by
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_neg]
    congr 1
    ext θ
    ring
  rw [hl] at h
  linarith

private theorem integral_deriv_mul_sin {p p' : ℝ → ℝ} (hp : ∀ θ, HasDerivAt p (p' θ) θ)
    (hp' : Continuous p') (k : ℕ) :
    ∫ θ in -π..π, p' θ * sin (k * θ) = -(k * ∫ θ in -π..π, p θ * cos (k * θ)) := by
  have hv (θ : ℝ) : HasDerivAt (fun θ ↦ sin (k * θ)) (k * cos (k * θ)) θ := by
    convert ((hasDerivAt_id' θ).const_mul (k : ℝ)).sin using 1
    ring
  have h := intervalIntegral.integral_mul_deriv_eq_deriv_mul (a := -π) (b := π)
    (fun θ _ ↦ hp θ) (fun θ _ ↦ hv θ) (hp'.intervalIntegrable _ _)
    ((by fun_prop : Continuous fun θ : ℝ ↦ (k : ℝ) * cos (k * θ)).intervalIntegrable _ _)
  have hs1 : sin (k * π) = 0 := sin_nat_mul_pi k
  have hs2 : sin (k * -π) = 0 := by rw [mul_neg, sin_neg, hs1, neg_zero]
  rw [hs1, hs2, mul_zero, mul_zero, sub_zero, zero_sub] at h
  have hl : ∫ θ in -π..π, p θ * (k * cos (k * θ)) = k * ∫ θ in -π..π, p θ * cos (k * θ) := by
    rw [← intervalIntegral.integral_const_mul]
    congr 1
    ext θ
    ring
  rw [hl] at h
  linarith

/-- Integration by parts against `cos kθ`, `sin kθ` and `1` for a `C²` periodic `f`. -/
private theorem integral_angular {f : ℝ → ℂ} (hf : ContDiff ℝ 2 f)
    (hper : ∀ θ, f (θ + 2 * π) = f θ) (P : ℂ →L[ℝ] ℝ) (k : ℕ) :
    (∫ θ in -π..π, P (deriv f θ) * cos (k * θ) = k * ∫ θ in -π..π, P (f θ) * sin (k * θ)) ∧
    (∫ θ in -π..π, P (deriv f θ) * sin (k * θ) = -(k * ∫ θ in -π..π, P (f θ) * cos (k * θ))) ∧
    (∫ θ in -π..π, P (deriv (deriv f) θ) * cos (k * θ) =
      -(k ^ 2 * ∫ θ in -π..π, P (f θ) * cos (k * θ))) ∧
    (∫ θ in -π..π, P (deriv (deriv f) θ) * sin (k * θ) =
      -(k ^ 2 * ∫ θ in -π..π, P (f θ) * sin (k * θ))) ∧
    (∫ θ in -π..π, P (deriv f θ) = 0) ∧ (∫ θ in -π..π, P (deriv (deriv f) θ) = 0) := by
  have hd1 (θ : ℝ) : HasDerivAt f (deriv f θ) θ :=
    ((hf.differentiable (by norm_num)) θ).hasDerivAt
  have hd2 (θ : ℝ) : HasDerivAt (deriv f) (deriv (deriv f) θ) θ :=
    (hf.differentiable_deriv_two θ).hasDerivAt
  have hc1 : Continuous (deriv f) := hf.continuous_deriv (by norm_num)
  have hf1 : ContDiff ℝ 1 (deriv f) := hf.deriv'
  have hc2 : Continuous (deriv (deriv f)) := hf1.continuous_deriv_one
  have hp0 : f π = f (-π) := by
    have := hper (-π)
    rwa [show -π + 2 * π = π by ring] at this
  have hp1 : deriv f π = deriv f (-π) := by
    have h := deriv_comp_add_const f (2 * π) (-π)
    rw [show (fun x ↦ f (x + 2 * π)) = f from funext hper, show -π + 2 * π = π by ring] at h
    exact h.symm
  have e0 (θ : ℝ) : HasDerivAt (fun θ ↦ P (f θ)) (P (deriv f θ)) θ :=
    P.hasFDerivAt.comp_hasDerivAt θ (hd1 θ)
  have e1 (θ : ℝ) : HasDerivAt (fun θ ↦ P (deriv f θ)) (P (deriv (deriv f) θ)) θ :=
    P.hasFDerivAt.comp_hasDerivAt θ (hd2 θ)
  have c1 : Continuous (fun θ ↦ P (deriv f θ)) := P.continuous.comp hc1
  have c2 : Continuous (fun θ ↦ P (deriv (deriv f) θ)) := P.continuous.comp hc2
  have q0 : P (f π) = P (f (-π)) := by rw [hp0]
  have q1 : P (deriv f π) = P (deriv f (-π)) := by rw [hp1]
  refine ⟨integral_deriv_mul_cos e0 c1 q0 k, integral_deriv_mul_sin e0 c1 k, ?_, ?_, ?_, ?_⟩
  · rw [integral_deriv_mul_cos e1 c2 q1 k, integral_deriv_mul_sin e0 c1 k]
    ring
  · rw [integral_deriv_mul_sin e1 c2 k, integral_deriv_mul_cos e0 c1 q0 k]
    ring
  · rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun θ _ ↦ e0 θ)
      (c1.intervalIntegrable _ _), q0, sub_self]
  · rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun θ _ ↦ e1 θ)
      (c2.intervalIntegrable _ _), q1, sub_self]

/-! ### Linearity of the integral -/

private theorem integral_lin5 {h₀ h₁ h₂ h₃ h₄ h₅ : ℝ → ℝ} (c₁ : Continuous h₁)
    (c₂ : Continuous h₂) (c₃ : Continuous h₃) (c₄ : Continuous h₄) (c₅ : Continuous h₅)
    (a₁ a₂ a₃ a₄ a₅ : ℝ)
    (h : ∀ θ, h₀ θ = a₁ * h₁ θ + a₂ * h₂ θ + a₃ * h₃ θ + a₄ * h₄ θ + a₅ * h₅ θ) :
    ∫ θ in -π..π, h₀ θ = a₁ * (∫ θ in -π..π, h₁ θ) + a₂ * (∫ θ in -π..π, h₂ θ) +
      a₃ * (∫ θ in -π..π, h₃ θ) + a₄ * (∫ θ in -π..π, h₄ θ) + a₅ * (∫ θ in -π..π, h₅ θ) := by
  have i {u : ℝ → ℝ} (hu : Continuous u) (a : ℝ) :
      IntervalIntegrable (fun θ ↦ a * u θ) volume (-π) π :=
    (continuous_const.mul hu).intervalIntegrable _ _
  rw [intervalIntegral.integral_congr (fun θ _ ↦ h θ),
    intervalIntegral.integral_add
      ((((i c₁ a₁).add (i c₂ a₂)).add (i c₃ a₃)).add (i c₄ a₄)) (i c₅ a₅),
    intervalIntegral.integral_add (((i c₁ a₁).add (i c₂ a₂)).add (i c₃ a₃)) (i c₄ a₄),
    intervalIntegral.integral_add ((i c₁ a₁).add (i c₂ a₂)) (i c₃ a₃),
    intervalIntegral.integral_add (i c₁ a₁) (i c₂ a₂)]
  simp only [intervalIntegral.integral_const_mul]

/-! ### The radial equations integrated against a continuous weight -/

/-- The real and imaginary parts of `ψ` and `∂_rψ` on circles, integrated against a continuous
weight `c`, are differentiable in `r`; the second derivative is computed with the polar form of
`reducedOp` (F1). -/
private theorem hasDerivAt_weighted_polarIntegrals {β γ : ℝ → ℝ} {ψ g : ℝ² → ℂ} {I : Set ℝ}
    (hI : IsOpen I) (hI₀ : I ⊆ Ioi 0) (hψ : ∀ x : ℝ², ‖x‖ ∈ I → ContDiffAt ℝ 2 ψ x)
    (heq : ∀ x : ℝ², ‖x‖ ∈ I → reducedOp β γ ψ x = g x) {c : ℝ → ℝ} (hc : Continuous c)
    {r : ℝ} (hr : r ∈ I) :
    HasDerivAt (fun s ↦ ∫ θ in -π..π, (ψ (polar s θ)).re * c θ)
        (∫ θ in -π..π, (radialDeriv ψ (polar r θ)).re * c θ) r ∧
    HasDerivAt (fun s ↦ ∫ θ in -π..π, (ψ (polar s θ)).im * c θ)
        (∫ θ in -π..π, (radialDeriv ψ (polar r θ)).im * c θ) r ∧
    HasDerivAt (fun s ↦ ∫ θ in -π..π, (radialDeriv ψ (polar s θ)).re * c θ)
        ((∫ θ in -π..π, (g (polar r θ)).re * c θ)
          - (r⁻¹ + 2 * β r) * (∫ θ in -π..π, (radialDeriv ψ (polar r θ)).re * c θ)
          - (r ^ 2)⁻¹ * (∫ θ in -π..π, (deriv (deriv fun φ ↦ ψ (polar r φ)) θ).re * c θ)
          + 2 * (r ^ 2)⁻¹ * (∫ θ in -π..π, (deriv (fun φ ↦ ψ (polar r φ)) θ).im * c θ)) r ∧
    HasDerivAt (fun s ↦ ∫ θ in -π..π, (radialDeriv ψ (polar s θ)).im * c θ)
        ((∫ θ in -π..π, (g (polar r θ)).im * c θ)
          - (r⁻¹ + 2 * β r) * (∫ θ in -π..π, (radialDeriv ψ (polar r θ)).im * c θ)
          - (r ^ 2)⁻¹ * (∫ θ in -π..π, (deriv (deriv fun φ ↦ ψ (polar r φ)) θ).im * c θ)
          - 2 * (r ^ 2)⁻¹ * (∫ θ in -π..π, (deriv (fun φ ↦ ψ (polar r φ)) θ).re * c θ)
          + 2 * γ r * (∫ θ in -π..π, (ψ (polar r θ)).im * c θ)) r := by
  have hr0 : 0 < r := hI₀ hr
  have hψ1 : ∀ x : ℝ², ‖x‖ ∈ I → ContDiffAt ℝ 1 ψ x := fun x hx ↦
    (hψ x hx).of_le (by norm_num)
  have hR1 : ∀ x : ℝ², ‖x‖ ∈ I → ContDiffAt ℝ 1 (radialDeriv ψ) x := fun x hx ↦
    contDiffAt_radialDeriv (norm_pos_iff.mp (hI₀ hx)) (hψ x hx)
  have hmem (s : ℝ) (hs : s ∈ I) (θ : ℝ) : ‖polar s θ‖ ∈ I := by
    rw [norm_polar_of_pos (hI₀ hs)]
    exact hs
  have dRe := hasDerivAt_integral_polar hI hI₀ hψ1 Complex.reCLM hc hr
  have dIm := hasDerivAt_integral_polar hI hI₀ hψ1 Complex.imCLM hc hr
  have dRRe := hasDerivAt_integral_polar hI hI₀ hR1 Complex.reCLM hc hr
  have dRIm := hasDerivAt_integral_polar hI hI₀ hR1 Complex.imCLM hc hr
  simp only [Complex.reCLM_apply, Complex.imCLM_apply] at dRe dIm dRRe dRIm
  -- the angular slice `f(φ) = ψ(r e^{iφ})`
  have hf : ContDiff ℝ 2 (fun φ ↦ ψ (polar r φ)) :=
    contDiff_iff_contDiffAt.mpr fun φ ↦ (hψ _ (hmem r hr φ)).comp φ
      ((contDiff_polar_angular r).contDiffAt.of_le (WithTop.coe_le_coe.mpr le_top))
  have hc0 : Continuous (fun φ ↦ ψ (polar r φ)) := hf.continuous
  have hc1 : Continuous (deriv fun φ ↦ ψ (polar r φ)) := hf.continuous_deriv (by norm_num)
  have hc2 : Continuous (deriv (deriv fun φ ↦ ψ (polar r φ))) :=
    (hf.deriv' : ContDiff ℝ 1 _).continuous_deriv_one
  -- the radial slices
  have hQ1c : Continuous (fun θ ↦ radialDeriv ψ (polar r θ)) :=
    continuous_slice hI₀ (fun x hx ↦ (hR1 x hx).continuousAt.continuousWithinAt) hr
  have hQ2c : Continuous (fun θ ↦ radialDeriv (radialDeriv ψ) (polar r θ)) :=
    continuous_slice hI₀ (fun x hx ↦ (continuousAt_radialDeriv (norm_pos_iff.mp (hI₀ hx))
      (hR1 x hx)).continuousWithinAt) hr
  have hdiff (s : ℝ) (hs : s ∈ I) (θ : ℝ) : DifferentiableAt ℝ ψ (polar s θ) :=
    (hψ1 _ (hmem s hs θ)).differentiableAt (by norm_num)
  have hQ1 (s : ℝ) (hs : s ∈ I) (θ : ℝ) :
      radialDeriv ψ (polar s θ) = deriv (fun t ↦ ψ (polar t θ)) s := by
    rw [radialDeriv_polar ψ (hI₀ hs), (hasDerivAt_comp_polar_radial (hdiff s hs θ)).deriv]
  have hQ2 (θ : ℝ) :
      radialDeriv (radialDeriv ψ) (polar r θ) = deriv (deriv fun s ↦ ψ (polar s θ)) r := by
    have hev : (fun s ↦ radialDeriv ψ (polar s θ)) =ᶠ[𝓝 r] deriv (fun s ↦ ψ (polar s θ)) := by
      filter_upwards [hI.mem_nhds hr] with s hs using hQ1 s hs θ
    rw [← hev.deriv_eq, radialDeriv_polar _ hr0,
      (hasDerivAt_comp_polar_radial
        ((hR1 _ (hmem r hr θ)).differentiableAt (by norm_num))).deriv]
  -- the equation on the circle (F1)
  have hcirc (θ : ℝ) : radialDeriv (radialDeriv ψ) (polar r θ) =
      g (polar r θ) - ((r⁻¹ + 2 * β r : ℝ) : ℂ) * radialDeriv ψ (polar r θ)
        - (((r ^ 2)⁻¹ : ℝ) : ℂ) * deriv (deriv fun φ ↦ ψ (polar r φ)) θ
        - 2 * Complex.I * (((r ^ 2)⁻¹ : ℝ) : ℂ) * deriv (fun φ ↦ ψ (polar r φ)) θ
        + 2 * Complex.I * (γ r : ℂ) * ((ψ (polar r θ)).im : ℂ) := by
    have h := reducedOp_polar β γ hr0 (hψ _ (hmem r hr θ))
    rw [heq _ (hmem r hr θ)] at h
    rw [hQ2, hQ1 r hr, h]
    ring
  have hGc : Continuous (fun θ ↦ g (polar r θ)) := by
    have he : (fun θ ↦ g (polar r θ)) = fun θ ↦ radialDeriv (radialDeriv ψ) (polar r θ)
        + ((r⁻¹ + 2 * β r : ℝ) : ℂ) * radialDeriv ψ (polar r θ)
        + (((r ^ 2)⁻¹ : ℝ) : ℂ) * deriv (deriv fun φ ↦ ψ (polar r φ)) θ
        + 2 * Complex.I * (((r ^ 2)⁻¹ : ℝ) : ℂ) * deriv (fun φ ↦ ψ (polar r φ)) θ
        - 2 * Complex.I * (γ r : ℂ) * ((ψ (polar r θ)).im : ℂ) := by
      funext θ
      rw [hcirc θ]
      ring
    rw [he]
    have him : Continuous fun θ ↦ (((ψ (polar r θ)).im : ℝ) : ℂ) :=
      Complex.continuous_ofReal.comp (Complex.continuous_im.comp hc0)
    exact ((((hQ2c.add (continuous_const.mul hQ1c)).add (continuous_const.mul hc2)).add
      (continuous_const.mul hc1)).sub (continuous_const.mul him))
  have cre {u : ℝ → ℂ} (hu : Continuous u) : Continuous fun θ ↦ (u θ).re * c θ :=
    (Complex.continuous_re.comp hu).mul hc
  have cim {u : ℝ → ℂ} (hu : Continuous u) : Continuous fun θ ↦ (u θ).im * c θ :=
    (Complex.continuous_im.comp hu).mul hc
  refine ⟨dRe, dIm, ?_, ?_⟩
  · have hlin := integral_lin5 (h₀ := fun θ ↦ (radialDeriv (radialDeriv ψ) (polar r θ)).re * c θ)
      (cre hGc) (cre hQ1c) (cre hc2) (cim hc1) (cim hc0) 1 (-(r⁻¹ + 2 * β r)) (-(r ^ 2)⁻¹)
      (2 * (r ^ 2)⁻¹) 0 (fun θ ↦ by
        simp only [hcirc θ, Complex.sub_re, Complex.add_re, Complex.mul_re, Complex.mul_im,
          Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.re_ofNat,
          Complex.im_ofNat]
        ring)
    rw [hlin] at dRRe
    convert dRRe using 1
    ring
  · have hlin := integral_lin5 (h₀ := fun θ ↦ (radialDeriv (radialDeriv ψ) (polar r θ)).im * c θ)
      (cim hGc) (cim hQ1c) (cim hc2) (cre hc1) (cim hc0) 1 (-(r⁻¹ + 2 * β r)) (-(r ^ 2)⁻¹)
      (-(2 * (r ^ 2)⁻¹)) (2 * γ r) (fun θ ↦ by
        simp only [hcirc θ, Complex.sub_im, Complex.add_im, Complex.mul_re, Complex.mul_im,
          Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.re_ofNat,
          Complex.im_ofNat]
        ring)
    rw [hlin] at dRIm
    convert dRIm using 1
    ring

/-! ### The mode equations -/

/-- `(r²)⁻¹ M v` in coordinates, with the `γ r²` entry simplified. -/
private theorem smul_modeCoupling_apply (k : ℕ) (σ g : ℝ) {r : ℝ} (hr : r ≠ 0) (v : ℝ²) :
    (r ^ 2)⁻¹ • modeCoupling k σ (g * r ^ 2) v =
      !₂[(r ^ 2)⁻¹ * ((k : ℝ) ^ 2 * v 0 + 2 * σ * k * v 1),
        (r ^ 2)⁻¹ * (2 * σ * k * v 0 + (k : ℝ) ^ 2 * v 1) + 2 * g * v 1] := by
  rw [modeCoupling_apply]
  ext i
  fin_cases i
  · simp
  · simp
    field_simp
    ring

/-- **The mode equations** (blueprint F3, (1.23)–(1.24) of the paper). Let `I ⊆ (0, ∞)` be open,
`ψ` be `C²` near every `x` with `|x| ∈ I`, and `reducedOp β γ ψ = g` there. Then for every
`k` and type `l`, `u = modeCoeff ψ k l` has derivative `u' = modeCoeff (radialDeriv ψ) k l`, and
`u'' = modeCoeff g k l − (1/r + 2β) u' + r⁻² modeCoupling k σ (γ r²) u` on `I` (`σ = l.sign`). -/
theorem hasDerivAt_modeCoeff_of_reducedOp {β γ : ℝ → ℝ} {ψ g : ℝ² → ℂ} {I : Set ℝ}
    (hI : IsOpen I) (hI₀ : I ⊆ Ioi 0) (hψ : ∀ x : ℝ², ‖x‖ ∈ I → ContDiffAt ℝ 2 ψ x)
    (heq : ∀ x : ℝ², ‖x‖ ∈ I → reducedOp β γ ψ x = g x) (k : ℕ) (l : ModeType) {r : ℝ}
    (hr : r ∈ I) :
    HasDerivAt (modeCoeff ψ k l) (modeCoeff (radialDeriv ψ) k l r) r ∧
      HasDerivAt (modeCoeff (radialDeriv ψ) k l)
        (modeCoeff g k l r - (r⁻¹ + 2 * β r) • modeCoeff (radialDeriv ψ) k l r +
          (r ^ 2)⁻¹ • modeCoupling k l.sign (γ r * r ^ 2) (modeCoeff ψ k l r)) r := by
  have hr0 : 0 < r := hI₀ hr
  have hcos : Continuous fun θ : ℝ ↦ cos (k * θ) := by fun_prop
  have hsin : Continuous fun θ : ℝ ↦ sin (k * θ) := by fun_prop
  obtain ⟨cRe, cIm, cRRe, cRIm⟩ := hasDerivAt_weighted_polarIntegrals hI hI₀ hψ heq hcos hr
  obtain ⟨sRe, sIm, sRRe, sRIm⟩ := hasDerivAt_weighted_polarIntegrals hI hI₀ hψ heq hsin hr
  have hf : ContDiff ℝ 2 (fun φ ↦ ψ (polar r φ)) :=
    contDiff_iff_contDiffAt.mpr fun φ ↦ (hψ _ (by rw [norm_polar_of_pos hr0]; exact hr)).comp φ
      ((contDiff_polar_angular r).contDiffAt.of_le (WithTop.coe_le_coe.mpr le_top))
  have hper (θ : ℝ) : ψ (polar r (θ + 2 * π)) = ψ (polar r θ) := by rw [polar_add_two_pi]
  obtain ⟨re1c, re1s, re2c, re2s, -, -⟩ := integral_angular hf hper Complex.reCLM k
  obtain ⟨im1c, im1s, im2c, im2s, -, -⟩ := integral_angular hf hper Complex.imCLM k
  simp only [Complex.reCLM_apply, Complex.imCLM_apply] at re1c re1s re2c re2s im1c im1s im2c im2s
  cases l
  · have h1 := hasDerivAt_euclidean_pair (cRe.const_mul π⁻¹) (sIm.const_mul π⁻¹)
    have h2 := hasDerivAt_euclidean_pair (cRRe.const_mul π⁻¹) (sRIm.const_mul π⁻¹)
    refine ⟨h1, h2.congr_deriv ?_⟩
    rw [smul_modeCoupling_apply _ _ _ hr0.ne']
    ext i
    fin_cases i
    · simp [modeCoeff, ModeType.sign]
      linear_combination (-π⁻¹ * (r ^ 2)⁻¹) * re2c + (2 * π⁻¹ * (r ^ 2)⁻¹) * im1c
    · simp [modeCoeff, ModeType.sign]
      linear_combination (-π⁻¹ * (r ^ 2)⁻¹) * im2s + (-2 * π⁻¹ * (r ^ 2)⁻¹) * re1s
  · have h1 := hasDerivAt_euclidean_pair (sRe.const_mul π⁻¹) (cIm.const_mul π⁻¹)
    have h2 := hasDerivAt_euclidean_pair (sRRe.const_mul π⁻¹) (cRIm.const_mul π⁻¹)
    refine ⟨h1, h2.congr_deriv ?_⟩
    rw [smul_modeCoupling_apply _ _ _ hr0.ne']
    ext i
    fin_cases i
    · simp [modeCoeff, ModeType.sign]
      linear_combination (-π⁻¹ * (r ^ 2)⁻¹) * re2s + (2 * π⁻¹ * (r ^ 2)⁻¹) * im1s
    · simp [modeCoeff, ModeType.sign]
      linear_combination (-π⁻¹ * (r ^ 2)⁻¹) * im2c + (-2 * π⁻¹ * (r ^ 2)⁻¹) * re1c

/-- **The mode-`0` equations** (blueprint F3, (1.25)–(1.26) of the paper). As
`hasDerivAt_modeCoeff_of_reducedOp`, for `u = modeZeroCoeff ψ` and the system with `k = 0`. -/
theorem hasDerivAt_modeZeroCoeff_of_reducedOp {β γ : ℝ → ℝ} {ψ g : ℝ² → ℂ} {I : Set ℝ}
    (hI : IsOpen I) (hI₀ : I ⊆ Ioi 0) (hψ : ∀ x : ℝ², ‖x‖ ∈ I → ContDiffAt ℝ 2 ψ x)
    (heq : ∀ x : ℝ², ‖x‖ ∈ I → reducedOp β γ ψ x = g x) {r : ℝ} (hr : r ∈ I) :
    HasDerivAt (modeZeroCoeff ψ) (modeZeroCoeff (radialDeriv ψ) r) r ∧
      HasDerivAt (modeZeroCoeff (radialDeriv ψ))
        (modeZeroCoeff g r - (r⁻¹ + 2 * β r) • modeZeroCoeff (radialDeriv ψ) r +
          (r ^ 2)⁻¹ • modeCoupling 0 1 (γ r * r ^ 2) (modeZeroCoeff ψ r)) r := by
  have hr0 : 0 < r := hI₀ hr
  obtain ⟨dRe, dIm, dRRe, dRIm⟩ :=
    hasDerivAt_weighted_polarIntegrals hI hI₀ hψ heq (c := fun _ ↦ 1) continuous_const hr
  simp only [mul_one] at dRe dIm dRRe dRIm
  have hf : ContDiff ℝ 2 (fun φ ↦ ψ (polar r φ)) :=
    contDiff_iff_contDiffAt.mpr fun φ ↦ (hψ _ (by rw [norm_polar_of_pos hr0]; exact hr)).comp φ
      ((contDiff_polar_angular r).contDiffAt.of_le (WithTop.coe_le_coe.mpr le_top))
  have hper (θ : ℝ) : ψ (polar r (θ + 2 * π)) = ψ (polar r θ) := by rw [polar_add_two_pi]
  obtain ⟨-, -, -, -, re1, re2⟩ := integral_angular hf hper Complex.reCLM 0
  obtain ⟨-, -, -, -, im1, im2⟩ := integral_angular hf hper Complex.imCLM 0
  simp only [Complex.reCLM_apply, Complex.imCLM_apply] at re1 re2 im1 im2
  have h1 := hasDerivAt_euclidean_pair (dRe.const_mul (2 * π)⁻¹) (dIm.const_mul (2 * π)⁻¹)
  have h2 := hasDerivAt_euclidean_pair (dRRe.const_mul (2 * π)⁻¹) (dRIm.const_mul (2 * π)⁻¹)
  refine ⟨h1, h2.congr_deriv ?_⟩
  rw [smul_modeCoupling_apply _ _ _ hr0.ne']
  ext i
  fin_cases i
  · simp [modeZeroCoeff, re1, re2, im1, im2]
    ring
  · simp [modeZeroCoeff, re1, re2, im1, im2]
    ring

end GLSolvability
