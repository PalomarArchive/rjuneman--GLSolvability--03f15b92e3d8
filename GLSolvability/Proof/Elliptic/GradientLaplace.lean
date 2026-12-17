/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GLSolvability.Preliminaries.Analysis.InnerProductSpace.Harmonic.Weyl
public import GLSolvability.Preliminaries.Analysis.InnerProductSpace.LogPotentialLaplacian
public import GLSolvability.Preliminaries.Analysis.InnerProductSpace.GreenIdentity
public import GLSolvability.Preliminaries.Analysis.InnerProductSpace.Laplacian

/-!
# Interior gradient bound for the Poisson equation

Node E1 of `BLUEPRINT.md`: if `u` is `C²` on the disc `B(x, ρ)` in `ℝ²` with `|u| ≤ U` and
`|Δu| ≤ G` there, then `|∇u(x)| ≤ C (U/ρ + ρ G)` with an absolute constant `C`.

The proof treats `ρ = 1`, `x = 0` and rescales. On `B_{1/2}`, `u - N[Δu · 1_{B_{1/2}}]` is
distributionally harmonic (M9), hence harmonic (M11, Weyl's lemma); M13 bounds its gradient and
M9 bounds the potential and its gradient.

## Main results

* `GLSolvability.gradient_le_of_laplacian`
-/

@[expose] public section

open Metric Set Filter MeasureTheory InnerProductSpace Function
open scoped Laplacian Topology ContDiff

namespace GLSolvability

noncomputable section

private abbrev Plane := EuclideanSpace ℝ (Fin 2)

/-- Green's identity and integrability for test functions supported in the half-radius ball. -/
private theorem integral_mul_laplacian_local {u η : Plane → ℝ}
    (hu : ∀ x ∈ ball 0 1, ContDiffAt ℝ 2 u x) (hη : ContDiff ℝ 2 η)
    (hηc : HasCompactSupport η) (hηs : tsupport η ⊆ ball 0 (1 / 2)) :
    Integrable (fun x ↦ u x * Δ η x) ∧ (∫ x, u x * Δ η x) = ∫ x, Δ u x * η x := by
  have hsub : tsupport η ⊆ ball (0 : Plane) 1 :=
    hηs.trans (ball_subset_ball (by norm_num))
  have hcont : ContinuousOn u (tsupport η) := fun x hx =>
    (hu x (hsub hx)).continuousAt.continuousWithinAt
  have hint : IntegrableOn (fun x => u x * Δ η x) (tsupport η) :=
    (hcont.mul hη.continuous_laplacian.continuousOn).integrableOn_compact hηc
  refine ⟨(integrableOn_iff_integrable_of_support_subset ?_).mp hint,
    integral_mul_laplacian_eq_integral_laplacian_mul isOpen_ball hu hη hηc hsub⟩
  exact (support_mul_subset_right _ _).trans (support_laplacian_subset_tsupport η)

/-- The unit-disc estimate follows by subtracting a logarithmic potential. -/
private theorem gradient_le_unit :
    ∃ C : ℝ, ∀ (u : Plane → ℝ) (U G : ℝ),
      (∀ y ∈ ball 0 1, ContDiffAt ℝ 2 u y) → (∀ y ∈ ball 0 1, |u y| ≤ U) →
      (∀ y ∈ ball 0 1, |Δ u y| ≤ G) → ‖gradient u 0‖ ≤ C * (U + G) := by
  obtain ⟨C₁, hb⟩ := exists_bound_logPotential (1 / 2)
  let A := max C₁ 0
  have hA : 0 ≤ A := le_max_right _ _
  refine ⟨4 + 5 * A, fun u U G hu hU hG ↦ ?_⟩
  let S := ball (0 : Plane) (1 / 2)
  have hS : S ⊆ ball 0 1 := ball_subset_ball (by norm_num)
  have hzero : (0 : Plane) ∈ S := mem_ball_self (by norm_num)
  have hU₀ := (abs_nonneg (u 0)).trans (hU 0 (hS hzero))
  have hG₀ := (abs_nonneg (Δ u 0)).trans (hG 0 (hS hzero))
  let f := S.indicator (Δ u)
  have hf : AEStronglyMeasurable f volume := by
    have hh : AEStronglyMeasurable (Δ u) (volume.restrict S) :=
      ((continuousOn_laplacian_of_contDiffAt hu).mono hS).aestronglyMeasurable measurableSet_ball
    exact (aestronglyMeasurable_indicator_iff measurableSet_ball).mpr hh
  have hF (y : Plane) : |f y| ≤ G := by
    by_cases hy : y ∈ S
    · simpa only [f, indicator_of_mem hy] using hG y (hS hy)
    · simpa only [f, indicator_of_notMem hy, abs_zero] using hG₀
  have hfs : support f ⊆ closedBall 0 (1 / 2) :=
    support_indicator_subset.trans ball_subset_closedBall
  let P := logPotential f
  let v (y : Plane) := u y - P y
  have hPc : ContDiff ℝ 1 P := contDiff_logPotential hf hF hfs
  have hv : ContinuousOn v S :=
    (show ContinuousOn u S from fun y hy ↦ (hu y (hS hy)).continuousAt.continuousWithinAt).sub
      hPc.continuous.continuousOn
  have hweak (η : Plane → ℝ) (hη : ContDiff ℝ ∞ η) (hηc : HasCompactSupport η)
      (hηs : tsupport η ⊆ S) : ∫ y, v y * Δ η y = 0 := by
    have hη₂ : ContDiff ℝ 2 η := hη.of_le (by decide)
    have hΔc : HasCompactSupport (Δ η) :=
      HasCompactSupport.of_support_subset_isCompact hηc.isCompact
        (support_laplacian_subset_tsupport η)
    have ⟨huI, hgreen⟩ := integral_mul_laplacian_local hu hη₂ hηc hηs
    have hΔ : Continuous (Δ η) :=
      hη₂.continuous_laplacian
    have hPI : Integrable (fun y ↦ P y * Δ η y) :=
      (hPc.continuous.mul hΔ).integrable_of_hasCompactSupport hΔc.mul_left
    have hsource : (∫ y, Δ u y * η y) = ∫ y, f y * η y := by
      apply integral_congr_ae
      refine Eventually.of_forall fun y ↦ ?_
      by_cases hy : y ∈ S
      · simp [f, hy]
      · simp [image_eq_zero_of_notMem_tsupport (fun hm ↦ hy (hηs hm))]
    simp_rw [v, sub_mul]
    rw [integral_sub huI hPI, hgreen, hsource]
    change (∫ y, f y * η y) - (∫ y, logPotential f y * Δ η y) = 0
    rw [integral_logPotential_mul_laplacian hf hF hfs hη₂ hηc, sub_self]
  obtain ⟨H, hHd, hH, hHae⟩ := exists_harmonicOnNhd_ae_eq_of_integral_mul_laplacian_eq_zero
    isOpen_ball (hv.locallyIntegrableOn measurableSet_ball) hweak
  have hEq : EqOn v H S := Measure.eqOn_open_of_ae_eq
    ((ae_restrict_iff' measurableSet_ball).mpr hHae) isOpen_ball hv hHd.continuousOn
  have hPbound (y : Plane) (hy : y ∈ S) : |P y| ≤ A * G ∧ ‖logPotentialGrad f y‖ ≤ A * G := by
    have hy' : y ∈ ball 0 (2 * (1 / 2 : ℝ)) := by
      rw [show (2 * (1 / 2 : ℝ)) = 1 by norm_num]
      exact hS hy
    have hh := hb f G hf hF hfs y hy'
    have hle := mul_le_mul_of_nonneg_right (le_max_left C₁ 0) hG₀
    exact ⟨hh.1.trans hle, hh.2.trans hle⟩
  have hHbound (y : Plane) (hy : y ∈ S) : |H y| ≤ U + A * G := by
    rw [← hEq hy]
    exact (abs_sub _ _).trans (add_le_add (hU y (hS hy)) (hPbound y hy).1)
  have hgradH := norm_gradient_le_of_harmonicOnNhd (by norm_num : (0 : ℝ) < 1 / 2) hH hHbound
  have hsum : u =ᶠ[𝓝 (0 : Plane)] H + P := by
    filter_upwards [isOpen_ball.mem_nhds hzero] with y hy
    have hh := hEq hy
    change u y - P y = H y at hh
    exact sub_eq_iff_eq_add.mp hh
  have hHd₀ := ((hHd.contDiffAt (isOpen_ball.mem_nhds hzero)).differentiableAt
    (by norm_num)).hasGradientAt
  have hp := hasGradientAt_logPotential hf hF hfs (0 : Plane)
  have hsumGrad : HasGradientAt (H + P) (gradient H 0 + logPotentialGrad f 0) 0 :=
    hasGradientAt_iff_hasFDerivAt.mpr (by
      rw [map_add]
      exact hHd₀.hasFDerivAt.add hp.hasFDerivAt)
  rw [hsum.gradient_eq, hsumGrad.gradient]
  have hI := (norm_add_le (gradient H 0) (logPotentialGrad f 0)).trans
    (add_le_add hgradH (hPbound 0 hzero).2)
  nlinarith only [hI, mul_nonneg hA hU₀, mul_nonneg hA hG₀, hG₀]

/-- **Interior gradient bound for the Poisson equation** (blueprint E1): there is an absolute
constant `C` such that if `u` is `C²` on `B(x, ρ)` with `|u| ≤ U` and `|Δu| ≤ G` there, then
`|∇u(x)| ≤ C (U/ρ + ρ G)`. -/
theorem gradient_le_of_laplacian :
    ∃ C : ℝ, ∀ (u : EuclideanSpace ℝ (Fin 2) → ℝ) (x : EuclideanSpace ℝ (Fin 2)) (ρ U G : ℝ),
      0 < ρ → (∀ y ∈ ball x ρ, ContDiffAt ℝ 2 u y) → (∀ y ∈ ball x ρ, |u y| ≤ U) →
      (∀ y ∈ ball x ρ, |Δ u y| ≤ G) → ‖gradient u x‖ ≤ C * (U / ρ + ρ * G) := by
  obtain ⟨C, hC⟩ := gradient_le_unit
  refine ⟨C, fun u x ρ U G hρ hu hU hG ↦ ?_⟩
  let p (z : Plane) := x + ρ • z
  let w := u ∘ p
  have hp : ContDiff ℝ 2 p := by dsimp [p]; fun_prop
  have hm (y : Plane) (hy : y ∈ ball 0 1) : p y ∈ ball x ρ := by
    have hh := mem_ball_zero_iff.mp hy
    rw [mem_ball, dist_eq_norm, show p y - x = ρ • y by dsimp [p]; abel,
      norm_smul, Real.norm_of_nonneg hρ.le]
    exact mul_lt_of_lt_one_right hρ hh
  have he := hC w U (ρ ^ 2 * G)
    (fun y hy ↦ (hu (p y) (hm y hy)).comp y hp.contDiffAt)
    (fun y hy ↦ hU (p y) (hm y hy))
    (fun y hy ↦ by
      change |Δ (fun z ↦ u (x + ρ • z)) y| ≤ _
      rw [laplacian_comp_add_smul u x ρ y, smul_eq_mul, abs_mul, abs_of_nonneg (sq_nonneg _)]
      exact mul_le_mul_of_nonneg_left (hG (p y) (hm y hy)) (sq_nonneg _))
  have hp' : HasFDerivAt p (ρ • ContinuousLinearMap.id ℝ Plane) 0 := by
    have h := ((ContinuousLinearMap.id ℝ Plane).hasFDerivAt (x := (0 : Plane))).const_smul ρ
    exact h.const_add x
  have hp₀ : p 0 = x := by simp [p]
  have hD := ((hu x (mem_ball_self hρ)).differentiableAt (by norm_num)).hasFDerivAt
  have hD' : HasFDerivAt u (fderiv ℝ u x) (p 0) := by simpa only [hp₀] using hD
  have hw := (hD'.comp 0 hp').fderiv
  have hl : (fderiv ℝ u x).comp (ρ • ContinuousLinearMap.id ℝ Plane) =
      ρ • fderiv ℝ u x := by ext z; simp
  have hnorm : ‖gradient w 0‖ = ρ * ‖gradient u x‖ := by
    simp only [gradient, LinearIsometryEquiv.norm_map, w, hw, hl, norm_smul,
      Real.norm_of_nonneg hρ.le]
  rw [hnorm] at he
  have hscaled := (le_div_iff₀ hρ).mpr (by simpa only [mul_comm ρ] using he)
  calc
    _ ≤ C * (U + ρ ^ 2 * G) / ρ := hscaled
    _ = _ := by field_simp [hρ.ne']

end

end GLSolvability
