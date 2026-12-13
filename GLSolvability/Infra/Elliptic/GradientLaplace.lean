/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
import GLSolvability.Mathlib.Analysis.InnerProductSpace.Harmonic.Weyl
import GLSolvability.Mathlib.Analysis.InnerProductSpace.LogPotentialLaplacian
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts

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

open Metric Set Filter MeasureTheory InnerProductSpace Function
open scoped Laplacian Topology ContDiff

namespace GLSolvability

noncomputable section

private abbrev Plane := EuclideanSpace ℝ (Fin 2)

/-- The first directional derivative, expressed through the Fréchet derivative. -/
private def directional (v : Plane) (f : Plane → ℝ) (x : Plane) := fderiv ℝ f x v

private theorem contDiff_directional {f : Plane → ℝ} (hf : ContDiff ℝ 2 f) (v : Plane) :
    ContDiff ℝ 1 (directional v f) :=
  (hf.fderiv_right (by norm_num)).clm_apply contDiff_const

private theorem compactSupport_directional {f : Plane → ℝ} (hf : HasCompactSupport f)
    (v : Plane) : HasCompactSupport (directional v f) := hf.fderiv_apply ℝ v

/-- Two directional derivatives evaluate the second Fréchet derivative on the same direction. -/
private theorem directional_twice {f : Plane → ℝ} (hf : ContDiff ℝ 2 f) (v x : Plane) :
    directional v (directional v f) x = iteratedFDeriv ℝ 2 f x ![v, v] := by
  have h : ContDiff ℝ 1 (fderiv ℝ f) := hf.fderiv_right (by norm_num)
  have hd := h.differentiable (by norm_num) x
  rw [iteratedFDeriv_two_apply]
  change fderiv ℝ (fun y ↦ fderiv ℝ f y v) x v = _
  rw [fderiv_clm_apply hd (differentiableAt_const v)]
  simp

/-- Integration by parts twice in a fixed direction, with one compactly supported factor. -/
private theorem integral_mul_directional_twice {g φ : Plane → ℝ} (hg : ContDiff ℝ 2 g)
    (hφ : ContDiff ℝ 2 φ) (hφc : HasCompactSupport φ) (v : Plane) :
    ∫ x, g x * directional v (directional v φ) x =
      ∫ x, directional v (directional v g) x * φ x := by
  have hφ₁ := contDiff_directional hφ v
  have hg₁ := contDiff_directional hg v
  have hφc₁ := compactSupport_directional hφc v
  have hφc₂ := compactSupport_directional hφc₁ v
  have hφ₂ : Continuous (directional v (directional v φ)) :=
    (hφ₁.continuous_fderiv (by norm_num)).clm_apply continuous_const
  have hg₂ : Continuous (directional v (directional v g)) :=
    (hg₁.continuous_fderiv (by norm_num)).clm_apply continuous_const
  have hmid : Integrable (fun x ↦ directional v g x * directional v φ x) :=
    (hg₁.continuous.mul hφ₁.continuous).integrable_of_hasCompactSupport hφc₁.mul_left
  have h₁ := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (v := v) (μ := volume)
    hmid ((hg.continuous.mul hφ₂).integrable_of_hasCompactSupport hφc₂.mul_left)
    ((hg.continuous.mul hφ₁.continuous).integrable_of_hasCompactSupport hφc₁.mul_left)
    (fun x _ ↦ hg.differentiable (by norm_num) x)
    (fun x _ ↦ hφ₁.differentiable (by norm_num) x)
  have h₂ := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (v := v) (μ := volume)
    ((hg₂.mul hφ.continuous).integrable_of_hasCompactSupport hφc.mul_left) hmid
    ((hg₁.continuous.mul hφ.continuous).integrable_of_hasCompactSupport hφc.mul_left)
    (fun x _ ↦ hg₁.differentiable (by norm_num) x)
    (fun x _ ↦ hφ.differentiable (by norm_num) x)
  exact h₁.trans ((congrArg Neg.neg h₂).trans (neg_neg _))

/-- Green's identity with a compactly supported test function. -/
private theorem integral_mul_laplacian_eq {g φ : Plane → ℝ} (hg : ContDiff ℝ 2 g)
    (hφ : ContDiff ℝ 2 φ) (hφc : HasCompactSupport φ) :
    ∫ x, g x * Δ φ x = ∫ x, Δ g x * φ x := by
  let e := EuclideanSpace.basisFun (Fin 2) ℝ
  rw [laplacian_eq_iteratedFDeriv_orthonormalBasis g e,
    laplacian_eq_iteratedFDeriv_orthonormalBasis φ e]
  simp_rw [← directional_twice hφ, ← directional_twice hg, Finset.mul_sum, Finset.sum_mul]
  rw [integral_finsetSum, integral_finsetSum]
  · exact Finset.sum_congr rfl fun i _ ↦ integral_mul_directional_twice hg hφ hφc (e i)
  · intro i _
    have h := (contDiff_directional hg (e i)).continuous_fderiv (by norm_num)
    exact ((h.clm_apply continuous_const).mul hφ.continuous).integrable_of_hasCompactSupport
      hφc.mul_left
  · intro i _
    have h := (contDiff_directional hφ (e i)).continuous_fderiv (by norm_num)
    exact (hg.continuous.mul (h.clm_apply continuous_const)).integrable_of_hasCompactSupport
      (compactSupport_directional (compactSupport_directional hφc (e i)) (e i)).mul_left

/-- The Laplacian vanishes off the topological support. -/
private theorem laplacian_eq_zero_off_support {f : Plane → ℝ} {x : Plane}
    (hx : x ∉ tsupport f) : Δ f x = 0 := by
  have he : f =ᶠ[𝓝 x] (fun _ ↦ 0) := by
    filter_upwards [(isClosed_tsupport f).isOpen_compl.mem_nhds hx] with y hy
    exact image_eq_zero_of_notMem_tsupport hy
  exact (laplacian_congr_nhds he).eq_of_nhds.trans (by simp)

/-- The Laplacian is continuous wherever the function is locally `C²`. -/
private theorem continuousOn_laplacian {u : Plane → ℝ} {s : Set Plane}
    (hu : ∀ x ∈ s, ContDiffAt ℝ 2 u x) : ContinuousOn (Δ u) s := by
  rw [laplacian_eq_iteratedFDeriv_stdOrthonormalBasis]
  refine continuousOn_finsetSum _ fun i _ x hx ↦ ContinuousAt.continuousWithinAt ?_
  have h := (hu x hx).continuousAt_iteratedFDeriv (k := 2) le_rfl
  exact (continuous_eval_const _).continuousAt.comp h

/-- A fixed cutoff permits Green's identity for test functions supported in the half-radius ball. -/
private theorem integral_mul_laplacian_local {u η : Plane → ℝ}
    (hu : ∀ x ∈ ball 0 1, ContDiffAt ℝ 2 u x) (hη : ContDiff ℝ 2 η)
    (hηc : HasCompactSupport η) (hηs : tsupport η ⊆ ball 0 (1 / 2)) :
    Integrable (fun x ↦ u x * Δ η x) ∧ (∫ x, u x * Δ η x) = ∫ x, Δ u x * η x := by
  let χ : ContDiffBump (0 : Plane) :=
    ⟨1 / 2, 3 / 4, by norm_num, by norm_num⟩
  let w (x : Plane) := χ x * u x
  have hw : ContDiff ℝ 2 w := by
    apply contDiff_iff_contDiffAt.mpr
    intro x
    by_cases hx : x ∈ ball (0 : Plane) 1
    · exact χ.contDiff.contDiffAt.mul (hu x hx)
    · have hnot : x ∉ tsupport (χ : Plane → ℝ) := by
        rw [χ.tsupport_eq]
        exact fun h ↦ hx (closedBall_subset_ball (by norm_num : (3 / 4 : ℝ) < 1) h)
      have he : w =ᶠ[𝓝 x] (fun _ ↦ 0) := by
        filter_upwards [(isClosed_tsupport (χ : Plane → ℝ)).isOpen_compl.mem_nhds hnot]
          with y hy
        simp only [w, image_eq_zero_of_notMem_tsupport hy, zero_mul]
      exact contDiffAt_const.congr_of_eventuallyEq he
  have he : EqOn w u (ball 0 (1 / 2)) := fun x hx ↦ by
    change χ x * u x = u x
    rw [χ.one_of_mem_closedBall (ball_subset_closedBall hx), one_mul]
  have hΔ (x : Plane) (hx : x ∈ ball 0 (1 / 2)) : Δ w x = Δ u x :=
    (laplacian_congr_nhds (he.eventuallyEq_of_mem (isOpen_ball.mem_nhds hx))).eq_of_nhds
  have hleft : (fun x ↦ u x * Δ η x) =ᵐ[volume] (fun x ↦ w x * Δ η x) := by
    refine Eventually.of_forall fun x ↦ ?_
    change u x * Δ η x = w x * Δ η x
    by_cases hx : x ∈ ball (0 : Plane) (1 / 2)
    · rw [he hx]
    · simp [laplacian_eq_zero_off_support (fun hm ↦ hx (hηs hm))]
  have hΔc : HasCompactSupport (Δ η) :=
    HasCompactSupport.of_support_subset_isCompact hηc.isCompact (by
      intro y hy
      by_contra hn
      exact hy (laplacian_eq_zero_off_support hn))
  have hΔη : Continuous (Δ η) :=
    continuousOn_univ.mp (continuousOn_laplacian (fun y _ ↦ hη.contDiffAt))
  refine ⟨((hw.continuous.mul hΔη).integrable_of_hasCompactSupport hΔc.mul_left).congr
    hleft.symm, ?_⟩
  calc
    _ = ∫ x, w x * Δ η x := integral_congr_ae hleft
    _ = ∫ x, Δ w x * η x := integral_mul_laplacian_eq hw hη hηc
    _ = _ := by
      apply integral_congr_ae
      refine Eventually.of_forall fun x ↦ ?_
      change Δ w x * η x = Δ u x * η x
      by_cases hx : x ∈ ball (0 : Plane) (1 / 2)
      · rw [hΔ x hx]
      · simp [image_eq_zero_of_notMem_tsupport (fun hm ↦ hx (hηs hm))]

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
      ((continuousOn_laplacian hu).mono hS).aestronglyMeasurable measurableSet_ball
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
      HasCompactSupport.of_support_subset_isCompact hηc.isCompact (by
        intro y hy
        by_contra hn
        exact hy (laplacian_eq_zero_off_support hn))
    have ⟨huI, hgreen⟩ := integral_mul_laplacian_local hu hη₂ hηc hηs
    have hΔ : Continuous (Δ η) :=
      continuousOn_univ.mp (continuousOn_laplacian (fun _ _ ↦ hη₂.contDiffAt))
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

/-- Under affine rescaling the Laplacian gains two powers of the scale. -/
private theorem laplacian_affine (u : Plane → ℝ) (x y : Plane) {ρ : ℝ} (hρ : ρ ≠ 0) :
    Δ (fun z ↦ u (x + ρ • z)) y = ρ ^ 2 * Δ u (x + ρ • y) := by
  let e : Plane ≃L[ℝ] Plane := ContinuousLinearEquiv.smulLeft (Units.mk0 ρ hρ)
  let b := EuclideanSpace.basisFun (Fin 2) ℝ
  let f (z : Plane) := u (x + z)
  have h := e.iteratedFDerivWithin_comp_right f uniqueDiffOn_univ (Set.mem_univ (e y)) 2
  simp only [preimage_univ, iteratedFDerivWithin_univ] at h
  change Δ (f ∘ e) y = _
  rw [laplacian_eq_iteratedFDeriv_orthonormalBasis _ b,
    laplacian_eq_iteratedFDeriv_orthonormalBasis u b]
  simp only [h, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [ContinuousMultilinearMap.compContinuousLinearMap_apply]
  change iteratedFDeriv ℝ 2 f (ρ • y) (fun j ↦ ρ • (![b i, b i] : Fin 2 → Plane) j) = _
  rw [ContinuousMultilinearMap.map_smul_univ, iteratedFDeriv_comp_add_left 2 x]
  simp [smul_eq_mul]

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
      rw [laplacian_affine u x y hρ.ne', abs_mul, abs_of_nonneg (sq_nonneg _)]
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
