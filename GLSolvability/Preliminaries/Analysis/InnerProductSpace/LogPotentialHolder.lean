/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GLSolvability.Preliminaries.Analysis.InnerProductSpace.LogPotentialLaplacian
public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
public import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
public import Mathlib.Geometry.Euclidean.Inversion.Calculus
public import Mathlib.Topology.MetricSpace.Holder

/-!
# The logarithmic potential of a Hölder density

Node M10 of `BLUEPRINT.md` (Gilbarg–Trudinger Lemma 4.2 in the plane). Let `f` be a bounded
measurable density with compact support. If `f` is Hölder continuous on a ball `B(x₀, ρ)`, then
its logarithmic potential `N f = (2π)⁻¹ ∫ log |x − y| f(y) dy` is `C²` on `B(x₀, ρ)` and
`Δ N f = f` there.

The proof regularises the kernel `K(z) = z/|z|²` of `∇N f` (blueprint M9) by a smooth radial
cutoff at scale `ε`. The regularised gradients converge pointwise, and their derivatives are
uniformly Cauchy near each point of the ball. Two regularised kernels differ by a compactly
supported function whose derivative has integral zero. This permits subtracting `f(x)` from
`f(y)` in the derivative estimate and applying the Hölder bound. The weak identity of M9 then
gives `Δ N f = f`.

## Main results

* `contDiffAt_logPotential_of_holderOnWith`
-/

@[expose] public section

open Filter InnerProductSpace MeasureTheory Metric Real Set
open scoped ContDiff Laplacian NNReal Topology

noncomputable section

private abbrev Plane := EuclideanSpace ℝ (Fin 2)
private abbrev Operator := Plane →L[ℝ] Plane

private def kernel (z : Plane) : Plane := (‖z‖ ^ 2)⁻¹ • z

private theorem kernel_eq_inversion :
    kernel = EuclideanGeometry.inversion (0 : Plane) 1 := by
  funext z
  simp [kernel, EuclideanGeometry.inversion]

private theorem norm_kernel (z : Plane) : ‖kernel z‖ = ‖z‖⁻¹ := by
  simp only [kernel, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity : 0 ≤ (‖z‖ ^ 2)⁻¹)]
  by_cases hz : ‖z‖ = 0
  · simp [hz]
  · field_simp

private theorem contDiffAt_kernel {z : Plane} (hz : z ≠ 0) : ContDiffAt ℝ ∞ kernel z := by
  rw [kernel_eq_inversion]
  exact contDiffAt_const.inversion contDiffAt_const contDiffAt_id hz

private theorem norm_fderiv_kernel_le {z : Plane} (hz : z ≠ 0) :
    ‖fderiv ℝ kernel z‖ ≤ ‖z‖⁻¹ ^ 2 := by
  rw [kernel_eq_inversion, (EuclideanGeometry.hasFDerivAt_inversion (R := 1) hz).fderiv,
    norm_smul]
  simp only [dist_zero_right, one_div, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg (‖z‖⁻¹))]
  exact mul_le_of_le_one_right (sq_nonneg _) (LinearIsometry.norm_toContinuousLinearMap_le _)

private def cutoffBump : ContDiffBump (0 : Plane) :=
  ⟨1, 2, by norm_num, by norm_num⟩

private def unitKernel (z : Plane) : Plane := (1 - cutoffBump z) • kernel z

private theorem contDiff_unitKernel : ContDiff ℝ ∞ unitKernel := by
  apply contDiff_iff_contDiffAt.mpr
  intro z
  by_cases hz : z = 0
  · subst z
    apply (contDiffAt_const (c := (0 : Plane))).congr_of_eventuallyEq
    filter_upwards [cutoffBump.eventuallyEq_one] with w hw
    simp [unitKernel, hw]
  · exact (contDiffAt_const.sub cutoffBump.contDiffAt).smul (contDiffAt_kernel hz)

private theorem unitKernel_eventuallyEq_kernel {z : Plane} (hz : 2 < ‖z‖) :
    unitKernel =ᶠ[𝓝 z] kernel := by
  filter_upwards [continuous_norm.continuousAt (isOpen_Ioi.mem_nhds hz)] with w hw
  have hb : cutoffBump w = 0 :=
    cutoffBump.zero_of_le_dist (by simpa [cutoffBump] using hw.le)
  simp [unitKernel, hb]

private theorem exists_unitKernel_deriv_bound :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ z, ‖fderiv ℝ unitKernel z‖ ≤ B * ‖z‖⁻¹ ^ 2 := by
  have hc : Continuous (fderiv ℝ unitKernel) :=
    contDiff_unitKernel.continuous_fderiv (by simp)
  obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : Plane) 2).exists_bound_of_continuousOn
    hc.continuousOn
  refine ⟨max 1 (4 * M), le_max_left .., fun z ↦ ?_⟩
  by_cases hz : 2 < ‖z‖
  · rw [(unitKernel_eventuallyEq_kernel hz).fderiv_eq]
    exact (norm_fderiv_kernel_le (by intro h; norm_num [h] at hz)).trans
      (le_mul_of_one_le_left (sq_nonneg _) (le_max_left ..))
  · by_cases hz₀ : z = 0
    · subst z
      have he : unitKernel =ᶠ[𝓝 (0 : Plane)] fun _ ↦ (0 : Plane) := by
        filter_upwards [cutoffBump.eventuallyEq_one] with y hy
        simp [unitKernel, hy]
      simp [he.fderiv_eq]
    · have hpos : 0 < ‖z‖ := norm_pos_iff.mpr hz₀
      have hinv : 1 / 2 ≤ ‖z‖⁻¹ := by
        rw [one_div] at *
        exact inv_anti₀ hpos (le_of_not_gt hz)
      have hsq : 1 / 4 ≤ ‖z‖⁻¹ ^ 2 := by nlinarith
      have hB : 0 ≤ max 1 (4 * M) := zero_le_one.trans (le_max_left ..)
      have hm := hM z (mem_closedBall_zero_iff.mpr (le_of_not_gt hz))
      calc
        ‖fderiv ℝ unitKernel z‖ ≤ M := hm
        _ ≤ max 1 (4 * M) * (1 / 4) := by linarith [le_max_right 1 (4 * M)]
        _ ≤ _ := mul_le_mul_of_nonneg_left hsq hB

private def cutoffKernel (ε : ℝ) (z : Plane) : Plane := ε⁻¹ • unitKernel (ε⁻¹ • z)

private theorem contDiff_cutoffKernel (ε : ℝ) : ContDiff ℝ ∞ (cutoffKernel ε) :=
  (contDiff_unitKernel.comp (contDiff_id.const_smul _)).const_smul _

private theorem cutoffKernel_eq {ε : ℝ} (hε : 0 < ε) (z : Plane) :
    cutoffKernel ε z = (1 - cutoffBump (ε⁻¹ • z)) • kernel z := by
  by_cases hz : z = 0
  · simp [hz, cutoffKernel, unitKernel, kernel]
  · have hs : ε⁻¹ * (1 - cutoffBump (ε⁻¹ • z)) *
          ((ε⁻¹ * ‖z‖) ^ 2)⁻¹ * ε⁻¹ =
        (1 - cutoffBump (ε⁻¹ • z)) * (‖z‖ ^ 2)⁻¹ := by
      field_simp [hε.ne', norm_ne_zero_iff.mpr hz]
    simp only [cutoffKernel, unitKernel, kernel, norm_smul, Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr hε), smul_smul]
    rw [← mul_assoc, ← mul_assoc, hs]

private theorem cutoffKernel_eq_kernel {ε : ℝ} (hε : 0 < ε) {z : Plane}
    (hz : 2 * ε ≤ ‖z‖) : cutoffKernel ε z = kernel z := by
  rw [cutoffKernel_eq hε]
  have hb : cutoffBump (ε⁻¹ • z) = 0 := by
    apply cutoffBump.zero_of_le_dist
    simpa [cutoffBump, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hε),
      abs_of_pos hε, ← div_eq_inv_mul, le_div_iff₀ hε] using hz
  simp [hb]

private theorem norm_cutoffKernel_le {ε : ℝ} (hε : 0 < ε) (z : Plane) :
    ‖cutoffKernel ε z‖ ≤ ‖z‖⁻¹ := by
  rw [cutoffKernel_eq hε, norm_smul, norm_kernel, Real.norm_eq_abs,
    abs_of_nonneg (sub_nonneg.mpr cutoffBump.le_one)]
  exact mul_le_of_le_one_left (by positivity) (by linarith [cutoffBump.nonneg (x := ε⁻¹ • z)])

private theorem fderiv_cutoffKernel_le {B ε : ℝ} (hε : 0 < ε)
    (hB : ∀ z, ‖fderiv ℝ unitKernel z‖ ≤ B * ‖z‖⁻¹ ^ 2) (z : Plane) :
    ‖fderiv ℝ (cutoffKernel ε) z‖ ≤ B * ‖z‖⁻¹ ^ 2 := by
  have hlin := ((ε⁻¹ : ℝ) • ContinuousLinearMap.id ℝ Plane).hasFDerivAt (x := z)
  have he := (((contDiff_unitKernel.differentiable (by simp) _).hasFDerivAt.comp z
    hlin).const_smul ε⁻¹).fderiv
  change fderiv ℝ (cutoffKernel ε) z = _ at he
  rw [he, ContinuousLinearMap.comp_smulₛₗ, ContinuousLinearMap.comp_id, ← mul_smul,
    norm_smul, Real.norm_eq_abs, RingHom.id_apply, abs_of_nonneg (mul_nonneg (inv_nonneg.mpr hε.le)
      (inv_nonneg.mpr hε.le))]
  have heq : ε⁻¹ * ε⁻¹ * (B * ‖ε⁻¹ • z‖⁻¹ ^ 2) = B * ‖z‖⁻¹ ^ 2 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hε), mul_inv_rev, inv_inv]
    field_simp [hε.ne']
  exact (mul_le_mul_of_nonneg_left (hB _)
    (mul_nonneg (inv_nonneg.mpr hε.le) (inv_nonneg.mpr hε.le))).trans_eq heq

private theorem cutoffKernel_eventuallyEq_zero {ε : ℝ} (hε : 0 < ε) {z : Plane}
    (hz : ‖z‖ < ε) : cutoffKernel ε =ᶠ[𝓝 z] fun _ ↦ 0 := by
  filter_upwards [continuous_norm.continuousAt (isOpen_Iio.mem_nhds hz)] with w hw
  have hb : cutoffBump (ε⁻¹ • w) = 1 := by
    apply cutoffBump.one_of_mem_closedBall
    rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hε)]
    change ε⁻¹ * ‖w‖ ≤ 1
    rw [← div_eq_inv_mul, div_le_iff₀ hε, one_mul]
    exact hw.le
  simp [cutoffKernel_eq hε, hb]

private theorem cutoffKernel_deriv_bounded {B ε : ℝ} (hε : 0 < ε) (hB₀ : 0 ≤ B)
    (hB : ∀ z, ‖fderiv ℝ unitKernel z‖ ≤ B * ‖z‖⁻¹ ^ 2) (z : Plane) :
    ‖fderiv ℝ (cutoffKernel ε) z‖ ≤ B * ε⁻¹ ^ 2 := by
  by_cases hz : ‖z‖ < ε
  · simpa [(cutoffKernel_eventuallyEq_zero hε hz).fderiv_eq] using
      (mul_nonneg hB₀ (sq_nonneg ε⁻¹))
  · exact (fderiv_cutoffKernel_le hε hB z).trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) (inv_anti₀ hε (le_of_not_gt hz)) _) hB₀)

private theorem cutoffKernel_bounded {ε : ℝ} (hε : 0 < ε) (z : Plane) :
    ‖cutoffKernel ε z‖ ≤ ε⁻¹ := by
  by_cases hz : ‖z‖ < ε
  · rw [(cutoffKernel_eventuallyEq_zero hε hz).eq_of_nhds, norm_zero]
    positivity
  · exact (norm_cutoffKernel_le hε z).trans (inv_anti₀ hε (le_of_not_gt hz))

/-- The derivative of a compactly supported kernel has zero integral. -/
private theorem integral_fderiv_zero {d : Plane → Plane} (hd : ContDiff ℝ 1 d)
    (hc : HasCompactSupport d) : ∫ z, fderiv ℝ d z = 0 := by
  have hD : Integrable (fderiv ℝ d) :=
    (hd.continuous_fderiv one_ne_zero).integrable_of_hasCompactSupport (hc.fderiv ℝ)
  apply ContinuousLinearMap.ext
  intro v
  rw [ContinuousLinearMap.integral_apply hD, zero_apply]
  have h := integral_smul_fderiv_eq_neg_fderiv_smul_of_integrable
    (μ := volume) (f := fun _ : Plane ↦ (1 : ℝ)) (g := d) (v := v)
    (by simp) (by simpa using (ContinuousLinearMap.apply ℝ Plane v).integrable_comp hD)
    (by simpa using hd.continuous.integrable_of_hasCompactSupport hc)
    (fun _ _ ↦ differentiableAt_const _) (fun z _ ↦ hd.differentiable one_ne_zero z)
  simpa using h

private theorem tsupport_cutoffKernel_sub_subset {ε ε' : ℝ} (hε : 0 < ε) (hε' : 0 < ε')
    (hle : ε' ≤ ε) :
    tsupport (cutoffKernel ε - cutoffKernel ε') ⊆ closedBall (0 : Plane) (2 * ε) := by
  apply closure_minimal _ isClosed_closedBall
  intro z hz
  by_contra hn
  have h : 2 * ε ≤ ‖z‖ := le_of_lt (lt_of_not_ge (fun h ↦ hn (mem_closedBall_zero_iff.mpr h)))
  simp [Function.mem_support, Pi.sub_apply, cutoffKernel_eq_kernel hε h,
    cutoffKernel_eq_kernel hε' (by linarith : 2 * ε' ≤ ‖z‖)] at hz

private theorem integrableOn_radial {b : ℝ} (hb : -2 < b) (R : ℝ) :
    IntegrableOn (fun z : Plane ↦ ‖z‖ ^ b) (ball 0 R) := by
  rw [integrableOn_fun_norm_addHaar volume (f := fun r ↦ r ^ b)]
  apply IntegrableOn.congr_fun
    ((intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := R) (r := b + 1)
      (by linarith)).1.mono_set Ioo_subset_Ioc_self) _ measurableSet_Ioo
  intro r hr
  simp [Plane, smul_eq_mul, Real.rpow_add hr.1, mul_comm]

private theorem integral_radial {b R : ℝ} (hb : -2 < b) (hR : 0 < R) :
    ∫ z : Plane in ball 0 R, ‖z‖ ^ b = (2 * π) * (R ^ (b + 2) / (b + 2)) := by
  rw [← integral_indicator measurableSet_ball]
  have hh (z : Plane) :
      (ball 0 R).indicator (fun z : Plane ↦ ‖z‖ ^ b) z =
        (Iio R).indicator (fun r : ℝ ↦ r ^ b) ‖z‖ := by
    by_cases hz : ‖z‖ < R <;> simp [hz]
  simp_rw [hh]
  rw [integral_fun_norm_addHaar volume]
  simp only [Plane, finrank_euclideanSpace_fin, Nat.reduceSub, pow_one, smul_eq_mul, nsmul_eq_mul]
  have he : (∫ r in Ioi (0 : ℝ), r * (Iio R).indicator (fun r : ℝ ↦ r ^ b) r) =
      ∫ r in Ioc (0 : ℝ) R, r ^ (b + 1) := by
    rw [← integral_indicator measurableSet_Ioi, integral_Ioc_eq_integral_Ioo,
      ← integral_indicator measurableSet_Ioo]
    apply integral_congr_ae
    filter_upwards with r
    by_cases hr : 0 < r ∧ r < R
    · simp [hr.1, hr.2, Real.rpow_add hr.1, mul_comm]
    · rcases not_and_or.mp hr with hn | hn
      · simp [hn]
      · simp [hn]
  rw [he, ← intervalIntegral.integral_of_le hR.le, integral_rpow (Or.inl (by linarith))]
  simp [Measure.real, ENNReal.toReal_ofReal, Real.pi_nonneg,
    zero_rpow (show b + 2 ≠ 0 by linarith), show b + 1 + 1 = b + 2 by ring, mul_assoc]

private theorem integrable_density {f : Plane → ℝ} {a F : ℝ}
    (hf : AEStronglyMeasurable f volume) (hF : ∀ y, |f y| ≤ F)
    (hs : Function.support f ⊆ closedBall 0 a) : Integrable f := by
  apply (integrableOn_iff_integrable_of_support_subset hs).mp
  exact (integrableOn_const (C := F) measure_closedBall_lt_top.ne).mono'
    (hf.mono_measure Measure.restrict_le_self)
    (Eventually.of_forall fun y ↦ by simpa [Real.norm_eq_abs] using hF y)

private theorem integrable_density_smul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : Plane → ℝ} (hf : Integrable f) {g : Plane → E} (hg : Continuous g)
    {M : ℝ} (hM : ∀ y, ‖g y‖ ≤ M) : Integrable (fun y ↦ f y • g y) := by
  apply (hf.norm.mul_const M).mono' (hf.aestronglyMeasurable.smul hg.aestronglyMeasurable)
  exact Eventually.of_forall fun y ↦ by
    change ‖f y • g y‖ ≤ _
    rw [norm_smul]
    exact mul_le_mul_of_nonneg_left (hM y) (norm_nonneg _)

private def regularGrad (f : Plane → ℝ) (ε : ℝ) (x : Plane) : Plane :=
  ∫ y, f y • cutoffKernel ε (x - y)

private def regularDeriv (f : Plane → ℝ) (ε : ℝ) (x : Plane) : Operator :=
  ∫ y, f y • fderiv ℝ (cutoffKernel ε) (x - y)

private theorem regularGrad_hasFDerivAt {f : Plane → ℝ} (hf : Integrable f) {B ε : ℝ}
    (hε : 0 < ε) (hB₀ : 0 ≤ B)
    (hB : ∀ z, ‖fderiv ℝ unitKernel z‖ ≤ B * ‖z‖⁻¹ ^ 2) :
    (∀ x, HasFDerivAt (regularGrad f ε) (regularDeriv f ε x) x) ∧
      Continuous (regularDeriv f ε) := by
  let k := cutoffKernel ε
  let D := fderiv ℝ k
  have hc : Continuous k := (contDiff_cutoffKernel ε).continuous
  have hD : Continuous D := (contDiff_cutoffKernel ε).continuous_fderiv (by simp)
  have hy (x : Plane) : Continuous (fun y : Plane ↦ x - y) := by fun_prop
  have hm (x : Plane) : AEStronglyMeasurable (fun y ↦ f y • D (x - y)) volume :=
    hf.aestronglyMeasurable.smul (hD.comp (hy x)).aestronglyMeasurable
  have hb (x y : Plane) : ‖f y • D (x - y)‖ ≤ ‖f y‖ * (B * ε⁻¹ ^ 2) := by
    rw [norm_smul]
    exact mul_le_mul_of_nonneg_left (cutoffKernel_deriv_bounded hε hB₀ hB _) (norm_nonneg _)
  have hi := hf.norm.mul_const (B * ε⁻¹ ^ 2)
  constructor
  · intro x
    have hg (z : Plane) : Integrable (fun y ↦ f y • k (z - y)) :=
      integrable_density_smul hf (hc.comp (hy z)) (fun y ↦ cutoffKernel_bounded hε (z - y))
    refine hasFDerivAt_integral_of_dominated_of_fderiv_le (s := univ) (x₀ := x)
      (F := fun z y ↦ f y • k (z - y)) (F' := fun z y ↦ f y • D (z - y))
      univ_mem (Eventually.of_forall fun z ↦ (hg z).aestronglyMeasurable) (hg x) (hm x)
      (Eventually.of_forall fun y z _ ↦ hb z y) hi ?_
    exact Eventually.of_forall fun y z _ ↦ by
      have h := (((contDiff_cutoffKernel ε).differentiable (by simp) (z - y)).hasFDerivAt.comp z
        ((hasFDerivAt_id z).sub_const y)).const_smul (f y)
      rw [ContinuousLinearMap.comp_id] at h
      exact h.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)
  · exact continuous_of_dominated hm (fun x ↦ Eventually.of_forall (hb x)) hi
      (Eventually.of_forall fun y ↦ by
        have hxy : Continuous (fun x : Plane ↦ x - y) := by fun_prop
        exact (hD.comp hxy).const_smul (f y))

private theorem integral_reflect {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (x : Plane) (g : Plane → E) : (∫ y, g (x - y)) = ∫ y, g y :=
  (volume.measurePreserving_sub_left x).integral_comp
    (MeasurableEquiv.subLeft x).measurableEmbedding g

private theorem norm_integral_le_radial {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : Plane → E} {b R M : ℝ} (hb : -2 < b) (hR : 0 < R)
    (hg : ∀ z, ‖g z‖ ≤ (ball 0 R).indicator (fun z : Plane ↦ M * ‖z‖ ^ b) z) :
    ‖∫ z, g z‖ ≤ M * ((2 * π) * (R ^ (b + 2) / (b + 2))) := by
  have hi : Integrable ((ball 0 R).indicator fun z : Plane ↦ M * ‖z‖ ^ b) :=
    (integrable_indicator_iff measurableSet_ball).mpr ((integrableOn_radial hb R).const_mul M)
  calc
    _ ≤ ∫ z, (ball 0 R).indicator (fun z : Plane ↦ M * ‖z‖ ^ b) z :=
      norm_integral_le_of_norm_le hi (Eventually.of_forall hg)
    _ = _ := by
      rw [integral_indicator measurableSet_ball, integral_const_mul, integral_radial hb hR]

private theorem regularGrad_error {f : Plane → ℝ} {a F ε : ℝ} (hε : 0 < ε)
    (hf : AEStronglyMeasurable f volume) (hF : ∀ y, |f y| ≤ F)
    (hs : Function.support f ⊆ closedBall 0 a) (x : Plane) :
    ‖regularGrad f ε x - ∫ y, f y • kernel (x - y)‖ ≤ F * ((2 * π) * (2 * ε)) := by
  have hrad : IntegrableOn kernel (ball 0 (‖x‖ + 1 + a)) := by
    apply (integrableOn_radial (b := -1) (by norm_num) _).mono'
    · apply (continuous_norm.measurable.pow_const _).inv.smul measurable_id
        |>.aestronglyMeasurable
    · exact Eventually.of_forall fun z ↦ by rw [norm_kernel, rpow_neg_one]
  have hi : Integrable (fun y ↦ f y • kernel (x - y)) := by
    apply (integrableOn_iff_integrable_of_support_subset (s := closedBall 0 a) ?_).mp
      (integrableOn_closedBall_smul_comp_sub (mem_ball_zero_iff.mpr (by linarith : ‖x‖ < ‖x‖ + 1))
        hrad hf hF)
    intro y hy
    by_contra hn
    have hf0 : f y = 0 := Function.notMem_support.mp (fun h ↦ hn (hs h))
    exact hy (by simp [hf0])
  have hg : Integrable (fun y ↦ f y • cutoffKernel ε (x - y)) :=
    integrable_density_smul (integrable_density hf hF hs)
    ((contDiff_cutoffKernel ε).continuous.comp
      (continuous_const.sub continuous_id : Continuous (fun y : Plane ↦ x - y)))
    (fun y ↦ cutoffKernel_bounded hε (x - y))
  let g (z : Plane) := f (x - z) • (cutoffKernel ε z - kernel z)
  have he : regularGrad f ε x - ∫ y, f y • kernel (x - y) = ∫ z, g z := by
    rw [regularGrad, ← integral_sub hg hi, ← integral_reflect x g]
    simp [g, smul_sub]
  rw [he]
  have hb (z : Plane) : ‖g z‖ ≤ (ball 0 (2 * ε)).indicator
      (fun z : Plane ↦ F * ‖z‖ ^ (-1 : ℝ)) z := by
    by_cases hz : z ∈ ball (0 : Plane) (2 * ε)
    · rw [indicator_of_mem hz, rpow_neg_one]
      dsimp only [g]
      have hce : cutoffKernel ε z - kernel z = (-cutoffBump (ε⁻¹ • z)) • kernel z := by
        rw [cutoffKernel_eq hε, sub_smul, one_smul, neg_smul]
        abel
      rw [hce, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_neg,
        abs_of_nonneg cutoffBump.nonneg, norm_kernel]
      exact mul_le_mul (hF _) (mul_le_of_le_one_left (by positivity) cutoffBump.le_one)
        (mul_nonneg cutoffBump.nonneg (inv_nonneg.mpr (norm_nonneg _)))
        ((abs_nonneg (f (x - z))).trans (hF _))
    · rw [indicator_of_notMem hz]
      have hz' : 2 * ε ≤ ‖z‖ := le_of_not_gt fun h ↦ hz (mem_ball_zero_iff.mpr h)
      simp [g, cutoffKernel_eq_kernel hε hz']
  convert norm_integral_le_radial (b := -1) (by norm_num) (by positivity : 0 < 2 * ε) hb using 1
  norm_num

/-- Cancellation lets the Hölder increment control the change in the regularised derivative. -/
private theorem regularDeriv_sub_bound {f : Plane → ℝ} (hf : Integrable f)
    {x₀ : Plane} {ρ : ℝ} {C β : ℝ≥0} (hβ : 0 < β)
    (hH : HolderOnWith C β f (ball x₀ ρ)) {B ε ε' : ℝ} (hB₀ : 0 ≤ B)
    (hB : ∀ z, ‖fderiv ℝ unitKernel z‖ ≤ B * ‖z‖⁻¹ ^ 2)
    (hε' : 0 < ε') (hle : ε' ≤ ε) (hεsmall : 3 * ε ≤ ρ / 2)
    {x : Plane} (hx : x ∈ ball x₀ (ρ / 2)) :
    ‖regularDeriv f ε x - regularDeriv f ε' x‖ ≤
      ((C : ℝ) * (2 * B)) * ((2 * π) * ((3 * ε) ^ (β : ℝ) / β)) := by
  have hε := hε'.trans_le hle
  let d := cutoffKernel ε - cutoffKernel ε'
  let D := fderiv ℝ d
  have hd : ContDiff ℝ 1 d :=
    ((contDiff_cutoffKernel ε).sub (contDiff_cutoffKernel ε')).of_le (by simp)
  have hsub : tsupport d ⊆ closedBall (0 : Plane) (2 * ε) :=
    tsupport_cutoffKernel_sub_subset hε hε' hle
  have hc : HasCompactSupport d :=
    (isCompact_closedBall (0 : Plane) (2 * ε)).of_isClosed_subset isClosed_closure hsub
  have hi : Integrable D := (hd.continuous_fderiv one_ne_zero).integrable_of_hasCompactSupport
    (hc.fderiv ℝ)
  have hD (z : Plane) :
      D z = fderiv ℝ (cutoffKernel ε) z - fderiv ℝ (cutoffKernel ε') z :=
    fderiv_sub ((contDiff_cutoffKernel ε).differentiable (by simp) z)
      ((contDiff_cutoffKernel ε').differentiable (by simp) z)
  have hconv {t : ℝ} (ht : 0 < t) :
      Integrable (fun y ↦ f y • fderiv ℝ (cutoffKernel t) (x - y)) := by
    have hxy : Continuous (fun y : Plane ↦ x - y) := by fun_prop
    exact integrable_density_smul hf
      (((contDiff_cutoffKernel t).continuous_fderiv (by simp)).comp hxy)
      (fun _ ↦ cutoffKernel_deriv_bounded ht hB₀ hB _)
  let g (z : Plane) := (f (x - z) - f x) • D z
  have hDx : Integrable (fun y ↦ D (x - y)) :=
    (volume.measurePreserving_sub_left x).integrable_comp_of_integrable hi
  have heq (y : Plane) : f y • D (x - y) =
      f y • fderiv ℝ (cutoffKernel ε) (x - y) - f y • fderiv ℝ (cutoffKernel ε') (x - y) := by
    rw [hD, smul_sub]
  have hfx : Integrable (fun y ↦ f y • D (x - y)) :=
    ((hconv hε).sub (hconv hε')).congr (Eventually.of_forall fun y ↦ (heq y).symm)
  have he : regularDeriv f ε x - regularDeriv f ε' x = ∫ z, g z := by
    calc
      _ = ∫ y, f y • D (x - y) := by
        rw [regularDeriv, regularDeriv, ← integral_sub (hconv hε) (hconv hε')]
        exact integral_congr_ae (Eventually.of_forall fun y ↦ (heq y).symm)
      _ = _ := by
        rw [← integral_reflect x g]
        have hge (y : Plane) : g (x - y) = f y • D (x - y) - f x • D (x - y) := by
          simp only [g, sub_sub_cancel]
          exact sub_smul (f y) (f x) (D (x - y))
        have hconst : Integrable (fun y ↦ f x • D (x - y)) := hDx.smul (f x)
        have hzero : (∫ y, f x • D (x - y)) = 0 := by
          calc
            _ = f x • (∫ y, D (x - y)) := integral_smul (f x) (fun y ↦ D (x - y))
            _ = f x • (∫ z, D z) := by rw [integral_reflect x D]
            _ = 0 := by
              change f x • (∫ z, fderiv ℝ d z) = 0
              rw [integral_fderiv_zero hd hc]
              exact smul_zero (A := Operator) (f x)
        simp_rw [hge]
        rw [integral_sub hfx hconst, hzero, sub_zero]
  rw [he]
  have hβr : 0 < (β : ℝ) := hβ
  have hbr : -2 < (β : ℝ) - 2 := by linarith
  have hb (z : Plane) : ‖g z‖ ≤ (ball 0 (3 * ε)).indicator
      (fun z : Plane ↦ ((C : ℝ) * (2 * B)) * ‖z‖ ^ ((β : ℝ) - 2)) z := by
    by_cases hz : z ∈ ball (0 : Plane) (3 * ε)
    · rw [indicator_of_mem hz]
      have hxρ : x ∈ ball x₀ ρ := ball_subset_ball (by linarith) hx
      have hyρ : x - z ∈ ball x₀ ρ := by
        have hz' : ‖z‖ < 3 * ε := mem_ball_zero_iff.mp hz
        have hxy : dist (x - z) x = ‖z‖ := by rw [dist_eq_norm]; simp
        exact (dist_triangle (x - z) x x₀).trans_lt (by
          rw [hxy]
          have hx' := mem_ball.mp hx
          linarith)
      have hh := hH.dist_le hyρ hxρ
      rw [Real.dist_eq, show dist (x - z) x = ‖z‖ by rw [dist_eq_norm]; simp] at hh
      have hDb : ‖D z‖ ≤ 2 * B * ‖z‖⁻¹ ^ 2 := by
        rw [hD]
        exact (norm_sub_le _ _).trans (by
          linarith [fderiv_cutoffKernel_le hε hB z, fderiv_cutoffKernel_le hε' hB z])
      dsimp only [g]
      rw [norm_smul, Real.norm_eq_abs]
      by_cases hz₀ : z = 0
      · simp [hz₀]
        positivity
      · calc
          _ ≤ ((C : ℝ) * ‖z‖ ^ (β : ℝ)) * (2 * B * ‖z‖⁻¹ ^ 2) :=
            mul_le_mul hh hDb (norm_nonneg _) (by positivity)
          _ = _ := by
            rw [sub_eq_add_neg, Real.rpow_add (norm_pos_iff.mpr hz₀),
              Real.rpow_neg_eq_inv_rpow, Real.rpow_two]
            ring
    · rw [indicator_of_notMem hz]
      have hdz : D z = 0 := by
        by_contra hn
        have hzs := (support_fderiv_subset ℝ (f := d)) hn
        exact hz (mem_ball_zero_iff.mpr ((mem_closedBall_zero_iff.mp (hsub hzs)).trans_lt
          (by linarith)))
      change ‖(f (x - z) - f x) • D z‖ ≤ 0
      rw [hdz, norm_smul, norm_zero, mul_zero]
  simpa only [sub_add_cancel] using norm_integral_le_radial hbr (by positivity) hb

/-- The uniform derivative limit gives two derivatives on the smaller ball. -/
private theorem contDiffAt_logPotential_halfBall {f : Plane → ℝ} {a F : ℝ}
    (hf : AEStronglyMeasurable f volume) (hF : ∀ y, |f y| ≤ F)
    (hs : Function.support f ⊆ closedBall 0 a) {x₀ : Plane} {ρ : ℝ} (hρ : 0 < ρ)
    {C β : ℝ≥0} (hβ : 0 < β) (hH : HolderOnWith C β f (ball x₀ ρ)) :
    ∀ x ∈ ball x₀ (ρ / 2), ContDiffAt ℝ 2 (logPotential f) x := by
  let U := ball x₀ (ρ / 2)
  let ε (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)
  have hε (n : ℕ) : 0 < ε n := by dsimp [ε]; positivity
  have hε₀ : Tendsto ε atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  obtain ⟨B, hB₁, hB⟩ := exists_unitKernel_deriv_bound
  have hB₀ : 0 ≤ B := zero_le_one.trans hB₁
  have hi := integrable_density hf hF hs
  have hreg (n : ℕ) := regularGrad_hasFDerivAt hi (hε n) hB₀ hB
  let G (x : Plane) := ∫ y, f y • kernel (x - y)
  have hG (x : Plane) : Tendsto (fun n ↦ regularGrad f (ε n) x) atTop (𝓝 (G x)) := by
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    apply squeeze_zero (fun _ ↦ norm_nonneg _)
      (fun n ↦ regularGrad_error (hε n) hf hF hs x)
    simpa using (tendsto_const_nhds.mul (tendsto_const_nhds.mul
      (tendsto_const_nhds.mul hε₀)) :
        Tendsto (fun n ↦ F * ((2 * π) * (2 * ε n))) atTop (𝓝 (F * ((2 * π) * (2 * 0)))))
  let bound (n : ℕ) := ((C : ℝ) * (2 * B)) * ((2 * π) * ((3 * ε n) ^ (β : ℝ) / β))
  have hβr : 0 < (β : ℝ) := hβ
  have hscale : Tendsto (fun n ↦ 3 * ε n) atTop (𝓝 0) := by
    simpa using hε₀.const_mul (3 : ℝ)
  have hbound : Tendsto bound atTop (𝓝 0) := by
    have hp := (continuousAt_rpow_const 0 (β : ℝ) (Or.inr hβr.le)).tendsto.comp hscale
    simpa [bound, Function.comp_def, zero_rpow hβr.ne'] using
      ((hp.div_const (β : ℝ)).const_mul (2 * π)).const_mul ((C : ℝ) * (2 * B))
  have hsmall : ∀ᶠ n in atTop, 3 * ε n ≤ ρ / 2 :=
    (hscale.eventually (eventually_lt_nhds (half_pos hρ))).mono fun _ hn ↦ hn.le
  have hCauchy : UniformCauchySeqOn (fun n ↦ regularDeriv f (ε n)) atTop U := by
    refine Metric.uniformCauchySeqOn_iff.mpr fun δ hδ ↦ ?_
    obtain ⟨N, hN⟩ := eventually_atTop.mp (hsmall.and (hbound (gt_mem_nhds hδ)))
    refine ⟨N, fun m hm n hn x hx ↦ ?_⟩
    rcases le_total (ε n) (ε m) with h | h
    · rw [dist_eq_norm]
      exact (regularDeriv_sub_bound hi hβ hH hB₀ hB (hε n) h (hN m hm).1 hx).trans_lt
        (hN m hm).2
    · rw [dist_comm, dist_eq_norm]
      exact (regularDeriv_sub_bound hi hβ hH hB₀ hB (hε m) h (hN n hn).1 hx).trans_lt
        (hN n hn).2
  have hpoint (x : Plane) : ∃ L : Operator,
      x ∈ U → Tendsto (fun n ↦ regularDeriv f (ε n) x) atTop (𝓝 L) := by
    by_cases hx : x ∈ U
    · have hC : CauchySeq (fun n ↦ regularDeriv f (ε n) x) := by
        refine Metric.cauchySeq_iff.mpr fun δ hδ ↦ ?_
        obtain ⟨N, hN⟩ := Metric.uniformCauchySeqOn_iff.mp hCauchy δ hδ
        exact ⟨N, fun m hm n hn ↦ hN m hm n hn x hx⟩
      obtain ⟨L, hL⟩ := cauchySeq_tendsto_of_complete hC
      exact ⟨L, fun _ ↦ hL⟩
    · exact ⟨0, fun h ↦ (hx h).elim⟩
  choose L hL using hpoint
  have hU : IsOpen U := isOpen_ball
  have hLim := hCauchy.tendstoUniformlyOn_of_tendsto hL
  have hLc : ContinuousOn L U := hLim.continuousOn
    (Frequently.of_forall fun n ↦ (hreg n).2.continuousOn)
  have hGL (x : Plane) (hx : x ∈ U) : HasFDerivAt G (L x) x :=
    hasFDerivAt_of_tendstoUniformlyOn hU hLim (fun n y _ ↦ (hreg n).1 y) (fun y _ ↦ hG y) hx
  have hGc : ContDiffOn ℝ 1 G U := by
    rw [show (1 : ℕ∞ω) = 0 + 1 by norm_num, contDiffOn_succ_iff_fderiv_of_isOpen hU]
    refine ⟨fun x hx ↦ (hGL x hx).differentiableAt.differentiableWithinAt, by simp, ?_⟩
    exact contDiffOn_zero.mpr (hLc.congr fun x hx ↦ (hGL x hx).fderiv)
  have hgrad : logPotentialGrad f = fun x ↦ (2 * π)⁻¹ • G x := by
    funext x
    simp only [logPotentialGrad, G, kernel, smul_smul, div_eq_mul_inv]
  intro x hx
  rw [show (2 : ℕ∞ω) = ((1 : ℕ) : ℕ∞ω) + 1 by norm_num,
    contDiffAt_succ_iff_hasFDerivAt]
  refine ⟨fun y ↦ innerSL ℝ (logPotentialGrad f y), ⟨U, hU.mem_nhds hx, fun y _ ↦ ?_⟩, ?_⟩
  · exact (hasGradientAt_logPotential hf hF hs y).hasFDerivAt
  · rw [hgrad]
    exact ((innerSL ℝ : Plane →L[ℝ] (Plane →L[ℝ] ℝ)).contDiff.comp_contDiffOn
      (hGc.const_smul ((2 * π)⁻¹ : ℝ))).contDiffAt (hU.mem_nhds hx)

private theorem eqOn_laplacian_logPotential {f : Plane → ℝ} {a F : ℝ}
    (hf : AEStronglyMeasurable f volume) (hF : ∀ y, |f y| ≤ F)
    (hs : Function.support f ⊆ closedBall 0 a) {U : Set Plane} (hU : IsOpen U)
    (hc : ∀ x ∈ U, ContDiffAt ℝ 2 (logPotential f) x) (hfc : ContinuousOn f U) :
    EqOn (Δ (logPotential f)) f U := by
  have hΔ := continuousOn_laplacian_of_contDiffAt hc
  have hzero := hU.ae_eq_zero_of_integral_contDiff_smul_eq_zero (μ := volume)
    ((hΔ.sub hfc).locallyIntegrableOn hU.measurableSet)
  have htest (φ : Plane → ℝ) (hφ : ContDiff ℝ ∞ φ) (hφc : HasCompactSupport φ)
      (hφU : tsupport φ ⊆ U) : ∫ x, φ x • (Δ (logPotential f) x - f x) = 0 := by
    have hφ₂ : ContDiff ℝ 2 φ := hφ.of_le (WithTop.coe_le_coe.mpr le_top)
    have hGreen := integral_mul_laplacian_eq_integral_laplacian_mul (μ := volume)
      hU hc hφ₂ hφc hφU
    have he := hGreen.symm.trans (integral_logPotential_mul_laplacian hf hF hs hφ₂ hφc)
    have hss (g : Plane → ℝ) :
        Function.support (fun x ↦ g x * φ x) ⊆ tsupport φ := by
      intro x hx
      by_contra hn
      have hφx : φ x = 0 := Function.notMem_support.mp (fun h ↦ hn (subset_tsupport φ h))
      exact hx (by simp [hφx])
    have hInt (g : Plane → ℝ) (hg : ContinuousOn g U) : Integrable (fun x ↦ g x * φ x) :=
      (integrableOn_iff_integrable_of_support_subset (hss g)).mp
        (((hg.mono hφU).mul hφ.continuous.continuousOn).integrableOn_compact hφc.isCompact)
    simp_rw [smul_eq_mul, mul_comm (φ _), sub_mul]
    rw [integral_sub (hInt _ hΔ) (hInt _ hfc), he, sub_self]
  have hae : (Δ (logPotential f)) =ᵐ[volume.restrict U] f := by
    rw [EventuallyEq, ae_restrict_iff' hU.measurableSet]
    exact (hzero htest).mono fun x hx hxu ↦ sub_eq_zero.mp (hx hxu)
  exact Measure.eqOn_open_of_ae_eq hae hU hΔ hfc

/-- **The logarithmic potential of a Hölder density** (blueprint M10, Gilbarg–Trudinger
Lemma 4.2 in the plane). If `f` is bounded, measurable, supported in `closedBall 0 a`, and
`β`-Hölder on `ball x₀ ρ` with `β > 0`, then `logPotential f` is `C²` at every point of
`ball x₀ ρ` and its Laplacian equals `f` there. -/
theorem contDiffAt_logPotential_of_holderOnWith {f : EuclideanSpace ℝ (Fin 2) → ℝ} {a F : ℝ}
    (hf : AEStronglyMeasurable f volume) (hF : ∀ y, |f y| ≤ F)
    (hsupp : Function.support f ⊆ closedBall 0 a) {x₀ : EuclideanSpace ℝ (Fin 2)} {ρ : ℝ}
    {C β : ℝ≥0} (hβ : 0 < β) (hH : HolderOnWith C β f (ball x₀ ρ)) :
    ∀ x ∈ ball x₀ ρ, ContDiffAt ℝ 2 (logPotential f) x ∧ Δ (logPotential f) x = f x := by
  intro x hx
  let r := ρ - dist x x₀
  have hr : 0 < r := sub_pos.mpr (mem_ball.mp hx)
  have hsub : ball x r ⊆ ball x₀ ρ := by
    intro y hy
    exact (dist_triangle y x x₀).trans_lt (by
      have hy' := mem_ball.mp hy
      dsimp [r] at hy'
      linarith)
  have hH' := hH.mono hsub
  have hc := contDiffAt_logPotential_halfBall hf hF hsupp hr hβ hH'
  have hfc := (hH'.continuousOn hβ).mono (ball_subset_ball (half_le_self hr.le))
  have hx' : x ∈ ball x (r / 2) := mem_ball_self (half_pos hr)
  exact ⟨hc x hx', eqOn_laplacian_logPotential hf hF hsupp isOpen_ball hc hfc hx'⟩
