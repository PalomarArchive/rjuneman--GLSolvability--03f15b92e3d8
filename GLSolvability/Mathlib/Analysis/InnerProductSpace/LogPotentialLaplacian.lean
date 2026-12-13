/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
import GLSolvability.Mathlib.Analysis.InnerProductSpace.LogPotential
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Analysis.InnerProductSpace.Laplacian
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-!
# The logarithmic potential solves `Δ N f = f` in the sense of distributions

Node M9 of `BLUEPRINT.md` (second part). The function `(2π)⁻¹ log |z|` is the fundamental solution
of the Laplacian in the plane: `∫ log |z| Δφ(z) dz = 2π φ(0)` for every compactly supported `C²`
function `φ`. Consequently, for a bounded measurable `f` supported in a closed disc, the
logarithmic potential satisfies `∫ N f Δη = ∫ f η` for every compactly supported `C²` function
`η`.

## Main results

* `integral_log_norm_mul_laplacian`
* `integral_logPotential_mul_laplacian`
-/

open MeasureTheory Metric Real Set Filter InnerProductSpace Function
open scoped Laplacian RealInnerProductSpace Topology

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

/-- The Laplacian is continuous for a twice continuously differentiable function. -/
private theorem continuous_laplacian {φ : Plane → ℝ} (hφ : ContDiff ℝ 2 φ) :
    Continuous (Δ φ) := by
  rw [laplacian_eq_iteratedFDeriv_stdOrthonormalBasis]
  refine continuous_finsetSum _ fun i _ ↦ ?_
  have h := hφ.continuous_iteratedFDeriv'
  fun_prop

/-- The Laplacian vanishes off the topological support of the function. -/
private theorem support_laplacian_subset (φ : Plane → ℝ) : support (Δ φ) ⊆ tsupport φ := by
  intro x hx
  by_contra hn
  have hzero : iteratedFDeriv ℝ 2 φ x = 0 := by
    by_contra hne
    exact hn (support_iteratedFDeriv_subset 2 hne)
  exact hx (by simp [laplacian_eq_iteratedFDeriv_stdOrthonormalBasis, hzero])

/-- The smooth logarithmic kernel with positive regularization. -/
private def regularLog (ε : ℝ) (z : Plane) := log (‖z‖ ^ 2 + ε) / 2

private theorem contDiff_regularLog {ε : ℝ} (hε : 0 < ε) : ContDiff ℝ 2 (regularLog ε) := by
  have h : ContDiff ℝ 2 (fun z : Plane ↦ ‖z‖ ^ 2) := contDiff_norm_sq ℝ
  exact ((h.add contDiff_const).log
    (fun z ↦ (show 0 < ‖z‖ ^ 2 + ε by positivity).ne')).div_const 2

private theorem directional_regularLog {ε : ℝ} (hε : 0 < ε) (x v : Plane) :
    directional v (regularLog ε) x = ⟪x, v⟫ / (‖x‖ ^ 2 + ε) := by
  have h := ((hasStrictFDerivAt_norm_sq x).hasFDerivAt.add_const ε).log
    (show ‖x‖ ^ 2 + ε ≠ 0 by positivity)
  have hh := (h.const_mul (1 / 2 : ℝ)).fderiv
  have he : regularLog ε = fun z ↦ (1 / 2 : ℝ) * log (‖z‖ ^ 2 + ε) := by
    funext z
    dsimp [regularLog]
    ring
  unfold directional
  rw [he, hh]
  simp [two_nsmul, smul_eq_mul, div_eq_mul_inv]
  ring

private theorem directional_twice_regularLog {ε : ℝ} (hε : 0 < ε) (x v : Plane) :
    directional v (directional v (regularLog ε)) x =
      ‖v‖ ^ 2 / (‖x‖ ^ 2 + ε) - 2 * ⟪x, v⟫ ^ 2 / (‖x‖ ^ 2 + ε) ^ 2 := by
  let l (t : ℝ) := x + t • v
  have hl : HasDerivAt l v 0 := by
    have hh := (hasDerivAt_const (0 : ℝ) x).add ((hasDerivAt_id (0 : ℝ)).smul_const v)
    change HasDerivAt l (0 + 1 • v) 0 at hh
    simpa only [zero_add, one_smul] using hh
  have hl₀ : l 0 = x := by simp [l]
  have hnum := (innerSL ℝ v).hasFDerivAt.comp_hasDerivAt 0 hl
  have hden := hl.norm_sq.add_const ε
  have hdiv := hnum.div hden (show ‖l 0‖ ^ 2 + ε ≠ 0 by positivity)
  have hd := ((contDiff_directional (contDiff_regularLog hε) v).differentiable
    (by norm_num) (l 0)).hasFDerivAt.comp_hasDerivAt 0 hl
  have hfun : directional v (regularLog ε) ∘ l =
      fun t ↦ innerSL ℝ v (l t) / (‖l t‖ ^ 2 + ε) := by
    funext t
    rw [comp_apply, directional_regularLog hε, innerSL_apply_apply, real_inner_comm]
  rw [hfun] at hd
  have he := hd.unique hdiv
  change fderiv ℝ (directional v (regularLog ε)) x v = _
  rw [← hl₀, he]
  simp only [Function.comp_apply, hl₀, innerSL_apply_apply, real_inner_self_eq_norm_sq]
  rw [real_inner_comm v x]
  field_simp [show ‖x‖ ^ 2 + ε ≠ 0 by positivity]

/-- The Laplacian of the regularized log is a positive radial kernel. -/
private theorem laplacian_regularLog {ε : ℝ} (hε : 0 < ε) (x : Plane) :
    Δ (regularLog ε) x = 2 * ε / (‖x‖ ^ 2 + ε) ^ 2 := by
  let e := EuclideanSpace.basisFun (Fin 2) ℝ
  rw [laplacian_eq_iteratedFDeriv_orthonormalBasis _ e]
  simp_rw [← directional_twice (contDiff_regularLog hε), directional_twice_regularLog hε,
    e.norm_eq_one, one_pow, Finset.sum_sub_distrib, ← Finset.sum_div, ← Finset.mul_sum]
  have hsum : ∑ i, ⟪x, e i⟫ ^ 2 = ‖x‖ ^ 2 := by
    simpa only [Real.norm_eq_abs, sq_abs, real_inner_comm x] using e.sum_sq_norm_inner_right x
  rw [hsum]
  norm_num
  field_simp [show ‖x‖ ^ 2 + ε ≠ 0 by positivity]
  ring


/-- The radial density giving the Laplacian of the regularized log. -/
private def radialDensity (ε r : ℝ) : ℝ := 2 * ε / (r ^ 2 + ε) ^ 2

/-- At unit regularization the radial integral, including its Jacobian, equals one. -/
private theorem integral_radialDensity :
    ∫ r in Ioi (0 : ℝ), r * radialDensity 1 r = 1 := by
  let g (r : ℝ) := -((r ^ 2 + 1)⁻¹)
  have hd (r : ℝ) (_ : r ∈ Ici (0 : ℝ)) : HasDerivAt g (r * radialDensity 1 r) r := by
    have hh := ((((hasDerivAt_id r).pow 2).add_const 1).inv
      (show r ^ 2 + 1 ≠ 0 by positivity)).neg
    convert hh using 1 <;> try rfl
    simp [radialDensity]
    ring
  have ht : Tendsto (fun r : ℝ ↦ r ^ 2 + 1) atTop atTop :=
    tendsto_atTop_add_const_right _ _ (tendsto_pow_atTop (by norm_num : 2 ≠ 0))
  have hl : Tendsto g atTop (𝓝 0) := by
    simpa only [g, Function.comp_def, neg_zero] using (tendsto_inv_atTop_zero.comp ht).neg
  rw [integral_Ioi_of_hasDerivAt_of_nonneg' hd (fun r hr ↦ by
    have hr' : 0 < r := hr
    unfold radialDensity
    positivity) hl]
  norm_num [g]

/-- The planar density at unit regularization has mass `2π`. -/
private theorem integral_radialDensity_plane :
    ∫ z : Plane, radialDensity 1 ‖z‖ = 2 * π := by
  rw [integral_fun_norm_addHaar volume (radialDensity 1)]
  simp [Plane, Measure.real, smul_eq_mul, integral_radialDensity, ENNReal.toReal_ofReal,
    Real.pi_nonneg, nsmul_eq_mul]

/-- Rescaling the density moves the scaling factor into the test function. -/
private theorem integral_radialDensity_scale {s : ℝ} (hs : 0 < s) (φ : Plane → ℝ) :
    ∫ z : Plane, radialDensity (s ^ 2) ‖z‖ * φ z =
      ∫ z : Plane, radialDensity 1 ‖z‖ * φ (s • z) := by
  let f (z : Plane) := radialDensity (s ^ 2) ‖z‖ * φ z
  have he (z : Plane) : f (s • z) = (s ^ 2)⁻¹ * (radialDensity 1 ‖z‖ * φ (s • z)) := by
    simp only [f, radialDensity, norm_smul, Real.norm_eq_abs, abs_of_pos hs]
    have h : (s * ‖z‖) ^ 2 + s ^ 2 = s ^ 2 * (‖z‖ ^ 2 + 1) := by ring
    rw [h]
    field_simp [hs.ne', show ‖z‖ ^ 2 + 1 ≠ 0 by positivity]
  have hi := Measure.integral_comp_smul_of_nonneg volume f s (hR := hs.le)
  simp_rw [he] at hi
  rw [integral_const_mul] at hi
  simp only [Plane, finrank_euclideanSpace_fin, smul_eq_mul] at hi
  exact ((mul_left_cancel₀ (inv_ne_zero (pow_ne_zero 2 hs.ne')) hi)).symm

/-- A continuous compactly supported scalar function is bounded. -/
private theorem exists_bound_of_compactSupport {f : Plane → ℝ} (hf : Continuous f)
    (hc : HasCompactSupport f) : ∃ M ≥ 0, ∀ x, ‖f x‖ ≤ M := by
  obtain ⟨M, hM⟩ := hc.isCompact.exists_bound_of_continuousOn hf.continuousOn
  refine ⟨max M 0, le_max_right _ _, fun x ↦ ?_⟩
  by_cases hx : x ∈ tsupport f
  · exact (hM x hx).trans (le_max_left _ _)
  · rw [image_eq_zero_of_notMem_tsupport hx, norm_zero]
    exact le_max_right _ _

private def scale (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)

private theorem scale_pos (n : ℕ) : 0 < scale n := by unfold scale; positivity

private theorem scale_le_one (n : ℕ) : scale n ≤ 1 := by
  unfold scale
  exact div_le_one_of_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n]) (by positivity)

private theorem tendsto_scale : Tendsto scale atTop (𝓝 0) :=
  tendsto_one_div_add_atTop_nhds_zero_nat

/-- The rescaled radial densities converge to a point mass. -/
private theorem tendsto_integral_radialDensity {φ : Plane → ℝ} (hφ : Continuous φ)
    (hφc : HasCompactSupport φ) :
    Tendsto (fun n ↦ ∫ z : Plane, radialDensity (scale n ^ 2) ‖z‖ * φ z)
      atTop (𝓝 (2 * π * φ 0)) := by
  obtain ⟨M, _, hM⟩ := exists_bound_of_compactSupport hφ hφc
  have hi : Integrable (fun z : Plane ↦ radialDensity 1 ‖z‖) := by
    by_contra hn
    have hh := integral_undef hn
    rw [integral_radialDensity_plane] at hh
    exact two_pi_pos.ne' hh
  have hm : Continuous (fun z : Plane ↦ radialDensity 1 ‖z‖) := by
    unfold radialDensity
    exact continuous_const.div (by fun_prop) fun z ↦ by positivity
  simp_rw [integral_radialDensity_scale (scale_pos _)]
  rw [← integral_radialDensity_plane, ← integral_mul_const]
  apply tendsto_integral_of_dominated_convergence (fun z : Plane ↦ radialDensity 1 ‖z‖ * M)
  · intro n
    exact (hm.mul (hφ.comp (continuous_id.const_smul (scale n)))).aestronglyMeasurable
  · exact hi.mul_const M
  · intro n
    exact Eventually.of_forall fun z ↦ by
      rw [norm_mul, Real.norm_of_nonneg (show 0 ≤ radialDensity 1 ‖z‖ by
        unfold radialDensity; positivity)]
      exact mul_le_mul_of_nonneg_left (hM _) (by unfold radialDensity; positivity)
  · exact Eventually.of_forall fun z ↦ by
      have hh := tendsto_scale.smul (tendsto_const_nhds (x := z))
      rw [zero_smul] at hh
      exact (hφ.continuousAt.tendsto.comp hh).const_mul _

/-- The logarithm is integrable on a bounded ball around its singularity. -/
private theorem integrableOn_log_norm (R : ℝ) :
    IntegrableOn (fun z : Plane ↦ log ‖z‖) (ball 0 R) := by
  have hi : IntegrableOn (fun z : Plane ↦ ‖z‖⁻¹) (ball 0 R) := by
    refine integrableOn_ball_of_norm_le_rpow (by simp [Plane]) (α := 1) (C := 1)
      (by simp [Plane]) ?_ continuous_norm.measurable.inv.aestronglyMeasurable
    exact Eventually.of_forall fun z ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), one_mul, Real.rpow_neg_one]
  have hb : IntegrableOn (fun z : Plane ↦ R + ‖z‖⁻¹) (ball 0 R) :=
    (integrableOn_const measure_ball_lt_top.ne).add hi
  apply hb.mono' (Real.measurable_log.comp continuous_norm.measurable).aestronglyMeasurable
  filter_upwards [self_mem_ae_restrict (measurableSet_ball : MeasurableSet (ball (0 : Plane) R)),
    ae_restrict_of_ae (volume.ae_ne (0 : Plane))] with z hz hne
  have h := mem_ball_zero_iff.mp hz
  have hr := norm_pos_iff.mpr hne
  change ‖log ‖z‖‖ ≤ R + ‖z‖⁻¹
  rw [Real.norm_eq_abs, abs_le]
  constructor
  · have hh := Real.log_le_sub_one_of_pos (inv_pos.mpr hr)
    rw [Real.log_inv] at hh
    linarith
  · linarith [Real.log_le_sub_one_of_pos hr, inv_nonneg.mpr hr.le]

/-- An integrable bound for the regularized logarithms on a fixed ball. -/
private theorem norm_regularLog_le {R ε : ℝ} (hε : 0 ≤ ε) (hε₁ : ε ≤ 1) {z : Plane}
    (hz : z ∈ ball 0 R) (hne : z ≠ 0) : ‖regularLog ε z‖ ≤ |log ‖z‖| + R ^ 2 := by
  have hr := norm_pos_iff.mpr hne
  have hR := mem_ball_zero_iff.mp hz
  have hl : log ‖z‖ ≤ regularLog ε z := by
    have hh := Real.log_le_log (show 0 < ‖z‖ ^ 2 by positivity)
      (le_add_of_nonneg_right (a := ‖z‖ ^ 2) hε)
    rw [Real.log_pow, Nat.cast_ofNat] at hh
    dsimp [regularLog]
    linarith
  have hu : regularLog ε z ≤ R ^ 2 := by
    have hh := Real.log_le_sub_one_of_pos (show 0 < ‖z‖ ^ 2 + ε by positivity)
    dsimp [regularLog]
    nlinarith [mul_nonneg (sub_nonneg.mpr hR.le) (add_nonneg hr.le (hr.trans hR).le)]
  rw [Real.norm_eq_abs, abs_le]
  constructor <;> linarith [neg_abs_le (log ‖z‖), le_abs_self (log ‖z‖), sq_nonneg R]

/-- The regularized potentials converge against a bounded test function of compact support. -/
private theorem tendsto_integral_regularLog {g : Plane → ℝ} (hg : Continuous g)
    (hgc : HasCompactSupport g) :
    Tendsto (fun n ↦ ∫ z, regularLog (scale n ^ 2) z * g z)
      atTop (𝓝 (∫ z, log ‖z‖ * g z)) := by
  obtain ⟨R, hR⟩ := hgc.isCompact.isBounded.subset_ball (0 : Plane)
  obtain ⟨M, hM₀, hM⟩ := exists_bound_of_compactSupport hg hgc
  let S := ball (0 : Plane) R
  let μ : Measure Plane := volume.restrict S
  have hout (z : Plane) (hz : z ∉ S) : g z = 0 :=
    image_eq_zero_of_notMem_tsupport (fun h ↦ hz (hR h))
  have hlog : IntegrableOn (fun z : Plane ↦ |log ‖z‖|) S := by
    simpa only [S, IntegrableOn, Real.norm_eq_abs] using (integrableOn_log_norm R).norm
  have hb : Integrable (fun z : Plane ↦ (|log ‖z‖| + R ^ 2) * M) μ :=
    (hlog.add (integrableOn_const (s := S) measure_ball_lt_top.ne)).mul_const M
  have hne : ∀ᵐ z ∂μ, z ≠ 0 := ae_restrict_of_ae (volume.ae_ne (0 : Plane))
  have hlim := tendsto_integral_of_dominated_convergence
    (fun z : Plane ↦ (|log ‖z‖| + R ^ 2) * M)
    (F := fun n z ↦ regularLog (scale n ^ 2) z * g z)
    (f := fun z ↦ log ‖z‖ * g z)
    (fun n ↦
      ((contDiff_regularLog (pow_pos (scale_pos n) 2)).continuous.mul hg).aestronglyMeasurable)
    hb
    (fun n ↦ by
      filter_upwards [self_mem_ae_restrict (measurableSet_ball : MeasurableSet S), hne]
        with z hz hne'
      rw [norm_mul]
      exact mul_le_mul (norm_regularLog_le (sq_nonneg _)
        (pow_le_one₀ (scale_pos n).le (scale_le_one n)) hz hne') (hM z) (norm_nonneg _)
        (by positivity))
    (hne.mono fun z hz ↦ by
      have hc : ContinuousAt (fun e : ℝ ↦ regularLog e z) 0 :=
        ((show ContinuousAt (fun e : ℝ ↦ ‖z‖ ^ 2 + e) 0 by fun_prop).log
          (by simpa using pow_ne_zero 2 (norm_ne_zero_iff.mpr hz))).div_const 2
      have ht := (hc.tendsto.comp (by simpa using tendsto_scale.pow 2)).mul_const (g z)
      simpa only [regularLog, Function.comp_def, add_zero, Real.log_pow, Nat.cast_ofNat,
        mul_div_cancel_left₀
        _ (show (2 : ℝ) ≠ 0 by norm_num)] using ht)
  have he (k : Plane → ℝ) : (∫ z, k z * g z ∂μ) = ∫ z, k z * g z :=
    setIntegral_eq_integral_of_forall_compl_eq_zero fun z hz ↦ by rw [hout z hz, mul_zero]
  simpa only [he] using hlim

/-- **The fundamental solution of the Laplacian in the plane** (blueprint M9): for a compactly
supported `C²` function `φ` on `ℝ²`, `∫ log |z| Δφ(z) dz = 2π φ(0)`. -/
theorem integral_log_norm_mul_laplacian {φ : EuclideanSpace ℝ (Fin 2) → ℝ} (hφ : ContDiff ℝ 2 φ)
    (hφc : HasCompactSupport φ) : ∫ z, log ‖z‖ * Δ φ z = 2 * π * φ 0 := by
  have hΔc : HasCompactSupport (Δ φ) :=
    HasCompactSupport.of_support_subset_isCompact hφc.isCompact (support_laplacian_subset φ)
  apply tendsto_nhds_unique (tendsto_integral_regularLog (continuous_laplacian hφ) hΔc)
  refine (tendsto_integral_radialDensity hφ.continuous hφc).congr fun n ↦ ?_
  have hn := pow_pos (scale_pos n) 2
  rw [integral_mul_laplacian_eq (contDiff_regularLog hn) hφ hφc]
  simp only [laplacian_regularLog hn, radialDensity]

/-- Translation commutes with the Laplacian. -/
private theorem laplacian_translate (η : Plane → ℝ) (y z : Plane) :
    Δ (fun t ↦ η (y + t)) z = Δ η (y + z) := by
  simp only [laplacian_eq_iteratedFDeriv_stdOrthonormalBasis, iteratedFDeriv_comp_add_left]

/-- The fundamental solution identity with a singularity at an arbitrary point. -/
private theorem integral_log_sub_mul_laplacian {η : Plane → ℝ} (hη : ContDiff ℝ 2 η)
    (hηc : HasCompactSupport η) (y : Plane) :
    ∫ x, log ‖x - y‖ * Δ η x = 2 * π * η y := by
  let ψ : Plane → ℝ := fun z ↦ η (y + z)
  have hψ : ContDiff ℝ 2 ψ := hη.comp (contDiff_const.add contDiff_id)
  have hψc : HasCompactSupport ψ := by
    refine HasCompactSupport.intro (hηc.isCompact.image (by fun_prop :
      Continuous (fun x : Plane ↦ -y + x))) fun z hz ↦ ?_
    change η (y + z) = 0
    apply image_eq_zero_of_notMem_tsupport
    intro ht
    exact hz ⟨y + z, ht, by simp [← add_assoc]⟩
  have he (z : Plane) : log ‖(y + z) - y‖ * Δ η (y + z) = log ‖z‖ * Δ ψ z := by
    rw [show (y + z) - y = z by abel]
    exact congrArg (log ‖z‖ * ·) (laplacian_translate η y z).symm
  calc
    _ = ∫ z, log ‖(y + z) - y‖ * Δ η (y + z) := (integral_add_left_eq_self _ y).symm
    _ = ∫ z, log ‖z‖ * Δ ψ z := integral_congr_ae (Eventually.of_forall he)
    _ = _ := by simpa [ψ] using integral_log_norm_mul_laplacian hψ hψc

/-- The integral of the translated logarithm against a bounded test function is locally uniform
in the position of the singularity. -/
private theorem translated_log_estimate {g : Plane → ℝ} (hg : Continuous g)
    {R A M : ℝ} (hs : support g ⊆ ball 0 R) (hM : ∀ x, ‖g x‖ ≤ M)
    {y : Plane} (hy : ‖y‖ ≤ A) :
    Integrable (fun x ↦ log ‖x - y‖ * g x) ∧
      (∫ x, ‖log ‖x - y‖ * g x‖) ≤ M * ∫ z in ball (0 : Plane) (R + A), |log ‖z‖| := by
  let S := ball (0 : Plane) (R + A)
  let H (z : Plane) := log ‖z‖ * g (y + z)
  have hout (z : Plane) (hz : z ∉ S) : H z = 0 := by
    have h : g (y + z) = 0 := by
      by_contra hn
      have hh := mem_ball_zero_iff.mp (hs hn)
      have htri := norm_sub_le (y + z) y
      have he : (y + z) - y = z := by abel
      rw [he] at htri
      exact hz (mem_ball_zero_iff.mpr (htri.trans_lt (add_lt_add_of_lt_of_le hh hy)))
    simp [H, h]
  have hlog := integrableOn_log_norm (R + A)
  have hb (z : Plane) : ‖H z‖ ≤ M * ‖log ‖z‖‖ := by
    change ‖log ‖z‖ * g (y + z)‖ ≤ _
    rw [norm_mul, mul_comm M]
    exact mul_le_mul_of_nonneg_left (hM _) (norm_nonneg _)
  have hHi : IntegrableOn H S :=
    (hlog.norm.const_mul M).mono'
      (((Real.measurable_log.comp continuous_norm.measurable).mul
        (hg.comp (continuous_const.add continuous_id)).measurable).aestronglyMeasurable)
      (Eventually.of_forall hb)
  constructor
  · have hi := hHi.integrable_of_forall_notMem_eq_zero hout
    have hh := hi.comp_add_left (-y)
    simpa [H, sub_eq_add_neg, add_comm, add_left_comm, add_assoc] using hh
  · have he (z : Plane) : ‖log ‖(y + z) - y‖ * g (y + z)‖ = ‖H z‖ := by
      rw [show (y + z) - y = z by abel]
    calc
      _ = ∫ z, ‖log ‖(y + z) - y‖ * g (y + z)‖ := (integral_add_left_eq_self _ y).symm
      _ = ∫ z, ‖H z‖ := integral_congr_ae (Eventually.of_forall he)
      _ = ∫ z in S, ‖H z‖ :=
        (setIntegral_eq_integral_of_forall_compl_eq_zero fun z hz ↦ by
          simp [hout z hz]).symm
      _ ≤ ∫ z in S, M * ‖log ‖z‖‖ := integral_mono hHi.norm (hlog.norm.const_mul M) hb
      _ = _ := by simp only [integral_const_mul, Real.norm_eq_abs, S]

/-- The joint integrand for the distributional identity is integrable. -/
private theorem integrable_prod_log_mul {f g : Plane → ℝ} {a F : ℝ}
    (hf : AEStronglyMeasurable f volume) (hF : ∀ y, |f y| ≤ F)
    (hsupp : support f ⊆ closedBall 0 a) (hg : Continuous g) (hgc : HasCompactSupport g) :
    Integrable (fun p : Plane × Plane ↦ (log ‖p.1 - p.2‖ * g p.1) * f p.2)
      (volume.prod volume) := by
  obtain ⟨R, hR⟩ := hgc.isCompact.isBounded.subset_ball (0 : Plane)
  obtain ⟨M, hM₀, hM⟩ := exists_bound_of_compactSupport hg hgc
  let H (p : Plane × Plane) := (log ‖p.1 - p.2‖ * g p.1) * f p.2
  have hm₀ : Measurable (fun p : Plane × Plane ↦ log ‖p.1 - p.2‖) :=
    Real.measurable_log.comp ((continuous_fst.sub continuous_snd).norm.measurable)
  have hm : AEStronglyMeasurable H (volume.prod volume) :=
    (hm₀.aestronglyMeasurable.mul hg.aestronglyMeasurable.comp_fst).mul hf.comp_snd
  have hz (y : Plane) (hy : y ∉ closedBall (0 : Plane) a) : f y = 0 := by
    by_contra hn
    exact hy (hsupp hn)
  have hslice {y : Plane} (hy : y ∈ closedBall (0 : Plane) a) :=
    translated_log_estimate hg (subset_closure.trans hR) hM (mem_closedBall_zero_iff.mp hy)
  refine (integrable_prod_iff' hm).mpr ⟨Eventually.of_forall fun y ↦ ?_, ?_⟩
  · by_cases hy : y ∈ closedBall (0 : Plane) a
    · exact (hslice hy).1.mul_const (f y)
    · simp [H, hz y hy]
  · let C := (M * ∫ z in ball (0 : Plane) (R + a), |log ‖z‖|) * F
    have hb : ∀ y ∈ closedBall (0 : Plane) a, ‖∫ x, ‖H (x, y)‖‖ ≤ C := by
      intro y hy
      have he (x : Plane) : ‖H (x, y)‖ = ‖log ‖x - y‖ * g x‖ * |f y| :=
        norm_mul _ _
      simp_rw [he, integral_mul_const]
      have hnon : 0 ≤ ∫ x, ‖log ‖x - y‖ * g x‖ := integral_nonneg fun _ ↦ norm_nonneg _
      rw [Real.norm_of_nonneg (mul_nonneg hnon (abs_nonneg _))]
      exact mul_le_mul (hslice hy).2 (hF y) (abs_nonneg _)
        (mul_nonneg hM₀ (integral_nonneg fun _ ↦ abs_nonneg _))
    have hout (y : Plane) (hy : y ∉ closedBall (0 : Plane) a) :
        (∫ x, ‖H (x, y)‖) = 0 := by simp [H, hz y hy]
    apply IntegrableOn.integrable_of_forall_notMem_eq_zero _ hout
    apply (integrableOn_const (C := C) measure_closedBall_lt_top.ne).mono'
      (hm.norm.prod_swap.integral_prod_right'.mono_measure Measure.restrict_le_self)
    filter_upwards [self_mem_ae_restrict
      (measurableSet_closedBall : MeasurableSet (closedBall (0 : Plane) a))] with y hy
    exact hb y hy

/-- **The logarithmic potential is a distributional solution of `Δ N f = f`** (blueprint M9): for
bounded measurable `f` supported in a closed disc and every compactly supported `C²` function `η`,
`∫ N f Δη = ∫ f η`. -/
theorem integral_logPotential_mul_laplacian {f : EuclideanSpace ℝ (Fin 2) → ℝ} {a F : ℝ}
    (hf : AEStronglyMeasurable f volume) (hF : ∀ y, |f y| ≤ F)
    (hsupp : Function.support f ⊆ closedBall 0 a) {η : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hη : ContDiff ℝ 2 η) (hηc : HasCompactSupport η) :
    ∫ x, logPotential f x * Δ η x = ∫ x, f x * η x := by
  have hΔc : HasCompactSupport (Δ η) :=
    HasCompactSupport.of_support_subset_isCompact hηc.isCompact (support_laplacian_subset η)
  have hi := integrable_prod_log_mul hf hF hsupp (continuous_laplacian hη) hΔc
  calc
    _ = (2 * π)⁻¹ * ∫ x, ∫ y, (log ‖x - y‖ * Δ η x) * f y := by
      rw [← integral_const_mul]
      apply integral_congr_ae
      exact Eventually.of_forall fun x ↦ by
        change ((2 * π)⁻¹ * ∫ y, log ‖x - y‖ * f y) * Δ η x =
          (2 * π)⁻¹ * ∫ y, (log ‖x - y‖ * Δ η x) * f y
        simp_rw [mul_right_comm (log ‖x - _‖), integral_mul_const]
        ring
    _ = (2 * π)⁻¹ * ∫ y, ∫ x, (log ‖x - y‖ * Δ η x) * f y := by
      rw [integral_integral_swap hi]
    _ = _ := by
      simp_rw [integral_mul_const, integral_log_sub_mul_laplacian hη hηc]
      rw [← integral_const_mul]
      apply integral_congr_ae
      exact Eventually.of_forall fun y ↦ by
        change (2 * π)⁻¹ * ((2 * π) * η y * f y) = f y * η y
        rw [mul_assoc (2 * π), ← mul_assoc, inv_mul_cancel₀ two_pi_pos.ne', one_mul, mul_comm]

end
