/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
import GLSolvability.Infra.Fourier.Modes
import GLSolvability.Infra.Setup.Norms
import GLSolvability.Infra.Setup.Vortex
import GLSolvability.Mathlib.Analysis.Fourier.Fejer
import GLSolvability.Infra.Setup.Holder
import GLSolvability.Mathlib.Analysis.InnerProductSpace.PolarRepresentation

/-!
# Fejér truncation of the high-mode datum

Node F8 of `BLUEPRINT.md` (Note §6(d), second part). For a field `H` on `ℝ²` set
`H_N(x) = (2π)⁻¹ ∫_{−π}^{π} F_N(t) e^{it} H(R_{−t} x) dt`, with `F_N` the Fejér kernel (M5) and
`R_t` the rotation by `t`. Since `W(R_{−t} x) = e^{−it} W(x)` (G1), on each circle
`H_N/(iW)` is the Fejér mean of `H/(iW)`: its modes are those of `H/(iW)` with `|j| ≤ N`, weighted
by `1 − |j|/(N + 1)`. Rotation invariance of the disc and of the norm gives that `H_N` is locally
Hölder with the exponent of `H`, `‖H_N‖_** ≤ ‖H‖_**`, and `H_N → H` locally uniformly.

## Main definitions

* `GLSolvability.fejerTruncation`

## Main results

* `GLSolvability.IsVortexProfile.psi_fejerTruncation_polar`
* `GLSolvability.IsVortexProfile.angularMode_psi_fejerTruncation`
* `GLSolvability.IsVortexProfile.isFiniteAngularSum_psi_fejerTruncation`
* `GLSolvability.locallyHolder_fejerTruncation`
* `GLSolvability.IsVortexProfile.normStarStar_fejerTruncation_le`
* `GLSolvability.tendstoLocallyUniformly_fejerTruncation`
-/

open Set Metric Filter Real
open EuclideanSpace (polar planeRotation)
open scoped Topology NNReal ENNReal

noncomputable section

namespace GLSolvability

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

variable {w : ℝ → ℝ}

/-- The **Fejér truncation** `H_N(x) = (2π)⁻¹ ∫_{−π}^{π} F_N(t) e^{it} H(R_{−t} x) dt` (Note §6(d),
blueprint F8). -/
def fejerTruncation (N : ℕ) (H : ℝ² → ℂ) (x : ℝ²) : ℂ :=
  (2 * π)⁻¹ • ∫ t in -π..π,
    (fejerKernel N t : ℂ) * (Complex.exp (t * Complex.I) * H (planeRotation (-t) x))

/-! ### Helpers -/

private theorem planeRotation_neg_polar (t r θ : ℝ) :
    planeRotation (-t) (polar r θ) = polar r (θ - t) := by
  rw [EuclideanSpace.planeRotation_polar, sub_eq_add_neg]

private theorem continuous_polar_angle (r : ℝ) : Continuous (fun θ ↦ polar r θ) := by
  unfold EuclideanSpace.polar
  fun_prop

private theorem norm_polar_of_pos {r : ℝ} (hr : 0 < r) (θ : ℝ) : ‖polar r θ‖ = r := by
  rw [EuclideanSpace.norm_polar, abs_of_pos hr]

private theorem continuous_rotation_joint :
    Continuous (fun p : ℝ × ℝ² ↦ planeRotation (-p.1) p.2) := by
  simp only [EuclideanSpace.planeRotation, LinearIsometryEquiv.trans_apply, rotation_apply,
    Circle.coe_exp]
  fun_prop

private theorem continuous_kernel (N : ℕ) : Continuous (fun t ↦ (fejerKernel N t : ℂ)) :=
  Complex.continuous_ofReal.comp (continuous_fejerKernel N)

private theorem norm_kernel_mul (N : ℕ) (t : ℝ) (z : ℂ) :
    ‖(fejerKernel N t : ℂ) * z‖ = fejerKernel N t * ‖z‖ := by
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (fejerKernel_nonneg N t)]

/-- A Fejér average of a function bounded by `M` is bounded by `M` (no integrability needed). -/
private theorem norm_fejer_le (N : ℕ) {f : ℝ → ℂ} {M : ℝ} (hM : ∀ t, ‖f t‖ ≤ M) :
    ‖(2 * π)⁻¹ • ∫ t in -π..π, (fejerKernel N t : ℂ) * f t‖ ≤ M := by
  have hle : ‖∫ t in -π..π, (fejerKernel N t : ℂ) * f t‖ ≤ ∫ t in -π..π, fejerKernel N t * M := by
    apply intervalIntegral.norm_integral_le_of_norm_le (neg_le_self pi_pos.le)
    · refine Filter.Eventually.of_forall fun t _ ↦ ?_
      rw [norm_kernel_mul]
      exact mul_le_mul_of_nonneg_left (hM t) (fejerKernel_nonneg N t)
    · exact ((continuous_fejerKernel N).mul continuous_const).intervalIntegrable _ _
  rw [intervalIntegral.integral_mul_const, integral_fejerKernel] at hle
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr two_pi_pos)]
  calc (2 * π)⁻¹ * ‖∫ t in -π..π, (fejerKernel N t : ℂ) * f t‖ ≤ (2 * π)⁻¹ * (2 * π * M) :=
        mul_le_mul_of_nonneg_left hle (inv_nonneg.mpr two_pi_pos.le)
    _ = M := by field_simp

/-- The real version of `norm_fejer_le`. -/
private theorem abs_fejer_le (N : ℕ) {u : ℝ → ℝ} {M : ℝ} (hM : ∀ t, |u t| ≤ M) :
    |(2 * π)⁻¹ * ∫ t in -π..π, fejerKernel N t * u t| ≤ M := by
  have h := norm_fejer_le N (f := fun t ↦ (u t : ℂ)) (M := M) fun t ↦ by
    simpa only [Complex.norm_real, Real.norm_eq_abs] using hM t
  have he : (2 * π)⁻¹ • ∫ t in -π..π, (fejerKernel N t : ℂ) * (u t : ℂ) =
      (((2 * π)⁻¹ * ∫ t in -π..π, fejerKernel N t * u t : ℝ) : ℂ) := by
    simp_rw [← Complex.ofReal_mul]
    rw [intervalIntegral.integral_ofReal, Complex.real_smul, Complex.ofReal_mul]
  rwa [he, Complex.norm_real, Real.norm_eq_abs] at h

private theorem re_fejerMean {g : ℝ → ℂ} (hg : Continuous g) (N : ℕ) (θ : ℝ) :
    (fejerMean N g θ).re = (2 * π)⁻¹ * ∫ t in -π..π, fejerKernel N t * (g (θ - t)).re := by
  have hi : IntervalIntegrable (fun t ↦ (fejerKernel N t : ℂ) * g (θ - t))
      MeasureTheory.volume (-π) π :=
    ((continuous_kernel N).mul (hg.comp (by fun_prop))).intervalIntegrable _ _
  rw [fejerMean, Complex.smul_re, smul_eq_mul]
  congr 1
  refine (Complex.reCLM.intervalIntegral_comp_comm hi).symm.trans ?_
  apply intervalIntegral.integral_congr
  intro t _
  simp

private theorem im_fejerMean {g : ℝ → ℂ} (hg : Continuous g) (N : ℕ) (θ : ℝ) :
    (fejerMean N g θ).im = (2 * π)⁻¹ * ∫ t in -π..π, fejerKernel N t * (g (θ - t)).im := by
  have hi : IntervalIntegrable (fun t ↦ (fejerKernel N t : ℂ) * g (θ - t))
      MeasureTheory.volume (-π) π :=
    ((continuous_kernel N).mul (hg.comp (by fun_prop))).intervalIntegrable _ _
  rw [fejerMean, Complex.smul_im, smul_eq_mul]
  congr 1
  refine (Complex.imCLM.intervalIntegral_comp_comm hi).symm.trans ?_
  apply intervalIntegral.integral_congr
  intro t _
  simp

/-- The vortex is continuous away from the origin. -/
private theorem continuousAt_vortex (hw : IsVortexProfile w) {x : ℝ²} (hx : x ≠ 0) :
    ContinuousAt (vortex w) x := by
  have hev : vortex w =ᶠ[𝓝 x]
      fun y ↦ (w ‖y‖ : ℂ) * ((y 0 : ℂ) + (y 1 : ℂ) * Complex.I) / (‖y‖ : ℂ) := by
    filter_upwards [isOpen_ne.mem_nhds hx] with y hy
    rw [vortex, if_neg hy]
  refine ContinuousAt.congr ?_ hev.symm
  have hwn : Continuous (fun y : ℝ² ↦ w ‖y‖) :=
    hw.continuousOn.comp_continuous continuous_norm fun y ↦ norm_nonneg y
  refine ContinuousAt.div ?_ (by fun_prop) (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hx))
  exact ((Complex.continuous_ofReal.comp hwn).mul (by fun_prop)).continuousAt

private theorem continuousAt_psi (hw : IsVortexProfile w) {H : ℝ² → ℂ} (hH : Continuous H)
    {x : ℝ²} (hx : x ≠ 0) : ContinuousAt (psi w H) x :=
  hH.continuousAt.div (continuousAt_const.mul (continuousAt_vortex hw hx))
    (mul_ne_zero Complex.I_ne_zero (hw.vortex_ne_zero hx))

private theorem psi_polar_eq (H : ℝ² → ℂ) {r : ℝ} (hr : 0 < r) (θ : ℝ) :
    psi w H (polar r θ) = H (polar r θ) / (Complex.I * (w r * Complex.exp (θ * Complex.I))) := by
  rw [psi, vortex_polar w hr]

private theorem continuous_psi_polar (hw : IsVortexProfile w) {H : ℝ² → ℂ} (hH : Continuous H)
    {r : ℝ} (hr : 0 < r) : Continuous (fun φ ↦ psi w H (polar r φ)) := by
  have hwr : (w r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hw.pos hr).ne'
  simp_rw [psi_polar_eq H hr]
  exact (hH.comp (continuous_polar_angle r)).div (by fun_prop)
    fun φ ↦ mul_ne_zero Complex.I_ne_zero (mul_ne_zero hwr (Complex.exp_ne_zero _))

private theorem periodic_comp_polar (q : ℝ² → ℂ) (r : ℝ) :
    Function.Periodic (fun φ ↦ q (polar r φ)) (2 * π) := by
  intro φ
  simp only [EuclideanSpace.polar, cos_add_two_pi, sin_add_two_pi]

private theorem continuousOn_angularMode_Ioi (hw : IsVortexProfile w) {H : ℝ² → ℂ}
    (hH : Continuous H) (j : ℤ) : ContinuousOn (angularMode (psi w H) j) (Ioi 0) := by
  intro r₀ hr₀
  have hq : ContinuousOn (psi w H) {x | 0 < ‖x‖ ∧ ‖x‖ < r₀ + 1} := fun x hx ↦
    (continuousAt_psi hw hH (norm_pos_iff.mp hx.1)).continuousWithinAt
  exact ((continuousOn_angularMode le_rfl hq j).continuousAt
    (Ioo_mem_nhds (mem_Ioi.mp hr₀) (by linarith))).continuousWithinAt

/-- At the origin the truncation only sees `H(0)`; in particular it vanishes when `H(0) = 0`. -/
theorem fejerTruncation_apply_zero {H : ℝ² → ℂ} (hH : H 0 = 0) (N : ℕ) :
    fejerTruncation N H 0 = 0 := by
  simp [fejerTruncation, hH]

/-- The mode `−1` of `H/(iW)` is the circle average of `H` divided by `i w(r)`. -/
private theorem angularMode_psi_neg_one (H : ℝ² → ℂ) {r : ℝ} (hr : 0 < r) :
    angularMode (psi w H) (-1) r =
      (Complex.I * w r)⁻¹ * ((2 * π)⁻¹ • ∫ θ in -π..π, H (polar r θ)) := by
  by_cases hw0 : (w r : ℂ) = 0
  · rw [angularMode, fourierCoeffOn_eq_integral]
    simp [psi_polar_eq H hr, hw0]
  rw [angularMode, fourierCoeffOn_eq_integral, show π - -π = 2 * π by ring, one_div,
    mul_smul_comm, ← intervalIntegral.integral_const_mul]
  congr 1
  apply intervalIntegral.integral_congr
  intro θ _
  simp only [neg_neg, fourier_coe_apply, psi_polar_eq H hr, smul_eq_mul]
  have he : Complex.exp (2 * π * Complex.I * ((1 : ℤ) : ℂ) * (θ : ℂ) / ((2 * π : ℝ) : ℂ)) =
      Complex.exp (θ * Complex.I) := by
    congr 1
    push_cast
    field_simp
  rw [he]
  field_simp

/-- A continuous field whose quotient `H/(iW)` has no mode `−1` (for instance modes `≥ 2`) vanishes
at the origin: the mode `−1` of `H/(iW)` on the circle of radius `r` is the circle average of `H`
divided by `i w(r)`. (Continuity on the circles is needed: the interval integral of a
non-measurable function is `0`.) -/
theorem IsVortexProfile.eq_zero_of_hasModesAtLeast (hw : IsVortexProfile w) {H : ℝ² → ℂ}
    (hH : Continuous H) {m : ℕ} (hm : 2 ≤ m) (hmodes : HasModesAtLeast (psi w H) m (Ioi 0)) :
    H 0 = 0 := by
  have hint : ∀ r, 0 < r → ∫ θ in -π..π, H (polar r θ) = 0 := by
    intro r hr
    have h := hmodes r hr (-1) (by simp; omega)
    rw [angularMode_psi_neg_one H hr] at h
    have hwr : (w r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hw.pos hr).ne'
    have hc : (Complex.I * w r)⁻¹ ≠ 0 := inv_ne_zero (mul_ne_zero Complex.I_ne_zero hwr)
    have h2 := (mul_eq_zero.mp h).resolve_left hc
    exact (smul_eq_zero.mp h2).resolve_left (inv_ne_zero two_pi_pos.ne')
  by_contra h0
  have hpos : 0 < ‖H 0‖ := norm_pos_iff.mpr h0
  obtain ⟨δ, hδ, hball⟩ := Metric.continuousAt_iff.mp hH.continuousAt (‖H 0‖ / 2) (by positivity)
  have hr : 0 < δ / 2 := by positivity
  have hbound : ‖∫ θ in -π..π, (H (polar (δ / 2) θ) - H 0)‖ ≤ ‖H 0‖ / 2 * |π - -π| := by
    apply intervalIntegral.norm_integral_le_of_norm_le_const
    intro θ _
    rw [← dist_eq_norm]
    refine (hball ?_).le
    rw [dist_zero_right, norm_polar_of_pos hr]
    linarith
  have hi : IntervalIntegrable (fun θ ↦ H (polar (δ / 2) θ)) MeasureTheory.volume (-π) π :=
    (hH.comp (continuous_polar_angle _)).intervalIntegrable _ _
  rw [intervalIntegral.integral_sub hi intervalIntegrable_const, hint _ hr,
    intervalIntegral.integral_const, zero_sub, norm_neg, norm_smul, show π - -π = 2 * π by ring,
    Real.norm_eq_abs, abs_of_pos two_pi_pos] at hbound
  nlinarith [two_pi_pos]

/-- **Polar form** (blueprint F8): on the circle of radius `r > 0`, `H_N/(iW)` is the Fejér mean of
`H/(iW)`. -/
theorem IsVortexProfile.psi_fejerTruncation_polar (hw : IsVortexProfile w) (N : ℕ) (H : ℝ² → ℂ)
    {r : ℝ} (hr : 0 < r) (θ : ℝ) :
    psi w (fejerTruncation N H) (polar r θ) = fejerMean N (fun φ ↦ psi w H (polar r φ)) θ := by
  have hwr : (w r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hw.pos hr).ne'
  simp only [psi_polar_eq _ hr, fejerTruncation, fejerMean, planeRotation_neg_polar]
  rw [smul_div_assoc, ← intervalIntegral.integral_div]
  congr 1
  apply intervalIntegral.integral_congr
  intro t _
  simp only
  rw [show ((θ - t : ℝ) : ℂ) * Complex.I = θ * Complex.I - t * Complex.I by push_cast; ring,
    Complex.exp_sub]
  have h1 := Complex.exp_ne_zero (θ * Complex.I)
  have h2 := Complex.exp_ne_zero (t * Complex.I)
  field_simp

private theorem fun_psi_fejerTruncation (hw : IsVortexProfile w) (N : ℕ) (H : ℝ² → ℂ)
    {r : ℝ} (hr : 0 < r) :
    (fun θ ↦ psi w (fejerTruncation N H) (polar r θ)) =
      fejerMean N (fun φ ↦ psi w H (polar r φ)) :=
  funext (IsVortexProfile.psi_fejerTruncation_polar hw N H hr)

/-- **Modes of the truncation** (blueprint F8): `(H_N/(iW))^_j = (1 − |j|/(N + 1)) (H/(iW))^_j`
for `|j| ≤ N`, and `0` otherwise. -/
theorem IsVortexProfile.angularMode_psi_fejerTruncation (hw : IsVortexProfile w) {H : ℝ² → ℂ}
    (hH : Continuous H) (N : ℕ) {r : ℝ} (hr : 0 < r) (j : ℤ) :
    angularMode (psi w (fejerTruncation N H)) j r =
      if |j| ≤ N then ((1 - |(j : ℝ)| / (N + 1) : ℝ) : ℂ) * angularMode (psi w H) j r
      else 0 := by
  rw [angularMode, fun_psi_fejerTruncation hw N H hr,
    fourierCoeffOn_fejerMean (continuous_psi_polar hw hH hr) (periodic_comp_polar _ r)]
  rfl

/-- The truncation keeps the absence of low modes (blueprint F8). -/
theorem IsVortexProfile.hasModesAtLeast_psi_fejerTruncation (hw : IsVortexProfile w)
    {H : ℝ² → ℂ} (hH : Continuous H) (N : ℕ) {m : ℕ}
    (hmodes : HasModesAtLeast (psi w H) m (Ioi 0)) :
    HasModesAtLeast (psi w (fejerTruncation N H)) m (Ioi 0) := by
  intro r hr j hj
  rw [IsVortexProfile.angularMode_psi_fejerTruncation hw hH N hr j, hmodes r hr j hj]
  simp

/-- **Finite angular sum** (blueprint F8): `H_N/(iW)` is a sum of the modes `|j| ≤ N` with
radial coefficients continuous on `(0, ∞)`. -/
theorem IsVortexProfile.isFiniteAngularSum_psi_fejerTruncation (hw : IsVortexProfile w)
    {H : ℝ² → ℂ} (hH : Continuous H) (N : ℕ) :
    IsFiniteAngularSum (psi w (fejerTruncation N H)) N (Ioi 0) := by
  refine ⟨fun j r ↦ ((1 - |(j : ℝ)| / (N + 1) : ℝ) : ℂ) * angularMode (psi w H) j r,
    fun j ↦ continuousOn_const.mul (continuousOn_angularMode_Ioi hw hH j), fun r hr θ ↦ ?_⟩
  rw [IsVortexProfile.psi_fejerTruncation_polar hw N H hr θ,
    fejerMean_eq_sum (continuous_psi_polar hw hH hr) (periodic_comp_polar _ r)]
  rfl

/-- A bound on real distances proves Hölder continuity on a set. -/
private theorem holderOnWith_of_dist_le' {f : ℝ² → ℂ} {s : Set ℝ²} {C r : ℝ≥0}
    (h : ∀ x ∈ s, ∀ y ∈ s, dist (f x) (f y) ≤ C * dist x y ^ (r : ℝ)) :
    HolderOnWith C r f s := by
  intro x hx y hy
  rw [edist_dist, edist_dist, ← ENNReal.ofReal_coe_nnreal,
    ENNReal.ofReal_rpow_of_nonneg dist_nonneg r.coe_nonneg, ← ENNReal.ofReal_mul C.coe_nonneg]
  exact ENNReal.ofReal_le_ofReal (h x hx y hy)

private theorem intervalIntegrable_integrand {H : ℝ² → ℂ} (hH : Continuous H) (N : ℕ) (x : ℝ²) :
    IntervalIntegrable (fun t ↦ (fejerKernel N t : ℂ) *
      (Complex.exp (t * Complex.I) * H (planeRotation (-t) x))) MeasureTheory.volume (-π) π :=
  ((continuous_kernel N).mul
    ((by fun_prop : Continuous fun t : ℝ ↦ Complex.exp (t * Complex.I)).mul
      (hH.comp (continuous_rotation_joint.comp (continuous_id.prodMk continuous_const)))))
    |>.intervalIntegrable _ _

/-- **Hölder regularity** (blueprint F8): the truncation of a locally Hölder field is locally
Hölder, with the same exponent. -/
theorem locallyHolder_fejerTruncation {H : ℝ² → ℂ} (hH : LocallyHolder H) (N : ℕ) :
    LocallyHolder (fejerTruncation N H) := by
  have hc := hH.continuous
  obtain ⟨β, hβ0, hβ1, hK⟩ := hH
  refine ⟨β, hβ0, hβ1, fun K hK' ↦ ?_⟩
  obtain ⟨ρ, hρ⟩ := hK'.isBounded.subset_closedBall 0
  obtain ⟨C, hC⟩ := hK (closedBall 0 ρ) (isCompact_closedBall 0 ρ)
  have hmem : ∀ x ∈ K, ∀ t : ℝ, planeRotation (-t) x ∈ closedBall (0 : ℝ²) ρ := fun x hx t ↦ by
    rw [mem_closedBall_zero_iff, LinearIsometryEquiv.norm_map]
    exact mem_closedBall_zero_iff.mp (hρ hx)
  refine ⟨C, holderOnWith_of_dist_le' fun x hx y hy ↦ ?_⟩
  rw [dist_eq_norm, fejerTruncation, fejerTruncation, ← smul_sub,
    ← intervalIntegral.integral_sub (intervalIntegrable_integrand hc N x)
      (intervalIntegrable_integrand hc N y)]
  simp_rw [← mul_sub]
  apply norm_fejer_le
  intro t
  rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, ← dist_eq_norm,
    ← (planeRotation (-t)).dist_map x y]
  exact hC.dist_le (hmem x hx t) (hmem y hy t)

/-- **Norm bound** (blueprint F8): `‖H_N‖_** ≤ ‖H‖_**`. -/
theorem IsVortexProfile.normStarStar_fejerTruncation_le (hw : IsVortexProfile w) {H : ℝ² → ℂ}
    (hH : Continuous H) (N : ℕ) :
    normStarStar w (fejerTruncation N H) ≤ normStarStar w H := by
  unfold normStarStar
  refine add_le_add (add_le_add ?_ ?_) ?_
  · apply iSup₂_le
    intro x hx
    set T := ⨆ (y : ℝ²) (_ : ‖y‖ ≤ 2), ‖H y‖ₑ
    by_cases hT : T = ⊤
    · rw [hT]
      exact le_top
    have hb : ∀ y : ℝ², ‖y‖ ≤ 2 → ‖H y‖ ≤ T.toReal := fun y hy ↦ by
      rw [← toReal_enorm]
      exact ENNReal.toReal_mono hT (le_iSup₂_of_le (f := fun (y : ℝ²) (_ : ‖y‖ ≤ 2) ↦ ‖H y‖ₑ)
        y hy le_rfl)
    rw [← ofReal_norm, ENNReal.ofReal_le_iff_le_toReal hT, fejerTruncation]
    apply norm_fejer_le
    intro t
    rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
    exact hb _ (by rwa [LinearIsometryEquiv.norm_map])
  · apply iSup₂_le
    intro x hx
    set T := ⨆ (y : ℝ²) (_ : 2 ≤ ‖y‖), ENNReal.ofReal (‖y‖ ^ 2 * |(psi w H y).re|)
    by_cases hT : T = ⊤
    · rw [hT]
      exact le_top
    have hb : ∀ y : ℝ², 2 ≤ ‖y‖ → ‖y‖ ^ 2 * |(psi w H y).re| ≤ T.toReal := fun y hy ↦
      (ENNReal.ofReal_le_iff_le_toReal hT).mp (le_iSup₂_of_le
        (f := fun (y : ℝ²) (_ : 2 ≤ ‖y‖) ↦ ENNReal.ofReal (‖y‖ ^ 2 * |(psi w H y).re|))
        y hy le_rfl)
    rw [ENNReal.ofReal_le_iff_le_toReal hT]
    obtain ⟨θ, hθ⟩ := EuclideanSpace.exists_polar x
    have hr : 0 < ‖x‖ := by linarith
    have hpos : 0 < ‖x‖ ^ 2 := by positivity
    have key : ‖x‖ ^ 2 * |(psi w (fejerTruncation N H) (polar ‖x‖ θ)).re| ≤ T.toReal := by
      rw [IsVortexProfile.psi_fejerTruncation_polar hw N H hr θ,
        re_fejerMean (continuous_psi_polar hw hH hr), mul_comm, ← le_div_iff₀ hpos]
      apply abs_fejer_le
      intro t
      rw [le_div_iff₀ hpos, mul_comm]
      have h := hb (polar ‖x‖ (θ - t)) (by rw [norm_polar_of_pos hr]; linarith)
      rwa [norm_polar_of_pos hr] at h
    rwa [hθ] at key
  · apply iSup₂_le
    intro x hx
    set T := ⨆ (y : ℝ²) (_ : 2 ≤ ‖y‖), ‖(psi w H y).im‖ₑ
    by_cases hT : T = ⊤
    · rw [hT]
      exact le_top
    have hb : ∀ y : ℝ², 2 ≤ ‖y‖ → |(psi w H y).im| ≤ T.toReal := fun y hy ↦ by
      rw [← Real.norm_eq_abs, ← toReal_enorm]
      exact ENNReal.toReal_mono hT (le_iSup₂_of_le
        (f := fun (y : ℝ²) (_ : 2 ≤ ‖y‖) ↦ ‖(psi w H y).im‖ₑ) y hy le_rfl)
    rw [← ofReal_norm, ENNReal.ofReal_le_iff_le_toReal hT, Real.norm_eq_abs]
    obtain ⟨θ, hθ⟩ := EuclideanSpace.exists_polar x
    have hr : 0 < ‖x‖ := by linarith
    have key : |(psi w (fejerTruncation N H) (polar ‖x‖ θ)).im| ≤ T.toReal := by
      rw [IsVortexProfile.psi_fejerTruncation_polar hw N H hr θ,
        im_fejerMean (continuous_psi_polar hw hH hr)]
      apply abs_fejer_le
      intro t
      exact hb (polar ‖x‖ (θ - t)) (by rw [norm_polar_of_pos hr]; linarith)
    rwa [hθ] at key

/-- Fejér tail estimate: if `‖f‖ ≤ ε` on `|t| < δ` and `‖f‖ ≤ M` on `[−π, π]`, the Fejér average
of `f` is at most `ε + M/((N + 1) sin²(δ/2))`. -/
private theorem norm_fejer_le_tail (N : ℕ) {f : ℝ → ℂ} {δ ε M : ℝ} (hδ : 0 < δ) (hε : 0 ≤ ε)
    (hM : 0 ≤ M) (hsmall : ∀ t ∈ Icc (-π) π, |t| < δ → ‖f t‖ ≤ ε)
    (hbig : ∀ t ∈ Icc (-π) π, ‖f t‖ ≤ M) :
    ‖(2 * π)⁻¹ • ∫ t in -π..π, (fejerKernel N t : ℂ) * f t‖ ≤
      ε + M / (((N : ℝ) + 1) * sin (δ / 2) ^ 2) := by
  set tail := M / (((N : ℝ) + 1) * sin (δ / 2) ^ 2)
  have htail : 0 ≤ tail := by positivity
  let G (t : ℝ) := ε * fejerKernel N t + tail
  have hG : Continuous G := (continuous_const.mul (continuous_fejerKernel N)).add continuous_const
  have hest : ∀ t ∈ Ioc (-π) π, ‖(fejerKernel N t : ℂ) * f t‖ ≤ G t := by
    intro t ht
    have ht' : t ∈ Icc (-π) π := Ioc_subset_Icc_self ht
    have hF := fejerKernel_nonneg N t
    rw [norm_kernel_mul]
    by_cases htd : |t| < δ
    · exact (mul_le_mul_of_nonneg_left (hsmall t ht' htd) hF).trans
        (by rw [mul_comm]; exact le_add_of_nonneg_right htail)
    · have hk := fejerKernel_le_of_abs_ge N hδ (le_of_not_gt htd) (abs_le.mpr ht')
      have h := mul_le_mul hk (hbig t ht') (norm_nonneg _) (by positivity)
      have he : 1 / (((N : ℝ) + 1) * sin (δ / 2) ^ 2) * M = tail := by
        simp only [tail]
        ring
      rw [he] at h
      exact h.trans (le_add_of_nonneg_left (mul_nonneg hε hF))
  have hi : ‖∫ t in -π..π, (fejerKernel N t : ℂ) * f t‖ ≤ ∫ t in -π..π, G t :=
    intervalIntegral.norm_integral_le_of_norm_le (neg_le_self pi_pos.le)
      (Filter.Eventually.of_forall hest) (hG.intervalIntegrable _ _)
  have hval : (∫ t in -π..π, G t) = (2 * π) * (ε + tail) := by
    have hk : IntervalIntegrable (fun t ↦ ε * fejerKernel N t) MeasureTheory.volume (-π) π :=
      (continuous_const.mul (continuous_fejerKernel N)).intervalIntegrable _ _
    change (∫ t in -π..π, ε * fejerKernel N t + tail) = _
    rw [intervalIntegral.integral_add hk (continuous_const.intervalIntegrable _ _),
      intervalIntegral.integral_const_mul, integral_fejerKernel, intervalIntegral.integral_const,
      smul_eq_mul]
    ring
  rw [hval] at hi
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr two_pi_pos)]
  calc (2 * π)⁻¹ * ‖∫ t in -π..π, (fejerKernel N t : ℂ) * f t‖
      ≤ (2 * π)⁻¹ * ((2 * π) * (ε + tail)) :=
        mul_le_mul_of_nonneg_left hi (inv_nonneg.mpr two_pi_pos.le)
    _ = ε + tail := inv_mul_cancel_left₀ two_pi_pos.ne' _

/-- Subtracting a constant places it inside the Fejér average. -/
private theorem fejer_sub_const (N : ℕ) {f : ℝ → ℂ} (hf : Continuous f) (c : ℂ) :
    (2 * π)⁻¹ • (∫ t in -π..π, (fejerKernel N t : ℂ) * f t) - c =
      (2 * π)⁻¹ • ∫ t in -π..π, (fejerKernel N t : ℂ) * (f t - c) := by
  have hmass : (2 * π)⁻¹ • (∫ t in -π..π, (fejerKernel N t : ℂ) * c) = c := by
    rw [intervalIntegral.integral_mul_const, intervalIntegral.integral_ofReal,
      integral_fejerKernel, ← smul_mul_assoc, Complex.real_smul, Complex.ofReal_inv,
      inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr two_pi_pos.ne'), one_mul]
  have h₁ : IntervalIntegrable (fun t ↦ (fejerKernel N t : ℂ) * f t) MeasureTheory.volume (-π) π :=
    ((continuous_kernel N).mul hf).intervalIntegrable _ _
  have h₂ : IntervalIntegrable (fun t ↦ (fejerKernel N t : ℂ) * c) MeasureTheory.volume (-π) π :=
    ((continuous_kernel N).mul continuous_const).intervalIntegrable _ _
  simp_rw [mul_sub]
  rw [intervalIntegral.integral_sub h₁ h₂, smul_sub, hmass]

/-- **Convergence on discs** (blueprint F8): `H_N → H` uniformly on every closed disc. -/
theorem tendstoUniformlyOn_fejerTruncation {H : ℝ² → ℂ} (hH : Continuous H) (R : ℝ) :
    TendstoUniformlyOn (fun N ↦ fejerTruncation N H) H atTop (closedBall 0 R) := by
  let G : ℝ × ℝ² → ℂ := fun p ↦ Complex.exp (p.1 * Complex.I) * H (planeRotation (-p.1) p.2)
  have hG : Continuous G :=
    (by fun_prop : Continuous fun p : ℝ × ℝ² ↦ Complex.exp (p.1 * Complex.I)).mul
      (hH.comp continuous_rotation_joint)
  have hG0 : ∀ x, G (0, x) = H x := fun x ↦ by
    have hx : planeRotation (-0) x = x := by
      rw [neg_zero, EuclideanSpace.planeRotation_apply]
      ext i
      fin_cases i <;> simp
    simp only [G, hx, Complex.ofReal_zero, zero_mul, Complex.exp_zero, one_mul]
  have hS : IsCompact (Icc (-π) π ×ˢ closedBall (0 : ℝ²) R) :=
    isCompact_Icc.prod (isCompact_closedBall 0 R)
  have huc := hS.uniformContinuousOn_of_continuous hG.continuousOn
  obtain ⟨M₀, hM₀⟩ := hS.exists_bound_of_continuousOn hG.continuousOn
  refine Metric.tendstoUniformlyOn_iff.mpr fun ε hε ↦ ?_
  obtain ⟨d, hd, hclose⟩ := Metric.uniformContinuousOn_iff.mp huc (ε / 2) (by positivity)
  set δ := min d π
  have hδ : 0 < δ := lt_min hd pi_pos
  set M := 2 * max M₀ 0
  have hM : 0 ≤ M := by positivity
  have hlim : Tendsto (fun N : ℕ ↦ M / (((N : ℝ) + 1) * sin (δ / 2) ^ 2)) atTop (𝓝 0) := by
    have h := (tendsto_one_div_add_atTop_nhds_zero_nat.const_mul (M / sin (δ / 2) ^ 2))
    rw [mul_zero] at h
    refine h.congr fun N ↦ ?_
    rw [div_mul_eq_div_div_swap, mul_one_div]
  filter_upwards [hlim.eventually_lt_const (show 0 < ε / 2 by positivity)] with N hN x hx
  have hGx : Continuous (fun t ↦ G (t, x)) := hG.comp (continuous_id.prodMk continuous_const)
  have hsub : (2 * π)⁻¹ • (∫ t in -π..π, (fejerKernel N t : ℂ) * G (t, x)) - G (0, x) =
      (2 * π)⁻¹ • ∫ t in -π..π, (fejerKernel N t : ℂ) * (G (t, x) - G (0, x)) :=
    fejer_sub_const N hGx _
  rw [dist_comm, dist_eq_norm, ← hG0 x]
  change ‖(2 * π)⁻¹ • (∫ t in -π..π, (fejerKernel N t : ℂ) * G (t, x)) - G (0, x)‖ < ε
  rw [hsub]
  have hmemS : ∀ t ∈ Icc (-π) π, ((t, x) : ℝ × ℝ²) ∈ Icc (-π) π ×ˢ closedBall (0 : ℝ²) R :=
    fun t ht ↦ ⟨ht, hx⟩
  have h0 : ((0 : ℝ), x) ∈ Icc (-π) π ×ˢ closedBall (0 : ℝ²) R :=
    ⟨⟨by linarith [pi_pos], pi_pos.le⟩, hx⟩
  have hbound := norm_fejer_le_tail N (f := fun t ↦ G (t, x) - G (0, x)) hδ
    (by positivity : (0 : ℝ) ≤ ε / 2) hM
    (fun t ht htd ↦ by
      have hdist : dist ((t, x) : ℝ × ℝ²) (0, x) < d := by
        rw [Prod.dist_eq, dist_self, Real.dist_eq, sub_zero]
        exact max_lt (htd.trans_le (min_le_left _ _)) hd
      rw [← dist_eq_norm]
      exact (hclose _ (hmemS t ht) _ h0 hdist).le)
    (fun t ht ↦ by
      have h1 := hM₀ _ (hmemS t ht)
      have h2 := hM₀ _ h0
      calc ‖G (t, x) - G (0, x)‖ ≤ ‖G (t, x)‖ + ‖G (0, x)‖ := norm_sub_le _ _
        _ ≤ M := by simp only [M]; linarith [le_max_left M₀ 0])
  exact hbound.trans_lt (by linarith)

/-- **Local uniform convergence** (blueprint F8): `H_N → H` locally uniformly on `ℝ²`. -/
theorem tendstoLocallyUniformly_fejerTruncation {H : ℝ² → ℂ} (hH : Continuous H) :
    TendstoLocallyUniformly (fun N ↦ fejerTruncation N H) H atTop := by
  rw [tendstoLocallyUniformly_iff_forall_isCompact]
  intro K hK
  obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall 0
  exact (tendstoUniformlyOn_fejerTruncation hH R).mono hR

end GLSolvability
