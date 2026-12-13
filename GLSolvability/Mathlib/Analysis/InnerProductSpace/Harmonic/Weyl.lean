/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
import GLSolvability.Mathlib.Analysis.InnerProductSpace.Harmonic.Gradient
import GLSolvability.Mathlib.Analysis.InnerProductSpace.LaplacianPolar
import GLSolvability.Mathlib.MeasureTheory.Integral.EuclideanPolar
import Mathlib.Analysis.Calculus.BumpFunction.Convolution
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Complex.Harmonic.MeanValue

/-!
# Weyl's lemma in the plane

Node M11 of `BLUEPRINT.md`: a locally integrable function `u` on an open set `Ω ⊆ ℝ²` with
`∫ u Δη = 0` for every smooth `η` with compact support in `Ω` agrees almost everywhere on `Ω` with a
smooth harmonic function.

The proof mollifies `u` with radial bumps: each mollification is smooth and harmonic, and the
mean value property of harmonic functions (Mathlib's `HarmonicOnNhd.circleAverage_eq` on `ℂ`,
transported to `ℝ²`) shows that mollifications at different scales agree where both are defined,
while they converge to `u` almost everywhere.

## Main results

* `exists_harmonicOnNhd_ae_eq_of_integral_mul_laplacian_eq_zero`
-/

open MeasureTheory Metric Set Filter Function InnerProductSpace Real ContinuousLinearMap
open scoped Laplacian ContDiff Convolution Topology

noncomputable section

private abbrev Plane := EuclideanSpace ℝ (Fin 2)

/-- Scalar convolution on the plane. -/
private abbrev conv (f g : Plane → ℝ) : Plane → ℝ :=
  f ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] g

private theorem conv_comm (f g : Plane → ℝ) : conv f g = conv g f := by
  funext x
  rw [show conv f g x = ∫ y, f (x - y) * g y from convolution_mul_swap]
  exact integral_congr_ae (Eventually.of_forall fun _ ↦ mul_comm _ _)

/-- The Laplacian commutes with translations. -/
private theorem laplacian_translate (f : Plane → ℝ) (x y : Plane) :
    Δ (fun z ↦ f (x + z)) y = Δ f (x + y) := by
  simp only [laplacian_eq_iteratedFDeriv_stdOrthonormalBasis, iteratedFDeriv_comp_add_left]

/-- The Laplacian commutes with reflection through the midpoint of the two arguments. -/
private theorem laplacian_sub_left (f : Plane → ℝ) (x y : Plane) :
    Δ (fun z ↦ f (x - z)) y = Δ f (x - y) := by
  let e : Plane ≃ₗᵢ[ℝ] Plane := LinearIsometryEquiv.neg ℝ
  change Δ ((fun z ↦ f (x + z)) ∘ e) y = _
  rw [laplacian_comp_linearIsometryEquiv, laplacian_translate]
  rfl

/-- The Laplacian vanishes off the topological support. -/
private theorem laplacian_eq_zero_off_support {f : Plane → ℝ} {x : Plane}
    (hx : x ∉ tsupport f) : Δ f x = 0 := by
  have he : f =ᶠ[𝓝 x] (fun _ ↦ 0) := by
    filter_upwards [isClosed_tsupport f |>.isOpen_compl.mem_nhds hx] with y hy
    exact image_eq_zero_of_notMem_tsupport hy
  exact (laplacian_congr_nhds he).eq_of_nhds.trans (by simp)

private abbrev directional (v : Plane) (f : Plane → ℝ) : Plane → ℝ := fun x ↦ fderiv ℝ f x v

private theorem contDiff_directional {f : Plane → ℝ} (hf : ContDiff ℝ ∞ f) (v : Plane) :
    ContDiff ℝ ∞ (directional v f) :=
  (hf.fderiv_right (by simp)).clm_apply contDiff_const

private theorem directional_conv {k g : Plane → ℝ} (hk : ContDiff ℝ ∞ k)
    (hkc : HasCompactSupport k) (hg : Integrable g) (v : Plane) :
    directional v (conv k g) = conv (directional v k) g := by
  funext x
  change fderiv ℝ (conv k g) x v = _
  rw [conv_comm k g, conv_comm (directional v k) g]
  have h := hkc.hasFDerivAt_convolution_right (ContinuousLinearMap.mul ℝ ℝ)
    hg.locallyIntegrable (hk.of_le (by simp : (1 : ℕ∞ω) ≤ ∞)) x
  rw [h.fderiv, convolution_precompR_apply (ContinuousLinearMap.mul ℝ ℝ)
    hg.locallyIntegrable (hkc.fderiv ℝ) (hk.continuous_fderiv (by simp))]

private theorem directional_twice {f : Plane → ℝ} (hf : ContDiff ℝ ∞ f) (v x : Plane) :
    directional v (directional v f) x = iteratedFDeriv ℝ 2 f x ![v, v] := by
  have hc : ContDiff ℝ 1 (fderiv ℝ f) := hf.fderiv_right (by decide)
  rw [iteratedFDeriv_two_apply]
  change fderiv ℝ (fun y ↦ fderiv ℝ f y v) x v = _
  rw [fderiv_clm_apply (hc.differentiable (by norm_num) x) (differentiableAt_const v)]
  simp

/-- Differentiating a convolution twice places the Laplacian on its smooth kernel. -/
private theorem laplacian_conv {k g : Plane → ℝ} (hk : ContDiff ℝ ∞ k)
    (hkc : HasCompactSupport k) (hg : Integrable g) (x : Plane) :
    Δ (conv k g) x = ∫ y, Δ k (x - y) * g y := by
  let e := EuclideanSpace.basisFun (Fin 2) ℝ
  have hconv : ContDiff ℝ ∞ (conv k g) :=
    hkc.contDiff_convolution_left _ hk hg.locallyIntegrable
  rw [laplacian_eq_iteratedFDeriv_orthonormalBasis _ e,
    laplacian_eq_iteratedFDeriv_orthonormalBasis k e]
  simp_rw [← directional_twice hconv, ← directional_twice hk]
  have he (v : Plane) : directional v (directional v (conv k g)) x =
      conv (directional v (directional v k)) g x := by
    rw [directional_conv hk hkc hg,
      directional_conv (contDiff_directional hk v) (hkc.fderiv_apply ℝ v) hg]
  simp_rw [he, show ∀ v, conv (directional v (directional v k)) g x =
    ∫ y, directional v (directional v k) (x - y) * g y from fun _ ↦ convolution_mul_swap,
    Finset.sum_mul]
  rw [integral_finsetSum]
  intro i _
  have hs := (hkc.fderiv_apply ℝ (e i)).fderiv_apply ℝ (e i)
  have hc := (contDiff_directional (contDiff_directional hk (e i)) (e i)).continuous
  exact (convolutionExistsAt_iff_integrable_swap.mp
    (hs.convolutionExists_left (ContinuousLinearMap.mul ℝ ℝ) hc hg.locallyIntegrable x))

/-- If the closed ball of a kernel's support stays in the region where the density was retained,
the mollification satisfies the given weak equation there as a classical equation. -/
private theorem laplacian_conv_eq_zero {Ω K : Set Plane} {u k : Plane → ℝ} {x : Plane} {r : ℝ}
    (h : ∀ η : Plane → ℝ, ContDiff ℝ ∞ η → HasCompactSupport η →
      tsupport η ⊆ Ω → ∫ y, u y * Δ η y = 0)
    (hi : Integrable (K.indicator u)) (hk : ContDiff ℝ ∞ k)
    (hks : tsupport k ⊆ closedBall 0 r) (hxK : closedBall x r ⊆ K)
    (hxΩ : closedBall x r ⊆ Ω) : Δ (conv k (K.indicator u)) x = 0 := by
  have hkc : HasCompactSupport k :=
    (isCompact_closedBall (0 : Plane) r).of_isClosed_subset (isClosed_tsupport _) hks
  let η (y : Plane) := k (x - y)
  have hc : HasCompactSupport η := hkc.comp_homeomorph (Homeomorph.subLeft x)
  have hd : ContDiff ℝ ∞ η := hk.comp (contDiff_const.sub contDiff_id)
  have hsub : tsupport η ⊆ closedBall x r := by
    apply closure_minimal _ isClosed_closedBall
    intro y hy
    have hz : x - y ∈ closedBall (0 : Plane) r := hks (subset_closure hy)
    rw [mem_closedBall, dist_zero_right] at hz
    simpa only [mem_closedBall, dist_eq_norm_sub'] using hz
  rw [laplacian_conv hk hkc hi]
  calc
    _ = ∫ y, u y * Δ η y := by
      apply integral_congr_ae
      refine Eventually.of_forall fun y ↦ ?_
      change Δ k (x - y) * K.indicator u y = u y * Δ η y
      rw [← laplacian_sub_left k x y]
      change Δ η y * K.indicator u y = u y * Δ η y
      by_cases hy : y ∈ K
      · rw [indicator_of_mem hy, mul_comm]
      · simp [laplacian_eq_zero_off_support (fun hm ↦ hy (hxK (hsub hm)))]
    _ = 0 := h η hd hc (hsub.trans hxΩ)


/-- There are smooth radial kernels of mass one supported in any prescribed closed ball. -/
private theorem exists_radial_kernel {r : ℝ} (hr : 0 < r) :
    ∃ (k : Plane → ℝ) (profile : ℝ → ℝ), ContDiff ℝ ∞ k ∧
      tsupport k ⊆ closedBall 0 r ∧ (∫ z, k z) = 1 ∧ ∀ z, k z = profile ‖z‖ := by
  let b : ContDiffBump (0 : ℝ) :=
    ⟨r ^ 2 / 2, r ^ 2, by positivity, by nlinarith [sq_pos_of_pos hr]⟩
  let f (z : Plane) := b (‖z‖ ^ 2)
  have hc : ContDiff ℝ ∞ f := b.contDiff.comp (contDiff_norm_sq ℝ)
  have hs : tsupport f ⊆ closedBall 0 r := by
    apply closure_minimal _ isClosed_closedBall
    intro z hz
    have hz' : ‖z‖ ^ 2 ∈ support (b : ℝ → ℝ) := hz
    rw [b.support_eq, mem_ball_zero_iff, Real.norm_of_nonneg (sq_nonneg _)] at hz'
    exact mem_closedBall_zero_iff.mpr (by dsimp [b] at hz'; nlinarith [norm_nonneg z])
  have hfc : HasCompactSupport f :=
    (isCompact_closedBall (0 : Plane) r).of_isClosed_subset (isClosed_tsupport _) hs
  have hf₀ : f 0 ≠ 0 := by
    change b (‖(0 : Plane)‖ ^ 2) ≠ 0
    rw [norm_zero, zero_pow (by decide : 2 ≠ 0), b.one_of_mem_closedBall]
    · exact one_ne_zero
    · exact mem_closedBall_self b.rIn_pos.le
  let m := ∫ z, f z
  have hm : 0 < m :=
    hc.continuous.integral_pos_of_hasCompactSupport_nonneg_nonzero hfc (fun _ ↦ b.nonneg) hf₀
  let k (z : Plane) := f z / m
  refine ⟨k, fun s ↦ b (s ^ 2) / m, hc.div_const m, ?_, ?_, fun _ ↦ rfl⟩
  · apply (closure_mono ?_).trans hs
    intro z hz
    exact fun h ↦ hz (by simp [k, h])
  · change (∫ z, f z / m) = _
    rw [integral_div, div_self hm.ne']

/-- Complex circle coordinates transported to the plane. -/
private theorem circleMap_repr (c : ℂ) (r θ : ℝ) :
    Complex.orthonormalBasisOneI.repr (circleMap c (-r) θ) =
      Complex.orthonormalBasisOneI.repr c - EuclideanSpace.polar r θ := by
  rw [show circleMap c (-r) θ = c + circleMap 0 (-r) θ by simp [circleMap], map_add]
  rw [sub_eq_add_neg]
  congr 1
  ext i
  change (Complex.orthonormalBasisOneI.repr (circleMap 0 (-r) θ)).ofLp i = _
  rw [Complex.orthonormalBasisOneI_repr_apply]
  fin_cases i <;>
    simp [EuclideanSpace.polar, circleMap_zero_re, circleMap_zero_im, neg_mul]

/-- Integrating a harmonic function over one full circle gives its centre value times `2π`. -/
private theorem integral_harmonic_angles {g : Plane → ℝ} {x : Plane} {r : ℝ}
    (hr : 0 ≤ r) (hg : HarmonicOnNhd g (closedBall x r)) :
    ∫ θ in Ioo (-π) π, g (x - EuclideanSpace.polar r θ) = 2 * π * g x := by
  let e := Complex.orthonormalBasisOneI.repr
  let c := e.symm x
  have hh : HarmonicOnNhd (g ∘ e) (closedBall c |(-r)|) := by
    intro z hz
    apply HarmonicAt.comp_linearIsometryEquiv e
    apply hg
    rw [← e.apply_symm_apply x]
    simpa only [mem_closedBall, e.isometry.dist_eq, abs_neg, abs_of_nonneg hr, c] using hz
  have hm := hh.circleAverage_eq
  rw [Real.circleAverage_eq_integral_add (-π),
    intervalIntegral.integral_comp_add_right (fun θ ↦ (g ∘ e) (circleMap c (-r) θ))] at hm
  have he (θ : ℝ) : (g ∘ e) (circleMap c (-r) θ) = g (x - EuclideanSpace.polar r θ) := by
    have hh' : e (circleMap c (-r) θ) = e c - EuclideanSpace.polar r θ :=
      circleMap_repr c r θ
    rw [Function.comp_apply, hh', show e c = x from e.apply_symm_apply x]
  simp only [zero_add, show 2 * π + -π = π by ring, he, Function.comp_apply,
    c, e.apply_symm_apply, smul_eq_mul] at hm
  rw [intervalIntegral.integral_of_le (neg_lt_self pi_pos).le,
    integral_Ioc_eq_integral_Ioo] at hm
  exact (inv_mul_eq_iff_eq_mul₀ two_pi_pos.ne').mp hm

/-- A radial kernel of mass one reproduces a harmonic function on its supporting disc. -/
private theorem conv_eq_of_harmonic {k g : Plane → ℝ} {x : Plane} {R : ℝ}
    (hk : Continuous k) (hks : tsupport k ⊆ closedBall 0 R) (hki : ∫ z, k z = 1)
    {profile : ℝ → ℝ} (hrad : ∀ z, k z = profile ‖z‖)
    (hg : Continuous g) (hh : HarmonicOnNhd g (closedBall x R)) : conv k g x = g x := by
  have hkc : HasCompactSupport k :=
    (isCompact_closedBall (0 : Plane) R).of_isClosed_subset (isClosed_tsupport _) hks
  have hi : Integrable (fun z ↦ k z * g (x - z)) :=
    (hk.mul (hg.comp (continuous_const.sub continuous_id))).integrable_of_hasCompactSupport
      hkc.mul_right
  have hj : Integrable (fun z ↦ k z * g x) :=
    (hk.integrable_of_hasCompactSupport hkc).mul_const _
  have he : (∫ z, k z * g x) = g x := by rw [integral_mul_const, hki, one_mul]
  change (∫ z, k z * g (x - z)) = g x
  rw [← he, EuclideanSpace.integral_eq_integral_polar_iterated hi,
    EuclideanSpace.integral_eq_integral_polar_iterated hj]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro r hr'
  have hr : 0 < r := hr'
  have hp (θ : ℝ) : k !₂[r * cos θ, r * sin θ] = profile r := by
    change k (EuclideanSpace.polar r θ) = _
    rw [hrad, EuclideanSpace.norm_polar, abs_of_pos hr]
  simp_rw [hp, smul_eq_mul, ← mul_assoc, integral_const_mul]
  by_cases h : r ≤ R
  · have hm := integral_harmonic_angles hr.le (hh.mono (closedBall_subset_closedBall h))
    change (r * profile r) * (∫ θ in Ioo (-π) π, g (x - EuclideanSpace.polar r θ)) = _
    rw [hm, ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le
      (neg_lt_self pi_pos).le, intervalIntegral.integral_const, smul_eq_mul]
    ring
  · have hz : profile r = 0 := by
      rw [← hp 0]
      apply image_eq_zero_of_notMem_tsupport
      intro hx
      have hy : EuclideanSpace.polar r 0 ∈ closedBall (0 : Plane) R := hks hx
      exact h (by simpa only [mem_closedBall_zero_iff, EuclideanSpace.norm_polar, abs_of_pos hr]
        using hy)
    simp [hz]

/-- The order of convolution with two smooth compactly supported kernels can be exchanged. -/
private theorem conv_kernels_commute {k l g : Plane → ℝ}
    (hk : Continuous k) (hkc : HasCompactSupport k) (hl : Continuous l)
    (hlc : HasCompactSupport l) (hg : Integrable g) (x : Plane) :
    conv k (conv l g) x = conv l (conv k g) x := by
  let L := ContinuousLinearMap.mul ℝ ℝ
  have hassoc {j q : Plane → ℝ} (hj : Continuous j) (hjc : HasCompactSupport j)
      (hq : Continuous q) (hqc : HasCompactSupport q) :
      conv (conv j q) g x = conv j (conv q g) x := by
    apply convolution_assoc L L L L (fun a b c ↦ by
      change (a * b) * c = a * (b * c)
      exact mul_assoc _ _ _) hj.aestronglyMeasurable hq.aestronglyMeasurable hg.aestronglyMeasurable
    · exact Eventually.of_forall (hjc.convolutionExists_left L hj
        (hq.integrable_of_hasCompactSupport (μ := volume) hqc).locallyIntegrable)
    · exact Eventually.of_forall
        (hqc.norm.convolutionExists_left L hq.norm hg.norm.locallyIntegrable)
    · have hqi := hq.integrable_of_hasCompactSupport (μ := volume) hqc
      have hi := hqi.norm.integrable_convolution L hg.norm
      exact hjc.norm.convolutionExists_left L hj.norm hi.locallyIntegrable x
  rw [← hassoc hk hkc hl hlc, ← hassoc hl hlc hk hkc, conv_comm k l]

private theorem mul_eq_lsmul :
    ContinuousLinearMap.mul ℝ ℝ = lsmul ℝ ℝ := by
  ext
  rfl

/-- Bumps shrinking to zero at a fixed ratio of inner and outer radii. -/
private def shrinkingBump (r : ℝ) (hr : 0 < r) (n : ℕ) : ContDiffBump (0 : Plane) where
  rOut := r / ((n : ℝ) + 1)
  rIn := r / ((n : ℝ) + 1) / 2
  rIn_pos := by positivity
  rIn_lt_rOut := half_lt_self (by positivity)

private theorem shrinkingBump_rOut_le {r : ℝ} (hr : 0 < r) (n : ℕ) :
    (shrinkingBump r hr n).rOut ≤ r := by
  change r / ((n : ℝ) + 1) ≤ r
  apply div_le_self hr.le
  linarith [Nat.cast_nonneg (α := ℝ) n]

private theorem ae_tendsto_shrinkingBumps {g : Plane → ℝ} (hg : Integrable g)
    {r : ℝ} (hr : 0 < r) :
    ∀ᵐ x ∂volume,
      Tendsto (fun n ↦ conv ((shrinkingBump r hr n).normed volume) g x) atTop (𝓝 (g x)) := by
  suffices hh : ∀ᵐ x ∂volume, Tendsto
      (fun n ↦ (((shrinkingBump r hr n).normed volume) ⋆[lsmul ℝ ℝ, volume] g) x)
      atTop (𝓝 (g x)) by
    simpa only [conv, mul_eq_lsmul] using hh
  apply ContDiffBump.ae_convolution_tendsto_right_of_locallyIntegrable (K := 2)
  · change Tendsto (fun n : ℕ ↦ r / ((n : ℝ) + 1)) atTop (𝓝 0)
    simpa only [mul_one_div, mul_zero] using tendsto_one_div_add_atTop_nhds_zero_nat.const_mul r
  · exact Eventually.of_forall fun n ↦ by
      change r / ((n : ℝ) + 1) ≤ 2 * (r / ((n : ℝ) + 1) / 2)
      linarith
  · exact hg.locallyIntegrable

/-- A representative on an interior ball is obtained by convolving once with a radial kernel. -/
private theorem exists_local_representative {Ω : Set Plane} {u : Plane → ℝ}
    (hu : LocallyIntegrableOn u Ω)
    (h : ∀ η : Plane → ℝ, ContDiff ℝ ∞ η → HasCompactSupport η →
      tsupport η ⊆ Ω → ∫ x, u x * Δ η x = 0)
    {c : Plane} {r : ℝ} (hr : 0 < r) (hΩ : closedBall c (3 * r) ⊆ Ω) :
    ∃ w : Plane → ℝ, ContDiff ℝ ∞ w ∧ HarmonicOnNhd w (ball c r) ∧
      ∀ᵐ x ∂volume, x ∈ ball c r → u x = w x := by
  let K := closedBall c (3 * r)
  let g := K.indicator u
  have hgi : Integrable g := (integrable_indicator_iff measurableSet_closedBall).mpr
    (hu.integrableOn_compact_subset hΩ (isCompact_closedBall _ _))
  obtain ⟨k, profile, hkd, hks, hki, hrad⟩ := exists_radial_kernel hr
  have hkc : HasCompactSupport k :=
    (isCompact_closedBall (0 : Plane) r).of_isClosed_subset (isClosed_tsupport _) hks
  let w := conv k g
  have hwd : ContDiff ℝ ∞ w :=
    hkc.contDiff_convolution_left _ hkd hgi.locallyIntegrable
  have hwi : Integrable w :=
    (hkd.continuous.integrable_of_hasCompactSupport hkc).integrable_convolution _ hgi
  have hharm {l : Plane → ℝ} (hld : ContDiff ℝ ∞ l)
      (hls : tsupport l ⊆ closedBall 0 r) : HarmonicOnNhd (conv l g) (ball c (2 * r)) := by
    have hlc : HasCompactSupport l :=
      (isCompact_closedBall (0 : Plane) r).of_isClosed_subset (isClosed_tsupport _) hls
    have hc : ContDiff ℝ ∞ (conv l g) :=
      hlc.contDiff_convolution_left _ hld hgi.locallyIntegrable
    intro x hx
    refine ⟨(hc.of_le (by decide : (2 : ℕ∞ω) ≤ ∞)).contDiffAt, ?_⟩
    filter_upwards [isOpen_ball.mem_nhds hx] with y hy
    have hyK : closedBall y r ⊆ K := closedBall_subset_closedBall' (by linarith [mem_ball.mp hy])
    exact laplacian_conv_eq_zero h hgi hld hls hyK (hyK.trans hΩ)
  refine ⟨w, hwd, (hharm hkd hks).mono (ball_subset_ball (by linarith)), ?_⟩
  let b (n : ℕ) := (shrinkingBump r hr n).normed volume
  have hbd (n : ℕ) : ContDiff ℝ ∞ (b n) := ContDiffBump.contDiff_normed _
  have hbc (n : ℕ) : HasCompactSupport (b n) := ContDiffBump.hasCompactSupport_normed _
  have hbs (n : ℕ) : tsupport (b n) ⊆ closedBall 0 r := by
    rw [show b n = _ from rfl, ContDiffBump.tsupport_normed_eq]
    exact closedBall_subset_closedBall (shrinkingBump_rOut_le hr n)
  have he (n : ℕ) (x : Plane) (hx : x ∈ ball c r) : conv (b n) g x = conv (b n) w x := by
    have hball : closedBall x r ⊆ ball c (2 * r) :=
      closedBall_subset_ball' (by linarith [mem_ball.mp hx])
    have hm := conv_eq_of_harmonic hkd.continuous hks hki hrad
      ((hbc n).contDiff_convolution_left _ (hbd n) hgi.locallyIntegrable).continuous
      ((hharm (hbd n) (hbs n)).mono hball)
    exact hm.symm.trans (conv_kernels_commute hkd.continuous hkc (hbd n).continuous
      (hbc n) hgi x)
  filter_upwards [ae_tendsto_shrinkingBumps hgi hr, ae_tendsto_shrinkingBumps hwi hr]
    with x hxg hxw hx
  have hxK : x ∈ K := (ball_subset_closedBall.trans
    (closedBall_subset_closedBall (by linarith))) hx
  have hgw := tendsto_nhds_unique hxg (hxw.congr (fun n ↦ (he n x hx).symm))
  simpa only [g, indicator_of_mem hxK] using hgw

/-- **Weyl's lemma in the plane** (blueprint M11): if `u` is locally integrable on the open set
`Ω ⊆ ℝ²` and `∫ u Δη = 0` for every smooth `η` with compact support in `Ω`, then `u` agrees almost
everywhere on `Ω` with a function that is smooth and harmonic on `Ω`. -/
theorem exists_harmonicOnNhd_ae_eq_of_integral_mul_laplacian_eq_zero
    {Ω : Set (EuclideanSpace ℝ (Fin 2))} (hΩ : IsOpen Ω) {u : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hu : LocallyIntegrableOn u Ω)
    (h : ∀ η : EuclideanSpace ℝ (Fin 2) → ℝ, ContDiff ℝ ∞ η → HasCompactSupport η →
      tsupport η ⊆ Ω → ∫ x, u x * Δ η x = 0) :
    ∃ v : EuclideanSpace ℝ (Fin 2) → ℝ, ContDiffOn ℝ ∞ v Ω ∧
      InnerProductSpace.HarmonicOnNhd v Ω ∧ ∀ᵐ x, x ∈ Ω → u x = v x := by
  classical
  have hex (p : Ω) : ∃ r > 0, closedBall (p : Plane) (3 * r) ⊆ Ω := by
    obtain ⟨R, hR, hsub⟩ := Metric.isOpen_iff.mp hΩ p p.2
    exact ⟨R / 4, by positivity, (closedBall_subset_ball (by linarith)).trans hsub⟩
  choose r hr hR using hex
  let U (p : Ω) := ball (p : Plane) (r p)
  have hU (p : Ω) : IsOpen (U p) := isOpen_ball
  have hpU (p : Ω) : (p : Plane) ∈ U p := mem_ball_self (hr p)
  have hsub (p : Ω) : U p ⊆ Ω :=
    (ball_subset_closedBall.trans (closedBall_subset_closedBall (by linarith [hr p]))).trans (hR p)
  have hlocal (p : Ω) := exists_local_representative hu h (hr p) (hR p)
  choose w hwd hwh hwa using hlocal
  have hagree (p q : Ω) : EqOn (w p) (w q) (U p ∩ U q) := by
    apply Measure.eqOn_open_of_ae_eq (μ := volume) _ ((hU p).inter (hU q))
      (hwd p).continuous.continuousOn (hwd q).continuous.continuousOn
    apply (ae_restrict_iff' ((hU p).inter (hU q)).measurableSet).mpr
    filter_upwards [hwa p, hwa q] with x hp hq hx
    exact (hp hx.1).symm.trans (hq hx.2)
  let v (x : Plane) := if hx : x ∈ Ω then w ⟨x, hx⟩ x else 0
  have he (p : Ω) : EqOn v (w p) (U p) := by
    intro x hx
    have hxΩ := hsub p hx
    rw [show v x = w ⟨x, hxΩ⟩ x from dif_pos hxΩ]
    exact hagree ⟨x, hxΩ⟩ p ⟨hpU ⟨x, hxΩ⟩, hx⟩
  have hev (p : Ω) : v =ᶠ[𝓝 (p : Plane)] w p :=
    (he p).eventuallyEq_of_mem ((hU p).mem_nhds (hpU p))
  refine ⟨v, fun x hx ↦ ((hwd ⟨x, hx⟩).contDiffAt.congr_of_eventuallyEq
    (hev ⟨x, hx⟩)).contDiffWithinAt, fun x hx ↦ ?_, ?_⟩
  · exact (harmonicAt_congr_nhds (hev ⟨x, hx⟩)).mpr (hwh ⟨x, hx⟩ x (hpU ⟨x, hx⟩))
  · obtain ⟨s, hs, hcov⟩ := (HereditarilyLindelofSpace.isLindelof Ω).elim_nhds_subcover'
      (fun p hp ↦ U ⟨p, hp⟩) (fun p hp ↦ (hU ⟨p, hp⟩).mem_nhds (hpU ⟨p, hp⟩))
    let : Countable s := hs.to_subtype
    have ha : ∀ᵐ x ∂volume, ∀ p : s, x ∈ U p.1 → u x = w p.1 x :=
      ae_all_iff.mpr fun p ↦ hwa p.1
    filter_upwards [ha] with x hx hxΩ
    obtain ⟨p, hp⟩ := mem_iUnion.mp (hcov hxΩ)
    obtain ⟨hps, hxU⟩ := mem_iUnion.mp hp
    exact (hx ⟨p, hps⟩ hxU).trans (he p hxU).symm

end
