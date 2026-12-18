/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Complex.Harmonic.Poisson
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Interior gradient bound for harmonic functions in the plane

Node M13 of `BLUEPRINT.md`: if `v` is harmonic on the disc `B(x, ρ)` in `ℝ²` and `|v| ≤ M` there,
then `|∇v(x)| ≤ 2M/ρ`.

The proof transports `v` to `ℂ` through the linear isometry
`Complex.orthonormalBasisOneI.repr : ℂ ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2)` (harmonicity is invariant
under linear isometry equivalences), writes it on smaller discs as the real part of the
Herglotz–Riesz integral, and differentiates that integral at the centre.

## Main results

* `laplacian_comp_linearIsometryEquiv`, `InnerProductSpace.HarmonicAt.comp_linearIsometryEquiv`
* `norm_gradient_le_of_harmonicOnNhd`
-/

@[expose] public section

open InnerProductSpace Metric Filter Set
open scoped Laplacian Topology

variable {E F G : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- The Laplacian commutes with composition by a linear isometry equivalence. -/
theorem laplacian_comp_linearIsometryEquiv (e : E ≃ₗᵢ[ℝ] F) (f : F → G) (x : E) :
    Δ (f ∘ e) x = Δ f (e x) := by
  let b := stdOrthonormalBasis ℝ E
  rw [laplacian_eq_iteratedFDeriv_orthonormalBasis (f ∘ e) b,
    laplacian_eq_iteratedFDeriv_orthonormalBasis f (b.map e)]
  have hd := e.toContinuousLinearEquiv.iteratedFDerivWithin_comp_right f
    uniqueDiffOn_univ (Set.mem_univ (e x)) 2
  simp only [preimage_univ, iteratedFDerivWithin_univ] at hd
  change iteratedFDeriv ℝ 2 (f ∘ e) x = _ at hd
  simp only [hd, ContinuousMultilinearMap.compContinuousLinearMap_apply,
    OrthonormalBasis.map_apply]
  congr 1
  funext i
  congr 1
  funext j
  fin_cases j <;> rfl

/-- Harmonicity is invariant under composition with a linear isometry equivalence. -/
theorem InnerProductSpace.HarmonicAt.comp_linearIsometryEquiv (e : E ≃ₗᵢ[ℝ] F) {f : F → G}
    {x : E} (hf : HarmonicAt f (e x)) : HarmonicAt (f ∘ e) x := by
  refine ⟨hf.1.comp x e.contDiff.contDiffAt, ?_⟩
  filter_upwards [e.continuous.continuousAt.eventually hf.2] with y hy
  exact (laplacian_comp_linearIsometryEquiv e f y).trans hy

private theorem harmonicAt_translate {f : ℂ → ℝ} {c z : ℂ}
    (hf : HarmonicAt f (c + z)) : HarmonicAt (fun w => f (c + w)) z := by
  have hshift : ContDiff ℝ 2 (fun w : ℂ => c + w) := contDiff_const.add contDiff_id
  refine ⟨hf.1.comp z hshift.contDiffAt, ?_⟩
  filter_upwards [hshift.continuous.continuousAt.eventually hf.2] with w hw
  let b := Complex.orthonormalBasisOneI
  change Δ (fun w => f (c + w)) w = 0
  rw [laplacian_eq_iteratedFDeriv_orthonormalBasis _ b]
  simp_rw [iteratedFDeriv_comp_add_left]
  rwa [laplacian_eq_iteratedFDeriv_orthonormalBasis f b] at hw

private theorem norm_fderiv_le_of_harmonic_closedBall {g : ℂ → ℝ} {r M : ℝ} (hr : 0 < r)
    (hg : HarmonicOnNhd g (closedBall 0 r)) (hM : ∀ z ∈ sphere (0 : ℂ) r, |g z| ≤ M) :
    ‖fderiv ℝ g 0‖ ≤ 2 * M / r := by
  have h0 : (0 : ℂ) ∈ ball 0 r := mem_ball_self hr
  have hns : ∀ w ∈ ball (0 : ℂ) r, w ∉ sphere 0 |r| := fun w hw hs ↦
    (mem_ball.mp hw).ne ((mem_sphere.mp hs).trans (abs_of_pos hr))
  have hc : ContinuousOn g (sphere 0 r) :=
    fun z hz => (hg z (sphere_subset_closedBall hz)).1.continuousAt.continuousWithinAt
  have hi := hc.circleIntegrable hr.le
  have hiC := (Complex.continuous_ofReal.comp_continuousOn hc).circleIntegrable hr.le
  let H (w : ℂ) := Real.circleAverage
    (fun z => herglotzRieszKernel 0 w z • (g z : ℂ)) 0 r
  let A (z : ℂ) := (2 * z / (z - 0) ^ 2) • (g z : ℂ)
  let d := Real.circleAverage A 0 r
  have hd : HasDerivAt H d 0 := hasDerivAt_circleAverage_herglotzRieszKernel_smul hiC (hns 0 h0)
  have he : g =ᶠ[𝓝 (0 : ℂ)] fun w => (H w).re := by
    filter_upwards [ball_mem_nhds (0 : ℂ) hr] with w hw
    exact ((re_circleAverage_herglotzRieszKernel_smul hi (hns w hw)).trans
      (hg.circleAverage_re_herglotzRieszKernel_smul hw)).symm
  have hre := Complex.reCLM.hasFDerivAt.comp 0 (hd.hasFDerivAt.restrictScalars ℝ)
  have hreal := hre.congr_of_eventuallyEq he
  have hnorm : ‖fderiv ℝ g 0‖ ≤ ‖d‖ := by
    rw [hreal.fderiv]
    apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
    intro z
    change |(z * d).re| ≤ ‖d‖ * ‖z‖
    simpa only [norm_mul, mul_comm] using Complex.abs_re_le_norm (z * d)
  refine hnorm.trans ?_
  have hA (z : ℂ) (hz : z ∈ sphere (0 : ℂ) r) : ‖A z‖ ≤ 2 * M / r := by
    have hzr : ‖z‖ = r := by simpa [mem_sphere, dist_zero_right] using hz
    have hkernel : ‖2 * z / (z - 0) ^ 2‖ = 2 / r := by
      norm_num [norm_div, norm_mul, norm_pow, hzr]
      field_simp
    rw [show A z = _ from rfl, norm_smul, hkernel, Complex.norm_real, Real.norm_eq_abs]
    calc
      _ ≤ (2 / r) * M := mul_le_mul_of_nonneg_left (hM z hz) (by positivity)
      _ = _ := by ring
  have hI := intervalIntegral.norm_integral_le_of_norm_le_const
    (a := 0) (b := 2 * Real.pi) (f := fun θ => A (circleMap 0 r θ))
    (fun θ _ => hA _ (circleMap_mem_sphere (0 : ℂ) hr.le θ))
  rw [show d = Real.circleAverage A 0 r from rfl, Real.circleAverage_def, norm_smul,
    Real.norm_eq_abs, abs_of_pos (inv_pos.mpr Real.two_pi_pos)]
  calc
    _ ≤ (2 * Real.pi)⁻¹ * ((2 * M / r) * |2 * Real.pi - 0|) :=
      mul_le_mul_of_nonneg_left hI (by positivity)
    _ = _ := by rw [sub_zero, abs_of_pos Real.two_pi_pos]; field_simp

/-- **Interior gradient bound for harmonic functions** (blueprint M13): if `v` is harmonic on
`B(x, ρ)` in `ℝ²` and `|v| ≤ M` there, then `|∇v(x)| ≤ 2M/ρ`. -/
theorem norm_gradient_le_of_harmonicOnNhd {v : EuclideanSpace ℝ (Fin 2) → ℝ}
    {x : EuclideanSpace ℝ (Fin 2)} {ρ M : ℝ} (hρ : 0 < ρ) (hv : HarmonicOnNhd v (ball x ρ))
    (hM : ∀ y ∈ ball x ρ, |v y| ≤ M) : ‖gradient v x‖ ≤ 2 * M / ρ := by
  let e := Complex.orthonormalBasisOneI.repr
  let c := e.symm x
  let f : ℂ → ℝ := v ∘ e
  let g (z : ℂ) := f (c + z)
  have he (z : ℂ) : dist (e (c + z)) x = ‖z‖ := by
    rw [← e.apply_symm_apply x, e.isometry.dist_eq, dist_eq_norm, add_sub_cancel_left]
  have hg (z : ℂ) (hz : z ∈ ball 0 ρ) : HarmonicAt g z := by
    apply harmonicAt_translate
    apply HarmonicAt.comp_linearIsometryEquiv e
    apply hv
    simpa only [mem_ball, he, dist_zero_right] using hz
  have hnorm : ‖gradient v x‖ = ‖fderiv ℝ g 0‖ := by
    rw [gradient, LinearIsometryEquiv.norm_map]
    have hd := e.norm_iteratedFDeriv_comp_right v c 1
    rw [norm_iteratedFDeriv_one, norm_iteratedFDeriv_one, e.apply_symm_apply] at hd
    change ‖fderiv ℝ v x‖ = ‖fderiv ℝ (fun z => f (c + z)) 0‖
    rw [fderiv_comp_add_left, add_zero]
    exact hd.symm
  rw [hnorm]
  have ht : Tendsto (fun r : ℝ => 2 * M / r) (𝓝[<] ρ) (𝓝 (2 * M / ρ)) :=
    (continuousAt_const.div continuousAt_id hρ.ne').continuousWithinAt
  apply ge_of_tendsto ht
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (eventually_gt_nhds hρ)] with r hr hpos
  refine norm_fderiv_le_of_harmonic_closedBall hpos
    (fun z hz => hg z (closedBall_subset_ball hr hz)) ?_
  intro z hz
  apply hM
  rw [mem_ball, he]
  exact (by simpa only [mem_sphere, dist_zero_right] using hz : ‖z‖ = r).trans_lt hr
