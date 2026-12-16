/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Analysis.Normed.Group.Bounded
public import Mathlib.Topology.MetricSpace.Thickening

/-!
# Smoothness of averages along rays

For a function `F` that is `C^n` on an open set `J ⊆ ℝ` star-shaped about `0`, and a continuous
weight `φ`, the average `σ ↦ ∫₀¹ φ(u) F(σu) du` is again `C^n` on `J`. Its derivative is
`∫₀¹ u φ(u) F'(σu) du`. Used by node V1 of `BLUEPRINT.md` to bootstrap the smoothness of the
regular solutions of the profile equation.

## Main results

* `contDiffOn_integral_mul_comp_mul`
-/

@[expose] public section

open Filter MeasureTheory Metric Set
open scoped ContDiff Topology

private theorem exists_ray_compact {J : Set ℝ} (hJ : IsOpen J)
    (hJs : ∀ σ ∈ J, ∀ u ∈ Icc (0 : ℝ) 1, σ * u ∈ J) {x : ℝ} (hx : x ∈ J) :
    ∃ K : Set ℝ, IsCompact K ∧ K ⊆ J ∧ ∃ δ > 0,
      ∀ σ ∈ ball x δ, ∀ u ∈ Icc (0 : ℝ) 1, σ * u ∈ K := by
  let S := (fun u : ℝ ↦ x * u) '' Icc 0 1
  have hS : IsCompact S := isCompact_Icc.image (continuous_const.mul continuous_id)
  have hSJ : S ⊆ J := by
    rintro _ ⟨u, hu, rfl⟩
    exact hJs x hx u hu
  obtain ⟨δ, hδ, hsub⟩ := hS.exists_cthickening_subset_open hJ hSJ
  refine ⟨cthickening δ S, hS.cthickening, hsub, δ, hδ, ?_⟩
  intro σ hσ u hu
  apply mem_cthickening_of_dist_le (σ * u) (x * u) δ S ⟨u, hu, rfl⟩
  rw [Real.dist_eq, ← sub_mul, abs_mul, abs_of_nonneg hu.1]
  rw [mem_ball, Real.dist_eq] at hσ
  exact (mul_le_of_le_one_right (abs_nonneg _) hu.2).trans hσ.le

private theorem ray_integrable {J : Set ℝ} {F φ : ℝ → ℝ} (hF : ContinuousOn F J)
    (hφ : Continuous φ) {σ : ℝ} (hσ : ∀ u ∈ Icc (0 : ℝ) 1, σ * u ∈ J) :
    IntervalIntegrable (fun u ↦ φ u * F (σ * u)) volume 0 1 :=
  ContinuousOn.intervalIntegrable_of_Icc zero_le_one
    (hφ.continuousOn.mul
      (hF.comp (continuous_const.mul continuous_id).continuousOn hσ))

private theorem ray_continuousOn {J : Set ℝ} (hJ : IsOpen J)
    (hJs : ∀ σ ∈ J, ∀ u ∈ Icc (0 : ℝ) 1, σ * u ∈ J)
    {F φ : ℝ → ℝ} (hφ : Continuous φ) (hF : ContinuousOn F J) :
    ContinuousOn (fun σ ↦ ∫ u in (0 : ℝ)..1, φ u * F (σ * u)) J := by
  intro x hx
  obtain ⟨K, hK, hKJ, δ, hδ, hprod⟩ := exists_ray_compact hJ hJs hx
  obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn (hF.mono hKJ)
  apply ContinuousAt.continuousWithinAt
  refine intervalIntegral.continuousAt_of_dominated_interval
    (bound := fun u ↦ ‖φ u‖ * B) ?_ ?_ ?_ ?_
  · filter_upwards [ball_mem_nhds x hδ] with σ hσ
    have hint := ray_integrable hF hφ (fun u hu ↦ hKJ (hprod σ hσ u hu))
    exact hint.aestronglyMeasurable_restrict_uIoc
  · filter_upwards [ball_mem_nhds x hδ] with σ hσ
    filter_upwards with u hu
    rw [uIoc_of_le zero_le_one] at hu
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (hB _ (hprod σ hσ u (Ioc_subset_Icc_self hu)))
      (norm_nonneg _)
  · exact (hφ.norm.mul continuous_const).intervalIntegrable _ _
  · filter_upwards with u hu
    rw [uIoc_of_le zero_le_one] at hu
    have hxu := hJs x hx u (Ioc_subset_Icc_self hu)
    have hmul : ContinuousAt (fun σ : ℝ ↦ σ * u) x :=
      continuousAt_id.mul continuousAt_const
    have hcomp := ContinuousAt.comp (f := fun σ : ℝ ↦ σ * u) (x := x)
      ((hF _ hxu).continuousAt (hJ.mem_nhds hxu)) hmul
    exact continuousAt_const.mul hcomp

private theorem ray_hasDerivAt {J : Set ℝ} (hJ : IsOpen J)
    (hJs : ∀ σ ∈ J, ∀ u ∈ Icc (0 : ℝ) 1, σ * u ∈ J)
    {F φ : ℝ → ℝ} (hφ : Continuous φ) (hF : ContDiffOn ℝ 1 F J) {x : ℝ} (hx : x ∈ J) :
    HasDerivAt (fun σ ↦ ∫ u in (0 : ℝ)..1, φ u * F (σ * u))
      (∫ u in (0 : ℝ)..1, (u * φ u) * deriv F (x * u)) x := by
  obtain ⟨K, hK, hKJ, δ, hδ, hprod⟩ := exists_ray_compact hJ hJs hx
  have hF' := hF.continuousOn_deriv_of_isOpen hJ le_rfl
  obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn (hF'.mono hKJ)
  have hint {σ : ℝ} (hσ : σ ∈ ball x δ) :=
    ray_integrable hF.continuousOn hφ (fun u hu ↦ hKJ (hprod σ hσ u hu))
  have hweight : Continuous (fun u ↦ u * φ u) := continuous_id.mul hφ
  refine (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F' := fun σ u ↦ (u * φ u) * deriv F (σ * u))
    (bound := fun u ↦ ‖u * φ u‖ * B) (ball_mem_nhds x hδ)
    ?_ (hint (mem_ball_self hδ)) ?_ ?_ ?_ ?_).2
  · filter_upwards [ball_mem_nhds x hδ] with σ hσ
    exact (hint hσ).aestronglyMeasurable_restrict_uIoc
  · exact (ray_integrable hF' hweight (hJs x hx)).aestronglyMeasurable_restrict_uIoc
  · filter_upwards with u hu σ hσ
    rw [uIoc_of_le zero_le_one] at hu
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (hB _ (hprod σ hσ u (Ioc_subset_Icc_self hu)))
      (norm_nonneg _)
  · exact (hweight.norm.mul continuous_const).intervalIntegrable _ _
  · filter_upwards with u hu σ hσ
    rw [uIoc_of_le zero_le_one] at hu
    have hm := hKJ (hprod σ hσ u (Ioc_subset_Icc_self hu))
    have hd := ((hF.contDiffAt (hJ.mem_nhds hm)).differentiableAt one_ne_zero).hasDerivAt
    have hmul : HasDerivAt (fun t : ℝ ↦ t * u) u σ := hasDerivAt_mul_const u
    simpa only [Function.comp_def, mul_assoc, mul_comm, mul_left_comm] using
      (hd.comp σ hmul).const_mul (φ u)

/-- **Averages along rays preserve smoothness.** If `J` is open, `σ u ∈ J` whenever `σ ∈ J` and
`u ∈ [0, 1]`, `φ` is continuous and `F` is `C^n` on `J` (`n ≤ ∞`), then
`σ ↦ ∫₀¹ φ(u) F(σu) du` is `C^n` on `J`. -/
theorem contDiffOn_integral_mul_comp_mul {J : Set ℝ} (hJ : IsOpen J)
    (hJs : ∀ σ ∈ J, ∀ u ∈ Icc (0 : ℝ) 1, σ * u ∈ J) {φ : ℝ → ℝ} (hφ : Continuous φ)
    {F : ℝ → ℝ} {n : ℕ∞} (hF : ContDiffOn ℝ n F J) :
    ContDiffOn ℝ n (fun σ ↦ ∫ u in (0 : ℝ)..1, φ u * F (σ * u)) J := by
  have hfinite (m : ℕ) {φ F : ℝ → ℝ} (hφ : Continuous φ) (hF : ContDiffOn ℝ m F J) :
      ContDiffOn ℝ m (fun σ ↦ ∫ u in (0 : ℝ)..1, φ u * F (σ * u)) J := by
    induction m generalizing φ F with
    | zero =>
      simpa only [Nat.cast_zero, contDiffOn_zero] using ray_continuousOn hJ hJs hφ hF.continuousOn
    | succ m ih =>
      have hF₁ : ContDiffOn ℝ 1 F J := hF.of_le (by exact_mod_cast Nat.succ_pos m)
      have hd := fun σ hσ ↦ ray_hasDerivAt hJ hJs hφ hF₁ (x := σ) hσ
      rw [Nat.cast_succ, contDiffOn_succ_iff_deriv_of_isOpen hJ] at hF ⊢
      refine ⟨fun σ hσ ↦ (hd σ hσ).differentiableAt.differentiableWithinAt, ?_, ?_⟩
      · simp
      · exact (ih (continuous_id.mul hφ) hF.2.2).congr (fun σ hσ ↦ (hd σ hσ).deriv)
  cases n using ENat.recTopCoe with
  | top => exact contDiffOn_infty.mpr (fun m ↦ hfinite m hφ (contDiffOn_infty.mp hF m))
  | coe m => exact hfinite m hφ hF
