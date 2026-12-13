/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Analysis.InnerProductSpace.Laplacian

/-!
# Green's identity against compactly supported test functions

If `u` is `C²` on an open set `U` of a finite-dimensional real inner product space and `η` is a
`C²` function with compact support in `U`, then `∫ u Δη = ∫ Δu η` for any additive Haar measure.

## Main results

* `integral_mul_laplacian_eq_integral_laplacian_mul`
-/

open MeasureTheory Set Filter Function InnerProductSpace
open scoped Laplacian

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]

private noncomputable abbrev directional (d : E) (f : E → ℝ) (x : E) := fderiv ℝ f x d

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem directional_twice {f : E → ℝ} {x : E} (hf : ContDiffAt ℝ 2 f x) (d : E) :
    directional d (directional d f) x = iteratedFDeriv ℝ 2 f x ![d, d] := by
  have hd : ContDiffAt ℝ 1 (fderiv ℝ f) x := hf.fderiv_right (by norm_num)
  rw [iteratedFDeriv_two_apply]
  change fderiv ℝ (fun y => fderiv ℝ f y d) x d = _
  rw [fderiv_clm_apply (hd.differentiableAt (by norm_num)) (differentiableAt_const d)]
  simp

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
private theorem integrable_on_compact_support {K : Set E} (hK : IsCompact K)
    {f : E → ℝ} (hf : ContinuousOn f K) (hs : support f ⊆ K) : Integrable f μ :=
  (integrableOn_iff_integrable_of_support_subset hs).mp (hf.integrableOn_compact hK)

/-- **Green's identity** against a compactly supported test function: if `u` is `C²` on the open
set `U` and `η` is `C²` with compact support in `U`, then `∫ u Δη = ∫ Δu η`. -/
theorem integral_mul_laplacian_eq_integral_laplacian_mul {U : Set E} (hU : IsOpen U)
    {u η : E → ℝ} (hu : ∀ x ∈ U, ContDiffAt ℝ 2 u x) (hη : ContDiff ℝ 2 η)
    (hηc : HasCompactSupport η) (hηU : tsupport η ⊆ U) :
    ∫ x, u x * Δ η x ∂μ = ∫ x, Δ u x * η x ∂μ := by
  let K := tsupport η
  have hη₀ : support η ⊆ K := subset_tsupport η
  have hu₀ : ContinuousOn u K := fun x hx => (hu x (hηU hx)).continuousAt.continuousWithinAt
  have hη₁ (d : E) : ContDiff ℝ 1 (directional d η) :=
    (hη.fderiv_right (by norm_num)).clm_apply contDiff_const
  have huOn : ContDiffOn ℝ 2 u U := fun x hx => (hu x hx).contDiffWithinAt
  have hDu : ContDiffOn ℝ 1 (fderiv ℝ u) U := huOn.fderiv_of_isOpen hU (by norm_num)
  have hu₁ (d : E) (x : E) (hx : x ∈ K) : ContDiffAt ℝ 1 (directional d u) x := by
    exact (hDu.clm_apply contDiffOn_const).contDiffAt (hU.mem_nhds (hηU hx))
  have hηs (d : E) : tsupport (directional d η) ⊆ K := tsupport_fderiv_apply_subset ℝ d
  have hηss (d : E) : tsupport (directional d (directional d η)) ⊆ K :=
    (tsupport_fderiv_apply_subset ℝ d).trans (hηs d)
  have hint₁ (d : E) : Integrable (fun x => u x * directional d (directional d η) x) μ :=
    integrable_on_compact_support hηc
      (hu₀.mul (((hη₁ d).continuous_fderiv (by norm_num)).clm_apply continuous_const).continuousOn)
      ((support_mul_subset_right _ _).trans ((subset_tsupport _).trans (hηss d)))
  have hint₂ (d : E) : Integrable (fun x => directional d (directional d u) x * η x) μ := by
    have hcu : ContinuousOn (directional d (directional d u)) K := by
      intro x hx
      have h : ContDiffAt ℝ 0 (fderiv ℝ (directional d u)) x :=
        (hu₁ d x hx).fderiv_right (by norm_num)
      exact (h.continuousAt.clm_apply continuousAt_const).continuousWithinAt
    exact integrable_on_compact_support hηc (hcu.mul hη.continuous.continuousOn)
      ((support_mul_subset_right _ _).trans hη₀)
  have hparts (d : E) : ∫ x, u x * directional d (directional d η) x ∂μ =
      ∫ x, directional d (directional d u) x * η x ∂μ := by
    have hcu : ContinuousOn (directional d u) K :=
      fun x hx => (hu₁ d x hx).continuousAt.continuousWithinAt
    have hmid : Integrable (fun x => directional d u x * directional d η x) μ :=
      integrable_on_compact_support hηc (hcu.mul (hη₁ d).continuous.continuousOn)
        ((support_mul_subset_right _ _).trans ((subset_tsupport _).trans (hηs d)))
    have h₁ := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (v := d) hmid (hint₁ d)
      (integrable_on_compact_support hηc (hu₀.mul (hη₁ d).continuous.continuousOn)
        ((support_mul_subset_right _ _).trans ((subset_tsupport _).trans (hηs d))))
      (fun x hx => (hu x (hηU (hηs d hx))).differentiableAt (by norm_num))
      (fun x _ => (hη₁ d).differentiable (by norm_num) x)
    have h₂ := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (v := d) (hint₂ d) hmid
      (integrable_on_compact_support hηc (hcu.mul hη.continuous.continuousOn)
        ((support_mul_subset_right _ _).trans hη₀))
      (fun x hx => (hu₁ d x hx).differentiableAt (by norm_num))
      (fun x _ => hη.differentiable (by norm_num) x)
    exact h₁.trans ((congrArg Neg.neg h₂).trans (neg_neg _))
  let b := stdOrthonormalBasis ℝ E
  have hηeq (x : E) : Δ η x = ∑ i, directional (b i) (directional (b i) η) x := by
    rw [laplacian_eq_iteratedFDeriv_orthonormalBasis η b]
    exact Finset.sum_congr rfl fun i _ => (directional_twice hη.contDiffAt (b i)).symm
  have hueq (x : E) : Δ u x * η x = (∑ i, directional (b i) (directional (b i) u) x) * η x := by
    by_cases hx : x ∈ K
    · rw [laplacian_eq_iteratedFDeriv_orthonormalBasis u b]
      simp_rw [directional_twice (hu x (hηU hx))]
    · rw [image_eq_zero_of_notMem_tsupport hx, mul_zero, mul_zero]
  simp_rw [hηeq, hueq, Finset.mul_sum, Finset.sum_mul]
  rw [integral_finsetSum _ (fun i _ => hint₁ (b i)),
    integral_finsetSum _ (fun i _ => hint₂ (b i))]
  exact Finset.sum_congr rfl fun i _ => hparts (b i)
