/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GLSolvability.Mathlib.Analysis.InnerProductSpace.WeakPoisson
public import GLSolvability.Mathlib.Analysis.InnerProductSpace.Harmonic.RemovablePoint
public import GLSolvability.Mathlib.Analysis.InnerProductSpace.LogPotentialLaplacian
public import GLSolvability.Mathlib.Analysis.InnerProductSpace.GreenIdentity

/-!
# Removable point for the Poisson equation with bounded data

Let `u` be bounded and `C²` on the punctured disc `0 < |x| < a` in `ℝ²`, with `Δu = g` there and
`g` bounded and continuous. Then `u` agrees on the punctured disc with a function `v` that is `C¹`
on the whole disc and solves `Δv = g` weakly there (against test functions whose support may
contain `0`).

Proof: by Green's identity `u` solves `Δu = g` weakly on the punctured disc, so the weak Poisson
lemma gives `u = H + N(1_U g)` there, with `H` harmonic and `N` the logarithmic potential.
The potential is `C¹` on `ℝ²` (M9), so `H` is bounded near `0` and extends harmonically (M12). Then
`v = H̃ + N(1_U g)` is `C¹`, and `∫ v Δη = ∫ ΔH̃ η + ∫ 1_U g η = ∫ g η`.

A candidate for Mathlib next to the removable-singularity results for harmonic functions.

## Main results

* `exists_contDiffOn_eqOn_of_laplacian_bounded`
-/

@[expose] public section

open Filter MeasureTheory Metric Set Topology
open scoped ContDiff Laplacian

/-- A continuous-on-`K` function supported in the compact `K` is integrable. -/
private theorem integrable_of_continuousOn_of_support {f : EuclideanSpace ℝ (Fin 2) → ℝ}
    {K : Set (EuclideanSpace ℝ (Fin 2))} (hK : IsCompact K) (hf : ContinuousOn f K)
    (hs : Function.support f ⊆ K) : Integrable f :=
  (integrableOn_iff_integrable_of_support_subset hs).mp (hf.integrableOn_compact hK)

/-- **Removable point for the Poisson equation with bounded data.** If `u` is `C²` and bounded on
`ball 0 a \ {0}` in `ℝ²` and `Δu = g` there, with `g` continuous and bounded there, then `u`
agrees on `ball 0 a \ {0}` with a function `v` that is `C¹` on `ball 0 a` and satisfies
`∫ v Δη = ∫ g η` for every smooth `η` with compact support in `ball 0 a`. -/
theorem exists_contDiffOn_eqOn_of_laplacian_bounded {u g : EuclideanSpace ℝ (Fin 2) → ℝ}
    {a M G : ℝ} (hu : ∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin 2)) a \ {0}, ContDiffAt ℝ 2 u x)
    (huM : ∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin 2)) a \ {0}, |u x| ≤ M)
    (hg : ContinuousOn g (ball (0 : EuclideanSpace ℝ (Fin 2)) a \ {0}))
    (hgG : ∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin 2)) a \ {0}, |g x| ≤ G)
    (hΔ : ∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin 2)) a \ {0}, Δ u x = g x) :
    ∃ v : EuclideanSpace ℝ (Fin 2) → ℝ, ContDiffOn ℝ 1 v (ball 0 a) ∧
      EqOn v u (ball 0 a \ {0}) ∧
      ∀ η : EuclideanSpace ℝ (Fin 2) → ℝ, ContDiff ℝ ∞ η → HasCompactSupport η →
        tsupport η ⊆ ball 0 a → ∫ x, v x * Δ η x = ∫ x, g x * η x := by
  set B := ball (0 : EuclideanSpace ℝ (Fin 2)) a with hBdef
  set U := B \ {0} with hUdef
  have hU : IsOpen U := isOpen_ball.sdiff isClosed_singleton
  have hUB : U ⊆ B := sdiff_subset
  have hη2 {η : EuclideanSpace ℝ (Fin 2) → ℝ} (hη : ContDiff ℝ ∞ η) : ContDiff ℝ 2 η :=
    hη.of_le (WithTop.coe_le_coe.mpr le_top)
  -- Step 1: the weak equation on the punctured disc (Green's identity).
  have hweakU : ∀ η : EuclideanSpace ℝ (Fin 2) → ℝ, ContDiff ℝ ∞ η → HasCompactSupport η →
      tsupport η ⊆ U → ∫ x, u x * Δ η x = ∫ x, g x * η x := by
    intro η hη hηc hηU
    rw [integral_mul_laplacian_eq_integral_laplacian_mul hU hu (hη2 hη) hηc hηU]
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    by_cases hx : x ∈ tsupport η
    · simp only [hΔ x (hηU hx)]
    · simp [image_eq_zero_of_notMem_tsupport hx]
  -- Step 2: the weak Poisson lemma with `S = U`.
  have huc : ContinuousOn u U := fun x hx ↦ (hu x hx).continuousAt.continuousWithinAt
  have hgm : AEStronglyMeasurable g (volume.restrict U) := hg.aestronglyMeasurable hU.measurableSet
  obtain ⟨H, -, hHh, hHu⟩ := exists_harmonicOnNhd_eqOn_add_logPotential hU subset_rfl
    hU.measurableSet (isBounded_ball.subset hUB) huc hgm hgG hweakU
  -- Step 3: `N(1_U g)` is `C¹`, so `H` is bounded and extends (M12).
  set k := U.indicator g with hkdef
  set N := logPotential k with hNdef
  have hk : AEStronglyMeasurable k volume :=
    (aestronglyMeasurable_indicator_iff hU.measurableSet).mpr hgm
  have hkb (x : EuclideanSpace ℝ (Fin 2)) : |k x| ≤ max G 0 := by
    by_cases hx : x ∈ U
    · rw [hkdef, indicator_of_mem hx]; exact (hgG x hx).trans (le_max_left ..)
    · rw [hkdef, indicator_of_notMem hx, abs_zero]; exact le_max_right ..
  have hks : Function.support k ⊆ closedBall 0 a :=
    support_indicator_subset.trans (hUB.trans ball_subset_closedBall)
  have hN : ContDiff ℝ 1 N := contDiff_logPotential hk hkb hks
  obtain ⟨C, hC⟩ :=
    (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 2)) a).exists_bound_of_continuousOn
      hN.continuous.continuousOn
  have hHM : ∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin 2)) a \ {0}, |H x| ≤ M + C := by
    intro x hx
    have h1 := hHu hx
    simp only at h1
    have h2 := hC x (ball_subset_closedBall (hUB hx))
    rw [Real.norm_eq_abs] at h2
    have h3 := huM x hx
    have : H x = u x - N x := by rw [h1]; ring
    rw [this]
    exact (abs_sub _ _).trans (add_le_add h3 h2)
  obtain ⟨Ht, hHt, hHHt⟩ := exists_harmonicOnNhd_eqOn_of_bounded hHh hHM
  -- Step 4: the extension.
  refine ⟨fun x ↦ Ht x + N x, ?_, ?_, ?_⟩
  · exact (hHt.contDiffOn.of_le (by norm_num)).add hN.contDiffOn
  · intro x hx
    simp only [hHu hx, hHHt hx]
  -- Step 5: the weak equation across `0`.
  · intro η hη hηc hηB
    have hK : IsCompact (tsupport η) := hηc
    have hΔη : Continuous (Δ η) := (hη2 hη).continuous_laplacian
    have hsΔ : Function.support (Δ η) ⊆ tsupport η := support_laplacian_subset_tsupport η
    have hHtc : ContinuousOn Ht B := hHt.contDiffOn.continuousOn
    have hI1 : Integrable (fun x ↦ Ht x * Δ η x) :=
      integrable_of_continuousOn_of_support hK ((hHtc.mono hηB).mul hΔη.continuousOn)
        ((Function.support_mul_subset_right _ _).trans hsΔ)
    have hI2 : Integrable (fun x ↦ N x * Δ η x) :=
      integrable_of_continuousOn_of_support hK (hN.continuous.continuousOn.mul hΔη.continuousOn)
        ((Function.support_mul_subset_right _ _).trans hsΔ)
    simp_rw [add_mul]
    rw [integral_add hI1 hI2,
      integral_mul_laplacian_eq_integral_laplacian_mul isOpen_ball (fun x hx ↦ (hHt x hx).1)
        (hη2 hη) hηc hηB,
      integral_logPotential_mul_laplacian hk hkb hks (hη2 hη) hηc]
    have hzero : ∫ x, Δ Ht x * η x = 0 := by
      rw [← integral_zero (EuclideanSpace ℝ (Fin 2)) ℝ]
      refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
      by_cases hx : x ∈ tsupport η
      · simp [(hHt x (hηB hx)).2.self_of_nhds]
      · simp [image_eq_zero_of_notMem_tsupport hx]
    rw [hzero, zero_add]
    have hne : ∀ᵐ x ∂(volume : Measure (EuclideanSpace ℝ (Fin 2))), x ∉ ({0} : Set _) :=
      measure_eq_zero_iff_ae_notMem.mp (measure_singleton 0)
    refine integral_congr_ae (hne.mono fun x hx ↦ ?_)
    by_cases hxB : x ∈ B
    · simp only [hkdef, indicator_of_mem (show x ∈ U from ⟨hxB, hx⟩)]
    · have : η x = 0 := image_eq_zero_of_notMem_tsupport (fun h ↦ hxB (hηB h))
      simp [this]
