/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GLSolvability.Preliminaries.Analysis.InnerProductSpace.Harmonic.Weyl
public import GLSolvability.Preliminaries.Analysis.InnerProductSpace.LogPotentialLaplacian

/-!
# Weak solutions of the Poisson equation with a bounded right-hand side

If a continuous function `v` on an open set `U ⊆ ℝ²` solves `Δv = g` weakly on `U`, where `g` is
bounded and measurable on a bounded measurable set `S ⊇ U`, then `v` is a harmonic function plus
the logarithmic potential of `g` cut off to `S`. The difference `v − N(1_S g)` is weakly harmonic
(blueprint M9), hence harmonic (Weyl's lemma, M11), and equal to its harmonic representative
everywhere on `U` by continuity.

Used by blueprint E4, and stated on an open `U` inside `S` so that E5 can use it on a punctured
disc.

## Main results

* `exists_harmonicOnNhd_eqOn_add_logPotential`
-/

@[expose] public section

open MeasureTheory Metric Set
open scoped ContDiff Laplacian

/-- **Weak Poisson equation with a bounded right-hand side.** Let `U ⊆ S ⊆ ℝ²`, `U` open, `S`
bounded and measurable, `v` continuous on `U`, and `g` a.e.-strongly measurable on `S` with
`|g| ≤ G` on `S`. If `∫ v Δη = ∫ g η` for every smooth compactly supported `η` with
`tsupport η ⊆ U`, then `v = H + N(1_S g)` on `U` for some `H` that is smooth and harmonic on `U`,
where `N` is the logarithmic potential. -/
theorem exists_harmonicOnNhd_eqOn_add_logPotential {U S : Set (EuclideanSpace ℝ (Fin 2))}
    (hU : IsOpen U) (hUS : U ⊆ S) (hS : MeasurableSet S) (hSb : Bornology.IsBounded S)
    {v g : EuclideanSpace ℝ (Fin 2) → ℝ} (hv : ContinuousOn v U) {G : ℝ}
    (hg : AEStronglyMeasurable g (volume.restrict S)) (hgG : ∀ x ∈ S, |g x| ≤ G)
    (h : ∀ η : EuclideanSpace ℝ (Fin 2) → ℝ, ContDiff ℝ ∞ η → HasCompactSupport η →
      tsupport η ⊆ U → ∫ x, v x * Δ η x = ∫ x, g x * η x) :
    ∃ H : EuclideanSpace ℝ (Fin 2) → ℝ, ContDiffOn ℝ ∞ H U ∧
      InnerProductSpace.HarmonicOnNhd H U ∧
      EqOn v (fun x ↦ H x + logPotential (S.indicator g) x) U := by
  let k := S.indicator g
  let N := logPotential k
  obtain ⟨a, ha⟩ := hSb.subset_closedBall 0
  have hk : AEStronglyMeasurable k volume := (aestronglyMeasurable_indicator_iff hS).mpr hg
  have hkb (x : EuclideanSpace ℝ (Fin 2)) : |k x| ≤ max G 0 := by
    by_cases hx : x ∈ S
    · exact (by simpa only [k, indicator_of_mem hx] using hgG x hx : |k x| ≤ G)
        |>.trans (le_max_left ..)
    · simpa only [k, indicator_of_notMem hx, abs_zero] using le_max_right G 0
  have hks : Function.support k ⊆ closedBall 0 a :=
    (support_indicator_subset (s := S) (f := g)).trans ha
  have hN : Continuous N := (contDiff_logPotential hk hkb hks).continuous
  have hW := hv.sub hN.continuousOn
  have hweak (η : EuclideanSpace ℝ (Fin 2) → ℝ) (hη : ContDiff ℝ ∞ η)
      (hηc : HasCompactSupport η) (hηU : tsupport η ⊆ U) :
      ∫ x, (v x - N x) * Δ η x = 0 := by
    have hη₂ : ContDiff ℝ 2 η := hη.of_le (WithTop.coe_le_coe.mpr le_top)
    have hInt (w : EuclideanSpace ℝ (Fin 2) → ℝ) (hw : ContinuousOn w U) :
        Integrable (fun x ↦ w x * Δ η x) := by
      apply (integrableOn_iff_integrable_of_support_subset (s := tsupport η) ?_).mp
      · exact ((hw.mono hηU).mul hη₂.continuous_laplacian.continuousOn).integrableOn_compact
          hηc.isCompact
      · intro x hx
        by_contra hn
        exact hx (by simp [laplacian_eq_zero_of_notMem_tsupport hn])
    have he : (∫ x, k x * η x) = ∫ x, g x * η x := by
      apply integral_congr_ae
      filter_upwards with x
      by_cases hx : x ∈ S
      · rw [show k x = g x from indicator_of_mem hx _]
      · have hzero : η x = 0 := Function.notMem_support.mp
          (fun hm ↦ hx (hUS (hηU (subset_tsupport η hm))))
        simp [hzero]
    simp_rw [sub_mul]
    rw [integral_sub (hInt v hv) (hInt N hN.continuousOn), h η hη hηc hηU]
    have hNη := (integral_logPotential_mul_laplacian hk hkb hks hη₂ hηc).trans he
    exact sub_eq_zero.mpr hNη.symm
  obtain ⟨H, Hsmooth, Hharmonic, hH⟩ :=
    exists_harmonicOnNhd_ae_eq_of_integral_mul_laplacian_eq_zero hU
      (hW.locallyIntegrableOn hU.measurableSet) hweak
  have hEq : EqOn (fun x ↦ v x - N x) H U :=
    Measure.eqOn_open_of_ae_eq ((ae_restrict_iff' hU.measurableSet).mpr hH)
      hU hW Hsmooth.continuousOn
  exact ⟨H, Hsmooth, Hharmonic, fun x hx ↦ sub_eq_iff_eq_add.mp (hEq hx)⟩
