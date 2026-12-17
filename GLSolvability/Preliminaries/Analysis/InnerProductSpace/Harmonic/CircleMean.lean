/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GLSolvability.Preliminaries.Analysis.InnerProductSpace.LaplacianPolar
public import Mathlib.Analysis.Calculus.Deriv.Shift
public import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
public import Mathlib.Analysis.InnerProductSpace.Harmonic.Basic
public import Mathlib.Analysis.Normed.Group.Bounded
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Circle means of harmonic functions on annuli

Used by node M12 of `BLUEPRINT.md`. If `u` is harmonic on the annulus `r₁ < |x| < r₂` in `ℝ²`, its
circle mean `ū(r) = (2π)⁻¹ ∫_{-π}^{π} u(r e^{iθ}) dθ` satisfies `(r ū')' = 0`, so
`ū(r) = c₁ + c₂ log r`. If moreover `u` is bounded on a punctured disc `0 < |x| < a`, then `c₂ = 0`
and the circle mean is constant.

## Main results

* `exists_circleMean_eq_add_mul_log`
* `exists_circleMean_eq_const_of_bounded`
-/

@[expose] public section

open Metric Real Set Filter MeasureTheory InnerProductSpace
open scoped Topology Laplacian

private abbrev Plane := EuclideanSpace ℝ (Fin 2)

private noncomputable def radialPartial (f : ℝ × ℝ → ℝ) (x : ℝ × ℝ) : ℝ :=
  fderiv ℝ f x (1, 0)

private theorem hasDerivAt_radialPartial {f : ℝ × ℝ → ℝ} {r θ : ℝ}
    (hf : DifferentiableAt ℝ f (r, θ)) :
    HasDerivAt (fun s => f (s, θ)) (radialPartial f (r, θ)) r := by
  have hline : HasDerivAt (fun s : ℝ => (s, θ)) ((1, 0) : ℝ × ℝ) r :=
    HasDerivAt.prodMk (hasDerivAt_id r) (hasDerivAt_const r θ)
  exact hf.hasFDerivAt.comp_hasDerivAt r hline

private theorem hasDerivAt_integral_radialPartial {f : ℝ × ℝ → ℝ} {a b r : ℝ}
    (hr : r ∈ Ioo a b) (hf : ContDiffOn ℝ 1 f (Ioo a b ×ˢ univ)) :
    HasDerivAt (fun s => ∫ θ in -π..π, f (s, θ))
      (∫ θ in -π..π, radialPartial f (r, θ)) r := by
  let S : Set (ℝ × ℝ) := Ioo a b ×ˢ univ
  have hS : IsOpen S := isOpen_Ioo.prod isOpen_univ
  have hD : ContinuousOn (radialPartial f) S :=
    (hf.continuousOn_fderiv_of_isOpen hS le_rfl).clm_apply continuousOn_const
  have hd (s : ℝ) (hs : s ∈ Ioo a b) (θ : ℝ) :
      HasDerivAt (fun t => f (t, θ)) (radialPartial f (s, θ)) s := by
    apply hasDerivAt_radialPartial
    exact (hf.contDiffAt (hS.mem_nhds ⟨hs, mem_univ θ⟩)).differentiableAt (by norm_num)
  let J := Icc ((a + r) / 2) ((r + b) / 2)
  have hJ : J ∈ 𝓝 r := Icc_mem_nhds (by linarith [hr.1]) (by linarith [hr.2])
  have hsub : J ⊆ Ioo a b := by
    intro s hs
    exact ⟨by linarith [hr.1, hs.1], by linarith [hr.2, hs.2]⟩
  obtain ⟨B, hB⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn
    (hD.mono (show J ×ˢ Icc (-π) π ⊆ S from fun _ hp => ⟨hsub hp.1, mem_univ _⟩))
  have hslice (s : ℝ) (hs : s ∈ Ioo a b) : Continuous (fun θ => f (s, θ)) :=
    hf.continuousOn.comp_continuous (continuous_const.prodMk continuous_id)
      (fun θ => ⟨hs, mem_univ θ⟩)
  have hsliceD : Continuous (fun θ => radialPartial f (r, θ)) :=
    hD.comp_continuous (continuous_const.prodMk continuous_id) (fun θ => ⟨hr, mem_univ θ⟩)
  refine (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume) (bound := fun _ => B) hJ ?_ ((hslice r hr).intervalIntegrable _ _)
    hsliceD.aestronglyMeasurable ?_ intervalIntegrable_const
    (ae_of_all _ fun θ _ s hs => hd s (hsub hs) θ)).2
  · filter_upwards [hJ] with s hs using (hslice s (hsub hs)).aestronglyMeasurable
  · refine ae_of_all _ fun θ hθ s hs => ?_
    rw [uIoc_of_le (neg_lt_self pi_pos).le] at hθ
    exact hB (s, θ) ⟨hs, Ioc_subset_Icc_self hθ⟩

private theorem contDiff_polar_pair :
    ContDiff ℝ 2 (fun p : ℝ × ℝ => EuclideanSpace.polar p.1 p.2) := by
  have h : ContDiff ℝ 2 (fun p : ℝ × ℝ => ![p.1 * cos p.2, p.1 * sin p.2]) := by
    apply contDiff_pi.mpr
    intro i
    fin_cases i
    · change ContDiff ℝ 2 (fun p : ℝ × ℝ => p.1 * cos p.2)
      fun_prop
    · change ContDiff ℝ 2 (fun p : ℝ × ℝ => p.1 * sin p.2)
      fun_prop
  exact (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 => ℝ)).symm.contDiff.comp h

private theorem integral_second_deriv_periodic {f : ℝ → ℝ}
    (hf : ContDiff ℝ 2 f) (hper : Function.Periodic f (2 * π)) :
    (∫ θ in -π..π, deriv (deriv f) θ) = 0 := by
  have hd : ContDiff ℝ 1 (deriv f) :=
    (contDiff_succ_iff_deriv.mp (show ContDiff ℝ (1 + 1) f from hf)).2.2
  have hdd := hd.differentiable (by norm_num)
  have he : (fun θ => f (θ + 2 * π)) = f := funext hper
  have hperiod (θ : ℝ) : deriv f (θ + 2 * π) = deriv f θ := by
    rw [← deriv_comp_add_const, he]
  have hend : deriv f π = deriv f (-π) := by
    simpa only [show -π + 2 * π = π by ring] using hperiod (-π)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun θ _ => (hdd θ).hasDerivAt)
    ((contDiff_one_iff_deriv.mp hd).2.intervalIntegrable _ _), hend, sub_self]

/-- **Circle means on an annulus** (blueprint M12): if `u` is harmonic on `r₁ < |x| < r₂`, then
`(2π)⁻¹ ∫_{-π}^{π} u(r e^{iθ}) dθ = c₁ + c₂ log r` for `r₁ < r < r₂`. -/
theorem exists_circleMean_eq_add_mul_log {u : EuclideanSpace ℝ (Fin 2) → ℝ} {r₁ r₂ : ℝ}
    (hr₁ : 0 ≤ r₁) (hu : InnerProductSpace.HarmonicOnNhd u {x | r₁ < ‖x‖ ∧ ‖x‖ < r₂}) :
    ∃ c₁ c₂ : ℝ, ∀ r ∈ Ioo r₁ r₂,
      (2 * π)⁻¹ * ∫ θ in -π..π, u (EuclideanSpace.polar r θ) = c₁ + c₂ * log r := by
  let S : Set (ℝ × ℝ) := Ioo r₁ r₂ ×ˢ univ
  have hS : IsOpen S := isOpen_Ioo.prod isOpen_univ
  let f (p : ℝ × ℝ) := u (EuclideanSpace.polar p.1 p.2)
  have hpolar (r : ℝ) (hr : r ∈ Ioo r₁ r₂) (θ : ℝ) :
      EuclideanSpace.polar r θ ∈ {x | r₁ < ‖x‖ ∧ ‖x‖ < r₂} := by
    change r₁ < ‖EuclideanSpace.polar r θ‖ ∧ ‖EuclideanSpace.polar r θ‖ < r₂
    rwa [EuclideanSpace.norm_polar, abs_of_pos (hr₁.trans_lt hr.1)]
  have hf : ContDiffOn ℝ 2 f S :=
    hu.contDiffOn.comp contDiff_polar_pair.contDiffOn (fun p hp => hpolar p.1 hp.1 p.2)
  have hf' : ContDiffOn ℝ 1 (fderiv ℝ f) S := hf.fderiv_of_isOpen hS (by norm_num)
  have hf₁ : ContDiffOn ℝ 1 (radialPartial f) S := hf'.clm_apply contDiffOn_const
  let m (r : ℝ) := (2 * π)⁻¹ * ∫ θ in -π..π, f (r, θ)
  let m₁ (r : ℝ) := (2 * π)⁻¹ * ∫ θ in -π..π, radialPartial f (r, θ)
  let m₂ (r : ℝ) := (2 * π)⁻¹ * ∫ θ in -π..π, radialPartial (radialPartial f) (r, θ)
  have hm (r : ℝ) (hr : r ∈ Ioo r₁ r₂) : HasDerivAt m (m₁ r) r :=
    (hasDerivAt_integral_radialPartial hr (hf.of_le (by norm_num))).const_mul _
  have hm₁ (r : ℝ) (hr : r ∈ Ioo r₁ r₂) : HasDerivAt m₁ (m₂ r) r :=
    (hasDerivAt_integral_radialPartial hr hf₁).const_mul _
  have hODE (r : ℝ) (hr : r ∈ Ioo r₁ r₂) : m₂ r = -(r⁻¹ * m₁ r) := by
    have hr₀ := hr₁.trans_lt hr.1
    let A (θ : ℝ) := f (r, θ)
    have hA : ContDiff ℝ 2 A :=
      hf.comp_contDiff (contDiff_const.prodMk contDiff_id) (fun θ => ⟨hr, mem_univ θ⟩)
    have hAp : Function.Periodic A (2 * π) := fun θ => by
      simp [A, f, EuclideanSpace.polar, cos_add_two_pi, sin_add_two_pi]
    have hA₁ : ContDiff ℝ 1 (deriv A) :=
      (contDiff_succ_iff_deriv.mp (show ContDiff ℝ (1 + 1) A from hA)).2.2
    have hAi : IntervalIntegrable (deriv (deriv A)) volume (-π) π :=
      ((contDiff_one_iff_deriv.mp hA₁).2.intervalIntegrable _ _)
    have hFr : Continuous (fun θ => radialPartial f (r, θ)) :=
      hf₁.continuousOn.comp_continuous (continuous_const.prodMk continuous_id)
        (fun θ => ⟨hr, mem_univ θ⟩)
    have he (θ : ℝ) : radialPartial (radialPartial f) (r, θ) =
        -(r⁻¹ * radialPartial f (r, θ) + (r ^ 2)⁻¹ * deriv (deriv A) θ) := by
      have hu' := hu _ (hpolar r hr θ)
      have hLap := laplacian_eq_polar hr₀.ne' hu'.1
      have hzero : Δ u (EuclideanSpace.polar r θ) = 0 := hu'.2.self_of_nhds
      have hd : deriv (fun s => f (s, θ)) =ᶠ[𝓝 r] fun s => radialPartial f (s, θ) := by
        have hn : ∀ᶠ s in 𝓝 r, s ∈ Ioo r₁ r₂ := Ioo_mem_nhds hr.1 hr.2
        filter_upwards [hn] with s hs
        exact (hasDerivAt_radialPartial
          ((hf.contDiffAt (hS.mem_nhds ⟨hs, mem_univ θ⟩)).differentiableAt (by norm_num))).deriv
      have hd₂ := hasDerivAt_radialPartial (r := r) (θ := θ)
        ((hf₁.contDiffAt (hS.mem_nhds ⟨hr, mem_univ θ⟩)).differentiableAt (by norm_num))
      change Δ u (EuclideanSpace.polar r θ) = deriv (deriv fun s => f (s, θ)) r +
        r⁻¹ * deriv (fun s => f (s, θ)) r + (r ^ 2)⁻¹ * deriv (deriv A) θ at hLap
      rw [hzero, hd.deriv_eq, hd₂.deriv, hd.self_of_nhds] at hLap
      linarith only [hLap]
    dsimp only [m₁, m₂]
    simp_rw [he]
    rw [intervalIntegral.integral_neg, intervalIntegral.integral_add
       ((hFr.intervalIntegrable _ _).const_mul _) (hAi.const_mul _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      integral_second_deriv_periodic hA hAp]
    ring
  have hconst (r : ℝ) (hr : r ∈ Ioo r₁ r₂) : HasDerivAt (fun s => s * m₁ s) 0 r := by
    have hd : HasDerivAt (fun s => s * m₁ s) (1 * m₁ r + r * m₂ r) r :=
      (hasDerivAt_id r).mul (hm₁ r hr)
    have hr₀ := hr₁.trans_lt hr.1
    rw [one_mul, hODE r hr, mul_neg, ← mul_assoc, mul_inv_cancel₀ hr₀.ne', one_mul,
      add_neg_cancel] at hd
    exact hd
  obtain ⟨c₂, hc₂⟩ := isOpen_Ioo.exists_is_const_of_deriv_eq_zero (convex_Ioo r₁ r₂).isPreconnected
    (f := fun s => s * m₁ s) (fun r hr => (hconst r hr).differentiableAt.differentiableWithinAt)
    (fun r hr => (hconst r hr).deriv)
  have hdiff (r : ℝ) (hr : r ∈ Ioo r₁ r₂) :
      HasDerivAt (fun s => m s - c₂ * log s) 0 r := by
    have hr₀ := hr₁.trans_lt hr.1
    have hd : HasDerivAt (fun s => m s - c₂ * log s) (m₁ r - c₂ * r⁻¹) r :=
      (hm r hr).sub ((hasDerivAt_log hr₀.ne').const_mul c₂)
    have he : m₁ r - c₂ * r⁻¹ = 0 := by
      rw [← hc₂ r hr, mul_comm r (m₁ r), mul_assoc, mul_inv_cancel₀ hr₀.ne', mul_one, sub_self]
    rwa [he] at hd
  obtain ⟨c₁, hc₁⟩ := isOpen_Ioo.exists_is_const_of_deriv_eq_zero (convex_Ioo r₁ r₂).isPreconnected
    (f := fun s => m s - c₂ * log s)
    (fun r hr => (hdiff r hr).differentiableAt.differentiableWithinAt)
    (fun r hr => (hdiff r hr).deriv)
  exact ⟨c₁, c₂, fun r hr => sub_eq_iff_eq_add.mp (hc₁ r hr)⟩

/-- **Bounded harmonic functions on a punctured disc have constant circle means** (blueprint
M12). -/
theorem exists_circleMean_eq_const_of_bounded {u : EuclideanSpace ℝ (Fin 2) → ℝ} {a M : ℝ}
    (hu : InnerProductSpace.HarmonicOnNhd u (ball 0 a \ {0}))
    (hM : ∀ x ∈ ball 0 a \ {0}, |u x| ≤ M) :
    ∃ c : ℝ, ∀ r ∈ Ioo 0 a, (2 * π)⁻¹ * ∫ θ in -π..π, u (EuclideanSpace.polar r θ) = c := by
  by_cases ha : 0 < a
  · have hset : {x : Plane | 0 < ‖x‖ ∧ ‖x‖ < a} = ball 0 a \ {0} := by
      ext x
      simp only [mem_ofPred_eq, Set.mem_sdiff, mem_ball, dist_zero_right, mem_singleton_iff,
        norm_pos_iff]
      exact and_comm
    obtain ⟨c₁, c₂, hc⟩ := exists_circleMean_eq_add_mul_log (r₁ := 0) (r₂ := a)
      le_rfl (hset.symm ▸ hu)
    have hbound (r : ℝ) (hr : r ∈ Ioo 0 a) : |c₁ + c₂ * log r| ≤ M := by
      rw [← hc r hr, abs_mul, abs_of_nonneg (inv_nonneg.mpr two_pi_pos.le)]
      have hb := intervalIntegral.norm_integral_le_of_norm_le_const
        (a := -π) (b := π) (f := fun θ => u (EuclideanSpace.polar r θ))
        (fun θ _ => by
          rw [Real.norm_eq_abs]
          apply hM
          rw [← hset]
          simpa only [mem_ofPred_eq, EuclideanSpace.norm_polar, abs_of_pos hr.1] using
            (show 0 < r ∧ r < a from hr))
      calc
        _ ≤ (2 * π)⁻¹ * (M * |π - -π|) := mul_le_mul_of_nonneg_left hb (by positivity)
        _ = M := by rw [show π - -π = 2 * π by ring, abs_of_pos two_pi_pos]; field_simp
    have hzero : c₂ = 0 := by
      by_contra hn
      let B := (M + |c₁| + 1) / |c₂|
      have hB : 0 < B := by
        have hM₀ := (abs_nonneg _).trans (hbound (a / 2) ⟨half_pos ha, half_lt_self ha⟩)
        dsimp [B]
        positivity
      have hlog : ∀ᶠ r in 𝓝[>] (0 : ℝ), log r < -B :=
        (tendsto_log_nhdsGT_zero.eventually (eventually_lt_atBot _))
      have hlt : ∀ᶠ r in 𝓝[>] (0 : ℝ), r < a :=
        nhdsWithin_le_nhds (eventually_lt_nhds ha)
      have hpos : ∀ᶠ r in 𝓝[>] (0 : ℝ), 0 < r := self_mem_nhdsWithin
      obtain ⟨r, hr₀, hrl, hra⟩ := (hpos.and (hlog.and hlt)).exists
      have hr : r ∈ Ioo 0 a := ⟨hr₀, hra⟩
      have hb := hbound r hr
      have hbig : M + |c₁| < |c₂ * log r| := by
        rw [abs_mul, abs_of_neg (hrl.trans (neg_neg_of_pos hB))]
        have hBl : B < -log r := by simpa only [neg_neg] using neg_lt_neg hrl
        have hh := (div_lt_iff₀ (abs_pos.mpr hn)).mp hBl
        linarith only [hh]
      have hsmall : |c₂ * log r| ≤ M + |c₁| := by
        have hh := abs_sub (c₁ + c₂ * log r) c₁
        rw [add_sub_cancel_left] at hh
        exact hh.trans (add_le_add hb le_rfl)
      exact hbig.not_ge hsmall
    exact ⟨c₁, fun r hr => by simpa only [hzero, zero_mul, add_zero] using hc r hr⟩
  · exact ⟨0, fun r hr => (ha (hr.1.trans hr.2)).elim⟩
