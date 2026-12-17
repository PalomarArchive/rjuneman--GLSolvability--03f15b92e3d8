/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import Mathlib.Analysis.Calculus.Rademacher
public import Mathlib.Geometry.Manifold.SmoothApprox
public import Mathlib.Topology.Algebra.MetricSpace.Lipschitz
public import Mathlib.Topology.MetricSpace.UniformConvergence
public import Mathlib.Topology.UniformSpace.LocallyUniformConvergence

/-!
# Derivatives of locally uniform limits, tested against continuous functions

Node M15 of `BLUEPRINT.md` (the bridge for Note §6 (A4)). Let `Ω` be an open subset of a
finite-dimensional real normed space, and let `u n → v` locally uniformly on `Ω`, where on each
compact `K ⊆ Ω` the `u n` are, for all large `n`, differentiable with derivatives bounded by a
common constant. Then `v` is locally Lipschitz on `Ω`, hence differentiable almost everywhere in `Ω`
(Rademacher); these two hold for values in any finite-dimensional real normed space. For real
values, and for every continuous `g` with compact support in `Ω` and every direction `w`,
`∫ ∂_w u n · g → ∫ ∂_w v · g`, where `∂_w v = fderiv ℝ v · w` is the a.e. derivative.

## Main results

* `locallyLipschitzOn_of_tendstoLocallyUniformlyOn`
* `ae_differentiableAt_of_tendstoLocallyUniformlyOn`
* `tendsto_integral_fderiv_mul_of_tendstoLocallyUniformlyOn`
-/

@[expose] public section

open Filter MeasureTheory Topology Set Metric
open scoped NNReal

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure] {Ω : Set E}

section VectorValued

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {u : ℕ → E → F} {v : E → F}

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem lipschitzOn_closedBall_of_deriv_bound {f : E → F} {x : E} {r : ℝ} {L : ℝ≥0}
    (h : ∀ y ∈ closedBall x r, DifferentiableAt ℝ f y ∧ ‖fderiv ℝ f y‖ ≤ L) :
    LipschitzOnWith L f (closedBall x r) :=
  (convex_closedBall x r).lipschitzOnWith_of_nnnorm_fderiv_le
    (fun y hy => (h y hy).1) (fun y hy => NNReal.coe_le_coe.mp (h y hy).2)

omit [MeasurableSpace E] [BorelSpace E] in
/-- **Locally uniform limits of functions with locally bounded derivatives are locally
Lipschitz** (blueprint M15). -/
theorem locallyLipschitzOn_of_tendstoLocallyUniformlyOn (hΩ : IsOpen Ω)
    (hdiff : ∀ K ⊆ Ω, IsCompact K → ∃ C : ℝ,
      ∀ᶠ n in atTop, ∀ x ∈ K, DifferentiableAt ℝ (u n) x ∧ ‖fderiv ℝ (u n) x‖ ≤ C)
    (hlim : TendstoLocallyUniformlyOn u v atTop Ω) :
    ∀ x ∈ Ω, ∃ U ∈ 𝓝 x, ∃ L : ℝ≥0, LipschitzOnWith L v U := by
  intro x hx
  obtain ⟨R, hR, hsub⟩ := Metric.isOpen_iff.mp hΩ x hx
  let r := R / 2
  have hr : 0 < r := half_pos hR
  have hs : closedBall x r ⊆ Ω := (closedBall_subset_ball (half_lt_self hR)).trans hsub
  obtain ⟨C, hC⟩ := hdiff _ hs (isCompact_closedBall _ _)
  let L : ℝ≥0 := ⟨max C 0, le_max_right _ _⟩
  refine ⟨ball x r, ball_mem_nhds x hr, L, LipschitzOnWith.of_dist_le_mul ?_⟩
  intro y hy z hz
  have hy' := ball_subset_closedBall hy
  have hz' := ball_subset_closedBall hz
  apply le_of_tendsto ((hlim.tendsto_at (hs hy')).dist (hlim.tendsto_at (hs hz')))
  filter_upwards [hC] with n hn
  have hl : LipschitzOnWith L (u n) (closedBall x r) :=
    lipschitzOn_closedBall_of_deriv_bound fun p hp =>
      ⟨(hn p hp).1, (hn p hp).2.trans (le_max_left _ _)⟩
  exact hl.dist_le_mul y hy' z hz'

/-- **The limit is differentiable almost everywhere in `Ω`** (blueprint M15, by Rademacher's
theorem). -/
theorem ae_differentiableAt_of_tendstoLocallyUniformlyOn [FiniteDimensional ℝ F] (hΩ : IsOpen Ω)
    (hdiff : ∀ K ⊆ Ω, IsCompact K → ∃ C : ℝ,
      ∀ᶠ n in atTop, ∀ x ∈ K, DifferentiableAt ℝ (u n) x ∧ ‖fderiv ℝ (u n) x‖ ≤ C)
    (hlim : TendstoLocallyUniformlyOn u v atTop Ω) :
    ∀ᵐ x ∂μ, x ∈ Ω → DifferentiableAt ℝ v x := by
  choose U hU L hL using fun x : Ω =>
    locallyLipschitzOn_of_tendstoLocallyUniformlyOn hΩ hdiff hlim x x.property
  obtain ⟨T, hT, hcover⟩ :=
    TopologicalSpace.isOpen_iUnion_countable (fun x => interior (U x)) fun _ => isOpen_interior
  have hAE : ∀ᵐ x ∂μ, ∀ i : T, x ∈ interior (U i) → DifferentiableAt ℝ v x := by
    let : Countable T := hT.to_subtype
    apply ae_all_iff.mpr
    intro i
    filter_upwards [(hL i).mono interior_subset |>.ae_differentiableWithinAt_of_mem (μ := μ)]
      with x hx hxi
    exact (hx hxi).differentiableAt (isOpen_interior.mem_nhds hxi)
  filter_upwards [hAE] with x hx hxΩ
  have hm : x ∈ ⋃ i, interior (U i) :=
    mem_iUnion.mpr ⟨⟨x, hxΩ⟩, mem_interior_iff_mem_nhds.mpr (hU ⟨x, hxΩ⟩)⟩
  rw [← hcover] at hm
  obtain ⟨i, hi, hxi⟩ := mem_iUnion₂.mp hm
  exact hx ⟨i, hi⟩ hxi

end VectorValued

variable {u : ℕ → E → ℝ} {v : E → ℝ}

private theorem integral_fderiv_mul_eq_of_lipschitzOn {f g : E → ℝ} {K : Set E}
    {L : ℝ≥0} (hf : LipschitzOnWith L f K) (hg : ContDiff ℝ 1 g) (hgc : HasCompactSupport g)
    (hK : tsupport g ⊆ interior K) (w : E) :
    (∫ x, fderiv ℝ f x w * g x ∂μ) = ∫ x, fderiv ℝ g x (-w) * f x ∂μ := by
  obtain ⟨F, hF, heq⟩ := hf.extend_real
  obtain ⟨D, hD⟩ := ContDiff.lipschitzWith_of_hasCompactSupport hgc hg (by norm_num)
  have hdg := hg.differentiable (by norm_num)
  calc
    _ = ∫ x, lineDeriv ℝ F x w * g x ∂μ := by
      apply integral_congr_ae
      filter_upwards [hF.ae_differentiableAt (μ := μ)] with x hx
      by_cases hgx : x ∈ tsupport g
      · have hm : ∀ᶠ y in 𝓝 x, y ∈ K := mem_interior_iff_mem_nhds.mp (hK hgx)
        have he : f =ᶠ[𝓝 x] F := hm.mono heq
        rw [he.fderiv_eq, hx.lineDeriv_eq_fderiv]
      · rw [image_eq_zero_of_notMem_tsupport hgx, mul_zero, mul_zero]
    _ = ∫ x, lineDeriv ℝ g x (-w) * F x ∂μ := hF.integral_lineDeriv_mul_eq hD hgc w
    _ = _ := by
      apply integral_congr_ae
      filter_upwards [] with x
      rw [(hdg x).lineDeriv_eq_fderiv]
      by_cases hgx : x ∈ tsupport g
      · rw [heq (interior_subset (hK hgx))]
      · rw [image_eq_zero_of_notMem_tsupport (fun hx => hgx (tsupport_fderiv_subset ℝ hx)),
          zero_apply, zero_mul, zero_mul]

omit [FiniteDimensional ℝ E] in
private theorem norm_integral_fderiv_mul_sub_le {K : Set E} (hK : IsCompact K)
    {f g h : E → ℝ} (hg : Continuous g) (hh : Continuous h)
    (hgK : tsupport g ⊆ K) (hhK : tsupport h ⊆ K) {D δ : ℝ}
    (hD : ∀ x ∈ K, ‖fderiv ℝ f x‖ ≤ D) (hhg : ∀ x ∈ K, ‖g x - h x‖ ≤ δ) (w : E) :
    ‖(∫ x, fderiv ℝ f x w * g x ∂μ) - ∫ x, fderiv ℝ f x w * h x ∂μ‖ ≤
      (D * ‖w‖ * δ) * μ.real K := by
  have hbound (x : E) (hx : x ∈ K) : ‖fderiv ℝ f x w‖ ≤ D * ‖w‖ :=
    ((fderiv ℝ f x).le_opNorm w).trans (mul_le_mul_of_nonneg_right (hD x hx) (norm_nonneg w))
  have hint {k : E → ℝ} (hk : Continuous k) :
      IntegrableOn (fun x => fderiv ℝ f x w * k x) K μ := by
    obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn hk.continuousOn
    apply μ.integrableOn_of_bounded hK.measure_lt_top.ne
      ((measurable_fderiv_apply_const ℝ f w).mul hk.measurable).aestronglyMeasurable
    filter_upwards [ae_restrict_mem hK.measurableSet] with x hx
    exact norm_mul_le_of_le (hbound x hx) (hB x hx)
  have hrestrict {k : E → ℝ} (hk : tsupport k ⊆ K) :
      (∫ x in K, fderiv ℝ f x w * k x ∂μ) = ∫ x, fderiv ℝ f x w * k x ∂μ :=
    setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by
      rw [image_eq_zero_of_notMem_tsupport (fun h => hx (hk h)), mul_zero]
  rw [← hrestrict hgK, ← hrestrict hhK, ← integral_sub (hint hg) (hint hh)]
  apply norm_setIntegral_le_of_norm_le_const hK.measure_lt_top
  intro x hx
  rw [← mul_sub]
  exact norm_mul_le_of_le (hbound x hx) (hhg x hx)

/-- **Weak convergence of derivatives** (blueprint M15): for every continuous `g` with compact
support in `Ω` and every direction `w`, `∫ ∂_w u n · g → ∫ ∂_w v · g`. -/
theorem tendsto_integral_fderiv_mul_of_tendstoLocallyUniformlyOn (hΩ : IsOpen Ω)
    (hdiff : ∀ K ⊆ Ω, IsCompact K → ∃ C : ℝ,
      ∀ᶠ n in atTop, ∀ x ∈ K, DifferentiableAt ℝ (u n) x ∧ ‖fderiv ℝ (u n) x‖ ≤ C)
    (hlim : TendstoLocallyUniformlyOn u v atTop Ω) {g : E → ℝ} (hg : Continuous g)
    (hgc : HasCompactSupport g) (hgΩ : tsupport g ⊆ Ω) (w : E) :
    Tendsto (fun n ↦ ∫ x, fderiv ℝ (u n) x w * g x ∂μ) atTop
      (𝓝 (∫ x, fderiv ℝ v x w * g x ∂μ)) := by
  obtain ⟨K, hK, hgK, hKΩ⟩ := exists_compact_between hgc hΩ hgΩ
  obtain ⟨J, hJ, hKJ, hJΩ⟩ := exists_compact_between hK hΩ hKΩ
  obtain ⟨C, hC⟩ := hdiff J hJΩ hJ
  have hlocal := locallyLipschitzOn_of_tendstoLocallyUniformlyOn hΩ hdiff hlim
  have hvlocal : LocallyLipschitzOn J v := by
    intro x hx
    obtain ⟨U, hU, L, hL⟩ := hlocal x (hJΩ hx)
    exact ⟨L, U, nhdsWithin_le_nhds hU, hL⟩
  obtain ⟨L, hvL⟩ := hvlocal.exists_lipschitzOnWith_of_compact hJ
  have hulip : ∀ᶠ n in atTop, ∃ L : ℝ≥0, LipschitzOnWith L (u n) K := by
    filter_upwards [hC] with n hn
    apply LocallyLipschitzOn.exists_lipschitzOnWith_of_compact hK
    intro x hx
    obtain ⟨R, hR, hsub⟩ := Metric.isOpen_iff.mp isOpen_interior x (hKJ hx)
    let c : ℝ≥0 := ⟨max C 0, le_max_right _ _⟩
    refine ⟨c, closedBall x (R / 2), nhdsWithin_le_nhds (closedBall_mem_nhds x (half_pos hR)), ?_⟩
    apply lipschitzOn_closedBall_of_deriv_bound
    intro y hy
    have hy' := hn y (interior_subset (hsub (closedBall_subset_ball (half_lt_self hR) hy)))
    exact ⟨hy'.1, hy'.2.trans (le_max_left _ _)⟩
  have hvK := hvL.mono (hKJ.trans interior_subset)
  have huK := (tendstoLocallyUniformlyOn_iff_forall_isCompact hΩ).mp hlim K hKΩ hK
  have hsmooth {h : E → ℝ} (hh : ContDiff ℝ 1 h) (hhK : tsupport h ⊆ tsupport g) :
      Tendsto (fun n => ∫ x, fderiv ℝ (u n) x w * h x ∂μ) atTop
        (𝓝 (∫ x, fderiv ℝ v x w * h x ∂μ)) := by
    have hhc : HasCompactSupport h := hgc.of_isClosed_subset isClosed_closure hhK
    have hhInt := hhK.trans hgK
    rw [integral_fderiv_mul_eq_of_lipschitzOn hvK hh hhc hhInt w]
    refine Tendsto.congr' (f₁ := fun n => ∫ x, fderiv ℝ h x (-w) * u n x ∂μ) ?_ ?_
    · filter_upwards [hulip] with n ⟨c, hcl⟩
      exact (integral_fderiv_mul_eq_of_lipschitzOn hcl hh hhc hhInt w).symm
    let p (x : E) := fderiv ℝ h x (-w)
    have hp : Continuous p := (hh.continuous_fderiv (by norm_num)).clm_apply continuous_const
    have hpK : tsupport p ⊆ K :=
      (tsupport_fderiv_apply_subset ℝ (f := h) (-w)).trans (hhInt.trans interior_subset)
    have hrestrict (f : E → ℝ) :
        (∫ x in K, p x * f x ∂μ) = ∫ x, p x * f x ∂μ :=
      setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by
        rw [image_eq_zero_of_notMem_tsupport (fun h => hx (hpK h)), zero_mul]
    suffices Tendsto (fun n => ∫ x in K, p x * u n x ∂μ) atTop
        (𝓝 (∫ x in K, p x * v x ∂μ)) by simpa only [hrestrict] using this
    obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn hvK.continuousOn
    have hnear := Metric.tendstoUniformlyOn_iff.mp huK 1 zero_lt_one
    apply tendsto_integral_filter_of_dominated_convergence (fun x => ‖p x‖ * (B + 1))
    · filter_upwards [hulip] with n ⟨c, hcl⟩
      exact (hp.continuousOn.mul hcl.continuousOn).aestronglyMeasurable hK.measurableSet
    · filter_upwards [hnear] with n hn
      filter_upwards [ae_restrict_mem hK.measurableSet] with x hx
      apply norm_mul_le_of_le le_rfl
      calc
        ‖u n x‖ ≤ ‖v x‖ + dist (u n x) (v x) := by
          rw [dist_eq_norm]
          simpa only [add_sub_cancel] using norm_add_le (v x) (u n x - v x)
        _ ≤ B + 1 := add_le_add (hB x hx) (by simpa only [dist_comm] using (hn x hx).le)
    · have hpc : HasCompactSupport p := hK.of_isClosed_subset isClosed_closure hpK
      exact ((hp.integrable_of_hasCompactSupport hpc).norm.restrict).mul_const _
    · filter_upwards [ae_restrict_mem hK.measurableSet] with x hx
      exact tendsto_const_nhds.mul (huK.tendsto_at hx)
  let D := max C (L : ℝ)
  have hD₀ : 0 ≤ D := NNReal.zero_le_coe.trans (le_max_right _ _)
  have hvD (x : E) (hx : x ∈ K) : ‖fderiv ℝ v x‖ ≤ D :=
    (norm_fderiv_le_of_lipschitzOn ℝ (mem_interior_iff_mem_nhds.mp (hKJ hx)) hvL).trans
      (le_max_right _ _)
  rw [Metric.tendsto_nhds]
  intro ε hε
  let A := D * ‖w‖ * μ.real K
  have hA : 0 ≤ A := by dsimp [A]; positivity
  let δ := ε / (3 * (A + 1))
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have herr : (D * ‖w‖ * δ) * μ.real K ≤ ε / 3 := by
    calc
      _ = A * δ := by dsimp [A]; ring
      _ ≤ (A + 1) * δ := mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hδ.le
      _ = _ := by dsimp [δ]; field_simp
  obtain ⟨h, hh, hclose, hsupport⟩ :=
    hg.exists_contDiff_approx 1 continuous_const (fun _ => hδ)
  have hhK : tsupport h ⊆ tsupport g := closure_mono hsupport
  have hclose' (x : E) (_ : x ∈ K) : ‖g x - h x‖ ≤ δ := by
    rw [← dist_eq_norm, dist_comm]
    exact (hclose x).le
  have hv_err := norm_integral_fderiv_mul_sub_le (μ := μ) hK hg hh.continuous
    (hgK.trans interior_subset) (hhK.trans (hgK.trans interior_subset)) hvD hclose' w
  filter_upwards [Metric.tendsto_nhds.mp (hsmooth hh hhK) (ε / 3) (by positivity), hC]
    with n hn hnC
  have hu_err := norm_integral_fderiv_mul_sub_le (μ := μ) hK hg hh.continuous
    (hgK.trans interior_subset) (hhK.trans (hgK.trans interior_subset))
    (f := u n) (D := D) (fun x hx => (hnC x (interior_subset (hKJ hx))).2.trans (le_max_left _ _))
    hclose' w
  rw [dist_eq_norm] at hn ⊢
  have ht := norm_add_le
    ((∫ x, fderiv ℝ (u n) x w * g x ∂μ) - ∫ x, fderiv ℝ (u n) x w * h x ∂μ)
    ((∫ x, fderiv ℝ (u n) x w * h x ∂μ) - ∫ x, fderiv ℝ v x w * g x ∂μ)
  rw [sub_add_sub_cancel] at ht
  have ht' := norm_sub_le
    ((∫ x, fderiv ℝ (u n) x w * h x ∂μ) - ∫ x, fderiv ℝ v x w * h x ∂μ)
    ((∫ x, fderiv ℝ v x w * g x ∂μ) - ∫ x, fderiv ℝ v x w * h x ∂μ)
  rw [sub_sub_sub_cancel_right] at ht'
  linarith
