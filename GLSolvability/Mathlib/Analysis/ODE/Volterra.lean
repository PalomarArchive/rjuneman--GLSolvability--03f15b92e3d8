/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Integral.Prod

/-!
# Weighted contractions and linear integral equations

Node M2 of `BLUEPRINT.md`. Let `I ⊆ ℝ` and let `ω > 0` be a weight on `I`. For functions
`u : ℝ → E` the weighted size on `I` is the least `D` with `‖u r‖ ≤ D ω(r)` for `r ∈ I`.

* `exists_fixedPoint_of_weighted_contraction`: Banach's fixed point theorem on the weighted ball
  `{u ∈ C | ‖u‖ ≤ R ω on I}`, for a class `C` of functions closed under weighted-uniform limits
  (for example measurable or continuous functions). The map may be nonlinear.
* `exists_eq_add_integral`: the linear integral equation
  `u(r) = g(r) + ∫_{s ∈ I} K(r, s) u(s) ds` has a unique measurable solution of finite weighted
  size when `∫_I ‖K(r, s)‖ ω(s) ds ≤ ω(r)/2` and `‖g‖ ≤ G ω`; it satisfies `‖u‖ ≤ 2 G ω`.
  Volterra equations (integration from an endpoint to `r`) are the case where `K(r, s)`
  vanishes for `s` on one side of `r`.
* `continuousOn_of_eq_add_integral`: a measurable solution of finite weighted size is continuous
  on `I` when `g` is, and `K` is continuous in `r` for almost every `s`, with an integrable
  majorant.
-/

@[expose] public section

open MeasureTheory Filter Set
open scoped Topology

variable {E : Type*} [NormedAddCommGroup E]

private theorem weighted_contraction_error {I : Set ℝ} {ω : ℝ → ℝ}
    {R q : ℝ} (hq₀ : 0 ≤ q) (hq : q < 1) (C : Set (ℝ → E))
    (Φ : (ℝ → E) → ℝ → E)
    (hΦlip : ∀ u ∈ C, ∀ v ∈ C, (∀ r ∈ I, ‖u r‖ ≤ R * ω r) → (∀ r ∈ I, ‖v r‖ ≤ R * ω r) →
      ∀ D : ℝ, (∀ r ∈ I, ‖u r - v r‖ ≤ D * ω r) → ∀ r ∈ I, ‖Φ u r - Φ v r‖ ≤ q * D * ω r)
    {u : ℝ → E} (hu : u ∈ C) (huR : ∀ r ∈ I, ‖u r‖ ≤ R * ω r) (hfix : ∀ r ∈ I, Φ u r = u r)
    {v : ℝ → E} (hv : v ∈ C) (hvR : ∀ r ∈ I, ‖v r‖ ≤ R * ω r) {δ : ℝ}
    (hδ : ∀ r ∈ I, ‖Φ v r - v r‖ ≤ δ * ω r) :
    ∀ r ∈ I, ‖v r - u r‖ ≤ δ / (1 - q) * ω r := by
  have hit : ∀ n : ℕ, ∀ r ∈ I,
      ‖v r - u r‖ ≤ (δ * (1 - q ^ n) / (1 - q) + q ^ n * (2 * R)) * ω r := by
    intro n
    induction n with
    | zero =>
      intro r hr
      have hvBound := hvR r hr
      have huBound := huR r hr
      calc ‖v r - u r‖ ≤ ‖v r‖ + ‖u r‖ := norm_sub_le _ _
        _ ≤ _ := by simp; linarith
    | succ n ih =>
      intro r hr
      have hcontraction := hΦlip _ hv _ hu hvR huR _ ih r hr
      rw [hfix r hr] at hcontraction
      have hdenom : (1 - q) ≠ 0 := (sub_pos.mpr hq).ne'
      calc ‖v r - u r‖ ≤ ‖v r - Φ v r‖ + ‖Φ v r - u r‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
        _ ≤ δ * ω r + q * (δ * (1 - q ^ n) / (1 - q) + q ^ n * (2 * R)) * ω r := by
          rw [norm_sub_rev]
          exact add_le_add (hδ r hr) hcontraction
        _ = _ := by field_simp; ring
  intro r hr
  have ht : Tendsto (fun n : ℕ ↦ (δ * (1 - q ^ n) / (1 - q) + q ^ n * (2 * R)) * ω r) atTop
      (𝓝 ((δ * (1 - 0) / (1 - q) + 0 * (2 * R)) * ω r)) := by
    have hpow := tendsto_pow_atTop_nhds_zero_of_lt_one hq₀ hq
    exact ((((tendsto_const_nhds.sub hpow).const_mul δ).div_const _).add
      (hpow.mul_const _)).mul_const _
  simp only [sub_zero, mul_one, zero_mul, add_zero] at ht
  exact ge_of_tendsto ht (Eventually.of_forall fun n ↦ hit n r hr)

/-- **Weighted contraction principle** (blueprint M2). Let `C` be a class of functions closed under
weighted-uniform limits on `I`, and let `Φ` map the weighted ball `‖u‖ ≤ R ω` of `C` into itself
and contract weighted distances there by the factor `q < 1`. If the ball contains some `u₀`, then
`Φ` has a fixed point `u` on `I` in the ball. Moreover, every `v` in the ball with
`‖Φ v − v‖ ≤ δ ω` on `I` satisfies `‖v − u‖ ≤ δ ω / (1 − q)` there: with `δ = 0` this is
uniqueness on `I`, and it gives Lipschitz dependence of `u` on parameters of `Φ`. -/
theorem exists_fixedPoint_of_weighted_contraction [CompleteSpace E] {I : Set ℝ} {ω : ℝ → ℝ}
    (hω : ∀ r ∈ I, 0 < ω r) {R q : ℝ} (hq₀ : 0 ≤ q) (hq : q < 1) (C : Set (ℝ → E))
    (hC : ∀ (u : ℕ → ℝ → E) (v : ℝ → E), (∀ n, u n ∈ C) →
      (∀ ε > 0, ∀ᶠ n in atTop, ∀ r ∈ I, ‖u n r - v r‖ ≤ ε * ω r) → v ∈ C)
    (Φ : (ℝ → E) → ℝ → E)
    (hΦC : ∀ u ∈ C, (∀ r ∈ I, ‖u r‖ ≤ R * ω r) → Φ u ∈ C ∧ ∀ r ∈ I, ‖Φ u r‖ ≤ R * ω r)
    (hΦlip : ∀ u ∈ C, ∀ v ∈ C, (∀ r ∈ I, ‖u r‖ ≤ R * ω r) → (∀ r ∈ I, ‖v r‖ ≤ R * ω r) →
      ∀ D : ℝ, (∀ r ∈ I, ‖u r - v r‖ ≤ D * ω r) → ∀ r ∈ I, ‖Φ u r - Φ v r‖ ≤ q * D * ω r)
    {u₀ : ℝ → E} (hu₀ : u₀ ∈ C) (hu₀R : ∀ r ∈ I, ‖u₀ r‖ ≤ R * ω r) :
    ∃ u ∈ C, (∀ r ∈ I, ‖u r‖ ≤ R * ω r) ∧ (∀ r ∈ I, Φ u r = u r) ∧
      ∀ v ∈ C, (∀ r ∈ I, ‖v r‖ ≤ R * ω r) → ∀ δ : ℝ, (∀ r ∈ I, ‖Φ v r - v r‖ ≤ δ * ω r) →
        ∀ r ∈ I, ‖v r - u r‖ ≤ δ / (1 - q) * ω r := by
  classical
  let u : ℕ → ℝ → E := fun n ↦ Φ^[n] u₀
  have hsucc : ∀ n, u (n + 1) = Φ (u n) := fun n ↦ Function.iterate_succ_apply' Φ n u₀
  have hu : ∀ n, u n ∈ C ∧ ∀ r ∈ I, ‖u n r‖ ≤ R * ω r := by
    intro n
    induction n with
    | zero => exact ⟨hu₀, hu₀R⟩
    | succ n ih =>
      rw [hsucc]
      exact hΦC _ ih.1 ih.2
  have hstep : ∀ n, ∀ r ∈ I, ‖u (n + 1) r - u n r‖ ≤ q ^ n * (2 * R) * ω r := by
    intro n
    induction n with
    | zero =>
      intro r hr
      have h1 := (hu 1).2 r hr
      have h0 := (hu 0).2 r hr
      calc ‖u (0 + 1) r - u 0 r‖ ≤ ‖u 1 r‖ + ‖u 0 r‖ := norm_sub_le _ _
        _ ≤ q ^ 0 * (2 * R) * ω r := by simp; linarith
    | succ n ih =>
      intro r hr
      have hcontraction := hΦlip _ (hu (n + 1)).1 _ (hu n).1 (hu (n + 1)).2 (hu n).2 _ ih r hr
      have e : u (n + 1 + 1) r - u (n + 1) r = Φ (u (n + 1)) r - Φ (u n) r := by
        rw [hsucc (n + 1)]; congr 1; rw [hsucc n]
      rw [e]
      calc _ ≤ q * (q ^ n * (2 * R)) * ω r := hcontraction
        _ = q ^ (n + 1) * (2 * R) * ω r := by ring
  have hdist : ∀ r ∈ I, ∀ n, dist (u n r) (u (n + 1) r) ≤ (2 * R * ω r) * q ^ n := by
    intro r hr n
    rw [dist_comm, dist_eq_norm]
    calc _ ≤ q ^ n * (2 * R) * ω r := hstep n r hr
      _ = _ := by ring
  let v : ℝ → E := fun r ↦ limUnder atTop (fun n ↦ u n r)
  have hlim : ∀ r ∈ I, Tendsto (fun n ↦ u n r) atTop (𝓝 (v r)) := fun r hr ↦
    tendsto_nhds_limUnder (cauchySeq_tendsto_of_complete
      (cauchySeq_of_le_geometric q _ hq (hdist r hr)))
  have hbound : ∀ r ∈ I, ∀ n, ‖u n r - v r‖ ≤ (2 * R * q ^ n / (1 - q)) * ω r := by
    intro r hr n
    rw [← dist_eq_norm]
    calc _ ≤ (2 * R * ω r) * q ^ n / (1 - q) :=
          dist_le_of_le_geometric_of_tendsto q _ hq (hdist r hr) (hlim r hr) n
      _ = _ := by ring
  have hεt : Tendsto (fun n : ℕ ↦ 2 * R * q ^ n / (1 - q)) atTop (𝓝 0) := by
    simpa using ((tendsto_pow_atTop_nhds_zero_of_lt_one hq₀ hq).const_mul (2 * R)).div_const
      (1 - q)
  have hvC : v ∈ C := by
    refine hC u v (fun n ↦ (hu n).1) fun ε hε ↦ ?_
    filter_upwards [(hεt.eventually (ge_mem_nhds hε))] with n hn r hr
    exact (hbound r hr n).trans (mul_le_mul_of_nonneg_right hn (hω r hr).le)
  have hvR : ∀ r ∈ I, ‖v r‖ ≤ R * ω r := fun r hr ↦
    le_of_tendsto (hlim r hr).norm (Eventually.of_forall fun n ↦ (hu n).2 r hr)
  have hfix : ∀ r ∈ I, Φ v r = v r := by
    intro r hr
    refine tendsto_nhds_unique ?_ ((hlim r hr).comp (tendsto_add_atTop_nat 1))
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
      (by simpa using (hεt.const_mul q).mul_const (ω r))
    simp only [Function.comp_apply, hsucc]
    exact (hΦlip _ (hu n).1 _ hvC (hu n).2 hvR _ (fun r hr ↦ hbound r hr n) r hr).trans_eq
      (by ring)
  refine ⟨v, hvC, hvR, hfix, ?_⟩
  intro w hw hwR δ hδ
  exact weighted_contraction_error hq₀ hq C Φ hΦlip hvC hvR hfix hw hwR hδ

variable [NormedSpace ℝ E]

/-- **Linear weighted integral equations** (blueprint M2). If `∫_I ‖K(r, s)‖ ω(s) ds ≤ ω(r)/2` and
`‖g‖ ≤ G ω` on `I`, then `u(r) = g(r) + ∫_{s ∈ I} K(r, s) u(s) ds` has a measurable solution with
`‖u‖ ≤ 2 G ω` on `I`, and it is the only measurable solution of finite weighted size. -/
theorem exists_eq_add_integral [CompleteSpace E] {I : Set ℝ} (hI : MeasurableSet I)
    {ω : ℝ → ℝ} (hω : ∀ r ∈ I, 0 < ω r) {g : ℝ → E} {K : ℝ → ℝ → E →L[ℝ] E} {G : ℝ}
    (hg : AEStronglyMeasurable g (volume.restrict I)) (hgω : ∀ r ∈ I, ‖g r‖ ≤ G * ω r)
    (hK : AEStronglyMeasurable (Function.uncurry K)
      ((volume.restrict I).prod (volume.restrict I)))
    (hKr : ∀ r ∈ I, AEStronglyMeasurable (K r) (volume.restrict I))
    (hKi : ∀ r ∈ I, IntegrableOn (fun s ↦ ‖K r s‖ * ω s) I)
    (hKω : ∀ r ∈ I, ∫ s in I, ‖K r s‖ * ω s ≤ ω r / 2) :
    ∃ u : ℝ → E, AEStronglyMeasurable u (volume.restrict I) ∧ (∀ r ∈ I, ‖u r‖ ≤ 2 * G * ω r) ∧
      (∀ r ∈ I, IntegrableOn (fun s ↦ K r s (u s)) I ∧ u r = g r + ∫ s in I, K r s (u s)) ∧
      ∀ v : ℝ → E, AEStronglyMeasurable v (volume.restrict I) →
        (∃ D : ℝ, ∀ r ∈ I, ‖v r‖ ≤ D * ω r) →
        (∀ r ∈ I, v r = g r + ∫ s in I, K r s (v s)) → ∀ r ∈ I, v r = u r := by
  set C : Set (ℝ → E) := {u | AEStronglyMeasurable u (volume.restrict I)}
  set Φ : (ℝ → E) → ℝ → E := fun u r ↦ g r + ∫ s in I, K r s (u s) with hΦdef
  have hG : ∀ r ∈ I, 0 ≤ G := fun r hr ↦
    nonneg_of_mul_nonneg_left ((norm_nonneg _).trans (hgω r hr)) (hω r hr)
  have hC : ∀ (u : ℕ → ℝ → E) (v : ℝ → E), (∀ n, u n ∈ C) →
      (∀ ε > 0, ∀ᶠ n in atTop, ∀ r ∈ I, ‖u n r - v r‖ ≤ ε * ω r) → v ∈ C := by
    intro u v hu h
    refine aestronglyMeasurable_of_tendsto_ae atTop hu ?_
    refine ae_restrict_of_forall_mem hI fun r hr ↦ ?_
    rw [tendsto_iff_norm_sub_tendsto_zero, Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N, hN⟩ := (h (ε / 2 / ω r) (by have := hω r hr; positivity)).exists_forall_of_atTop
    refine ⟨N, fun n hn ↦ ?_⟩
    have := hN n hn r hr
    rw [div_mul_cancel₀ _ (hω r hr).ne'] at this
    rw [Real.dist_eq, sub_zero, abs_norm]
    linarith
  have hmeasF : ∀ u ∈ C, ∀ r ∈ I, AEStronglyMeasurable (fun s ↦ K r s (u s)) (volume.restrict I) :=
    fun u hu r hr ↦ (ContinuousLinearMap.id ℝ (E →L[ℝ] E)).aestronglyMeasurable_comp₂ (hKr r hr) hu
  have hbd : ∀ (u : ℝ → E) (D : ℝ), (∀ r ∈ I, ‖u r‖ ≤ D * ω r) → ∀ r ∈ I,
      ∀ᵐ s ∂(volume.restrict I), ‖K r s (u s)‖ ≤ D * (‖K r s‖ * ω s) := by
    intro u D hu r hr
    filter_upwards [ae_restrict_mem hI] with s hs
    calc ‖K r s (u s)‖ ≤ ‖K r s‖ * ‖u s‖ := (K r s).le_opNorm _
      _ ≤ ‖K r s‖ * (D * ω s) := by gcongr; exact hu s hs
      _ = D * (‖K r s‖ * ω s) := by ring
  have hint : ∀ u ∈ C, ∀ D : ℝ, (∀ r ∈ I, ‖u r‖ ≤ D * ω r) → ∀ r ∈ I,
      IntegrableOn (fun s ↦ K r s (u s)) I := fun u hu D huD r hr ↦
    ((hKi r hr).const_mul D).mono' (hmeasF u hu r hr) (hbd u D huD r hr)
  have hnI : ∀ u ∈ C, ∀ D : ℝ, (∀ r ∈ I, ‖u r‖ ≤ D * ω r) → ∀ r ∈ I,
      ‖∫ s in I, K r s (u s)‖ ≤ D * (ω r / 2) := by
    intro u hu D huD r hr
    have hD : 0 ≤ D := nonneg_of_mul_nonneg_left ((norm_nonneg _).trans (huD r hr)) (hω r hr)
    calc ‖∫ s in I, K r s (u s)‖ ≤ ∫ s in I, D * (‖K r s‖ * ω s) :=
          norm_integral_le_of_norm_le ((hKi r hr).const_mul D) (hbd u D huD r hr)
      _ = D * ∫ s in I, ‖K r s‖ * ω s := integral_const_mul _ _
      _ ≤ D * (ω r / 2) := by gcongr; exact hKω r hr
  have hΦC : ∀ R', 2 * G ≤ R' → ∀ u ∈ C, (∀ r ∈ I, ‖u r‖ ≤ R' * ω r) →
      Φ u ∈ C ∧ ∀ r ∈ I, ‖Φ u r‖ ≤ R' * ω r := by
    intro R' hR' u hu huR
    refine ⟨?_, fun r hr ↦ ?_⟩
    · have h2 : AEStronglyMeasurable (fun p : ℝ × ℝ ↦ K p.1 p.2 (u p.2))
          ((volume.restrict I).prod (volume.restrict I)) :=
        (ContinuousLinearMap.id ℝ (E →L[ℝ] E)).aestronglyMeasurable_comp₂ hK hu.comp_snd
      exact hg.add h2.integral_prod_right'
    · have := hω r hr
      calc ‖Φ u r‖ ≤ ‖g r‖ + ‖∫ s in I, K r s (u s)‖ := norm_add_le _ _
        _ ≤ G * ω r + R' * (ω r / 2) := add_le_add (hgω r hr) (hnI u hu R' huR r hr)
        _ ≤ R' * ω r := by nlinarith
  have hlip : ∀ R' : ℝ, ∀ u ∈ C, ∀ v ∈ C, (∀ r ∈ I, ‖u r‖ ≤ R' * ω r) →
      (∀ r ∈ I, ‖v r‖ ≤ R' * ω r) →
      ∀ D : ℝ, (∀ r ∈ I, ‖u r - v r‖ ≤ D * ω r) → ∀ r ∈ I,
        ‖Φ u r - Φ v r‖ ≤ 1 / 2 * D * ω r := by
    intro R' u hu v hv huR hvR D hD r hr
    have hsub : Φ u r - Φ v r = ∫ s in I, K r s ((u - v) s) := by
      simp only [hΦdef, add_sub_add_left_eq_sub, Pi.sub_apply, map_sub]
      rw [integral_sub (hint u hu R' huR r hr) (hint v hv R' hvR r hr)]
    rw [hsub]
    have := hnI (u - v) (hu.sub hv) D hD r hr
    linarith
  obtain ⟨u, huC, huR, hfix, -⟩ := exists_fixedPoint_of_weighted_contraction hω
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num) C hC Φ (hΦC _ le_rfl) (hlip _)
    (u₀ := 0) aestronglyMeasurable_const
    (fun r hr ↦ by simpa using mul_nonneg (mul_nonneg zero_le_two (hG r hr)) (hω r hr).le)
  refine ⟨u, huC, huR, fun r hr ↦ ⟨hint u huC _ huR r hr, (hfix r hr).symm⟩, ?_⟩
  rintro v hv ⟨D, hvD⟩ hvfix r hr
  have hmono : ∀ (w : ℝ → E) (a b : ℝ), a ≤ b → (∀ r ∈ I, ‖w r‖ ≤ a * ω r) →
      ∀ r ∈ I, ‖w r‖ ≤ b * ω r := fun w a b hab hw r hr ↦
    (hw r hr).trans (mul_le_mul_of_nonneg_right hab (hω r hr).le)
  obtain ⟨w, -, -, -, herror⟩ := exists_fixedPoint_of_weighted_contraction hω
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num) C hC Φ (hΦC _ (le_max_left _ D))
    (hlip _) (u₀ := u) huC (hmono u _ _ (le_max_left _ D) huR)
  have hvw := herror v hv (hmono v _ _ (le_max_right _ _) hvD) 0
    (fun s hs => by simp [← hvfix s hs, hΦdef]) r hr
  have huw := herror u huC (hmono u _ _ (le_max_left _ D) huR) 0
    (fun s hs => by rw [hfix s hs, sub_self, norm_zero, zero_mul]) r hr
  simp only [zero_div, zero_mul, norm_le_zero_iff, sub_eq_zero] at hvw huw
  exact hvw.trans huw.symm

/-- **Continuity of solutions of integral equations** (blueprint M2). A measurable solution of
`u(r) = g(r) + ∫_{s ∈ I} K(r, s) u(s) ds` with `‖u‖ ≤ D ω` on `I` is continuous on `I` if `g` is,
if `r ↦ K(r, s)` is continuous within `I` at each `r₀ ∈ I` for almost every `s ∈ I`, and if
`‖K(r, s)‖ ω(s)` has an integrable majorant for `r` near each `r₀`. Kernels with a jump on the
diagonal `s = r`, as in Volterra equations, satisfy the continuity hypothesis. -/
theorem continuousOn_of_eq_add_integral {I : Set ℝ} (hI : MeasurableSet I) {ω : ℝ → ℝ} {D : ℝ}
    (hD : 0 ≤ D) {u g : ℝ → E} {K : ℝ → ℝ → E →L[ℝ] E}
    (hu : AEStronglyMeasurable u (volume.restrict I)) (huω : ∀ r ∈ I, ‖u r‖ ≤ D * ω r)
    (heq : ∀ r ∈ I, u r = g r + ∫ s in I, K r s (u s)) (hg : ContinuousOn g I)
    (hKr : ∀ r ∈ I, AEStronglyMeasurable (K r) (volume.restrict I))
    (hKc : ∀ r₀ ∈ I, ∀ᵐ s ∂(volume.restrict I), ContinuousWithinAt (fun r ↦ K r s) I r₀)
    (hKd : ∀ r₀ ∈ I, ∃ b : ℝ → ℝ, IntegrableOn b I ∧
      ∀ᶠ r in 𝓝[I] r₀, ∀ᵐ s ∂(volume.restrict I), ‖K r s‖ * ω s ≤ b s) :
    ContinuousOn u I := by
  have hT : ContinuousOn (fun r ↦ ∫ s in I, K r s (u s)) I := by
    intro r₀ hr₀
    obtain ⟨b, hb, hbd⟩ := hKd r₀ hr₀
    refine continuousWithinAt_of_dominated (bound := fun s ↦ D * b s) ?_ ?_ (hb.const_mul D) ?_
    · filter_upwards [self_mem_nhdsWithin] with r hr
      exact (ContinuousLinearMap.id ℝ (E →L[ℝ] E)).aestronglyMeasurable_comp₂ (hKr r hr) hu
    · filter_upwards [hbd] with r hr
      filter_upwards [hr, ae_restrict_mem hI] with s hs hsI
      calc ‖K r s (u s)‖ ≤ ‖K r s‖ * ‖u s‖ := (K r s).le_opNorm _
        _ ≤ ‖K r s‖ * (D * ω s) := by gcongr; exact huω s hsI
        _ = D * (‖K r s‖ * ω s) := by ring
        _ ≤ D * b s := by gcongr
    · filter_upwards [hKc r₀ hr₀] with s hs
      exact hs.clm_apply continuousWithinAt_const
  exact (hg.add hT).congr heq
