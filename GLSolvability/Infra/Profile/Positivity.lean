/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GLSolvability.Infra.Profile.Bounds
public import GLSolvability.Infra.Profile.LogVariable
public import GLSolvability.Infra.Profile.Reflection
public import GLSolvability.Preliminaries.Analysis.ODE.SecondOrderLinear

/-!
# Every profile is positive

Node V6 of `BLUEPRINT.md`, the core of Corollary V′: if `IsVortexProfile w`, then `w > 0` on
`(0, ∞)`.

The proof is the reflection argument of Hervé–Hervé [9, Prop. 3] and Chen–Elliott–Qi
[1, Lemma 5.4], used once, at the last zero `R₀` of `w`:
1. the zero set of `w` in `[0, ∞)` is closed and bounded, so it has a largest element `R₀`; if
   `R₀ = 0` we conclude by the intermediate value theorem;
2. if `R₀ > 0`, then `w'(R₀) > 0`: otherwise `w = 0` on `[R₀, R₀ + 1]` by uniqueness for the
   linear equation `y'' + y'/r + (1 - 1/r² - w²) y = 0` (blueprint M17);
3. in the variable `t = log r`, `φ = logProfile w` and its reflection `ψ = reflect φ (log R₀)`
   satisfy the hypotheses of the reflection comparison (blueprint V15), which gives
   `w(r) < -w(R₀²/r)` for all `r > R₀`;
4. letting `r → ∞` gives `1 ≤ -w(0) = 0`.

## Main result

* `GLSolvability.IsVortexProfile.pos`
-/

@[expose] public section

open Set Filter Topology

namespace GLSolvability

namespace IsVortexProfile

variable {w : ℝ → ℝ}

/-- The nonnegative zeros have a largest element, beyond which the profile is positive. -/
private theorem exists_last_zero (hw : IsVortexProfile w) :
    ∃ R ≥ 0, w R = 0 ∧ ∀ r > R, 0 < w r := by
  let Z := Ici (0 : ℝ) ∩ w ⁻¹' ({0} : Set ℝ)
  have hc : IsClosed Z :=
    hw.continuousOn.preimage_isClosed_of_isClosed isClosed_Ici isClosed_singleton
  have hzero : 0 ∈ Z := ⟨by simp, hw.apply_zero⟩
  have htail := hw.tendsto_atTop.eventually_const_lt (show (0 : ℝ) < 1 by norm_num)
  obtain ⟨M, hM⟩ := eventually_atTop.mp htail
  have hb : BddAbove Z := by
    refine ⟨M, fun r hr ↦ le_of_not_ge fun h ↦ ?_⟩
    exact (hM r h).ne' hr.2
  let R := sSup Z
  have hR : R ∈ Z := hc.csSup_mem ⟨0, hzero⟩ hb
  refine ⟨R, hR.1, hR.2, fun r hr ↦ ?_⟩
  by_contra! hwr
  let s := max r M
  have hrs : r ≤ s := le_max_left _ _
  have hs : 0 < w s := hM s (le_max_right _ _)
  have hsub : Icc r s ⊆ Ici 0 := fun _ ht ↦ hR.1.trans (hr.le.trans ht.1)
  obtain ⟨t, ht, hwt⟩ := intermediate_value_Icc hrs (hw.continuousOn.mono hsub) ⟨hwr, hs.le⟩
  exact (hr.trans_le ht.1).not_ge (le_csSup hb ⟨hsub ht, hwt⟩)

/-- At a positive zero followed by positive values, the derivative cannot vanish. -/
private theorem deriv_ne_zero_at_last_zero (hw : IsVortexProfile w) {R : ℝ}
    (hR : 0 < R) (hwR : w R = 0) (hpos : ∀ r > R, 0 < w r) : deriv w R ≠ 0 := by
  intro hd
  let p : ℝ → ℝ := fun t ↦ 1 / t
  let q : ℝ → ℝ := fun t ↦ 1 - 1 / t ^ 2 - w t ^ 2
  have hsub : Icc R (R + 1) ⊆ Ioi 0 := fun _ ht ↦ hR.trans_le ht.1
  have hy : ContinuousOn w (Icc R (R + 1)) :=
    hw.continuousOn.mono (hsub.trans Ioi_subset_Ici_self)
  have hp : ContinuousOn p (Icc R (R + 1)) :=
    continuousOn_const.div continuousOn_id (fun t ht ↦ (hsub ht : 0 < t).ne')
  have hq : ContinuousOn q (Icc R (R + 1)) := by
    apply (continuousOn_const.sub (continuousOn_const.div (continuousOn_id.pow 2) ?_)).sub
      (hy.pow 2)
    exact fun t ht ↦ pow_ne_zero _ (hsub ht : 0 < t).ne'
  have he := eqOn_zero_of_secondOrderLinear hp hq hy (hw.continuousOn_deriv.mono hsub)
    (fun t ht ↦ (hw.hasDerivAt (hR.trans_le ht.1)).hasDerivWithinAt)
    (fun t ht ↦ ?_) hwR hd
  · have hend : R < R + 1 := by linarith
    exact (hpos (R + 1) hend).ne' (he (right_mem_Icc.mpr hend.le))
  · have ht₀ := hR.trans_le ht.1
    have hh := (hw.hasDerivAt_deriv ht₀).hasDerivWithinAt (s := Ici t)
    rw [hw.deriv_deriv_eq ht₀] at hh
    convert hh using 1 <;> try rfl
    simp only [p, q, div_eq_mul_inv, one_mul]
    ring

/-- The right-hand slopes at a positive last zero give a nonnegative derivative. -/
private theorem deriv_nonneg_at_last_zero (hw : IsVortexProfile w) {R : ℝ}
    (hR : 0 < R) (hwR : w R = 0) (hpos : ∀ r > R, 0 < w r) : 0 ≤ deriv w R := by
  have hl := (hasDerivAt_iff_tendsto_slope_left_right.mp (hw.hasDerivAt hR)).2
  apply ge_of_tendsto hl
  filter_upwards [self_mem_nhdsWithin] with t (ht : R < t)
  rw [slope_def_field, hwR, sub_zero]
  exact (div_pos (hpos t ht) (sub_pos.mpr ht)).le

/-- The reflected logarithmic profile tends to zero at the positive end. -/
private theorem tendsto_reflect (hw : IsVortexProfile w) (T₀ : ℝ) :
    Tendsto (reflect (logProfile w) T₀) atTop (𝓝 0) := by
  have harg : Tendsto (fun t : ℝ ↦ 2 * T₀ - t) atTop atBot := by
    simpa only [sub_eq_add_neg] using
      tendsto_atBot_add_const_left atTop (2 * T₀) tendsto_neg_atTop_atBot
  have hexp : Tendsto (fun t ↦ Real.exp (2 * T₀ - t)) atTop (𝓝[≥] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨Real.tendsto_exp_atBot.comp harg,
      Eventually.of_forall fun _ ↦ (Real.exp_pos _).le⟩
  change Tendsto (fun t ↦ -w (Real.exp (2 * T₀ - t))) atTop (𝓝 0)
  simpa [Function.comp_def] using (hw.tendsto_nhdsWithin_zero.comp hexp).neg

/-- **Blueprint V6.** Every profile is positive on `(0, ∞)`. -/
theorem pos (hw : IsVortexProfile w) {r : ℝ} (hr : 0 < r) : 0 < w r := by
  obtain ⟨R, hR, hwR, hpos⟩ := exists_last_zero hw
  rcases hR.eq_or_lt with hR₀ | hRpos
  · exact hpos r (hR₀ ▸ hr)
  exfalso
  have hdpos : 0 < deriv w R := lt_of_le_of_ne (deriv_nonneg_at_last_zero hw hRpos hwR hpos)
    (Ne.symm (deriv_ne_zero_at_last_zero hw hRpos hwR hpos))
  let T₀ := Real.log R
  let φ := logProfile w
  let ψ := reflect φ T₀
  have hE : Real.exp T₀ = R := Real.exp_log hRpos
  have hfix : 2 * T₀ - T₀ = T₀ := by ring
  have hφ₀ : φ T₀ = 0 := by simp [φ, logProfile, hE, hwR]
  have hψ₀ : ψ T₀ = 0 := by simp [ψ, reflect, hfix, hφ₀]
  have hd : deriv φ T₀ = deriv ψ T₀ := by
    rw [show deriv ψ T₀ = deriv φ (2 * T₀ - T₀) from
      deriv_reflect hw.contDiff_logProfile T₀ T₀, hfix]
  have hdφ : 0 < deriv φ T₀ := by
    rw [show deriv φ T₀ = Real.exp T₀ * deriv w (Real.exp T₀) from hw.deriv_logProfile T₀, hE]
    exact mul_pos hRpos hdpos
  have hφpos : ∀ t > T₀, 0 < φ t := by
    intro t ht
    apply hpos
    rw [← hE]
    exact Real.exp_lt_exp.mpr ht
  have hψle : ∀ t, ψ t ≤ 1 := by
    intro t
    change -w (Real.exp (2 * T₀ - t)) ≤ 1
    linarith [hw.neg_one_lt (Real.exp_pos (2 * T₀ - t))]
  have hcomp : ∀ t > T₀, φ t < ψ t := by
    intro t ht
    have ht' : t < t + 1 := by linarith
    exact reflection_comparison (ht.trans ht') hw.contDiff_logProfile
      (contDiff_reflect hw.contDiff_logProfile T₀) hw.deriv_deriv_logProfile
      (deriv_deriv_reflect hw.contDiff_logProfile hw.deriv_deriv_logProfile T₀)
      hφ₀ hψ₀ hd hdφ (fun u hu ↦ hφpos u hu.1) (fun u _ ↦ hψle u) t ⟨ht, ht'⟩
  have hlim : Tendsto φ atTop (𝓝 1) := hw.tendsto_atTop.comp Real.tendsto_exp_atTop
  have hcontra := le_of_tendsto_of_tendsto hlim (tendsto_reflect hw T₀)
    ((eventually_gt_atTop T₀).mono fun t ht ↦ (hcomp t ht).le)
  exact zero_lt_one.not_ge hcontra

end IsVortexProfile

end GLSolvability
