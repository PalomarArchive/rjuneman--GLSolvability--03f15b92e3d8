/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GLSolvability.Infra.ModeZero.Pair
public import GLSolvability.Preliminaries.Analysis.InnerProductSpace.PiL2

/-!
# The bounded kernel in mode `0`

Node Z8 of `BLUEPRINT.md` (for X7, the nondegeneracy (A1) of the note). A solution of the
homogeneous mode-`0` system on `(0, ∞)` that is `O(r⁻¹)` at `0` and bounded at `∞` is `(a, 0)` for
a constant `a`: the phase component solves `(p z')' = 0` with `p = w² r`, so its flux is constant,
and a nonzero flux would make it grow like `r⁻²` at `0`; the amplitude component solves (2.6), is
a multiple of the regular solution at `0`, hence of Z5's positive solution `z₁,₀`, which grows
without bound at `∞`.

## Main results

* `GLSolvability.IsVortexProfile.exists_const_of_modeZero_phase`: the phase component.
* `GLSolvability.IsVortexProfile.eqOn_zero_of_isModeZeroSolution_of_isBigO`: the amplitude
  component.
* `GLSolvability.IsVortexProfile.mode_zero_kernel`: the mode-`0` system.
-/

@[expose] public section

open Set Filter Topology Real Asymptotics

namespace GLSolvability

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

variable {w : ℝ → ℝ}

/-! ### The phase component -/

/-- A positive constant flux `w² r z' = κ` makes `z` blow up like `−r⁻²` at `0⁺`, which
contradicts `z = O(r⁻¹)`. -/
private theorem false_of_flux_pos (hw : IsVortexProfile w) {z z' : ℝ → ℝ}
    (hd : ∀ r ∈ Ioi (0 : ℝ), HasDerivAt z (z' r) r) {κ : ℝ} (hκ : 0 < κ)
    (hflux : ∀ r ∈ Ioi (0 : ℝ), w r ^ 2 * r * z' r = κ)
    (h0 : z =O[𝓝[>] 0] fun r ↦ r⁻¹) : False := by
  obtain ⟨c, C, hc, hb⟩ := hw.exists_bound_min
  have hC : 0 < C := by
    have h1 := (hb 1 one_pos).2
    rw [min_self, mul_one] at h1
    linarith [hw.pos one_pos]
  set A := κ / (2 * C ^ 2) with hA
  have hA0 : 0 < A := by positivity
  set h : ℝ → ℝ := fun s ↦ z s + A * (s ^ 2)⁻¹ with hh
  have hderiv : ∀ s ∈ Ioi (0 : ℝ), HasDerivAt h (z' s - 2 * A * (s ^ 3)⁻¹) s := by
    intro s hs
    have hs0 : s ≠ 0 := ne_of_gt hs
    refine ((hd s hs).add (((hasDerivAt_pow 2 s).inv (pow_ne_zero 2 hs0)).const_mul A)).congr_deriv
      ?_
    field_simp
    ring
  -- `h` is monotone on `(0, 1]`, since `z' = κ/(w² r) ≥ κ/(C² r³)` there
  have hmono : MonotoneOn h (Ioc 0 1) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ioc 0 1)
      (fun s hs ↦ (hderiv s hs.1).continuousAt.continuousWithinAt) (fun s hs ↦ ?_) (fun s hs ↦ ?_)
    · rw [interior_Ioc] at hs
      exact (hderiv s hs.1).differentiableAt.differentiableWithinAt
    · rw [interior_Ioc] at hs
      have hs0 : 0 < s := hs.1
      have hw0 := hw.pos hs0
      have hws : w s ≤ C * s := by
        have := (hb s hs0).2
        rwa [min_eq_left hs.2.le] at this
      have hz' : z' s = κ / (w s ^ 2 * s) := by
        rw [← hflux s hs0]
        field_simp
      have hle : w s ^ 2 * s ≤ C ^ 2 * s ^ 3 := by
        have : w s ^ 2 ≤ (C * s) ^ 2 := pow_le_pow_left₀ hw0.le hws 2
        nlinarith
      have hdiv : κ / (C ^ 2 * s ^ 3) ≤ κ / (w s ^ 2 * s) :=
        div_le_div_of_nonneg_left hκ.le (by positivity) hle
      rw [(hderiv s hs0).deriv, hz', sub_nonneg]
      calc 2 * A * (s ^ 3)⁻¹ = κ / (C ^ 2 * s ^ 3) := by
            rw [hA]
            field_simp
        _ ≤ κ / (w s ^ 2 * s) := hdiv
  obtain ⟨K, hK⟩ := h0.bound
  have hlim : Tendsto (fun r : ℝ ↦ h 1 * r ^ 2 + K * r) (𝓝[>] 0) (𝓝 0) := by
    have : Tendsto (fun r : ℝ ↦ h 1 * r ^ 2 + K * r) (𝓝 0) (𝓝 (h 1 * 0 ^ 2 + K * 0)) :=
      ((continuous_const.mul (continuous_pow 2)).add (continuous_const.mul continuous_id)).tendsto 0
    simpa using this.mono_left nhdsWithin_le_nhds
  have hev : ∀ᶠ r in 𝓝[>] 0, A ≤ h 1 * r ^ 2 + K * r := by
    filter_upwards [hK, Ioo_mem_nhdsGT one_pos] with r hr hr1
    have hr0 : 0 < r := hr1.1
    have h1 : h r ≤ h 1 := hmono ⟨hr0, hr1.2.le⟩ ⟨one_pos, le_rfl⟩ hr1.2.le
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hr0)] at hr
    have hzr : -(K * r⁻¹) ≤ z r := neg_le_of_abs_le hr
    have hhr : h r = z r + A * (r ^ 2)⁻¹ := rfl
    have key : A * (r ^ 2)⁻¹ ≤ h 1 + K * r⁻¹ := by linarith
    calc A = r ^ 2 * (A * (r ^ 2)⁻¹) := by field_simp
      _ ≤ r ^ 2 * (h 1 + K * r⁻¹) := mul_le_mul_of_nonneg_left key (sq_nonneg r)
      _ = h 1 * r ^ 2 + K * r := by field_simp
  obtain ⟨r, hr1, hr2⟩ := (hev.and (hlim.eventually (gt_mem_nhds hA0))).exists
  linarith

/-- **The phase component** (blueprint Z8): a solution of `z'' = −(1/r + 2w'/w) z'` on `(0, ∞)`,
that is `(w² r z')' = 0`, which is `O(r⁻¹)` at `0⁺` is constant on `(0, ∞)`. -/
theorem IsVortexProfile.exists_const_of_modeZero_phase (hw : IsVortexProfile w)
    {z z' : ℝ → ℝ}
    (hz : ∀ r ∈ Ioi (0 : ℝ), HasDerivAt z (z' r) r ∧
      HasDerivAt z' (-((r⁻¹ + 2 * (deriv w r / w r)) * z' r)) r)
    (h0 : z =O[𝓝[>] 0] fun r ↦ r⁻¹) : ∃ a : ℝ, EqOn z (fun _ ↦ a) (Ioi 0) := by
  have hF : ∀ r ∈ Ioi (0 : ℝ), HasDerivAt (fun s ↦ w s ^ 2 * s * z' s) 0 r := by
    intro r hr
    have hwr : w r ≠ 0 := (hw.pos hr).ne'
    have hr0 : r ≠ 0 := ne_of_gt hr
    refine ((((hw.hasDerivAt hr).pow 2).mul (hasDerivAt_id r)).mul (hz r hr).2).congr_deriv ?_
    simp only [Pi.mul_apply, Pi.pow_apply, id]
    field_simp
    ring
  obtain ⟨κ, hκ⟩ := isOpen_Ioi.exists_is_const_of_deriv_eq_zero isPreconnected_Ioi
    (fun r hr ↦ (hF r hr).differentiableAt.differentiableWithinAt) fun r hr ↦ (hF r hr).deriv
  rcases lt_trichotomy κ 0 with hneg | rfl | hpos
  · exact (false_of_flux_pos hw (z := fun r ↦ -z r) (z' := fun r ↦ -z' r)
      (fun r hr ↦ (hz r hr).1.neg) (neg_pos.2 hneg)
      (fun r hr ↦ by rw [mul_neg, hκ r hr]) h0.neg_left).elim
  · have hz' : ∀ r ∈ Ioi (0 : ℝ), z' r = 0 := fun r hr ↦ by
      have h := hκ r hr
      have : w r ^ 2 * r ≠ 0 := by
        have := hw.pos hr
        have : (0 : ℝ) < r := hr
        positivity
      exact (mul_eq_zero.1 h).resolve_left this
    obtain ⟨a, ha⟩ := isOpen_Ioi.exists_is_const_of_deriv_eq_zero isPreconnected_Ioi
      (fun r hr ↦ (hz r hr).1.differentiableAt.differentiableWithinAt)
      fun r hr ↦ by rw [(hz r hr).1.deriv, hz' r hr, Pi.zero_apply]
    exact ⟨a, ha⟩
  · exact (false_of_flux_pos hw (fun r hr ↦ (hz r hr).1) hpos hκ h0).elim

/-! ### The amplitude component -/

private theorem tendsto_sq_nhdsGT : Tendsto (fun r : ℝ ↦ r ^ 2) (𝓝[>] 0) (𝓝 0) := by
  simpa using ((continuous_pow 2).tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds

/-- A positive solution of (2.6) on `(0, ∞)` with `z' = O(r)` on `(0, 1]` tends to `∞` at `∞`:
its flux `w² r z'` increases from `0` at `0⁺`, then at least linearly. -/
private theorem tendsto_atTop_of_pos (hw : IsVortexProfile w) {z z' : ℝ → ℝ}
    (hz : IsModeZeroSolution w (Ioi 0) z z') (hpos : ∀ r ∈ Ioi (0 : ℝ), 0 < z r) {C : ℝ}
    (hC : ∀ r ∈ Ioc (0 : ℝ) 1, |z' r| ≤ C * r) : Tendsto z atTop atTop := by
  set F : ℝ → ℝ := fun s ↦ w s ^ 2 * s * z' s with hFdef
  have hF : ∀ r ∈ Ioi (0 : ℝ), HasDerivAt F (2 * w r ^ 4 * r * z r) r := fun r hr ↦
    hw.hasDerivAt_flux_of_isModeZeroSolution hz hr
  have hFmono : StrictMonoOn F (Ioi 0) := by
    refine strictMonoOn_of_deriv_pos (convex_Ioi 0)
      (fun r hr ↦ (hF r hr).continuousAt.continuousWithinAt) fun r hr ↦ ?_
    rw [interior_Ioi] at hr
    rw [(hF r hr).deriv]
    have := hw.pos hr
    have := hpos r hr
    have : (0 : ℝ) < r := hr
    positivity
  have hF0 : Tendsto F (𝓝[>] 0) (𝓝 0) := by
    refine squeeze_zero_norm' ?_ (by simpa using tendsto_sq_nhdsGT.const_mul C)
    filter_upwards [Ioo_mem_nhdsGT one_pos] with r hr
    have hr0 : 0 < r := hr.1
    have hw0 := hw.pos hr0
    have hw1 : w r ^ 2 ≤ 1 := pow_le_one₀ hw0.le (hw.lt_one hr0).le
    rw [Real.norm_eq_abs, hFdef, abs_mul, abs_of_pos (by positivity : 0 < w r ^ 2 * r)]
    calc w r ^ 2 * r * |z' r| ≤ 1 * r * (C * r) := by
          gcongr
          exact hC r ⟨hr0, hr.2.le⟩
      _ = C * r ^ 2 := by ring
  have hFpos : ∀ r ∈ Ioi (0 : ℝ), 0 < F r := by
    intro r hr
    have hr2 : (0 : ℝ) < r / 2 := half_pos hr
    have hle : 0 ≤ F (r / 2) := by
      refine le_of_tendsto hF0 ?_
      filter_upwards [Ioo_mem_nhdsGT hr2] with s hs
      exact (hFmono hs.1 hr2 hs.2).le
    exact hle.trans_lt (hFmono hr2 hr (half_lt_self hr))
  have hz'pos : ∀ r ∈ Ioi (0 : ℝ), 0 < z' r := by
    intro r hr
    have h := hFpos r hr
    have := hw.pos hr
    have : (0 : ℝ) < r := hr
    exact pos_of_mul_pos_right h (by positivity)
  have hzmono : MonotoneOn z (Ioi 0) := by
    refine (strictMonoOn_of_deriv_pos (convex_Ioi 0)
      (fun r hr ↦ (hz r hr).1.continuousAt.continuousWithinAt) fun r hr ↦ ?_).monotoneOn
    rw [interior_Ioi] at hr
    rw [(hz r hr).1.deriv]
    exact hz'pos r hr
  obtain ⟨c, C', hc, hb⟩ := hw.exists_bound_min
  have hwc : ∀ s, 1 ≤ s → c ≤ w s := fun s hs ↦ by
    have := (hb s (by linarith)).1
    rwa [min_eq_right hs, mul_one] at this
  set κ := 2 * c ^ 4 * z 1 with hκ
  have hz1 : 0 < z 1 := hpos 1 (mem_Ioi.2 one_pos)
  have hκ0 : 0 < κ := by positivity
  -- `F s ≥ F 1 + κ (s − 1)` for `s ≥ 1`
  have hG : ∀ s ∈ Ioi (0 : ℝ),
      HasDerivAt (fun s ↦ F s - κ * s) (2 * w s ^ 4 * s * z s - κ * 1) s := fun s hs ↦
    (hF s hs).sub ((hasDerivAt_id' s).const_mul κ)
  have hFlin : ∀ s, 1 ≤ s → κ * (s - 1) ≤ F s := by
    have hmono : MonotoneOn (fun s ↦ F s - κ * s) (Ici 1) := by
      refine monotoneOn_of_deriv_nonneg (convex_Ici 1) (fun s hs ↦
        (hG s (lt_of_lt_of_le one_pos (mem_Ici.1 hs))).continuousAt.continuousWithinAt)
        (fun s hs ↦ ?_) (fun s hs ↦ ?_)
      · rw [interior_Ici] at hs
        exact (hG s (one_pos.trans (mem_Ioi.1 hs))).differentiableAt.differentiableWithinAt
      · rw [interior_Ici] at hs
        have hs1 : 1 < s := mem_Ioi.1 hs
        have hs0 : 0 < s := one_pos.trans hs1
        rw [(hG s hs0).deriv, sub_nonneg, mul_one, hκ]
        have h1 : c ^ 4 ≤ w s ^ 4 := pow_le_pow_left₀ hc.le (hwc s hs1.le) 4
        have h2 : z 1 ≤ z s := hzmono (mem_Ioi.2 one_pos) (mem_Ioi.2 hs0) hs1.le
        have h3 : 0 ≤ c ^ 4 := by positivity
        calc 2 * c ^ 4 * z 1 = 2 * c ^ 4 * 1 * z 1 := by ring
          _ ≤ 2 * w s ^ 4 * s * z s := by gcongr
    intro s hs
    have h := hmono (mem_Ici.2 le_rfl) (mem_Ici.2 hs) hs
    have := hFpos 1 (mem_Ioi.2 one_pos)
    simp only at h
    nlinarith
  -- `z' ≥ κ/2` on `[2, ∞)`
  have hz'lb : ∀ s, 2 ≤ s → κ / 2 ≤ z' s := by
    intro s hs
    have hs0 : 0 < s := by linarith
    have hw0 := hw.pos hs0
    have hw1 : w s ^ 2 ≤ 1 := pow_le_one₀ hw0.le (hw.lt_one hs0).le
    have hFs := hFlin s (by linarith)
    have hz's := hz'pos s hs0
    have h1 : κ * (s - 1) ≤ s * z' s := by
      calc κ * (s - 1) ≤ w s ^ 2 * s * z' s := hFs
        _ ≤ 1 * s * z' s := by gcongr
        _ = s * z' s := by ring
    nlinarith
  have hH : ∀ t ∈ Ioi (0 : ℝ),
      HasDerivAt (fun s ↦ z s - κ / 2 * s) (z' t - κ / 2 * 1) t := fun t ht ↦
    (hz t ht).1.sub ((hasDerivAt_id' t).const_mul (κ / 2))
  have hmono : MonotoneOn (fun s ↦ z s - κ / 2 * s) (Ici 2) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 2) (fun t ht ↦
      (hH t (show (0 : ℝ) < t by linarith [mem_Ici.1 ht])).continuousAt.continuousWithinAt)
      (fun t ht ↦ ?_) (fun t ht ↦ ?_)
    · rw [interior_Ici] at ht
      exact (hH t (show (0 : ℝ) < t by linarith [mem_Ioi.1 ht])).differentiableAt
        |>.differentiableWithinAt
    · rw [interior_Ici] at ht
      have ht2 : 2 < t := mem_Ioi.1 ht
      rw [(hH t (show (0 : ℝ) < t by linarith)).deriv, mul_one, sub_nonneg]
      exact hz'lb t ht2.le
  have hlin : Tendsto (fun s ↦ κ / 2 * s + (z 2 - κ)) atTop atTop :=
    tendsto_atTop_add_const_right _ _ (tendsto_id.const_mul_atTop (by positivity))
  refine tendsto_atTop_mono' atTop ?_ hlin
  filter_upwards [eventually_ge_atTop 2] with s hs
  have h := hmono (mem_Ici.2 le_rfl) (mem_Ici.2 hs) hs
  simp only at h
  linarith

/-- **The amplitude component** (blueprint Z8): a solution of (2.6) on `(0, ∞)` that is `O(r⁻¹)`
at `0⁺` and bounded at `∞` vanishes. -/
theorem IsVortexProfile.eqOn_zero_of_isModeZeroSolution_of_isBigO (hw : IsVortexProfile w)
    {z z' : ℝ → ℝ} (hz : IsModeZeroSolution w (Ioi 0) z z')
    (h0 : z =O[𝓝[>] 0] fun r ↦ r⁻¹) (hinf : z =O[atTop] fun _ ↦ (1 : ℝ)) :
    EqOn z 0 (Ioi 0) := by
  -- the span at the origin: the regular solution and the decaying one, normalized
  obtain ⟨zr, zr', hzr, δ, hδ, Cr, hbr⟩ := hw.exists_modeZero_regular
  have hzr1 : Tendsto zr (𝓝[>] 0) (𝓝 1) := by
    refine tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero' (Eventually.of_forall fun _ ↦
      norm_nonneg _) ?_ (by simpa using tendsto_sq_nhdsGT.const_mul Cr))
    filter_upwards [Ioo_mem_nhdsGT hδ] with r hr
    rw [Real.norm_eq_abs]
    exact (hbr r ⟨hr.1, hr.2.le⟩).1
  obtain ⟨z₂, z₂', hz₂, -, -, b, hb, hl₂, -⟩ := hw.exists_modeZero_decaying_pos
  have hz₂n : IsModeZeroSolution w (Ioi 0) (fun r ↦ b⁻¹ * z₂ r) (fun r ↦ b⁻¹ * z₂' r) := by
    intro r hr
    obtain ⟨h1, h2⟩ := hz₂ r hr
    exact ⟨h1.const_mul _, (h2.const_mul b⁻¹).congr_deriv (by ring)⟩
  have hl₂n : Tendsto (fun r ↦ r ^ 2 * (b⁻¹ * z₂ r)) (𝓝[>] 0) (𝓝 1) := by
    have h := hl₂.const_mul b⁻¹
    rw [inv_mul_cancel₀ hb.ne'] at h
    exact h.congr fun r ↦ by ring
  obtain ⟨α, β, e, -⟩ := hw.exists_eqOn_add_smul hzr hzr1 hz₂n hl₂n hz
  -- `r² z → 0`, so the singular coefficient vanishes
  have hL0 : Tendsto (fun r ↦ r ^ 2 * z r) (𝓝[>] 0) (𝓝 0) := by
    obtain ⟨K, hK⟩ := h0.bound
    have hid : Tendsto (fun r : ℝ ↦ r) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
    refine squeeze_zero_norm' ?_ (by simpa using hid.const_mul K)
    filter_upwards [hK, self_mem_nhdsWithin] with r hr hr0
    have hr0' : (0 : ℝ) < r := hr0
    simp only [Real.norm_eq_abs] at hr
    rw [abs_of_pos (inv_pos.2 hr0')] at hr
    rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg r)]
    calc r ^ 2 * |z r| ≤ r ^ 2 * (K * r⁻¹) := mul_le_mul_of_nonneg_left hr (sq_nonneg r)
      _ = K * r := by field_simp
  have hβ : β = 0 := by
    have h : Tendsto (fun r ↦ α * (r ^ 2 * zr r) + β * (r ^ 2 * (b⁻¹ * z₂ r))) (𝓝[>] 0)
        (𝓝 (α * (0 * 1) + β * 1)) :=
      ((tendsto_sq_nhdsGT.mul hzr1).const_mul α).add (hl₂n.const_mul β)
    simp only [mul_zero, mul_one, zero_add] at h
    refine tendsto_nhds_unique (h.congr' ?_) hL0
    filter_upwards [self_mem_nhdsWithin] with r hr
    rw [e hr]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  -- Z5's positive solution is a multiple of the regular one, and grows without bound
  obtain ⟨z₁, z₁', _z₂, _z₂', hz₁, -, hpos, -, Cp, hnear, -⟩ := hw.exists_modeZero_fundamental_pair
  have hb₁ : ∀ᶠ r in 𝓝[>] 0, |z₁ r| ≤ Cp := by
    filter_upwards [Ioo_mem_nhdsGT one_pos] with r hr
    rw [abs_of_pos (hpos r hr.1).1]
    exact (hnear r ⟨hr.1, hr.2.le⟩).1
  obtain ⟨c₁, hc₁, -⟩ := hw.exists_eqOn_smul_of_bounded hzr hzr1 hz₁ hb₁
  have hgrow := tendsto_atTop_of_pos hw hz₁ (fun r hr ↦ (hpos r hr).1)
    fun r hr ↦ (hnear r hr).2.1
  have hα : α = 0 := by
    by_contra hα
    obtain ⟨K, hK⟩ := hinf.bound
    have hev : ∀ᶠ r in atTop, z₁ r ≤ |c₁ / α| * K := by
      filter_upwards [hK, eventually_gt_atTop 0] with r hr hr0
      have hz₁r : z₁ r = c₁ / α * z r := by
        rw [hc₁ hr0, e hr0, hβ]
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, zero_mul, add_zero]
        field_simp
      rw [norm_one, mul_one, Real.norm_eq_abs] at hr
      calc z₁ r ≤ |z₁ r| := le_abs_self _
        _ = |c₁ / α| * |z r| := by rw [hz₁r, abs_mul]
        _ ≤ |c₁ / α| * K := mul_le_mul_of_nonneg_left hr (abs_nonneg _)
    obtain ⟨r, hr1, hr2⟩ := (hev.and (hgrow.eventually_gt_atTop (|c₁ / α| * K))).exists
    linarith
  intro r hr
  rw [e hr, hα, hβ]
  simp

/-- **The bounded kernel in mode `0`** (blueprint Z8): a solution of the homogeneous mode-`0`
system on `(0, ∞)` that is `O(r⁻¹)` at `0⁺` and bounded at `∞` is `(a, 0)` for a constant `a`. -/
theorem IsVortexProfile.mode_zero_kernel (hw : IsVortexProfile w) {u u' : ℝ → ℝ²}
    (hu : IsModeSolution w 0 1 (Ioi 0) 0 u u') (h0 : u =O[𝓝[>] 0] fun r ↦ r⁻¹)
    (hinf : u =O[atTop] fun _ ↦ (1 : ℝ)) : ∃ a : ℝ, EqOn u (fun _ ↦ !₂[a, 0]) (Ioi 0) := by
  have hcomp (i : Fin 2) {l : Filter ℝ} : (fun r ↦ u r i) =O[l] u :=
    isBigO_of_le l fun r ↦ by
      rw [Real.norm_eq_abs]
      exact EuclideanSpace.abs_apply_le_norm (u r) i
  have hph : ∀ r ∈ Ioi (0 : ℝ), HasDerivAt (fun r ↦ u r 0) (u' r 0) r ∧
      HasDerivAt (fun r ↦ u' r 0) (-((r⁻¹ + 2 * (deriv w r / w r)) * u' r 0)) r := by
    intro r hr
    obtain ⟨h1, h2⟩ := hu r hr
    have e1 := (EuclideanSpace.proj (0 : Fin 2) : ℝ² →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt r h1
    have e2 := (EuclideanSpace.proj (0 : Fin 2) : ℝ² →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt r h2
    refine ⟨e1, e2.congr_deriv ?_⟩
    simp [modeCoupling_apply]
  obtain ⟨a, ha⟩ := hw.exists_const_of_modeZero_phase hph ((hcomp 0).trans h0)
  have hamp := hw.eqOn_zero_of_isModeZeroSolution_of_isBigO
    (isModeZeroSolution_of_isModeSolution subset_rfl hu) ((hcomp 1).trans h0)
    ((hcomp 1).trans hinf)
  refine ⟨a, fun r hr ↦ ?_⟩
  ext i
  fin_cases i
  · simpa using ha hr
  · simpa using hamp hr

end GLSolvability
