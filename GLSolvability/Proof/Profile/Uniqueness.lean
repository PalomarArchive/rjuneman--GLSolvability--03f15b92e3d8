/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GLSolvability.Proof.Profile.Infinity
public import GLSolvability.Proof.Profile.Origin

/-!
# Uniqueness of the profile

Node V11 of `BLUEPRINT.md`. Two profiles agree on `[0, ∞)`.

For positive profiles `w₁`, `w₂` (V6) let `aᵢ = wᵢ'/wᵢ` and `F = r (a₁ − a₂)(w₁² − w₂²)` on
`(0, ∞)`. The profile equation gives `(r a)' = 1/r − r(1 − w²) − r a²`, and then
`F' = r (w₁² − w₂²)² + r (a₁ − a₂)² (w₁² + w₂²) ≥ 0`
(the pointwise form of the Picone / Brezis–Oswald identity). `F → 0` at `0` (V8:
`aᵢ = 1/r − r/4 + O(r³)`) and at `∞` (V9: `aᵢ = O(r⁻³)`), so the monotone function `F` vanishes
identically, hence so does `F'`, and `w₁² = w₂²`.

## Main results

* `GLSolvability.IsVortexProfile.eqOn_Ici`
-/

@[expose] public section

open Set Filter Topology

namespace GLSolvability

variable {w : ℝ → ℝ}

/-- `(r a)' = 1/r − r(1 − w²) − r a²` with `a = w'/w`. -/
private theorem hasDerivAt_mul_logDeriv (hw : IsVortexProfile w) {r : ℝ} (hr : 0 < r) :
    HasDerivAt (fun t ↦ t * (deriv w t / w t))
      (1 / r - r * (1 - w r ^ 2) - r * (deriv w r / w r) ^ 2) r := by
  have hne : w r ≠ 0 := (hw.pos hr).ne'
  have h : HasDerivAt (fun t ↦ t * (deriv w t / w t)) _ r :=
    (hasDerivAt_id' r).mul ((hw.hasDerivAt_deriv hr).div (hw.hasDerivAt hr) hne)
  refine h.congr_deriv ?_
  rw [hw.deriv_deriv_eq hr]
  field_simp
  ring

/-- `r w'(r) / w(r) → 1` as `r ↓ 0` (from V8). -/
private theorem tendsto_mul_logDeriv_zero (hw : IsVortexProfile w) :
    Tendsto (fun t ↦ t * (deriv w t / w t)) (𝓝[>] 0) (𝓝 1) := by
  obtain ⟨α, hα, -, ρ, hρ, C, hb⟩ := hw.exists_origin_bounds
  have hlim : Tendsto (fun t : ℝ ↦ 1 - t ^ 2 / 4 + C * t ^ 4) (𝓝[>] 0) (𝓝 1) := by
    have : Tendsto (fun t : ℝ ↦ 1 - t ^ 2 / 4 + C * t ^ 4) (𝓝 0) (𝓝 (1 - 0 ^ 2 / 4 + C * 0 ^ 4)) :=
      ((continuous_const.sub ((continuous_pow 2).div_const 4)).add
        (continuous_const.mul (continuous_pow 4))).tendsto 0
    simpa using this.mono_left nhdsWithin_le_nhds
  have hlim' : Tendsto (fun t : ℝ ↦ 1 - t ^ 2 / 4 - C * t ^ 4) (𝓝[>] 0) (𝓝 1) := by
    have : Tendsto (fun t : ℝ ↦ 1 - t ^ 2 / 4 - C * t ^ 4) (𝓝 0) (𝓝 (1 - 0 ^ 2 / 4 - C * 0 ^ 4)) :=
      ((continuous_const.sub ((continuous_pow 2).div_const 4)).sub
        (continuous_const.mul (continuous_pow 4))).tendsto 0
    simpa using this.mono_left nhdsWithin_le_nhds
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlim' hlim ?_ ?_
  · filter_upwards [Ioo_mem_nhdsGT hρ] with t ht
    have h := (abs_le.mp ((hb t ht).2.2.2.2.2)).1
    have ht0 := ht.1
    have h4 : t * (C * t ^ 3) = C * t ^ 4 := by ring
    have h1 : t * (1 / t - t / 4) = 1 - t ^ 2 / 4 := by field_simp
    nlinarith [mul_le_mul_of_nonneg_left h ht0.le]
  · filter_upwards [Ioo_mem_nhdsGT hρ] with t ht
    have h := (abs_le.mp ((hb t ht).2.2.2.2.2)).2
    have ht0 := ht.1
    have h4 : t * (C * t ^ 3) = C * t ^ 4 := by ring
    have h1 : t * (1 / t - t / 4) = 1 - t ^ 2 / 4 := by field_simp
    nlinarith [mul_le_mul_of_nonneg_left h ht0.le]

/-- `r w'(r) → 0` as `r → ∞` (from V9). -/
private theorem tendsto_mul_deriv_atTop (hw : IsVortexProfile w) :
    Tendsto (fun t ↦ t * deriv w t) atTop (𝓝 0) := by
  obtain ⟨R, C, hR, hb⟩ := hw.exists_infinity_bounds
  have hg : Tendsto (fun t : ℝ ↦ 1 / t ^ 2 + |C| / t ^ 4) atTop (𝓝 0) := by
    have h2 := (tendsto_const_nhds (x := (1 : ℝ))).div_atTop
      (tendsto_pow_atTop (α := ℝ) (two_ne_zero))
    have h4 := (tendsto_const_nhds (x := |C|)).div_atTop
      (tendsto_pow_atTop (α := ℝ) (by norm_num : (4 : ℕ) ≠ 0))
    simpa using h2.add h4
  refine squeeze_zero_norm' ?_ hg
  filter_upwards [eventually_ge_atTop R] with t ht
  have ht0 : 0 < t := hR.trans_le ht
  have h := (hb t ht).2.2.1
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos ht0]
  have e1 : t * (1 / t ^ 3) = 1 / t ^ 2 := by field_simp
  have e2 : t * (|C| / t ^ 5) = |C| / t ^ 4 := by field_simp
  have hC : C / t ^ 5 ≤ |C| / t ^ 5 := div_le_div_of_nonneg_right (le_abs_self C) (by positivity)
  have hd : |deriv w t| ≤ 1 / t ^ 3 + |C| / t ^ 5 := by
    have := abs_sub_abs_le_abs_sub (deriv w t) (1 / t ^ 3)
    rw [abs_of_pos (by positivity : (0 : ℝ) < 1 / t ^ 3)] at this
    linarith
  calc t * |deriv w t| ≤ t * (1 / t ^ 3 + |C| / t ^ 5) := mul_le_mul_of_nonneg_left hd ht0.le
    _ = 1 / t ^ 2 + |C| / t ^ 4 := by rw [mul_add, e1, e2]

/-- `r w'(r) / w(r) → 0` as `r → ∞`. -/
private theorem tendsto_mul_logDeriv_atTop (hw : IsVortexProfile w) :
    Tendsto (fun t ↦ t * (deriv w t / w t)) atTop (𝓝 0) := by
  have h := (tendsto_mul_deriv_atTop hw).div hw.tendsto_atTop one_ne_zero
  rw [zero_div] at h
  refine h.congr (fun t ↦ ?_)
  simp only [Pi.div_apply]
  ring

/-- **Uniqueness of the profile** (blueprint V11): two profiles agree on `[0, ∞)`. -/
theorem IsVortexProfile.eqOn_Ici {w₁ w₂ : ℝ → ℝ} (hw₁ : IsVortexProfile w₁)
    (hw₂ : IsVortexProfile w₂) : EqOn w₁ w₂ (Ici 0) := by
  let b₁ : ℝ → ℝ := fun t ↦ t * (deriv w₁ t / w₁ t)
  let b₂ : ℝ → ℝ := fun t ↦ t * (deriv w₂ t / w₂ t)
  let F : ℝ → ℝ := fun t ↦ (b₁ t - b₂ t) * (w₁ t ^ 2 - w₂ t ^ 2)
  let G : ℝ → ℝ := fun t ↦ t * (w₁ t ^ 2 - w₂ t ^ 2) ^ 2 +
    t * (deriv w₁ t / w₁ t - deriv w₂ t / w₂ t) ^ 2 * (w₁ t ^ 2 + w₂ t ^ 2)
  -- Step 2: `F' = G`.
  have hF : ∀ r, 0 < r → HasDerivAt F (G r) r := by
    intro r hr
    have h₁ := hasDerivAt_mul_logDeriv hw₁ hr
    have h₂ := hasDerivAt_mul_logDeriv hw₂ hr
    have hs₁ := (hw₁.hasDerivAt hr).pow 2
    have hs₂ := (hw₂.hasDerivAt hr).pow 2
    have h : HasDerivAt F _ r := (h₁.sub h₂).mul (hs₁.sub hs₂)
    refine h.congr_deriv ?_
    have n₁ : w₁ r ≠ 0 := (hw₁.pos hr).ne'
    have n₂ : w₂ r ≠ 0 := (hw₂.pos hr).ne'
    simp only [G, Nat.cast_ofNat, Pi.sub_apply]
    field_simp
    ring
  have hG : ∀ r, 0 < r → 0 ≤ G r := fun r hr ↦ by simp only [G]; positivity
  -- `F` is monotone on `(0, ∞)`.
  have hmono : MonotoneOn F (Ioi 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ioi 0)
      (fun r hr ↦ (hF r hr).continuousAt.continuousWithinAt) ?_ ?_
    · rw [interior_Ioi]
      exact fun r hr ↦ (hF r hr).differentiableAt.differentiableWithinAt
    · rw [interior_Ioi]
      intro r hr
      rw [(hF r hr).deriv]
      exact hG r hr
  -- Step 3: `F → 0` at `0⁺`.
  have hlim0 : Tendsto F (𝓝[>] 0) (𝓝 0) := by
    have hw₁0 : Tendsto w₁ (𝓝[>] 0) (𝓝 0) :=
      hw₁.tendsto_nhdsWithin_zero.mono_left (nhdsWithin_mono _ Ioi_subset_Ici_self)
    have hw₂0 : Tendsto w₂ (𝓝[>] 0) (𝓝 0) :=
      hw₂.tendsto_nhdsWithin_zero.mono_left (nhdsWithin_mono _ Ioi_subset_Ici_self)
    have h := ((tendsto_mul_logDeriv_zero hw₁).sub (tendsto_mul_logDeriv_zero hw₂)).mul
      ((hw₁0.pow 2).sub (hw₂0.pow 2))
    simpa using h
  -- Step 4: `F → 0` at `∞`.
  have hlimInf : Tendsto F atTop (𝓝 0) := by
    have h := ((tendsto_mul_logDeriv_atTop hw₁).sub (tendsto_mul_logDeriv_atTop hw₂)).mul
      ((hw₁.tendsto_atTop.pow 2).sub (hw₂.tendsto_atTop.pow 2))
    simpa using h
  -- Step 5: `F ≡ 0` on `(0, ∞)`.
  have hF0 : ∀ r, 0 < r → F r = 0 := by
    intro r hr
    apply le_antisymm
    · apply ge_of_tendsto hlimInf
      filter_upwards [eventually_ge_atTop r] with t ht
      exact hmono hr (hr.trans_le ht) ht
    · apply le_of_tendsto hlim0
      filter_upwards [Ioo_mem_nhdsGT hr] with t ht
      exact hmono ht.1 hr ht.2.le
  -- Step 6: `G ≡ 0`, hence `w₁ = w₂`.
  intro r hr
  rcases (mem_Ici.mp hr).eq_or_lt with h0 | hr0
  · rw [← h0, hw₁.apply_zero, hw₂.apply_zero]
  have hev : F =ᶠ[𝓝 r] fun _ ↦ 0 := by
    filter_upwards [Ioi_mem_nhds hr0] with t ht
    exact hF0 t ht
  have hG0 : G r = 0 := (hF r hr0).unique ((hasDerivAt_const r (0 : ℝ)).congr_of_eventuallyEq hev)
  have p₁ := hw₁.pos hr0
  have p₂ := hw₂.pos hr0
  have hA : 0 ≤ r * (deriv w₁ r / w₁ r - deriv w₂ r / w₂ r) ^ 2 * (w₁ r ^ 2 + w₂ r ^ 2) := by
    positivity
  have hB : r * (w₁ r ^ 2 - w₂ r ^ 2) ^ 2 = 0 := by
    have : 0 ≤ r * (w₁ r ^ 2 - w₂ r ^ 2) ^ 2 := by positivity
    simp only [G] at hG0
    linarith
  have hsq : w₁ r ^ 2 = w₂ r ^ 2 := by
    rcases mul_eq_zero.mp hB with h | h
    · exact absurd h hr0.ne'
    · exact sub_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp h)
  exact (sq_eq_sq₀ p₁.le p₂.le).mp hsq

end GLSolvability
