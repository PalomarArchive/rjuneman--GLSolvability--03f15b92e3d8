/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GLSolvability.Infra.ModeSystem.OriginGreen
public import GLSolvability.Infra.ModeSystem.Basic
public import GLSolvability.Infra.Profile.Origin
public import GLSolvability.Preliminaries.Analysis.InnerProductSpace.PiL2

/-!
# Gauge reduction of the mode systems near the origin

Node T2 of `BLUEPRINT.md` (Lemma 3.5 of the paper).
This module also serves node H1 for every mode number.

The gauge `φ = g ψ`, `g = α r / w`, turns the
mode-`k` system (type 1) near `0` into a perturbed Euler system with `w'/w` gone:
since `g'/g = 1/r − w'/w`, the first-order coefficient becomes `3/r`, and by (1.3)
`g''/g + (1/r + 2w'/w) g'/g = 1 − w²`, so with `ψ = p (1, 1) + q (1, −1)`
`p'' + (3/r)p' − (k² + 2k)p/r² = (2w² − 1)p − w² q`,
`q'' + (3/r)q' − (k² − 2k)q/r² = −w² p + (2w² − 1)q`.
The coupling is bounded (`|2w² − 1| ≤ 1`, `w² ≤ K r²`): it gains `r²` on the Euler scaling.

## Main results

* `isModeSolution_gauge`
* `exists_gauge_bounds`
* `gauge_pair_bounds`
-/

@[expose] public section

open Set Filter Topology Real MeasureTheory

namespace GLSolvability.OriginEuler

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

variable {w : ℝ → ℝ}

/-- The gauge `g = α r / w`. -/
noncomputable def gauge (α : ℝ) (w : ℝ → ℝ) (r : ℝ) : ℝ := α * r / w r

/-- The derivative of the gauge, `α (w − r w') / w²`. -/
noncomputable def gaugeDeriv (α : ℝ) (w : ℝ → ℝ) (r : ℝ) : ℝ :=
  α * (w r - r * deriv w r) / w r ^ 2

private theorem hasDerivAt_gauge (hw : IsVortexProfile w) (α : ℝ) {r : ℝ} (hr : 0 < r) :
    HasDerivAt (gauge α w) (gaugeDeriv α w r) r := by
  have hw0 := (hw.pos hr).ne'
  refine (((hasDerivAt_id r).const_mul α).div (hw.hasDerivAt hr) hw0).congr_deriv ?_
  simp only [gaugeDeriv, id]
  field_simp

private theorem hasDerivAt_gaugeDeriv (hw : IsVortexProfile w) (α : ℝ) {r : ℝ} (hr : 0 < r) :
    HasDerivAt (gaugeDeriv α w)
      (α * (-(r * deriv (deriv w) r) * w r - 2 * deriv w r * (w r - r * deriv w r)) / w r ^ 3)
      r := by
  have hw0 := (hw.pos hr).ne'
  have hN : HasDerivAt (fun s ↦ α * (w s - s * deriv w s)) (α * (-(r * deriv (deriv w) r))) r := by
    refine (((hw.hasDerivAt hr).sub ((hasDerivAt_id r).mul (hw.hasDerivAt_deriv hr))).const_mul
      α).congr_deriv ?_
    simp only [id]
    ring
  refine (hN.div ((hw.hasDerivAt hr).pow 2) (pow_ne_zero 2 hw0)).congr_deriv ?_
  simp only [Pi.pow_apply, Nat.cast_ofNat]
  field_simp
  ring

/-- **The gauge transformation** (T2, H1): a solution `(p, q)` of the perturbed Euler system with
`c₁ = k² + 2k`, `c₂ = k² − 2k`, `a₁₁ = a₂₂ = 2w² − 1`, `a₁₂ = a₂₁ = −w²` on `(0, δ)` gives the
solution `φ = g (p + q, p − q)` of the mode-`k` system of type 1 on `(0, δ)`. -/
theorem isModeSolution_gauge (hw : IsVortexProfile w) (α : ℝ) {k : ℕ} {δ : ℝ}
    {p p' q q' : ℝ → ℝ}
    (h : IsPerturbedEuler δ ((k : ℝ) ^ 2 + 2 * k) ((k : ℝ) ^ 2 - 2 * k)
      (fun s ↦ 2 * w s ^ 2 - 1) (fun s ↦ -w s ^ 2) (fun s ↦ -w s ^ 2) (fun s ↦ 2 * w s ^ 2 - 1)
      p p' q q') :
    IsModeSolution w k 1 (Ioo 0 δ) 0
      (fun r ↦ !₂[gauge α w r * (p r + q r), gauge α w r * (p r - q r)])
      (fun r ↦ !₂[gaugeDeriv α w r * (p r + q r) + gauge α w r * (p' r + q' r),
        gaugeDeriv α w r * (p r - q r) + gauge α w r * (p' r - q' r)]) := by
  intro r hr
  have hr0 : 0 < r := hr.1
  have hw0 := (hw.pos hr0).ne'
  obtain ⟨hp, hp', hq, hq'⟩ := h r hr
  have hg := hasDerivAt_gauge hw α hr0
  have hg' := hasDerivAt_gaugeDeriv hw α hr0
  refine ⟨hasDerivAt_euclidean_pair (hg.mul (hp.add hq)) (hg.mul (hp.sub hq)), ?_⟩
  refine (hasDerivAt_euclidean_pair ((hg'.mul (hp.add hq)).add (hg.mul (hp'.add hq')))
    ((hg'.mul (hp.sub hq)).add (hg.mul (hp'.sub hq')))).congr_deriv ?_
  rw [hw.deriv_deriv_eq hr0]
  ext i
  fin_cases i
  · simp [modeCoupling_apply, gauge, gaugeDeriv]
    field_simp
    ring
  · simp [modeCoupling_apply, gauge, gaugeDeriv]
    field_simp
    ring

/-- **Gauge bounds** (T2, H1): `g = 1 + O(r²)`, `g' = O(r)`, `|g| ≤ 2` and `w² ≤ K r²` near `0`,
with `α = lim w/r` (V8). -/
theorem exists_gauge_bounds (hw : IsVortexProfile w) :
    ∃ α > 0, ∃ ρ ∈ Ioc (0 : ℝ) 1, ∃ K : ℝ, 0 ≤ K ∧ ∀ r ∈ Ioo 0 ρ,
      |gauge α w r - 1| ≤ K * r ^ 2 ∧ |gaugeDeriv α w r| ≤ K * r ∧ |gauge α w r| ≤ 2 ∧
      w r ^ 2 ≤ K * r ^ 2 := by
  obtain ⟨α, hα, -, ρ₀, hρ₀, C, hb⟩ := hw.exists_origin_bounds
  have hC : 0 ≤ C := by
    have hh := (abs_nonneg _).trans (hb (ρ₀ / 2) ⟨by linarith, by linarith⟩).1
    exact nonneg_of_mul_nonneg_left hh (pow_pos (half_pos hρ₀) 3)
  set ρ := min ρ₀ (min 1 (Real.sqrt (α / (2 * (C + 1))))) with hρ
  have hρ0 : 0 < ρ := lt_min hρ₀ (lt_min one_pos (Real.sqrt_pos.mpr (by positivity)))
  have hρ1 : ρ ≤ 1 := (min_le_right _ _).trans (min_le_left _ _)
  set K := max (2 * C / α) (max (2 * (1 / 4 + C)) ((α + C) ^ 2)) with hK
  have hK1 : 2 * C / α ≤ K := le_max_left _ _
  have hK2 : 2 * (1 / 4 + C) ≤ K := (le_max_left _ _).trans (le_max_right _ _)
  have hK3 : (α + C) ^ 2 ≤ K := (le_max_right _ _).trans (le_max_right _ _)
  have hK0 : 0 ≤ K := (by positivity : (0 : ℝ) ≤ (α + C) ^ 2).trans hK3
  refine ⟨α, hα, ρ, ⟨hρ0, hρ1⟩, K, hK0, fun r hr ↦ ?_⟩
  have hr0 := hr.1
  have hr1 : r ≤ 1 := hr.2.le.trans hρ1
  have hrs : r ^ 2 ≤ α / (2 * (C + 1)) :=
    ((Real.lt_sqrt hr0.le).mp (hr.2.trans_le ((min_le_right _ _).trans (min_le_right _ _)))).le
  obtain ⟨h0, -, -, -, -, h5⟩ := hb r ⟨hr0, hr.2.trans_le (min_le_left _ _)⟩
  have hwpos := hw.pos hr0
  have hCr : C * r ^ 2 ≤ α / 2 := by
    have : C * r ^ 2 ≤ (C + 1) * r ^ 2 := by nlinarith [sq_nonneg r]
    have h2 : (C + 1) * r ^ 2 ≤ (C + 1) * (α / (2 * (C + 1))) :=
      mul_le_mul_of_nonneg_left hrs (by positivity)
    have h3 : (C + 1) * (α / (2 * (C + 1))) = α / 2 := by field_simp
    linarith
  have hw0 := abs_le.mp h0
  have hwlow : α * r / 2 ≤ w r := by nlinarith
  have hr3 : r ^ 3 ≤ r := by nlinarith [pow_le_pow_left₀ hr0.le hr1 2]
  have hwup : w r ≤ (α + C) * r := by nlinarith [mul_le_mul_of_nonneg_left hr3 hC]
  -- `|g − 1| ≤ (2C/α) r²`
  have hg1 : |gauge α w r - 1| ≤ 2 * C / α * r ^ 2 := by
    have e : gauge α w r - 1 = (α * r - w r) / w r := by
      simp only [gauge]; field_simp
    rw [e, abs_div, abs_of_pos hwpos, div_le_iff₀ hwpos, abs_sub_comm]
    calc |w r - α * r| ≤ C * r ^ 3 := h0
      _ = 2 * C / α * r ^ 2 * (α * r / 2) := by field_simp
      _ ≤ 2 * C / α * r ^ 2 * w r := by gcongr
  have hg1' : 2 * C / α * r ^ 2 ≤ 1 := by
    rw [div_mul_eq_mul_div, div_le_one hα]; linarith
  have hg2 : |gauge α w r| ≤ 2 := by
    have := abs_le.mp hg1
    rw [abs_le]; constructor <;> linarith
  -- `g' = g (1/r − w'/w)`
  have hg' : |gaugeDeriv α w r| ≤ 2 * (1 / 4 + C) * r := by
    have e : gaugeDeriv α w r = gauge α w r * -(deriv w r / w r - (1 / r - r / 4) - r / 4) := by
      simp only [gaugeDeriv, gauge]; field_simp; ring
    rw [e, abs_mul, abs_neg]
    have h6 : |deriv w r / w r - (1 / r - r / 4) - r / 4| ≤ (1 / 4 + C) * r := by
      calc _ ≤ |deriv w r / w r - (1 / r - r / 4)| + |r / 4| := abs_sub _ _
        _ ≤ C * r ^ 3 + r / 4 := by
            rw [abs_of_pos (by positivity : 0 < r / 4)]; linarith
        _ ≤ C * r + r / 4 := by
            have : r ^ 3 ≤ r := by nlinarith [pow_le_pow_left₀ hr0.le hr1 2]
            nlinarith
        _ = (1 / 4 + C) * r := by ring
    calc |gauge α w r| * _ ≤ 2 * ((1 / 4 + C) * r) :=
          mul_le_mul hg2 h6 (abs_nonneg _) (by norm_num)
      _ = 2 * (1 / 4 + C) * r := by ring
  refine ⟨hg1.trans (by gcongr), hg'.trans (by gcongr), hg2, ?_⟩
  calc w r ^ 2 ≤ ((α + C) * r) ^ 2 := pow_le_pow_left₀ hwpos.le hwup 2
    _ = (α + C) ^ 2 * r ^ 2 := by ring
    _ ≤ K * r ^ 2 := by gcongr

/-- **From the `(p, q)` bounds to the bounds of `φ = g (p + q, p − q)`** against the leading term
`(Y₁ + Y₂, Y₁ − Y₂)` (T2, H1). -/
theorem gauge_pair_bounds {g g' p p' q q' Y₁ Y₁' Y₂ Y₂' e e' K r : ℝ} (hK : 0 ≤ K) (hr : 0 ≤ r)
    (hg : |g - 1| ≤ K * r ^ 2) (hg' : |g'| ≤ K * r) (hg2 : |g| ≤ 2)
    (hp : |p - Y₁| ≤ e) (hq : |q - Y₂| ≤ e) (hp' : |p' - Y₁'| ≤ e') (hq' : |q' - Y₂'| ≤ e') :
    ‖(!₂[g * (p + q), g * (p - q)] : ℝ²) - !₂[Y₁ + Y₂, Y₁ - Y₂]‖ ≤
        2 * K * r ^ 2 * (|Y₁| + |Y₂|) + 8 * e ∧
      ‖(!₂[g' * (p + q) + g * (p' + q'), g' * (p - q) + g * (p' - q')] : ℝ²) -
          !₂[Y₁' + Y₂', Y₁' - Y₂']‖ ≤
        2 * K * r * (|Y₁| + |Y₂|) + 4 * K * r * e + 2 * K * r ^ 2 * (|Y₁'| + |Y₂'|) + 8 * e' := by
  have he : 0 ≤ e := (abs_nonneg _).trans hp
  have he' : 0 ≤ e' := (abs_nonneg _).trans hp'
  have hY : |Y₁ + Y₂| ≤ |Y₁| + |Y₂| := abs_add_le _ _
  have hY' : |Y₁ - Y₂| ≤ |Y₁| + |Y₂| := abs_sub _ _
  have hZ : |Y₁' + Y₂'| ≤ |Y₁'| + |Y₂'| := abs_add_le _ _
  have hZ' : |Y₁' - Y₂'| ≤ |Y₁'| + |Y₂'| := abs_sub _ _
  have hs : |(p - Y₁) + (q - Y₂)| ≤ 2 * e := (abs_add_le _ _).trans (by linarith)
  have hd : |(p - Y₁) - (q - Y₂)| ≤ 2 * e := (abs_sub _ _).trans (by linarith)
  have hs' : |(p' - Y₁') + (q' - Y₂')| ≤ 2 * e' := (abs_add_le _ _).trans (by linarith)
  have hd' : |(p' - Y₁') - (q' - Y₂')| ≤ 2 * e' := (abs_sub _ _).trans (by linarith)
  have m1 : ∀ {x y X Y : ℝ}, |x| ≤ X → |y| ≤ Y → 0 ≤ X → |x * y| ≤ X * Y := fun hx hy hX ↦ by
    rw [abs_mul]; exact mul_le_mul hx hy (abs_nonneg _) hX
  have hKr2 : 0 ≤ K * r ^ 2 := by positivity
  have hKr : 0 ≤ K * r := by positivity
  constructor
  · refine (EuclideanSpace.norm_le_abs_add_abs _).trans ?_
    simp only [PiLp.sub_apply]
    simp
    have c0 : g * (p + q) - (Y₁ + Y₂) = (g - 1) * (Y₁ + Y₂) + g * ((p - Y₁) + (q - Y₂)) := by ring
    have c1 : g * (p - q) - (Y₁ - Y₂) = (g - 1) * (Y₁ - Y₂) + g * ((p - Y₁) - (q - Y₂)) := by ring
    rw [c0, c1]
    have := m1 hg hY hKr2
    have := m1 hg hY' hKr2
    have := m1 hg2 hs (by norm_num)
    have := m1 hg2 hd (by norm_num)
    have := abs_add_le ((g - 1) * (Y₁ + Y₂)) (g * ((p - Y₁) + (q - Y₂)))
    have := abs_add_le ((g - 1) * (Y₁ - Y₂)) (g * ((p - Y₁) - (q - Y₂)))
    linarith
  · refine (EuclideanSpace.norm_le_abs_add_abs _).trans ?_
    simp only [PiLp.sub_apply]
    simp
    have c0 : g' * (p + q) + g * (p' + q') - (Y₁' + Y₂') = g' * (Y₁ + Y₂) +
        g' * ((p - Y₁) + (q - Y₂)) + (g - 1) * (Y₁' + Y₂') + g * ((p' - Y₁') + (q' - Y₂')) := by
      ring
    have c1 : g' * (p - q) + g * (p' - q') - (Y₁' - Y₂') = g' * (Y₁ - Y₂) +
        g' * ((p - Y₁) - (q - Y₂)) + (g - 1) * (Y₁' - Y₂') + g * ((p' - Y₁') - (q' - Y₂')) := by
      ring
    rw [c0, c1]
    have := m1 hg' hY hKr
    have := m1 hg' hY' hKr
    have := m1 hg' hs hKr
    have := m1 hg' hd hKr
    have := m1 hg hZ hKr2
    have := m1 hg hZ' hKr2
    have := m1 hg2 hs' (by norm_num)
    have := m1 hg2 hd' (by norm_num)
    have := abs_add_le (g' * (Y₁ + Y₂) + g' * ((p - Y₁) + (q - Y₂)) + (g - 1) * (Y₁' + Y₂'))
      (g * ((p' - Y₁') + (q' - Y₂')))
    have := abs_add_le (g' * (Y₁ + Y₂) + g' * ((p - Y₁) + (q - Y₂))) ((g - 1) * (Y₁' + Y₂'))
    have := abs_add_le (g' * (Y₁ + Y₂)) (g' * ((p - Y₁) + (q - Y₂)))
    have := abs_add_le (g' * (Y₁ - Y₂) + g' * ((p - Y₁) - (q - Y₂)) + (g - 1) * (Y₁' - Y₂'))
      (g * ((p' - Y₁') - (q' - Y₂')))
    have := abs_add_le (g' * (Y₁ - Y₂) + g' * ((p - Y₁) - (q - Y₂))) ((g - 1) * (Y₁' - Y₂'))
    have := abs_add_le (g' * (Y₁ - Y₂)) (g' * ((p - Y₁) - (q - Y₂)))
    nlinarith

/-! ### Continuity of the coefficients -/

/-- The coefficient `2w² − 1` of the gauged system is continuous on `(0, δ)`. -/
theorem continuousOn_coeff_a {δ : ℝ} (hw : IsVortexProfile w) :
    ContinuousOn (fun s ↦ 2 * w s ^ 2 - 1) (Ioo 0 δ) := by
  have : ContinuousOn w (Ioo 0 δ) := fun r hr ↦
    (hw.hasDerivAt hr.1).continuousAt.continuousWithinAt
  fun_prop

/-- The coefficient `−w²` of the gauged system is continuous on `(0, δ)`. -/
theorem continuousOn_coeff_b {δ : ℝ} (hw : IsVortexProfile w) :
    ContinuousOn (fun s ↦ -w s ^ 2) (Ioo 0 δ) := by
  have : ContinuousOn w (Ioo 0 δ) := fun r hr ↦
    (hw.hasDerivAt hr.1).continuousAt.continuousWithinAt
  fun_prop

end GLSolvability.OriginEuler
