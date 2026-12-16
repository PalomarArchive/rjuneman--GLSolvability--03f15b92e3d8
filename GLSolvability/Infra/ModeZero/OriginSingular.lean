/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GLSolvability.Infra.ModeZero.Origin

/-!
# The imaginary part of mode zero: the singular solution and the span

Node Z2 of `BLUEPRINT.md` (Section 2 of the paper), second part. Near `0` (where `p ≍ r³` and
`w² ≍ r²`, V8) the solutions of (2.6) are spanned by the regular one, `1 + O(r²)`
(`Infra/ModeZero/Origin.lean`), and a singular one, `r⁻² + O(|log r|)`, obtained by reduction of
order `z₁ ∫_r^δ (p z₁²)⁻¹` from the regular one. Every solution is a combination of a solution
tending to `1` and one with `r² z → 1`, and bounded solutions are multiples of the regular one.

## Main results

* `GLSolvability.IsVortexProfile.exists_modeZero_singular`
* `GLSolvability.IsVortexProfile.exists_eqOn_add_smul`
* `GLSolvability.IsVortexProfile.exists_eqOn_smul_of_bounded`
-/

@[expose] public section

open Set Filter Topology MeasureTheory intervalIntegral

namespace GLSolvability

variable {w : ℝ → ℝ}

/-- `|X⁻¹ − Y⁻¹| ≤ M/(m² s)` when `X, Y ≥ m s³` and `|X − Y| ≤ M s⁵`. -/
private theorem abs_inv_sub_inv_le {X Y s M m : ℝ} (hs : 0 < s) (hm : 0 < m)
    (hX : m * s ^ 3 ≤ X) (hY : m * s ^ 3 ≤ Y) (hXY : |X - Y| ≤ M * s ^ 5) :
    |X⁻¹ - Y⁻¹| ≤ M / m ^ 2 * s⁻¹ := by
  have hX0 : 0 < X := lt_of_lt_of_le (by positivity) hX
  have hY0 : 0 < Y := lt_of_lt_of_le (by positivity) hY
  have hM : 0 ≤ M := nonneg_of_mul_nonneg_left ((abs_nonneg _).trans hXY) (by positivity)
  rw [inv_sub_inv hX0.ne' hY0.ne', abs_div, abs_of_pos (mul_pos hX0 hY0), abs_sub_comm,
    div_le_iff₀ (mul_pos hX0 hY0)]
  have hXY' : m ^ 2 * s ^ 6 ≤ X * Y := by
    calc m ^ 2 * s ^ 6 = (m * s ^ 3) * (m * s ^ 3) := by ring
      _ ≤ X * Y := mul_le_mul hX hY (by positivity) hX0.le
  calc |X - Y| ≤ M * s ^ 5 := hXY
    _ = M / m ^ 2 * s⁻¹ * (m ^ 2 * s ^ 6) := by field_simp
    _ ≤ M / m ^ 2 * s⁻¹ * (X * Y) := by gcongr

/-- `r |log r| ≤ 1` on `(0, 1]`, and `|log r| = -log r` there. -/
private theorem log_facts {r : ℝ} (hr : 0 < r) (hr1 : r ≤ 1) :
    |Real.log r| = -Real.log r ∧ r * |Real.log r| ≤ 1 := by
  have hl : Real.log r ≤ 0 := Real.log_nonpos hr.le hr1
  have habs : |Real.log r| = -Real.log r := abs_of_nonpos hl
  refine ⟨habs, ?_⟩
  have h := Real.log_le_sub_one_of_pos (inv_pos.mpr hr)
  rw [Real.log_inv] at h
  rw [habs]
  have : r * r⁻¹ = 1 := mul_inv_cancel₀ hr.ne'
  nlinarith

/-- Comparison of `p z₁²` and `p z₁` with `α² s³` near `0`. -/
private theorem cmp_aux {W Z α c B C₈ s : ℝ} (hs0 : 0 < s) (hα : 0 < α) (hc : 0 < c)
    (hC₈ : 0 ≤ C₈) (hB : 0 ≤ B) (e8 : |W - α * s| ≤ C₈ * s ^ 3) (hcs : c * s ≤ W)
    (hBs : W ≤ B * s) (hz1 : |Z - 1| ≤ 4 * s ^ 2) (hz34 : 3 / 4 ≤ Z) (hz2 : Z ≤ 2) :
    |(W ^ 2 * s * Z ^ 2)⁻¹ - (α ^ 2 * s ^ 3)⁻¹| ≤
        (2 * C₈ + 4 * α) * (2 * B + α) / min (c ^ 2 / 2) (α ^ 2) ^ 2 * s⁻¹ ∧
      |(W ^ 2 * s * Z)⁻¹ - (α ^ 2 * s ^ 3)⁻¹| ≤
        (2 * C₈ * (B + α) + 4 * α ^ 2) / min (c ^ 2 / 2) (α ^ 2) ^ 2 * s⁻¹ := by
  set m := min (c ^ 2 / 2) (α ^ 2) with hm
  have hm0 : 0 < m := lt_min (by positivity) (by positivity)
  have hW : 0 < W := lt_of_lt_of_le (by positivity) hcs
  have hY : m * s ^ 3 ≤ α ^ 2 * s ^ 3 := by gcongr; exact min_le_right _ _
  have hcs2 : (c * s) ^ 2 ≤ W ^ 2 := pow_le_pow_left₀ (by positivity) hcs 2
  have hmc : m ≤ c ^ 2 / 2 := min_le_left _ _
  have hZ0 : 0 < Z := by linarith
  have hzh : (1 : ℝ) / 2 ≤ Z := by linarith
  have hzz : (1 : ℝ) / 2 ≤ Z ^ 2 := by nlinarith
  have hzz' : |Z| ≤ 2 := abs_le.mpr ⟨by linarith, hz2⟩
  have ea : |W * Z - α * s| ≤ (2 * C₈ + 4 * α) * s ^ 3 := by
    have : W * Z - α * s = (W - α * s) * Z + α * s * (Z - 1) := by ring
    rw [this]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_pos (by positivity : 0 < α * s)]
    have h1 : |W - α * s| * |Z| ≤ C₈ * s ^ 3 * 2 :=
      mul_le_mul e8 hzz' (abs_nonneg _) (by positivity)
    have h2 : α * s * |Z - 1| ≤ α * s * (4 * s ^ 2) := by gcongr
    calc |W - α * s| * |Z| + α * s * |Z - 1| ≤ C₈ * s ^ 3 * 2 + α * s * (4 * s ^ 2) :=
          add_le_add h1 h2
      _ = (2 * C₈ + 4 * α) * s ^ 3 := by ring
  have eb : |W * Z + α * s| ≤ (2 * B + α) * s := by
    have h1 : W * Z ≤ B * s * 2 := mul_le_mul hBs hz2 hZ0.le (by positivity)
    rw [abs_of_pos (by positivity)]
    linarith
  have ec : |W - α * s| * |W + α * s| ≤ C₈ * s ^ 3 * ((B + α) * s) := by
    refine mul_le_mul e8 ?_ (abs_nonneg _) (by positivity)
    rw [abs_of_pos (by positivity)]
    linarith
  constructor
  · refine abs_inv_sub_inv_le hs0 hm0 ?_ hY ?_
    · calc m * s ^ 3 ≤ c ^ 2 / 2 * s ^ 3 := by gcongr
        _ = (c * s) ^ 2 * s * (1 / 2) := by ring
        _ ≤ W ^ 2 * s * Z ^ 2 := by gcongr
    · have : W ^ 2 * s * Z ^ 2 - α ^ 2 * s ^ 3 =
          s * ((W * Z - α * s) * (W * Z + α * s)) := by ring
      rw [this, abs_mul, abs_mul, abs_of_pos hs0]
      calc s * (|W * Z - α * s| * |W * Z + α * s|)
          ≤ s * ((2 * C₈ + 4 * α) * s ^ 3 * ((2 * B + α) * s)) := by gcongr
        _ = (2 * C₈ + 4 * α) * (2 * B + α) * s ^ 5 := by ring
  · refine abs_inv_sub_inv_le hs0 hm0 ?_ hY ?_
    · calc m * s ^ 3 ≤ c ^ 2 / 2 * s ^ 3 := by gcongr
        _ = (c * s) ^ 2 * s * (1 / 2) := by ring
        _ ≤ W ^ 2 * s * Z := by gcongr
    · have : W ^ 2 * s * Z - α ^ 2 * s ^ 3 =
          s * ((W - α * s) * (W + α * s) * Z + α ^ 2 * s ^ 2 * (Z - 1)) := by ring
      rw [this, abs_mul, abs_of_pos hs0]
      have h1 : |(W - α * s) * (W + α * s) * Z| ≤ C₈ * s ^ 3 * ((B + α) * s) * 2 := by
        rw [abs_mul, abs_mul]
        exact mul_le_mul ec hzz' (abs_nonneg _) (by positivity)
      have h2 : |α ^ 2 * s ^ 2 * (Z - 1)| ≤ α ^ 2 * s ^ 2 * (4 * s ^ 2) := by
        rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ α ^ 2 * s ^ 2)]
        gcongr
      calc s * |(W - α * s) * (W + α * s) * Z + α ^ 2 * s ^ 2 * (Z - 1)|
          ≤ s * (C₈ * s ^ 3 * ((B + α) * s) * 2 + α ^ 2 * s ^ 2 * (4 * s ^ 2)) := by
            gcongr
            exact (abs_add_le _ _).trans (add_le_add h1 h2)
        _ = (2 * C₈ * (B + α) + 4 * α ^ 2) * s ^ 5 := by ring

/-- The final estimates for the singular solution, in abstract form. -/
private theorem res_aux {α δ K₁ K₂ r Z Z' Gv P L : ℝ} (hα : 0 < α) (hδ : 0 < δ) (hr : 0 < r)
    (hrδ : r ≤ δ) (hδ1 : δ ≤ 1) (hK₁ : 0 ≤ K₁) (hK₂ : 0 ≤ K₂) (hz1 : |Z - 1| ≤ 4 * r ^ 2)
    (hz1' : |Z'| ≤ 4 * r) (hE : |Gv - (2 * α ^ 2)⁻¹ * ((r ^ 2)⁻¹ - (δ ^ 2)⁻¹)| ≤ K₁ * L)
    (hL0 : 0 ≤ L) (hrl : r * L ≤ 1) (hP : |P⁻¹ - (α ^ 2 * r ^ 3)⁻¹| ≤ K₂ * r⁻¹) :
    |2 * α ^ 2 * (Z * Gv) - (r ^ 2)⁻¹| ≤
        (4 + (δ ^ 2)⁻¹ + 10 * α ^ 2 * K₁ + 2 * α ^ 2 * K₂) * (1 + L) ∧
      |2 * α ^ 2 * (Z' * Gv - P⁻¹) + 2 * (r ^ 3)⁻¹| ≤
        (4 + (δ ^ 2)⁻¹ + 10 * α ^ 2 * K₁ + 2 * α ^ 2 * K₂) / r := by
  set X := (2 * α ^ 2)⁻¹ * ((r ^ 2)⁻¹ - (δ ^ 2)⁻¹) with hX
  set C := 4 + (δ ^ 2)⁻¹ + 10 * α ^ 2 * K₁ + 2 * α ^ 2 * K₂ with hC
  have hα2 : 0 < 2 * α ^ 2 := by positivity
  have hδi : 0 ≤ (δ ^ 2)⁻¹ := by positivity
  have hri : 0 < (r ^ 2)⁻¹ := by positivity
  have hrδ2 : (δ ^ 2)⁻¹ ≤ (r ^ 2)⁻¹ :=
    inv_anti₀ (by positivity) (pow_le_pow_left₀ hr.le hrδ 2)
  have hrr : r ^ 2 ≤ 1 := by nlinarith
  have hαK₁ : 0 ≤ α ^ 2 * K₁ := by positivity
  have hαK₂ : 0 ≤ α ^ 2 * K₂ := by positivity
  have hXabs : |X| ≤ (2 * α ^ 2)⁻¹ * (r ^ 2)⁻¹ := by
    rw [hX, abs_mul, abs_of_pos (inv_pos.mpr hα2)]
    gcongr
    rw [abs_le]
    constructor <;> linarith
  have hGabs : |Gv| ≤ (2 * α ^ 2)⁻¹ * (r ^ 2)⁻¹ + K₁ * L := by
    have := abs_sub_abs_le_abs_sub Gv X
    linarith
  have hGabs0 : 0 ≤ (2 * α ^ 2)⁻¹ * (r ^ 2)⁻¹ + K₁ * L := (abs_nonneg _).trans hGabs
  constructor
  · have h2X : 2 * α ^ 2 * X = (r ^ 2)⁻¹ - (δ ^ 2)⁻¹ := by
      rw [hX, ← mul_assoc, mul_inv_cancel₀ hα2.ne', one_mul]
    have e : 2 * α ^ 2 * (Z * Gv) - (r ^ 2)⁻¹ =
        2 * α ^ 2 * ((Z - 1) * Gv) + 2 * α ^ 2 * (Gv - X) - (δ ^ 2)⁻¹ := by
      linear_combination h2X
    rw [e]
    have t1 : |2 * α ^ 2 * ((Z - 1) * Gv)| ≤
        2 * α ^ 2 * (4 * r ^ 2 * ((2 * α ^ 2)⁻¹ * (r ^ 2)⁻¹ + K₁ * L)) := by
      rw [abs_mul (2 * α ^ 2), abs_of_pos hα2, abs_mul]
      gcongr
    have t1' : 2 * α ^ 2 * (4 * r ^ 2 * ((2 * α ^ 2)⁻¹ * (r ^ 2)⁻¹ + K₁ * L)) =
        4 + 8 * (α ^ 2 * K₁) * (r ^ 2 * L) := by
      field_simp
      ring
    have t2 : |2 * α ^ 2 * (Gv - X)| ≤ 2 * α ^ 2 * (K₁ * L) := by
      rw [abs_mul, abs_of_pos hα2]
      gcongr
    have t3 : r ^ 2 * L ≤ L := by nlinarith
    have h8 : 8 * (α ^ 2 * K₁) * (r ^ 2 * L) ≤ 8 * (α ^ 2 * K₁) * L := by gcongr
    have habs : |2 * α ^ 2 * ((Z - 1) * Gv) + 2 * α ^ 2 * (Gv - X) - (δ ^ 2)⁻¹| ≤
        4 + 8 * (α ^ 2 * K₁) * (r ^ 2 * L) + 2 * α ^ 2 * (K₁ * L) + (δ ^ 2)⁻¹ := by
      refine (abs_sub _ _).trans ?_
      rw [abs_of_nonneg hδi]
      have := (abs_add_le _ _).trans (add_le_add t1 t2)
      rw [t1'] at this
      linarith
    refine habs.trans ?_
    have hCL : 0 ≤ (4 + (δ ^ 2)⁻¹ + 2 * α ^ 2 * K₂) * L := by positivity
    have : 2 * α ^ 2 * (K₁ * L) = 2 * (α ^ 2 * K₁) * L := by ring
    rw [hC]
    nlinarith
  · have h2 : 2 * α ^ 2 * (α ^ 2 * r ^ 3)⁻¹ = 2 * (r ^ 3)⁻¹ := by
      field_simp
    have e : 2 * α ^ 2 * (Z' * Gv - P⁻¹) + 2 * (r ^ 3)⁻¹ =
        2 * α ^ 2 * (Z' * Gv) - 2 * α ^ 2 * (P⁻¹ - (α ^ 2 * r ^ 3)⁻¹) := by
      linear_combination -h2
    rw [e]
    have t1 : |2 * α ^ 2 * (Z' * Gv)| ≤
        2 * α ^ 2 * (4 * r * ((2 * α ^ 2)⁻¹ * (r ^ 2)⁻¹ + K₁ * L)) := by
      rw [abs_mul (2 * α ^ 2), abs_of_pos hα2, abs_mul]
      gcongr
    have t1' : 2 * α ^ 2 * (4 * r * ((2 * α ^ 2)⁻¹ * (r ^ 2)⁻¹ + K₁ * L)) =
        4 * r⁻¹ + 8 * (α ^ 2 * K₁) * (r * L) := by
      field_simp
      ring
    have t2 : |2 * α ^ 2 * (P⁻¹ - (α ^ 2 * r ^ 3)⁻¹)| ≤ 2 * α ^ 2 * (K₂ * r⁻¹) := by
      rw [abs_mul, abs_of_pos hα2]
      gcongr
    have hr1 : 1 ≤ r⁻¹ := by
      rw [le_inv_comm₀ one_pos hr]
      linarith
    have h8 : 8 * (α ^ 2 * K₁) * (r * L) ≤ 8 * (α ^ 2 * K₁) * r⁻¹ := by
      have : 0 ≤ 8 * (α ^ 2 * K₁) := by positivity
      calc 8 * (α ^ 2 * K₁) * (r * L) ≤ 8 * (α ^ 2 * K₁) * 1 := by gcongr
        _ ≤ 8 * (α ^ 2 * K₁) * r⁻¹ := by gcongr
    have habs := (abs_sub _ _).trans (add_le_add t1 t2)
    rw [t1'] at habs
    refine habs.trans ?_
    rw [div_eq_mul_inv, hC]
    have : 0 ≤ (δ ^ 2)⁻¹ * r⁻¹ := by positivity
    have : 2 * α ^ 2 * (K₂ * r⁻¹) = 2 * (α ^ 2 * K₂) * r⁻¹ := by ring
    nlinarith

/-- The regular and singular solutions, with the Wronskian nonzero at `δ`. -/
private theorem exists_basis_aux (hw : IsVortexProfile w) :
    ∃ z₁ z₁' z₂ z₂' : ℝ → ℝ, IsModeZeroSolution w (Ioi 0) z₁ z₁' ∧
      IsModeZeroSolution w (Ioi 0) z₂ z₂' ∧ ∃ δ > 0, ∃ C : ℝ,
      (∀ r ∈ Ioc 0 δ, |z₁ r - 1| ≤ C * r ^ 2 ∧ |z₁' r| ≤ C * r ∧
        |z₂ r - (r ^ 2)⁻¹| ≤ C * (1 + |Real.log r|) ∧ |z₂' r + 2 * (r ^ 3)⁻¹| ≤ C / r) ∧
      z₁ δ * z₂' δ - z₁' δ * z₂ δ ≠ 0 := by
  obtain ⟨z₁, z₁', hz₁, hb₁⟩ := hw.exists_modeZero_regular_quarter
  obtain ⟨α, hα, -, ρ, hρ, C₈, h8⟩ := hw.exists_origin_bounds
  obtain ⟨c, B, hc, hcB⟩ := hw.exists_bound_min
  set δ : ℝ := min (1 / 8) (ρ / 2) with hδ
  have hδ0 : 0 < δ := lt_min (by norm_num) (half_pos hρ)
  have hδ8 : δ ≤ 1 / 8 := min_le_left _ _
  have hδρ : δ < ρ := (min_le_right _ _).trans_lt (half_lt_self hρ)
  have hC₈ : 0 ≤ C₈ := by
    have h := (abs_nonneg _).trans (h8 δ ⟨hδ0, hδρ⟩).1
    exact nonneg_of_mul_nonneg_left h (by positivity)
  have hB : 0 ≤ B := by
    have h := (hcB δ hδ0).2
    have := hw.pos hδ0
    rw [min_eq_left (by linarith)] at h
    by_contra hB
    nlinarith
  -- pointwise facts on `(0, δ]`
  have hpt : ∀ s ∈ Ioc 0 δ, |w s - α * s| ≤ C₈ * s ^ 3 ∧ c * s ≤ w s ∧ w s ≤ B * s ∧
      |z₁ s - 1| ≤ 4 * s ^ 2 ∧ |z₁' s| ≤ 4 * s ∧ 3 / 4 ≤ z₁ s ∧ z₁ s ≤ 2 := by
    intro s hs
    have hs1 : s ≤ 1 := by linarith [hs.2]
    have hb := hb₁ s ⟨hs.1, by linarith [hs.2]⟩
    have hm := hcB s hs.1
    rw [min_eq_left hs1] at hm
    have hs2 : 4 * s ^ 2 ≤ 1 / 4 := by nlinarith [hs.1, hs.2]
    have habs := abs_le.mp hb.1
    exact ⟨(h8 s ⟨hs.1, hs.2.trans_lt hδρ⟩).1, hm.1, hm.2, hb.1, hb.2, by linarith,
      by linarith⟩
  have hcz : ContinuousOn z₁ (Ioi 0) := fun s hs ↦ (hz₁ s hs).1.continuousAt.continuousWithinAt
  have hcw : ContinuousOn w (Ioi 0) := fun x hx ↦ (hw.continuousAt hx).continuousWithinAt
  have hz₁ne : ∀ s ∈ Ioc 0 δ, z₁ s ≠ 0 := fun s hs ↦ by linarith [(hpt s hs).2.2.2.2.2.1]
  -- the integrand `g = (p z₁²)⁻¹`
  set g : ℝ → ℝ := fun s ↦ (w s ^ 2 * s * z₁ s ^ 2)⁻¹ with hg
  have hgc : ContinuousOn g (Ioc 0 δ) := by
    have h : ContinuousOn (fun s ↦ w s ^ 2 * s * z₁ s ^ 2) (Ioc 0 δ) :=
      (((hcw.pow 2).mul continuousOn_id).mul (hcz.pow 2)).mono Ioc_subset_Ioi_self
    refine h.inv₀ fun s hs ↦ ?_
    have := hw.pos hs.1
    have := hz₁ne s hs
    have := hs.1
    positivity
  have hgi : ∀ r ∈ Ioc 0 δ, IntervalIntegrable g volume r δ := fun r hr ↦
    (hgc.mono fun s hs ↦ by
      rw [uIcc_of_le hr.2] at hs
      exact ⟨hr.1.trans_le hs.1, hs.2⟩).intervalIntegrable
  set G : ℝ → ℝ := fun r ↦ ∫ s in r..δ, g s with hG
  have hGd : ∀ r ∈ Ioo 0 δ, HasDerivAt G (-g r) r := by
    intro r hr
    have hgcr : ContinuousOn g (Ioo 0 δ) := hgc.mono Ioo_subset_Ioc_self
    exact integral_hasDerivAt_left (hgi r ⟨hr.1, hr.2.le⟩)
      (hgcr.stronglyMeasurableAtFilter isOpen_Ioo r hr) (hgcr.continuousAt (Ioo_mem_nhds hr.1 hr.2))
  -- reduction of order on `(0, δ)`
  have hy : IsModeZeroSolution w (Ioo 0 δ) (fun r ↦ 2 * α ^ 2 * (z₁ r * G r))
      (fun r ↦ 2 * α ^ 2 * (z₁' r * G r - (w r ^ 2 * r * z₁ r)⁻¹)) := by
    intro r hr
    have hr0 : r ≠ 0 := hr.1.ne'
    have hwr : w r ≠ 0 := (hw.pos hr.1).ne'
    have hzr : z₁ r ≠ 0 := hz₁ne r ⟨hr.1, hr.2.le⟩
    obtain ⟨h1, h2⟩ := hz₁ r hr.1
    have hP : HasDerivAt (fun s ↦ w s ^ 2 * s * z₁ s)
        ((2 * w r * deriv w r * r + w r ^ 2) * z₁ r + w r ^ 2 * r * z₁' r) r := by
      refine ((((hw.hasDerivAt hr.1).pow 2).mul (hasDerivAt_id r)).mul h1).congr_deriv ?_
      simp only [Pi.mul_apply, Pi.pow_apply, id]
      ring
    have hPne : w r ^ 2 * r * z₁ r ≠ 0 := by positivity
    refine ⟨((h1.mul (hGd r hr)).const_mul (2 * α ^ 2)).congr_deriv ?_,
      (((h2.mul (hGd r hr)).sub (hP.inv hPne)).const_mul (2 * α ^ 2)).congr_deriv ?_⟩
    · simp only [hg]
      field_simp
      ring
    · simp only [hg]
      field_simp
      ring
  obtain ⟨z₂, z₂', hz₂, he1, he2⟩ := hw.exists_isModeZeroSolution_extend isOpen_Ioo
    ordConnected_Ioo Ioo_subset_Ioi_self ⟨δ / 2, half_pos hδ0, half_lt_self hδ0⟩ hy
  -- the constants
  set m : ℝ := min (c ^ 2 / 2) (α ^ 2) with hm
  have hm0 : 0 < m := lt_min (by positivity) (by positivity)
  set M₁ : ℝ := (2 * C₈ + 4 * α) * (2 * B + α) with hM₁
  set M₂ : ℝ := 2 * C₈ * (B + α) + 4 * α ^ 2 with hM₂
  set K₁ : ℝ := M₁ / m ^ 2 with hK₁
  set K₂ : ℝ := M₂ / m ^ 2 with hK₂
  have hK₁0 : 0 ≤ K₁ := by positivity
  have hK₂0 : 0 ≤ K₂ := by positivity
  -- comparison of `p z₁²` and `p z₁` with `α² s³`
  have hcmp : ∀ s ∈ Ioc 0 δ, |g s - (α ^ 2 * s ^ 3)⁻¹| ≤ K₁ * s⁻¹ ∧
      |(w s ^ 2 * s * z₁ s)⁻¹ - (α ^ 2 * s ^ 3)⁻¹| ≤ K₂ * s⁻¹ := by
    intro s hs
    obtain ⟨e8, hcs, hBs, hz1, -, hz34, hz2⟩ := hpt s hs
    exact cmp_aux hs.1 hα hc hC₈ hB e8 hcs hBs hz1 hz34 hz2
  -- the asymptotics of `G`
  have hGb : ∀ r ∈ Ioc 0 δ,
      |G r - (2 * α ^ 2)⁻¹ * ((r ^ 2)⁻¹ - (δ ^ 2)⁻¹)| ≤ K₁ * |Real.log r| := by
    intro r hr
    have hr0 := hr.1
    have hsub : ∀ s ∈ uIcc r δ, 0 < s := fun s hs ↦ by
      rw [uIcc_of_le hr.2] at hs
      exact hr0.trans_le hs.1
    have hYi : IntervalIntegrable (fun s ↦ (α ^ 2 * s ^ 3)⁻¹) volume r δ := by
      refine ContinuousOn.intervalIntegrable fun s hs ↦ ?_
      have := hsub s hs
      exact ((by fun_prop : Continuous fun s : ℝ ↦ α ^ 2 * s ^ 3).continuousAt.inv₀
        (by positivity)).continuousWithinAt
    have hYint : ∫ s in r..δ, (α ^ 2 * s ^ 3)⁻¹ = (2 * α ^ 2)⁻¹ * ((r ^ 2)⁻¹ - (δ ^ 2)⁻¹) := by
      have h := integral_eq_sub_of_hasDerivAt (f := fun s ↦ -(2 * α ^ 2)⁻¹ * (s ^ 2)⁻¹)
        (f' := fun s ↦ (α ^ 2 * s ^ 3)⁻¹) (a := r) (b := δ) ?_ hYi
      · rw [h]
        ring
      · intro s hs
        have hs0 := (hsub s hs).ne'
        refine (((hasDerivAt_pow 2 s).inv (pow_ne_zero 2 hs0)).const_mul
          (-(2 * α ^ 2)⁻¹)).congr_deriv ?_
        field_simp
        ring
    have hdiff : G r - (2 * α ^ 2)⁻¹ * ((r ^ 2)⁻¹ - (δ ^ 2)⁻¹) =
        ∫ s in r..δ, (g s - (α ^ 2 * s ^ 3)⁻¹) := by
      rw [integral_sub (hgi r hr) hYi, hYint]
    rw [hdiff]
    have hKi : IntervalIntegrable (fun s ↦ K₁ * s⁻¹) volume r δ := by
      refine ContinuousOn.intervalIntegrable fun s hs ↦ ?_
      exact (continuousAt_const.mul (continuousAt_inv₀ (hsub s hs).ne')).continuousWithinAt
    have h := norm_integral_le_of_norm_le (f := fun s ↦ g s - (α ^ 2 * s ^ 3)⁻¹) hr.2
      (Eventually.of_forall fun s hs ↦ by
        rw [Real.norm_eq_abs]
        exact (hcmp s ⟨hr0.trans hs.1, hs.2⟩).1) hKi
    rw [Real.norm_eq_abs, intervalIntegral.integral_const_mul, integral_inv_of_pos hr0 hδ0,
      Real.log_div hδ0.ne' hr0.ne'] at h
    have hlδ : Real.log δ ≤ 0 := Real.log_nonpos hδ0.le (by linarith)
    rw [(log_facts hr0 (by linarith [hr.2])).1]
    nlinarith
  -- final bounds
  have hres : ∀ r ∈ Ioc 0 δ,
      |2 * α ^ 2 * (z₁ r * G r) - (r ^ 2)⁻¹| ≤
          (4 + (δ ^ 2)⁻¹ + 10 * α ^ 2 * K₁ + 2 * α ^ 2 * K₂) * (1 + |Real.log r|) ∧
        |2 * α ^ 2 * (z₁' r * G r - (w r ^ 2 * r * z₁ r)⁻¹) + 2 * (r ^ 3)⁻¹| ≤
          (4 + (δ ^ 2)⁻¹ + 10 * α ^ 2 * K₁ + 2 * α ^ 2 * K₂) / r := by
    intro r hr
    obtain ⟨-, -, -, hz1, hz1', -, -⟩ := hpt r hr
    exact res_aux hα hδ0 hr.1 hr.2 (by linarith) hK₁0 hK₂0 hz1 hz1' (hGb r hr)
      (abs_nonneg _) (log_facts hr.1 (by linarith [hr.2])).2 (hcmp r hr).2
  refine ⟨z₁, z₁', z₂, z₂', hz₁, hz₂, δ / 2, half_pos hδ0,
    4 + (δ ^ 2)⁻¹ + 10 * α ^ 2 * K₁ + 2 * α ^ 2 * K₂, fun r hr ↦ ?_, ?_⟩
  · have hrδ : r ∈ Ioc 0 δ := ⟨hr.1, hr.2.trans (half_le_self hδ0.le)⟩
    have hrJ : r ∈ Ioo 0 δ := ⟨hr.1, hr.2.trans_lt (half_lt_self hδ0)⟩
    obtain ⟨-, -, -, hz1, hz1', -, -⟩ := hpt r hrδ
    have hC4 : 4 ≤ 4 + (δ ^ 2)⁻¹ + 10 * α ^ 2 * K₁ + 2 * α ^ 2 * K₂ := by
      have : 0 ≤ (δ ^ 2)⁻¹ := by positivity
      have : 0 ≤ α ^ 2 * K₁ := by positivity
      have : 0 ≤ α ^ 2 * K₂ := by positivity
      linarith
    rw [← he1 hrJ, ← he2 hrJ]
    have hr0 := hr.1
    exact ⟨hz1.trans (by gcongr), hz1'.trans (by gcongr), (hres r hrδ).1, (hres r hrδ).2⟩
  · have hJ : δ / 2 ∈ Ioo 0 δ := ⟨half_pos hδ0, half_lt_self hδ0⟩
    rw [← he1 hJ, ← he2 hJ]
    have hs := half_pos hδ0
    have hwr : w (δ / 2) ≠ 0 := (hw.pos hs).ne'
    have hzr : z₁ (δ / 2) ≠ 0 := hz₁ne _ ⟨hs, half_le_self hδ0.le⟩
    have e : z₁ (δ / 2) * (2 * α ^ 2 * (z₁' (δ / 2) * G (δ / 2) -
        (w (δ / 2) ^ 2 * (δ / 2) * z₁ (δ / 2))⁻¹)) -
        z₁' (δ / 2) * (2 * α ^ 2 * (z₁ (δ / 2) * G (δ / 2))) =
          -(2 * α ^ 2 * (w (δ / 2) ^ 2 * (δ / 2))⁻¹) := by
      field_simp
      ring
    simp only
    rw [e]
    have : 0 < 2 * α ^ 2 * (w (δ / 2) ^ 2 * (δ / 2))⁻¹ := by
      have := hw.pos hs
      positivity
    linarith

/-- **The singular solution at the origin** (blueprint Z2): a solution of (2.6) on `(0, ∞)` with
`z = r⁻² + O(|log r|)` and `z' = −2r⁻³ + O(r⁻¹)` near `0`. -/
theorem IsVortexProfile.exists_modeZero_singular (hw : IsVortexProfile w) :
    ∃ z z' : ℝ → ℝ, IsModeZeroSolution w (Ioi 0) z z' ∧ ∃ δ > 0, ∃ C : ℝ, ∀ r ∈ Ioc 0 δ,
      |z r - (r ^ 2)⁻¹| ≤ C * (1 + |Real.log r|) ∧ |z' r + 2 * (r ^ 3)⁻¹| ≤ C / r := by
  obtain ⟨_, _, z₂, z₂', _, hz₂, δ, hδ, C, hb, _⟩ := exists_basis_aux hw
  exact ⟨z₂, z₂', hz₂, δ, hδ, C, fun r hr ↦ ⟨(hb r hr).2.2.1, (hb r hr).2.2.2⟩⟩

/-- Two solutions with nonzero Wronskian at `r₀` span the solutions. -/
private theorem exists_eqOn_of_wronskian (hw : IsVortexProfile w)
    {z₁ z₁' z₂ z₂' z z' : ℝ → ℝ} (hz₁ : IsModeZeroSolution w (Ioi 0) z₁ z₁')
    (hz₂ : IsModeZeroSolution w (Ioi 0) z₂ z₂') {r₀ : ℝ} (hr₀ : 0 < r₀)
    (hW : z₁ r₀ * z₂' r₀ - z₁' r₀ * z₂ r₀ ≠ 0) (hz : IsModeZeroSolution w (Ioi 0) z z') :
    ∃ a b : ℝ, EqOn z (fun r ↦ a * z₁ r + b * z₂ r) (Ioi 0) ∧
      EqOn z' (fun r ↦ a * z₁' r + b * z₂' r) (Ioi 0) := by
  refine ⟨(z r₀ * z₂' r₀ - z' r₀ * z₂ r₀) / (z₁ r₀ * z₂' r₀ - z₁' r₀ * z₂ r₀),
    (z₁ r₀ * z' r₀ - z₁' r₀ * z r₀) / (z₁ r₀ * z₂' r₀ - z₁' r₀ * z₂ r₀),
    IsVortexProfile.isModeZeroSolution_unique hw hz (hz₁.lincomb hz₂ _ _) hr₀ ?_ ?_⟩
  · rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, eq_div_iff hW]
    ring
  · rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, eq_div_iff hW]
    ring

private theorem tendsto_sq_zero : Tendsto (fun r : ℝ ↦ r ^ 2) (𝓝[>] 0) (𝓝 0) := by
  have := ((continuous_pow 2).tendsto (0 : ℝ)).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
  simpa using this

/-- The regular and singular solutions, through their limits at `0`. -/
private theorem exists_basis (hw : IsVortexProfile w) :
    ∃ z₁ z₁' z₂ z₂' : ℝ → ℝ, IsModeZeroSolution w (Ioi 0) z₁ z₁' ∧
      IsModeZeroSolution w (Ioi 0) z₂ z₂' ∧ Tendsto z₁ (𝓝[>] 0) (𝓝 1) ∧
      Tendsto (fun r ↦ r ^ 2 * z₂ r) (𝓝[>] 0) (𝓝 1) ∧
      ∃ r₀ > 0, z₁ r₀ * z₂' r₀ - z₁' r₀ * z₂ r₀ ≠ 0 := by
  obtain ⟨z₁, z₁', z₂, z₂', hz₁, hz₂, δ, hδ, C, hb, hW⟩ := exists_basis_aux hw
  have hC : 0 ≤ C := by
    have h := (abs_nonneg _).trans (hb δ ⟨hδ, le_rfl⟩).1
    exact nonneg_of_mul_nonneg_left h (by positivity)
  refine ⟨z₁, z₁', z₂, z₂', hz₁, hz₂, ?_, ?_, δ, hδ, hW⟩
  · have hlim : Tendsto (fun r : ℝ ↦ C * r ^ 2) (𝓝[>] 0) (𝓝 0) := by
      simpa using tendsto_sq_zero.const_mul C
    refine tendsto_iff_norm_sub_tendsto_zero.mpr
      (squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hlim)
    filter_upwards [Ioo_mem_nhdsGT hδ] with r hr
    rw [Real.norm_eq_abs]
    exact (hb r ⟨hr.1, hr.2.le⟩).1
  · have hlim : Tendsto (fun r : ℝ ↦ C * (r ^ 2 + r)) (𝓝[>] 0) (𝓝 0) := by
      have h1 : Tendsto (fun r : ℝ ↦ r) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
      simpa using (tendsto_sq_zero.add h1).const_mul C
    refine tendsto_iff_norm_sub_tendsto_zero.mpr
      (squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hlim)
    filter_upwards [Ioo_mem_nhdsGT (lt_min hδ one_pos)] with r hr
    have hr0 := hr.1
    have hr1 : r ≤ 1 := hr.2.le.trans (min_le_right _ _)
    have h := (hb r ⟨hr0, hr.2.le.trans (min_le_left _ _)⟩).2.2.1
    obtain ⟨-, hrl⟩ := log_facts hr0 hr1
    have e : r ^ 2 * z₂ r - 1 = r ^ 2 * (z₂ r - (r ^ 2)⁻¹) := by
      field_simp
    rw [Real.norm_eq_abs, e, abs_mul, abs_of_pos (by positivity)]
    calc r ^ 2 * |z₂ r - (r ^ 2)⁻¹| ≤ r ^ 2 * (C * (1 + |Real.log r|)) := by gcongr
      _ = C * (r ^ 2 + r * (r * |Real.log r|)) := by ring
      _ ≤ C * (r ^ 2 + r * 1) := by gcongr
      _ = C * (r ^ 2 + r) := by ring

/-- If `z = a z₁ + b z₂` with `z₁ → 1` and `r² z₂ → 1`, and `r² z → L`, then `b = L`. -/
private theorem coeff_eq {z₁ z₂ z : ℝ → ℝ} (h₁ : Tendsto z₁ (𝓝[>] 0) (𝓝 1))
    (h₂ : Tendsto (fun r ↦ r ^ 2 * z₂ r) (𝓝[>] 0) (𝓝 1)) {a b L : ℝ}
    (hz : EqOn z (fun r ↦ a * z₁ r + b * z₂ r) (Ioi 0))
    (hL : Tendsto (fun r ↦ r ^ 2 * z r) (𝓝[>] 0) (𝓝 L)) : b = L := by
  have h : Tendsto (fun r ↦ a * (r ^ 2 * z₁ r) + b * (r ^ 2 * z₂ r)) (𝓝[>] 0)
      (𝓝 (a * (0 * 1) + b * 1)) :=
    ((tendsto_sq_zero.mul h₁).const_mul a).add (h₂.const_mul b)
  simp only [mul_zero, mul_one, zero_add] at h
  refine tendsto_nhds_unique (h.congr' ?_) hL
  filter_upwards [self_mem_nhdsWithin] with r hr
  rw [hz hr]
  ring

/-- **The span at the origin** (blueprint Z2; for Z4): if `z₁ → 1` and `r² z₂ → 1` at `0⁺`, every
solution of (2.6) on `(0, ∞)` is a combination of `z₁` and `z₂`, derivatives included. -/
theorem IsVortexProfile.exists_eqOn_add_smul (hw : IsVortexProfile w)
    {z₁ z₁' z₂ z₂' z z' : ℝ → ℝ} (hz₁ : IsModeZeroSolution w (Ioi 0) z₁ z₁')
    (h₁ : Tendsto z₁ (𝓝[>] 0) (𝓝 1)) (hz₂ : IsModeZeroSolution w (Ioi 0) z₂ z₂')
    (h₂ : Tendsto (fun r ↦ r ^ 2 * z₂ r) (𝓝[>] 0) (𝓝 1))
    (hz : IsModeZeroSolution w (Ioi 0) z z') :
    ∃ a b : ℝ, EqOn z (a • z₁ + b • z₂) (Ioi 0) ∧ EqOn z' (a • z₁' + b • z₂') (Ioi 0) := by
  obtain ⟨y₁, y₁', y₂, y₂', hy₁, hy₂, hl₁, hl₂, r₀, hr₀, hW⟩ := exists_basis hw
  obtain ⟨a₁, b₁, e₁, e₁'⟩ := exists_eqOn_of_wronskian hw hy₁ hy₂ hr₀ hW hz₁
  obtain ⟨a₂, b₂, e₂, e₂'⟩ := exists_eqOn_of_wronskian hw hy₁ hy₂ hr₀ hW hz₂
  obtain ⟨a, b, e, e'⟩ := exists_eqOn_of_wronskian hw hy₁ hy₂ hr₀ hW hz
  have hb₁ : b₁ = 0 := coeff_eq hl₁ hl₂ e₁ (by simpa using tendsto_sq_zero.mul h₁)
  have hb₂ : b₂ = 1 := coeff_eq hl₁ hl₂ e₂ h₂
  have ha₁ : a₁ = 1 := by
    have h : Tendsto (fun r ↦ a₁ * y₁ r) (𝓝[>] 0) (𝓝 (a₁ * 1)) := hl₁.const_mul a₁
    rw [mul_one] at h
    refine tendsto_nhds_unique (h.congr' ?_) h₁
    filter_upwards [self_mem_nhdsWithin] with r hr
    rw [e₁ hr, hb₁]
    ring
  subst hb₁ hb₂ ha₁
  refine ⟨a - b * a₂, b, fun r hr ↦ ?_, fun r hr ↦ ?_⟩
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, e hr, e₁ hr, e₂ hr]
    ring
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, e' hr, e₁' hr, e₂' hr]
    ring

/-- **Bounded solutions are regular** (blueprint Z2): if `z₁` solves (2.6) on `(0, ∞)` with
`z₁ → 1` at `0⁺`, every solution bounded near `0` is a multiple of `z₁`, derivatives included. -/
theorem IsVortexProfile.exists_eqOn_smul_of_bounded (hw : IsVortexProfile w)
    {z₁ z₁' z z' : ℝ → ℝ} (hz₁ : IsModeZeroSolution w (Ioi 0) z₁ z₁')
    (h₁ : Tendsto z₁ (𝓝[>] 0) (𝓝 1)) (hz : IsModeZeroSolution w (Ioi 0) z z') {M : ℝ}
    (hM : ∀ᶠ r in 𝓝[>] 0, |z r| ≤ M) :
    ∃ c : ℝ, EqOn z (c • z₁) (Ioi 0) ∧ EqOn z' (c • z₁') (Ioi 0) := by
  obtain ⟨_, _, y₂, y₂', _, hy₂, _, hl₂, _⟩ := exists_basis hw
  obtain ⟨a, b, e, e'⟩ := IsVortexProfile.exists_eqOn_add_smul hw hz₁ h₁ hy₂ hl₂ hz
  have hL : Tendsto (fun r ↦ r ^ 2 * z r) (𝓝[>] 0) (𝓝 0) := by
    have hlim : Tendsto (fun r : ℝ ↦ M * r ^ 2) (𝓝[>] 0) (𝓝 0) := by
      simpa using tendsto_sq_zero.const_mul M
    refine squeeze_zero_norm' ?_ hlim
    filter_upwards [hM] with r hr
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg r), mul_comm]
    exact mul_le_mul_of_nonneg_right hr (sq_nonneg r)
  have hb : b = 0 := coeff_eq h₁ hl₂ (fun r hr ↦ by simpa using e hr) hL
  subst hb
  exact ⟨a, fun r hr ↦ by simpa using e hr, fun r hr ↦ by simpa using e' hr⟩

end GLSolvability
