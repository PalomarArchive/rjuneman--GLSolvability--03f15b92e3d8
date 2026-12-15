/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
import GLSolvability.Infra.ModeSystem.OriginGauge
import GLSolvability.Infra.ModeOne.OriginWeights
import GLSolvability.Infra.ModeSystem.Euler

/-!
# The four columns of mode one near the origin

Node T2 of `BLUEPRINT.md` (Lemma 3.5 of the paper).

The four columns of Lemma 3.5 near `0`, each a solution on
`(0, ∞)` with the envelope of the paper on `(0, δ)`.

## Main results

* `ColumnSetup`
* `exists_columnSetup`
* `column_zero`
* `column_one`
* `column_two`
* `column_three`
-/

open Set Filter Topology Real MeasureTheory

namespace GLSolvability.ModeOneOrigin

open OriginEuler

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

variable {w : ℝ → ℝ} {α K δ : ℝ}

/-- The common setup of the four columns: gauge bounds on `(0, δ)` and `δ` small. -/
structure ColumnSetup (w : ℝ → ℝ) (α K δ : ℝ) : Prop where
  pos : 0 < δ
  le_half : δ ≤ 1 / 2
  nonneg : 0 ≤ K
  small : δ ^ 2 * (1 + K) ≤ 1 / 8
  bounds : ∀ r ∈ Ioo 0 δ, |gauge α w r - 1| ≤ K * r ^ 2 ∧ |gaugeDeriv α w r| ≤ K * r ∧
    |gauge α w r| ≤ 2 ∧ w r ^ 2 ≤ K * r ^ 2

/-- A sufficiently small common interval for the four mode-one columns. -/
theorem exists_columnSetup (hw : IsVortexProfile w) : ∃ α K δ, ColumnSetup w α K δ := by
  obtain ⟨α, -, ρ, hρ, K, hK, hb⟩ := exists_gauge_bounds hw
  set δ := min ρ (min (1 / 2) (1 / (4 * (1 + K)))) with hδ
  have hδρ : δ ≤ ρ := min_le_left _ _
  have hδ2 : δ ≤ 1 / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have hδK : δ ≤ 1 / (4 * (1 + K)) := (min_le_right _ _).trans (min_le_right _ _)
  have hδ0 : 0 < δ := lt_min hρ.1 (lt_min (by norm_num) (by positivity))
  refine ⟨α, K, δ, hδ0, hδ2, hK, ?_, fun r hr ↦ hb r ⟨hr.1, hr.2.trans_le hδρ⟩⟩
  have h1 : δ * (1 + K) ≤ 1 / 4 := by
    rw [le_div_iff₀ (by positivity)] at hδK
    nlinarith
  calc δ ^ 2 * (1 + K) = δ * (δ * (1 + K)) := by ring
    _ ≤ 1 / 2 * (1 / 4) := mul_le_mul hδ2 h1 (mul_nonneg hδ0.le (by linarith)) (by norm_num)
    _ = 1 / 8 := by norm_num

/-- Pointwise facts on `(0, δ)`. -/
private theorem ColumnSetup.facts (hS : ColumnSetup w α K δ) (hw : IsVortexProfile w) {s : ℝ}
    (hs : s ∈ Ioo 0 δ) :
    0 < s ∧ s ≤ 1 / 2 ∧ s ^ 2 ≤ 1 / 8 ∧ K * s ^ 2 ≤ 1 / 8 ∧ |2 * w s ^ 2 - 1| ≤ 1 ∧
      |-w s ^ 2| ≤ K * s ^ 2 ∧ 1 / 2 ≤ -log s ∧ s * -log s ≤ 1 := by
  have hs0 := hs.1
  have hs2 : s ≤ 1 / 2 := hs.2.le.trans hS.le_half
  have hK := hS.nonneg
  have hw0 := hw.pos hs0
  have hw1 := hw.lt_one hs0
  have hx : s ^ 2 * (1 + K) ≤ 1 / 8 :=
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hs0.le hs.2.le 2) (by linarith)).trans
      hS.small
  have hKs : 0 ≤ K * s ^ 2 := by positivity
  refine ⟨hs0, hs2, by nlinarith, by nlinarith, ?_, ?_, ?_, ?_⟩
  · have : 0 < w s ^ 2 := by positivity
    have : w s ^ 2 < 1 := by nlinarith
    rw [abs_le]; constructor <;> linarith
  · rw [abs_neg, abs_of_nonneg (sq_nonneg _)]; exact (hS.bounds s hs).2.2.2
  · have h1 : log s ≤ log (1 / 2) := Real.log_le_log hs0 hs2
    rw [one_div, Real.log_inv] at h1
    have := Real.log_two_gt_d9
    norm_num at this
    linarith
  · have h1 := Real.log_le_sub_one_of_pos (inv_pos.mpr hs0)
    rw [Real.log_inv] at h1
    have : s * (s⁻¹ - 1) = 1 - s := by field_simp
    nlinarith

private theorem continuousOn_coeff_a (hw : IsVortexProfile w) :
    ContinuousOn (fun s ↦ 2 * w s ^ 2 - 1) (Ioo 0 δ) := by
  have : ContinuousOn w (Ioo 0 δ) := fun r hr ↦
    (hw.hasDerivAt hr.1).continuousAt.continuousWithinAt
  fun_prop

private theorem continuousOn_coeff_b (hw : IsVortexProfile w) :
    ContinuousOn (fun s ↦ -w s ^ 2) (Ioo 0 δ) := by
  have : ContinuousOn w (Ioo 0 δ) := fun r hr ↦
    (hw.hasDerivAt hr.1).continuousAt.continuousWithinAt
  fun_prop

private theorem coupling_le₁ {a b ω₁ ω₂ K s ν : ℝ} (ha : |a| ≤ 1) (hb : |b| ≤ K * s ^ 2) (h1 :
    0 ≤ ω₁)
    (h2 : 0 ≤ ω₂) (h : ω₁ + K * s ^ 2 * ω₂ ≤ ν) : |a| * ω₁ + |b| * ω₂ ≤ ν := by
  nlinarith [mul_le_mul_of_nonneg_right ha h1, mul_le_mul_of_nonneg_right hb h2]

private theorem coupling_le₂ {a b ω₁ ω₂ K s ν : ℝ} (ha : |a| ≤ 1) (hb : |b| ≤ K * s ^ 2) (h1 :
    0 ≤ ω₁)
    (h2 : 0 ≤ ω₂) (h : K * s ^ 2 * ω₁ + ω₂ ≤ ν) : |b| * ω₁ + |a| * ω₂ ≤ ν := by
  nlinarith [mul_le_mul_of_nonneg_right ha h2, mul_le_mul_of_nonneg_right hb h1]

private theorem zero_euler {c : ℝ} : ∀ r ∈ Ioo (0 : ℝ) δ, HasDerivAt (fun _ : ℝ ↦ (0 : ℝ))
    ((fun _ : ℝ ↦ (0 : ℝ)) r) r ∧ HasDerivAt (fun _ : ℝ ↦ (0 : ℝ))
      (-(3 / r) * (fun _ : ℝ ↦ (0 : ℝ)) r + c / r ^ 2 * (fun _ : ℝ ↦ (0 : ℝ)) r) r :=
  fun r _ ↦ ⟨hasDerivAt_const r 0, (hasDerivAt_const r (0 : ℝ)).congr_deriv (by ring)⟩

/-- **Finishing a column**: a solution of the perturbed Euler system on `(0, δ)` with leading term
`(Y₁, Y₂)` gives a solution on `(0, ∞)` with the corresponding bounds against
`E = (Y₁ + Y₂, Y₁ − Y₂)` on `(0, δ)`. -/
private theorem finish_column (hw : IsVortexProfile w) (hS : ColumnSetup w α K δ)
    {p p' q q' Y₁ Y₁' Y₂ Y₂' e e' y y' : ℝ → ℝ} {E E' : ℝ → ℝ²}
    (h : IsPerturbedEuler δ 3 (-1) (fun s ↦ 2 * w s ^ 2 - 1) (fun s ↦ -w s ^ 2)
      (fun s ↦ -w s ^ 2) (fun s ↦ 2 * w s ^ 2 - 1) p p' q q')
    (hb : ∀ r ∈ Ioo 0 δ, |p r - Y₁ r| ≤ e r ∧ |q r - Y₂ r| ≤ e r ∧ |p' r - Y₁' r| ≤ e' r ∧
      |q' r - Y₂' r| ≤ e' r)
    (hy : ∀ r ∈ Ioo 0 δ, |Y₁ r| + |Y₂ r| ≤ y r) (hy' : ∀ r ∈ Ioo 0 δ, |Y₁' r| + |Y₂' r| ≤ y' r)
    (hE : ∀ r ∈ Ioo 0 δ, (!₂[Y₁ r + Y₂ r, Y₁ r - Y₂ r] : ℝ²) = E r)
    (hE' : ∀ r ∈ Ioo 0 δ, (!₂[Y₁' r + Y₂' r, Y₁' r - Y₂' r] : ℝ²) = E' r) :
    ∃ v v' : ℝ → ℝ², IsModeSolution w 1 1 (Ioi 0) 0 v v' ∧ ∀ r ∈ Ioo 0 δ,
      ‖v r - E r‖ ≤ 2 * K * r ^ 2 * y r + 8 * e r ∧
      ‖v' r - E' r‖ ≤ 2 * K * r * y r + 4 * K * r * e r + 2 * K * r ^ 2 * y' r + 8 * e' r := by
  have e1 : ((1 : ℕ) : ℝ) ^ 2 + 2 * ((1 : ℕ) : ℝ) = 3 := by norm_num
  have e2 : ((1 : ℕ) : ℝ) ^ 2 - 2 * ((1 : ℕ) : ℝ) = -1 := by norm_num
  have hm := isModeSolution_gauge hw α (k := 1) (by rw [e1, e2]; exact h)
  obtain ⟨v, v', hv, he, he'⟩ := hw.exists_isModeSolution_extend isOpen_Ioi ordConnected_Ioi
    subset_rfl continuous_zero.continuousOn isOpen_Ioo ordConnected_Ioo (fun r hr ↦ hr.1)
    (nonempty_Ioo.mpr hS.pos) hm
  refine ⟨v, v', hv, fun r hr ↦ ?_⟩
  rw [← he hr, ← he' hr, ← hE r hr, ← hE' r hr]
  obtain ⟨g1, g2, g3, -⟩ := hS.bounds r hr
  obtain ⟨b1, b2, b3, b4⟩ := hb r hr
  have hK := hS.nonneg
  have hr0 := hr.1
  obtain ⟨c1, c2⟩ := gauge_pair_bounds hK hr0.le g1 g2 g3 b1 b2 b3 b4
  refine ⟨c1.trans ?_, c2.trans ?_⟩
  · have := hy r hr
    have : 0 ≤ 2 * K * r ^ 2 := by positivity
    nlinarith
  · have := hy r hr
    have := hy' r hr
    have : 0 ≤ 2 * K * r ^ 2 := by positivity
    have : 0 ≤ 2 * K * r := by positivity
    nlinarith

/-- **Column 0**: `u ≈ r⁻¹ (1, −1)`, error `O(r)`, derivative error `O(1)`. -/
theorem column_zero (hw : IsVortexProfile w) (hS : ColumnSetup w α K δ) :
    ∃ C, 0 ≤ C ∧ ∃ v v' : ℝ → ℝ², IsModeSolution w 1 1 (Ioi 0) 0 v v' ∧ ∀ r ∈ Ioo 0 δ,
      ‖v r - eulerBasis 1 0 r‖ ≤ C * r ∧ ‖v' r - eulerBasisDeriv 1 0 r‖ ≤ C := by
  obtain ⟨T₁, T₁', hT₁⟩ := exists_originGreen_A δ
  obtain ⟨T₂, T₂', hT₂⟩ := exists_originGreen_D δ
  have hK := hS.nonneg
  set G := 1 + K with hG
  have hG1 : 1 ≤ G := by linarith
  have hQ₁ : ∀ s ∈ Ioo 0 δ, |2 * w s ^ 2 - 1| * (s ^ 3 / 12) + |-w s ^ 2| * (s / 4) ≤
      1 / 2 * s := by
    intro s hs
    obtain ⟨hs0, hs2, hx, hy, ha, hb, -, -⟩ := hS.facts hw hs
    refine coupling_le₁ ha hb (by positivity) (by positivity) ?_
    calc s ^ 3 / 12 + K * s ^ 2 * (s / 4) = s * (s ^ 2 / 12 + K * s ^ 2 / 4) := by ring
      _ ≤ s * (1 / 2) := mul_le_mul_of_nonneg_left (by linarith) hs0.le
      _ = 1 / 2 * s := by ring
  have hQ₂ : ∀ s ∈ Ioo 0 δ, |-w s ^ 2| * (s ^ 3 / 12) + |2 * w s ^ 2 - 1| * (s / 4) ≤
      1 / 2 * s⁻¹ := by
    intro s hs
    obtain ⟨hs0, hs2, hx, hy, ha, hb, -, -⟩ := hS.facts hw hs
    refine coupling_le₂ ha hb (by positivity) (by positivity) ?_
    have hx2 : K * s ^ 2 * (s ^ 2 * s ^ 2) ≤ 1 / 8 := by
      have : s ^ 2 * s ^ 2 ≤ 1 := by nlinarith
      nlinarith [mul_le_mul_of_nonneg_left this (by positivity : (0 : ℝ) ≤ K * s ^ 2)]
    calc K * s ^ 2 * (s ^ 3 / 12) + s / 4 =
        s⁻¹ * (K * s ^ 2 * (s ^ 2 * s ^ 2) / 12 + s ^ 2 / 4) := by field_simp
      _ ≤ s⁻¹ * (1 / 2) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = 1 / 2 * s⁻¹ := by ring
  have hF₁ : ∀ s ∈ Ioo 0 δ, |(2 * w s ^ 2 - 1) * 0 + -w s ^ 2 * s⁻¹| ≤ G * s := by
    intro s hs
    obtain ⟨hs0, -, -, -, -, hb, -, -⟩ := hS.facts hw hs
    rw [mul_zero, zero_add, abs_mul, abs_of_pos (inv_pos.mpr hs0)]
    calc |-w s ^ 2| * s⁻¹ ≤ K * s ^ 2 * s⁻¹ := by gcongr
      _ = K * s := by field_simp
      _ ≤ G * s := mul_le_mul_of_nonneg_right (by linarith) hs0.le
  have hF₂ : ∀ s ∈ Ioo 0 δ, |-w s ^ 2 * 0 + (2 * w s ^ 2 - 1) * s⁻¹| ≤ G * s⁻¹ := by
    intro s hs
    obtain ⟨hs0, -, -, -, ha, -, -, -⟩ := hS.facts hw hs
    rw [mul_zero, zero_add, abs_mul, abs_of_pos (inv_pos.mpr hs0)]
    exact mul_le_mul_of_nonneg_right (ha.trans hG1) (by positivity)
  obtain ⟨p, p', q, q', hpq, hb⟩ := exists_perturbedEuler_column hT₁ hT₂
    (fun r hr ↦ by have := hr.1; positivity) (fun r hr ↦ by have := hr.1; positivity)
    (by fun_prop) (by fun_prop) (continuousOn_coeff_a hw) (continuousOn_coeff_b hw)
    (continuousOn_coeff_b hw) (continuousOn_coeff_a hw)
    (Y₁ := fun _ ↦ 0) (Y₁' := fun _ ↦ 0) (Y₂ := fun r ↦ r⁻¹) (Y₂' := fun r ↦ -(r ^ 2)⁻¹)
    zero_euler (fun r hr ↦ (euler_inv r hr).2) (ε := 1 / 2) (G := G) (by norm_num) le_rfl
    (by linarith) hQ₁ hQ₂ hF₁ hF₂
  have hb' : ∀ r ∈ Ioo 0 δ, |p r - 0| ≤ G * r ∧ |q r - r⁻¹| ≤ G * r ∧
      |p' r - 0| ≤ 2 * G ∧ |q' r - -(r ^ 2)⁻¹| ≤ 2 * G := by
    intro r hr
    obtain ⟨b1, b2, b3, b4⟩ := hb r hr
    have hr0 := hr.1
    have hr1 : r ≤ 1 := hr.2.le.trans (hS.le_half.trans (by norm_num))
    have hG0 : 0 ≤ G := by linarith
    refine ⟨b1.trans ?_, b3.trans ?_, b2.trans ?_, b4.trans ?_⟩
    · have : r ^ 3 ≤ r := by nlinarith [pow_le_pow_left₀ hr0.le hr1 2]
      nlinarith
    · nlinarith
    · have : r ^ 2 ≤ 1 := by nlinarith
      nlinarith
    · nlinarith
  have hy : ∀ r ∈ Ioo 0 δ, |(0 : ℝ)| + |r⁻¹| ≤ r⁻¹ := fun r hr ↦ by
    simp [abs_of_pos (inv_pos.mpr hr.1)]
  have hy' : ∀ r ∈ Ioo 0 δ, |(0 : ℝ)| + |-(r ^ 2)⁻¹| ≤ (r ^ 2)⁻¹ := fun r hr ↦ by
    simp [abs_of_pos (inv_pos.mpr (pow_pos hr.1 2))]
  have hE : ∀ r ∈ Ioo 0 δ, (!₂[0 + r⁻¹, 0 - r⁻¹] : ℝ²) = eulerBasis 1 0 r := fun r _ ↦ by
    ext i; fin_cases i <;> simp [eulerBasis]
  have hE' : ∀ r ∈ Ioo 0 δ, (!₂[0 + -(r ^ 2)⁻¹, 0 - -(r ^ 2)⁻¹] : ℝ²) =
      eulerBasisDeriv 1 0 r := fun r _ ↦ by
    ext i; fin_cases i <;> simp [eulerBasisDeriv]
  obtain ⟨v, v', hv, hvb⟩ := finish_column hw hS hpq (e := fun r ↦ G * r) (e' := fun _ ↦ 2 * G)
    hb' hy hy' hE hE'
  refine ⟨6 * K + 4 * K * G + 24 * G, by positivity, v, v', hv, fun r hr ↦ ?_⟩
  obtain ⟨hr0, hr2, hx, hKx, -, -, -, -⟩ := hS.facts hw hr
  obtain ⟨h1, h2⟩ := hvb r hr
  refine ⟨h1.trans ?_, h2.trans ?_⟩
  · have : 2 * K * r ^ 2 * r⁻¹ = 2 * K * r := by field_simp
    nlinarith [mul_nonneg hK hr0.le, mul_nonneg (mul_nonneg hK (by linarith : (0 : ℝ) ≤ G))
      hr0.le]
  · have e1 : 2 * K * r * r⁻¹ = 2 * K := by field_simp
    have e2 : 2 * K * r ^ 2 * (r ^ 2)⁻¹ = 2 * K := by field_simp
    have e3 : 4 * K * r * (G * r) = 4 * K * G * r ^ 2 := by ring
    have : 4 * K * G * r ^ 2 ≤ 4 * K * G := by
      have : 0 ≤ 4 * K * G := by positivity
      nlinarith
    nlinarith

/-- **Column 2**: `u ≈ r (1, 1)`, error `O(r³)`, derivative error `O(r²)`. -/
theorem column_two (hw : IsVortexProfile w) (hS : ColumnSetup w α K δ) :
    ∃ C, 0 ≤ C ∧ ∃ v v' : ℝ → ℝ², IsModeSolution w 1 1 (Ioi 0) 0 v v' ∧ ∀ r ∈ Ioo 0 δ,
      ‖v r - eulerBasis 1 2 r‖ ≤ C * r ^ 3 ∧ ‖v' r - eulerBasisDeriv 1 2 r‖ ≤ C * r ^ 2 := by
  obtain ⟨T₁, T₁', hT₁⟩ := exists_originGreen_A δ
  obtain ⟨T₂, T₂', hT₂⟩ := exists_originGreen_F δ
  have hK := hS.nonneg
  set G := 1 + K with hG
  have hG1 : 1 ≤ G := by linarith
  have hQ₁ : ∀ s ∈ Ioo 0 δ, |2 * w s ^ 2 - 1| * (s ^ 3 / 12) + |-w s ^ 2| * (s ^ 3 / 16) ≤
      1 / 2 * s := by
    intro s hs
    obtain ⟨hs0, hs2, hx, hy, ha, hb, -, -⟩ := hS.facts hw hs
    refine coupling_le₁ ha hb (by positivity) (by positivity) ?_
    have hyx : K * s ^ 2 * s ^ 2 ≤ 1 / 8 :=
      (mul_le_of_le_one_right (by positivity) (by nlinarith)).trans hy
    calc s ^ 3 / 12 + K * s ^ 2 * (s ^ 3 / 16) = s * (s ^ 2 / 12 + K * s ^ 2 * s ^ 2 / 16) := by
          ring
      _ ≤ s * (1 / 2) := mul_le_mul_of_nonneg_left (by linarith) hs0.le
      _ = 1 / 2 * s := by ring
  have hQ₂ : ∀ s ∈ Ioo 0 δ, |-w s ^ 2| * (s ^ 3 / 12) + |2 * w s ^ 2 - 1| * (s ^ 3 / 16) ≤
      1 / 2 * s := by
    intro s hs
    obtain ⟨hs0, hs2, hx, hy, ha, hb, -, -⟩ := hS.facts hw hs
    refine coupling_le₂ ha hb (by positivity) (by positivity) ?_
    have hyx : K * s ^ 2 * s ^ 2 ≤ 1 / 8 :=
      (mul_le_of_le_one_right (by positivity) (by nlinarith)).trans hy
    calc K * s ^ 2 * (s ^ 3 / 12) + s ^ 3 / 16 = s * (K * s ^ 2 * s ^ 2 / 12 + s ^ 2 / 16) := by
          ring
      _ ≤ s * (1 / 2) := mul_le_mul_of_nonneg_left (by linarith) hs0.le
      _ = 1 / 2 * s := by ring
  have hF₁ : ∀ s ∈ Ioo 0 δ, |(2 * w s ^ 2 - 1) * s + -w s ^ 2 * 0| ≤ G * s := by
    intro s hs
    obtain ⟨hs0, -, -, -, ha, -, -, -⟩ := hS.facts hw hs
    rw [mul_zero, add_zero, abs_mul, abs_of_pos hs0]
    exact mul_le_mul_of_nonneg_right (ha.trans hG1) hs0.le
  have hF₂ : ∀ s ∈ Ioo 0 δ, |-w s ^ 2 * s + (2 * w s ^ 2 - 1) * 0| ≤ G * s := by
    intro s hs
    obtain ⟨hs0, -, -, hy, -, hb, -, -⟩ := hS.facts hw hs
    rw [mul_zero, add_zero, abs_mul, abs_of_pos hs0]
    exact mul_le_mul_of_nonneg_right (hb.trans (by linarith)) hs0.le
  obtain ⟨p, p', q, q', hpq, hb⟩ := exists_perturbedEuler_column hT₁ hT₂
    (fun r hr ↦ by have := hr.1; positivity) (fun r hr ↦ by have := hr.1; positivity)
    (by fun_prop) (by fun_prop) (continuousOn_coeff_a hw) (continuousOn_coeff_b hw)
    (continuousOn_coeff_b hw) (continuousOn_coeff_a hw)
    (Y₁ := fun r ↦ r) (Y₁' := fun _ ↦ 1) (Y₂ := fun _ ↦ 0) (Y₂' := fun _ ↦ 0)
    (fun r hr ↦ (euler_id r hr).2) zero_euler (ε := 1 / 2) (G := G) (by norm_num) le_rfl
    (by linarith) hQ₁ hQ₂ hF₁ hF₂
  have hb' : ∀ r ∈ Ioo 0 δ, |p r - r| ≤ G * r ^ 3 ∧ |q r - 0| ≤ G * r ^ 3 ∧
      |p' r - 1| ≤ G * r ^ 2 ∧ |q' r - 0| ≤ G * r ^ 2 := by
    intro r hr
    obtain ⟨b1, b2, b3, b4⟩ := hb r hr
    have hr0 := hr.1
    have hG0 : 0 ≤ G := by linarith
    have h3 : 0 ≤ G * r ^ 3 := by positivity
    have h2 : 0 ≤ G * r ^ 2 := by positivity
    refine ⟨b1.trans ?_, b3.trans ?_, b2.trans ?_, b4.trans ?_⟩ <;> linarith
  have hy : ∀ r ∈ Ioo 0 δ, |r| + |(0 : ℝ)| ≤ r := fun r hr ↦ by simp [abs_of_pos hr.1]
  have hy' : ∀ r ∈ Ioo 0 δ, |(1 : ℝ)| + |(0 : ℝ)| ≤ 1 := fun r _ ↦ by simp
  have hE : ∀ r ∈ Ioo 0 δ, (!₂[r + 0, r - 0] : ℝ²) = eulerBasis 1 2 r := fun r _ ↦ by
    ext i; fin_cases i <;> simp [eulerBasis]
  have hE' : ∀ r ∈ Ioo 0 δ, (!₂[1 + 0, 1 - 0] : ℝ²) = eulerBasisDeriv 1 2 r := fun r _ ↦ by
    ext i; fin_cases i <;> simp [eulerBasisDeriv]
  obtain ⟨v, v', hv, hvb⟩ := finish_column hw hS hpq (e := fun r ↦ G * r ^ 3)
    (e' := fun r ↦ G * r ^ 2) hb' hy hy' hE hE'
  refine ⟨4 * K + 4 * K * G + 8 * G, by positivity, v, v', hv, fun r hr ↦ ?_⟩
  obtain ⟨hr0, hr2, hx, hKx, -, -, -, -⟩ := hS.facts hw hr
  obtain ⟨h1, h2⟩ := hvb r hr
  have hKG : 0 ≤ K * G := by positivity
  refine ⟨h1.trans ?_, h2.trans ?_⟩
  · have : 0 ≤ (2 * K + 4 * K * G) * r ^ 3 := by positivity
    nlinarith
  · have h4 : r ^ 4 ≤ r ^ 2 := by nlinarith [pow_pos hr0 2]
    have : 4 * K * r * (G * r ^ 3) = 4 * (K * G) * r ^ 4 := by ring
    nlinarith [mul_le_mul_of_nonneg_left h4 hKG]

/-- `r ↦ r⁻³` solves `A'' + (3/r)A' − 3A/r² = 0`. -/
private theorem euler_inv_cube : ∀ r ∈ Ioo (0 : ℝ) δ,
    HasDerivAt (fun r : ℝ ↦ (r ^ 3)⁻¹) ((fun r : ℝ ↦ -3 * (r ^ 4)⁻¹) r) r ∧
      HasDerivAt (fun r : ℝ ↦ -3 * (r ^ 4)⁻¹)
        (-(3 / r) * (fun r : ℝ ↦ -3 * (r ^ 4)⁻¹) r + 3 / r ^ 2 * (fun r : ℝ ↦ (r ^ 3)⁻¹) r) r := by
  intro r hr
  have hr0 := hr.1.ne'
  exact ⟨((hasDerivAt_pow 3 r).inv (pow_ne_zero 3 hr0)).congr_deriv (by field_simp; ring),
    (((hasDerivAt_pow 4 r).inv (pow_ne_zero 4 hr0)).const_mul (-3)).congr_deriv
      (by field_simp; ring)⟩

/-- **Column 3**: `u ≈ r⁻³ (1, 1)`, error `O(r⁻¹)`, derivative error `O(r⁻²)`. -/
theorem column_three (hw : IsVortexProfile w) (hS : ColumnSetup w α K δ) :
    ∃ C, 0 ≤ C ∧ ∃ v v' : ℝ → ℝ², IsModeSolution w 1 1 (Ioi 0) 0 v v' ∧ ∀ r ∈ Ioo 0 δ,
      ‖v r - eulerBasis 1 3 r‖ ≤ C / r ∧ ‖v' r - eulerBasisDeriv 1 3 r‖ ≤ C / r ^ 2 := by
  obtain ⟨T₁, T₁', hT₁⟩ := exists_originGreen_C δ
  obtain ⟨T₂, T₂', hT₂⟩ := exists_originGreen_D δ
  have hK := hS.nonneg
  set G := 1 + K with hG
  have hG1 : 1 ≤ G := by linarith
  have hQ₁ : ∀ s ∈ Ioo 0 δ, |2 * w s ^ 2 - 1| * (1 / (4 * s)) + |-w s ^ 2| * (s / 4) ≤
      1 / 2 * (s ^ 3)⁻¹ := by
    intro s hs
    obtain ⟨hs0, hs2, hx, hy, ha, hb, -, -⟩ := hS.facts hw hs
    refine coupling_le₁ ha hb (by positivity) (by positivity) ?_
    have hyx : K * s ^ 2 * (s ^ 2 * s ^ 2) ≤ 1 / 8 :=
      (mul_le_of_le_one_right (by positivity) (by nlinarith)).trans hy
    calc 1 / (4 * s) + K * s ^ 2 * (s / 4) =
        (s ^ 3)⁻¹ * (s ^ 2 / 4 + K * s ^ 2 * (s ^ 2 * s ^ 2) / 4) := by
          field_simp
      _ ≤ (s ^ 3)⁻¹ * (1 / 2) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = 1 / 2 * (s ^ 3)⁻¹ := by ring
  have hQ₂ : ∀ s ∈ Ioo 0 δ, |-w s ^ 2| * (1 / (4 * s)) + |2 * w s ^ 2 - 1| * (s / 4) ≤
      1 / 2 * s⁻¹ := by
    intro s hs
    obtain ⟨hs0, hs2, hx, hy, ha, hb, -, -⟩ := hS.facts hw hs
    refine coupling_le₂ ha hb (by positivity) (by positivity) ?_
    calc K * s ^ 2 * (1 / (4 * s)) + s / 4 = s⁻¹ * (K * s ^ 2 / 4 + s ^ 2 / 4) := by
          field_simp
      _ ≤ s⁻¹ * (1 / 2) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = 1 / 2 * s⁻¹ := by ring
  have hF₁ : ∀ s ∈ Ioo 0 δ, |(2 * w s ^ 2 - 1) * (s ^ 3)⁻¹ + -w s ^ 2 * 0| ≤ G * (s ^ 3)⁻¹ := by
    intro s hs
    obtain ⟨hs0, -, -, -, ha, -, -, -⟩ := hS.facts hw hs
    rw [mul_zero, add_zero, abs_mul, abs_of_pos (by positivity : 0 < (s ^ 3)⁻¹)]
    exact mul_le_mul_of_nonneg_right (ha.trans hG1) (by positivity)
  have hF₂ : ∀ s ∈ Ioo 0 δ, |-w s ^ 2 * (s ^ 3)⁻¹ + (2 * w s ^ 2 - 1) * 0| ≤ G * s⁻¹ := by
    intro s hs
    obtain ⟨hs0, -, -, -, -, hb, -, -⟩ := hS.facts hw hs
    rw [mul_zero, add_zero, abs_mul, abs_of_pos (by positivity : 0 < (s ^ 3)⁻¹)]
    calc |-w s ^ 2| * (s ^ 3)⁻¹ ≤ K * s ^ 2 * (s ^ 3)⁻¹ :=
          mul_le_mul_of_nonneg_right hb (by positivity)
      _ = K * s⁻¹ := by field_simp
      _ ≤ G * s⁻¹ := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  obtain ⟨p, p', q, q', hpq, hb⟩ := exists_perturbedEuler_column hT₁ hT₂
    (fun r hr ↦ by have := hr.1; positivity) (fun r hr ↦ by have := hr.1; positivity)
    (ContinuousOn.div continuousOn_const (by fun_prop) fun r hr ↦ by
      have := hr.1; positivity) (by fun_prop) (continuousOn_coeff_a hw)
    (continuousOn_coeff_b hw) (continuousOn_coeff_b hw) (continuousOn_coeff_a hw)
    (Y₁ := fun r ↦ (r ^ 3)⁻¹) (Y₁' := fun r ↦ -3 * (r ^ 4)⁻¹) (Y₂ := fun _ ↦ 0)
    (Y₂' := fun _ ↦ 0) euler_inv_cube zero_euler (ε := 1 / 2) (G := G) (by norm_num) le_rfl
    (by linarith) hQ₁ hQ₂ hF₁ hF₂
  have hb' : ∀ r ∈ Ioo 0 δ, |p r - (r ^ 3)⁻¹| ≤ G / r ∧ |q r - 0| ≤ G / r ∧
      |p' r - -3 * (r ^ 4)⁻¹| ≤ 3 * G / r ^ 2 ∧ |q' r - 0| ≤ 3 * G / r ^ 2 := by
    intro r hr
    obtain ⟨b1, b2, b3, b4⟩ := hb r hr
    obtain ⟨hr0, hr2, hx, -, -, -, -, -⟩ := hS.facts hw hr
    have hG0 : 0 ≤ G := by linarith
    refine ⟨b1.trans ?_, b3.trans ?_, b2.trans ?_, b4.trans ?_⟩
    · calc 2 * G * (1 / (4 * r)) = G / 2 / r := by field_simp; ring
        _ ≤ G / r := div_le_div_of_nonneg_right (by linarith) hr0.le
    · rw [le_div_iff₀ hr0]; nlinarith
    · calc 2 * G * (5 / (4 * r ^ 2)) = 5 * G / 2 / r ^ 2 := by field_simp; ring
        _ ≤ 3 * G / r ^ 2 := div_le_div_of_nonneg_right (by linarith) (by positivity)
    · rw [le_div_iff₀ (by positivity)]; nlinarith
  have hy : ∀ r ∈ Ioo 0 δ, |(r ^ 3)⁻¹| + |(0 : ℝ)| ≤ (r ^ 3)⁻¹ := fun r hr ↦ by
    simp [abs_of_pos (inv_pos.mpr (pow_pos hr.1 3))]
  have hy' : ∀ r ∈ Ioo 0 δ, |-3 * (r ^ 4)⁻¹| + |(0 : ℝ)| ≤ 3 * (r ^ 4)⁻¹ := fun r hr ↦ by
    rw [abs_mul, abs_of_pos (inv_pos.mpr (pow_pos hr.1 4))]; norm_num
  have hE : ∀ r ∈ Ioo 0 δ, (!₂[(r ^ 3)⁻¹ + 0, (r ^ 3)⁻¹ - 0] : ℝ²) = eulerBasis 1 3 r :=
    fun r _ ↦ by ext i; fin_cases i <;> simp [eulerBasis]
  have hE' : ∀ r ∈ Ioo 0 δ, (!₂[-3 * (r ^ 4)⁻¹ + 0, -3 * (r ^ 4)⁻¹ - 0] : ℝ²) =
      eulerBasisDeriv 1 3 r := fun r _ ↦ by
    ext i; fin_cases i <;> simp [eulerBasisDeriv] <;> ring
  obtain ⟨v, v', hv, hvb⟩ := finish_column hw hS hpq (e := fun r ↦ G / r)
    (e' := fun r ↦ 3 * G / r ^ 2) hb' hy hy' hE hE'
  refine ⟨8 * K + 4 * K * G + 24 * G, by positivity, v, v', hv, fun r hr ↦ ?_⟩
  obtain ⟨hr0, hr2, hx, hKx, -, -, -, -⟩ := hS.facts hw hr
  obtain ⟨h1, h2⟩ := hvb r hr
  have hKG : 0 ≤ K * G := by positivity
  refine ⟨h1.trans ?_, h2.trans ?_⟩
  · have e : 2 * K * r ^ 2 * (r ^ 3)⁻¹ + 8 * (G / r) = (2 * K + 8 * G) / r := by
      field_simp
    rw [e]
    exact div_le_div_of_nonneg_right (by nlinarith) hr0.le
  · have e : 2 * K * r * (r ^ 3)⁻¹ + 4 * K * r * (G / r) + 2 * K * r ^ 2 * (3 * (r ^ 4)⁻¹) +
        8 * (3 * G / r ^ 2) = (8 * K + 24 * G + 4 * (K * G) * r ^ 2) / r ^ 2 := by
      field_simp
      ring
    rw [e]
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    have : 4 * (K * G) * r ^ 2 ≤ 4 * (K * G) := by nlinarith
    linarith

/-- `r ↦ r⁻¹ log r` solves `A'' + (3/r)A' + A/r² = 0`. -/
private theorem euler_inv_log : ∀ r ∈ Ioo (0 : ℝ) δ,
    HasDerivAt (fun r : ℝ ↦ r⁻¹ * log r) ((fun r : ℝ ↦ (1 - log r) / r ^ 2) r) r ∧
      HasDerivAt (fun r : ℝ ↦ (1 - log r) / r ^ 2)
        (-(3 / r) * (fun r : ℝ ↦ (1 - log r) / r ^ 2) r +
          -1 / r ^ 2 * (fun r : ℝ ↦ r⁻¹ * log r) r) r := by
  intro r hr
  have hr0 := hr.1.ne'
  exact ⟨((hasDerivAt_inv hr0).mul (hasDerivAt_log hr0)).congr_deriv (by field_simp; ring),
    (((hasDerivAt_log hr0).const_sub (1 : ℝ)).div (hasDerivAt_pow 2 r)
      (pow_ne_zero 2 hr0)).congr_deriv (by field_simp; ring)⟩

/-- **Column 1** (the resonant one): `u ≈ r⁻¹ log r (1, −1)`, error `O(r |log r|)`, derivative
error `O(|log r|)`. -/
theorem column_one (hw : IsVortexProfile w) (hS : ColumnSetup w α K δ) :
    ∃ C, 0 ≤ C ∧ ∃ v v' : ℝ → ℝ², IsModeSolution w 1 1 (Ioi 0) 0 v v' ∧ ∀ r ∈ Ioo 0 δ,
      ‖v r - eulerBasis 1 1 r‖ ≤ C * r * |log r| ∧
        ‖v' r - eulerBasisDeriv 1 1 r‖ ≤ C * |log r| := by
  obtain ⟨T₁, T₁', hT₁⟩ := exists_originGreen_B δ
  obtain ⟨T₂, T₂', hT₂⟩ := exists_originGreen_E δ
  have hK := hS.nonneg
  set G := 1 + K with hG
  have hG1 : 1 ≤ G := by linarith
  have hG0 : 0 ≤ G := by linarith
  have hlog : ContinuousOn log (Ioo 0 δ) := continuousOn_log.mono fun r hr ↦ hr.1.ne'
  have hQ₁ : ∀ s ∈ Ioo 0 δ, |2 * w s ^ 2 - 1| * (s ^ 3 * (-log s + 1) / 12) +
      |-w s ^ 2| * (s * (-log s + 1) / 4) ≤ 1 / 2 * (s * -log s) := by
    intro s hs
    obtain ⟨hs0, hs2, hx, hy, ha, hb, hL, -⟩ := hS.facts hw hs
    have hL1 : 0 ≤ -log s + 1 := by linarith
    refine coupling_le₁ ha hb (div_nonneg (mul_nonneg (by positivity) hL1) (by norm_num))
      (div_nonneg (mul_nonneg hs0.le hL1) (by norm_num)) ?_
    have h1 : s ^ 2 / 12 + K * s ^ 2 / 4 ≤ 1 / 24 := by linarith
    calc s ^ 3 * (-log s + 1) / 12 + K * s ^ 2 * (s * (-log s + 1) / 4)
        = s * ((-log s + 1) * (s ^ 2 / 12 + K * s ^ 2 / 4)) := by ring
      _ ≤ s * (-log s / 2) := mul_le_mul_of_nonneg_left
          (by nlinarith [mul_le_mul_of_nonneg_left h1 hL1]) hs0.le
      _ = 1 / 2 * (s * -log s) := by ring
  have hQ₂ : ∀ s ∈ Ioo 0 δ, |-w s ^ 2| * (s ^ 3 * (-log s + 1) / 12) +
      |2 * w s ^ 2 - 1| * (s * (-log s + 1) / 4) ≤ 1 / 2 * (s⁻¹ * -log s) := by
    intro s hs
    obtain ⟨hs0, hs2, hx, hy, ha, hb, hL, -⟩ := hS.facts hw hs
    have hL1 : 0 ≤ -log s + 1 := by linarith
    refine coupling_le₂ ha hb (div_nonneg (mul_nonneg (by positivity) hL1) (by norm_num))
      (div_nonneg (mul_nonneg hs0.le hL1) (by norm_num)) ?_
    have hyx : K * s ^ 2 * (s ^ 2 * s ^ 2) ≤ 1 / 8 :=
      (mul_le_of_le_one_right (by positivity) (by nlinarith)).trans hy
    have h1 : K * s ^ 2 * (s ^ 2 * s ^ 2) / 12 + s ^ 2 / 4 ≤ 1 / 24 := by linarith
    calc K * s ^ 2 * (s ^ 3 * (-log s + 1) / 12) + s * (-log s + 1) / 4
        = s⁻¹ * ((-log s + 1) * (K * s ^ 2 * (s ^ 2 * s ^ 2) / 12 + s ^ 2 / 4)) := by
          field_simp
      _ ≤ s⁻¹ * (-log s / 2) := mul_le_mul_of_nonneg_left
          (by nlinarith [mul_le_mul_of_nonneg_left h1 hL1]) (by positivity)
      _ = 1 / 2 * (s⁻¹ * -log s) := by ring
  have hF₁ : ∀ s ∈ Ioo 0 δ, |(2 * w s ^ 2 - 1) * 0 + -w s ^ 2 * (s⁻¹ * log s)| ≤
      G * (s * -log s) := by
    intro s hs
    obtain ⟨hs0, hs2, -, -, -, hb, hL, -⟩ := hS.facts hw hs
    have hneg : log s < 0 := Real.log_neg hs0 (by linarith)
    rw [mul_zero, zero_add, abs_mul, abs_mul, abs_of_pos (inv_pos.mpr hs0), abs_of_neg hneg]
    calc |-w s ^ 2| * (s⁻¹ * -log s) ≤ K * s ^ 2 * (s⁻¹ * -log s) :=
          mul_le_mul_of_nonneg_right hb (mul_nonneg (by positivity) (by linarith))
      _ = K * (s * -log s) := by field_simp
      _ ≤ G * (s * -log s) :=
          mul_le_mul_of_nonneg_right (by linarith) (mul_nonneg hs0.le (by linarith))
  have hF₂ : ∀ s ∈ Ioo 0 δ, |-w s ^ 2 * 0 + (2 * w s ^ 2 - 1) * (s⁻¹ * log s)| ≤
      G * (s⁻¹ * -log s) := by
    intro s hs
    obtain ⟨hs0, hs2, -, -, ha, -, hL, -⟩ := hS.facts hw hs
    have hneg : log s < 0 := Real.log_neg hs0 (by linarith)
    rw [mul_zero, zero_add, abs_mul, abs_mul, abs_of_pos (inv_pos.mpr hs0), abs_of_neg hneg]
    exact mul_le_mul_of_nonneg_right (ha.trans hG1) (mul_nonneg (by positivity) (by linarith))
  have hω₁ : ∀ r ∈ Ioo 0 δ, 0 < r ^ 3 * (-log r + 1) / 12 := fun r hr ↦ by
    obtain ⟨hr0, -, -, -, -, -, hL, -⟩ := hS.facts hw hr
    exact div_pos (mul_pos (by positivity) (by linarith)) (by norm_num)
  have hω₂ : ∀ r ∈ Ioo 0 δ, 0 < r * (-log r + 1) / 4 := fun r hr ↦ by
    obtain ⟨hr0, -, -, -, -, -, hL, -⟩ := hS.facts hw hr
    exact div_pos (mul_pos hr0 (by linarith)) (by norm_num)
  obtain ⟨p, p', q, q', hpq, hb⟩ := exists_perturbedEuler_column hT₁ hT₂ hω₁ hω₂
    (by fun_prop) (by fun_prop) (continuousOn_coeff_a hw) (continuousOn_coeff_b hw)
    (continuousOn_coeff_b hw) (continuousOn_coeff_a hw)
    (Y₁ := fun _ ↦ 0) (Y₁' := fun _ ↦ 0) (Y₂ := fun r ↦ r⁻¹ * log r)
    (Y₂' := fun r ↦ (1 - log r) / r ^ 2) zero_euler euler_inv_log (ε := 1 / 2) (G := G)
    (by norm_num) le_rfl hG0 hQ₁ hQ₂ hF₁ hF₂
  have hb' : ∀ r ∈ Ioo 0 δ, |p r - 0| ≤ G * r * (-log r + 1) ∧
      |q r - r⁻¹ * log r| ≤ G * r * (-log r + 1) ∧ |p' r - 0| ≤ 2 * G * (-log r + 1) ∧
      |q' r - (1 - log r) / r ^ 2| ≤ 2 * G * (-log r + 1) := by
    intro r hr
    obtain ⟨b1, b2, b3, b4⟩ := hb r hr
    obtain ⟨hr0, hr2, hx, -, -, -, hL, -⟩ := hS.facts hw hr
    have hGL : 0 ≤ G * (-log r + 1) := mul_nonneg hG0 (by linarith)
    have h3 : r ^ 3 ≤ r := by nlinarith [pow_pos hr0 2]
    have h2 : r ^ 2 ≤ 1 := by nlinarith
    refine ⟨b1.trans ?_, b3.trans ?_, b2.trans ?_, b4.trans ?_⟩
    · nlinarith [mul_le_mul_of_nonneg_left h3 hGL, mul_nonneg hGL (pow_pos hr0 3).le]
    · nlinarith [mul_nonneg hGL hr0.le]
    · nlinarith [mul_le_mul_of_nonneg_left h2 hGL, mul_nonneg hGL (pow_pos hr0 2).le]
    · nlinarith
  have hy : ∀ r ∈ Ioo 0 δ, |(0 : ℝ)| + |r⁻¹ * log r| ≤ r⁻¹ * -log r := fun r hr ↦ by
    have hneg : log r < 0 := Real.log_neg hr.1 (by linarith [hr.2, hS.le_half])
    rw [abs_zero, zero_add, abs_mul, abs_of_pos (inv_pos.mpr hr.1), abs_of_neg hneg]
  have hy' : ∀ r ∈ Ioo 0 δ, |(0 : ℝ)| + |(1 - log r) / r ^ 2| ≤ (1 - log r) / r ^ 2 :=
    fun r hr ↦ by
      have hneg : log r < 0 := Real.log_neg hr.1 (by linarith [hr.2, hS.le_half])
      rw [abs_zero, zero_add, abs_of_pos (div_pos (by linarith) (pow_pos hr.1 2))]
  have hE : ∀ r ∈ Ioo 0 δ, (!₂[0 + r⁻¹ * log r, 0 - r⁻¹ * log r] : ℝ²) = eulerBasis 1 1 r :=
    fun r _ ↦ by ext i; fin_cases i <;> simp [eulerBasis]
  have hE' : ∀ r ∈ Ioo 0 δ, (!₂[0 + (1 - log r) / r ^ 2, 0 - (1 - log r) / r ^ 2] : ℝ²) =
      eulerBasisDeriv 1 1 r := fun r _ ↦ by
    ext i; fin_cases i <;> simp [eulerBasisDeriv]
  obtain ⟨v, v', hv, hvb⟩ := finish_column hw hS hpq (e := fun r ↦ G * r * (-log r + 1))
    (e' := fun r ↦ 2 * G * (-log r + 1)) hb' hy hy' hE hE'
  refine ⟨8 * K + 12 * K * G + 48 * G, by positivity, v, v', hv, fun r hr ↦ ?_⟩
  obtain ⟨hr0, hr2, hx, hKx, -, -, hL, -⟩ := hS.facts hw hr
  obtain ⟨h1, h2⟩ := hvb r hr
  have hneg : log r < 0 := Real.log_neg hr0 (by linarith)
  have hKG : 0 ≤ K * G := by positivity
  have hL3 : -log r + 1 ≤ 3 * -log r := by linarith
  have hrL : 0 ≤ r * -log r := mul_nonneg hr0.le (by linarith)
  rw [abs_of_neg hneg]
  refine ⟨h1.trans ?_, h2.trans ?_⟩
  · have e : 2 * K * r ^ 2 * (r⁻¹ * -log r) = 2 * K * (r * -log r) := by
      field_simp
    rw [e]
    nlinarith [mul_le_mul_of_nonneg_left hL3 (mul_nonneg hG0 hr0.le), mul_nonneg hKG hrL,
      mul_nonneg hK hrL]
  · have e1 : 2 * K * r * (r⁻¹ * -log r) = 2 * K * -log r := by
      field_simp
    have e2 : 2 * K * r ^ 2 * ((1 - log r) / r ^ 2) = 2 * K * (1 - log r) := by
      field_simp
    have e3 : 4 * K * r * (G * r * (-log r + 1)) = 4 * (K * G * (-log r + 1)) * r ^ 2 := by ring
    rw [e1, e2, e3]
    have hKGL : 0 ≤ K * G * (-log r + 1) := mul_nonneg hKG (by linarith)
    have hr21 : r ^ 2 ≤ 1 := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_left hr21 hKGL, mul_le_mul_of_nonneg_left hL3 hKG,
      mul_le_mul_of_nonneg_left hL3 hK, mul_le_mul_of_nonneg_left hL3 hG0]

end GLSolvability.ModeOneOrigin
