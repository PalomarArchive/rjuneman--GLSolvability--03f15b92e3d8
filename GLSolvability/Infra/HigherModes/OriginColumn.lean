/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
import GLSolvability.Infra.HigherModes.OriginWeights
import GLSolvability.Infra.ModeSystem.OriginGauge

/-!
# One column of the modes `k ≥ 2` near the origin

Node H1 of `BLUEPRINT.md` (Lemma 4.5 of the paper with erratum E-2).

A generic column: given Green operators for the two Euler operators of the gauge system
(`c₁ = k² + 2k` on `p`, `c₂ = k² − 2k` on `q`) with input weights `s^{m₁}`, `s^{m₂}`
(`|m₁ − m₂| ≤ 2`) and output weights `ω ≤ r^{m+2} Λ`, `ω' ≤ D r^{m+1}`, and a leading term
`(Y₁, Y₂)` of size `r^y` (`y ≤ m₁, m₂`) whose residual is `(1 + K) s^{mᵢ}`-small, there is a
solution of the mode-`k` system (type 1) on `(0, ∞)` with `‖φ − E‖ ≤ C r^{y+2} Λ` and
`‖φ' − E'‖ ≤ C r^{y+1}` on `(0, δ)`, `E = (Y₁ + Y₂, Y₁ − Y₂)`. `Λ = 1` except for the resonant
column of erratum E-2 (`Λ = −log r`).

## Main results

* `HSetup`, `exists_hSetup`
* `column_of`
-/

open Set Filter Topology Real MeasureTheory

namespace GLSolvability.HigherModeOrigin

open OriginEuler

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

variable {w : ℝ → ℝ} {α K δ : ℝ}

/-- The common setup of the columns: gauge bounds on `(0, δ)`, `δ ≤ 1/8`, `δ (1 + K) ≤ 1/8`. -/
structure HSetup (w : ℝ → ℝ) (α K δ : ℝ) : Prop where
  pos : 0 < δ
  le : δ ≤ 1 / 8
  nonneg : 0 ≤ K
  small : δ * (1 + K) ≤ 1 / 8
  bounds : ∀ r ∈ Ioo 0 δ, |gauge α w r - 1| ≤ K * r ^ 2 ∧ |gaugeDeriv α w r| ≤ K * r ∧
    |gauge α w r| ≤ 2 ∧ w r ^ 2 ≤ K * r ^ 2

/-- A sufficiently small common interval for the columns. -/
theorem exists_hSetup (hw : IsVortexProfile w) : ∃ α K δ, HSetup w α K δ := by
  obtain ⟨α, -, ρ, hρ, K, hK, hb⟩ := exists_gauge_bounds hw
  set δ := min ρ (1 / (8 * (1 + K))) with hδ
  have hδρ : δ ≤ ρ := min_le_left _ _
  have hδK : δ ≤ 1 / (8 * (1 + K)) := min_le_right _ _
  have hδ0 : 0 < δ := lt_min hρ.1 (by positivity)
  have h1 : δ * (1 + K) ≤ 1 / 8 := by
    rw [le_div_iff₀ (by positivity)] at hδK
    linarith
  refine ⟨α, K, δ, hδ0, ?_, hK, h1, fun r hr ↦ hb r ⟨hr.1, hr.2.trans_le hδρ⟩⟩
  nlinarith

/-- Pointwise facts on `(0, δ)`. -/
theorem HSetup.facts (hS : HSetup w α K δ) (hw : IsVortexProfile w) {s : ℝ}
    (hs : s ∈ Ioo 0 δ) :
    0 < s ∧ s ≤ 1 / 8 ∧ K * s ≤ 1 / 8 ∧ |2 * w s ^ 2 - 1| ≤ 1 ∧ |-w s ^ 2| ≤ K * s ^ 2 ∧
      2 ≤ -log s ∧ s * -log s ≤ 1 := by
  have hs0 := hs.1
  have hs8 : s ≤ 1 / 8 := hs.2.le.trans hS.le
  have hK := hS.nonneg
  have hw0 := hw.pos hs0
  have hw1 := hw.lt_one hs0
  refine ⟨hs0, hs8, ?_, ?_, ?_, ?_, ?_⟩
  · have : s * (1 + K) ≤ 1 / 8 :=
      (mul_le_mul_of_nonneg_right hs.2.le (by linarith)).trans hS.small
    nlinarith
  · have : 0 < w s ^ 2 := by positivity
    have : w s ^ 2 < 1 := by nlinarith
    rw [abs_le]; constructor <;> linarith
  · rw [abs_neg, abs_of_nonneg (sq_nonneg _)]; exact (hS.bounds s hs).2.2.2
  · have h1 : log s ≤ log (1 / 8) := Real.log_le_log hs0 hs8
    rw [one_div, Real.log_inv] at h1
    have h8 : log 8 = 3 * log 2 := by
      rw [show (8 : ℝ) = 2 ^ 3 by norm_num, Real.log_pow]; norm_num
    have := Real.log_two_gt_d9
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

/-- `r^{j+2} = r^j r²`. -/
theorem zpow_add_two {r : ℝ} (hr : r ≠ 0) (j : ℤ) : r ^ (j + 2) = r ^ j * r ^ 2 := by
  rw [zpow_add₀ hr, zpow_ofNat]

/-- `r^{j+1} = r^j r`. -/
private theorem zpow_add_one' {r : ℝ} (hr : r ≠ 0) (j : ℤ) : r ^ (j + 1) = r ^ j * r := by
  rw [zpow_add₀ hr, zpow_one]

/-- `r^l ≤ r^j` for `j ≤ l` and `0 < r ≤ 1`. -/
theorem zpow_le_of_le {r : ℝ} (hr : 0 < r) (hr1 : r ≤ 1) {j l : ℤ} (h : j ≤ l) :
    r ^ l ≤ r ^ j :=
  zpow_le_zpow_right_of_le_one₀ hr hr1 h

/-- **A generic column** near `0` (H1). -/
theorem column_of (hw : IsVortexProfile w) (hS : HSetup w α K δ) {k : ℕ}
    {m₁ m₂ y : ℤ} (hm₁ : m₁ ≤ m₂ + 2) (hm₂ : m₂ ≤ m₁ + 2) (hy₁ : y ≤ m₁) (hy₂ : y ≤ m₂)
    {T₁ T₁' T₂ T₂' : (ℝ → ℝ) → ℝ → ℝ} {ω₁ ω₁' ω₂ ω₂' Λ : ℝ → ℝ} {D : ℝ} (hD : 0 ≤ D)
    (hT₁ : OriginGreen δ ((k : ℝ) ^ 2 + 2 * k) T₁ T₁' (fun s ↦ s ^ m₁) ω₁ ω₁')
    (hT₂ : OriginGreen δ ((k : ℝ) ^ 2 - 2 * k) T₂ T₂' (fun s ↦ s ^ m₂) ω₂ ω₂')
    (hω₁c : ContinuousOn ω₁ (Ioo 0 δ)) (hω₂c : ContinuousOn ω₂ (Ioo 0 δ))
    (hω : ∀ r ∈ Ioo 0 δ, 0 < ω₁ r ∧ 0 < ω₂ r ∧ ω₁ r ≤ r ^ (m₁ + 2) * Λ r ∧
      ω₂ r ≤ r ^ (m₂ + 2) * Λ r ∧ ω₁' r ≤ D * r ^ (m₁ + 1) ∧ ω₂' r ≤ D * r ^ (m₂ + 1))
    (hΛ : ∀ r ∈ Ioo 0 δ, 1 ≤ Λ r ∧ r * Λ r ≤ 2)
    {Y₁ Y₁' Y₂ Y₂' : ℝ → ℝ}
    (hY₁ : ∀ r ∈ Ioo 0 δ, HasDerivAt Y₁ (Y₁' r) r ∧
      HasDerivAt Y₁' (-(3 / r) * Y₁' r + ((k : ℝ) ^ 2 + 2 * k) / r ^ 2 * Y₁ r) r)
    (hY₂ : ∀ r ∈ Ioo 0 δ, HasDerivAt Y₂ (Y₂' r) r ∧
      HasDerivAt Y₂' (-(3 / r) * Y₂' r + ((k : ℝ) ^ 2 - 2 * k) / r ^ 2 * Y₂ r) r)
    (hY : ∀ r ∈ Ioo 0 δ, |Y₁ r| + |Y₂ r| ≤ r ^ y ∧ |Y₁' r| + |Y₂' r| ≤ D * r ^ (y - 1))
    (hF : ∀ s ∈ Ioo 0 δ, |(2 * w s ^ 2 - 1) * Y₁ s + -w s ^ 2 * Y₂ s| ≤ (1 + K) * s ^ m₁ ∧
      |-w s ^ 2 * Y₁ s + (2 * w s ^ 2 - 1) * Y₂ s| ≤ (1 + K) * s ^ m₂)
    {E E' : ℝ → ℝ²}
    (hE : ∀ r ∈ Ioo 0 δ, (!₂[Y₁ r + Y₂ r, Y₁ r - Y₂ r] : ℝ²) = E r)
    (hE' : ∀ r ∈ Ioo 0 δ, (!₂[Y₁' r + Y₂' r, Y₁' r - Y₂' r] : ℝ²) = E' r) :
    ∃ C, 0 ≤ C ∧ ∃ v v' : ℝ → ℝ², IsModeSolution w k 1 (Ioi 0) 0 v v' ∧ ∀ r ∈ Ioo 0 δ,
      ‖v r - E r‖ ≤ C * (r ^ (y + 2) * Λ r) ∧ ‖v' r - E' r‖ ≤ C * r ^ (y + 1) := by
  have hK := hS.nonneg
  set G := 1 + K with hG
  have hG0 : 0 ≤ G := by linarith
  -- the contraction
  have hQ₁ : ∀ s ∈ Ioo 0 δ, |2 * w s ^ 2 - 1| * ω₁ s + |-w s ^ 2| * ω₂ s ≤ 1 / 2 * s ^ m₁ := by
    intro s hs
    obtain ⟨hs0, hs8, hKs, ha, hb, -, -⟩ := hS.facts hw hs
    obtain ⟨h1, h2, h3, h4, -, -⟩ := hω s hs
    obtain ⟨hΛ1, hΛ2⟩ := hΛ s hs
    have hm : s ^ (m₂ + 2) ≤ s ^ m₁ := zpow_le_of_le hs0 (by linarith) hm₁
    have hp : 0 < s ^ m₁ := zpow_pos hs0 _
    have e1 : s ^ (m₁ + 2) * Λ s = s ^ m₁ * (s * (s * Λ s)) := by
      rw [zpow_add_two hs0.ne']; ring
    have hΛ0 : 0 ≤ Λ s := by linarith
    have t1 : |2 * w s ^ 2 - 1| * ω₁ s ≤ s ^ m₁ * (1 / 4) := by
      calc |2 * w s ^ 2 - 1| * ω₁ s ≤ 1 * (s ^ (m₁ + 2) * Λ s) :=
            mul_le_mul ha h3 h1.le zero_le_one
        _ = s ^ m₁ * (s * (s * Λ s)) := by rw [one_mul, e1]
        _ ≤ s ^ m₁ * (1 / 4) :=
            mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left hΛ2 hs0.le).trans
              (by linarith)) hp.le
    have t2 : |-w s ^ 2| * ω₂ s ≤ s ^ m₁ * (1 / 4) := by
      calc |-w s ^ 2| * ω₂ s ≤ K * s ^ 2 * (s ^ (m₂ + 2) * Λ s) :=
            mul_le_mul hb h4 h2.le (by positivity)
        _ ≤ K * s ^ 2 * (s ^ m₁ * Λ s) := by gcongr
        _ = s ^ m₁ * ((K * s) * (s * Λ s)) := by ring
        _ ≤ s ^ m₁ * (1 / 4) :=
            mul_le_mul_of_nonneg_left ((mul_le_mul hKs hΛ2 (by positivity)
              (by norm_num)).trans (by norm_num)) hp.le
    linarith
  have hQ₂ : ∀ s ∈ Ioo 0 δ, |-w s ^ 2| * ω₁ s + |2 * w s ^ 2 - 1| * ω₂ s ≤ 1 / 2 * s ^ m₂ := by
    intro s hs
    obtain ⟨hs0, hs8, hKs, ha, hb, -, -⟩ := hS.facts hw hs
    obtain ⟨h1, h2, h3, h4, -, -⟩ := hω s hs
    obtain ⟨hΛ1, hΛ2⟩ := hΛ s hs
    have hm : s ^ (m₁ + 2) ≤ s ^ m₂ := zpow_le_of_le hs0 (by linarith) hm₂
    have hp : 0 < s ^ m₂ := zpow_pos hs0 _
    have e1 : s ^ (m₂ + 2) * Λ s = s ^ m₂ * (s * (s * Λ s)) := by
      rw [zpow_add_two hs0.ne']; ring
    have hΛ0 : 0 ≤ Λ s := by linarith
    have t1 : |2 * w s ^ 2 - 1| * ω₂ s ≤ s ^ m₂ * (1 / 4) := by
      calc |2 * w s ^ 2 - 1| * ω₂ s ≤ 1 * (s ^ (m₂ + 2) * Λ s) :=
            mul_le_mul ha h4 h2.le zero_le_one
        _ = s ^ m₂ * (s * (s * Λ s)) := by rw [one_mul, e1]
        _ ≤ s ^ m₂ * (1 / 4) :=
            mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left hΛ2 hs0.le).trans
              (by linarith)) hp.le
    have t2 : |-w s ^ 2| * ω₁ s ≤ s ^ m₂ * (1 / 4) := by
      calc |-w s ^ 2| * ω₁ s ≤ K * s ^ 2 * (s ^ (m₁ + 2) * Λ s) :=
            mul_le_mul hb h3 h1.le (by positivity)
        _ ≤ K * s ^ 2 * (s ^ m₂ * Λ s) := by gcongr
        _ = s ^ m₂ * ((K * s) * (s * Λ s)) := by ring
        _ ≤ s ^ m₂ * (1 / 4) :=
            mul_le_mul_of_nonneg_left ((mul_le_mul hKs hΛ2 (by positivity)
              (by norm_num)).trans (by norm_num)) hp.le
    linarith
  obtain ⟨p, p', q, q', hpq, hb⟩ := exists_perturbedEuler_column hT₁ hT₂
    (fun r hr ↦ (hω r hr).1) (fun r hr ↦ (hω r hr).2.1) hω₁c hω₂c (continuousOn_coeff_a hw)
    (continuousOn_coeff_b hw) (continuousOn_coeff_b hw) (continuousOn_coeff_a hw) hY₁ hY₂
    (ε := 1 / 2) (G := G) (by norm_num) le_rfl hG0 hQ₁ hQ₂ (fun s hs ↦ (hF s hs).1)
    (fun s hs ↦ (hF s hs).2)
  -- the gauge
  have hm := isModeSolution_gauge hw α (k := k) hpq
  obtain ⟨v, v', hv, he, he'⟩ := hw.exists_isModeSolution_extend isOpen_Ioi ordConnected_Ioi
    subset_rfl continuous_zero.continuousOn isOpen_Ioo ordConnected_Ioo (fun r hr ↦ hr.1)
    (nonempty_Ioo.mpr hS.pos) hm
  refine ⟨2 * K + 16 * G + 8 * K * G + 2 * K * D + 16 * G * D, by positivity, v, v', hv,
    fun r hr ↦ ?_⟩
  rw [← he hr, ← he' hr, ← hE r hr, ← hE' r hr]
  obtain ⟨hr0, hr8, hKr, -, -, -, -⟩ := hS.facts hw hr
  have hr1 : r ≤ 1 := by linarith
  obtain ⟨g1, g2, g3, -⟩ := hS.bounds r hr
  obtain ⟨b1, b2, b3, b4⟩ := hb r hr
  obtain ⟨-, -, w1, w2, w1', w2'⟩ := hω r hr
  obtain ⟨hΛ1, hΛ2⟩ := hΛ r hr
  obtain ⟨hy, hy'⟩ := hY r hr
  have hΛ0 : 0 ≤ Λ r := by linarith
  have hpy : 0 < r ^ y := zpow_pos hr0 _
  have hpy1 : 0 < r ^ (y + 1) := zpow_pos hr0 _
  set e : ℝ := 2 * G * (r ^ (y + 2) * Λ r) with he_def
  set e' : ℝ := 2 * G * (D * r ^ (y + 1)) with he'_def
  have hmon : ∀ {j : ℤ}, y ≤ j → r ^ (j + 2) * Λ r ≤ r ^ (y + 2) * Λ r := fun h ↦
    mul_le_mul_of_nonneg_right (zpow_le_of_le hr0 hr1 (by linarith)) hΛ0
  have hmon' : ∀ {j : ℤ}, y ≤ j → D * r ^ (j + 1) ≤ D * r ^ (y + 1) := fun h ↦
    mul_le_mul_of_nonneg_left (zpow_le_of_le hr0 hr1 (by linarith)) hD
  have c1 : |p r - Y₁ r| ≤ e := b1.trans (mul_le_mul_of_nonneg_left (w1.trans (hmon hy₁))
    (by positivity))
  have c2 : |q r - Y₂ r| ≤ e := b3.trans (mul_le_mul_of_nonneg_left (w2.trans (hmon hy₂))
    (by positivity))
  have c3 : |p' r - Y₁' r| ≤ e' := b2.trans (mul_le_mul_of_nonneg_left (w1'.trans (hmon' hy₁))
    (by positivity))
  have c4 : |q' r - Y₂' r| ≤ e' := b4.trans (mul_le_mul_of_nonneg_left (w2'.trans (hmon' hy₂))
    (by positivity))
  obtain ⟨d1, d2⟩ := gauge_pair_bounds hK hr0.le g1 g2 g3 c1 c2 c3 c4
  have ey2 : r ^ (y + 2) = r ^ y * r ^ 2 := zpow_add_two hr0.ne' y
  have ey1 : r ^ (y + 1) = r ^ y * r := zpow_add_one' hr0.ne' y
  have eym : r ^ (y + 1) = r ^ (y - 1) * r ^ 2 := by
    rw [← zpow_ofNat, ← zpow_add₀ hr0.ne']; congr 1; ring
  refine ⟨d1.trans ?_, d2.trans ?_⟩
  · -- `2K r² |Y| + 8 e ≤ C r^{y+2} Λ`
    have h1 : 2 * K * r ^ 2 * (|Y₁ r| + |Y₂ r|) ≤ 2 * K * (r ^ (y + 2) * Λ r) := by
      rw [ey2]
      have : r ^ y * r ^ 2 ≤ r ^ y * r ^ 2 * Λ r := le_mul_of_one_le_right (by positivity) hΛ1
      calc 2 * K * r ^ 2 * (|Y₁ r| + |Y₂ r|) ≤ 2 * K * r ^ 2 * r ^ y :=
            mul_le_mul_of_nonneg_left hy (by positivity)
        _ ≤ 2 * K * (r ^ y * r ^ 2 * Λ r) := by nlinarith [mul_nonneg hK (sq_nonneg r)]
    set X := r ^ (y + 2) * Λ r with hX_def
    have hX : 0 ≤ X := by positivity
    have e8 : 8 * e = 16 * G * X := by rw [he_def]; ring
    have eC : (2 * K + 16 * G + 8 * K * G + 2 * K * D + 16 * G * D) * X =
        2 * K * X + 16 * G * X + (8 * (K * G * X) + 2 * (K * D * X) + 16 * (G * D * X)) := by
      ring
    have hp1 : 0 ≤ K * G * X := by positivity
    have hp2 : 0 ≤ K * D * X := by positivity
    have hp3 : 0 ≤ G * D * X := by positivity
    rw [eC, e8]
    linarith
  · -- derivative
    have h1 : 2 * K * r * (|Y₁ r| + |Y₂ r|) ≤ 2 * K * r ^ (y + 1) := by
      rw [ey1]
      calc 2 * K * r * (|Y₁ r| + |Y₂ r|) ≤ 2 * K * r * r ^ y :=
            mul_le_mul_of_nonneg_left hy (by positivity)
        _ = 2 * K * (r ^ y * r) := by ring
    have h2 : 4 * K * r * e ≤ 8 * K * G * r ^ (y + 1) := by
      rw [he_def, ey2, ey1]
      have h11 : r * (r * Λ r) ≤ 1 :=
        (mul_le_mul_of_nonneg_left hΛ2 hr0.le).trans (by linarith)
      have hKG : 0 ≤ K * G * r ^ y := by positivity
      calc 4 * K * r * (2 * G * (r ^ y * r ^ 2 * Λ r)) =
          8 * (K * G * r ^ y) * r * (r * (r * Λ r)) := by ring
        _ ≤ 8 * (K * G * r ^ y) * r * 1 :=
            mul_le_mul_of_nonneg_left h11 (by positivity)
        _ = 8 * K * G * (r ^ y * r) := by ring
    have h3 : 2 * K * r ^ 2 * (|Y₁' r| + |Y₂' r|) ≤ 2 * K * D * r ^ (y + 1) := by
      rw [eym]
      calc 2 * K * r ^ 2 * (|Y₁' r| + |Y₂' r|) ≤ 2 * K * r ^ 2 * (D * r ^ (y - 1)) :=
            mul_le_mul_of_nonneg_left hy' (by positivity)
        _ = 2 * K * D * (r ^ (y - 1) * r ^ 2) := by ring
    have h4 : 8 * e' = 16 * G * D * r ^ (y + 1) := by rw [he'_def]; ring
    set X := r ^ (y + 1) with hX_def
    have hX : 0 ≤ X := hpy1.le
    have eC : (2 * K + 16 * G + 8 * K * G + 2 * K * D + 16 * G * D) * X =
        2 * K * X + 8 * K * G * X + 2 * K * D * X + 16 * G * D * X + 16 * (G * X) := by ring
    have hp1 : 0 ≤ G * X := by positivity
    rw [eC]
    linarith

end GLSolvability.HigherModeOrigin
