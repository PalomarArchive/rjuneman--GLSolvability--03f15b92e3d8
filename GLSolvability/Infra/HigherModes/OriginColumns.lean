/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
import GLSolvability.Infra.HigherModes.OriginColumn
import GLSolvability.Infra.ModeSystem.Euler

/-!
# The four columns of the modes `k ≥ 2` near the origin

Node H1 of `BLUEPRINT.md` (Lemma 4.5 of the paper with erratum E-2).

The weights of the four columns (`p`: Green of `c₁ = k² + 2k`, `q`: Green of `c₂ = k² − 2k`, each
`(A = r^a, ν = s^m)`; all away from resonance except the starred one):

| column | leading term | `p` | `q` | envelope |
|---|---|---|---|---|
| 0 | `r^{−k}(1, −1)` | `(r^k, s^{1−k})` | `(r^{−k}, s^{−k})`; `k = 2`: `(1, s⁻²)*` | `r^{2−k}`* |
| 1 | `r^{k−2}(1, −1)` | `(r^k, s^k)` | `(r^{k−2}, s^{k−2})` | `r^k` |
| 2 | `r^k(1, 1)` | `(r^k, s^k)` | `(r^{k−2}, s^k)` | `r^{k+2}` |
| 3 | `r^{−k−2}(1, 1)` | `(r^k, s^{−k−2})` | `(r^{k−2}, s^{−k−1})` | `r^{−k}` |

(*) At `k = 2` the `q` Green operator is the logarithmic one and the envelope is `|log r|`.

The input weight of the non-leading direction is chosen one or two powers below what the residual
needs, so as to avoid the resonances (e.g. `s^{1−k}` rather than `s^{2−k}` in column 0, and
`s^{−k−1}` rather than `s^{−k}` in column 3, which would be resonant at `k = 2`).

## Main results

* `column_zero`, `column_one`, `column_two`, `column_three`
-/

open Set Filter Topology Real MeasureTheory

namespace GLSolvability.HigherModeOrigin

open OriginEuler

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

variable {w : ℝ → ℝ} {α K δ : ℝ}

/-- `r ↦ r^a` with derivative `κ r^b`, `κ = a`, `b = a − 1`, solves the Euler equation of
`c = a² + 2a` on `(0, δ)`. -/
private theorem zpow_euler_of (a b : ℤ) (hb : b = a - 1) {κ c : ℝ} (hκ : κ = a)
    (hc : c = (a : ℝ) ^ 2 + 2 * a) : ∀ r ∈ Ioo (0 : ℝ) δ,
    HasDerivAt (fun r : ℝ ↦ r ^ a) (κ * r ^ b) r ∧
      HasDerivAt (fun r : ℝ ↦ κ * r ^ b) (-(3 / r) * (κ * r ^ b) + c / r ^ 2 * r ^ a) r := by
  subst hb hκ
  exact fun r hr ↦ zpow_euler a hc hr.1

/-- The zero function solves every Euler equation. (Copied from the private
`ModeOneOrigin.zero_euler`.) -/
private theorem zero_euler {c : ℝ} : ∀ r ∈ Ioo (0 : ℝ) δ, HasDerivAt (fun _ : ℝ ↦ (0 : ℝ))
    ((fun _ : ℝ ↦ (0 : ℝ)) r) r ∧ HasDerivAt (fun _ : ℝ ↦ (0 : ℝ))
      (-(3 / r) * (fun _ : ℝ ↦ (0 : ℝ)) r + c / r ^ 2 * (fun _ : ℝ ↦ (0 : ℝ)) r) r :=
  fun r _ ↦ ⟨hasDerivAt_const r 0, (hasDerivAt_const r (0 : ℝ)).congr_deriv (by ring)⟩

/-- `(|a| + 1) r^j ≤ (k + 3) r^j` for `|a| ≤ k + 2`. -/
private theorem weight_le {k : ℕ} {a : ℤ} (ha : -(k : ℤ) - 2 ≤ a ∧ a ≤ k + 2) {r : ℝ} (hr : 0 < r)
    (j : ℤ) : (|(a : ℝ)| + 1) * r ^ j ≤ ((k : ℝ) + 3) * r ^ j := by
  refine mul_le_mul_of_nonneg_right ?_ (zpow_pos hr j).le
  have h1 : (-(k : ℝ) - 2) ≤ a := by exact_mod_cast ha.1
  have h2 : (a : ℝ) ≤ k + 2 := by exact_mod_cast ha.2
  have := abs_le.mpr ⟨by linarith, h2⟩
  linarith

private theorem continuousOn_zpow_Ioo (j : ℤ) : ContinuousOn (fun r : ℝ ↦ r ^ j) (Ioo 0 δ) :=
  (continuousOn_zpow₀ j).mono fun _ hr ↦ ne_of_gt hr.1

/-- `|−w² Y| ≤ K s^{j}` from `|Y| = s^{j−2}`. -/
private theorem abs_coeff_b_mul_le {b y K s : ℝ} {j : ℤ} (hs : 0 < s) (hb : |b| ≤ K * s ^ 2)
    (hy : |y| = s ^ (j - 2)) : |b * y| ≤ K * s ^ j := by
  rw [abs_mul, hy]
  calc |b| * s ^ (j - 2) ≤ K * s ^ 2 * s ^ (j - 2) :=
        mul_le_mul_of_nonneg_right hb (zpow_pos hs _).le
    _ = K * s ^ j := by
        rw [mul_assoc, ← zpow_ofNat, zpow_mul_zpow_eq hs.ne' (by ring)]

/-! ### Column 0 -/

/-- **Column 0**, given the Green operator of the `q` direction: `u ≈ r^{−k}(1, −1)`. -/
private theorem column_zero_aux (hw : IsVortexProfile w) (hS : HSetup w α K δ) {k : ℕ} (hk : 2 ≤ k)
    {T₂ T₂' : (ℝ → ℝ) → ℝ → ℝ} {ω₂ ω₂' Λ : ℝ → ℝ}
    (hT₂ : OriginGreen δ ((k : ℝ) ^ 2 - 2 * k) T₂ T₂' (fun s ↦ s ^ (-(k : ℤ))) ω₂ ω₂')
    (hω₂c : ContinuousOn ω₂ (Ioo 0 δ))
    (hω₂ : ∀ r ∈ Ioo 0 δ, 0 < ω₂ r ∧ ω₂ r ≤ r ^ (-(k : ℤ) + 2) * Λ r ∧
      ω₂' r ≤ ((k : ℝ) + 3) * r ^ (-(k : ℤ) + 1))
    (hΛ : ∀ r ∈ Ioo 0 δ, 1 ≤ Λ r ∧ r * Λ r ≤ 2) :
    ∃ C, 0 ≤ C ∧ ∃ v v' : ℝ → ℝ², IsModeSolution w k 1 (Ioi 0) 0 v v' ∧ ∀ r ∈ Ioo 0 δ,
      ‖v r - eulerBasis k 0 r‖ ≤ C * (r ^ (2 - (k : ℤ)) * Λ r) ∧
        ‖v' r - eulerBasisDeriv k 0 r‖ ≤ C * r ^ (1 - (k : ℤ)) := by
  obtain ⟨T₁, T₁', hT₁⟩ := exists_originGreen_zpow δ (c := (k : ℝ) ^ 2 + 2 * k) (k : ℤ)
    (1 - (k : ℤ)) (by push_cast; ring) (by omega) (by omega)
  obtain ⟨C, hC, v, v', hv, hb⟩ := column_of hw hS (k := k) (m₁ := 1 - (k : ℤ))
    (m₂ := -(k : ℤ)) (y := -(k : ℤ)) (by omega) (by omega) (by omega) le_rfl
    (D := (k : ℝ) + 3) (by positivity) hT₁ hT₂ (continuousOn_zpow_Ioo _) hω₂c
    (fun r hr ↦ ⟨zpow_pos hr.1 _, (hω₂ r hr).1,
      le_mul_of_one_le_right (zpow_pos hr.1 _).le (hΛ r hr).1, (hω₂ r hr).2.1,
      weight_le (k := k) ⟨by omega, by omega⟩ hr.1 _, (hω₂ r hr).2.2⟩) hΛ
    (Y₁ := fun _ ↦ 0) (Y₁' := fun _ ↦ 0) (Y₂ := fun r ↦ r ^ (-(k : ℤ)))
    (Y₂' := fun r ↦ -(k : ℝ) * r ^ (-(k : ℤ) - 1)) zero_euler
    (zpow_euler_of (-(k : ℤ)) _ rfl (by push_cast; ring) (by push_cast; ring))
    (fun r hr ↦ by
      have hr0 := hr.1
      simp only [abs_zero, zero_add, abs_mul, abs_neg, Nat.abs_cast,
        abs_of_pos (zpow_pos hr0 _)]
      exact ⟨le_rfl, mul_le_mul_of_nonneg_right (by linarith) (zpow_pos hr0 _).le⟩)
    (fun s hs ↦ by
      obtain ⟨hs0, hs8, -, ha, hb, -, -⟩ := hS.facts hw hs
      have hK := hS.nonneg
      simp only [mul_zero, zero_add]
      refine ⟨(abs_coeff_b_mul_le hs0 hb (j := 2 - (k : ℤ))
        (by rw [abs_of_pos (zpow_pos hs0 _)]; congr 1; ring)).trans ?_, ?_⟩
      · have h1 : s ^ (2 - (k : ℤ)) ≤ s ^ (1 - (k : ℤ)) := zpow_le_of_le hs0 (by linarith)
          (by omega)
        nlinarith [zpow_pos hs0 (1 - (k : ℤ))]
      · rw [abs_mul, abs_of_pos (zpow_pos hs0 _)]
        exact mul_le_mul_of_nonneg_right (by linarith) (zpow_pos hs0 _).le)
    (E := eulerBasis k 0) (E' := eulerBasisDeriv k 0)
    (fun _ _ ↦ by ext i; fin_cases i <;> simp [eulerBasis])
    (fun _ _ ↦ by ext i; fin_cases i <;> simp [eulerBasisDeriv])
  refine ⟨C, hC, v, v', hv, fun r hr ↦ ?_⟩
  obtain ⟨h1, h2⟩ := hb r hr
  rw [show -(k : ℤ) + 2 = 2 - k by ring] at h1
  rw [show -(k : ℤ) + 1 = 1 - k by ring] at h2
  exact ⟨h1, h2⟩

/-- **Column 0**: `u ≈ r^{−k}(1, −1)`, error `O(r^{2−k})` (`O(|log r|)` at `k = 2`, erratum
E-2), derivative error `O(r^{1−k})`. -/
theorem column_zero (hw : IsVortexProfile w) (hS : HSetup w α K δ) {k : ℕ} (hk : 2 ≤ k) :
    ∃ C, 0 ≤ C ∧ ∃ v v' : ℝ → ℝ², IsModeSolution w k 1 (Ioi 0) 0 v v' ∧ ∀ r ∈ Ioo 0 δ,
      ‖v r - eulerBasis k 0 r‖ ≤
          C * (r ^ (2 - (k : ℤ)) * (if k = 2 then |log r| else 1)) ∧
        ‖v' r - eulerBasisDeriv k 0 r‖ ≤ C * r ^ (1 - (k : ℤ)) := by
  rcases eq_or_lt_of_le hk with h2 | h3
  · subst h2
    obtain ⟨T₂, T₂', hT₂⟩ := exists_originGreen_log (δ := δ) (by linarith [hS.le])
    have hT₂' : OriginGreen δ (((2 : ℕ) : ℝ) ^ 2 - 2 * ((2 : ℕ) : ℝ)) T₂ T₂'
        (fun s ↦ s ^ (-((2 : ℕ) : ℤ))) (fun r ↦ -log r / 2) (fun r ↦ r ^ (-1 : ℤ) / 2) := by
      rw [show ((2 : ℕ) : ℝ) ^ 2 - 2 * ((2 : ℕ) : ℝ) = 0 by norm_num,
        show -((2 : ℕ) : ℤ) = -2 by norm_num]
      exact hT₂
    obtain ⟨C, hC, v, v', hv, hb⟩ := column_zero_aux hw hS (k := 2) le_rfl hT₂'
      (Λ := fun r ↦ -log r)
      ((continuousOn_log.mono fun r hr ↦ ne_of_gt hr.1).neg.div_const 2)
      (fun r hr ↦ by
        obtain ⟨hr0, -, -, -, -, hL, -⟩ := hS.facts hw hr
        refine ⟨by linarith, ?_, ?_⟩
        · norm_num
          linarith
        · norm_num
          have : 0 < r⁻¹ := inv_pos.mpr hr0
          linarith)
      (fun r hr ↦ by
        obtain ⟨hr0, -, -, -, -, hL, hrL⟩ := hS.facts hw hr
        exact ⟨by linarith, by linarith⟩)
    refine ⟨C, hC, v, v', hv, fun r hr ↦ ?_⟩
    obtain ⟨hr0, hr8, -, -, -, hL, -⟩ := hS.facts hw hr
    have hneg : log r < 0 := by linarith
    simp only [if_true, abs_of_neg hneg]
    exact hb r hr
  · obtain ⟨T₂, T₂', hT₂⟩ := exists_originGreen_zpow δ (c := (k : ℝ) ^ 2 - 2 * k) (-(k : ℤ))
      (-(k : ℤ)) (by push_cast; ring) (by omega) (by omega)
    obtain ⟨C, hC, v, v', hv, hb⟩ := column_zero_aux hw hS hk hT₂ (Λ := fun _ ↦ 1)
      (continuousOn_zpow_Ioo _)
      (fun r hr ↦ ⟨zpow_pos hr.1 _, by rw [mul_one],
        weight_le (k := k) ⟨by omega, by omega⟩ hr.1 _⟩)
      (fun r hr ↦ ⟨le_rfl, by rw [mul_one]; linarith [(hS.facts hw hr).2.1]⟩)
    refine ⟨C, hC, v, v', hv, fun r hr ↦ ?_⟩
    have hk2 : k ≠ 2 := by omega
    simp only [hk2, if_false]
    exact hb r hr

/-! ### Columns 1, 2, 3 -/

/-- **Column 1**: `u ≈ r^{k−2}(1, −1)`, error `O(r^k)`, derivative error `O(r^{k−1})`. -/
theorem column_one (hw : IsVortexProfile w) (hS : HSetup w α K δ) {k : ℕ} (hk : 2 ≤ k) :
    ∃ C, 0 ≤ C ∧ ∃ v v' : ℝ → ℝ², IsModeSolution w k 1 (Ioi 0) 0 v v' ∧ ∀ r ∈ Ioo 0 δ,
      ‖v r - eulerBasis k 1 r‖ ≤ C * r ^ (k : ℤ) ∧
        ‖v' r - eulerBasisDeriv k 1 r‖ ≤ C * r ^ ((k : ℤ) - 1) := by
  have hk1 : k ≠ 1 := by omega
  obtain ⟨T₁, T₁', hT₁⟩ := exists_originGreen_zpow δ (c := (k : ℝ) ^ 2 + 2 * k) (k : ℤ)
    (k : ℤ) (by push_cast; ring) (by omega) (by omega)
  obtain ⟨T₂, T₂', hT₂⟩ := exists_originGreen_zpow δ (c := (k : ℝ) ^ 2 - 2 * k) ((k : ℤ) - 2)
    ((k : ℤ) - 2) (by push_cast; ring) (by omega) (by omega)
  obtain ⟨C, hC, v, v', hv, hb⟩ := column_of hw hS (k := k) (m₁ := (k : ℤ))
    (m₂ := (k : ℤ) - 2) (y := (k : ℤ) - 2) (by omega) (by omega) (by omega) le_rfl
    (D := (k : ℝ) + 3) (Λ := fun _ ↦ 1) (by positivity) hT₁ hT₂ (continuousOn_zpow_Ioo _)
    (continuousOn_zpow_Ioo _)
    (fun r hr ↦ ⟨zpow_pos hr.1 _, zpow_pos hr.1 _, by rw [mul_one], by rw [mul_one],
      weight_le (k := k) ⟨by omega, by omega⟩ hr.1 _,
      weight_le (k := k) ⟨by omega, by omega⟩ hr.1 _⟩)
    (fun r hr ↦ ⟨le_rfl, by rw [mul_one]; linarith [(hS.facts hw hr).2.1]⟩)
    (Y₁ := fun _ ↦ 0) (Y₁' := fun _ ↦ 0) (Y₂ := fun r ↦ r ^ ((k : ℤ) - 2))
    (Y₂' := fun r ↦ ((k : ℝ) - 2) * r ^ ((k : ℤ) - 3)) zero_euler
    (zpow_euler_of ((k : ℤ) - 2) _ (by ring) (by push_cast; ring) (by push_cast; ring))
    (fun r hr ↦ by
      have hr0 := hr.1
      simp only [abs_zero, zero_add, abs_mul, abs_of_pos (zpow_pos hr0 _)]
      rw [show (k : ℤ) - 2 - 1 = (k : ℤ) - 3 by ring]
      refine ⟨le_rfl, mul_le_mul_of_nonneg_right ?_ (zpow_pos hr0 _).le⟩
      have : |(k : ℝ) - 2| = (k : ℝ) - 2 := abs_of_nonneg (by
        have : (2 : ℝ) ≤ k := by exact_mod_cast hk
        linarith)
      rw [this]
      linarith)
    (fun s hs ↦ by
      obtain ⟨hs0, hs8, -, ha, hb, -, -⟩ := hS.facts hw hs
      have hK := hS.nonneg
      simp only [mul_zero, zero_add]
      refine ⟨(abs_coeff_b_mul_le hs0 hb (j := (k : ℤ))
        (by rw [abs_of_pos (zpow_pos hs0 _)])).trans ?_, ?_⟩
      · exact mul_le_mul_of_nonneg_right (by linarith) (zpow_pos hs0 _).le
      · rw [abs_mul, abs_of_pos (zpow_pos hs0 _)]
        exact mul_le_mul_of_nonneg_right (by linarith) (zpow_pos hs0 _).le)
    (E := eulerBasis k 1) (E' := eulerBasisDeriv k 1)
    (fun _ _ ↦ by ext i; fin_cases i <;> simp [eulerBasis, hk1])
    (fun _ _ ↦ by ext i; fin_cases i <;> simp [eulerBasisDeriv, hk1])
  refine ⟨C, hC, v, v', hv, fun r hr ↦ ?_⟩
  obtain ⟨h1, h2⟩ := hb r hr
  rw [show (k : ℤ) - 2 + 2 = k by ring, mul_one] at h1
  rw [show (k : ℤ) - 2 + 1 = k - 1 by ring] at h2
  exact ⟨h1, h2⟩

/-- **Column 2**: `u ≈ r^k(1, 1)`, error `O(r^{k+2})`, derivative error `O(r^{k+1})`. -/
theorem column_two (hw : IsVortexProfile w) (hS : HSetup w α K δ) {k : ℕ} (hk : 2 ≤ k) :
    ∃ C, 0 ≤ C ∧ ∃ v v' : ℝ → ℝ², IsModeSolution w k 1 (Ioi 0) 0 v v' ∧ ∀ r ∈ Ioo 0 δ,
      ‖v r - eulerBasis k 2 r‖ ≤ C * r ^ ((k : ℤ) + 2) ∧
        ‖v' r - eulerBasisDeriv k 2 r‖ ≤ C * r ^ ((k : ℤ) + 1) := by
  obtain ⟨T₁, T₁', hT₁⟩ := exists_originGreen_zpow δ (c := (k : ℝ) ^ 2 + 2 * k) (k : ℤ)
    (k : ℤ) (by push_cast; ring) (by omega) (by omega)
  obtain ⟨T₂, T₂', hT₂⟩ := exists_originGreen_zpow δ (c := (k : ℝ) ^ 2 - 2 * k) ((k : ℤ) - 2)
    (k : ℤ) (by push_cast; ring) (by omega) (by omega)
  obtain ⟨C, hC, v, v', hv, hb⟩ := column_of hw hS (k := k) (m₁ := (k : ℤ))
    (m₂ := (k : ℤ)) (y := (k : ℤ)) (by omega) (by omega) le_rfl le_rfl
    (D := (k : ℝ) + 3) (Λ := fun _ ↦ 1) (by positivity) hT₁ hT₂ (continuousOn_zpow_Ioo _)
    (continuousOn_zpow_Ioo _)
    (fun r hr ↦ ⟨zpow_pos hr.1 _, zpow_pos hr.1 _, by rw [mul_one], by rw [mul_one],
      weight_le (k := k) ⟨by omega, by omega⟩ hr.1 _,
      weight_le (k := k) ⟨by omega, by omega⟩ hr.1 _⟩)
    (fun r hr ↦ ⟨le_rfl, by rw [mul_one]; linarith [(hS.facts hw hr).2.1]⟩)
    (Y₁ := fun r ↦ r ^ (k : ℤ)) (Y₁' := fun r ↦ (k : ℝ) * r ^ ((k : ℤ) - 1))
    (Y₂ := fun _ ↦ 0) (Y₂' := fun _ ↦ 0)
    (zpow_euler_of (k : ℤ) _ rfl (by push_cast; ring) (by push_cast; ring)) zero_euler
    (fun r hr ↦ by
      have hr0 := hr.1
      simp only [abs_zero, add_zero, abs_mul, Nat.abs_cast, abs_of_pos (zpow_pos hr0 _)]
      exact ⟨le_rfl, mul_le_mul_of_nonneg_right (by linarith) (zpow_pos hr0 _).le⟩)
    (fun s hs ↦ by
      obtain ⟨hs0, hs8, -, ha, hb, -, -⟩ := hS.facts hw hs
      have hK := hS.nonneg
      simp only [mul_zero, add_zero]
      refine ⟨?_, (abs_coeff_b_mul_le hs0 hb (j := (k : ℤ) + 2)
        (by rw [abs_of_pos (zpow_pos hs0 _)]; congr 1; ring)).trans ?_⟩
      · rw [abs_mul, abs_of_pos (zpow_pos hs0 _)]
        exact mul_le_mul_of_nonneg_right (by linarith) (zpow_pos hs0 _).le
      · have h1 : s ^ ((k : ℤ) + 2) ≤ s ^ (k : ℤ) := zpow_le_of_le hs0 (by linarith)
          (by omega)
        nlinarith [zpow_pos hs0 (k : ℤ)])
    (E := eulerBasis k 2) (E' := eulerBasisDeriv k 2)
    (fun _ _ ↦ by ext i; fin_cases i <;> simp [eulerBasis])
    (fun _ _ ↦ by ext i; fin_cases i <;> simp [eulerBasisDeriv])
  refine ⟨C, hC, v, v', hv, fun r hr ↦ ?_⟩
  obtain ⟨h1, h2⟩ := hb r hr
  rw [mul_one] at h1
  exact ⟨h1, h2⟩

/-- **Column 3**: `u ≈ r^{−k−2}(1, 1)`, error `O(r^{−k})`, derivative error `O(r^{−k−1})`. -/
theorem column_three (hw : IsVortexProfile w) (hS : HSetup w α K δ) {k : ℕ} (hk : 2 ≤ k) :
    ∃ C, 0 ≤ C ∧ ∃ v v' : ℝ → ℝ², IsModeSolution w k 1 (Ioi 0) 0 v v' ∧ ∀ r ∈ Ioo 0 δ,
      ‖v r - eulerBasis k 3 r‖ ≤ C * r ^ (-(k : ℤ)) ∧
        ‖v' r - eulerBasisDeriv k 3 r‖ ≤ C * r ^ (-(k : ℤ) - 1) := by
  obtain ⟨T₁, T₁', hT₁⟩ := exists_originGreen_zpow δ (c := (k : ℝ) ^ 2 + 2 * k) (k : ℤ)
    (-(k : ℤ) - 2) (by push_cast; ring) (by omega) (by omega)
  obtain ⟨T₂, T₂', hT₂⟩ := exists_originGreen_zpow δ (c := (k : ℝ) ^ 2 - 2 * k) ((k : ℤ) - 2)
    (-(k : ℤ) - 1) (by push_cast; ring) (by omega) (by omega)
  obtain ⟨C, hC, v, v', hv, hb⟩ := column_of hw hS (k := k) (m₁ := -(k : ℤ) - 2)
    (m₂ := -(k : ℤ) - 1) (y := -(k : ℤ) - 2) (by omega) (by omega) le_rfl (by omega)
    (D := (k : ℝ) + 3) (Λ := fun _ ↦ 1) (by positivity) hT₁ hT₂ (continuousOn_zpow_Ioo _)
    (continuousOn_zpow_Ioo _)
    (fun r hr ↦ ⟨zpow_pos hr.1 _, zpow_pos hr.1 _, by rw [mul_one], by rw [mul_one],
      weight_le (k := k) ⟨by omega, by omega⟩ hr.1 _,
      weight_le (k := k) ⟨by omega, by omega⟩ hr.1 _⟩)
    (fun r hr ↦ ⟨le_rfl, by rw [mul_one]; linarith [(hS.facts hw hr).2.1]⟩)
    (Y₁ := fun r ↦ r ^ (-(k : ℤ) - 2)) (Y₁' := fun r ↦ (-(k : ℝ) - 2) * r ^ (-(k : ℤ) - 3))
    (Y₂ := fun _ ↦ 0) (Y₂' := fun _ ↦ 0)
    (zpow_euler_of (-(k : ℤ) - 2) _ (by ring) (by push_cast; ring) (by push_cast; ring))
    zero_euler
    (fun r hr ↦ by
      have hr0 := hr.1
      simp only [abs_zero, add_zero, abs_mul, abs_of_pos (zpow_pos hr0 _)]
      refine ⟨le_rfl, ?_⟩
      rw [show -(k : ℤ) - 2 - 1 = -(k : ℤ) - 3 by ring]
      refine mul_le_mul_of_nonneg_right ?_ (zpow_pos hr0 _).le
      have : |-(k : ℝ) - 2| = (k : ℝ) + 2 := by
        rw [abs_of_neg (by linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)])]; ring
      rw [this]
      linarith)
    (fun s hs ↦ by
      obtain ⟨hs0, hs8, -, ha, hb, -, -⟩ := hS.facts hw hs
      have hK := hS.nonneg
      simp only [mul_zero, add_zero]
      refine ⟨?_, (abs_coeff_b_mul_le hs0 hb (j := -(k : ℤ))
        (by rw [abs_of_pos (zpow_pos hs0 _)])).trans ?_⟩
      · rw [abs_mul, abs_of_pos (zpow_pos hs0 _)]
        exact mul_le_mul_of_nonneg_right (by linarith) (zpow_pos hs0 _).le
      · have h1 : s ^ (-(k : ℤ)) ≤ s ^ (-(k : ℤ) - 1) := zpow_le_of_le hs0 (by linarith)
          (by omega)
        nlinarith [zpow_pos hs0 (-(k : ℤ) - 1)])
    (E := eulerBasis k 3) (E' := eulerBasisDeriv k 3)
    (fun _ _ ↦ by ext i; fin_cases i <;> simp [eulerBasis])
    (fun _ _ ↦ by ext i; fin_cases i <;> simp [eulerBasisDeriv])
  refine ⟨C, hC, v, v', hv, fun r hr ↦ ?_⟩
  obtain ⟨h1, h2⟩ := hb r hr
  rw [show -(k : ℤ) - 2 + 2 = -(k : ℤ) by ring, mul_one] at h1
  rw [show -(k : ℤ) - 2 + 1 = -(k : ℤ) - 1 by ring] at h2
  exact ⟨h1, h2⟩

end GLSolvability.HigherModeOrigin
