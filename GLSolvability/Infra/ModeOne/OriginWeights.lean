/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
import GLSolvability.Infra.ModeSystem.OriginGreen
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog

/-!
# Weighted Green operators for mode one near the origin

Node T2 of `BLUEPRINT.md` (Lemma 3.5 of the paper).

The six Green operators near `0` used by the four columns of
Lemma 3.5, with explicit weights. `L = −log r`.

* (A) `c = 3`, `A = r`, heads, `ν = s`: `ω = r³/12`, `ω' = r²/4`.
* (B) `c = 3`, `A = r`, heads, `ν = sL`: `ω = r³(L + 1)/12`, `ω' = r²(L + 1)/4`.
* (C) `c = 3`, `A = r⁻³`, tail then head, `ν = s⁻³`: `ω = 1/(4r)`, `ω' = 5/(4r²)`.
* (D) `c = −1`, `A = r⁻¹`, heads, `ν = s⁻¹`: `ω = r/4`, `ω' = 3/4`.
* (E) `c = −1`, `A = r⁻¹`, heads, `ν = s⁻¹L`: `ω = r(L + 1)/4`, `ω' = 3(L + 1)/4`.
* (F) `c = −1`, `A = r⁻¹`, heads, `ν = s`: `ω = r³/16`, `ω' = 5r²/16`.

## Main results

* `exists_originGreen_A`
* `exists_originGreen_B`
* `exists_originGreen_C`
* `exists_originGreen_D`
* `exists_originGreen_E`
* `exists_originGreen_F`
-/

open Set Filter Topology Real MeasureTheory

namespace GLSolvability.ModeOneOrigin

open OriginEuler

/-- A head layer `∫_0^t p` computed by an antiderivative `P` with `P 0 = 0`. -/
private theorem head_layer_le {δ : ℝ} {p P σ : ℝ → ℝ} (hp : Continuous p) (hP : Continuous P)
    (hd : ∀ s, 0 < s → HasDerivAt P (p s) s) (hP0 : P 0 = 0)
    (hσ : ∀ t ∈ Ioo 0 δ, P t ≤ σ t) :
    ∀ t ∈ Ioo 0 δ, IntegrableOn p (originLayerSet false δ t) ∧
      ∫ s in originLayerSet false δ t, p s ≤ σ t := by
  intro t ht
  have hset : originLayerSet false δ t = Ioc 0 t := rfl
  rw [hset]
  refine ⟨hp.integrableOn_Ioc, ?_⟩
  rw [← intervalIntegral.integral_of_le ht.1.le,
    intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.1.le hP.continuousOn
      (fun s hs ↦ hd s hs.1) (hp.intervalIntegrable _ _), hP0, sub_zero]
  exact hσ t ht

/-- A tail layer `∫_t^δ p` computed by an antiderivative `P` on `(0, ∞)`. -/
private theorem tail_layer_le {δ : ℝ} {p P σ : ℝ → ℝ} (hp : ContinuousOn p (Ioi 0))
    (hP : ContinuousOn P (Ioi 0)) (hd : ∀ s, 0 < s → HasDerivAt P (p s) s)
    (hσ : ∀ t ∈ Ioo 0 δ, P δ - P t ≤ σ t) :
    ∀ t ∈ Ioo 0 δ, IntegrableOn p (originLayerSet true δ t) ∧
      ∫ s in originLayerSet true δ t, p s ≤ σ t := by
  intro t ht
  have hset : originLayerSet true δ t = Ioo t δ := rfl
  rw [hset]
  have hsub : Icc t δ ⊆ Ioi 0 := fun s hs ↦ ht.1.trans_le hs.1
  have hint : IntegrableOn p (Icc t δ) := (hp.mono hsub).integrableOn_Icc
  refine ⟨hint.mono_set Ioo_subset_Icc_self, ?_⟩
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le ht.2.le,
    intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.2.le (hP.mono hsub)
      (fun s hs ↦ hd s (ht.1.trans hs.1))
      ((intervalIntegrable_iff_integrableOn_Icc_of_le ht.2.le).mpr hint)]
  exact hσ t ht

/-- `s ↦ sⁿ⁺¹ log s` is continuous (with `log 0 = 0`). -/
private theorem continuous_pow_mul_log (n : ℕ) : Continuous fun s : ℝ ↦ s ^ (n + 1) * log s := by
  have : (fun s : ℝ ↦ s ^ (n + 1) * log s) = fun s ↦ s ^ n * (s * log s) := by
    funext s; ring
  rw [this]
  exact (continuous_pow n).mul Real.continuous_mul_log

private theorem hasDerivAt_pow_mul_log (n : ℕ) {s : ℝ} (hs : 0 < s) :
    HasDerivAt (fun s : ℝ ↦ s ^ (n + 1) * log s) ((n + 1) * s ^ n * log s + s ^ n) s := by
  refine ((hasDerivAt_pow (n + 1) s).mul (hasDerivAt_log hs.ne')).congr_deriv ?_
  field_simp
  push_cast
  ring

/-- `r ↦ r⁻¹` solves `A'' + (3/r)A' + A/r² = 0`. -/
theorem euler_inv {δ : ℝ} : ∀ r ∈ Ioo 0 δ, (fun r : ℝ ↦ r⁻¹) r ≠ 0 ∧
    HasDerivAt (fun r : ℝ ↦ r⁻¹) ((fun r : ℝ ↦ -(r ^ 2)⁻¹) r) r ∧
    HasDerivAt (fun r : ℝ ↦ -(r ^ 2)⁻¹)
      (-(3 / r) * (fun r : ℝ ↦ -(r ^ 2)⁻¹) r + -1 / r ^ 2 * (fun r : ℝ ↦ r⁻¹) r) r := by
  intro r hr
  have hr0 := hr.1.ne'
  refine ⟨inv_ne_zero hr0, hasDerivAt_inv hr0, ?_⟩
  refine ((hasDerivAt_pow 2 r).inv (pow_ne_zero 2 hr0)).neg.congr_deriv ?_
  field_simp
  ring

/-- `r ↦ r` solves `A'' + (3/r)A' − 3A/r² = 0`. -/
theorem euler_id {δ : ℝ} : ∀ r ∈ Ioo 0 δ, (fun r : ℝ ↦ r) r ≠ 0 ∧
    HasDerivAt (fun r : ℝ ↦ r) ((fun _ : ℝ ↦ (1 : ℝ)) r) r ∧
    HasDerivAt (fun _ : ℝ ↦ (1 : ℝ))
      (-(3 / r) * (fun _ : ℝ ↦ (1 : ℝ)) r + 3 / r ^ 2 * (fun r : ℝ ↦ r) r) r := by
  intro r hr
  have hr0 := hr.1.ne'
  refine ⟨hr0, hasDerivAt_id' r, (hasDerivAt_const r (1 : ℝ)).congr_deriv ?_⟩
  field_simp
  ring

/-- (A) `c = 3`, `ν = s`. -/
theorem exists_originGreen_A (δ : ℝ) : ∃ T T' : (ℝ → ℝ) → ℝ → ℝ,
    OriginGreen δ 3 T T' (fun s ↦ s) (fun r ↦ r ^ 3 / 12) (fun r ↦ r ^ 2 / 4) := by
  refine ⟨_, _, (originGreen_of (b₁ := false) (b₂ := false) euler_id
    (p₁ := fun s ↦ s ^ 5) (σ₁ := fun t ↦ t ^ 6 / 6) (p₂ := fun s ↦ s / 6)
    (σ₂ := fun t ↦ t ^ 2 / 12) ?_ ?_ ?_ ?_).mono ?_ ?_⟩
  · intro s hs
    rw [abs_of_pos (by have := hs.1; positivity)]
    exact le_of_eq (by ring)
  · refine head_layer_le (P := fun t ↦ t ^ 6 / 6) (continuous_pow 5) (by fun_prop)
      (fun s _ ↦ ?_) (by simp) fun t _ ↦ le_rfl
    exact ((hasDerivAt_pow 6 s).div_const 6).congr_deriv (by ring)
  · intro s hs
    have := hs.1.ne'
    exact le_of_eq (by field_simp)
  · refine head_layer_le (P := fun t ↦ t ^ 2 / 12) (by fun_prop) (by fun_prop)
      (fun s _ ↦ ?_) (by simp) fun t _ ↦ le_rfl
    exact ((hasDerivAt_pow 2 s).div_const 12).congr_deriv (by ring)
  · intro r hr
    rw [abs_of_pos hr.1]
    exact le_of_eq (by ring)
  · intro r hr
    have := hr.1.ne'
    rw [abs_one, abs_of_pos (by have := hr.1; positivity)]
    exact le_of_eq (by field_simp; ring)

/-- (B) `c = 3`, `ν = s L`. -/
theorem exists_originGreen_B (δ : ℝ) : ∃ T T' : (ℝ → ℝ) → ℝ → ℝ,
    OriginGreen δ 3 T T' (fun s ↦ s * -log s) (fun r ↦ r ^ 3 * (-log r + 1) / 12)
      (fun r ↦ r ^ 2 * (-log r + 1) / 4) := by
  refine ⟨_, _, (originGreen_of (b₁ := false) (b₂ := false) euler_id
    (p₁ := fun s ↦ -(s ^ 5 * log s))
    (σ₁ := fun t ↦ -(t ^ 6 * log t) / 6 + t ^ 6 / 36)
    (p₂ := fun s ↦ -(s * log s) / 6 + s / 36)
    (σ₂ := fun t ↦ -(t ^ 2 * log t) / 12 + t ^ 2 / 18) ?_ ?_ ?_ ?_).mono ?_ ?_⟩
  · intro s hs
    rw [abs_of_pos (by have := hs.1; positivity)]
    exact le_of_eq (by ring)
  · refine head_layer_le (continuous_pow_mul_log 4).neg
      (((continuous_pow_mul_log 5).neg.div_const 6).add (by fun_prop)) (fun s hs ↦ ?_)
      (by simp) fun t _ ↦ le_rfl
    refine (((hasDerivAt_pow_mul_log 5 hs).neg.div_const 6).add
      ((hasDerivAt_pow 6 s).div_const 36)).congr_deriv ?_
    push_cast
    ring
  · intro s hs
    have := hs.1.ne'
    exact le_of_eq (by field_simp)
  · have h0 := (continuous_pow_mul_log 0)
    simp only [zero_add, pow_one] at h0
    refine head_layer_le ((h0.neg.div_const 6).add (by fun_prop))
      (((continuous_pow_mul_log 1).neg.div_const 12).add (by fun_prop)) (fun s hs ↦ ?_)
      (by simp) fun t _ ↦ le_rfl
    refine (((hasDerivAt_pow_mul_log 1 hs).neg.div_const 12).add
      ((hasDerivAt_pow 2 s).div_const 18)).congr_deriv ?_
    push_cast
    ring
  · intro r hr
    rw [abs_of_pos hr.1]
    have : 0 < r ^ 3 := by have := hr.1; positivity
    nlinarith
  · intro r hr
    have := hr.1.ne'
    have h2 : 0 < r ^ 2 := by have := hr.1; positivity
    rw [abs_one, abs_of_pos (by have := hr.1; positivity)]
    have e : (r * r ^ 3)⁻¹ * (-(r ^ 6 * log r) / 6 + r ^ 6 / 36) =
        r ^ 2 * (-log r) / 6 + r ^ 2 / 36 := by field_simp
    rw [e]
    nlinarith

/-- (C) `c = 3`, `A = r⁻³`, tail then head, `ν = s⁻³`. -/
theorem exists_originGreen_C (δ : ℝ) : ∃ T T' : (ℝ → ℝ) → ℝ → ℝ,
    OriginGreen δ 3 T T' (fun s ↦ (s ^ 3)⁻¹) (fun r ↦ 1 / (4 * r)) (fun r ↦ 5 / (4 * r ^ 2)) := by
  have hA : ∀ r ∈ Ioo 0 δ, (fun r : ℝ ↦ (r ^ 3)⁻¹) r ≠ 0 ∧
      HasDerivAt (fun r : ℝ ↦ (r ^ 3)⁻¹) ((fun r : ℝ ↦ -3 * (r ^ 4)⁻¹) r) r ∧
      HasDerivAt (fun r : ℝ ↦ -3 * (r ^ 4)⁻¹)
        (-(3 / r) * (fun r : ℝ ↦ -3 * (r ^ 4)⁻¹) r + 3 / r ^ 2 * (fun r : ℝ ↦ (r ^ 3)⁻¹) r) r := by
    intro r hr
    have hr0 := hr.1.ne'
    refine ⟨inv_ne_zero (pow_ne_zero 3 hr0), ((hasDerivAt_pow 3 r).inv
      (pow_ne_zero 3 hr0)).congr_deriv (by field_simp; ring), (((hasDerivAt_pow 4 r).inv
      (pow_ne_zero 4 hr0)).const_mul (-3)).congr_deriv (by field_simp; ring)⟩
  refine ⟨_, _, (originGreen_of (b₁ := true) (b₂ := false) hA
    (p₁ := fun s ↦ (s ^ 3)⁻¹) (σ₁ := fun t ↦ (t ^ 2)⁻¹ / 2) (p₂ := fun s ↦ s / 2)
    (σ₂ := fun t ↦ t ^ 2 / 4) ?_ ?_ ?_ ?_).mono ?_ ?_⟩
  · intro s hs
    have := hs.1.ne'
    rw [inv_mul_cancel₀ (pow_ne_zero 3 this), abs_one, one_mul]
  · have hc : ContinuousOn (fun s : ℝ ↦ (s ^ 3)⁻¹) (Ioi 0) :=
      ((continuous_pow 3).continuousOn).inv₀ fun s hs ↦ pow_ne_zero 3 (ne_of_gt hs)
    have hc2 : ContinuousOn (fun s : ℝ ↦ -((s ^ 2)⁻¹ / 2)) (Ioi 0) :=
      ((((continuous_pow 2).continuousOn).inv₀ fun s hs ↦
        pow_ne_zero 2 (ne_of_gt hs)).div_const 2).neg
    refine tail_layer_le hc hc2 (fun s hs ↦ ?_) fun t ht ↦ ?_
    · refine (((hasDerivAt_pow 2 s).inv (pow_ne_zero 2 hs.ne')).div_const 2).neg.congr_deriv ?_
      have := hs.ne'
      field_simp
      ring
    · have : 0 ≤ (δ ^ 2)⁻¹ / 2 := by positivity
      linarith
  · intro s hs
    have := hs.1.ne'
    exact le_of_eq (by field_simp)
  · refine head_layer_le (P := fun t ↦ t ^ 2 / 4) (by fun_prop) (by fun_prop)
      (fun s _ ↦ ?_) (by simp) fun t _ ↦ le_rfl
    exact ((hasDerivAt_pow 2 s).div_const 4).congr_deriv (by ring)
  · intro r hr
    have := hr.1.ne'
    rw [abs_of_pos (by have := hr.1; positivity)]
    exact le_of_eq (by field_simp)
  · intro r hr
    have := hr.1.ne'
    have h4 : 0 < (r ^ 4)⁻¹ := by have := hr.1; positivity
    rw [abs_of_neg (by linarith), inv_mul_cancel₀ (pow_ne_zero 3 this), abs_one, inv_one]
    exact le_of_eq (by field_simp; ring)

/-- (D) `c = −1`, `A = r⁻¹`, `ν = s⁻¹`. -/
theorem exists_originGreen_D (δ : ℝ) : ∃ T T' : (ℝ → ℝ) → ℝ → ℝ,
    OriginGreen δ (-1) T T' (fun s ↦ s⁻¹) (fun r ↦ r / 4) (fun _ ↦ 3 / 4) := by
  refine ⟨_, _, (originGreen_of (b₁ := false) (b₂ := false) euler_inv
    (p₁ := fun s ↦ s) (σ₁ := fun t ↦ t ^ 2 / 2) (p₂ := fun s ↦ s / 2)
    (σ₂ := fun t ↦ t ^ 2 / 4) ?_ ?_ ?_ ?_).mono ?_ ?_⟩
  · intro s hs
    have := hs.1.ne'
    rw [abs_of_pos (by have := hs.1; positivity)]
    exact le_of_eq (by field_simp)
  · refine head_layer_le (P := fun t ↦ t ^ 2 / 2) continuous_id (by fun_prop)
      (fun s _ ↦ ?_) (by simp) fun t _ ↦ le_rfl
    exact ((hasDerivAt_pow 2 s).div_const 2).congr_deriv (by ring)
  · intro s hs
    have := hs.1.ne'
    exact le_of_eq (by field_simp)
  · refine head_layer_le (P := fun t ↦ t ^ 2 / 4) (by fun_prop) (by fun_prop)
      (fun s _ ↦ ?_) (by simp) fun t _ ↦ le_rfl
    exact ((hasDerivAt_pow 2 s).div_const 4).congr_deriv (by ring)
  · intro r hr
    have := hr.1.ne'
    rw [abs_of_pos (by have := hr.1; positivity)]
    exact le_of_eq (by field_simp)
  · intro r hr
    have := hr.1.ne'
    rw [abs_neg, abs_of_pos (by have := hr.1; positivity),
      abs_of_pos (by have := hr.1; positivity)]
    exact le_of_eq (by field_simp; ring)

/-- (E) `c = −1`, `A = r⁻¹`, `ν = s⁻¹ L`. -/
theorem exists_originGreen_E (δ : ℝ) : ∃ T T' : (ℝ → ℝ) → ℝ → ℝ,
    OriginGreen δ (-1) T T' (fun s ↦ s⁻¹ * -log s) (fun r ↦ r * (-log r + 1) / 4)
      (fun r ↦ 3 * (-log r + 1) / 4) := by
  have h0 := (continuous_pow_mul_log 0)
  simp only [zero_add, pow_one] at h0
  refine ⟨_, _, (originGreen_of (b₁ := false) (b₂ := false) euler_inv
    (p₁ := fun s ↦ -(s * log s))
    (σ₁ := fun t ↦ -(t ^ 2 * log t) / 2 + t ^ 2 / 4)
    (p₂ := fun s ↦ -(s * log s) / 2 + s / 4)
    (σ₂ := fun t ↦ -(t ^ 2 * log t) / 4 + t ^ 2 / 4) ?_ ?_ ?_ ?_).mono ?_ ?_⟩
  · intro s hs
    have := hs.1.ne'
    rw [abs_of_pos (by have := hs.1; positivity)]
    exact le_of_eq (by field_simp)
  · refine head_layer_le h0.neg
      (((continuous_pow_mul_log 1).neg.div_const 2).add (by fun_prop)) (fun s hs ↦ ?_)
      (by simp) fun t _ ↦ le_rfl
    refine (((hasDerivAt_pow_mul_log 1 hs).neg.div_const 2).add
      ((hasDerivAt_pow 2 s).div_const 4)).congr_deriv ?_
    push_cast
    ring
  · intro s hs
    have := hs.1.ne'
    exact le_of_eq (by field_simp)
  · refine head_layer_le ((h0.neg.div_const 2).add (by fun_prop))
      (((continuous_pow_mul_log 1).neg.div_const 4).add (by fun_prop)) (fun s hs ↦ ?_)
      (by simp) fun t _ ↦ le_rfl
    refine (((hasDerivAt_pow_mul_log 1 hs).neg.div_const 4).add
      ((hasDerivAt_pow 2 s).div_const 4)).congr_deriv ?_
    push_cast
    ring
  · intro r hr
    have := hr.1.ne'
    rw [abs_of_pos (by have := hr.1; positivity)]
    exact le_of_eq (by field_simp)
  · intro r hr
    have := hr.1.ne'
    rw [abs_neg, abs_of_pos (by have := hr.1; positivity),
      abs_of_pos (by have := hr.1; positivity)]
    have e : (r ^ 2)⁻¹ * (-(r ^ 2 * log r) / 4 + r ^ 2 / 4) +
        (r⁻¹ * r ^ 3)⁻¹ * (-(r ^ 2 * log r) / 2 + r ^ 2 / 4) = 3 * (-log r) / 4 + 1 / 2 := by
      field_simp
      ring
    rw [e]
    linarith

/-- (F) `c = −1`, `A = r⁻¹`, `ν = s`. -/
theorem exists_originGreen_F (δ : ℝ) : ∃ T T' : (ℝ → ℝ) → ℝ → ℝ,
    OriginGreen δ (-1) T T' (fun s ↦ s) (fun r ↦ r ^ 3 / 16) (fun r ↦ 5 * r ^ 2 / 16) := by
  refine ⟨_, _, (originGreen_of (b₁ := false) (b₂ := false) euler_inv
    (p₁ := fun s ↦ s ^ 3) (σ₁ := fun t ↦ t ^ 4 / 4) (p₂ := fun s ↦ s ^ 3 / 4)
    (σ₂ := fun t ↦ t ^ 4 / 16) ?_ ?_ ?_ ?_).mono ?_ ?_⟩
  · intro s hs
    have := hs.1.ne'
    rw [abs_of_pos (by have := hs.1; positivity)]
    exact le_of_eq (by field_simp)
  · refine head_layer_le (P := fun t ↦ t ^ 4 / 4) (by fun_prop) (by fun_prop)
      (fun s _ ↦ ?_) (by simp) fun t _ ↦ le_rfl
    exact ((hasDerivAt_pow 4 s).div_const 4).congr_deriv (by ring)
  · intro s hs
    have := hs.1.ne'
    exact le_of_eq (by field_simp)
  · refine head_layer_le (P := fun t ↦ t ^ 4 / 16) (by fun_prop) (by fun_prop)
      (fun s _ ↦ ?_) (by simp) fun t _ ↦ le_rfl
    exact ((hasDerivAt_pow 4 s).div_const 16).congr_deriv (by ring)
  · intro r hr
    have := hr.1.ne'
    rw [abs_of_pos (by have := hr.1; positivity)]
    exact le_of_eq (by field_simp)
  · intro r hr
    have := hr.1.ne'
    rw [abs_neg, abs_of_pos (by have := hr.1; positivity),
      abs_of_pos (by have := hr.1; positivity)]
    exact le_of_eq (by field_simp; ring)

end GLSolvability.ModeOneOrigin
