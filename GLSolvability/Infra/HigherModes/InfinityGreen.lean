/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GLSolvability.Infra.ModeOne.InfinityWeights
public import GLSolvability.Infra.ModeSystem.GreenLayers

/-!
# Green operators of the Euler operators `E_k` at infinity

Node H2 of `BLUEPRINT.md` (Lemma 4.6 of the paper). The Euler operator of mode `k`,
`E_k = ∂² + r⁻¹∂ − k² r⁻² = r^{−k−1} ∂ r^{2k+1} ∂ r^{−k}`, is inverted on `(R, ∞)` by
`r^k ∫ t^{−2k−1} ∫ s^{k+1} h`, each of the two layers taken from `∞` (tail) or from `R` (head).
The layers are those of `Infra/ModeSystem/GreenLayers.lean`, shared with T3.
Weight integrals: `∫_t^∞ s^b e^{−cs} ≤ (2/c) t^b e^{−ct}` for every `b ≤ ct/2` and
`∫_R^t s^a ≤ t^{a+1}/(a+1)` for `a > −1`.

## Main results

* `EulerKGreen`
* `eulerKGreen_of`
* `integral_Ioi_rpow_mul_exp_le'`
* `integral_Ioc_rpow_le`
-/

@[expose] public section

open Set Filter Topology Real MeasureTheory

namespace GLSolvability.HigherModeInfinity

open GLSolvability.ModeOneInfinity GLSolvability.GreenLayers

/-! ### The Euler operators `E_k` -/

/-- `T` inverts the Euler operator `E_k = ∂² + r⁻¹∂ − k² r⁻²` on `(R, ∞)` with weights: for `h`
continuous on `(R, ∞)` with `|h| ≤ M ν`, `T h` has derivative `T' h`, `E_k (T h) = h`,
`|T h| ≤ M ω`, `|(T h)'| ≤ M ω'`, and `T` is additive on such `h`. -/
def EulerKGreen (k : ℕ) (R : ℝ) (T T' : (ℝ → ℝ) → ℝ → ℝ) (ν ω ω' : ℝ → ℝ) : Prop :=
  ∀ h M, 0 ≤ M → ContinuousOn h (Ioi R) → (∀ s, R < s → |h s| ≤ M * ν s) →
    (∀ r, R < r → HasDerivAt (T h) (T' h r) r ∧
      HasDerivAt (T' h) (h r - T' h r / r + (k : ℝ) ^ 2 * T h r / r ^ 2) r ∧
      |T h r| ≤ M * ω r ∧ |T' h r| ≤ M * ω' r) ∧
    ∀ g M', 0 ≤ M' → ContinuousOn g (Ioi R) → (∀ s, R < s → |g s| ≤ M' * ν s) →
      ∀ r, R < r → T (fun s ↦ h s - g s) r = T h r - T g r

/-- Enlarging the output weights preserves the bounds. -/
theorem EulerKGreen.mono {k : ℕ} {R : ℝ} {T T' : (ℝ → ℝ) → ℝ → ℝ} {ν ω ω' ω₂ ω₂' : ℝ → ℝ}
    (hT : EulerKGreen k R T T' ν ω ω') (hω : ∀ r, R < r → ω r ≤ ω₂ r)
    (hω' : ∀ r, R < r → ω' r ≤ ω₂' r) : EulerKGreen k R T T' ν ω₂ ω₂' := by
  intro h M hM hh hhν
  obtain ⟨h1, h2⟩ := hT h M hM hh hhν
  refine ⟨fun r hr ↦ ?_, h2⟩
  obtain ⟨a, b, c, d⟩ := h1 r hr
  exact ⟨a, b, c.trans (mul_le_mul_of_nonneg_left (hω r hr) hM),
    d.trans (mul_le_mul_of_nonneg_left (hω' r hr) hM)⟩

/-- Shrinking the input weight preserves the bounds. -/
private theorem EulerKGreen.mono_left {k : ℕ} {R : ℝ} {T T' : (ℝ → ℝ) → ℝ → ℝ} {ν ν₂ ω ω' : ℝ → ℝ}
    (hT : EulerKGreen k R T T' ν ω ω') (hν : ∀ s, R < s → ν₂ s ≤ ν s) :
    EulerKGreen k R T T' ν₂ ω ω' := by
  intro h M hM hh hhν
  have hb : ∀ s, R < s → |h s| ≤ M * ν s := fun s hs ↦
    (hhν s hs).trans (mul_le_mul_of_nonneg_left (hν s hs) hM)
  obtain ⟨h1, h2⟩ := hT h M hM hh hb
  exact ⟨h1, fun g M' hM' hg hgν ↦ h2 g M' hM' hg fun s hs ↦
    (hgν s hs).trans (mul_le_mul_of_nonneg_left (hν s hs) hM')⟩

/-- The derivative of `r ↦ r ^ k`, written without natural subtraction. -/
private theorem hasDerivAt_pow' (k : ℕ) {r : ℝ} (hr : r ≠ 0) :
    HasDerivAt (fun s : ℝ ↦ s ^ k) (k * r ^ k / r) r := by
  refine (hasDerivAt_pow k r).congr_deriv ?_
  rcases k with _ | n
  · simp
  · rw [Nat.add_sub_cancel, pow_succ]
    field_simp

/-- The sign `±1` making `eulerKOp` a right inverse (`−1` when the two layers differ). -/
def layerSign₂ (b₁ b₂ : Bool) : ℝ := layerSign b₁ * layerSign b₂

/-- The Euler inverse `± r^k ∫ t^{−2k−1} ∫ s^{k+1} h` (inner layer of type `b₁`, outer `b₂`). -/
noncomputable def eulerKOp (k : ℕ) (b₁ b₂ : Bool) (R : ℝ) : (ℝ → ℝ) → ℝ → ℝ :=
  green b₁ b₂ R (fun r ↦ layerSign₂ b₁ b₂ * r ^ k) (fun t ↦ (t ^ (2 * k + 1))⁻¹)
    (fun s ↦ s ^ (k + 1))

/-- The derivative of `eulerKOp`. -/
noncomputable def eulerKOp' (k : ℕ) (b₁ b₂ : Bool) (R : ℝ) : (ℝ → ℝ) → ℝ → ℝ :=
  greenDeriv b₁ b₂ R (fun r ↦ layerSign₂ b₁ b₂ * r ^ k)
    (fun r ↦ layerSign₂ b₁ b₂ * (k * r ^ k / r)) (fun t ↦ (t ^ (2 * k + 1))⁻¹)
    (fun s ↦ s ^ (k + 1))

private theorem abs_layerSign₂ (b₁ b₂ : Bool) : |layerSign₂ b₁ b₂| = 1 := by
  rw [layerSign₂, abs_mul, abs_layerSign, abs_layerSign, one_mul]

/-- **The Euler inverse of `E_k`** with weight hypotheses on its two layers. -/
theorem eulerKGreen_of {k : ℕ} {b₁ b₂ : Bool} {R : ℝ} (hR : 0 < R) {ν p₁ σ₁ p₂ σ₂ : ℝ → ℝ}
    (h₁ : ∀ s, R < s → |s ^ (k + 1)| * ν s ≤ p₁ s)
    (hp₁ : ∀ t, R < t → IntegrableOn p₁ (layerSet b₁ R t) ∧ ∫ s in layerSet b₁ R t, p₁ s ≤ σ₁ t)
    (h₂ : ∀ s, R < s → |(s ^ (2 * k + 1))⁻¹| * σ₁ s ≤ p₂ s)
    (hp₂ : ∀ t, R < t → IntegrableOn p₂ (layerSet b₂ R t) ∧ ∫ s in layerSet b₂ R t, p₂ s ≤ σ₂ t) :
    EulerKGreen k R (eulerKOp k b₁ b₂ R) (eulerKOp' k b₁ b₂ R) ν (fun r ↦ r ^ k * σ₂ r)
      (fun r ↦ k * r ^ k / r * σ₂ r + σ₁ r / r ^ (k + 1)) := by
  have hB : ∀ r, R < r → HasDerivAt (fun t : ℝ ↦ (t ^ (2 * k + 1))⁻¹)
      (-(2 * k + 1) / r ^ (2 * k + 2)) r := by
    intro r hr
    have hr0 : r ≠ 0 := (hR.trans hr).ne'
    refine ((hasDerivAt_pow (2 * k + 1) r).inv (pow_ne_zero _ hr0)).congr_deriv ?_
    rw [show 2 * k + 1 - 1 = 2 * k by omega]
    field_simp
    push_cast
    ring
  have hC : ContinuousOn (fun s : ℝ ↦ s ^ (k + 1)) (Ioi R) := (continuous_pow _).continuousOn
  set S := layerSign₂ b₁ b₂ with hS
  have hA : ∀ r, R < r → HasDerivAt (fun r : ℝ ↦ S * r ^ k) ((fun r ↦ S * (k * r ^ k / r)) r) r ∧
      HasDerivAt (fun r : ℝ ↦ S * (k * r ^ k / r))
        ((fun r ↦ S * (k * (k - 1) * r ^ k / r ^ 2)) r) r := by
    intro r hr
    have hr0 : r ≠ 0 := (hR.trans hr).ne'
    refine ⟨(hasDerivAt_pow' k hr0).const_mul S, ?_⟩
    refine ((((hasDerivAt_pow' k hr0).const_mul (k : ℝ)).div (hasDerivAt_id r) hr0).const_mul
      S).congr_deriv ?_
    simp only [id]
    field_simp
  intro h M hM hh hhν
  refine ⟨fun r hr ↦ ?_, fun g M' hM' hg hgν r hr ↦
    green_sub hM hM' hB hC hh hhν hg hgν h₁ hp₁ h₂ hp₂ r hr⟩
  obtain ⟨d1, d2, bY, bP⟩ := green_spec hM hA hB hC hh hhν h₁ hp₁ h₂ hp₂ r hr
  have hr0 : 0 < r := hR.trans hr
  have hS1 : |S| = 1 := abs_layerSign₂ b₁ b₂
  refine ⟨d1, d2.congr_deriv ?_, ?_, ?_⟩
  · have hs₁ := layerSign_mul_self b₁
    have hs₂ := layerSign_mul_self b₂
    simp only [eulerKOp, eulerKOp', green, greenDeriv]
    rw [← hS]
    generalize layer b₂ R (fun t ↦ (t ^ (2 * k + 1))⁻¹ *
      layer b₁ R (fun s ↦ s ^ (k + 1) * h s) t) r = Y
    generalize layer b₁ R (fun s ↦ s ^ (k + 1) * h s) r = P
    have e1 : r ^ (2 * k + 1) = (r ^ k) ^ 2 * r := by ring
    have e2 : r ^ (2 * k + 2) = (r ^ k) ^ 2 * r ^ 2 := by ring
    have e3 : r ^ (k + 1) = r ^ k * r := by ring
    rw [e1, e2, e3, hS, layerSign₂]
    have hX : 0 < r ^ k := by positivity
    generalize r ^ k = X at hX ⊢
    generalize layerSign b₁ = σ₁' at hs₁ ⊢
    generalize layerSign b₂ = σ₂' at hs₂ ⊢
    field_simp
    linear_combination (h r * σ₂' ^ 2 * X * r ^ 2) * hs₁ + (h r * X * r ^ 2) * hs₂
  · simp only [eulerKOp, green]
    rw [abs_mul, abs_mul, hS1, one_mul, abs_of_pos (by positivity : (0 : ℝ) < r ^ k)]
    calc r ^ k * |_| ≤ r ^ k * (M * σ₂ r) := mul_le_mul_of_nonneg_left bY (by positivity)
      _ = M * (r ^ k * σ₂ r) := by ring
  · simp only [eulerKOp', greenDeriv]
    rw [← hS]
    have hrr : S * r ^ k * (r ^ (2 * k + 1))⁻¹ = S * (r ^ (k + 1))⁻¹ := by
      rw [show 2 * k + 1 = k + (k + 1) by ring, pow_add]; field_simp
    rw [hrr]
    calc |_ + layerSign b₂ * (S * (r ^ (k + 1))⁻¹) * _| ≤
          |S * (k * r ^ k / r) * layer b₂ R (fun t ↦ (t ^ (2 * k + 1))⁻¹ *
            layer b₁ R (fun s ↦ s ^ (k + 1) * h s) t) r| +
          |layerSign b₂ * (S * (r ^ (k + 1))⁻¹) * layer b₁ R (fun s ↦ s ^ (k + 1) * h s) r| :=
          abs_add_le _ _
      _ ≤ k * r ^ k / r * (M * σ₂ r) + (r ^ (k + 1))⁻¹ * (M * σ₁ r) := by
          gcongr
          · rw [abs_mul, abs_mul, hS1, one_mul,
              abs_of_nonneg (by positivity : (0 : ℝ) ≤ k * r ^ k / r)]
            exact mul_le_mul_of_nonneg_left bY (by positivity)
          · rw [abs_mul, abs_mul, abs_mul, abs_layerSign, hS1, one_mul, one_mul,
              abs_of_pos (by positivity)]
            exact mul_le_mul_of_nonneg_left bP (by positivity)
      _ = M * (k * r ^ k / r * σ₂ r + σ₁ r / r ^ (k + 1)) := by ring

/-! ### Weight integrals -/

/-- `s^b ≤ t^b e^{c(s−t)/2}` for `0 < t ≤ s` and `b ≤ ct/2` (any sign of `b`). -/
private theorem rpow_le_rpow_mul_exp {b c s t : ℝ} (ht : 0 < t) (hts : t ≤ s) (hc : 0 ≤ c)
    (hb : b ≤ c * t / 2) :
    b * log s ≤ b * log t + c / 2 * (s - t) := by
  have hs0 : 0 < s := ht.trans_le hts
  rcases le_or_gt b 0 with hb0 | hb0
  · have : log t ≤ log s := Real.log_le_log ht hts
    nlinarith [mul_nonneg hc (sub_nonneg.2 hts)]
  · have h1 : log s - log t ≤ s / t - 1 := by
      rw [← Real.log_div hs0.ne' ht.ne']; exact Real.log_le_sub_one_of_pos (by positivity)
    have h2 : b * (s / t - 1) ≤ c / 2 * (s - t) := by
      rw [show s / t - 1 = (s - t) / t by field_simp, mul_div_assoc', div_le_iff₀ ht]
      nlinarith [mul_le_mul_of_nonneg_right hb (sub_nonneg.2 hts)]
    nlinarith

/-- `∫_t^∞ s^b e^{−cs} ds ≤ (2/c) t^b e^{−ct}` for `c > 0` and `b ≤ ct/2` (any sign of `b`). -/
theorem integral_Ioi_rpow_mul_exp_le' {b c t : ℝ} (ht : 0 < t) (hc : 0 < c) (hb : b ≤ c * t / 2) :
    IntegrableOn (fun s ↦ s ^ b * exp (-(c * s))) (Ioi t) ∧
      ∫ s in Ioi t, s ^ b * exp (-(c * s)) ≤ 2 / c * (t ^ b * exp (-(c * t))) := by
  set K := t ^ b * exp (-(c * t) / 2) with hK
  have hE : IntegrableOn (fun s ↦ exp ((-(c / 2)) * s)) (Ioi t) :=
    integrableOn_exp_mul_Ioi (by linarith) t
  have hpt : ∀ s ∈ Ioi t, s ^ b * exp (-(c * s)) ≤ K * exp ((-(c / 2)) * s) := by
    intro s hs
    have hs0 : 0 < s := ht.trans hs
    have key := rpow_le_rpow_mul_exp ht (le_of_lt hs) hc.le hb
    rw [hK, Real.rpow_def_of_pos hs0, Real.rpow_def_of_pos ht, ← exp_add, ← exp_add, ← exp_add]
    exact exp_le_exp.2 (by nlinarith)
  have hcont : ContinuousOn (fun s ↦ s ^ b * exp (-(c * s))) (Ioi t) :=
    (continuousOn_id.rpow_const fun s hs ↦ Or.inl (ht.trans hs).ne').mul
      (by fun_prop : Continuous fun s : ℝ ↦ exp (-(c * s))).continuousOn
  have hint : IntegrableOn (fun s ↦ s ^ b * exp (-(c * s))) (Ioi t) := by
    refine Integrable.mono' (hE.const_mul K) (hcont.aestronglyMeasurable measurableSet_Ioi) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Real.rpow_nonneg (ht.trans hs).le _)
      (exp_pos _).le)]
    exact hpt s hs
  refine ⟨hint, ?_⟩
  calc ∫ s in Ioi t, s ^ b * exp (-(c * s)) ≤ ∫ s in Ioi t, K * exp ((-(c / 2)) * s) :=
        setIntegral_mono_on hint (hE.const_mul _) measurableSet_Ioi hpt
    _ = 2 / c * (t ^ b * exp (-(c * t))) := by
        rw [integral_const_mul, integral_exp_mul_Ioi (by linarith), hK]
        have : exp (-(c * t)) = exp (-(c * t) / 2) * exp (-(c * t) / 2) := by
          rw [← exp_add]; ring_nf
        rw [this]
        field_simp

/-- `∫_R^t s^a ds ≤ t^{a+1}/(a+1)` for `a > −1`. -/
theorem integral_Ioc_rpow_le {a R t : ℝ} (hR : 0 < R) (hRt : R ≤ t) (ha : -1 < a) :
    IntegrableOn (fun s ↦ s ^ a) (Ioc R t) ∧ ∫ s in Ioc R t, s ^ a ≤ t ^ (a + 1) / (a + 1) := by
  have hcont : ContinuousOn (fun s : ℝ ↦ s ^ a) (Icc R t) := fun s hs ↦
    (Real.continuousAt_rpow_const _ _ (Or.inl (hR.trans_le hs.1).ne')).continuousWithinAt
  refine ⟨hcont.integrableOn_Icc.mono_set Ioc_subset_Icc_self, ?_⟩
  rw [← intervalIntegral.integral_of_le hRt, integral_rpow (Or.inl ha)]
  have h0 : 0 ≤ R ^ (a + 1) := by positivity
  have h1 : 0 < a + 1 := by linarith
  rw [div_le_div_iff_of_pos_right h1]
  linarith

end GLSolvability.HigherModeInfinity
