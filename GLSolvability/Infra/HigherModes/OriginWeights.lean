/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
import GLSolvability.Infra.ModeSystem.OriginGreen
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Weighted Green operators near the origin for the modes `k ≥ 2`

Node H1 of `BLUEPRINT.md` (Lemma 4.5 of the paper with erratum E-2).

Two families of Green operators for `∂² + (3/r)∂ − c/r²` on `(0, δ)`, built with
`OriginEuler.originGreen_of` (reduction of order):

* (power) `c = a² + 2a` with `A = r^a` (`a ∈ ℤ`), input weight `ν = s^m`, away from resonance
  (`a + m + 4 ≠ 0`, `m + 2 ≠ a`, that is `m + 2` is neither root `a` nor `−2 − a`): output
  `ω = r^{m+2}`, `ω' = (|a| + 1) r^{m+1}`. Each layer is a head (`∫_0^t`) or a tail (`∫_t^δ`)
  according to the sign of the exponent.
* (log) `c = 0`, `A = 1`, `ν = s⁻²` (the resonance of erratum E-2 at `k = 2`): `ω = −log r / 2`,
  `ω' = r⁻¹ / 2`.

## Main results

* `zpow_euler`
* `exists_originGreen_zpow`
* `exists_originGreen_log`
-/

open Set Filter Topology Real MeasureTheory

namespace GLSolvability.HigherModeOrigin

open OriginEuler

/-! ### Layers of powers -/

/-- A head layer `∫_0^t p` computed by an antiderivative `P` with `P 0 = 0`.
(Copied from the private `ModeOneOrigin.head_layer_le`.) -/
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

/-- A tail layer `∫_t^δ p` computed by an antiderivative `P` on `(0, ∞)`.
(Copied from the private `ModeOneOrigin.tail_layer_le`.) -/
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

/-- `s^i s^j = s^k` when `i + j = k`, `s ≠ 0`. -/
theorem zpow_mul_zpow_eq {s : ℝ} (hs : s ≠ 0) {i j k : ℤ} (h : i + j = k) :
    s ^ i * s ^ j = s ^ k := by
  rw [← zpow_add₀ hs, h]

/-- `1 ≤ |n|` for a nonzero integer, in `ℝ`. -/
private theorem one_le_abs_intCast {n : ℤ} (hn : n ≠ 0) : (1 : ℝ) ≤ |(n : ℝ)| := by
  rw [← Int.cast_abs]
  exact_mod_cast Int.one_le_abs hn

/-- **A layer of a power** `κ s^n` (`n ≠ −1`): a head if `n ≥ 0`, a tail if `n ≤ −2`; bounded by
`κ t^{n+1}/|n + 1|`. -/
private theorem zpow_layer {δ κ : ℝ} (hκ : 0 ≤ κ) {n : ℤ} (hn : n + 1 ≠ 0) :
    ∀ t ∈ Ioo 0 δ, IntegrableOn (fun s ↦ κ * s ^ n) (originLayerSet (decide (n + 1 < 0)) δ t) ∧
      ∫ s in originLayerSet (decide (n + 1 < 0)) δ t, κ * s ^ n ≤
        κ * (t ^ (n + 1) / |((n + 1 : ℤ) : ℝ)|) := by
  have hn' : ((n : ℝ) + 1) ≠ 0 := by exact_mod_cast hn
  have hP : ∀ s : ℝ, 0 < s → HasDerivAt (fun s : ℝ ↦ κ * (s ^ (n + 1) / ((n : ℝ) + 1)))
      (κ * s ^ n) s := by
    intro s hs
    refine (((hasDerivAt_zpow (n + 1) s (Or.inl hs.ne')).div_const ((n : ℝ) + 1)).const_mul
      κ).congr_deriv ?_
    push_cast
    rw [add_sub_cancel_right]
    field_simp
  rcases lt_or_gt_of_ne hn with h | h
  · have hb : decide (n + 1 < 0) = true := decide_eq_true h
    rw [hb]
    have hc : ContinuousOn (fun s : ℝ ↦ s ^ n) (Ioi 0) :=
      (continuousOn_zpow₀ n).mono fun s hs ↦ (ne_of_gt (mem_Ioi.mp hs))
    have hc1 : ContinuousOn (fun s : ℝ ↦ s ^ (n + 1)) (Ioi 0) :=
      (continuousOn_zpow₀ (n + 1)).mono fun s hs ↦ (ne_of_gt (mem_Ioi.mp hs))
    refine tail_layer_le (p := fun s ↦ κ * s ^ n)
      (P := fun s : ℝ ↦ κ * (s ^ (n + 1) / ((n : ℝ) + 1))) (continuousOn_const.mul hc)
      (continuousOn_const.mul (hc1.div_const _)) hP fun t ht ↦ ?_
    have habs : |((n + 1 : ℤ) : ℝ)| = -((n : ℝ) + 1) := by
      push_cast
      rw [abs_of_neg (by exact_mod_cast h)]
    have hneg : (n : ℝ) + 1 < 0 := by exact_mod_cast h
    have hδ : 0 < (δ : ℝ) ^ (n + 1) := zpow_pos (ht.1.trans ht.2) _
    rw [habs]
    have e : κ * (δ ^ (n + 1) / ((n : ℝ) + 1)) - κ * (t ^ (n + 1) / ((n : ℝ) + 1)) =
        κ * (t ^ (n + 1) / -((n : ℝ) + 1)) - κ * (δ ^ (n + 1) / -((n : ℝ) + 1)) := by
      field_simp
      ring
    rw [e]
    have : 0 ≤ κ * (δ ^ (n + 1) / -((n : ℝ) + 1)) :=
      mul_nonneg hκ (div_nonneg hδ.le (by linarith))
    linarith
  · have hb : decide (n + 1 < 0) = false := decide_eq_false (by omega)
    rw [hb]
    obtain ⟨j, rfl⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ n by omega)
    have e1 : ∀ s : ℝ, s ^ ((j : ℤ) + 1) = s ^ (j + 1) := fun s ↦ by
      rw [← zpow_natCast]; push_cast; rfl
    have hpos : (0 : ℝ) < (j : ℝ) + 1 := by positivity
    refine head_layer_le (P := fun s : ℝ ↦ κ * (s ^ ((j : ℤ) + 1) / (((j : ℤ) : ℝ) + 1)))
      (by simp only [zpow_natCast]; fun_prop) (by simp only [e1]; fun_prop) hP
      (by simp [e1]) fun t ht ↦ ?_
    rw [show |(((j : ℤ) + 1 : ℤ) : ℝ)| = ((j : ℤ) : ℝ) + 1 by
      push_cast; exact abs_of_pos hpos]

/-! ### The Euler solutions `r^a` -/

/-- `r ↦ r^a` solves `A'' + (3/r) A' − c A/r² = 0` for `c = a² + 2a`. -/
theorem zpow_euler (a : ℤ) {c : ℝ} (hc : c = (a : ℝ) ^ 2 + 2 * a) {r : ℝ} (hr : 0 < r) :
    HasDerivAt (fun r : ℝ ↦ r ^ a) ((a : ℝ) * r ^ (a - 1)) r ∧
      HasDerivAt (fun r : ℝ ↦ (a : ℝ) * r ^ (a - 1))
        (-(3 / r) * ((a : ℝ) * r ^ (a - 1)) + c / r ^ 2 * r ^ a) r := by
  have hr0 := hr.ne'
  refine ⟨hasDerivAt_zpow a r (Or.inl hr0), ?_⟩
  refine ((hasDerivAt_zpow (a - 1) r (Or.inl hr0)).const_mul (a : ℝ)).congr_deriv ?_
  have e1 : r ^ (a - 1) = r ^ a / r := by
    rw [zpow_sub₀ hr0, zpow_one]
  have e2 : r ^ (a - 1 - 1) = r ^ a / r / r := by
    rw [zpow_sub₀ hr0, zpow_one, e1]
  rw [e1, e2, hc]
  push_cast
  field_simp
  ring

/-! ### The power Green operators -/

/-- **The power Green operator** for `∂² + (3/r)∂ − c/r²`, `c = a² + 2a`, on `ν = s^m` away from
resonance: `ω = r^{m+2}`, `ω' = (|a| + 1) r^{m+1}`. -/
theorem exists_originGreen_zpow (δ : ℝ) {c : ℝ} (a m : ℤ) (hc : c = (a : ℝ) ^ 2 + 2 * a)
    (h₁ : a + m + 4 ≠ 0) (h₂ : m + 2 - a ≠ 0) :
    ∃ T T' : (ℝ → ℝ) → ℝ → ℝ, OriginGreen δ c T T' (fun s ↦ s ^ m) (fun r ↦ r ^ (m + 2))
      (fun r ↦ (|(a : ℝ)| + 1) * r ^ (m + 1)) := by
  set N₁ : ℝ := |((a + m + 3 + 1 : ℤ) : ℝ)| with hN₁
  set N₂ : ℝ := |((m + 1 - a + 1 : ℤ) : ℝ)| with hN₂
  have hN₁1 : 1 ≤ N₁ := one_le_abs_intCast (by omega)
  have hN₂1 : 1 ≤ N₂ := one_le_abs_intCast (by omega)
  have hA : ∀ r ∈ Ioo 0 δ, (fun r : ℝ ↦ r ^ a) r ≠ 0 ∧
      HasDerivAt (fun r : ℝ ↦ r ^ a) ((fun r : ℝ ↦ (a : ℝ) * r ^ (a - 1)) r) r ∧
      HasDerivAt (fun r : ℝ ↦ (a : ℝ) * r ^ (a - 1))
        (-(3 / r) * (fun r : ℝ ↦ (a : ℝ) * r ^ (a - 1)) r + c / r ^ 2 *
          (fun r : ℝ ↦ r ^ a) r) r :=
    fun r hr ↦ ⟨zpow_ne_zero _ hr.1.ne', zpow_euler a hc hr.1⟩
  refine ⟨_, _, (originGreen_of (b₁ := decide (a + m + 3 + 1 < 0))
    (b₂ := decide (m + 1 - a + 1 < 0)) hA (ν := fun s ↦ s ^ m)
    (p₁ := fun s ↦ 1 * s ^ (a + m + 3))
    (σ₁ := fun t ↦ 1 * (t ^ (a + m + 3 + 1) / N₁))
    (p₂ := fun s ↦ N₁⁻¹ * s ^ (m + 1 - a))
    (σ₂ := fun t ↦ N₁⁻¹ * (t ^ (m + 1 - a + 1) / N₂)) ?_
    (zpow_layer zero_le_one (by omega)) ?_
    (zpow_layer (inv_nonneg.mpr (by linarith)) (by omega))).mono ?_ ?_⟩
  · intro s hs
    have hs0 := hs.1
    rw [abs_of_pos (by positivity), one_mul, ← zpow_natCast,
      zpow_mul_zpow_eq hs0.ne' (k := a + 3) (by push_cast; ring),
      zpow_mul_zpow_eq hs0.ne' (k := a + m + 3) (by ring)]
  · intro s hs
    have hs0 := hs.1.ne'
    have e : s ^ (a + m + 3 + 1) = ((s ^ a) ^ 2 * s ^ 3) * s ^ (m + 1 - a) := by
      rw [← zpow_natCast, ← zpow_natCast, ← zpow_mul,
        zpow_mul_zpow_eq hs0 (k := a * (2 : ℕ) + (3 : ℕ)) rfl,
        zpow_mul_zpow_eq hs0 (k := a + m + 3 + 1) (by push_cast; ring)]
    rw [e]
    have : (s ^ a) ^ 2 * s ^ 3 ≠ 0 := by positivity
    apply le_of_eq
    field_simp
  · intro r hr
    have hr0 := hr.1
    have e : r ^ a * (r ^ (m + 1 - a + 1)) = r ^ (m + 2) := zpow_mul_zpow_eq hr0.ne' (by ring)
    rw [abs_of_pos (zpow_pos hr0 a)]
    have hp : 0 < r ^ (m + 2) := zpow_pos hr0 _
    calc r ^ a * (N₁⁻¹ * (r ^ (m + 1 - a + 1) / N₂)) = r ^ (m + 2) * (N₁⁻¹ * N₂⁻¹) := by
          rw [← e]; field_simp
      _ ≤ r ^ (m + 2) * (1 * 1) := by
          gcongr
          · exact inv_le_one_of_one_le₀ hN₁1
          · exact inv_le_one_of_one_le₀ hN₂1
      _ = r ^ (m + 2) := by ring
  · intro r hr
    have hr0 := hr.1
    have e1 : r ^ (a - 1) * (r ^ (m + 1 - a + 1)) = r ^ (m + 1) :=
      zpow_mul_zpow_eq hr0.ne' (by ring)
    have e2 : r ^ (a + m + 3 + 1) = (r ^ a * r ^ 3) * r ^ (m + 1) := by
      rw [← zpow_natCast, zpow_mul_zpow_eq hr0.ne' (k := a + (3 : ℕ)) rfl,
        zpow_mul_zpow_eq hr0.ne' (k := a + m + 3 + 1) (by push_cast; ring)]
    have hp : 0 < r ^ (m + 1) := zpow_pos hr0 _
    have hA0 : 0 < r ^ a * r ^ 3 := by positivity
    rw [abs_mul, abs_of_pos (zpow_pos hr0 (a - 1)), abs_of_pos hA0, e2]
    calc |(a : ℝ)| * r ^ (a - 1) * (N₁⁻¹ * (r ^ (m + 1 - a + 1) / N₂)) +
          (r ^ a * r ^ 3)⁻¹ * (1 * (r ^ a * r ^ 3 * r ^ (m + 1) / N₁))
        = |(a : ℝ)| * r ^ (m + 1) * (N₁⁻¹ * N₂⁻¹) + r ^ (m + 1) * N₁⁻¹ := by
          rw [← e1]; field_simp
      _ ≤ |(a : ℝ)| * r ^ (m + 1) * (1 * 1) + r ^ (m + 1) * 1 := by
          have h1 := inv_le_one_of_one_le₀ hN₁1
          have h2 := inv_le_one_of_one_le₀ hN₂1
          gcongr
      _ = (|(a : ℝ)| + 1) * r ^ (m + 1) := by ring

/-! ### The logarithmic Green operator -/

/-- **The resonant Green operator** (erratum E-2): `c = 0`, `A = 1`, on `ν = s⁻²`, with
`ω = −log r / 2`, `ω' = r⁻¹ / 2`, for `δ ≤ 1`. -/
theorem exists_originGreen_log {δ : ℝ} (hδ : δ ≤ 1) :
    ∃ T T' : (ℝ → ℝ) → ℝ → ℝ, OriginGreen δ 0 T T' (fun s ↦ s ^ (-2 : ℤ))
      (fun r ↦ -log r / 2) (fun r ↦ r ^ (-1 : ℤ) / 2) := by
  have hA : ∀ r ∈ Ioo 0 δ, (fun _ : ℝ ↦ (1 : ℝ)) r ≠ 0 ∧
      HasDerivAt (fun _ : ℝ ↦ (1 : ℝ)) ((fun _ : ℝ ↦ (0 : ℝ)) r) r ∧
      HasDerivAt (fun _ : ℝ ↦ (0 : ℝ))
        (-(3 / r) * (fun _ : ℝ ↦ (0 : ℝ)) r + 0 / r ^ 2 * (fun _ : ℝ ↦ (1 : ℝ)) r) r :=
    fun r _ ↦ ⟨one_ne_zero, hasDerivAt_const _ _, (hasDerivAt_const _ _).congr_deriv (by ring)⟩
  refine ⟨_, _, (originGreen_of (b₁ := false) (b₂ := true) hA (ν := fun s ↦ s ^ (-2 : ℤ))
    (p₁ := fun s ↦ s) (σ₁ := fun t ↦ t ^ 2 / 2) (p₂ := fun s ↦ s⁻¹ / 2)
    (σ₂ := fun t ↦ -log t / 2) ?_ ?_ ?_ ?_).mono ?_ ?_⟩
  · intro s hs
    have := hs.1
    rw [one_mul, abs_of_pos (by positivity), zpow_neg, zpow_ofNat]
    apply le_of_eq
    field_simp
  · refine head_layer_le (P := fun t ↦ t ^ 2 / 2) continuous_id (by fun_prop)
      (fun s _ ↦ ?_) (by simp) fun t _ ↦ le_rfl
    exact ((hasDerivAt_pow 2 s).div_const 2).congr_deriv (by ring)
  · intro s hs
    have := hs.1.ne'
    exact le_of_eq (by field_simp)
  · refine tail_layer_le (P := fun t ↦ log t / 2)
      ((continuousOn_inv₀.mono fun s hs ↦ ne_of_gt (mem_Ioi.mp hs)).div_const 2)
      ((continuousOn_log.mono fun s hs ↦ ne_of_gt (mem_Ioi.mp hs)).div_const 2)
      (fun s hs ↦ ((hasDerivAt_log hs.ne').div_const 2).congr_deriv (by field_simp))
      fun t ht ↦ ?_
    have : log δ ≤ 0 := log_nonpos (ht.1.trans ht.2).le hδ
    linarith
  · intro r _
    rw [abs_one, one_mul]
  · intro r hr
    have := hr.1
    rw [abs_zero, zero_mul, zero_add, one_mul, abs_of_pos (by positivity), zpow_neg, zpow_one]
    apply le_of_eq
    field_simp

end GLSolvability.HigherModeOrigin
