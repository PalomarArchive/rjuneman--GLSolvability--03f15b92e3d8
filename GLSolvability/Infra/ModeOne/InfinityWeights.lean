/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
import GLSolvability.Infra.ModeOne.InfinityGreen

/-!
# Weighted Green operators at infinity

Node T3 of `BLUEPRINT.md` (Lemma 3.6 of the paper).

The six instances of `EulerGreen` and `ExpGreen` used for the three columns of Lemma 3.6:
the weights `ν` of the right-hand side and the resulting weights `ω`, `ω'` of the solution and
its derivative, for the algebraic column (`s⁻⁴`, `s^{−7/2}`), the growing column
(`s^{−7/2} e^{√2 s}`, `s⁻² e^{√2 s}`; heads from `R ≥ 7`) and the decaying column
(`s^{−7/2} e^{−√2 s}`, `s⁻² e^{−√2 s}`; tails).

## Main results

* `eulerGreen_decay`
* `eulerGreen_poly`
* `eulerGreen_grow`
* `expGreen_decay`
* `expGreen_poly`
* `expGreen_grow`
-/

open Set Filter Topology Real MeasureTheory

namespace GLSolvability.ModeOneInfinity

/-! ### The six weighted inverses used for the columns -/

private theorem npow_mul_rpow {s : ℝ} (hs : 0 < s) (n : ℕ) (a : ℝ) :
    s ^ n * s ^ a = s ^ (a + n) := by
  rw [Real.rpow_add hs, Real.rpow_natCast, mul_comm]

private theorem inv_npow_mul_rpow {s : ℝ} (hs : 0 < s) (n : ℕ) (a : ℝ) :
    (s ^ n)⁻¹ * s ^ a = s ^ (a - n) := by
  rw [Real.rpow_sub hs, Real.rpow_natCast, div_eq_inv_mul]

private theorem rpow_div_npow {s : ℝ} (hs : 0 < s) (n : ℕ) (a : ℝ) :
    s ^ a / s ^ n = s ^ (a - n) := by
  rw [Real.rpow_sub hs, Real.rpow_natCast]

private theorem rpow_le_rpow_of_one_le {s a b : ℝ} (hs : 1 ≤ s) (hab : a ≤ b) : s ^ a ≤ s ^ b :=
  Real.rpow_le_rpow_of_exponent_le hs hab

private theorem layerSet_true (R t : ℝ) : layerSet true R t = Ioi t := rfl

private theorem layerSet_false (R t : ℝ) : layerSet false R t = Ioc R t := rfl

private theorem sqrt_two_mul_self : √2 * √2 = 2 := Real.mul_self_sqrt (by norm_num)

/-- The tail Euler inverse on `s^{−7/2} e^{−√2 s}`: `ω = r^{−7/2} e^{−√2 r}/2`,
`ω' = 2 r^{−7/2} e^{−√2 r}`. -/
theorem eulerGreen_decay {R : ℝ} (hR : 1 ≤ R) :
    EulerGreen R (eulerOp true R) (eulerOp' true R)
      (fun s ↦ s ^ (-(7 / 2 : ℝ)) * exp (-(√2 * s)))
      (fun r ↦ r ^ (-(7 / 2 : ℝ)) * exp (-(√2 * r)) / 2)
      (fun r ↦ 2 * (r ^ (-(7 / 2 : ℝ)) * exp (-(√2 * r)))) := by
  have hR0 : 0 < R := by linarith
  have hs2 : (0 : ℝ) < √2 := by positivity
  refine (eulerGreen_of (b := true) hR0
    (p₁ := fun s ↦ s ^ (-(3 / 2 : ℝ)) * exp (-(√2 * s)))
    (σ₁ := fun t ↦ t ^ (-(3 / 2 : ℝ)) * exp (-(√2 * t)) / √2)
    (p₂ := fun s ↦ s ^ (-(9 / 2 : ℝ)) * exp (-(√2 * s)) / √2)
    (σ₂ := fun t ↦ t ^ (-(9 / 2 : ℝ)) * exp (-(√2 * t)) / 2) ?_ ?_ ?_ ?_).mono ?_ ?_
  · intro s hs
    have hs0 : 0 < s := hR0.trans hs
    rw [abs_of_pos (by positivity), ← mul_assoc, npow_mul_rpow hs0]
    norm_num
  · intro t ht
    rw [layerSet_true]
    exact integral_Ioi_rpow_mul_exp_le (hR0.trans ht) (by norm_num) hs2
  · intro s hs
    have hs0 : 0 < s := hR0.trans hs
    rw [abs_of_pos (by positivity), mul_div_assoc', ← mul_assoc, inv_npow_mul_rpow hs0]
    norm_num
  · intro t ht
    rw [layerSet_true]
    obtain ⟨hi, hb⟩ := integral_Ioi_rpow_mul_exp_le (a := 9 / 2) (hR0.trans ht) (by norm_num) hs2
    refine ⟨hi.div_const _, ?_⟩
    rw [integral_div]
    calc (∫ s in Ioi t, s ^ (-(9 / 2 : ℝ)) * exp (-(√2 * s))) / √2
        ≤ t ^ (-(9 / 2 : ℝ)) * exp (-(√2 * t)) / √2 / √2 := by gcongr
      _ = t ^ (-(9 / 2 : ℝ)) * exp (-(√2 * t)) / 2 := by
        rw [div_div, sqrt_two_mul_self]
  · intro r hr
    have hr0 : 0 < r := hR0.trans hr
    have e : r * r ^ (-(9 / 2 : ℝ)) = r ^ (-(7 / 2 : ℝ)) := by
      rw [show (-(7 / 2 : ℝ)) = 1 + -(9 / 2) by norm_num, Real.rpow_add hr0, Real.rpow_one]
    exact le_of_eq (by rw [← e]; ring)
  · intro r hr
    have hr0 : 0 < r := hR0.trans hr
    have hr1 : 1 ≤ r := hR.trans hr.le
    have e1 : r ^ (-(9 / 2 : ℝ)) = r ^ (-(7 / 2 : ℝ)) / r := by
      rw [← Real.rpow_sub_one hr0.ne']; norm_num
    have e2 : r ^ (-(3 / 2 : ℝ)) * exp (-(√2 * r)) / √2 / r ^ 2 =
        r ^ (-(7 / 2 : ℝ)) * exp (-(√2 * r)) / √2 := by
      rw [div_right_comm, mul_div_right_comm, rpow_div_npow hr0]; norm_num
    rw [e2, e1]
    have hX : 0 ≤ r ^ (-(7 / 2 : ℝ)) * exp (-(√2 * r)) := by positivity
    have h1 : r ^ (-(7 / 2 : ℝ)) / r * exp (-(√2 * r)) / 2 ≤
        r ^ (-(7 / 2 : ℝ)) * exp (-(√2 * r)) := by
      rw [div_mul_eq_mul_div, div_div]
      exact div_le_self hX (by nlinarith)
    have h2 : r ^ (-(7 / 2 : ℝ)) * exp (-(√2 * r)) / √2 ≤
        r ^ (-(7 / 2 : ℝ)) * exp (-(√2 * r)) :=
      div_le_self hX (Real.one_le_sqrt.mpr (by norm_num))
    linarith

private theorem seven_fifths_le_sqrt_two : (7 / 5 : ℝ) ≤ √2 := by
  rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num

private theorem sqrt_two_le_three_halves : √2 ≤ 3 / 2 := by
  rw [Real.sqrt_le_left (by norm_num)]; norm_num

private theorem one_le_sqrt_two : (1 : ℝ) ≤ √2 := Real.one_le_sqrt.mpr (by norm_num)

/-- The tail Euler inverse on `s⁻⁴`: `ω = r⁻²/3`, `ω' = 2 r⁻³`. -/
theorem eulerGreen_poly {R : ℝ} (hR : 1 ≤ R) :
    EulerGreen R (eulerOp true R) (eulerOp' true R) (fun s ↦ s ^ (-4 : ℝ))
      (fun r ↦ r ^ (-2 : ℝ) / 3) (fun r ↦ 2 * r ^ (-3 : ℝ)) := by
  have hR0 : 0 < R := by linarith
  refine (eulerGreen_of (b := true) hR0 (p₁ := fun s ↦ s ^ (-2 : ℝ))
    (σ₁ := fun t ↦ t ^ (-1 : ℝ)) (p₂ := fun s ↦ s ^ (-4 : ℝ))
    (σ₂ := fun t ↦ t ^ (-3 : ℝ) / 3) ?_ ?_ ?_ ?_).mono ?_ ?_
  · intro s hs
    have hs0 : 0 < s := hR0.trans hs
    rw [abs_of_pos (by positivity), npow_mul_rpow hs0]; norm_num
  · intro t ht
    rw [layerSet_true]
    obtain ⟨hi, hb⟩ := integral_Ioi_rpow_le (a := 2) (hR0.trans ht) (by norm_num)
    exact ⟨hi, hb.trans_eq (by norm_num)⟩
  · intro s hs
    have hs0 : 0 < s := hR0.trans hs
    rw [abs_of_pos (by positivity), inv_npow_mul_rpow hs0]; norm_num
  · intro t ht
    rw [layerSet_true]
    obtain ⟨hi, hb⟩ := integral_Ioi_rpow_le (a := 4) (hR0.trans ht) (by norm_num)
    exact ⟨hi, hb.trans_eq (by norm_num)⟩
  · intro r hr
    have hr0 : 0 < r := hR0.trans hr
    have e : r * r ^ (-3 : ℝ) = r ^ (-2 : ℝ) := by
      rw [show (-2 : ℝ) = 1 + -3 by norm_num, Real.rpow_add hr0, Real.rpow_one]
    exact le_of_eq (by rw [← e]; ring)
  · intro r hr
    have hr0 : 0 < r := hR0.trans hr
    have e : r ^ (-1 : ℝ) / r ^ 2 = r ^ (-3 : ℝ) := by rw [rpow_div_npow hr0]; norm_num
    rw [e]
    have : 0 ≤ r ^ (-3 : ℝ) := by positivity
    linarith

/-- The head Euler inverse on `s^{−7/2} e^{√2 s}`: `ω = 2 r^{−7/2} e^{√2 r}`,
`ω' = 4 r^{−7/2} e^{√2 r}`. -/
theorem eulerGreen_grow {R : ℝ} (hR : 7 ≤ R) :
    EulerGreen R (eulerOp false R) (eulerOp' false R)
      (fun s ↦ s ^ (-(7 / 2 : ℝ)) * exp (√2 * s))
      (fun r ↦ 2 * (r ^ (-(7 / 2 : ℝ)) * exp (√2 * r)))
      (fun r ↦ 4 * (r ^ (-(7 / 2 : ℝ)) * exp (√2 * r))) := by
  have hR0 : 0 < R := by linarith
  have hs2 : (0 : ℝ) < √2 := by positivity
  have h75 := seven_fifths_le_sqrt_two
  have hk : 2 / √2 * (2 / √2) = 2 := by rw [div_mul_div_comm, sqrt_two_mul_self]; norm_num
  have hk1 : 2 / √2 ≤ 2 := div_le_self (by norm_num) one_le_sqrt_two
  refine (eulerGreen_of (b := false) hR0
    (p₁ := fun s ↦ s ^ (-(3 / 2 : ℝ)) * exp (√2 * s))
    (σ₁ := fun t ↦ 2 / √2 * (t ^ (-(3 / 2 : ℝ)) * exp (√2 * t)))
    (p₂ := fun s ↦ 2 / √2 * (s ^ (-(9 / 2 : ℝ)) * exp (√2 * s)))
    (σ₂ := fun t ↦ 2 / √2 * (2 / √2 * (t ^ (-(9 / 2 : ℝ)) * exp (√2 * t)))) ?_ ?_ ?_ ?_).mono
    ?_ ?_
  · intro s hs
    have hs0 : 0 < s := hR0.trans hs
    rw [abs_of_pos (by positivity), ← mul_assoc, npow_mul_rpow hs0]
    norm_num
  · intro t ht
    rw [layerSet_false]
    exact integral_Ioc_rpow_mul_exp_le hR0 ht.le hs2 (by nlinarith)
  · intro s hs
    have hs0 : 0 < s := hR0.trans hs
    rw [abs_of_pos (by positivity), mul_left_comm, ← mul_assoc (s ^ 3)⁻¹,
      inv_npow_mul_rpow hs0]
    norm_num
  · intro t ht
    rw [layerSet_false]
    obtain ⟨hi, hb⟩ := integral_Ioc_rpow_mul_exp_le (a := 9 / 2) hR0 ht.le hs2 (by nlinarith)
    refine ⟨hi.const_mul _, ?_⟩
    rw [integral_const_mul]
    gcongr
  · intro r hr
    have hr0 : 0 < r := hR0.trans hr
    have e : r * r ^ (-(9 / 2 : ℝ)) = r ^ (-(7 / 2 : ℝ)) := by
      rw [show (-(7 / 2 : ℝ)) = 1 + -(9 / 2) by norm_num, Real.rpow_add hr0, Real.rpow_one]
    refine le_of_eq ?_
    calc r * (2 / √2 * (2 / √2 * (r ^ (-(9 / 2 : ℝ)) * exp (√2 * r)))) =
        (2 / √2 * (2 / √2)) * (r * r ^ (-(9 / 2 : ℝ))) * exp (√2 * r) := by ring
      _ = 2 * (r ^ (-(7 / 2 : ℝ)) * exp (√2 * r)) := by rw [hk, e]; ring
  · intro r hr
    have hr0 : 0 < r := hR0.trans hr
    have hr1 : 1 ≤ r := by linarith
    have e : 2 / √2 * (r ^ (-(3 / 2 : ℝ)) * exp (√2 * r)) / r ^ 2 =
        2 / √2 * (r ^ (-(7 / 2 : ℝ)) * exp (√2 * r)) := by
      rw [mul_div_assoc, mul_div_right_comm, rpow_div_npow hr0]; norm_num
    rw [e, ← mul_assoc, hk]
    have h97 : r ^ (-(9 / 2 : ℝ)) ≤ r ^ (-(7 / 2 : ℝ)) :=
      rpow_le_rpow_of_one_le hr1 (by norm_num)
    have hX : 0 ≤ r ^ (-(7 / 2 : ℝ)) * exp (√2 * r) := by positivity
    have h1 : 2 * (r ^ (-(9 / 2 : ℝ)) * exp (√2 * r)) ≤
        2 * (r ^ (-(7 / 2 : ℝ)) * exp (√2 * r)) := by
      gcongr
    have h2 : 2 / √2 * (r ^ (-(7 / 2 : ℝ)) * exp (√2 * r)) ≤
        2 * (r ^ (-(7 / 2 : ℝ)) * exp (√2 * r)) := mul_le_mul_of_nonneg_right hk1 hX
    linarith

private theorem exp_mul_exp_neg (x : ℝ) : exp x * exp (-x) = 1 := by
  rw [← exp_add, add_neg_cancel, exp_zero]

/-- The decaying inverse of `∂² − 2` on `s⁻² e^{−√2 s}`: `ω = r⁻¹ e^{−√2 r}/2`,
`ω' = 2 r⁻¹ e^{−√2 r}`. -/
theorem expGreen_decay {R : ℝ} (hR : 1 ≤ R) :
    ExpGreen R (expTail R) (expTail' R) (fun s ↦ s ^ (-2 : ℝ) * exp (-(√2 * s)))
      (fun r ↦ r ^ (-1 : ℝ) * exp (-(√2 * r)) / 2)
      (fun r ↦ 2 * (r ^ (-1 : ℝ) * exp (-(√2 * r)))) := by
  have hR0 : 0 < R := by linarith
  have hs2 : (0 : ℝ) < √2 := by positivity
  refine (expGreen_tail (R := R) (p₁ := fun s ↦ s ^ (-2 : ℝ)) (σ₁ := fun t ↦ t ^ (-1 : ℝ))
    (p₂ := fun s ↦ s ^ (-1 : ℝ) * exp (-(2 * √2 * s)))
    (σ₂ := fun t ↦ t ^ (-1 : ℝ) * exp (-(2 * √2 * t)) / (2 * √2)) ?_ ?_ ?_ ?_).mono ?_ ?_
  · intro s _
    rw [abs_of_pos (exp_pos _), mul_left_comm, exp_mul_exp_neg, mul_one]
  · intro t ht
    rw [layerSet_true]
    obtain ⟨hi, hb⟩ := integral_Ioi_rpow_le (a := 2) (hR0.trans ht) (by norm_num)
    exact ⟨hi, hb.trans_eq (by norm_num)⟩
  · intro s _
    rw [abs_of_pos (exp_pos _), mul_comm]
  · intro t ht
    rw [layerSet_true]
    exact integral_Ioi_rpow_mul_exp_le (hR0.trans ht) (by norm_num) (by positivity)
  · intro r hr
    have hr0 : 0 < r := hR0.trans hr
    have e : exp (√2 * r) * exp (-(2 * √2 * r)) = exp (-(√2 * r)) := exp_sqrt_two_cancel r
    have : exp (√2 * r) * (r ^ (-1 : ℝ) * exp (-(2 * √2 * r)) / (2 * √2)) =
        r ^ (-1 : ℝ) * exp (-(√2 * r)) / 2 / √2 := by
      rw [← e]; field_simp
    rw [this]
    exact div_le_self (by positivity) one_le_sqrt_two
  · intro r hr
    have hr0 : 0 < r := hR0.trans hr
    have e : exp (√2 * r) * exp (-(2 * √2 * r)) = exp (-(√2 * r)) := exp_sqrt_two_cancel r
    have : √2 * exp (√2 * r) * (r ^ (-1 : ℝ) * exp (-(2 * √2 * r)) / (2 * √2)) +
        exp (-(√2 * r)) * r ^ (-1 : ℝ) = 3 / 2 * (r ^ (-1 : ℝ) * exp (-(√2 * r))) := by
      rw [← e]; field_simp; ring
    rw [this]
    have hX : 0 ≤ r ^ (-1 : ℝ) * exp (-(√2 * r)) := by positivity
    linarith

/-- The mixed inverse of `∂² − 2` on `s⁻² e^{√2 s}`: `ω = r⁻¹ e^{√2 r}`, `ω' = 2 r⁻¹ e^{√2 r}`. -/
theorem expGreen_grow {R : ℝ} (hR : 7 ≤ R) :
    ExpGreen R (expMixed R) (expMixed' R) (fun s ↦ s ^ (-2 : ℝ) * exp (√2 * s))
      (fun r ↦ r ^ (-1 : ℝ) * exp (√2 * r)) (fun r ↦ 2 * (r ^ (-1 : ℝ) * exp (√2 * r))) := by
  have hR0 : 0 < R := by linarith
  have hs2 : (0 : ℝ) < √2 := by positivity
  have h1 := one_le_sqrt_two
  refine (expGreen_mixed (R := R) (p₁ := fun s ↦ s ^ (-2 : ℝ)) (σ₁ := fun t ↦ t ^ (-1 : ℝ))
    (p₂ := fun s ↦ s ^ (-1 : ℝ) * exp (2 * √2 * s))
    (σ₂ := fun t ↦ 2 / (2 * √2) * (t ^ (-1 : ℝ) * exp (2 * √2 * t))) ?_ ?_ ?_ ?_).mono ?_ ?_
  · intro s _
    rw [abs_of_pos (exp_pos _), mul_left_comm, mul_comm (exp _), exp_mul_exp_neg, mul_one]
  · intro t ht
    rw [layerSet_true]
    obtain ⟨hi, hb⟩ := integral_Ioi_rpow_le (a := 2) (hR0.trans ht) (by norm_num)
    exact ⟨hi, hb.trans_eq (by norm_num)⟩
  · intro s _
    rw [abs_of_pos (exp_pos _), mul_comm]
  · intro t ht
    rw [layerSet_false]
    exact integral_Ioc_rpow_mul_exp_le hR0 ht.le (by positivity) (by nlinarith)
  · intro r hr
    have hr0 : 0 < r := hR0.trans hr
    have e : exp (-(√2 * r)) * exp (2 * √2 * r) = exp (√2 * r) := exp_sqrt_two_cancel' r
    have : exp (-(√2 * r)) * (2 / (2 * √2) * (r ^ (-1 : ℝ) * exp (2 * √2 * r))) =
        r ^ (-1 : ℝ) * exp (√2 * r) / √2 := by
      rw [← e]; field_simp
    rw [this]
    exact div_le_self (by positivity) h1
  · intro r _
    have e : exp (-(√2 * r)) * exp (2 * √2 * r) = exp (√2 * r) := exp_sqrt_two_cancel' r
    refine le_of_eq ?_
    rw [← e]; field_simp; ring

/-- The mixed inverse of `∂² − 2` on `s^{−7/2}`: `ω = r^{−7/2}`, `ω' = 3 r^{−7/2}`. -/
theorem expGreen_poly {R : ℝ} (hR : 7 ≤ R) :
    ExpGreen R (expMixed R) (expMixed' R) (fun s ↦ s ^ (-(7 / 2 : ℝ)))
      (fun r ↦ r ^ (-(7 / 2 : ℝ))) (fun r ↦ 3 * r ^ (-(7 / 2 : ℝ))) := by
  have hR0 : 0 < R := by linarith
  have hs2 : (0 : ℝ) < √2 := by positivity
  have h75 := seven_fifths_le_sqrt_two
  refine (expGreen_mixed (R := R) (p₁ := fun s ↦ s ^ (-(7 / 2 : ℝ)) * exp (-(√2 * s)))
    (σ₁ := fun t ↦ t ^ (-(7 / 2 : ℝ)) * exp (-(√2 * t)) / √2)
    (p₂ := fun s ↦ s ^ (-(7 / 2 : ℝ)) * exp (√2 * s) / √2)
    (σ₂ := fun t ↦ t ^ (-(7 / 2 : ℝ)) * exp (√2 * t)) ?_ ?_ ?_ ?_).mono ?_ ?_
  · intro s _
    rw [abs_of_pos (exp_pos _), mul_comm]
  · intro t ht
    rw [layerSet_true]
    exact integral_Ioi_rpow_mul_exp_le (hR0.trans ht) (by norm_num) hs2
  · intro s _
    have e : exp (2 * √2 * s) * exp (-(√2 * s)) = exp (√2 * s) := by
      rw [← exp_add]; ring_nf
    rw [abs_of_pos (exp_pos _), ← e]
    field_simp
    ring_nf
    exact le_refl _
  · intro t ht
    rw [layerSet_false]
    obtain ⟨hi, hb⟩ := integral_Ioc_rpow_mul_exp_le (a := 7 / 2) hR0 ht.le hs2 (by nlinarith)
    refine ⟨hi.div_const _, ?_⟩
    rw [integral_div]
    calc (∫ s in Ioc R t, s ^ (-(7 / 2 : ℝ)) * exp (√2 * s)) / √2
        ≤ 2 / √2 * (t ^ (-(7 / 2 : ℝ)) * exp (√2 * t)) / √2 := by gcongr
      _ = t ^ (-(7 / 2 : ℝ)) * exp (√2 * t) := by
        field_simp
        rw [Real.sq_sqrt (by norm_num)]
  · intro r _
    refine le_of_eq ?_
    rw [show exp (-(√2 * r)) * (r ^ (-(7 / 2 : ℝ)) * exp (√2 * r)) =
      r ^ (-(7 / 2 : ℝ)) * (exp (√2 * r) * exp (-(√2 * r))) by ring, exp_mul_exp_neg, mul_one]
  · intro r hr
    have hr0 : 0 < r := hR0.trans hr
    have hX : 0 ≤ r ^ (-(7 / 2 : ℝ)) := by positivity
    have : √2 * exp (-(√2 * r)) * (r ^ (-(7 / 2 : ℝ)) * exp (√2 * r)) +
        exp (√2 * r) * (r ^ (-(7 / 2 : ℝ)) * exp (-(√2 * r)) / √2) =
        (√2 + 1 / √2) * r ^ (-(7 / 2 : ℝ)) := by
      have e := exp_mul_exp_neg (√2 * r)
      calc _ = (√2 + 1 / √2) * r ^ (-(7 / 2 : ℝ)) * (exp (√2 * r) * exp (-(√2 * r))) := by ring
        _ = _ := by rw [e, mul_one]
    rw [this]
    have h2 : 1 / √2 ≤ 1 := by rw [div_le_one hs2]; exact one_le_sqrt_two
    have h3 := sqrt_two_le_three_halves
    nlinarith

end GLSolvability.ModeOneInfinity
