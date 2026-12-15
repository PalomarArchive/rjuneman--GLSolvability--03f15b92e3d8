/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
import GLSolvability.Infra.HigherModes.InfinityGreen

/-!
# Weighted Green operators of mode `k` at infinity

Node H2 of `BLUEPRINT.md` (Lemma 4.6 of the paper). The instances of `EulerKGreen` and
`ExpGreen` used for the four columns:
* `E_k⁻¹` on `s^{−k−5}` (both layers tails) and on `s^{k−5}` (inner head, outer tail; `k ≥ 2`):
  `ω = r^{m−3}/3`, `ω' = 2 r^{m−4}` with `m = ∓k`;
* `E_k⁻¹` on `s^{−7/2} e^{±√2 s}` (heads for `+`, tails for `−`): `ω = 2 r^{−7/2} e^{±√2 r}`,
  `ω' = 4 r^{−7/2} e^{±√2 r}`;
* `(∂² − 2)⁻¹` (T3's mixed inverse) on `s^b` for any real `b` with `2|b| ≤ R`: `ω = 2 r^b`,
  `ω' = 5 r^b`.

## Main results

* `eulerKGreen_poly_decay`, `eulerKGreen_poly_grow`
* `eulerKGreen_exp_grow`, `eulerKGreen_exp_decay`
* `expGreen_rpow`
-/

open Set Filter Topology Real MeasureTheory

namespace GLSolvability.HigherModeInfinity

open GLSolvability.ModeOneInfinity

private theorem layerSet_true' (R t : ℝ) : layerSet true R t = Ioi t := rfl

private theorem layerSet_false' (R t : ℝ) : layerSet false R t = Ioc R t := rfl

private theorem npow_mul_rpow_eq {s : ℝ} (hs : 0 < s) (n : ℕ) {a b : ℝ} (h : a + n = b) :
    s ^ n * s ^ a = s ^ b := by
  rw [← h, Real.rpow_add hs, Real.rpow_natCast, mul_comm]

private theorem inv_npow_mul_rpow_eq {s : ℝ} (hs : 0 < s) (n : ℕ) {a b : ℝ} (h : a - n = b) :
    (s ^ n)⁻¹ * s ^ a = s ^ b := by
  rw [← h, Real.rpow_sub hs, Real.rpow_natCast, div_eq_inv_mul]

private theorem rpow_div_npow_eq {s : ℝ} (hs : 0 < s) (n : ℕ) {a b : ℝ} (h : a - n = b) :
    s ^ a / s ^ n = s ^ b := by
  rw [← h, Real.rpow_sub hs, Real.rpow_natCast]

private theorem npow_div_mul_rpow_eq {s : ℝ} (hs : 0 < s) (n : ℕ) {a b : ℝ} (h : a + n - 1 = b) :
    s ^ n / s * s ^ a = s ^ b := by
  rw [← h, Real.rpow_sub hs, Real.rpow_add hs, Real.rpow_natCast, Real.rpow_one]; ring

private theorem one_le_sqrt_two' : (1 : ℝ) ≤ √2 := Real.one_le_sqrt.mpr (by norm_num)

private theorem sqrt_two_mul_self' : √2 * √2 = 2 := Real.mul_self_sqrt (by norm_num)

/-! ### Polynomial weights for `E_k` -/

/-- The tail Euler inverse on `s^{−k−5}`: `ω = r^{−k−3}/3`, `ω' = 2 r^{−k−4}`. -/
theorem eulerKGreen_poly_decay (k : ℕ) {R : ℝ} (hR : 1 ≤ R) :
    EulerKGreen k R (eulerKOp k true true R) (eulerKOp' k true true R)
      (fun s ↦ s ^ (-(k : ℝ) - 5)) (fun r ↦ r ^ (-(k : ℝ) - 5 + 2) / 3)
      (fun r ↦ 2 * r ^ (-(k : ℝ) - 5 + 1)) := by
  have hR0 : 0 < R := by linarith
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  refine (eulerKGreen_of (b₁ := true) (b₂ := true) hR0 (p₁ := fun s ↦ s ^ (-4 : ℝ))
    (σ₁ := fun t ↦ t ^ (-3 : ℝ) / 3) (p₂ := fun s ↦ s ^ (-(2 * (k : ℝ) + 4)) / 3)
    (σ₂ := fun t ↦ t ^ (-(2 * (k : ℝ) + 4 - 1)) / (2 * (k : ℝ) + 4 - 1) / 3)
    ?_ ?_ ?_ ?_).mono ?_ ?_
  · intro s hs
    have hs0 : 0 < s := hR0.trans hs
    rw [abs_of_pos (by positivity), npow_mul_rpow_eq hs0 (k + 1) (b := -4) (by push_cast; ring)]
  · intro t ht
    rw [layerSet_true']
    obtain ⟨hi, hb⟩ := integral_Ioi_rpow_le (a := 4) (hR0.trans ht) (by norm_num)
    exact ⟨hi, hb.trans_eq (by norm_num)⟩
  · intro s hs
    have hs0 : 0 < s := hR0.trans hs
    rw [abs_of_pos (by positivity), mul_div_assoc',
      inv_npow_mul_rpow_eq hs0 (2 * k + 1) (b := -(2 * (k : ℝ) + 4)) (by push_cast; ring)]
  · intro t ht
    rw [layerSet_true']
    obtain ⟨hi, hb⟩ := integral_Ioi_rpow_le (a := 2 * (k : ℝ) + 4) (hR0.trans ht) (by linarith)
    refine ⟨hi.div_const 3, ?_⟩
    rw [integral_div]
    exact div_le_div_of_nonneg_right hb (by norm_num)
  · intro r hr
    have hr0 : 0 < r := hR0.trans hr
    have e : r ^ k * r ^ (-(2 * (k : ℝ) + 4 - 1)) = r ^ (-(k : ℝ) - 5 + 2) :=
      npow_mul_rpow_eq hr0 k (by ring)
    have hX : 0 < r ^ (-(k : ℝ) - 5 + 2) := by positivity
    calc r ^ k * (r ^ (-(2 * (k : ℝ) + 4 - 1)) / (2 * k + 4 - 1) / 3) =
          r ^ (-(k : ℝ) - 5 + 2) / (2 * k + 3) / 3 := by rw [← e]; ring
      _ ≤ r ^ (-(k : ℝ) - 5 + 2) / 3 := by
          gcongr; exact div_le_self hX.le (by linarith)
  · intro r hr
    have hr0 : 0 < r := hR0.trans hr
    have e1 : r ^ k / r * r ^ (-(2 * (k : ℝ) + 4 - 1)) = r ^ (-(k : ℝ) - 5 + 1) :=
      npow_div_mul_rpow_eq hr0 k (by ring)
    have e2 : r ^ (-3 : ℝ) / r ^ (k + 1) = r ^ (-(k : ℝ) - 5 + 1) :=
      rpow_div_npow_eq hr0 (k + 1) (by push_cast; ring)
    have hX : 0 < r ^ (-(k : ℝ) - 5 + 1) := by positivity
    have hc : (k : ℝ) / (3 * (2 * k + 3)) ≤ 1 := by
      rw [div_le_one (by positivity)]; linarith
    have t1 : (k : ℝ) * r ^ k / r * (r ^ (-(2 * (k : ℝ) + 4 - 1)) / (2 * k + 4 - 1) / 3) =
        (k : ℝ) / (3 * (2 * k + 3)) * r ^ (-(k : ℝ) - 5 + 1) := by
      rw [← e1, show (2 * (k : ℝ) + 4 - 1) = 2 * k + 3 by ring]
      field_simp
    have t2 : r ^ (-3 : ℝ) / 3 / r ^ (k + 1) = r ^ (-(k : ℝ) - 5 + 1) / 3 := by
      rw [← e2]; ring
    rw [t1, t2]
    nlinarith

/-- The mixed Euler inverse (inner head, outer tail) on `s^{k−5}`, `k ≥ 2`:
`ω = r^{k−3}/3`, `ω' = 2 r^{k−4}`. -/
theorem eulerKGreen_poly_grow {k : ℕ} (hk : 2 ≤ k) {R : ℝ} (hR : 1 ≤ R) :
    EulerKGreen k R (eulerKOp k false true R) (eulerKOp' k false true R)
      (fun s ↦ s ^ ((k : ℝ) - 5)) (fun r ↦ r ^ ((k : ℝ) - 5 + 2) / 3)
      (fun r ↦ 2 * r ^ ((k : ℝ) - 5 + 1)) := by
  have hR0 : 0 < R := by linarith
  have hk2 : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hd : 0 < 2 * (k : ℝ) - 4 + 1 := by linarith
  refine (eulerKGreen_of (b₁ := false) (b₂ := true) hR0
    (p₁ := fun s ↦ s ^ (2 * (k : ℝ) - 4))
    (σ₁ := fun t ↦ t ^ (2 * (k : ℝ) - 4 + 1) / (2 * (k : ℝ) - 4 + 1))
    (p₂ := fun s ↦ s ^ (-4 : ℝ) / (2 * (k : ℝ) - 4 + 1))
    (σ₂ := fun t ↦ t ^ (-3 : ℝ) / 3 / (2 * (k : ℝ) - 4 + 1)) ?_ ?_ ?_ ?_).mono ?_ ?_
  · intro s hs
    have hs0 : 0 < s := hR0.trans hs
    rw [abs_of_pos (by positivity),
      npow_mul_rpow_eq hs0 (k + 1) (b := 2 * (k : ℝ) - 4) (by push_cast; ring)]
  · intro t ht
    rw [layerSet_false']
    exact integral_Ioc_rpow_le hR0 ht.le (by linarith)
  · intro s hs
    have hs0 : 0 < s := hR0.trans hs
    rw [abs_of_pos (by positivity), mul_div_assoc',
      inv_npow_mul_rpow_eq hs0 (2 * k + 1) (b := -4) (by push_cast; ring)]
  · intro t ht
    rw [layerSet_true']
    obtain ⟨hi, hb⟩ := integral_Ioi_rpow_le (a := 4) (hR0.trans ht) (by norm_num)
    refine ⟨hi.div_const _, ?_⟩
    rw [integral_div]
    exact div_le_div_of_nonneg_right (hb.trans_eq (by norm_num)) hd.le
  · intro r hr
    have hr0 : 0 < r := hR0.trans hr
    have e : r ^ k * r ^ (-3 : ℝ) = r ^ ((k : ℝ) - 5 + 2) := npow_mul_rpow_eq hr0 k (by ring)
    have hX : 0 < r ^ ((k : ℝ) - 5 + 2) := by positivity
    calc r ^ k * (r ^ (-3 : ℝ) / 3 / (2 * (k : ℝ) - 4 + 1)) =
          r ^ ((k : ℝ) - 5 + 2) / 3 / (2 * (k : ℝ) - 4 + 1) := by rw [← e]; ring
      _ ≤ r ^ ((k : ℝ) - 5 + 2) / 3 := div_le_self (by positivity) (by linarith)
  · intro r hr
    have hr0 : 0 < r := hR0.trans hr
    have e1 : r ^ k / r * r ^ (-3 : ℝ) = r ^ ((k : ℝ) - 5 + 1) :=
      npow_div_mul_rpow_eq hr0 k (by ring)
    have e2 : r ^ (2 * (k : ℝ) - 4 + 1) / r ^ (k + 1) = r ^ ((k : ℝ) - 5 + 1) :=
      rpow_div_npow_eq hr0 (k + 1) (by push_cast; ring)
    have hX : 0 < r ^ ((k : ℝ) - 5 + 1) := by positivity
    have hc : ((k : ℝ) / 3 + 1) / (2 * (k : ℝ) - 4 + 1) ≤ 2 := by
      rw [div_le_iff₀ hd]; linarith
    calc (k : ℝ) * r ^ k / r * (r ^ (-3 : ℝ) / 3 / (2 * (k : ℝ) - 4 + 1)) +
          r ^ (2 * (k : ℝ) - 4 + 1) / (2 * (k : ℝ) - 4 + 1) / r ^ (k + 1) =
          ((k : ℝ) / 3 * (r ^ k / r * r ^ (-3 : ℝ)) +
            r ^ (2 * (k : ℝ) - 4 + 1) / r ^ (k + 1)) / (2 * (k : ℝ) - 4 + 1) := by
          ring
      _ = ((k : ℝ) / 3 + 1) / (2 * (k : ℝ) - 4 + 1) * r ^ ((k : ℝ) - 5 + 1) := by
          rw [e1, e2]; ring
      _ ≤ 2 * r ^ ((k : ℝ) - 5 + 1) := by gcongr

/-! ### Exponential weights for `E_k` -/

/-- The head Euler inverse on `s^{−7/2} e^{√2 s}`, `R ≥ 2k + 7`: `ω = 2 r^{−7/2} e^{√2 r}`,
`ω' = 4 r^{−7/2} e^{√2 r}`. -/
theorem eulerKGreen_exp_grow (k : ℕ) {R : ℝ} (hR : 2 * (k : ℝ) + 7 ≤ R) :
    EulerKGreen k R (eulerKOp k false false R) (eulerKOp' k false false R)
      (fun s ↦ s ^ (-(7 / 2 : ℝ)) * exp (√2 * s))
      (fun r ↦ 2 * (r ^ (-(7 / 2 : ℝ)) * exp (√2 * r)))
      (fun r ↦ 4 * (r ^ (-(7 / 2 : ℝ)) * exp (√2 * r))) := by
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hR0 : 0 < R := by linarith
  have hs2 : (0 : ℝ) < √2 := by positivity
  have h1 := one_le_sqrt_two'
  have hk : 2 / √2 * (2 / √2) = 2 := by rw [div_mul_div_comm, sqrt_two_mul_self']; norm_num
  have hk1 : 2 / √2 ≤ 2 := div_le_self (by norm_num) h1
  refine (eulerKGreen_of (b₁ := false) (b₂ := false) hR0
    (p₁ := fun s ↦ s ^ (-(5 / 2 - (k : ℝ))) * exp (√2 * s))
    (σ₁ := fun t ↦ 2 / √2 * (t ^ (-(5 / 2 - (k : ℝ))) * exp (√2 * t)))
    (p₂ := fun s ↦ 2 / √2 * (s ^ (-((k : ℝ) + 7 / 2)) * exp (√2 * s)))
    (σ₂ := fun t ↦ 2 / √2 * (2 / √2 * (t ^ (-((k : ℝ) + 7 / 2)) * exp (√2 * t)))) ?_ ?_ ?_ ?_).mono
    ?_ ?_
  · intro s hs
    have hs0 : 0 < s := hR0.trans hs
    rw [abs_of_pos (by positivity), ← mul_assoc,
      npow_mul_rpow_eq hs0 (k + 1) (b := -(5 / 2 - (k : ℝ))) (by push_cast; ring)]
  · intro t ht
    rw [layerSet_false']
    exact integral_Ioc_rpow_mul_exp_le hR0 ht.le hs2 (by nlinarith)
  · intro s hs
    have hs0 : 0 < s := hR0.trans hs
    rw [abs_of_pos (by positivity), mul_left_comm, ← mul_assoc (s ^ (2 * k + 1))⁻¹,
      inv_npow_mul_rpow_eq hs0 (2 * k + 1) (b := -((k : ℝ) + 7 / 2)) (by push_cast; ring)]
  · intro t ht
    rw [layerSet_false']
    obtain ⟨hi, hb⟩ := integral_Ioc_rpow_mul_exp_le (a := (k : ℝ) + 7 / 2) hR0 ht.le hs2
      (by nlinarith)
    refine ⟨hi.const_mul _, ?_⟩
    rw [integral_const_mul]
    gcongr
  · intro r hr
    have hr0 : 0 < r := hR0.trans hr
    have e : r ^ k * r ^ (-((k : ℝ) + 7 / 2)) = r ^ (-(7 / 2 : ℝ)) :=
      npow_mul_rpow_eq hr0 k (by ring)
    refine le_of_eq ?_
    calc r ^ k * (2 / √2 * (2 / √2 * (r ^ (-((k : ℝ) + 7 / 2)) * exp (√2 * r)))) =
        (2 / √2 * (2 / √2)) * (r ^ k * r ^ (-((k : ℝ) + 7 / 2))) * exp (√2 * r) := by ring
      _ = 2 * (r ^ (-(7 / 2 : ℝ)) * exp (√2 * r)) := by rw [hk, e]; ring
  · intro r hr
    have hr0 : 0 < r := hR0.trans hr
    have hrk : (k : ℝ) / r ≤ 1 := by rw [div_le_one hr0]; linarith
    have e1 : r ^ k / r * r ^ (-((k : ℝ) + 7 / 2)) = r⁻¹ * r ^ (-(7 / 2 : ℝ)) := by
      rw [npow_div_mul_rpow_eq hr0 k (b := -(7 / 2 : ℝ) - 1) (by ring), Real.rpow_sub_one hr0.ne']
      ring
    have e2 : r ^ (-(5 / 2 - (k : ℝ))) / r ^ (k + 1) = r ^ (-(7 / 2 : ℝ)) :=
      rpow_div_npow_eq hr0 (k + 1) (by push_cast; ring)
    have hX : 0 ≤ r ^ (-(7 / 2 : ℝ)) * exp (√2 * r) := by positivity
    have t1 : (k : ℝ) * r ^ k / r *
        (2 / √2 * (2 / √2 * (r ^ (-((k : ℝ) + 7 / 2)) * exp (√2 * r)))) =
        (2 / √2 * (2 / √2)) * ((k : ℝ) / r) * (r ^ (-(7 / 2 : ℝ)) * exp (√2 * r)) := by
      rw [show (k : ℝ) * r ^ k / r *
          (2 / √2 * (2 / √2 * (r ^ (-((k : ℝ) + 7 / 2)) * exp (√2 * r)))) =
        (2 / √2 * (2 / √2)) * k * (r ^ k / r * r ^ (-((k : ℝ) + 7 / 2))) * exp (√2 * r) by ring, e1]
      ring
    have t2 : 2 / √2 * (r ^ (-(5 / 2 - (k : ℝ))) * exp (√2 * r)) / r ^ (k + 1) =
        2 / √2 * (r ^ (-(7 / 2 : ℝ)) * exp (√2 * r)) := by
      rw [← e2]; ring
    rw [t1, t2, hk]
    nlinarith

/-- The tail Euler inverse on `s^{−7/2} e^{−√2 s}`, `R ≥ 2k + 7`: `ω = 2 r^{−7/2} e^{−√2 r}`,
`ω' = 4 r^{−7/2} e^{−√2 r}`. -/
theorem eulerKGreen_exp_decay (k : ℕ) {R : ℝ} (hR : 2 * (k : ℝ) + 7 ≤ R) :
    EulerKGreen k R (eulerKOp k true true R) (eulerKOp' k true true R)
      (fun s ↦ s ^ (-(7 / 2 : ℝ)) * exp (-(√2 * s)))
      (fun r ↦ 2 * (r ^ (-(7 / 2 : ℝ)) * exp (-(√2 * r))))
      (fun r ↦ 4 * (r ^ (-(7 / 2 : ℝ)) * exp (-(√2 * r)))) := by
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hR0 : 0 < R := by linarith
  have hs2 : (0 : ℝ) < √2 := by positivity
  have h1 := one_le_sqrt_two'
  have hk : 2 / √2 * (2 / √2) = 2 := by rw [div_mul_div_comm, sqrt_two_mul_self']; norm_num
  have hk1 : 2 / √2 ≤ 2 := div_le_self (by norm_num) h1
  refine (eulerKGreen_of (b₁ := true) (b₂ := true) hR0
    (p₁ := fun s ↦ s ^ ((k : ℝ) - 5 / 2) * exp (-(√2 * s)))
    (σ₁ := fun t ↦ 2 / √2 * (t ^ ((k : ℝ) - 5 / 2) * exp (-(√2 * t))))
    (p₂ := fun s ↦ 2 / √2 * (s ^ (-(k : ℝ) - 7 / 2) * exp (-(√2 * s))))
    (σ₂ := fun t ↦ 2 / √2 * (2 / √2 * (t ^ (-(k : ℝ) - 7 / 2) * exp (-(√2 * t))))) ?_ ?_ ?_
    ?_).mono ?_ ?_
  · intro s hs
    have hs0 : 0 < s := hR0.trans hs
    rw [abs_of_pos (by positivity), ← mul_assoc,
      npow_mul_rpow_eq hs0 (k + 1) (b := (k : ℝ) - 5 / 2) (by push_cast; ring)]
  · intro t ht
    rw [layerSet_true']
    exact integral_Ioi_rpow_mul_exp_le' (hR0.trans ht) hs2 (by nlinarith)
  · intro s hs
    have hs0 : 0 < s := hR0.trans hs
    rw [abs_of_pos (by positivity), mul_left_comm, ← mul_assoc (s ^ (2 * k + 1))⁻¹,
      inv_npow_mul_rpow_eq hs0 (2 * k + 1) (b := -(k : ℝ) - 7 / 2) (by push_cast; ring)]
  · intro t ht
    rw [layerSet_true']
    obtain ⟨hi, hb⟩ := integral_Ioi_rpow_mul_exp_le' (b := -(k : ℝ) - 7 / 2) (hR0.trans ht) hs2
      (by nlinarith)
    refine ⟨hi.const_mul _, ?_⟩
    rw [integral_const_mul]
    gcongr
  · intro r hr
    have hr0 : 0 < r := hR0.trans hr
    have e : r ^ k * r ^ (-(k : ℝ) - 7 / 2) = r ^ (-(7 / 2 : ℝ)) :=
      npow_mul_rpow_eq hr0 k (by ring)
    refine le_of_eq ?_
    calc r ^ k * (2 / √2 * (2 / √2 * (r ^ (-(k : ℝ) - 7 / 2) * exp (-(√2 * r))))) =
        (2 / √2 * (2 / √2)) * (r ^ k * r ^ (-(k : ℝ) - 7 / 2)) * exp (-(√2 * r)) := by ring
      _ = 2 * (r ^ (-(7 / 2 : ℝ)) * exp (-(√2 * r))) := by rw [hk, e]; ring
  · intro r hr
    have hr0 : 0 < r := hR0.trans hr
    have hrk : (k : ℝ) / r ≤ 1 := by rw [div_le_one hr0]; linarith
    have e1 : r ^ k / r * r ^ (-(k : ℝ) - 7 / 2) = r⁻¹ * r ^ (-(7 / 2 : ℝ)) := by
      rw [npow_div_mul_rpow_eq hr0 k (b := -(7 / 2 : ℝ) - 1) (by ring), Real.rpow_sub_one hr0.ne']
      ring
    have e2 : r ^ ((k : ℝ) - 5 / 2) / r ^ (k + 1) = r ^ (-(7 / 2 : ℝ)) :=
      rpow_div_npow_eq hr0 (k + 1) (by push_cast; ring)
    have hX : 0 ≤ r ^ (-(7 / 2 : ℝ)) * exp (-(√2 * r)) := by positivity
    have t1 : (k : ℝ) * r ^ k / r *
        (2 / √2 * (2 / √2 * (r ^ (-(k : ℝ) - 7 / 2) * exp (-(√2 * r))))) =
        (2 / √2 * (2 / √2)) * ((k : ℝ) / r) * (r ^ (-(7 / 2 : ℝ)) * exp (-(√2 * r))) := by
      rw [show (k : ℝ) * r ^ k / r *
          (2 / √2 * (2 / √2 * (r ^ (-(k : ℝ) - 7 / 2) * exp (-(√2 * r))))) =
        (2 / √2 * (2 / √2)) * k * (r ^ k / r * r ^ (-(k : ℝ) - 7 / 2)) * exp (-(√2 * r)) by
          ring, e1]
      ring
    have t2 : 2 / √2 * (r ^ ((k : ℝ) - 5 / 2) * exp (-(√2 * r))) / r ^ (k + 1) =
        2 / √2 * (r ^ (-(7 / 2 : ℝ)) * exp (-(√2 * r))) := by
      rw [← e2]; ring
    rw [t1, t2, hk]
    nlinarith

/-! ### Polynomial weights for `∂² − 2` -/

/-- The mixed inverse of `∂² − 2` on `s^b` for any real `b` with `2|b| ≤ R`: `ω = 2 r^b`,
`ω' = 5 r^b`. -/
theorem expGreen_rpow {b R : ℝ} (hR : 0 < R) (hb : 2 * |b| ≤ R) :
    ExpGreen R (expMixed R) (expMixed' R) (fun s ↦ s ^ b) (fun r ↦ 2 * r ^ b)
      (fun r ↦ 5 * r ^ b) := by
  have hs2 : (0 : ℝ) < √2 := by positivity
  have h1 := one_le_sqrt_two'
  have hk : 2 / √2 * (2 / √2) = 2 := by rw [div_mul_div_comm, sqrt_two_mul_self']; norm_num
  have hb1 := le_abs_self b
  have hb2 := neg_abs_le b
  refine (expGreen_mixed (R := R) (p₁ := fun s ↦ s ^ b * exp (-(√2 * s)))
    (σ₁ := fun t ↦ 2 / √2 * (t ^ b * exp (-(√2 * t))))
    (p₂ := fun s ↦ 2 / √2 * (s ^ (-(-b)) * exp (√2 * s)))
    (σ₂ := fun t ↦ 2 / √2 * (2 / √2 * (t ^ (-(-b)) * exp (√2 * t)))) ?_ ?_ ?_ ?_).mono ?_ ?_
  · intro s _
    rw [abs_of_pos (exp_pos _), mul_comm]
  · intro t ht
    rw [layerSet_true']
    exact integral_Ioi_rpow_mul_exp_le' (hR.trans ht) hs2 (by nlinarith)
  · intro s _
    rw [abs_of_pos (exp_pos _), neg_neg]
    refine le_of_eq ?_
    rw [← exp_sqrt_two_cancel' s]; ring
  · intro t ht
    rw [layerSet_false']
    obtain ⟨hi, hb⟩ := integral_Ioc_rpow_mul_exp_le (a := -b) hR ht.le hs2 (by nlinarith)
    refine ⟨hi.const_mul _, ?_⟩
    rw [integral_const_mul]
    gcongr
  · intro r _
    refine le_of_eq ?_
    rw [neg_neg]
    calc exp (-(√2 * r)) * (2 / √2 * (2 / √2 * (r ^ b * exp (√2 * r)))) =
        (2 / √2 * (2 / √2)) * r ^ b * (exp (√2 * r) * exp (-(√2 * r))) := by ring
      _ = 2 * r ^ b := by rw [hk, ← exp_add, add_neg_cancel, exp_zero, mul_one]
  · intro r hr
    have hr0 : 0 < r := hR.trans hr
    have hX : 0 ≤ r ^ b := by positivity
    rw [neg_neg]
    have e : √2 * exp (-(√2 * r)) * (2 / √2 * (2 / √2 * (r ^ b * exp (√2 * r)))) +
        exp (√2 * r) * (2 / √2 * (r ^ b * exp (-(√2 * r)))) =
        (√2 * (2 / √2 * (2 / √2)) + 2 / √2) * r ^ b := by
      have := exp_add (√2 * r) (-(√2 * r))
      rw [add_neg_cancel, exp_zero] at this
      linear_combination (-(√2 * (2 / √2 * (2 / √2)) + 2 / √2) * r ^ b) * this
    rw [e, hk]
    have : 2 / √2 ≤ 3 / 2 := by
      rw [div_le_iff₀ hs2]
      nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]
    have : √2 ≤ 3 / 2 := by
      rw [Real.sqrt_le_left (by norm_num)]; norm_num
    nlinarith

end GLSolvability.HigherModeInfinity
