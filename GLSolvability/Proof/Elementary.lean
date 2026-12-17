/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Elementary real inequalities

Small inequalities on real numbers shared by several sections (the mode-one and higher-mode
analyses, the high modes and mode zero). Each was a private copy in two or more files.

## Main results

* `abs_le_of_abs_sub_le`, `abs_sub_le_abs_of_abs_sub_le`, `half_le_abs_of_abs_sub_le`
* `eq_zero_of_abs_mul_le`, `eq_zero_of_abs_le_mul`
* `abs_setIntegral_le_of_abs_le`
* `rpow_neg_one_half`, `rpow_neg_two_eq_one_div`, `tendsto_rpow_neg_half_mul_exp`
* `mul_abs_log_le_one`, `half_le_abs_log`
* `hasDerivAt_sqrt_mul_exp_neg`, `tendsto_sqrt_mul_exp_neg`
-/

@[expose] public section

open Set Filter Topology Real MeasureTheory

namespace GLSolvability

/-! ### Absolute values -/

/-- `|a| ≤ |b| + e` from `|a − b| ≤ e`. -/
theorem abs_le_of_abs_sub_le {a b e : ℝ} (h : |a - b| ≤ e) : |a| ≤ |b| + e := by
  linarith [abs_sub_abs_le_abs_sub a b]

/-- `|b| − e ≤ |a|` from `|a − b| ≤ e`. -/
theorem abs_sub_le_abs_of_abs_sub_le {a b e : ℝ} (h : |a - b| ≤ e) : |b| - e ≤ |a| := by
  linarith [abs_sub_abs_le_abs_sub b a, abs_sub_comm a b]

/-- A lower bound from an asymptotic expansion with a small relative error: `X/2 ≤ |a|` from
`|a − X| ≤ C ρ X` with `|C| ρ ≤ 1/2`. -/
theorem half_le_abs_of_abs_sub_le {a X C ρ : ℝ} (h : |a - X| ≤ C * (ρ * X)) (hX : 0 ≤ X)
    (hρ : 0 ≤ ρ) (hCρ : |C| * ρ ≤ 1 / 2) : X / 2 ≤ |a| := by
  have h1 := abs_sub_abs_le_abs_sub X a
  rw [abs_sub_comm, abs_of_nonneg hX] at h1
  have h2 : C * (ρ * X) ≤ |C| * ρ * X := by
    rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_abs_self C) hρ) hX
  have h3 : |C| * ρ * X ≤ 1 / 2 * X := mul_le_mul_of_nonneg_right hCρ hX
  linarith

/-- `C e ≤ |C| K` for `0 ≤ e ≤ K`. -/
theorem mul_le_abs_mul {C e K : ℝ} (he : 0 ≤ e) (hK : e ≤ K) : C * e ≤ |C| * K :=
  (mul_le_mul_of_nonneg_right (le_abs_self C) he).trans
    (mul_le_mul_of_nonneg_left hK (abs_nonneg C))

/-- `|c| a ≤ M B` from `a ≤ B`, `0 ≤ a` and `|c| ≤ M`. -/
theorem abs_mul_le_mul {a B c M : ℝ} (h : a ≤ B) (ha : 0 ≤ a) (hc : |c| ≤ M) :
    |c| * a ≤ M * B :=
  mul_le_mul hc h ha ((abs_nonneg c).trans hc)

/-- `a ≤ M B` from `a ≤ B`, `0 ≤ a` and `1 ≤ M`. -/
theorem le_mul_of_le_of_one_le_left {a B M : ℝ} (h : a ≤ B) (ha : 0 ≤ a) (hM : 1 ≤ M) :
    a ≤ M * B :=
  h.trans (le_mul_of_one_le_left (ha.trans h) hM)

/-- `|c (x ± y)| ≤ 2 |c| e` from `|x|, |y| ≤ e`. -/
theorem abs_mul_add_le {c x y e : ℝ} (hx : |x| ≤ e) (hy : |y| ≤ e) :
    |c * (x + y)| ≤ 2 * (|c| * e) ∧ |c * (x - y)| ≤ 2 * (|c| * e) := by
  rw [abs_mul, abs_mul]
  constructor
  · nlinarith [abs_add_le x y, abs_nonneg c, mul_le_mul_of_nonneg_left
      ((abs_add_le x y).trans (add_le_add hx hy)) (abs_nonneg c)]
  · nlinarith [abs_sub x y, abs_nonneg c, mul_le_mul_of_nonneg_left
      ((abs_sub x y).trans (add_le_add hx hy)) (abs_nonneg c)]

/-- The product of a bound `B q E` and a bound `C ρ E'` with reciprocal envelopes `E E' = 1`
is at most `B C c` when `q ρ ≤ c`. -/
theorem abs_mul_abs_le_of_envelope {a Z B C q ρ E E' c : ℝ} (hB : 0 ≤ B) (hC : 0 ≤ C)
    (hq : 0 ≤ q) (hE : 0 ≤ E) (ha : |a| ≤ B * (q * E)) (hZ : |Z| ≤ C * (ρ * E'))
    (hEE : E * E' = 1) (hqρ : q * ρ ≤ c) : |a| * |Z| ≤ B * C * c := by
  calc |a| * |Z| ≤ B * (q * E) * (C * (ρ * E')) :=
        mul_le_mul ha hZ (abs_nonneg _) (by positivity)
    _ = B * C * (q * ρ) * (E * E') := by ring
    _ = B * C * (q * ρ) := by rw [hEE, mul_one]
    _ ≤ B * C * c := mul_le_mul_of_nonneg_left hqρ (by positivity)

/-! ### Vanishing from bounds -/

/-- A number `a` with `|a| g(r) ≤ M` for all large `r`, where `g → ∞`, vanishes. -/
theorem eq_zero_of_abs_mul_le {a M R : ℝ} {g : ℝ → ℝ} (hg : Tendsto g atTop atTop)
    (h : ∀ r, R < r → |a| * g r ≤ M) : a = 0 := by
  by_contra ha
  have hpos : 0 < |a| := abs_pos.2 ha
  obtain ⟨r, hr1, hr2⟩ := ((hg.eventually_gt_atTop ((M + 1) / |a|)).and
    (eventually_gt_atTop R)).exists
  have h1 := h r hr2
  have h2 : (M + 1) / |a| * |a| < g r * |a| := mul_lt_mul_of_pos_right hr1 hpos
  rw [div_mul_cancel₀ _ hpos.ne'] at h2
  linarith

/-- A number bounded by `M r` for all small `r > 0` vanishes. -/
theorem eq_zero_of_abs_le_mul {x M δ : ℝ} (hδ : 0 < δ) (h : ∀ r ∈ Ioc 0 δ, |x| ≤ M * r) :
    x = 0 := by
  by_contra hx
  have hx0 : 0 < |x| := abs_pos.mpr hx
  have hM : 0 < M := by
    rcases lt_or_ge 0 M with hM | hM
    · exact hM
    · have := h δ ⟨hδ, le_rfl⟩
      nlinarith
  have hr0 : 0 < min δ (|x| / (2 * M)) := lt_min hδ (by positivity)
  have h1 := h _ ⟨hr0, min_le_left _ _⟩
  have h2 : M * min δ (|x| / (2 * M)) ≤ |x| / 2 := by
    calc M * min δ (|x| / (2 * M)) ≤ M * (|x| / (2 * M)) :=
          mul_le_mul_of_nonneg_left (min_le_right _ _) hM.le
      _ = |x| / 2 := by field_simp
  linarith

/-! ### Integrals -/

/-- A set integral is bounded by the integral of a pointwise bound of its absolute value. -/
theorem abs_setIntegral_le_of_abs_le {g G : ℝ → ℝ} {S : Set ℝ} (hS : MeasurableSet S)
    (hG : IntegrableOn G S) (h : ∀ s ∈ S, |g s| ≤ G s) :
    |∫ s in S, g s| ≤ ∫ s in S, G s := by
  rw [← Real.norm_eq_abs]
  refine norm_integral_le_of_norm_le hG ((ae_restrict_iff' hS).2 (Eventually.of_forall ?_))
  intro s hs
  rw [Real.norm_eq_abs]
  exact h s hs

/-! ### Powers, exponentials and logarithms -/

/-- `s^{−1/2} = (√s)⁻¹`. -/
theorem rpow_neg_one_half {s : ℝ} (hs : 0 < s) : s ^ (-(1 / 2 : ℝ)) = (√s)⁻¹ := by
  rw [Real.rpow_neg hs.le, ← Real.sqrt_eq_rpow]

/-- `s^{−2} = 1/s²`. -/
theorem rpow_neg_two_eq_one_div {s : ℝ} (hs : 0 < s) : s ^ (-2 : ℝ) = 1 / s ^ 2 := by
  rw [Real.rpow_neg hs.le, one_div]
  norm_cast

/-- `C (r^{−a} e) ≤ C e` for `r ≥ 1`, `a ≥ 0` and `C, e ≥ 0`. -/
theorem mul_rpow_neg_le {C r e a : ℝ} (hC : 0 ≤ C) (he : 0 ≤ e) (hr : 1 ≤ r)
    (ha : 0 ≤ a) : C * (r ^ (-a) * e) ≤ C * e := by
  have : r ^ (-a) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hr (by linarith)
  gcongr
  exact mul_le_of_le_one_left he this

/-- `r^{−1/2} e^{√2 r} → ∞`. -/
theorem tendsto_rpow_neg_half_mul_exp :
    Tendsto (fun r : ℝ ↦ r ^ (-(1 / 2 : ℝ)) * exp (√2 * r)) atTop atTop := by
  refine (tendsto_exp_mul_div_rpow_atTop (1 / 2) √2 (by positivity)).congr' ?_
  filter_upwards [eventually_gt_atTop 0] with r hr
  rw [Real.rpow_neg hr.le]
  ring

/-- `r |log r| ≤ 1` on `(0, 1]`. -/
theorem mul_abs_log_le_one {r : ℝ} (hr : 0 < r) (hr1 : r ≤ 1) : r * |log r| ≤ 1 := by
  have := Real.abs_log_mul_self_lt r hr hr1
  rw [abs_mul, abs_of_pos hr] at this
  linarith

/-- `|log r| ≥ 1/2` on `(0, 1/2]`. -/
theorem half_le_abs_log {r : ℝ} (hr : 0 < r) (hr2 : r ≤ 1 / 2) :
    1 / 2 ≤ |log r| := by
  rw [abs_of_neg (Real.log_neg hr (by linarith)), ← Real.log_inv]
  have h : log 2 ≤ log r⁻¹ :=
    Real.log_le_log (by norm_num) (by rw [le_inv_comm₀ (by norm_num) hr]; linarith)
  linarith [Real.log_two_gt_d9]

/-- `(√s e^{−√2 s})' = e^{−√2 s} ((2√s)⁻¹ − √2 √s)`. -/
theorem hasDerivAt_sqrt_mul_exp_neg {s : ℝ} (hs : 0 < s) :
    HasDerivAt (fun s ↦ √s * exp (-(√2 * s))) (exp (-(√2 * s)) * ((2 * √s)⁻¹ - √2 * √s)) s := by
  have h1 := Real.hasDerivAt_sqrt hs.ne'
  have h2 : HasDerivAt (fun s ↦ -(√2 * s)) (-√2) s := by
    simpa using ((hasDerivAt_id s).const_mul √2).fun_neg
  refine (h1.mul h2.exp).congr_deriv ?_
  ring

/-- `√s e^{−√2 s} → 0` at infinity. -/
theorem tendsto_sqrt_mul_exp_neg :
    Tendsto (fun s ↦ √s * exp (-(√2 * s))) atTop (𝓝 0) := by
  refine (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (1 / 2) √2 (by positivity)).congr' ?_
  filter_upwards with s
  rw [← Real.sqrt_eq_rpow, neg_mul]

end GLSolvability
