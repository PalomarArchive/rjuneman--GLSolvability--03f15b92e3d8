/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
import GLSolvability.Infra.ModeOne.Representation

/-!
# Bounds for the particular solution in mode one

Support for node T8 of `BLUEPRINT.md`. The profile bound `w² ≤ K s²` on `(0, 1/2]` uses V8, V5, and
V6. The proof also uses forcing bounds on `[1/2, ∞)`, pointwise bounds for the integrands
`w² s f·z`, and the weight integrals `∫ 1`, `∫ s⁻¹`, `∫ s⁻²`, `∫ e^{√2 s}`, `∫ √s e^{−√2 s}`.

## Main results

* `exists_sq_le` and `sq_le_one` bound the squared vortex profile.
* `forcing_bounds`, `abs_integrand_le_origin`, and `abs_integrand_le_infty` give pointwise bounds.
* `abs_integral_Ioc_inv_le` and `abs_integral_Ioc_grow` bound integrals on bounded intervals.
* `tail_inv_sq` and `tail_decay` give integrability and bounds on the tails.
-/

open Set Filter Topology Real MeasureTheory

namespace GLSolvability.ModeOneEstimates

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

variable {w : ℝ → ℝ}

/-! ### The plane -/

/-- The real inner product of the plane in coordinates. -/
private theorem inner_eq (x y : ℝ²) : inner ℝ x y = x 0 * y 0 + x 1 * y 1 := by
  simp [PiLp.inner_apply, Fin.sum_univ_two]
  ring

/-- `‖x‖ ≤ |x₀| + |x₁|` in the plane. -/
theorem norm_le_abs_add_abs (x : ℝ²) : ‖x‖ ≤ |x 0| + |x 1| := by
  have h : 0 ≤ |x 0| + |x 1| := by positivity
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_two, Real.sqrt_le_left h]
  simp only [Real.norm_eq_abs, sq_abs]
  nlinarith [abs_nonneg (x 0), abs_nonneg (x 1), sq_abs (x 0), sq_abs (x 1),
    mul_nonneg (abs_nonneg (x 0)) (abs_nonneg (x 1))]

/-- The four-term combination `a x − b y + c z − d v` in norm. -/
theorem norm_combo_le (a b c d : ℝ) (x y z v : ℝ²) :
    ‖a • x - b • y + c • z - d • v‖ ≤ |a| * ‖x‖ + |b| * ‖y‖ + |c| * ‖z‖ + |d| * ‖v‖ := by
  refine (norm_sub_le _ _).trans ?_
  rw [norm_smul (d : ℝ) v, Real.norm_eq_abs d]
  gcongr
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul c z, Real.norm_eq_abs c]
  gcongr
  refine (norm_sub_le _ _).trans ?_
  rw [norm_smul a x, norm_smul b y, Real.norm_eq_abs, Real.norm_eq_abs]

/-- The four-term combination `a x − b y + c z − d v`, one coordinate. -/
theorem abs_combo_apply_le (a b c d : ℝ) (x y z v : ℝ²) (j : Fin 2) :
    |(a • x - b • y + c • z - d • v) j| ≤
      |a| * |x j| + |b| * |y j| + |c| * |z j| + |d| * |v j| := by
  simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  rw [← abs_mul, ← abs_mul, ← abs_mul, ← abs_mul]
  have h1 := abs_sub (a * x j - b * y j + c * z j) (d * v j)
  have h2 := abs_add_le (a * x j - b * y j) (c * z j)
  have h3 := abs_sub (a * x j) (b * y j)
  linarith

/-! ### The profile and the forcing -/

/-- `w² ≤ K s²` on `(0, 1/2]` (from the expansion V8 at the origin and `w < 1`). -/
theorem exists_sq_le (hw : IsVortexProfile w) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ s ∈ Ioc (0 : ℝ) (1 / 2), w s ^ 2 ≤ K * s ^ 2 := by
  obtain ⟨α, hα, -, ρ, hρ, C, hb⟩ := hw.exists_origin_bounds
  refine ⟨(α + |C| + 1 / ρ) ^ 2, by positivity, fun s hs ↦ ?_⟩
  have hs0 := hs.1
  have hpos := hw.pos hs0
  have hρs : 0 ≤ 1 / ρ * s := by positivity
  have hle : w s ≤ (α + |C| + 1 / ρ) * s := by
    rcases lt_or_ge s ρ with h | h
    · have h1 := (abs_le.mp (hb s ⟨hs0, h⟩).1).2
      have hs2 : s ^ 2 ≤ 1 := by nlinarith [hs.2]
      have hs3 : s ^ 3 ≤ s := by
        calc s ^ 3 = s * s ^ 2 := by ring
          _ ≤ s * 1 := mul_le_mul_of_nonneg_left hs2 hs0.le
          _ = s := mul_one s
      have hC3 : C * s ^ 3 ≤ |C| * s :=
        (mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity)).trans
          (mul_le_mul_of_nonneg_left hs3 (abs_nonneg C))
      nlinarith
    · have h1 := hw.lt_one hs0
      have h2 : 1 ≤ 1 / ρ * s := by
        rw [div_mul_eq_mul_div, one_mul, le_div_iff₀ hρ]
        linarith
      nlinarith [abs_nonneg C, mul_nonneg hα.le hs0.le, mul_nonneg (abs_nonneg C) hs0.le]
  calc w s ^ 2 ≤ ((α + |C| + 1 / ρ) * s) ^ 2 := pow_le_pow_left₀ hpos.le hle 2
    _ = (α + |C| + 1 / ρ) ^ 2 * s ^ 2 := by ring

/-- `w² ≤ 1` on `(0, ∞)` (V5, V6). -/
theorem sq_le_one (hw : IsVortexProfile w) {s : ℝ} (hs : 0 < s) : w s ^ 2 ≤ 1 := by
  have h0 := hw.pos hs
  have h1 := hw.lt_one hs
  nlinarith

/-- The forcing bounds on `[1/2, ∞)`: `|f₁| ≤ 8A/s²` and `|f₂| ≤ 2A`. -/
theorem forcing_bounds {f : ℝ → ℝ²} {A : ℝ} (hf₀ : ∀ r ∈ Ioc (0 : ℝ) 2, ‖f r‖ ≤ A / r)
    (hf₁ : ∀ r, 2 ≤ r → |f r 0| ≤ A / r ^ 2 ∧ |f r 1| ≤ A) {s : ℝ} (hs : 1 / 2 ≤ s) :
    |f s 0| ≤ 8 * A / s ^ 2 ∧ |f s 1| ≤ 2 * A := by
  have hA : 0 ≤ A := by
    have := hf₀ 1 ⟨one_pos, by norm_num⟩
    rw [div_one] at this
    exact (norm_nonneg _).trans this
  have hs0 : 0 < s := by linarith
  rcases le_or_gt s 2 with h | h
  · have hn := hf₀ s ⟨hs0, h⟩
    have h2 : A / s ≤ 2 * A := by
      rw [div_le_iff₀ hs0]
      nlinarith
    have h8 : A / s ≤ 8 * A / s ^ 2 := by
      rw [div_le_div_iff₀ hs0 (by positivity)]
      nlinarith [mul_nonneg (mul_nonneg hA hs0.le) (by linarith : (0 : ℝ) ≤ 8 - s)]
    have e0 : |f s 0| ≤ ‖f s‖ := by
      rw [← Real.norm_eq_abs]
      exact PiLp.norm_apply_le (f s) 0
    have e1 : |f s 1| ≤ ‖f s‖ := by
      rw [← Real.norm_eq_abs]
      exact PiLp.norm_apply_le (f s) 1
    exact ⟨e0.trans (hn.trans h8), e1.trans (hn.trans h2)⟩
  · obtain ⟨h0, h1⟩ := hf₁ s h.le
    refine ⟨h0.trans ?_, h1.trans (by linarith)⟩
    gcongr
    linarith

/-! ### Pointwise bounds for the integrands -/

/-- Near the origin: `|w² s ⟪x, y⟫| ≤ K A s² Z` when `w² ≤ K s²`, `‖x‖ ≤ A/s`, `‖y‖ ≤ Z`. -/
theorem abs_integrand_le_origin {W s K A Z : ℝ} {x y : ℝ²} (hs : 0 < s) (hK : 0 ≤ K)
    (hW : W ^ 2 ≤ K * s ^ 2) (hx : ‖x‖ ≤ A / s) (hy : ‖y‖ ≤ Z) :
    |W ^ 2 * s * inner ℝ x y| ≤ K * A * s ^ 2 * Z := by
  have hA : 0 ≤ A / s := (norm_nonneg _).trans hx
  have hi : |inner ℝ x y| ≤ A / s * Z :=
    (abs_real_inner_le_norm x y).trans (mul_le_mul hx hy (norm_nonneg _) hA)
  rw [abs_mul, abs_mul, abs_of_nonneg (sq_nonneg W), abs_of_pos hs]
  calc W ^ 2 * s * |inner ℝ x y| ≤ K * s ^ 2 * s * (A / s * Z) :=
        mul_le_mul (mul_le_mul_of_nonneg_right hW hs.le) hi (abs_nonneg _) (by positivity)
    _ = K * A * s ^ 2 * Z := by field_simp

/-- At infinity: `|w² s ⟪x, y⟫| ≤ s (F₀ Z₀ + F₁ Z₁)` from coordinate bounds, when `w² ≤ 1`. -/
theorem abs_integrand_le_infty {W s F₀ F₁ Z₀ Z₁ : ℝ} {x y : ℝ²} (hs : 0 < s) (hW : W ^ 2 ≤ 1)
    (hx₀ : |x 0| ≤ F₀) (hx₁ : |x 1| ≤ F₁) (hy₀ : |y 0| ≤ Z₀) (hy₁ : |y 1| ≤ Z₁) :
    |W ^ 2 * s * inner ℝ x y| ≤ s * (F₀ * Z₀ + F₁ * Z₁) := by
  rw [inner_eq, abs_mul, abs_mul, abs_of_nonneg (sq_nonneg W), abs_of_pos hs]
  have h1 : |x 0 * y 0 + x 1 * y 1| ≤ F₀ * Z₀ + F₁ * Z₁ := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul]
    exact add_le_add (mul_le_mul hx₀ hy₀ (abs_nonneg _) ((abs_nonneg _).trans hx₀))
      (mul_le_mul hx₁ hy₁ (abs_nonneg _) ((abs_nonneg _).trans hx₁))
  calc W ^ 2 * s * |x 0 * y 0 + x 1 * y 1| ≤ 1 * s * (F₀ * Z₀ + F₁ * Z₁) :=
        mul_le_mul (mul_le_mul_of_nonneg_right hW hs.le) h1 (abs_nonneg _) (by positivity)
    _ = s * (F₀ * Z₀ + F₁ * Z₁) := by ring

/-- `s^{−5/2} = (s² √s)⁻¹`. -/
theorem rpow_neg_five_half {s : ℝ} (hs : 0 < s) : s ^ (-(5 / 2 : ℝ)) = (s ^ 2 * √s)⁻¹ := by
  rw [Real.rpow_neg hs.le, show (5 / 2 : ℝ) = 2 + 1 / 2 by norm_num, Real.rpow_add hs,
    ← Real.sqrt_eq_rpow]
  norm_cast

/-- `s^{−1/2} = (√s)⁻¹` (copy of a private lemma of `Infra/ModeZero/Decay.lean`). -/
private theorem rpow_neg_half {s : ℝ} (hs : 0 < s) : s ^ (-(1 / 2 : ℝ)) = (√s)⁻¹ := by
  rw [Real.rpow_neg hs.le, ← Real.sqrt_eq_rpow]

/-- The exponential integrand at infinity: with `|f₁| ≤ 8A/s²`, `|f₂| ≤ 2A` and the envelopes
`(C s^{−5/2} E, C s^{−1/2} E)`, the bound of `abs_integrand_le_infty` is at most `130 A C √s E`. -/
theorem exp_envelope_le {s A C E : ℝ} (hs : 1 / 2 ≤ s) (hA : 0 ≤ A) (hC : 0 ≤ C) (hE : 0 ≤ E) :
    s * (8 * A / s ^ 2 * (C * (s ^ (-(5 / 2 : ℝ)) * E)) +
      2 * A * (C * (s ^ (-(1 / 2 : ℝ)) * E))) ≤ 130 * A * C * (√s * E) := by
  have hs0 : 0 < s := by linarith
  have hq : 0 < √s := Real.sqrt_pos.2 hs0
  have hqq : √s * √s = s := Real.mul_self_sqrt hs0.le
  rw [rpow_neg_five_half hs0, rpow_neg_half hs0]
  have e1 : s * (8 * A / s ^ 2 * (C * ((s ^ 2 * √s)⁻¹ * E))) =
      A * C * E * (8 / (s ^ 3 * √s)) := by
    field_simp
  have e2 : s * (2 * A * (C * ((√s)⁻¹ * E))) = A * C * E * (2 * √s) := by
    have hsq : √s ^ 2 = s := Real.sq_sqrt hs0.le
    field_simp
    rw [hsq]
    ring
  have h3 : 8 / (s ^ 3 * √s) ≤ 128 * √s := by
    rw [div_le_iff₀ (by positivity)]
    have : 128 * √s * (s ^ 3 * √s) = 128 * s ^ 4 := by
      rw [show 128 * √s * (s ^ 3 * √s) = 128 * s ^ 3 * (√s * √s) by ring, hqq]
      ring
    rw [this]
    nlinarith [pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1 / 2) hs 4]
  have hX : 0 ≤ A * C * E := by positivity
  rw [mul_add, e1, e2]
  nlinarith [mul_le_mul_of_nonneg_left h3 hX]

/-! ### Weight integrals -/

/-- Integral bound by an integrable majorant. -/
private theorem abs_integral_le_of_le {g G : ℝ → ℝ} {S : Set ℝ} (hS : MeasurableSet S)
    (hG : IntegrableOn G S) (h : ∀ s ∈ S, |g s| ≤ G s) :
    |∫ s in S, g s| ≤ ∫ s in S, G s := by
  rw [← Real.norm_eq_abs]
  refine norm_integral_le_of_norm_le hG ((ae_restrict_iff' hS).2 (Eventually.of_forall ?_))
  intro s hs
  rw [Real.norm_eq_abs]
  exact h s hs

/-- Integrability from a continuous function and an integrable majorant. -/
theorem integrableOn_of_le {g G : ℝ → ℝ} {S : Set ℝ} (hS : MeasurableSet S)
    (hc : ContinuousOn g S) (hG : IntegrableOn G S) (h : ∀ s ∈ S, |g s| ≤ G s) :
    IntegrableOn g S := by
  refine Integrable.mono' hG (hc.aestronglyMeasurable hS) ?_
  refine (ae_restrict_iff' hS).2 (Eventually.of_forall fun s hs ↦ ?_)
  rw [Real.norm_eq_abs]
  exact h s hs

/-- A constant bound on `(a, b]`. -/
theorem abs_integral_Ioc_le {g : ℝ → ℝ} {a b M : ℝ} (hab : a ≤ b)
    (hg : ∀ s ∈ Ioc a b, |g s| ≤ M) : |∫ s in Ioc a b, g s| ≤ M * (b - a) := by
  have := norm_setIntegral_le_of_norm_le_const (μ := volume) (s := Ioc a b) (f := g)
    measure_Ioc_lt_top (fun s hs ↦ by rw [Real.norm_eq_abs]; exact hg s hs)
  rwa [Real.norm_eq_abs, Real.volume_real_Ioc_of_le hab] at this

/-- `|∫_r^{1/2} g| ≤ M |log r|` when `|g s| ≤ M/s`, for `0 < r ≤ 1/2`. -/
theorem abs_integral_Ioc_inv_le {g : ℝ → ℝ} {r M : ℝ} (hr : 0 < r) (hr2 : r ≤ 1 / 2)
    (hM : 0 ≤ M) (hg : ∀ s ∈ Ioc r (1 / 2), |g s| ≤ M / s) :
    |∫ s in Ioc r (1 / 2), g s| ≤ M * |log r| := by
  have hint : IntegrableOn (fun s ↦ M / s) (Ioc r (1 / 2)) := by
    refine (ContinuousOn.integrableOn_Icc ?_).mono_set Ioc_subset_Icc_self
    exact continuousOn_const.div continuousOn_id (fun s hs ↦ (hr.trans_le hs.1).ne')
  have h2 : ∫ s in Ioc r (1 / 2), M / s = M * log ((1 / 2) / r) := by
    rw [← intervalIntegral.integral_of_le hr2]
    simp only [div_eq_mul_inv M]
    rw [intervalIntegral.integral_const_mul, integral_inv_of_pos hr (by norm_num)]
  have h3 : log ((1 / 2) / r) ≤ |log r| := by
    rw [Real.log_div (by norm_num) hr.ne', abs_of_neg (Real.log_neg hr (by linarith))]
    have : log (1 / 2) < 0 := Real.log_neg (by norm_num) (by norm_num)
    linarith
  calc |∫ s in Ioc r (1 / 2), g s| ≤ ∫ s in Ioc r (1 / 2), M / s :=
        abs_integral_le_of_le measurableSet_Ioc hint hg
    _ = M * log ((1 / 2) / r) := h2
    _ ≤ M * |log r| := mul_le_mul_of_nonneg_left h3 hM

/-- `s^{−2} = 1/s²` (copy of a private lemma of `Infra/ModeZero/Decay.lean`). -/
private theorem rpow_neg_two {s : ℝ} (hs : 0 < s) : s ^ (-2 : ℝ) = 1 / s ^ 2 := by
  rw [Real.rpow_neg hs.le, one_div]
  norm_cast

/-- `|∫_r^∞ g| ≤ M / r` when `|g s| ≤ M / s²` (after `Infra/ModeZero/Decay.lean`), together with
integrability when `g` is continuous. -/
theorem tail_inv_sq {g : ℝ → ℝ} {r M : ℝ} (hr : 0 < r) (hc : ContinuousOn g (Ioi r))
    (hg : ∀ s, r < s → |g s| ≤ M / s ^ 2) :
    IntegrableOn g (Ioi r) ∧ |∫ s in Ioi r, g s| ≤ M / r := by
  have hi : IntegrableOn (fun s ↦ M * s ^ (-2 : ℝ)) (Ioi r) :=
    (integrableOn_Ioi_rpow_of_lt (by norm_num) hr).const_mul M
  have hb : ∀ s ∈ Ioi r, |g s| ≤ M * s ^ (-2 : ℝ) := fun s hs ↦ by
    rw [rpow_neg_two (hr.trans hs), mul_one_div]
    exact hg s hs
  refine ⟨integrableOn_of_le measurableSet_Ioi hc hi hb, ?_⟩
  calc |∫ s in Ioi r, g s| ≤ ∫ s in Ioi r, M * s ^ (-2 : ℝ) :=
        abs_integral_le_of_le measurableSet_Ioi hi hb
    _ = M / r := by
        rw [integral_const_mul, integral_Ioi_rpow_of_lt (by norm_num) hr]
        norm_num [Real.rpow_neg_one]
        ring

/-- `|∫₀^r g| ≤ M e^{√2 r}` when `|g s| ≤ M e^{√2 s}` on `(0, r]`. -/
theorem abs_integral_Ioc_grow {g : ℝ → ℝ} {M r : ℝ} (hr : 0 < r) (hM : 0 ≤ M)
    (hg : ∀ s ∈ Ioc 0 r, |g s| ≤ M * exp (√2 * s)) :
    |∫ s in Ioc 0 r, g s| ≤ M * exp (√2 * r) := by
  have hcont : Continuous (fun s ↦ M * exp (√2 * s)) := by fun_prop
  have hint : IntegrableOn (fun s ↦ M * exp (√2 * s)) (Ioc 0 r) :=
    (hcont.continuousOn.integrableOn_Icc).mono_set Ioc_subset_Icc_self
  have h2pos : (0 : ℝ) < √2 := by positivity
  have hd : ∀ x ∈ uIcc 0 r,
      HasDerivAt (fun s ↦ M * exp (√2 * s) / √2) (M * exp (√2 * x)) x := fun x _ ↦ by
    have := (((hasDerivAt_id x).const_mul √2).exp.const_mul M).div_const √2
    simp only [id, mul_one] at this
    refine this.congr_deriv ?_
    field_simp
  have hval : ∫ s in Ioc 0 r, M * exp (√2 * s) = M * exp (√2 * r) / √2 - M / √2 := by
    rw [← intervalIntegral.integral_of_le hr.le,
      intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hcont.intervalIntegrable _ _)]
    simp
  have h1 : (1 : ℝ) ≤ √2 := by
    rw [Real.le_sqrt (by norm_num) (by norm_num)]
    norm_num
  calc |∫ s in Ioc 0 r, g s| ≤ ∫ s in Ioc 0 r, M * exp (√2 * s) :=
        abs_integral_le_of_le measurableSet_Ioc hint hg
    _ = M * exp (√2 * r) / √2 - M / √2 := hval
    _ ≤ M * exp (√2 * r) / √2 := by
        have : 0 ≤ M / √2 := by positivity
        linarith
    _ ≤ M * exp (√2 * r) := div_le_self (by positivity) h1

/-- `(√s e^{−√2 s})' = e^{−√2 s} ((2√s)⁻¹ − √2 √s)` (copy of a private lemma of
`Infra/ModeZero/Green.lean`). -/
private theorem hasDerivAt_decayWeight {s : ℝ} (hs : 0 < s) :
    HasDerivAt (fun s ↦ √s * exp (-(√2 * s))) (exp (-(√2 * s)) * ((2 * √s)⁻¹ - √2 * √s)) s := by
  have h1 := Real.hasDerivAt_sqrt hs.ne'
  have h2 : HasDerivAt (fun s ↦ -(√2 * s)) (-√2) s := by
    simpa using ((hasDerivAt_id s).const_mul √2).fun_neg
  refine (h1.mul h2.exp).congr_deriv ?_
  ring

/-- For `s ≥ 1/2`: `√s e^{−√2 s} ≤ −4 (√s e^{−√2 s})'`. -/
private theorem decayWeight_le_neg_deriv {s : ℝ} (hs : 1 / 2 ≤ s) :
    √s * exp (-(√2 * s)) ≤ 4 * -(exp (-(√2 * s)) * ((2 * √s)⁻¹ - √2 * √s)) := by
  have hs0 : 0 < s := by linarith
  have hq : 0 < √s := Real.sqrt_pos.2 hs0
  have hqq : √s * √s = s := Real.mul_self_sqrt hs0.le
  have h2 : (1.4 : ℝ) ≤ √2 := by
    rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
  have ht : (2 * √s) * (2 * √s)⁻¹ = 1 := mul_inv_cancel₀ (by positivity)
  have htpos : 0 < (2 * √s)⁻¹ := inv_pos.2 (by positivity)
  have hinv : (2 * √s)⁻¹ ≤ √s := by nlinarith
  have he := exp_pos (-(√2 * s))
  have : √s ≤ 4 * (√2 * √s - (2 * √s)⁻¹) := by nlinarith
  nlinarith

/-- `√s e^{−√2 s} → 0` at infinity (copy of a private lemma of `Infra/ModeZero/Green.lean`). -/
private theorem tendsto_decayWeight :
    Tendsto (fun s ↦ √s * exp (-(√2 * s))) atTop (𝓝 0) := by
  refine (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (1 / 2) √2 (by positivity)).congr' ?_
  filter_upwards with s
  rw [← Real.sqrt_eq_rpow, neg_mul]

/-- **Tail bound** (after `integral_Ioi_decay` of `Infra/ModeZero/Green.lean`, from `1/2`). If
`|g s| ≤ M √s e^{−√2 s}` on `[1/2, ∞)` and `g` is continuous on `(0, ∞)`, then `g` is integrable
on `(r, ∞)` for `r ≥ 1/2` and `|∫_r^∞ g| ≤ 4 M √r e^{−√2 r}`. -/
theorem tail_decay {g : ℝ → ℝ} {M r : ℝ} (hM : 0 ≤ M) (hr : 1 / 2 ≤ r)
    (hc : ContinuousOn g (Ioi 0)) (hg : ∀ s, 1 / 2 ≤ s → |g s| ≤ M * (√s * exp (-(√2 * s)))) :
    IntegrableOn g (Ioi r) ∧ |∫ s in Ioi r, g s| ≤ 4 * M * (√r * exp (-(√2 * r))) := by
  have hr0 : 0 < r := by linarith
  set G' : ℝ → ℝ := fun s ↦ exp (-(√2 * s)) * ((2 * √s)⁻¹ - √2 * √s) with hG'
  have hderiv : ∀ x ∈ Ioi r, HasDerivAt (fun s ↦ √s * exp (-(√2 * s))) (G' x) x :=
    fun x hx ↦ hasDerivAt_decayWeight (hr0.trans hx)
  have hcont : ContinuousWithinAt (fun s ↦ √s * exp (-(√2 * s))) (Ici r) r :=
    (hasDerivAt_decayWeight hr0).continuousAt.continuousWithinAt
  have hneg : ∀ x ∈ Ioi r, G' x ≤ 0 := fun x hx ↦ by
    have := decayWeight_le_neg_deriv (hr.trans (le_of_lt hx))
    have : 0 ≤ √x * exp (-(√2 * x)) := by positivity
    simp only [hG']
    linarith
  have hI : IntegrableOn G' (Ioi r) :=
    integrableOn_Ioi_deriv_of_nonpos hcont hderiv hneg tendsto_decayWeight
  have hval : ∫ s in Ioi r, G' s = 0 - √r * exp (-(√2 * r)) :=
    integral_Ioi_of_hasDerivAt_of_nonpos hcont hderiv hneg tendsto_decayWeight
  have hb : ∀ s ∈ Ioi r, |g s| ≤ 4 * M * -G' s := fun s hs ↦ by
    have h1 := hg s (hr.trans (le_of_lt hs))
    have h2 := decayWeight_le_neg_deriv (hr.trans (le_of_lt hs))
    calc |g s| ≤ M * (√s * exp (-(√2 * s))) := h1
      _ ≤ M * (4 * -G' s) := by gcongr
      _ = 4 * M * -G' s := by ring
  have hbI : IntegrableOn (fun s ↦ 4 * M * -G' s) (Ioi r) := hI.neg.const_mul (4 * M)
  refine ⟨integrableOn_of_le measurableSet_Ioi (hc.mono (Ioi_subset_Ioi hr0.le)) hbI hb, ?_⟩
  calc |∫ s in Ioi r, g s| ≤ ∫ s in Ioi r, 4 * M * -G' s :=
        abs_integral_le_of_le measurableSet_Ioi hbI hb
    _ = 4 * M * (√r * exp (-(√2 * r))) := by
        rw [MeasureTheory.integral_const_mul, MeasureTheory.integral_neg, hval]; ring

end GLSolvability.ModeOneEstimates
