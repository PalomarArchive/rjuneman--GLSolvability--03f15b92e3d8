/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
import GLSolvability.Infra.ModeOne.InfinityAlgebraic

/-!
# Independence of the basis of mode `k ≥ 2` at infinity

Node H2 of `BLUEPRINT.md` (Lemma 4.6 of the paper). Four functions with the leading behaviour
(4.13) at infinity are linearly independent: the coefficient of the growing exponential vanishes
(second components, against `r^k`), then that of `r^k` (first components), then that of `r^{−k}`
(first components, against `e^{−√2 r}`), and finally that of the decaying exponential.

## Main results

* `highMode_independent`
-/

open Set Filter Topology Real

namespace GLSolvability.HigherModeInfinity

open GLSolvability.ModeOneInfinity

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

private theorem eq_zero_of_abs_mul_le {a M R : ℝ} {g : ℝ → ℝ} (hg : Tendsto g atTop atTop)
    (h : ∀ r, R < r → |a| * g r ≤ M) : a = 0 := by
  by_contra ha
  have hpos : 0 < |a| := abs_pos.2 ha
  obtain ⟨r, hr1, hr2⟩ := ((hg.eventually_gt_atTop ((M + 1) / |a|)).and
    (eventually_gt_atTop R)).exists
  have h1 := h r hr2
  have h2 : (M + 1) / |a| * |a| < g r * |a| := mul_lt_mul_of_pos_right hr1 hpos
  rw [div_mul_cancel₀ _ hpos.ne'] at h2
  linarith

/-- An upper bound from an asymptotic expansion. -/
private theorem abs_le_of_sub {a X C Y : ℝ} (h : |a - X| ≤ C * Y) (hY : 0 ≤ Y) :
    |a| ≤ |X| + |C| * Y := by
  have h1 := abs_sub_abs_le_abs_sub a X
  have h2 : C * Y ≤ |C| * Y := mul_le_mul_of_nonneg_right (le_abs_self C) hY
  linarith

/-- A lower bound from an asymptotic expansion with a small relative error. -/
private theorem half_le_of_sub {a X C ρ : ℝ} (h : |a - X| ≤ C * (ρ * X)) (hX : 0 ≤ X)
    (hρ : 0 ≤ ρ) (hCρ : |C| * ρ ≤ 1 / 2) : X / 2 ≤ |a| := by
  have h1 := abs_sub_abs_le_abs_sub X a
  rw [abs_sub_comm, abs_of_nonneg hX] at h1
  have h2 : C * (ρ * X) ≤ |C| * ρ * X := by
    rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_abs_self C) hρ) hX
  have h3 : |C| * ρ * X ≤ 1 / 2 * X := mul_le_mul_of_nonneg_right hCρ hX
  linarith

private theorem rpow_sub_two_eq {r : ℝ} (hr : 0 < r) (a : ℝ) :
    r ^ (a - 2) = (r ^ 2)⁻¹ * r ^ a := by
  rw [Real.rpow_sub hr, Real.rpow_two, div_eq_inv_mul]

/-- **Independence** of four functions with the asymptotics (4.13) (Lemma 4.6). -/
theorem highMode_independent {k : ℕ} (hk : 1 ≤ k) {R C₀ C₁ C₂ C₃ : ℝ} (hR : 1 ≤ R)
    {z₀ z₁ z₂ z₃ : ℝ → ℝ²}
    (h₀ : ∀ r, R < r → |z₀ r 0 - r ^ (-(k : ℝ))| ≤ C₀ * r ^ (-(k : ℝ) - 2) ∧
      |z₀ r 1 + k * r ^ (-(k : ℝ) - 2)| ≤ C₀ * r ^ (-(k : ℝ) - 4))
    (h₁ : ∀ r, R < r → |z₁ r 0 - r ^ (k : ℝ)| ≤ C₁ * r ^ ((k : ℝ) - 2) ∧
      |z₁ r 1 + k * r ^ ((k : ℝ) - 2)| ≤ C₁ * r ^ ((k : ℝ) - 4))
    (h₂ : ∀ r, R < r → |z₂ r 1 - r ^ (-(1 / 2 : ℝ)) * exp (√2 * r)| ≤
      C₂ * (r ^ (-(3 / 2 : ℝ)) * exp (√2 * r)))
    (h₃ : ∀ r, R < r → |z₃ r 0 - k * (r ^ (-(5 / 2 : ℝ)) * exp (-(√2 * r)))| ≤
        C₃ * (r ^ (-(7 / 2 : ℝ)) * exp (-(√2 * r))) ∧
      |z₃ r 1 - r ^ (-(1 / 2 : ℝ)) * exp (-(√2 * r))| ≤
        C₃ * (r ^ (-(3 / 2 : ℝ)) * exp (-(√2 * r))))
    (c : Fin 4 → ℝ) (hc : EqOn (∑ i, c i • (![z₀, z₁, z₂, z₃] : Fin 4 → ℝ → ℝ²) i) 0 (Ioi 0)) :
    c = 0 := by
  have hR0 : 0 < R := by linarith
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hk0 : (0 : ℝ) < k := by linarith
  have hsum : ∀ r, 0 < r → ∀ j : Fin 2,
      c 0 * z₀ r j + c 1 * z₁ r j + c 2 * z₂ r j + c 3 * z₃ r j = 0 := by
    intro r hr j
    have := congrArg (fun v : ℝ² ↦ v j) (hc (show r ∈ Ioi 0 from hr))
    simpa [Fin.sum_univ_four] using this
  have one_le : ∀ r, R < r → 1 ≤ r := fun r hr ↦ by linarith
  have rle : ∀ r, R < r → ∀ a b : ℝ, a ≤ b → r ^ a ≤ r ^ b := fun r hr a b hab ↦
    Real.rpow_le_rpow_of_exponent_le (one_le r hr) hab
  have rp1 : ∀ r, R < r → ∀ a : ℝ, a ≤ 0 → r ^ a ≤ 1 := fun r hr a ha ↦
    Real.rpow_le_one_of_one_le_of_nonpos (one_le r hr) ha
  have ex1 : ∀ r, R < r → exp (-(√2 * r)) ≤ 1 := fun r hr ↦
    exp_le_one_iff.2 (by have := one_le r hr; nlinarith [Real.sqrt_nonneg 2])
  have rpos : ∀ r, R < r → ∀ a : ℝ, 0 < r ^ a := fun r hr a ↦ Real.rpow_pos_of_pos (hR0.trans hr) a
  have rk1 : ∀ r, R < r → 1 ≤ r ^ (k : ℝ) := fun r hr ↦ Real.one_le_rpow (one_le r hr) hk0.le
  -- upper bounds
  have bz00 : ∀ r, R < r → |z₀ r 0| ≤ 1 + |C₀| := fun r hr ↦ by
    have h := abs_le_of_sub (h₀ r hr).1 (rpos r hr _).le
    rw [abs_of_pos (rpos r hr _)] at h
    have := rp1 r hr (-(k : ℝ)) (by linarith)
    have := mul_le_mul_of_nonneg_left (rp1 r hr (-(k : ℝ) - 2) (by linarith)) (abs_nonneg C₀)
    linarith
  have bz30 : ∀ r, R < r → |z₃ r 0| ≤ (k + |C₃|) * exp (-(√2 * r)) := fun r hr ↦ by
    have hr0 := hR0.trans hr
    have hE : 0 < exp (-(√2 * r)) := exp_pos _
    have h := abs_le_of_sub (h₃ r hr).1 (by positivity)
    rw [abs_of_pos (show (0 : ℝ) < k * (r ^ (-(5 / 2 : ℝ)) * exp (-(√2 * r))) by positivity)] at h
    have q1 := mul_le_mul_of_nonneg_right (rp1 r hr (-(5 / 2 : ℝ)) (by norm_num)) hE.le
    have q2 := mul_le_mul_of_nonneg_right (rp1 r hr (-(7 / 2 : ℝ)) (by norm_num)) hE.le
    have q1' := mul_le_mul_of_nonneg_left q1 hk0.le
    have q2' := mul_le_mul_of_nonneg_left q2 (abs_nonneg C₃)
    rw [one_mul] at q1' q2'
    nlinarith
  have bz01 : ∀ r, R < r → |z₀ r 1| ≤ (k + |C₀|) * r ^ (k : ℝ) := fun r hr ↦ by
    have hr0 := hR0.trans hr
    have h := abs_le_of_sub (X := -(k * r ^ (-(k : ℝ) - 2))) (by rw [sub_neg_eq_add]; exact
      (h₀ r hr).2) (rpos r hr _).le
    rw [abs_neg, abs_of_pos (show (0 : ℝ) < k * r ^ (-(k : ℝ) - 2) by positivity)] at h
    have q1 := mul_le_mul_of_nonneg_left (rle r hr (-(k : ℝ) - 2) k (by linarith)) hk0.le
    have q2 := mul_le_mul_of_nonneg_left (rle r hr (-(k : ℝ) - 4) k (by linarith)) (abs_nonneg C₀)
    nlinarith
  have bz11 : ∀ r, R < r → |z₁ r 1| ≤ (k + |C₁|) * r ^ (k : ℝ) := fun r hr ↦ by
    have hr0 := hR0.trans hr
    have h := abs_le_of_sub (X := -(k * r ^ ((k : ℝ) - 2))) (by rw [sub_neg_eq_add]; exact
      (h₁ r hr).2) (rpos r hr _).le
    rw [abs_neg, abs_of_pos (show (0 : ℝ) < k * r ^ ((k : ℝ) - 2) by positivity)] at h
    have q1 := mul_le_mul_of_nonneg_left (rle r hr ((k : ℝ) - 2) k (by linarith)) hk0.le
    have q2 := mul_le_mul_of_nonneg_left (rle r hr ((k : ℝ) - 4) k (by linarith)) (abs_nonneg C₁)
    nlinarith
  have bz31 : ∀ r, R < r → |z₃ r 1| ≤ (1 + |C₃|) * r ^ (k : ℝ) := fun r hr ↦ by
    have hr0 := hR0.trans hr
    have hE : 0 < exp (-(√2 * r)) := exp_pos _
    have h := abs_le_of_sub (h₃ r hr).2 (by positivity)
    rw [abs_of_pos (show (0 : ℝ) < r ^ (-(1 / 2 : ℝ)) * exp (-(√2 * r)) by positivity)] at h
    have q1 : r ^ (-(1 / 2 : ℝ)) * exp (-(√2 * r)) ≤ 1 :=
      mul_le_one₀ (rp1 r hr _ (by norm_num)) hE.le (ex1 r hr)
    have q2 : r ^ (-(3 / 2 : ℝ)) * exp (-(√2 * r)) ≤ 1 :=
      mul_le_one₀ (rp1 r hr _ (by norm_num)) hE.le (ex1 r hr)
    have q2' := mul_le_mul_of_nonneg_left q2 (abs_nonneg C₃)
    have := rk1 r hr
    have : 0 ≤ 1 + |C₃| := by positivity
    nlinarith
  -- the coefficient of the growing exponential vanishes
  have c2 : c 2 = 0 := by
    have hg : Tendsto (fun r : ℝ ↦ exp (√2 * r) / r ^ ((k : ℝ) + 1 / 2)) atTop atTop :=
      tendsto_exp_mul_div_rpow_atTop _ _ (by positivity)
    set M := |c 0| * (k + |C₀|) + |c 1| * (k + |C₁|) + |c 3| * (1 + |C₃|) with hM
    refine eq_zero_of_abs_mul_le hg (R := max R (2 * |C₂|)) (M := 2 * M) fun r hr ↦ ?_
    have hrR : R < r := (le_max_left _ _).trans_lt hr
    have hrC : 2 * |C₂| < r := (le_max_right _ _).trans_lt hr
    have hr0 := hR0.trans hrR
    have e := hsum r hr0 1
    have e' : c 2 * z₂ r 1 = -(c 0 * z₀ r 1 + c 1 * z₁ r 1 + c 3 * z₃ r 1) := by linarith
    have hab : |c 2| * |z₂ r 1| ≤ M * r ^ (k : ℝ) := by
      rw [← abs_mul, e', abs_neg]
      refine (abs_add_le_of (abs_add_le_of (abs_mul_le_of le_rfl (bz01 r hrR))
        (abs_mul_le_of le_rfl (bz11 r hrR))) (abs_mul_le_of le_rfl (bz31 r hrR))).trans_eq ?_
      rw [hM]; ring
    have hY : 0 < r ^ (-(1 / 2 : ℝ)) * exp (√2 * r) := by positivity
    have e3 : r ^ (-(3 / 2 : ℝ)) * exp (√2 * r) = r⁻¹ * (r ^ (-(1 / 2 : ℝ)) * exp (√2 * r)) := by
      rw [← rpow_neg_one' r, ← mul_assoc,
        rpow_mul_rpow_of_add hr0 (show (-1 : ℝ) + -(1 / 2) = -(3 / 2) by norm_num)]
    have hlow := half_le_of_sub ((h₂ r hrR).trans_eq (by rw [e3])) hY.le (inv_pos.2 hr0).le
      (by rw [← div_eq_mul_inv, div_le_iff₀ hr0]; linarith)
    have h1 := mul_le_mul_of_nonneg_left hlow (abs_nonneg (c 2))
    have hrk := rpos r hrR (k : ℝ)
    have eg : exp (√2 * r) / r ^ ((k : ℝ) + 1 / 2) =
        r ^ (-(1 / 2 : ℝ)) * exp (√2 * r) / r ^ (k : ℝ) := by
      rw [Real.rpow_add hr0, Real.rpow_neg hr0.le]
      field_simp
    rw [eg, ← mul_div_assoc, div_le_iff₀ hrk]
    linarith
  -- the coefficient of `r^k` vanishes
  have c1 : c 1 = 0 := by
    refine eq_zero_of_abs_mul_le (tendsto_rpow_atTop hk0) (R := max R (2 * |C₁|))
      (M := 2 * (|c 0| * (1 + |C₀|) + |c 3| * (k + |C₃|))) fun r hr ↦ ?_
    have hrR : R < r := (le_max_left _ _).trans_lt hr
    have hrC : 2 * |C₁| < r := (le_max_right _ _).trans_lt hr
    have hr0 := hR0.trans hrR
    have e := hsum r hr0 0
    rw [c2, zero_mul, add_zero] at e
    have e' : c 1 * z₁ r 0 = -(c 0 * z₀ r 0 + c 3 * z₃ r 0) := by linarith
    have hz3 : |z₃ r 0| ≤ k + |C₃| := by
      refine (bz30 r hrR).trans ?_
      have := ex1 r hrR
      have : 0 ≤ (k : ℝ) + |C₃| := by positivity
      nlinarith
    have hab : |c 1| * |z₁ r 0| ≤ |c 0| * (1 + |C₀|) + |c 3| * (k + |C₃|) := by
      rw [← abs_mul, e', abs_neg]
      exact abs_add_le_of (abs_mul_le_of le_rfl (bz00 r hrR)) (abs_mul_le_of le_rfl hz3)
    have hr1 := one_le r hrR
    have hρ : |C₁| * (r ^ 2)⁻¹ ≤ 1 / 2 := by
      rw [← div_eq_mul_inv, div_le_iff₀ (by positivity)]; nlinarith
    have hlow := half_le_of_sub ((h₁ r hrR).1.trans_eq (by rw [rpow_sub_two_eq hr0]))
      (rpos r hrR _).le (by positivity) hρ
    have := mul_le_mul_of_nonneg_left hlow (abs_nonneg (c 1))
    linarith
  -- the coefficient of `r^{−k}` vanishes
  have c0 : c 0 = 0 := by
    have hg : Tendsto (fun r : ℝ ↦ exp (√2 * r) / r ^ (k : ℝ)) atTop atTop :=
      tendsto_exp_mul_div_rpow_atTop _ _ (by positivity)
    refine eq_zero_of_abs_mul_le hg (R := max R (2 * |C₀|))
      (M := 2 * (|c 3| * (k + |C₃|))) fun r hr ↦ ?_
    have hrR : R < r := (le_max_left _ _).trans_lt hr
    have hrC : 2 * |C₀| < r := (le_max_right _ _).trans_lt hr
    have hr0 := hR0.trans hrR
    have e := hsum r hr0 0
    rw [c2, c1, zero_mul, zero_mul, add_zero, add_zero] at e
    have e' : c 0 * z₀ r 0 = -(c 3 * z₃ r 0) := by linarith
    have hab : |c 0| * |z₀ r 0| ≤ |c 3| * ((k + |C₃|) * exp (-(√2 * r))) := by
      rw [← abs_mul, e', abs_neg]
      exact abs_mul_le_of le_rfl (bz30 r hrR)
    have hr1 := one_le r hrR
    have hρ : |C₀| * (r ^ 2)⁻¹ ≤ 1 / 2 := by
      rw [← div_eq_mul_inv, div_le_iff₀ (by positivity)]; nlinarith
    have hlow := half_le_of_sub ((h₀ r hrR).1.trans_eq (by rw [rpow_sub_two_eq hr0]))
      (rpos r hrR _).le (by positivity) hρ
    have h1 := mul_le_mul_of_nonneg_left hlow (abs_nonneg (c 0))
    have hE : 0 < exp (√2 * r) := exp_pos _
    have hEE : exp (-(√2 * r)) * exp (√2 * r) = 1 := by rw [← exp_add]; simp
    have h2 := mul_le_mul_of_nonneg_right (h1.trans hab) hE.le
    have eg : exp (√2 * r) / r ^ (k : ℝ) = r ^ (-(k : ℝ)) * exp (√2 * r) := by
      rw [Real.rpow_neg hr0.le]; field_simp
    have e3 : |c 3| * ((k + |C₃|) * exp (-(√2 * r))) * exp (√2 * r) = |c 3| * (k + |C₃|) := by
      rw [mul_assoc, mul_assoc, hEE, mul_one]
    rw [eg]
    rw [e3] at h2
    linarith
  -- the coefficient of the decaying exponential vanishes
  have c3 : c 3 = 0 := by
    set r := R + 2 * |C₃| + 1 with hr
    have hrR : R < r := by have := abs_nonneg C₃; linarith
    have hr0 := hR0.trans hrR
    have e := hsum r hr0 1
    rw [c2, c1, c0, zero_mul, zero_mul, zero_mul, zero_add, zero_add, zero_add] at e
    have hz : z₃ r 1 ≠ 0 := by
      have hY : 0 < r ^ (-(1 / 2 : ℝ)) * exp (-(√2 * r)) := by positivity
      have e3 : r ^ (-(3 / 2 : ℝ)) * exp (-(√2 * r)) =
          r⁻¹ * (r ^ (-(1 / 2 : ℝ)) * exp (-(√2 * r))) := by
        rw [← rpow_neg_one' r, ← mul_assoc,
          rpow_mul_rpow_of_add hr0 (show (-1 : ℝ) + -(1 / 2) = -(3 / 2) by norm_num)]
      have hρ : |C₃| * r⁻¹ ≤ 1 / 2 := by
        rw [← div_eq_mul_inv, div_le_iff₀ hr0]; have := abs_nonneg C₃; linarith
      have hlow := half_le_of_sub ((h₃ r hrR).2.trans_eq (by rw [e3])) hY.le
        (inv_pos.2 hr0).le hρ
      have : 0 < |z₃ r 1| := by linarith
      exact abs_pos.1 this
    exact (mul_eq_zero.1 e).resolve_right hz
  funext i
  fin_cases i
  · exact c0
  · exact c1
  · exact c2
  · exact c3

end GLSolvability.HigherModeInfinity
