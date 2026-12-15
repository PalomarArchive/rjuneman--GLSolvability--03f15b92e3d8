/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
import GLSolvability.Infra.ModeOne.InfinityAlgebraic

/-!
# The exponential columns at infinity

Node T3 of `BLUEPRINT.md` (Lemma 3.6 of the paper).

The third and fourth columns of Lemma 3.6: with `c = ±√2` and `E = e^{c r}`, the explicit pair
`p = r^{−5/2} E`, `q = r^{−1/2} E` has residual `O(r^{−7/2} E)`, `O(r^{−5/2} E)` in (3.9), and
`exists_column` corrects it to an exact solution with relative errors `O(r⁻¹)`.

## Main results

* `exists_column_exp`
-/

open Set Filter Topology Real MeasureTheory

namespace GLSolvability.ModeOneInfinity

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

variable {w : ℝ → ℝ}

private theorem rpow_neg_nine_halves {s : ℝ} (hs : 0 < s) : s ^ (-(9 / 2 : ℝ)) = (√s)⁻¹ ^ 9 := by
  rw [← rpow_neg_half hs 9]; norm_num

/-- `r^a e^{c r}`. -/
private noncomputable def fpow (c a r : ℝ) : ℝ := r ^ a * exp (c * r)

private theorem hasDerivAt_fpow (c : ℝ) {a b r : ℝ} (hab : a - 1 = b) (hr : 0 < r) :
    HasDerivAt (fpow c a) (a * fpow c b r + c * fpow c a r) r := by
  have h1 := Real.hasDerivAt_rpow_const (x := r) (p := a) (Or.inl hr.ne')
  have h2 := ((hasDerivAt_id r).const_mul c).exp
  refine (h1.mul h2).congr_deriv ?_
  rw [← hab]
  simp only [fpow, id, mul_one]
  ring

private theorem continuousOn_fpow (c a : ℝ) {R : ℝ} (hR : 0 ≤ R) :
    ContinuousOn (fpow c a) (Ioi R) :=
  fun _ hr ↦ (hasDerivAt_fpow c rfl (lt_of_le_of_lt hR hr)).continuousAt.continuousWithinAt

/-- `p = r^{−5/2} E`. -/
private noncomputable def expP (c : ℝ) : ℝ → ℝ := fpow c (-(5 / 2))
/-- `p'`. -/
private noncomputable def expP' (c r : ℝ) : ℝ :=
  c * fpow c (-(5 / 2)) r - 5 / 2 * fpow c (-(7 / 2)) r
/-- `p''`. -/
private noncomputable def expP'' (c r : ℝ) : ℝ :=
  2 * fpow c (-(5 / 2)) r - 5 * c * fpow c (-(7 / 2)) r + 35 / 4 * fpow c (-(9 / 2)) r
/-- `q = r^{−1/2} E`. -/
private noncomputable def expQ (c : ℝ) : ℝ → ℝ := fpow c (-(1 / 2))
/-- `q'`. -/
private noncomputable def expQ' (c r : ℝ) : ℝ :=
  c * fpow c (-(1 / 2)) r - 1 / 2 * fpow c (-(3 / 2)) r
/-- `q''`. -/
private noncomputable def expQ'' (c r : ℝ) : ℝ :=
  2 * fpow c (-(1 / 2)) r - c * fpow c (-(3 / 2)) r + 3 / 4 * fpow c (-(5 / 2)) r

private theorem hasDerivAt_expP (c : ℝ) {r : ℝ} (hr : 0 < r) : HasDerivAt (expP c) (expP' c r) r :=
  (hasDerivAt_fpow c (by norm_num : (-(5 / 2) : ℝ) - 1 = -(7 / 2)) hr).congr_deriv
    (by simp only [expP']; ring)

private theorem hasDerivAt_expP' {c : ℝ} (hc : c ^ 2 = 2) {r : ℝ} (hr : 0 < r) :
    HasDerivAt (expP' c) (expP'' c r) r := by
  have h := ((hasDerivAt_fpow c (by norm_num : (-(5 / 2) : ℝ) - 1 = -(7 / 2)) hr).const_mul c).sub
    ((hasDerivAt_fpow c (by norm_num : (-(7 / 2) : ℝ) - 1 = -(9 / 2)) hr).const_mul (5 / 2))
  refine h.congr_deriv ?_
  simp only [expP'']
  linear_combination fpow c (-(5 / 2)) r * hc

private theorem hasDerivAt_expQ (c : ℝ) {r : ℝ} (hr : 0 < r) : HasDerivAt (expQ c) (expQ' c r) r :=
  (hasDerivAt_fpow c (by norm_num : (-(1 / 2) : ℝ) - 1 = -(3 / 2)) hr).congr_deriv
    (by simp only [expQ']; ring)

private theorem hasDerivAt_expQ' {c : ℝ} (hc : c ^ 2 = 2) {r : ℝ} (hr : 0 < r) :
    HasDerivAt (expQ' c) (expQ'' c r) r := by
  have h := ((hasDerivAt_fpow c (by norm_num : (-(1 / 2) : ℝ) - 1 = -(3 / 2)) hr).const_mul c).sub
    ((hasDerivAt_fpow c (by norm_num : (-(3 / 2) : ℝ) - 1 = -(5 / 2)) hr).const_mul (1 / 2))
  refine h.congr_deriv ?_
  simp only [expQ'']
  linear_combination fpow c (-(1 / 2)) r * hc

private theorem continuousOn_expP'' (c : ℝ) {R : ℝ} (hR : 0 ≤ R) :
    ContinuousOn (expP'' c) (Ioi R) :=
  ((continuousOn_const.mul (continuousOn_fpow c _ hR)).sub
    (continuousOn_const.mul (continuousOn_fpow c _ hR))).add
    (continuousOn_const.mul (continuousOn_fpow c _ hR))

private theorem continuousOn_expQ'' (c : ℝ) {R : ℝ} (hR : 0 ≤ R) :
    ContinuousOn (expQ'' c) (Ioi R) :=
  ((continuousOn_const.mul (continuousOn_fpow c _ hR)).sub
    (continuousOn_const.mul (continuousOn_fpow c _ hR))).add
    (continuousOn_const.mul (continuousOn_fpow c _ hR))

/-- The first residual, with `x = r^{−1/2}`. -/
private theorem resid₁_exp (c : ℝ) {r : ℝ} (hr : 0 < r) :
    resid₁ w (expP c) (expP' c) (expP'' c) (expQ c) r =
      exp (c * r) * (-4 * c * (√r)⁻¹ ^ 7 + 21 / 4 * (√r)⁻¹ ^ 9 + 2 * c * (√r)⁻¹ ^ 11 -
        5 * (√r)⁻¹ ^ 13) + 2 * (deriv w r / w r - 1 / r ^ 3) * expP' c r := by
  simp only [resid₁, expP, expP', expP'', expQ, fpow]
  rw [rpow_neg_five_halves' hr, rpow_neg_seven_halves hr, rpow_neg_nine_halves hr,
    rpow_neg_one_half hr]
  generalize deriv w r / w r = b
  generalize exp (c * r) = E
  have ht : 0 < √r := Real.sqrt_pos.2 hr
  have hsq : √r ^ 2 = r := Real.sq_sqrt hr.le
  generalize √r = t at ht hsq ⊢
  subst hsq
  field_simp
  ring

/-- The second residual, with `x = r^{−1/2}`. -/
private theorem resid₂_exp (c : ℝ) {r : ℝ} (hr : 0 < r) :
    resid₂ w (expP c) (expQ c) (expQ' c) (expQ'' c) r =
      exp (c * r) * (5 / 4 * (√r)⁻¹ ^ 5 + 2 * c * (√r)⁻¹ ^ 7 - 3 * (√r)⁻¹ ^ 9) +
        2 * (deriv w r / w r - 1 / r ^ 3) * expQ' c r + 2 * delta w r * expQ c r := by
  simp only [resid₂, expP, expQ, expQ', expQ'', fpow, delta]
  rw [rpow_neg_five_halves' hr, rpow_neg_three_halves' hr, rpow_neg_one_half hr]
  generalize deriv w r / w r = b
  generalize exp (c * r) = E
  generalize w r = W
  have ht : 0 < √r := Real.sqrt_pos.2 hr
  have hsq : √r ^ 2 = r := Real.sq_sqrt hr.le
  generalize √r = t at ht hsq ⊢
  subst hsq
  field_simp
  ring

/-! ### Residual bounds -/

private theorem abs_le_three_halves {c : ℝ} (hc : c ^ 2 = 2) : |c| ≤ 3 / 2 := by
  nlinarith [abs_nonneg c, sq_abs c]

private theorem abs_mono_le {x : ℝ} (hx0 : 0 < x) (hx1 : x ≤ 1) {a : ℝ} (ha : |a| ≤ 3 / 2) (k : ℝ)
    {m n : ℕ} (hmn : m ≤ n) (K : ℝ) (hK : |k| * 3 / 2 ≤ K) :
    |k * a * x ^ n| ≤ K * x ^ m := by
  rw [abs_mul, abs_mul, abs_of_pos (pow_pos hx0 n)]
  have h1 : x ^ n ≤ x ^ m := pow_le_pow_of_le_one hx0.le hx1 hmn
  have h2 : |k| * |a| ≤ K := by nlinarith [abs_nonneg k]
  have h3 : 0 ≤ |k| * |a| := by positivity
  calc |k| * |a| * x ^ n ≤ K * x ^ n := mul_le_mul_of_nonneg_right h2 (by positivity)
    _ ≤ K * x ^ m := mul_le_mul_of_nonneg_left h1 (h3.trans h2)

private theorem abs_resid₁_exp (hw : IsVortexProfile w) {c Cs r : ℝ} (hc : c ^ 2 = 2) (hCs : 0 ≤ Cs)
    (hr : 8 ≤ r) (he : |deriv w r / w r - 1 / r ^ 3| ≤ Cs / r ^ 5) :
    |w r * resid₁ w (expP c) (expP' c) (expP'' c) (expQ c) r| ≤
      (25 + 8 * Cs) * (r ^ (-(7 / 2 : ℝ)) * exp (c * r)) := by
  have hr0 : 0 < r := by linarith
  have hw1 := hw.abs_lt_one hr0
  have hca := abs_le_three_halves hc
  have hx0 : 0 < (√r)⁻¹ := by positivity
  have hx1 : (√r)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (Real.one_le_sqrt.2 (by linarith))
  have he' : |deriv w r / w r - 1 / r ^ 3| ≤ Cs * (√r)⁻¹ ^ 10 := he.trans_eq (by
    rw [← sqrt_pow_even hr0.le 5, inv_pow]; ring)
  rw [resid₁_exp c hr0, rpow_neg_seven_halves hr0]
  simp only [expP', fpow]
  rw [rpow_neg_five_halves' hr0, rpow_neg_seven_halves hr0]
  have hE : 0 < exp (c * r) := exp_pos _
  generalize deriv w r / w r - 1 / r ^ 3 = e at he' ⊢
  generalize exp (c * r) = E at hE ⊢
  generalize (√r)⁻¹ = x at hx0 hx1 he' ⊢
  have t1 := abs_mono_le hx0 hx1 hca (-4) (le_refl 7) 6 (by norm_num)
  have t2 := abs_mono_le hx0 hx1 (a := 1) (by norm_num) (21 / 4) (by norm_num : 7 ≤ 9) 8
    (by norm_num)
  have t3 := abs_mono_le hx0 hx1 hca 2 (by norm_num : 7 ≤ 11) 3 (by norm_num)
  have t4 := abs_mono_le hx0 hx1 (a := 1) (by norm_num) 5 (by norm_num : 7 ≤ 13) 8 (by norm_num)
  simp only [mul_one] at t2 t4
  have hP := abs_sub_le_of (abs_add_le_of (abs_add_le_of t1 t2) t3) t4
  have hEP : |E * (-4 * c * x ^ 7 + 21 / 4 * x ^ 9 + 2 * c * x ^ 11 - 5 * x ^ 13)| ≤
      E * (6 * x ^ 7 + 8 * x ^ 7 + 3 * x ^ 7 + 8 * x ^ 7) := by
    rw [abs_mul, abs_of_pos hE]; gcongr
  have hp1 : |c * (x ^ 5 * E)| ≤ 3 / 2 * (x ^ 5 * E) :=
    abs_mul_le_of hca (le_of_eq (abs_of_pos (by positivity)))
  have hp2 : |5 / 2 * (x ^ 7 * E)| ≤ 5 / 2 * (x ^ 5 * E) := by
    rw [abs_of_pos (by positivity)]
    have := pow_le_pow_of_le_one hx0.le hx1 (by norm_num : 5 ≤ 7)
    gcongr
  have hep : |2 * e * (c * (x ^ 5 * E) - 5 / 2 * (x ^ 7 * E))| ≤
      2 * (Cs * x ^ 10) * (3 / 2 * (x ^ 5 * E) + 5 / 2 * (x ^ 5 * E)) :=
    abs_mul_le_of (abs_mul_le_of (by norm_num) he') (abs_sub_le_of hp1 hp2)
  have h15 : x ^ 15 ≤ x ^ 7 := pow_le_pow_of_le_one hx0.le hx1 (by norm_num)
  have h15' : Cs * (x ^ 15 * E) ≤ Cs * (x ^ 7 * E) := by gcongr
  have hx7 : 0 ≤ x ^ 7 * E := by positivity
  calc _ ≤ |E * (-4 * c * x ^ 7 + 21 / 4 * x ^ 9 + 2 * c * x ^ 11 - 5 * x ^ 13) +
        2 * e * (c * (x ^ 5 * E) - 5 / 2 * (x ^ 7 * E))| := by
        rw [abs_mul]; exact mul_le_of_le_one_left (abs_nonneg _) hw1.le
    _ ≤ _ := abs_add_le_of hEP hep
    _ ≤ (25 + 8 * Cs) * (x ^ 7 * E) := by
        have e1 : 2 * (Cs * x ^ 10) * (3 / 2 * (x ^ 5 * E) + 5 / 2 * (x ^ 5 * E)) =
          8 * (Cs * (x ^ 15 * E)) := by ring
        rw [e1]
        nlinarith

private theorem abs_resid₂_exp (hw : IsVortexProfile w) {c Cs r : ℝ} (hc : c ^ 2 = 2) (hCs : 0 ≤ Cs)
    (hr : 8 ≤ r) (he : |deriv w r / w r - 1 / r ^ 3| ≤ Cs / r ^ 5)
    (hδ : |delta w r| ≤ Cs / r ^ 4) :
    |w r * √r * resid₂ w (expP c) (expQ c) (expQ' c) (expQ'' c) r| ≤
      (10 + 6 * Cs) * (r ^ (-2 : ℝ) * exp (c * r)) := by
  have hr0 : 0 < r := by linarith
  have hw1 := hw.abs_lt_one hr0
  have hca := abs_le_three_halves hc
  have hs0 : 0 < √r := Real.sqrt_pos.2 hr0
  have hx0 : 0 < (√r)⁻¹ := by positivity
  have hx1 : (√r)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (Real.one_le_sqrt.2 (by linarith))
  have he' : |deriv w r / w r - 1 / r ^ 3| ≤ Cs * (√r)⁻¹ ^ 10 := he.trans_eq (by
    rw [← sqrt_pow_even hr0.le 5, inv_pow]; ring)
  have hδ' : |delta w r| ≤ Cs * (√r)⁻¹ ^ 8 := hδ.trans_eq (by
    rw [← sqrt_pow_even hr0.le 4, inv_pow]; ring)
  have hr2 : r ^ (-2 : ℝ) = (√r)⁻¹ ^ 4 := by
    rw [rpow_neg_two hr0, ← sqrt_pow_even hr0.le 2, inv_pow]
  rw [resid₂_exp c hr0, hr2]
  simp only [expQ', expQ, fpow]
  rw [rpow_neg_three_halves' hr0, rpow_neg_one_half hr0]
  have hE : 0 < exp (c * r) := exp_pos _
  generalize deriv w r / w r - 1 / r ^ 3 = e at he' ⊢
  generalize delta w r = d at hδ' ⊢
  generalize exp (c * r) = E at hE ⊢
  generalize √r = t at hs0 hx0 hx1 he' hδ' ⊢
  set x := t⁻¹ with hx
  have t1 := abs_mono_le hx0 hx1 (a := 1) (by norm_num) (5 / 4) (le_refl 5) 2 (by norm_num)
  have t2 := abs_mono_le hx0 hx1 hca 2 (by norm_num : 5 ≤ 7) 3 (by norm_num)
  have t3 := abs_mono_le hx0 hx1 (a := 1) (by norm_num) 3 (by norm_num : 5 ≤ 9) 5 (by norm_num)
  simp only [mul_one] at t1 t3
  have hP := abs_sub_le_of (abs_add_le_of t1 t2) t3
  have hEP : |E * (5 / 4 * x ^ 5 + 2 * c * x ^ 7 - 3 * x ^ 9)| ≤
      E * (2 * x ^ 5 + 3 * x ^ 5 + 5 * x ^ 5) := by
    rw [abs_mul, abs_of_pos hE]; gcongr
  have hq1 : |c * (x * E)| ≤ 3 / 2 * (x * E) :=
    abs_mul_le_of hca (le_of_eq (abs_of_pos (by positivity)))
  have hq2 : |1 / 2 * (x ^ 3 * E)| ≤ 1 / 2 * (x * E) := by
    rw [abs_of_pos (by positivity)]
    have := pow_le_pow_of_le_one hx0.le hx1 (by norm_num : 1 ≤ 3)
    rw [pow_one] at this
    gcongr
  have heq : |2 * e * (c * (x * E) - 1 / 2 * (x ^ 3 * E))| ≤
      2 * (Cs * x ^ 10) * (3 / 2 * (x * E) + 1 / 2 * (x * E)) :=
    abs_mul_le_of (abs_mul_le_of (by norm_num) he') (abs_sub_le_of hq1 hq2)
  have hdq : |2 * d * (x * E)| ≤ 2 * (Cs * x ^ 8) * (x * E) :=
    abs_mul_le_of (abs_mul_le_of (by norm_num) hδ') (le_of_eq (abs_of_pos (by positivity)))
  have hres := abs_add_le_of (abs_add_le_of hEP heq) hdq
  have h11 : Cs * (x ^ 11 * E) ≤ Cs * (x ^ 5 * E) := by
    have := pow_le_pow_of_le_one hx0.le hx1 (by norm_num : 5 ≤ 11); gcongr
  have h9 : Cs * (x ^ 9 * E) ≤ Cs * (x ^ 5 * E) := by
    have := pow_le_pow_of_le_one hx0.le hx1 (by norm_num : 5 ≤ 9); gcongr
  have hres' : |E * (5 / 4 * x ^ 5 + 2 * c * x ^ 7 - 3 * x ^ 9) +
      2 * e * (c * (x * E) - 1 / 2 * (x ^ 3 * E)) + 2 * d * (x * E)| ≤
      (10 + 6 * Cs) * (x ^ 5 * E) := by
    refine hres.trans ?_
    have e1 : E * (2 * x ^ 5 + 3 * x ^ 5 + 5 * x ^ 5) +
        2 * (Cs * x ^ 10) * (3 / 2 * (x * E) + 1 / 2 * (x * E)) +
        2 * (Cs * x ^ 8) * (x * E) = 10 * (x ^ 5 * E) + 4 * (Cs * (x ^ 11 * E)) +
        2 * (Cs * (x ^ 9 * E)) := by ring
    rw [e1]
    nlinarith
  calc _ ≤ t * |E * (5 / 4 * x ^ 5 + 2 * c * x ^ 7 - 3 * x ^ 9) +
        2 * e * (c * (x * E) - 1 / 2 * (x ^ 3 * E)) + 2 * d * (x * E)| := by
        rw [abs_mul, abs_mul, abs_of_pos hs0]
        exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_left hs0.le hw1.le) (abs_nonneg _)
    _ ≤ t * ((10 + 6 * Cs) * (x ^ 5 * E)) := by gcongr
    _ = (10 + 6 * Cs) * (x ^ 4 * E) := by rw [hx]; field_simp

/-! ### The column -/

/-- The coupling coefficient `5/(4s²) + 3δ` is `O(s⁻²)`. -/
private theorem abs_coupling_le' {s : ℝ} (hs : 8 ≤ s) (hδ : |delta w s| ≤ 1 / (100 * s ^ 2)) :
    |5 / (4 * s ^ 2) + 3 * delta w s| ≤ 2 * (s ^ 2)⁻¹ := by
  have hs0 : 0 < s := by linarith
  calc _ ≤ 5 / (4 * s ^ 2) + 3 * |delta w s| := by
        refine (abs_add_le _ _).trans ?_
        rw [abs_of_pos (by positivity), abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3)]
    _ ≤ 5 / (4 * s ^ 2) + 3 * (1 / (100 * s ^ 2)) := by gcongr
    _ = (5 / 4 + 3 / 100) * (s ^ 2)⁻¹ := by field_simp
    _ ≤ 2 * (s ^ 2)⁻¹ := by gcongr; norm_num

/-- **The exponential columns** (Lemma 3.6): for `c = ±√2`, a solution
`(r^{−5/2} e^{c r} + O(r^{−7/2} e^{c r}), r^{−1/2} e^{c r} + O(r^{−3/2} e^{c r}))` of (3.9) on
`(R, ∞)`, with derivative bounds, given Green operators with the weights of `eulerGreen_grow`,
`expGreen_grow` (`c = √2`) or larger ones (`c = −√2`). -/
theorem exists_column_exp (hw : IsVortexProfile w) {R Cs c : ℝ} (hc : c ^ 2 = 2) (hR : 8 ≤ R)
    (hCs : 0 ≤ Cs)
    (hsharp : ∀ s, 1 ≤ s →
      |delta w s| ≤ Cs / s ^ 4 ∧ |deriv w s / w s - 1 / s ^ 3| ≤ Cs / s ^ 5)
    (hRC : 100 * Cs ≤ R ^ 2) {T₁ T₁' T₂ T₂' : (ℝ → ℝ) → ℝ → ℝ}
    (hT₁ : EulerGreen R T₁ T₁' (fun s ↦ s ^ (-(7 / 2 : ℝ)) * exp (c * s))
      (fun r ↦ 2 * (r ^ (-(7 / 2 : ℝ)) * exp (c * r)))
      (fun r ↦ 4 * (r ^ (-(7 / 2 : ℝ)) * exp (c * r))))
    (hT₂ : ExpGreen R T₂ T₂' (fun s ↦ s ^ (-2 : ℝ) * exp (c * s))
      (fun r ↦ r ^ (-1 : ℝ) * exp (c * r)) (fun r ↦ 2 * (r ^ (-1 : ℝ) * exp (c * r)))) :
    ∃ C : ℝ, ∃ u u' : ℝ → ℝ², IsModeSolution w 1 1 (Ioi R) 0 u u' ∧ ∀ r, R < r →
      |u r 0 - r ^ (-(5 / 2 : ℝ)) * exp (c * r)| ≤ C * (r ^ (-(7 / 2 : ℝ)) * exp (c * r)) ∧
      |u r 1 - r ^ (-(1 / 2 : ℝ)) * exp (c * r)| ≤ C * (r ^ (-(3 / 2 : ℝ)) * exp (c * r)) ∧
      |u' r 0 - c * (r ^ (-(5 / 2 : ℝ)) * exp (c * r))| ≤
        C * (r ^ (-(7 / 2 : ℝ)) * exp (c * r)) ∧
      |u' r 1 - c * (r ^ (-(1 / 2 : ℝ)) * exp (c * r))| ≤
        C * (r ^ (-(3 / 2 : ℝ)) * exp (c * r)) := by
  have hR0 : 0 < R := by linarith
  set G : ℝ := 80 + 48 * Cs with hG
  have hG0 : 0 ≤ G := by positivity
  have hpos : ∀ s, R < s → 0 < s := fun s hs ↦ hR0.trans hs
  have hQ₁ : ∀ s, R < s → |delta w s| * (2 * (s ^ (-(7 / 2 : ℝ)) * exp (c * s))) +
      2 * s ^ (-(5 / 2 : ℝ)) * (1 / 8 * (s ^ (-1 : ℝ) * exp (c * s))) ≤
        1 / 2 * (s ^ (-(7 / 2 : ℝ)) * exp (c * s)) := by
    intro s hs
    have hs0 := hpos s hs
    have hδ := abs_delta_le_of hR hRC hs (hsharp s (by linarith)).1
    have h64 : 64 ≤ s ^ 2 := by nlinarith
    have hδ8 : |delta w s| ≤ 1 / 8 := hδ.trans (by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith)
    rw [show 2 * s ^ (-(5 / 2 : ℝ)) * (1 / 8 * (s ^ (-1 : ℝ) * exp (c * s))) =
      1 / 4 * (s ^ (-(5 / 2 : ℝ)) * s ^ (-1 : ℝ) * exp (c * s)) by ring,
      rpow_mul_rpow_of_add hs0 (show (-(5 / 2 : ℝ)) + -1 = -(7 / 2) by norm_num)]
    have hz : 0 < s ^ (-(7 / 2 : ℝ)) * exp (c * s) := by positivity
    generalize s ^ (-(7 / 2 : ℝ)) * exp (c * s) = z at hz ⊢
    nlinarith [mul_le_mul_of_nonneg_right hδ8 (by positivity : (0 : ℝ) ≤ 2 * z)]
  have hQ₂ : ∀ s, R < s → 2 * s ^ (-(3 / 2 : ℝ)) * (2 * (s ^ (-(7 / 2 : ℝ)) * exp (c * s))) +
      |5 / (4 * s ^ 2) + 3 * delta w s| * (1 / 8 * (s ^ (-1 : ℝ) * exp (c * s))) ≤
        1 / 2 * (1 / 8 * (s ^ (-2 : ℝ) * exp (c * s))) := by
    intro s hs
    have hs0 := hpos s hs
    have hδ := abs_delta_le_of hR hRC hs (hsharp s (by linarith)).1
    have hcp := abs_coupling_le' (by linarith) hδ
    rw [show 2 * s ^ (-(3 / 2 : ℝ)) * (2 * (s ^ (-(7 / 2 : ℝ)) * exp (c * s))) =
      4 * (s ^ (-(3 / 2 : ℝ)) * s ^ (-(7 / 2 : ℝ))) * exp (c * s) by ring,
      rpow_mul_rpow_of_add hs0 (show (-(3 / 2 : ℝ)) + -(7 / 2) = -((5 : ℕ) : ℝ) by norm_num),
      rpow_neg_natCast' hs0, rpow_neg_one' s, rpow_neg_two hs0]
    rw [show (s ^ 5)⁻¹ = s⁻¹ ^ 5 by rw [inv_pow], show (s ^ 2)⁻¹ = s⁻¹ ^ 2 by rw [inv_pow]]
      at *
    have hy : 0 < s⁻¹ := inv_pos.2 hs0
    have hy8 : s⁻¹ ≤ 1 / 8 := by rw [inv_le_comm₀ hs0 (by norm_num)]; linarith
    have hE : 0 < exp (c * s) := exp_pos _
    generalize s⁻¹ = y at hy hy8 hcp ⊢
    generalize exp (c * s) = E at hE ⊢
    have hk0 := abs_nonneg (5 / (4 * s ^ 2) + 3 * delta w s)
    generalize |5 / (4 * s ^ 2) + 3 * delta w s| = k at hcp hk0 ⊢
    have h1 : 4 * y ^ 5 + k * (1 / 8 * y) ≤ 1 / 2 * (1 / 8 * y ^ 2) := by
      have a1 : k * (1 / 8 * y) ≤ 2 * y ^ 2 * (1 / 8 * y) := by gcongr
      have a2 : y ^ 3 ≤ 1 / 8 * y ^ 2 := by nlinarith [sq_nonneg y]
      have a3 : y ^ 5 ≤ 1 / 64 * y ^ 3 := by nlinarith [pow_pos hy 3, sq_nonneg y]
      nlinarith
    nlinarith [mul_le_mul_of_nonneg_right h1 hE.le]
  have hp : ∀ r ∈ Ioi R, HasDerivAt (expP c) (expP' c r) r ∧ HasDerivAt (expP' c) (expP'' c r) r :=
    fun r hr ↦ ⟨hasDerivAt_expP c (hpos r hr), hasDerivAt_expP' hc (hpos r hr)⟩
  have hq : ∀ r ∈ Ioi R, HasDerivAt (expQ c) (expQ' c r) r ∧ HasDerivAt (expQ' c) (expQ'' c r) r :=
    fun r hr ↦ ⟨hasDerivAt_expQ c (hpos r hr), hasDerivAt_expQ' hc (hpos r hr)⟩
  have hec := continuousOn_resid hw hR0
    (fun r hr ↦ (hp r hr).1.continuousAt.continuousWithinAt)
    (fun r hr ↦ (hp r hr).2.continuousAt.continuousWithinAt) (continuousOn_expP'' c hR0.le)
    (fun r hr ↦ (hq r hr).1.continuousAt.continuousWithinAt)
    (fun r hr ↦ (hq r hr).2.continuousAt.continuousWithinAt) (continuousOn_expQ'' c hR0.le)
  have he₁ : ∀ s, R < s → |w s * resid₁ w (expP c) (expP' c) (expP'' c) (expQ c) s| ≤
      G * (s ^ (-(7 / 2 : ℝ)) * exp (c * s)) := by
    intro s hs
    refine (abs_resid₁_exp hw hc hCs (by linarith) (hsharp s (by linarith)).2).trans ?_
    have : 0 ≤ s ^ (-(7 / 2 : ℝ)) * exp (c * s) := by have := hpos s hs; positivity
    gcongr
    linarith
  have he₂ : ∀ s, R < s → |w s * √s * resid₂ w (expP c) (expQ c) (expQ' c) (expQ'' c) s| ≤
      G * (1 / 8 * (s ^ (-2 : ℝ) * exp (c * s))) := by
    intro s hs
    have hs1 := hsharp s (by linarith)
    refine (abs_resid₂_exp hw hc hCs (by linarith) hs1.2 hs1.1).trans (le_of_eq ?_)
    rw [hG]; ring
  obtain ⟨u, u', hu, hb⟩ := exists_column hw (by linarith) hT₁
    (hT₂.scale (by norm_num : (0 : ℝ) < 1 / 8))
    (fun r hr ↦ by have := hpos r hr; positivity) (fun r hr ↦ by have := hpos r hr; positivity)
    (continuousOn_const.mul (continuousOn_fpow c _ hR0.le))
    (continuousOn_const.mul (continuousOn_fpow c _ hR0.le))
    (by norm_num : (0 : ℝ) ≤ 1 / 2) le_rfl hQ₁ hQ₂ (isModeSolution_ansatz hp hq) hec hG0
    (by simpa using he₁) (by simpa using he₂)
  refine ⟨10 * (G / w 1) + 3, u, u', hu, fun r hr ↦ ?_⟩
  obtain ⟨b1, b2, b3, b4⟩ := hb r hr
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at b1 b2 b3 b4
  have hr0 := hpos r hr
  have hr8 : 8 ≤ r := by linarith
  have hw1 : 0 < w 1 := hw.pos one_pos
  have hwr0 : 0 < w r := hw.pos hr0
  have hwr : w 1 ≤ w r := hw.strictMonoOn.monotoneOn (by simp) (by simp; linarith) (by linarith)
  set K := G / w 1 with hK
  have hK0 : 0 ≤ K := by positivity
  have hGw : G / w r ≤ K := div_le_div_of_nonneg_left hG0 hw1 hwr
  have hs0 : 0 < √r := Real.sqrt_pos.2 hr0
  have hsq : √r ^ 2 = r := Real.sq_sqrt hr0.le
  have hE : 0 < exp (c * r) := exp_pos _
  have hz : 0 < r ^ (-(7 / 2 : ℝ)) * exp (c * r) := by positivity
  have hz' : 0 < r ^ (-(3 / 2 : ℝ)) * exp (c * r) := by positivity
  have hr1 : r ^ (-1 : ℝ) * exp (c * r) / √r = r ^ (-(3 / 2 : ℝ)) * exp (c * r) := by
    have hry : r⁻¹ = (√r)⁻¹ ^ 2 := by rw [inv_pow, hsq]
    rw [rpow_neg_one' r, hry, rpow_neg_three_halves' hr0]
    field_simp
  have hir : r⁻¹ ≤ 1 / 8 := by rw [inv_le_comm₀ hr0 (by norm_num)]; linarith
  have c1 : |u r 0 - expP c r| ≤ K * (4 * (r ^ (-(7 / 2 : ℝ)) * exp (c * r))) := by
    refine b1.trans ?_
    calc 2 * G * (2 * (r ^ (-(7 / 2 : ℝ)) * exp (c * r))) / w r =
          G / w r * (4 * (r ^ (-(7 / 2 : ℝ)) * exp (c * r))) := by ring
      _ ≤ _ := by gcongr
  have c2 : |u' r 0 - expP' c r| ≤ K * (9 * (r ^ (-(7 / 2 : ℝ)) * exp (c * r))) := by
    refine b2.trans ?_
    calc 2 * G * (4 * (r ^ (-(7 / 2 : ℝ)) * exp (c * r)) +
          2 * (r ^ (-(7 / 2 : ℝ)) * exp (c * r)) / r) / w r =
          G / w r * ((8 + 4 * r⁻¹) * (r ^ (-(7 / 2 : ℝ)) * exp (c * r))) := by ring
      _ ≤ K * ((8 + 4 * r⁻¹) * (r ^ (-(7 / 2 : ℝ)) * exp (c * r))) := by gcongr
      _ ≤ _ := by gcongr; linarith
  have c3 : |u r 1 - expQ c r| ≤ K * (1 / 4 * (r ^ (-(3 / 2 : ℝ)) * exp (c * r))) := by
    refine b3.trans ?_
    calc 2 * G * (1 / 8 * (r ^ (-1 : ℝ) * exp (c * r))) / (w r * √r) =
          G / w r * (1 / 4 * (r ^ (-1 : ℝ) * exp (c * r) / √r)) := by field_simp; ring
      _ = G / w r * (1 / 4 * (r ^ (-(3 / 2 : ℝ)) * exp (c * r))) := by rw [hr1]
      _ ≤ _ := by gcongr
  have c4 : |u' r 1 - expQ' c r| ≤ K * (1 * (r ^ (-(3 / 2 : ℝ)) * exp (c * r))) := by
    refine b4.trans ?_
    calc 2 * G * (1 / 8 * (2 * (r ^ (-1 : ℝ) * exp (c * r))) +
          2 * (1 / 8 * (r ^ (-1 : ℝ) * exp (c * r))) / r) / (w r * √r) =
          G / w r * ((1 / 2 + 1 / 2 * r⁻¹) * (r ^ (-1 : ℝ) * exp (c * r) / √r)) := by
          field_simp; ring
      _ = G / w r * ((1 / 2 + 1 / 2 * r⁻¹) * (r ^ (-(3 / 2 : ℝ)) * exp (c * r))) := by rw [hr1]
      _ ≤ K * ((1 / 2 + 1 / 2 * r⁻¹) * (r ^ (-(3 / 2 : ℝ)) * exp (c * r))) := by gcongr
      _ ≤ _ := by gcongr; linarith
  have eP : expP c r = r ^ (-(5 / 2 : ℝ)) * exp (c * r) := by simp only [expP, fpow]
  have eQ : expQ c r = r ^ (-(1 / 2 : ℝ)) * exp (c * r) := by simp only [expQ, fpow]
  have eP' : expP' c r - c * (r ^ (-(5 / 2 : ℝ)) * exp (c * r)) =
      -(5 / 2 * (r ^ (-(7 / 2 : ℝ)) * exp (c * r))) := by simp only [expP', fpow]; ring
  have eQ' : expQ' c r - c * (r ^ (-(1 / 2 : ℝ)) * exp (c * r)) =
      -(1 / 2 * (r ^ (-(3 / 2 : ℝ)) * exp (c * r))) := by simp only [expQ', fpow]; ring
  have m1 := mul_nonneg hK0 hz.le
  have m2 := mul_nonneg hK0 hz'.le
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [eP] at c1; refine c1.trans ?_; linarith
  · rw [eQ] at c3; refine c3.trans ?_; linarith
  · calc _ = |(u' r 0 - expP' c r) + (expP' c r - c * (r ^ (-(5 / 2 : ℝ)) * exp (c * r)))| := by
          rw [sub_add_sub_cancel]
      _ ≤ K * (9 * (r ^ (-(7 / 2 : ℝ)) * exp (c * r))) +
          5 / 2 * (r ^ (-(7 / 2 : ℝ)) * exp (c * r)) :=
          abs_add_le_of c2 (by rw [eP', abs_neg, abs_of_pos (by positivity)])
      _ ≤ _ := by linarith
  · calc _ = |(u' r 1 - expQ' c r) + (expQ' c r - c * (r ^ (-(1 / 2 : ℝ)) * exp (c * r)))| := by
          rw [sub_add_sub_cancel]
      _ ≤ K * (1 * (r ^ (-(3 / 2 : ℝ)) * exp (c * r))) +
          1 / 2 * (r ^ (-(3 / 2 : ℝ)) * exp (c * r)) :=
          abs_add_le_of c4 (by rw [eQ', abs_neg, abs_of_pos (by positivity)])
      _ ≤ _ := by linarith

end GLSolvability.ModeOneInfinity
