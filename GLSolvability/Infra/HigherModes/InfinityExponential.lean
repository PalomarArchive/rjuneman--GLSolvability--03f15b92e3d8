/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
import GLSolvability.Infra.HigherModes.InfinityAlgebraic

/-!
# The exponential columns of mode `k ≥ 2` at infinity

Node H2 of `BLUEPRINT.md` (Lemma 4.6 of the paper). With `c = ±√2` and `E = e^{c r}`, the explicit
pair `p = k r^{−5/2} E`, `q = r^{−1/2} E` has residuals `O(r^{−7/2} E)`, `O(r^{−5/2} E)` in (4.9),
and `exists_columnK` corrects it with relative errors `O(r⁻¹)`.

## Main results

* `exists_column_growK`, `exists_column_decayK`
-/

open Set Filter Topology Real MeasureTheory

namespace GLSolvability.HigherModeInfinity

open GLSolvability.ModeOneInfinity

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

/-- `p = k r^{−5/2} E`. -/
private noncomputable def expP (k : ℕ) (c r : ℝ) : ℝ := k * fpow c (-(5 / 2)) r
/-- `p'`. -/
private noncomputable def expP' (k : ℕ) (c r : ℝ) : ℝ :=
  k * (c * fpow c (-(5 / 2)) r - 5 / 2 * fpow c (-(7 / 2)) r)
/-- `p''`. -/
private noncomputable def expP'' (k : ℕ) (c r : ℝ) : ℝ :=
  k * (2 * fpow c (-(5 / 2)) r - 5 * c * fpow c (-(7 / 2)) r + 35 / 4 * fpow c (-(9 / 2)) r)
/-- `q = r^{−1/2} E`. -/
private noncomputable def expQ (c : ℝ) : ℝ → ℝ := fpow c (-(1 / 2))
/-- `q'`. -/
private noncomputable def expQ' (c r : ℝ) : ℝ :=
  c * fpow c (-(1 / 2)) r - 1 / 2 * fpow c (-(3 / 2)) r
/-- `q''`. -/
private noncomputable def expQ'' (c r : ℝ) : ℝ :=
  2 * fpow c (-(1 / 2)) r - c * fpow c (-(3 / 2)) r + 3 / 4 * fpow c (-(5 / 2)) r

private theorem hasDerivAt_expP (k : ℕ) (c : ℝ) {r : ℝ} (hr : 0 < r) :
    HasDerivAt (expP k c) (expP' k c r) r :=
  ((hasDerivAt_fpow c (by norm_num : (-(5 / 2) : ℝ) - 1 = -(7 / 2)) hr).const_mul
    (k : ℝ)).congr_deriv (by simp only [expP']; ring)

private theorem hasDerivAt_expP' (k : ℕ) {c : ℝ} (hc : c ^ 2 = 2) {r : ℝ} (hr : 0 < r) :
    HasDerivAt (expP' k c) (expP'' k c r) r := by
  have h := (((hasDerivAt_fpow c (by norm_num : (-(5 / 2) : ℝ) - 1 = -(7 / 2)) hr).const_mul
    c).sub ((hasDerivAt_fpow c (by norm_num : (-(7 / 2) : ℝ) - 1 = -(9 / 2)) hr).const_mul
    (5 / 2))).const_mul (k : ℝ)
  refine h.congr_deriv ?_
  simp only [expP'']
  linear_combination (k : ℝ) * fpow c (-(5 / 2)) r * hc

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

private theorem continuousOn_expP'' (k : ℕ) (c : ℝ) {R : ℝ} (hR : 0 ≤ R) :
    ContinuousOn (expP'' k c) (Ioi R) :=
  continuousOn_const.mul (((continuousOn_const.mul (continuousOn_fpow c _ hR)).sub
    (continuousOn_const.mul (continuousOn_fpow c _ hR))).add
    (continuousOn_const.mul (continuousOn_fpow c _ hR)))

private theorem continuousOn_expQ'' (c : ℝ) {R : ℝ} (hR : 0 ≤ R) :
    ContinuousOn (expQ'' c) (Ioi R) :=
  ((continuousOn_const.mul (continuousOn_fpow c _ hR)).sub
    (continuousOn_const.mul (continuousOn_fpow c _ hR))).add
    (continuousOn_const.mul (continuousOn_fpow c _ hR))

/-- The first residual, with `x = r^{−1/2}`. -/
private theorem residK₁_exp (k : ℕ) (c : ℝ) {r : ℝ} (hr : 0 < r) :
    residK₁ w k (expP k c) (expP' k c) (expP'' k c) (expQ c) r =
      k * (exp (c * r) * (-4 * c * (√r)⁻¹ ^ 7 + (25 / 4 - (k : ℝ) ^ 2) * (√r)⁻¹ ^ 9 +
        2 * c * (√r)⁻¹ ^ 11 - 5 * (√r)⁻¹ ^ 13) + 2 * (deriv w r / w r - 1 / r ^ 3) *
          (c * ((√r)⁻¹ ^ 5 * exp (c * r)) - 5 / 2 * ((√r)⁻¹ ^ 7 * exp (c * r)))) := by
  simp only [residK₁, expP, expP', expP'', expQ, fpow]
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
private theorem residK₂_exp (k : ℕ) (c : ℝ) {r : ℝ} (hr : 0 < r) :
    residK₂ w k (expP k c) (expQ c) (expQ' c) (expQ'' c) r =
      exp (c * r) * ((9 / 4 - (k : ℝ) ^ 2) * (√r)⁻¹ ^ 5 + 2 * c * (√r)⁻¹ ^ 7 -
        (1 + 2 * (k : ℝ) ^ 2) * (√r)⁻¹ ^ 9) +
        2 * (deriv w r / w r - 1 / r ^ 3) * expQ' c r + 2 * delta w r * expQ c r := by
  simp only [residK₂, expP, expQ, expQ', expQ'', fpow, delta]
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

private theorem abs_sq_sub_le (k : ℕ) (a : ℝ) (ha : 0 ≤ a) :
    |a - (k : ℝ) ^ 2| * 3 / 2 ≤ 3 / 2 * (k : ℝ) ^ 2 + 3 / 2 * a := by
  have : |a - (k : ℝ) ^ 2| ≤ (k : ℝ) ^ 2 + a := by
    rw [abs_le]; constructor <;> nlinarith [sq_nonneg (k : ℝ)]
  linarith

private theorem abs_residK₁_exp (hw : IsVortexProfile w) {k : ℕ} {c Cs r : ℝ} (hc : c ^ 2 = 2)
    (hCs : 0 ≤ Cs) (hr : 1 ≤ r) (he : |deriv w r / w r - 1 / r ^ 3| ≤ Cs / r ^ 5) :
    |w r * residK₁ w k (expP k c) (expP' k c) (expP'' k c) (expQ c) r| ≤
      k * (2 * (k : ℝ) ^ 2 + 27 + 8 * Cs) * (r ^ (-(7 / 2 : ℝ)) * exp (c * r)) := by
  have hr0 : 0 < r := by linarith
  have hw1 := hw.abs_lt_one hr0
  have hca := abs_le_three_halves hc
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hx0 : 0 < (√r)⁻¹ := by positivity
  have hx1 : (√r)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (Real.one_le_sqrt.2 hr)
  have he' : |deriv w r / w r - 1 / r ^ 3| ≤ Cs * (√r)⁻¹ ^ 10 := he.trans_eq (by
    rw [← sqrt_pow_even hr0.le 5, inv_pow]; ring)
  rw [residK₁_exp k c hr0, rpow_neg_seven_halves hr0]
  have hE : 0 < exp (c * r) := exp_pos _
  generalize deriv w r / w r - 1 / r ^ 3 = e at he' ⊢
  generalize exp (c * r) = E at hE ⊢
  generalize (√r)⁻¹ = x at hx0 hx1 he' ⊢
  have t1 := abs_mono_le hx0 hx1 hca (-4) (le_refl 7) 6 (by norm_num)
  have t2 := abs_mono_le hx0 hx1 (a := 1) (by norm_num) (25 / 4 - (k : ℝ) ^ 2) (by norm_num : 7 ≤ 9)
    (3 / 2 * (k : ℝ) ^ 2 + 10) (by have := abs_sq_sub_le k (25 / 4) (by norm_num); linarith)
  have t3 := abs_mono_le hx0 hx1 hca 2 (by norm_num : 7 ≤ 11) 3 (by norm_num)
  have t4 := abs_mono_le hx0 hx1 (a := 1) (by norm_num) 5 (by norm_num : 7 ≤ 13) 8 (by norm_num)
  simp only [mul_one] at t2 t4
  have hP := abs_sub_le_of (abs_add_le_of (abs_add_le_of t1 t2) t3) t4
  have hEP : |E * (-4 * c * x ^ 7 + (25 / 4 - (k : ℝ) ^ 2) * x ^ 9 + 2 * c * x ^ 11 - 5 * x ^ 13)| ≤
      E * (6 * x ^ 7 + (3 / 2 * (k : ℝ) ^ 2 + 10) * x ^ 7 + 3 * x ^ 7 + 8 * x ^ 7) := by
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
  have hin : |E * (-4 * c * x ^ 7 + (25 / 4 - (k : ℝ) ^ 2) * x ^ 9 + 2 * c * x ^ 11 - 5 * x ^ 13) +
      2 * e * (c * (x ^ 5 * E) - 5 / 2 * (x ^ 7 * E))| ≤ (2 * (k : ℝ) ^ 2 + 27 + 8 * Cs) *
        (x ^ 7 * E) := by
    refine (abs_add_le_of hEP hep).trans ?_
    have e1 : 2 * (Cs * x ^ 10) * (3 / 2 * (x ^ 5 * E) + 5 / 2 * (x ^ 5 * E)) =
      8 * (Cs * (x ^ 15 * E)) := by ring
    have e2 : E * (6 * x ^ 7 + (3 / 2 * (k : ℝ) ^ 2 + 10) * x ^ 7 + 3 * x ^ 7 + 8 * x ^ 7) =
      (3 / 2 * (k : ℝ) ^ 2 + 27) * (x ^ 7 * E) := by ring
    rw [e1, e2]
    have : 0 ≤ (k : ℝ) ^ 2 * (x ^ 7 * E) := by positivity
    nlinarith
  calc _ ≤ |(k : ℝ) * (E * (-4 * c * x ^ 7 + (25 / 4 - (k : ℝ) ^ 2) * x ^ 9 + 2 * c * x ^ 11 -
        5 * x ^ 13) + 2 * e * (c * (x ^ 5 * E) - 5 / 2 * (x ^ 7 * E)))| := by
        rw [abs_mul]; exact mul_le_of_le_one_left (abs_nonneg _) hw1.le
    _ ≤ k * ((2 * (k : ℝ) ^ 2 + 27 + 8 * Cs) * (x ^ 7 * E)) := by
        rw [abs_mul, Nat.abs_cast]; gcongr
    _ = _ := by ring

private theorem abs_residK₂_exp (hw : IsVortexProfile w) {k : ℕ} {c Cs r : ℝ} (hc : c ^ 2 = 2)
    (hCs : 0 ≤ Cs) (hr : 1 ≤ r) (he : |deriv w r / w r - 1 / r ^ 3| ≤ Cs / r ^ 5)
    (hδ : |delta w r| ≤ Cs / r ^ 4) :
    |w r * √r * residK₂ w k (expP k c) (expQ c) (expQ' c) (expQ'' c) r| ≤
      (5 * (k : ℝ) ^ 2 + 9 + 6 * Cs) * (r ^ (-2 : ℝ) * exp (c * r)) := by
  have hr0 : 0 < r := by linarith
  have hw1 := hw.abs_lt_one hr0
  have hca := abs_le_three_halves hc
  have hs0 : 0 < √r := Real.sqrt_pos.2 hr0
  have hx0 : 0 < (√r)⁻¹ := by positivity
  have hx1 : (√r)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (Real.one_le_sqrt.2 hr)
  have he' : |deriv w r / w r - 1 / r ^ 3| ≤ Cs * (√r)⁻¹ ^ 10 := he.trans_eq (by
    rw [← sqrt_pow_even hr0.le 5, inv_pow]; ring)
  have hδ' : |delta w r| ≤ Cs * (√r)⁻¹ ^ 8 := hδ.trans_eq (by
    rw [← sqrt_pow_even hr0.le 4, inv_pow]; ring)
  have hr2 : r ^ (-2 : ℝ) = (√r)⁻¹ ^ 4 := by
    rw [rpow_neg_two hr0, ← sqrt_pow_even hr0.le 2, inv_pow]
  rw [residK₂_exp k c hr0, hr2]
  simp only [expQ', expQ, fpow]
  rw [rpow_neg_three_halves' hr0, rpow_neg_one_half hr0]
  have hE : 0 < exp (c * r) := exp_pos _
  generalize deriv w r / w r - 1 / r ^ 3 = e at he' ⊢
  generalize delta w r = d at hδ' ⊢
  generalize exp (c * r) = E at hE ⊢
  generalize √r = t at hs0 hx0 hx1 he' hδ' ⊢
  set x := t⁻¹ with hx
  have t1 := abs_mono_le hx0 hx1 (a := 1) (by norm_num) (9 / 4 - (k : ℝ) ^ 2) (le_refl 5)
    (3 / 2 * (k : ℝ) ^ 2 + 4) (by have := abs_sq_sub_le k (9 / 4) (by norm_num); linarith)
  have t2 := abs_mono_le hx0 hx1 hca 2 (by norm_num : 5 ≤ 7) 3 (by norm_num)
  have t3 := abs_mono_le hx0 hx1 (a := 1) (by norm_num) (1 + 2 * (k : ℝ) ^ 2) (by norm_num : 5 ≤ 9)
    (3 * (k : ℝ) ^ 2 + 3 / 2) (by
      rw [abs_of_pos (by positivity)]; linarith)
  simp only [mul_one] at t1 t3
  have hP := abs_sub_le_of (abs_add_le_of t1 t2) t3
  have hEP : |E * ((9 / 4 - (k : ℝ) ^ 2) * x ^ 5 + 2 * c * x ^ 7 - (1 + 2 * (k : ℝ) ^ 2) * x ^ 9)| ≤
      E * ((3 / 2 * (k : ℝ) ^ 2 + 4) * x ^ 5 + 3 * x ^ 5 + (3 * (k : ℝ) ^ 2 + 3 / 2) * x ^ 5) := by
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
  have hres' : |E * ((9 / 4 - (k : ℝ) ^ 2) * x ^ 5 + 2 * c * x ^ 7 -
      (1 + 2 * (k : ℝ) ^ 2) * x ^ 9) +
      2 * e * (c * (x * E) - 1 / 2 * (x ^ 3 * E)) + 2 * d * (x * E)| ≤
      (5 * (k : ℝ) ^ 2 + 9 + 6 * Cs) * (x ^ 5 * E) := by
    refine hres.trans ?_
    have e1 : E * ((3 / 2 * (k : ℝ) ^ 2 + 4) * x ^ 5 + 3 * x ^ 5 +
        (3 * (k : ℝ) ^ 2 + 3 / 2) * x ^ 5) +
        2 * (Cs * x ^ 10) * (3 / 2 * (x * E) + 1 / 2 * (x * E)) +
        2 * (Cs * x ^ 8) * (x * E) = (9 / 2 * (k : ℝ) ^ 2 + 17 / 2) * (x ^ 5 * E) +
        4 * (Cs * (x ^ 11 * E)) + 2 * (Cs * (x ^ 9 * E)) := by ring
    rw [e1]
    have : 0 ≤ (k : ℝ) ^ 2 * (x ^ 5 * E) := by positivity
    have : 0 ≤ x ^ 5 * E := by positivity
    nlinarith
  calc _ ≤ t * |E * ((9 / 4 - (k : ℝ) ^ 2) * x ^ 5 + 2 * c * x ^ 7 -
        (1 + 2 * (k : ℝ) ^ 2) * x ^ 9) +
        2 * e * (c * (x * E) - 1 / 2 * (x ^ 3 * E)) + 2 * d * (x * E)| := by
        rw [abs_mul, abs_mul, abs_of_pos hs0]
        exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_left hs0.le hw1.le) (abs_nonneg _)
    _ ≤ t * ((5 * (k : ℝ) ^ 2 + 9 + 6 * Cs) * (x ^ 5 * E)) := by gcongr
    _ = (5 * (k : ℝ) ^ 2 + 9 + 6 * Cs) * (x ^ 4 * E) := by rw [hx]; field_simp

/-! ### The column -/

/-- **The exponential columns** (Lemma 4.6, last two columns): for `c = ±√2`, a solution
`(k r^{−5/2} e^{c r} + O(r^{−7/2} e^{c r}), r^{−1/2} e^{c r} + O(r^{−3/2} e^{c r}))` of (4.9) on
`(R, ∞)`, with derivative bounds, given Green operators with the weights of
`eulerKGreen_exp_grow` and `expGreen_grow` (`c = √2`) or of the decaying versions (`c = −√2`). -/
private theorem exists_column_expK (hw : IsVortexProfile w) {k : ℕ} (hk : 1 ≤ k) {R Cs c : ℝ}
    (hc : c ^ 2 = 2) (hCs : 0 ≤ Cs)
    (hsharp : ∀ s, 1 ≤ s →
      |delta w s| ≤ Cs / s ^ 4 ∧ |deriv w s / w s - 1 / s ^ 3| ≤ Cs / s ^ 5)
    (hR : 20 * ((k : ℝ) ^ 2 + Cs + 1) ≤ R) {T₁ T₁' T₂ T₂' : (ℝ → ℝ) → ℝ → ℝ}
    (hT₁ : EulerKGreen k R T₁ T₁' (fun s ↦ s ^ (-(7 / 2 : ℝ)) * exp (c * s))
      (fun r ↦ 2 * (r ^ (-(7 / 2 : ℝ)) * exp (c * r)))
      (fun r ↦ 4 * (r ^ (-(7 / 2 : ℝ)) * exp (c * r))))
    (hT₂ : ExpGreen R T₂ T₂' (fun s ↦ s ^ (-2 : ℝ) * exp (c * s))
      (fun r ↦ r ^ (-1 : ℝ) * exp (c * r)) (fun r ↦ 2 * (r ^ (-1 : ℝ) * exp (c * r)))) :
    ∃ C : ℝ, ∃ u u' : ℝ → ℝ², IsModeSolution w k 1 (Ioi R) 0 u u' ∧ ∀ r, R < r →
      |u r 0 - k * (r ^ (-(5 / 2 : ℝ)) * exp (c * r))| ≤
        C * (r ^ (-(7 / 2 : ℝ)) * exp (c * r)) ∧
      |u r 1 - r ^ (-(1 / 2 : ℝ)) * exp (c * r)| ≤ C * (r ^ (-(3 / 2 : ℝ)) * exp (c * r)) ∧
      |u' r 0 - c * k * (r ^ (-(5 / 2 : ℝ)) * exp (c * r))| ≤
        C * (r ^ (-(7 / 2 : ℝ)) * exp (c * r)) ∧
      |u' r 1 - c * (r ^ (-(1 / 2 : ℝ)) * exp (c * r))| ≤
        C * (r ^ (-(3 / 2 : ℝ)) * exp (c * r)) := by
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hk0 : (0 : ℝ) < k := by linarith
  have hksq := sq_nonneg (k : ℝ)
  set A : ℝ := (k : ℝ) ^ 2 + Cs + 1 with hA
  have hkA : (k : ℝ) ≤ A := by nlinarith
  have hA1 : 1 ≤ A := by nlinarith
  have hR20 : 20 ≤ R := by linarith
  have hR0 : 0 < R := by linarith
  set lam : ℝ := 1 / (8 * k) with hlam
  have hlam0 : 0 < lam := by positivity
  have hlamk : 2 * k * lam = 1 / 4 := by rw [hlam]; field_simp; ring
  have hlam8 : lam ≤ 1 / 8 := by
    rw [hlam, div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  set G : ℝ := 8 * k * (k * (2 * (k : ℝ) ^ 2 + 27 + 8 * Cs) + (5 * (k : ℝ) ^ 2 + 9 + 6 * Cs))
    with hG
  have hG0 : 0 ≤ G := by positivity
  have hpos : ∀ s, R < s → 0 < s := fun s hs ↦ hR0.trans hs
  have hAs : ∀ s, R < s → A * s⁻¹ ≤ 1 / 20 := by
    intro s hs
    have hs0 := hpos s hs
    rw [← div_eq_mul_inv, div_le_iff₀ hs0]; linarith
  have hy20 : ∀ s, R < s → s⁻¹ ≤ 1 / 20 := by
    intro s hs
    have := hAs s hs
    have : 0 < s⁻¹ := inv_pos.2 (hpos s hs)
    nlinarith
  have hQ₁ : ∀ s, R < s → |delta w s| * (2 * (s ^ (-(7 / 2 : ℝ)) * exp (c * s))) +
      2 * k * s ^ (-(5 / 2 : ℝ)) * (lam * (s ^ (-1 : ℝ) * exp (c * s))) ≤
        1 / 2 * (s ^ (-(7 / 2 : ℝ)) * exp (c * s)) := by
    intro s hs
    have hs0 := hpos s hs
    have hδ := (hsharp s (by linarith)).1
    have hs1 : 1 ≤ s := by linarith
    have hδ8 : |delta w s| ≤ 1 / 8 := by
      refine hδ.trans ?_
      have hs4 : s ≤ s ^ 4 := by
        calc s = s ^ 1 := (pow_one s).symm
          _ ≤ s ^ 4 := pow_le_pow_right₀ hs1 (by norm_num)
      have hCs' : 20 * Cs ≤ s := by linarith
      rw [div_le_iff₀ (by positivity)]
      linarith
    rw [show 2 * k * s ^ (-(5 / 2 : ℝ)) * (lam * (s ^ (-1 : ℝ) * exp (c * s))) =
      (2 * k * lam) * (s ^ (-(5 / 2 : ℝ)) * s ^ (-1 : ℝ) * exp (c * s)) by ring,
      rpow_mul_rpow_of_add hs0 (show (-(5 / 2 : ℝ)) + -1 = -(7 / 2) by norm_num), hlamk]
    have hz : 0 < s ^ (-(7 / 2 : ℝ)) * exp (c * s) := by positivity
    generalize s ^ (-(7 / 2 : ℝ)) * exp (c * s) = z at hz ⊢
    nlinarith [mul_le_mul_of_nonneg_right hδ8 (by positivity : (0 : ℝ) ≤ 2 * z)]
  have hQ₂ : ∀ s, R < s → 2 * k * s ^ (-(3 / 2 : ℝ)) * (2 * (s ^ (-(7 / 2 : ℝ)) * exp (c * s))) +
      |((k : ℝ) ^ 2 - 9 / 4) / s ^ 2 - 3 * delta w s| * (lam * (s ^ (-1 : ℝ) * exp (c * s))) ≤
        1 / 2 * (lam * (s ^ (-2 : ℝ) * exp (c * s))) := by
    intro s hs
    have hs0 := hpos s hs
    have hcp := abs_coupling_le_K (κ := (k : ℝ)) (by linarith : 1 ≤ s) hCs
      (hsharp s (by linarith)).1
    have hyA := hAs s hs
    have hy20' := hy20 s hs
    rw [show 2 * k * s ^ (-(3 / 2 : ℝ)) * (2 * (s ^ (-(7 / 2 : ℝ)) * exp (c * s))) =
      4 * k * (s ^ (-(3 / 2 : ℝ)) * s ^ (-(7 / 2 : ℝ))) * exp (c * s) by ring,
      rpow_mul_rpow_of_add hs0 (show (-(3 / 2 : ℝ)) + -(7 / 2) = -((5 : ℕ) : ℝ) by norm_num),
      rpow_neg_natCast' hs0, rpow_neg_one' s, rpow_neg_two hs0]
    replace hcp := hcp.trans_eq (div_eq_mul_inv _ (s ^ 2))
    rw [show (s ^ 5)⁻¹ = s⁻¹ ^ 5 by rw [inv_pow], show (s ^ 2)⁻¹ = s⁻¹ ^ 2 by rw [inv_pow]]
      at *
    have hy : 0 < s⁻¹ := inv_pos.2 hs0
    have hE : 0 < exp (c * s) := exp_pos _
    generalize s⁻¹ = y at hy hcp hyA hy20' ⊢
    generalize exp (c * s) = E at hE ⊢
    have hκ0 := abs_nonneg (((k : ℝ) ^ 2 - 9 / 4) / s ^ 2 - 3 * delta w s)
    generalize |((k : ℝ) ^ 2 - 9 / 4) / s ^ 2 - 3 * delta w s| = κ at hcp hκ0 ⊢
    -- `κ ≤ 3 A y² ≤ (3/20) y`
    have hκ : κ ≤ 3 / 20 * y := by
      have h1 : (k : ℝ) ^ 2 + 3 + 3 * Cs ≤ 3 * A := by rw [hA]; linarith
      calc κ ≤ ((k : ℝ) ^ 2 + 3 + 3 * Cs) * y ^ 2 := hcp
        _ ≤ 3 * A * y ^ 2 := by gcongr
        _ = 3 * (A * y) * y := by ring
        _ ≤ 3 * (1 / 20) * y := by gcongr
        _ = 3 / 20 * y := by ring
    -- `4 k y⁵ ≤ λ y² / 4`, i.e. `128 k² y³ ≤ 1`
    have hky : (k : ℝ) * y ≤ 1 / 20 :=
      (mul_le_mul_of_nonneg_right hkA hy.le).trans hyA
    have hpoly : 4 * k * y ^ 5 ≤ 1 / 4 * (lam * y ^ 2) := by
      have e : 1 / 4 * (lam * y ^ 2) = y ^ 2 / (32 * k) := by rw [hlam]; field_simp; ring
      rw [e, le_div_iff₀ (by positivity)]
      have h1 : ((k : ℝ) * y) ^ 2 ≤ (1 / 20) ^ 2 :=
        pow_le_pow_left₀ (by positivity) hky 2
      have h2 : y ^ 3 * (128 * ((k : ℝ) * y) ^ 2) ≤ y ^ 3 * 1 := by
        gcongr; linarith
      have h3 : y ^ 3 ≤ y ^ 2 := pow_le_pow_of_le_one hy.le (by linarith) (by norm_num)
      calc 4 * k * y ^ 5 * (32 * k) = y ^ 3 * (128 * ((k : ℝ) * y) ^ 2) := by ring
        _ ≤ y ^ 3 * 1 := h2
        _ ≤ y ^ 2 := by linarith
    have hκy : κ * (lam * (y * E)) ≤ 3 / 20 * (lam * (y ^ 2 * E)) := by
      calc κ * (lam * (y * E)) ≤ 3 / 20 * y * (lam * (y * E)) := by gcongr
        _ = 3 / 20 * (lam * (y ^ 2 * E)) := by ring
    have hpE : 4 * k * y ^ 5 * E ≤ 1 / 4 * (lam * y ^ 2) * E :=
      mul_le_mul_of_nonneg_right hpoly hE.le
    have : 0 ≤ lam * (y ^ 2 * E) := by positivity
    linarith
  have hp : ∀ r ∈ Ioi R, HasDerivAt (expP k c) (expP' k c r) r ∧
      HasDerivAt (expP' k c) (expP'' k c r) r :=
    fun r hr ↦ ⟨hasDerivAt_expP k c (hpos r hr), hasDerivAt_expP' k hc (hpos r hr)⟩
  have hq : ∀ r ∈ Ioi R, HasDerivAt (expQ c) (expQ' c r) r ∧ HasDerivAt (expQ' c) (expQ'' c r) r :=
    fun r hr ↦ ⟨hasDerivAt_expQ c (hpos r hr), hasDerivAt_expQ' hc (hpos r hr)⟩
  have hec := continuousOn_residK hw k hR0
    (fun r hr ↦ (hp r hr).1.continuousAt.continuousWithinAt)
    (fun r hr ↦ (hp r hr).2.continuousAt.continuousWithinAt) (continuousOn_expP'' k c hR0.le)
    (fun r hr ↦ (hq r hr).1.continuousAt.continuousWithinAt)
    (fun r hr ↦ (hq r hr).2.continuousAt.continuousWithinAt) (continuousOn_expQ'' c hR0.le)
  have he₁ : ∀ s, R < s → |w s * residK₁ w k (expP k c) (expP' k c) (expP'' k c) (expQ c) s| ≤
      G * (s ^ (-(7 / 2 : ℝ)) * exp (c * s)) := by
    intro s hs
    refine (abs_residK₁_exp hw hc hCs (by linarith) (hsharp s (by linarith)).2).trans ?_
    have : 0 ≤ s ^ (-(7 / 2 : ℝ)) * exp (c * s) := by have := hpos s hs; positivity
    refine mul_le_mul_of_nonneg_right ?_ this
    rw [hG]
    have h1 : 0 ≤ (k : ℝ) * (2 * (k : ℝ) ^ 2 + 27 + 8 * Cs) := by positivity
    have h2 : 0 ≤ 5 * (k : ℝ) ^ 2 + 9 + 6 * Cs := by positivity
    have := mul_le_mul_of_nonneg_right (show (1 : ℝ) ≤ 8 * k by linarith) (add_nonneg h1 h2)
    linarith
  have he₂ : ∀ s, R < s → |w s * √s * residK₂ w k (expP k c) (expQ c) (expQ' c) (expQ'' c) s| ≤
      G * (lam * (s ^ (-2 : ℝ) * exp (c * s))) := by
    intro s hs
    have hs1 := hsharp s (by linarith)
    refine (abs_residK₂_exp hw hc hCs (by linarith) hs1.2 hs1.1).trans ?_
    have : 0 ≤ s ^ (-2 : ℝ) * exp (c * s) := by have := hpos s hs; positivity
    rw [show G * (lam * (s ^ (-2 : ℝ) * exp (c * s))) = (G * lam) * (s ^ (-2 : ℝ) * exp (c * s)) by
      ring]
    refine mul_le_mul_of_nonneg_right ?_ this
    have e : G * lam = k * (2 * (k : ℝ) ^ 2 + 27 + 8 * Cs) + (5 * (k : ℝ) ^ 2 + 9 + 6 * Cs) := by
      rw [hG, hlam]; field_simp
    rw [e]
    have : 0 ≤ (k : ℝ) * (2 * (k : ℝ) ^ 2 + 27 + 8 * Cs) := by positivity
    linarith
  obtain ⟨u, u', hu, hb⟩ := exists_columnK hw (by linarith) hT₁ (hT₂.scale hlam0)
    (fun r hr ↦ by have := hpos r hr; positivity) (fun r hr ↦ by have := hpos r hr; positivity)
    (continuousOn_const.mul (continuousOn_fpow c _ hR0.le))
    (continuousOn_const.mul (continuousOn_fpow c _ hR0.le))
    (by norm_num : (0 : ℝ) ≤ 1 / 2) le_rfl hQ₁ hQ₂ (isModeSolution_ansatzK hp hq) hec hG0
    (by simpa using he₁) (by simpa using he₂)
  refine ⟨10 * (G / w 1) + 3 * k, u, u', hu, fun r hr ↦ ?_⟩
  obtain ⟨b1, b2, b3, b4⟩ := hb r hr
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at b1 b2 b3 b4
  have hr0 := hpos r hr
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
  have c1 : |u r 0 - expP k c r| ≤ K * (4 * (r ^ (-(7 / 2 : ℝ)) * exp (c * r))) := by
    refine b1.trans ?_
    calc 2 * G * (2 * (r ^ (-(7 / 2 : ℝ)) * exp (c * r))) / w r =
          G / w r * (4 * (r ^ (-(7 / 2 : ℝ)) * exp (c * r))) := by ring
      _ ≤ _ := by gcongr
  have c2 : |u' r 0 - expP' k c r| ≤ K * (9 * (r ^ (-(7 / 2 : ℝ)) * exp (c * r))) := by
    refine b2.trans ?_
    calc 2 * G * (4 * (r ^ (-(7 / 2 : ℝ)) * exp (c * r)) +
          2 * (r ^ (-(7 / 2 : ℝ)) * exp (c * r)) / r) / w r =
          G / w r * ((8 + 4 * r⁻¹) * (r ^ (-(7 / 2 : ℝ)) * exp (c * r))) := by ring
      _ ≤ K * ((8 + 4 * r⁻¹) * (r ^ (-(7 / 2 : ℝ)) * exp (c * r))) := by gcongr
      _ ≤ _ := by gcongr; linarith
  have c3 : |u r 1 - expQ c r| ≤ K * (1 / 4 * (r ^ (-(3 / 2 : ℝ)) * exp (c * r))) := by
    refine b3.trans ?_
    calc 2 * G * (lam * (r ^ (-1 : ℝ) * exp (c * r))) / (w r * √r) =
          G / w r * (2 * lam * (r ^ (-1 : ℝ) * exp (c * r) / √r)) := by field_simp
      _ = G / w r * (2 * lam * (r ^ (-(3 / 2 : ℝ)) * exp (c * r))) := by rw [hr1]
      _ ≤ K * (2 * lam * (r ^ (-(3 / 2 : ℝ)) * exp (c * r))) := by gcongr
      _ ≤ _ := by gcongr; linarith
  have c4 : |u' r 1 - expQ' c r| ≤ K * (1 * (r ^ (-(3 / 2 : ℝ)) * exp (c * r))) := by
    refine b4.trans ?_
    calc 2 * G * (lam * (2 * (r ^ (-1 : ℝ) * exp (c * r))) +
          2 * (lam * (r ^ (-1 : ℝ) * exp (c * r))) / r) / (w r * √r) =
          G / w r * ((4 * lam + 4 * lam * r⁻¹) * (r ^ (-1 : ℝ) * exp (c * r) / √r)) := by
          field_simp; ring
      _ = G / w r * ((4 * lam + 4 * lam * r⁻¹) * (r ^ (-(3 / 2 : ℝ)) * exp (c * r))) := by
          rw [hr1]
      _ ≤ K * ((4 * lam + 4 * lam * r⁻¹) * (r ^ (-(3 / 2 : ℝ)) * exp (c * r))) := by gcongr
      _ ≤ _ := by
          gcongr
          have : lam * r⁻¹ ≤ 1 / 8 * (1 / 8) := by gcongr
          linarith
  have eP : expP k c r = k * (r ^ (-(5 / 2 : ℝ)) * exp (c * r)) := by simp only [expP, fpow]
  have eQ : expQ c r = r ^ (-(1 / 2 : ℝ)) * exp (c * r) := by simp only [expQ, fpow]
  have eP' : expP' k c r - c * k * (r ^ (-(5 / 2 : ℝ)) * exp (c * r)) =
      -(5 / 2 * k * (r ^ (-(7 / 2 : ℝ)) * exp (c * r))) := by simp only [expP', fpow]; ring
  have eQ' : expQ' c r - c * (r ^ (-(1 / 2 : ℝ)) * exp (c * r)) =
      -(1 / 2 * (r ^ (-(3 / 2 : ℝ)) * exp (c * r))) := by simp only [expQ', fpow]; ring
  have m1 := mul_nonneg hK0 hz.le
  have m2 := mul_nonneg hK0 hz'.le
  have m3 : 0 ≤ (k : ℝ) * (r ^ (-(7 / 2 : ℝ)) * exp (c * r)) := by positivity
  have m4 : 0 ≤ (k : ℝ) * (r ^ (-(3 / 2 : ℝ)) * exp (c * r)) := by positivity
  have m5 : (r ^ (-(3 / 2 : ℝ)) * exp (c * r)) ≤ k * (r ^ (-(3 / 2 : ℝ)) * exp (c * r)) :=
    le_mul_of_one_le_left hz'.le hk1
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [eP] at c1; refine c1.trans ?_; linarith
  · rw [eQ] at c3; refine c3.trans ?_; linarith
  · calc _ = |(u' r 0 - expP' k c r) +
          (expP' k c r - c * k * (r ^ (-(5 / 2 : ℝ)) * exp (c * r)))| := by
          rw [sub_add_sub_cancel]
      _ ≤ K * (9 * (r ^ (-(7 / 2 : ℝ)) * exp (c * r))) +
          5 / 2 * k * (r ^ (-(7 / 2 : ℝ)) * exp (c * r)) :=
          abs_add_le_of c2 (by rw [eP', abs_neg, abs_of_nonneg (by positivity)])
      _ = (9 * K + 5 / 2 * k) * (r ^ (-(7 / 2 : ℝ)) * exp (c * r)) := by ring
      _ ≤ (10 * K + 3 * k) * (r ^ (-(7 / 2 : ℝ)) * exp (c * r)) :=
          mul_le_mul_of_nonneg_right (by linarith only [hK0, hk0]) hz.le
  · calc _ = |(u' r 1 - expQ' c r) + (expQ' c r - c * (r ^ (-(1 / 2 : ℝ)) * exp (c * r)))| := by
          rw [sub_add_sub_cancel]
      _ ≤ K * (1 * (r ^ (-(3 / 2 : ℝ)) * exp (c * r))) +
          1 / 2 * (r ^ (-(3 / 2 : ℝ)) * exp (c * r)) :=
          abs_add_le_of c4 (by rw [eQ', abs_neg, abs_of_pos (by positivity)])
      _ = (K + 1 / 2) * (r ^ (-(3 / 2 : ℝ)) * exp (c * r)) := by ring
      _ ≤ (10 * K + 3 * k) * (r ^ (-(3 / 2 : ℝ)) * exp (c * r)) :=
          mul_le_mul_of_nonneg_right (by linarith only [hK0, hk1]) hz'.le

/-- The growing exponential column (`c = √2`). -/
theorem exists_column_growK (hw : IsVortexProfile w) {k : ℕ} (hk : 1 ≤ k) {R Cs : ℝ}
    (hCs : 0 ≤ Cs)
    (hsharp : ∀ s, 1 ≤ s →
      |delta w s| ≤ Cs / s ^ 4 ∧ |deriv w s / w s - 1 / s ^ 3| ≤ Cs / s ^ 5)
    (hR : 20 * ((k : ℝ) ^ 2 + Cs + 1) ≤ R) :
    ∃ C : ℝ, ∃ u u' : ℝ → ℝ², IsModeSolution w k 1 (Ioi R) 0 u u' ∧ ∀ r, R < r →
      |u r 0 - k * (r ^ (-(5 / 2 : ℝ)) * exp (√2 * r))| ≤
        C * (r ^ (-(7 / 2 : ℝ)) * exp (√2 * r)) ∧
      |u r 1 - r ^ (-(1 / 2 : ℝ)) * exp (√2 * r)| ≤ C * (r ^ (-(3 / 2 : ℝ)) * exp (√2 * r)) ∧
      |u' r 0 - √2 * k * (r ^ (-(5 / 2 : ℝ)) * exp (√2 * r))| ≤
        C * (r ^ (-(7 / 2 : ℝ)) * exp (√2 * r)) ∧
      |u' r 1 - √2 * (r ^ (-(1 / 2 : ℝ)) * exp (√2 * r))| ≤
        C * (r ^ (-(3 / 2 : ℝ)) * exp (√2 * r)) := by
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have h7 : 2 * (k : ℝ) + 7 ≤ R := by nlinarith
  exact exists_column_expK hw hk (by simp) hCs hsharp hR (eulerKGreen_exp_grow k h7)
    (expGreen_grow (by nlinarith))

/-- The decaying exponential column (`c = −√2`). -/
theorem exists_column_decayK (hw : IsVortexProfile w) {k : ℕ} (hk : 1 ≤ k) {R Cs : ℝ}
    (hCs : 0 ≤ Cs)
    (hsharp : ∀ s, 1 ≤ s →
      |delta w s| ≤ Cs / s ^ 4 ∧ |deriv w s / w s - 1 / s ^ 3| ≤ Cs / s ^ 5)
    (hR : 20 * ((k : ℝ) ^ 2 + Cs + 1) ≤ R) :
    ∃ C : ℝ, ∃ u u' : ℝ → ℝ², IsModeSolution w k 1 (Ioi R) 0 u u' ∧ ∀ r, R < r →
      |u r 0 - k * (r ^ (-(5 / 2 : ℝ)) * exp (-(√2 * r)))| ≤
        C * (r ^ (-(7 / 2 : ℝ)) * exp (-(√2 * r))) ∧
      |u r 1 - r ^ (-(1 / 2 : ℝ)) * exp (-(√2 * r))| ≤
        C * (r ^ (-(3 / 2 : ℝ)) * exp (-(√2 * r))) ∧
      |u' r 0 + √2 * k * (r ^ (-(5 / 2 : ℝ)) * exp (-(√2 * r)))| ≤
        C * (r ^ (-(7 / 2 : ℝ)) * exp (-(√2 * r))) ∧
      |u' r 1 + √2 * (r ^ (-(1 / 2 : ℝ)) * exp (-(√2 * r)))| ≤
        C * (r ^ (-(3 / 2 : ℝ)) * exp (-(√2 * r))) := by
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have h7 : 2 * (k : ℝ) + 7 ≤ R := by nlinarith
  have hR1 : 1 ≤ R := by nlinarith
  have hR0 : 0 < R := by linarith
  have h1 : EulerKGreen k R (eulerKOp k true true R) (eulerKOp' k true true R)
      (fun s ↦ s ^ (-(7 / 2 : ℝ)) * exp (-√2 * s))
      (fun r ↦ 2 * (r ^ (-(7 / 2 : ℝ)) * exp (-√2 * r)))
      (fun r ↦ 4 * (r ^ (-(7 / 2 : ℝ)) * exp (-√2 * r))) := by
    simp only [neg_mul]
    exact eulerKGreen_exp_decay k h7
  have h2 : ExpGreen R (expTail R) (expTail' R) (fun s ↦ s ^ (-2 : ℝ) * exp (-√2 * s))
      (fun r ↦ r ^ (-1 : ℝ) * exp (-√2 * r)) (fun r ↦ 2 * (r ^ (-1 : ℝ) * exp (-√2 * r))) := by
    simp only [neg_mul]
    refine (expGreen_decay hR1).mono (fun r hr ↦ ?_) (fun r hr ↦ le_rfl)
    have : 0 ≤ r ^ (-1 : ℝ) * exp (-(√2 * r)) := by
      have : 0 < r := hR0.trans hr
      positivity
    linarith
  obtain ⟨C, u, u', hu, hb⟩ := exists_column_expK hw hk (c := -√2) (by simp) hCs hsharp hR h1 h2
  refine ⟨C, u, u', hu, fun r hr ↦ ?_⟩
  have := hb r hr
  simp only [neg_mul, sub_neg_eq_add] at this
  exact this

end GLSolvability.HigherModeInfinity
