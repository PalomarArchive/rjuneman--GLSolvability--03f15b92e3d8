/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GLSolvability.Infra.HigherModes.InfinityColumn
public import GLSolvability.Infra.ModeOne.InfinityAlgebraic

/-!
# The algebraic columns of mode `k ≥ 2` at infinity

Node H2 of `BLUEPRINT.md` (Lemma 4.6 of the paper). For `m = ±k` the explicit pair
`p = r^m + a r^{m−2}`, `q = −k r^{m−2} + b r^{m−4}` with `a = (m + k²)/(2(m − 1))`,
`b = k(2m − 3 − a)` has residuals `O(r^{m−6})` in both equations of (4.9) (no resonance:
`m ≠ 1`), and `exists_columnK` corrects it with errors `O(r^{m−3})`, `O(r^{m−5})` (derivatives
included). The second-order terms `a`, `b` are needed for the derivative of the second component:
the `∂² − 2` inverse gains no power on differentiation.

## Main results

* `exists_column_algK`
-/

@[expose] public section

open Set Filter Topology Real MeasureTheory

namespace GLSolvability.HigherModeInfinity

open GLSolvability.ModeOneInfinity

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

variable {w : ℝ → ℝ}

/-! ### Powers -/

private theorem hasDerivAt_rpow' {a b r : ℝ} (hab : a - 1 = b) (hr : 0 < r) :
    HasDerivAt (fun x ↦ x ^ a) (a * r ^ b) r := by
  rw [← hab]; exact Real.hasDerivAt_rpow_const (Or.inl hr.ne')

private theorem rpow_sub_nat {r : ℝ} (hr : 0 < r) (m : ℝ) (j : ℕ) :
    r ^ (m - j) = r ^ m * r⁻¹ ^ j := by
  rw [Real.rpow_sub hr, Real.rpow_natCast, div_eq_mul_inv, inv_pow]

private theorem rpow_sub_one' {r : ℝ} (hr : 0 < r) (m : ℝ) : r ^ (m - 1) = r ^ m * r⁻¹ ^ 1 := by
  exact_mod_cast rpow_sub_nat hr m 1
private theorem rpow_sub_two' {r : ℝ} (hr : 0 < r) (m : ℝ) : r ^ (m - 2) = r ^ m * r⁻¹ ^ 2 := by
  exact_mod_cast rpow_sub_nat hr m 2
private theorem rpow_sub_three' {r : ℝ} (hr : 0 < r) (m : ℝ) : r ^ (m - 3) = r ^ m * r⁻¹ ^ 3 := by
  exact_mod_cast rpow_sub_nat hr m 3
private theorem rpow_sub_four' {r : ℝ} (hr : 0 < r) (m : ℝ) : r ^ (m - 4) = r ^ m * r⁻¹ ^ 4 := by
  exact_mod_cast rpow_sub_nat hr m 4
private theorem rpow_sub_five' {r : ℝ} (hr : 0 < r) (m : ℝ) : r ^ (m - 5) = r ^ m * r⁻¹ ^ 5 := by
  exact_mod_cast rpow_sub_nat hr m 5
private theorem rpow_sub_six' {r : ℝ} (hr : 0 < r) (m : ℝ) : r ^ (m - 6) = r ^ m * r⁻¹ ^ 6 := by
  exact_mod_cast rpow_sub_nat hr m 6

private theorem rpow_sub_nine_halves {r : ℝ} (hr : 0 < r) (m : ℝ) :
    r ^ (m - 9 / 2) = r ^ m * r⁻¹ ^ 4 * (√r)⁻¹ := by
  rw [show m - 9 / 2 = (m - 4) - 1 / 2 by ring, Real.rpow_sub hr, rpow_sub_four' hr,
    ← Real.sqrt_eq_rpow, div_eq_mul_inv]

/-! ### The ansatz -/

/-- `a = (m + k²)/(2(m − 1))`. -/
private noncomputable def algA (k : ℕ) (m : ℝ) : ℝ := (m + (k : ℝ) ^ 2) / (2 * (m - 1))
/-- `b = k(2m − 3 − a)`. -/
private noncomputable def algB (k : ℕ) (m : ℝ) : ℝ := k * (2 * m - 3 - algA k m)

/-- `p = r^m + a r^{m−2}`. -/
private noncomputable def algP (k : ℕ) (m r : ℝ) : ℝ := r ^ m + algA k m * r ^ (m - 2)
/-- `p'`. -/
private noncomputable def algP' (k : ℕ) (m r : ℝ) : ℝ :=
  m * r ^ (m - 1) + algA k m * (m - 2) * r ^ (m - 3)
/-- `p''`. -/
private noncomputable def algP'' (k : ℕ) (m r : ℝ) : ℝ :=
  m * (m - 1) * r ^ (m - 2) + algA k m * (m - 2) * (m - 3) * r ^ (m - 4)
/-- `q = −k r^{m−2} + b r^{m−4}`. -/
private noncomputable def algQ (k : ℕ) (m r : ℝ) : ℝ := -k * r ^ (m - 2) + algB k m * r ^ (m - 4)
/-- `q'`. -/
private noncomputable def algQ' (k : ℕ) (m r : ℝ) : ℝ :=
  -k * (m - 2) * r ^ (m - 3) + algB k m * (m - 4) * r ^ (m - 5)
/-- `q''`. -/
private noncomputable def algQ'' (k : ℕ) (m r : ℝ) : ℝ :=
  -k * (m - 2) * (m - 3) * r ^ (m - 4) + algB k m * (m - 4) * (m - 5) * r ^ (m - 6)

private theorem hasDerivAt_algP (k : ℕ) (m : ℝ) {r : ℝ} (hr : 0 < r) :
    HasDerivAt (algP k m) (algP' k m r) r :=
  ((hasDerivAt_rpow' (a := m) (b := m - 1) (by ring) hr).add
    ((hasDerivAt_rpow' (a := m - 2) (b := m - 3) (by ring) hr).const_mul (algA k m))).congr_deriv
    (by simp only [algP']; ring)

private theorem hasDerivAt_algP' (k : ℕ) (m : ℝ) {r : ℝ} (hr : 0 < r) :
    HasDerivAt (algP' k m) (algP'' k m r) r :=
  (((hasDerivAt_rpow' (a := m - 1) (b := m - 2) (by ring) hr).const_mul m).add
    ((hasDerivAt_rpow' (a := m - 3) (b := m - 4) (by ring) hr).const_mul
      (algA k m * (m - 2)))).congr_deriv (by simp only [algP'']; ring)

private theorem hasDerivAt_algQ (k : ℕ) (m : ℝ) {r : ℝ} (hr : 0 < r) :
    HasDerivAt (algQ k m) (algQ' k m r) r :=
  (((hasDerivAt_rpow' (a := m - 2) (b := m - 3) (by ring) hr).const_mul (-(k : ℝ))).add
    ((hasDerivAt_rpow' (a := m - 4) (b := m - 5) (by ring) hr).const_mul
      (algB k m))).congr_deriv (by simp only [algQ']; ring)

private theorem hasDerivAt_algQ' (k : ℕ) (m : ℝ) {r : ℝ} (hr : 0 < r) :
    HasDerivAt (algQ' k m) (algQ'' k m r) r :=
  (((hasDerivAt_rpow' (a := m - 3) (b := m - 4) (by ring) hr).const_mul
      (-(k : ℝ) * (m - 2))).add
    ((hasDerivAt_rpow' (a := m - 5) (b := m - 6) (by ring) hr).const_mul
      (algB k m * (m - 4)))).congr_deriv (by simp only [algQ'']; ring)

private theorem continuousOn_algP'' (k : ℕ) (m : ℝ) {R : ℝ} (hR : 0 ≤ R) :
    ContinuousOn (algP'' k m) (Ioi R) :=
  (continuousOn_const.mul ((continuousOn_rpow_const' _).mono (Ioi_subset_Ioi hR))).add
    (continuousOn_const.mul ((continuousOn_rpow_const' _).mono (Ioi_subset_Ioi hR)))

private theorem continuousOn_algQ'' (k : ℕ) (m : ℝ) {R : ℝ} (hR : 0 ≤ R) :
    ContinuousOn (algQ'' k m) (Ioi R) :=
  (continuousOn_const.mul ((continuousOn_rpow_const' _).mono (Ioi_subset_Ioi hR))).add
    (continuousOn_const.mul ((continuousOn_rpow_const' _).mono (Ioi_subset_Ioi hR)))

/-! ### Residuals -/

/-- The `r^{m−4}` coefficient of the first residual (zero by the choice of `a`). -/
private noncomputable def algC₄ (k : ℕ) (m : ℝ) : ℝ :=
  algA k m * ((m - 2) ^ 2 - (k : ℝ) ^ 2) + 2 * (k : ℝ) ^ 2 + 2 * m
/-- The `r^{m−6}` coefficient of the first residual. -/
private noncomputable def algC₆ (k : ℕ) (m : ℝ) : ℝ := 2 * algA k m * (m - 2) - 2 * k * algB k m
/-- The `r^{m−4}` coefficient of the second residual (zero by the choice of `b`). -/
private noncomputable def algD₄ (k : ℕ) (m : ℝ) : ℝ :=
  -k * ((m - 2) ^ 2 - (k : ℝ) ^ 2) - 2 * k * algA k m - 2 * algB k m - 2 * k
/-- The `r^{m−6}` coefficient of the second residual. -/
private noncomputable def algD₆ (k : ℕ) (m : ℝ) : ℝ :=
  algB k m * ((m - 4) ^ 2 - (k : ℝ) ^ 2) - 2 * k * (m - 2) + 2 * algB k m

private theorem algC₄_eq_zero {k : ℕ} {m : ℝ} (hm : m ^ 2 = (k : ℝ) ^ 2) (hm1 : m ≠ 1) :
    algC₄ k m = 0 := by
  have : m - 1 ≠ 0 := sub_ne_zero.2 hm1
  simp only [algC₄, algA]
  field_simp
  linear_combination (m + (k : ℝ) ^ 2) * hm

private theorem algD₄_eq_zero {k : ℕ} {m : ℝ} (hm : m ^ 2 = (k : ℝ) ^ 2) : algD₄ k m = 0 := by
  simp only [algD₄, algB]
  linear_combination (-(k : ℝ)) * hm

/-- The first residual, as an exact identity (`x = r⁻¹`, `β = w'/w`). -/
private theorem residK₁_alg (k : ℕ) (m : ℝ) {r : ℝ} (hr : 0 < r) :
    residK₁ w k (algP k m) (algP' k m) (algP'' k m) (algQ k m) r =
      (m ^ 2 - (k : ℝ) ^ 2) * (r ^ m * r⁻¹ ^ 2) + algC₄ k m * (r ^ m * r⁻¹ ^ 4) +
        algC₆ k m * (r ^ m * r⁻¹ ^ 6) + 2 * (deriv w r / w r - 1 / r ^ 3) * algP' k m r := by
  simp only [residK₁, algP, algP', algP'', algQ, algC₄, algC₆]
  rw [rpow_sub_one' hr, rpow_sub_two' hr, rpow_sub_three' hr, rpow_sub_four' hr]
  generalize r ^ m = P
  generalize deriv w r / w r = b
  generalize algA k m = a
  generalize algB k m = bb
  field_simp
  ring

/-- The second residual, as an exact identity. -/
private theorem residK₂_alg (k : ℕ) (m : ℝ) {r : ℝ} (hr : 0 < r) :
    residK₂ w k (algP k m) (algQ k m) (algQ' k m) (algQ'' k m) r =
      algD₄ k m * (r ^ m * r⁻¹ ^ 4) + algD₆ k m * (r ^ m * r⁻¹ ^ 6) +
        2 * algB k m * (m - 4) * (r ^ m * r⁻¹ ^ 8) +
        2 * (deriv w r / w r - 1 / r ^ 3) * algQ' k m r + 2 * delta w r * algQ k m r := by
  simp only [residK₂, algP, algQ, algQ', algQ'', algD₄, algD₆, delta]
  rw [rpow_sub_two' hr, rpow_sub_three' hr, rpow_sub_four' hr, rpow_sub_five' hr,
    rpow_sub_six' hr]
  generalize r ^ m = P
  generalize deriv w r / w r = b
  generalize algA k m = a
  generalize algB k m = bb
  generalize w r = W
  field_simp
  ring

/-- The constant of the first residual bound. -/
private noncomputable def algG₁ (k : ℕ) (m Cs : ℝ) : ℝ :=
  |algC₆ k m| + 2 * Cs * (|m| + |algA k m * (m - 2)|)
/-- The constant of the second residual bound. -/
private noncomputable def algG₂ (k : ℕ) (m Cs : ℝ) : ℝ :=
  |algD₆ k m| + 2 * |algB k m * (m - 4)| + 2 * Cs * (k * |m - 2| + |algB k m * (m - 4)|) +
    2 * Cs * (k + |algB k m|)

private theorem abs_residK₁_alg (hw : IsVortexProfile w) {k : ℕ} {m Cs r : ℝ}
    (hm : m ^ 2 = (k : ℝ) ^ 2) (hm1 : m ≠ 1) (hCs : 0 ≤ Cs) (hr : 1 ≤ r)
    (he : |deriv w r / w r - 1 / r ^ 3| ≤ Cs / r ^ 5) :
    |w r * residK₁ w k (algP k m) (algP' k m) (algP'' k m) (algQ k m) r| ≤
      algG₁ k m Cs * r ^ (m - 5) := by
  have hr0 : 0 < r := by linarith
  have hw1 := hw.abs_lt_one hr0
  rw [residK₁_alg k m hr0, algC₄_eq_zero hm hm1, hm, rpow_sub_five' hr0]
  simp only [algP']
  rw [rpow_sub_one' hr0, rpow_sub_three' hr0]
  have hx0 : 0 < r⁻¹ := inv_pos.2 hr0
  have hx1 : r⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hr
  have he' : |deriv w r / w r - 1 / r ^ 3| ≤ Cs * r⁻¹ ^ 5 := he.trans_eq (by
    rw [inv_pow]; ring)
  have hP : 0 < r ^ m := by positivity
  generalize deriv w r / w r - 1 / r ^ 3 = e at he' ⊢
  generalize r ^ m = P at hP ⊢
  generalize r⁻¹ = x at hx0 hx1 he' ⊢
  have x56 : x ^ 6 ≤ x ^ 5 := pow_le_pow_of_le_one hx0.le hx1 (by norm_num)
  have x86 : x ^ 8 ≤ x ^ 5 := pow_le_pow_of_le_one hx0.le hx1 (by norm_num)
  have x65 : x ^ 6 * x ^ 0 ≤ x ^ 5 := by simpa using x56
  have hA : |m| * (P * x ^ 1) + |algA k m * (m - 2)| * (P * x ^ 3) ≤
      (|m| + |algA k m * (m - 2)|) * (P * x) := by
    have : x ^ 3 ≤ x := by simpa using pow_le_pow_of_le_one hx0.le hx1 (by norm_num : 1 ≤ 3)
    have : |algA k m * (m - 2)| * (P * x ^ 3) ≤ |algA k m * (m - 2)| * (P * x) := by gcongr
    simp only [pow_one]; nlinarith
  have hp' : |m * (P * x ^ 1) + algA k m * (m - 2) * (P * x ^ 3)| ≤
      (|m| + |algA k m * (m - 2)|) * (P * x) :=
    (abs_add_le_of (abs_mul_le_of le_rfl (le_of_eq (abs_of_pos (by positivity))))
      (abs_mul_le_of le_rfl (le_of_eq (abs_of_pos (by positivity))))).trans hA
  have h1 : |(0 : ℝ) * (P * x ^ 2) + 0 * (P * x ^ 4) + algC₆ k m * (P * x ^ 6) +
      2 * e * (m * (P * x ^ 1) + algA k m * (m - 2) * (P * x ^ 3))| ≤
      |algC₆ k m| * (P * x ^ 6) + 2 * (Cs * x ^ 5) * ((|m| + |algA k m * (m - 2)|) * (P * x)) := by
    simp only [zero_mul, zero_add]
    exact abs_add_le_of (abs_mul_le_of le_rfl (le_of_eq (abs_of_pos (by positivity))))
      (abs_mul_le_of (abs_mul_le_of (by norm_num) he') hp')
  rw [sub_self]
  calc |w r * _| ≤ |(0 : ℝ) * (P * x ^ 2) + 0 * (P * x ^ 4) + algC₆ k m * (P * x ^ 6) +
        2 * e * (m * (P * x ^ 1) + algA k m * (m - 2) * (P * x ^ 3))| := by
        rw [abs_mul]; exact mul_le_of_le_one_left (abs_nonneg _) hw1.le
    _ ≤ _ := h1
    _ = (|algC₆ k m| + 2 * Cs * (|m| + |algA k m * (m - 2)|)) * (P * x ^ 6) := by ring
    _ ≤ algG₁ k m Cs * (P * x ^ 5) := by
        rw [algG₁]; gcongr

private theorem abs_residK₂_alg (hw : IsVortexProfile w) {k : ℕ} {m Cs r : ℝ}
    (hm : m ^ 2 = (k : ℝ) ^ 2) (hCs : 0 ≤ Cs) (hr : 1 ≤ r)
    (he : |deriv w r / w r - 1 / r ^ 3| ≤ Cs / r ^ 5) (hδ : |delta w r| ≤ Cs / r ^ 4) :
    |w r * √r * residK₂ w k (algP k m) (algQ k m) (algQ' k m) (algQ'' k m) r| ≤
      algG₂ k m Cs * r ^ (m - 9 / 2) := by
  have hr0 : 0 < r := by linarith
  have hw1 := hw.abs_lt_one hr0
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  rw [residK₂_alg k m hr0, algD₄_eq_zero hm, rpow_sub_nine_halves hr0]
  simp only [algQ', algQ]
  rw [rpow_sub_two' hr0, rpow_sub_three' hr0, rpow_sub_four' hr0, rpow_sub_five' hr0]
  have hx0 : 0 < r⁻¹ := inv_pos.2 hr0
  have hx1 : r⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hr
  have he' : |deriv w r / w r - 1 / r ^ 3| ≤ Cs * r⁻¹ ^ 5 := he.trans_eq (by
    rw [inv_pow]; ring)
  have hδ' : |delta w r| ≤ Cs * r⁻¹ ^ 4 := hδ.trans_eq (by rw [inv_pow]; ring)
  have hs0 : 0 < √r := Real.sqrt_pos.2 hr0
  have hsq : √r * √r = r := Real.mul_self_sqrt hr0.le
  have hxs : √r * r⁻¹ = (√r)⁻¹ := by
    refine eq_inv_of_mul_eq_one_left ?_
    rw [mul_right_comm, hsq, mul_inv_cancel₀ hr0.ne']
  have hP : 0 < r ^ m := by positivity
  have hB := abs_nonneg (algB k m)
  have hB4 := abs_nonneg (algB k m * (m - 4))
  -- bound the residual by `G₂ P x⁶`
  have hres : |0 * (r ^ m * r⁻¹ ^ 4) + algD₆ k m * (r ^ m * r⁻¹ ^ 6) +
      2 * algB k m * (m - 4) * (r ^ m * r⁻¹ ^ 8) +
      2 * (deriv w r / w r - 1 / r ^ 3) *
        (-(k : ℝ) * (m - 2) * (r ^ m * r⁻¹ ^ 3) + algB k m * (m - 4) * (r ^ m * r⁻¹ ^ 5)) +
      2 * delta w r * (-(k : ℝ) * (r ^ m * r⁻¹ ^ 2) + algB k m * (r ^ m * r⁻¹ ^ 4))| ≤
      algG₂ k m Cs * (r ^ m * r⁻¹ ^ 6) := by
    generalize deriv w r / w r - 1 / r ^ 3 = e at he' ⊢
    generalize delta w r = d at hδ' ⊢
    generalize r ^ m = P at hP ⊢
    generalize r⁻¹ = x at hx0 hx1 he' hδ' ⊢
    have x86 : x ^ 8 ≤ x ^ 6 := pow_le_pow_of_le_one hx0.le hx1 (by norm_num)
    have x31 : x ^ 3 ≤ x := by simpa using pow_le_pow_of_le_one hx0.le hx1 (by norm_num : 1 ≤ 3)
    have x53 : x ^ 5 ≤ x ^ 3 := pow_le_pow_of_le_one hx0.le hx1 (by norm_num)
    have x42 : x ^ 4 ≤ x ^ 2 := pow_le_pow_of_le_one hx0.le hx1 (by norm_num)
    have t1 : |algD₆ k m * (P * x ^ 6)| ≤ |algD₆ k m| * (P * x ^ 6) :=
      abs_mul_le_of le_rfl (le_of_eq (abs_of_pos (by positivity)))
    have t2 : |2 * algB k m * (m - 4) * (P * x ^ 8)| ≤ 2 * |algB k m * (m - 4)| * (P * x ^ 6) := by
      rw [show 2 * algB k m * (m - 4) * (P * x ^ 8) = 2 * (algB k m * (m - 4)) * (P * x ^ 8) by
        ring, abs_mul, abs_mul, abs_two, abs_of_pos (show 0 < P * x ^ 8 by positivity)]
      gcongr
    have q1 : |-(k : ℝ) * (m - 2) * (P * x ^ 3) + algB k m * (m - 4) * (P * x ^ 5)| ≤
        (k * |m - 2| + |algB k m * (m - 4)|) * (P * x ^ 3) := by
      have a1 : |-(k : ℝ) * (m - 2)| ≤ k * |m - 2| := by
        rw [abs_mul, abs_neg, Nat.abs_cast]
      have a2 : |P * x ^ 5| ≤ P * x ^ 3 := by
        rw [abs_of_pos (by positivity)]; gcongr
      refine (abs_add_le_of (abs_mul_le_of a1 (le_of_eq (abs_of_pos (by positivity))))
        (abs_mul_le_of le_rfl a2)).trans_eq ?_
      ring
    have q2 : |-(k : ℝ) * (P * x ^ 2) + algB k m * (P * x ^ 4)| ≤
        (k + |algB k m|) * (P * x ^ 2) := by
      have a1 : |-(k : ℝ)| ≤ k := by rw [abs_neg, Nat.abs_cast]
      have a2 : |P * x ^ 4| ≤ P * x ^ 2 := by
        rw [abs_of_pos (by positivity)]; gcongr
      refine (abs_add_le_of (abs_mul_le_of a1 (le_of_eq (abs_of_pos (by positivity))))
        (abs_mul_le_of le_rfl a2)).trans_eq ?_
      ring
    have t3 := abs_mul_le_of (abs_mul_le_of (by norm_num : |(2 : ℝ)| ≤ 2) he') q1
    have t4 := abs_mul_le_of (abs_mul_le_of (by norm_num : |(2 : ℝ)| ≤ 2) hδ') q2
    simp only [zero_mul, zero_add]
    refine (abs_add_le_of (abs_add_le_of (abs_add_le_of t1 t2) t3) t4).trans ?_
    have e3 : 2 * (Cs * x ^ 5) * ((k * |m - 2| + |algB k m * (m - 4)|) * (P * x ^ 3)) =
        2 * Cs * (k * |m - 2| + |algB k m * (m - 4)|) * (P * x ^ 6) * x ^ 2 := by ring
    have e4 : 2 * (Cs * x ^ 4) * ((k + |algB k m|) * (P * x ^ 2)) =
        2 * Cs * (k + |algB k m|) * (P * x ^ 6) := by ring
    rw [e3, e4, algG₂]
    have hx2 : x ^ 2 ≤ 1 := pow_le_one₀ hx0.le hx1
    have : 0 ≤ 2 * Cs * (k * |m - 2| + |algB k m * (m - 4)|) * (P * x ^ 6) := by positivity
    nlinarith
  calc |w r * √r * _| ≤ √r * |0 * (r ^ m * r⁻¹ ^ 4) + algD₆ k m * (r ^ m * r⁻¹ ^ 6) +
        2 * algB k m * (m - 4) * (r ^ m * r⁻¹ ^ 8) +
        2 * (deriv w r / w r - 1 / r ^ 3) *
          (-(k : ℝ) * (m - 2) * (r ^ m * r⁻¹ ^ 3) + algB k m * (m - 4) * (r ^ m * r⁻¹ ^ 5)) +
        2 * delta w r * (-(k : ℝ) * (r ^ m * r⁻¹ ^ 2) + algB k m * (r ^ m * r⁻¹ ^ 4))| := by
        rw [abs_mul, abs_mul, abs_of_pos hs0]
        exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_left hs0.le hw1.le) (abs_nonneg _)
    _ ≤ √r * (algG₂ k m Cs * (r ^ m * r⁻¹ ^ 6)) := by gcongr
    _ = algG₂ k m Cs * (r ^ m * r⁻¹ ^ 5 * (√r * r⁻¹)) := by ring
    _ ≤ algG₂ k m Cs * (r ^ m * r⁻¹ ^ 4 * (√r)⁻¹) := by
        rw [hxs]
        have hG : 0 ≤ algG₂ k m Cs := by rw [algG₂]; positivity
        have : r⁻¹ ^ 5 ≤ r⁻¹ ^ 4 := pow_le_pow_of_le_one hx0.le hx1 (by norm_num)
        gcongr

/-! ### The column -/

/-- The coupling coefficient `(k² − 9/4)/s² − 3δ` is `O(s⁻²)`. -/
theorem abs_coupling_le_K {κ Cs s d : ℝ} (hs : 1 ≤ s) (hCs : 0 ≤ Cs) (hδ : |d| ≤ Cs / s ^ 4) :
    |(κ ^ 2 - 9 / 4) / s ^ 2 - 3 * d| ≤ (κ ^ 2 + 3 + 3 * Cs) / s ^ 2 := by
  have hs0 : 0 < s := by linarith
  have h1 : |κ ^ 2 - 9 / 4| ≤ κ ^ 2 + 9 / 4 := by
    rw [abs_le]; constructor <;> nlinarith [sq_nonneg κ]
  have h2 : Cs / s ^ 4 ≤ Cs / s ^ 2 :=
    div_le_div_of_nonneg_left hCs (by positivity) (pow_le_pow_right₀ hs (by norm_num))
  calc _ ≤ |(κ ^ 2 - 9 / 4) / s ^ 2| + |3 * d| := abs_sub _ _
    _ = |κ ^ 2 - 9 / 4| / s ^ 2 + 3 * |d| := by
        rw [abs_div, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < s ^ 2),
          abs_of_pos (by norm_num : (0 : ℝ) < 3)]
    _ ≤ (κ ^ 2 + 9 / 4) / s ^ 2 + 3 * (Cs / s ^ 2) := by gcongr; exact hδ.trans h2
    _ = (κ ^ 2 + 9 / 4 + 3 * Cs) / s ^ 2 := by ring
    _ ≤ (κ ^ 2 + 3 + 3 * Cs) / s ^ 2 := by gcongr; linarith

/-- **The algebraic columns** (Lemma 4.6, first two columns): for `m = ±k`, a solution
`(r^m + O(r^{m−2}), −k r^{m−2} + O(r^{m−4}))` of (4.9) on `(R, ∞)`, with derivatives
`m r^{m−1} + O(r^{m−3})` and `−k(m − 2) r^{m−3} + O(r^{m−5})`, given the Euler Green operator of
`eulerKGreen_poly_decay` (`m = −k`) or `eulerKGreen_poly_grow` (`m = k`). -/
theorem exists_column_algK (hw : IsVortexProfile w) {k : ℕ} (hk : 2 ≤ k) {m R Cs : ℝ}
    (hm : m ^ 2 = (k : ℝ) ^ 2) (hm1 : m ≠ 1) (hCs : 0 ≤ Cs)
    (hsharp : ∀ s, 1 ≤ s →
      |delta w s| ≤ Cs / s ^ 4 ∧ |deriv w s / w s - 1 / s ^ 3| ≤ Cs / s ^ 5)
    (hR : 10 * ((k : ℝ) ^ 2 + Cs + 1) ≤ R) {T₁ T₁' : (ℝ → ℝ) → ℝ → ℝ}
    (hT₁ : EulerKGreen k R T₁ T₁' (fun s ↦ s ^ (m - 5)) (fun r ↦ r ^ (m - 5 + 2) / 3)
      (fun r ↦ 2 * r ^ (m - 5 + 1))) :
    ∃ C : ℝ, ∃ u u' : ℝ → ℝ², IsModeSolution w k 1 (Ioi R) 0 u u' ∧ ∀ r, R < r →
      |u r 0 - r ^ m| ≤ C * r ^ (m - 2) ∧ |u r 1 + k * r ^ (m - 2)| ≤ C * r ^ (m - 4) ∧
      |u' r 0 - m * r ^ (m - 1)| ≤ C * r ^ (m - 3) ∧
      |u' r 1 + k * (m - 2) * r ^ (m - 3)| ≤ C * r ^ (m - 5) := by
  have hk2 : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hmabs : |m| = k := by
    have := (sq_eq_sq_iff_abs_eq_abs m (k : ℝ)).1 hm
    rwa [abs_of_nonneg (by linarith : (0 : ℝ) ≤ k)] at this
  have hA1 : 1 ≤ (k : ℝ) ^ 2 + Cs + 1 := by nlinarith
  have hR1 : 1 ≤ R := by nlinarith
  have hR0 : 0 < R := by linarith
  have hpos : ∀ s, R < s → 0 < s := fun s hs ↦ hR0.trans hs
  have hs1 : ∀ s, R < s → 1 ≤ s := fun s hs ↦ by linarith
  have hbig : ∀ s, R < s → 100 * ((k : ℝ) ^ 2 + Cs + 1) ≤ s ^ 2 := by
    intro s hs
    have h1 : R ^ 2 ≤ s ^ 2 := pow_le_pow_left₀ hR0.le hs.le 2
    nlinarith
  have hb : 2 * |m - 9 / 2| ≤ R := by
    have : |m - 9 / 2| ≤ k + 9 / 2 := (abs_sub _ _).trans (by rw [hmabs]; norm_num)
    nlinarith
  have hκ0 : (0 : ℝ) < 4 * k := by positivity
  have hT₂ := (expGreen_rpow (b := m - 9 / 2) hR0 hb).scale hκ0
  set G : ℝ := algG₁ k m Cs + algG₂ k m Cs with hG
  have hG1 : 0 ≤ algG₁ k m Cs := by rw [algG₁]; positivity
  have hG2 : 0 ≤ algG₂ k m Cs := by rw [algG₂]; positivity
  have hG0 : 0 ≤ G := by positivity
  have hQ₁ : ∀ s, R < s → |delta w s| * (s ^ (m - 5 + 2) / 3) +
      2 * k * s ^ (-(5 / 2 : ℝ)) * (4 * k * (2 * s ^ (m - 9 / 2))) ≤ 1 / 2 * s ^ (m - 5) := by
    intro s hs
    have hs0 := hpos s hs
    have hδ := (hsharp s (hs1 s hs)).1
    have hS := hbig s hs
    have e1 : s ^ (m - 5 + 2) = s ^ (m - 5) * s ^ 2 := by
      rw [Real.rpow_add hs0, Real.rpow_two]
    have e2 : s ^ (-(5 / 2 : ℝ)) * s ^ (m - 9 / 2) = s ^ (m - 5) * (s ^ 2)⁻¹ := by
      rw [rpow_mul_rpow_of_add hs0 (show -(5 / 2 : ℝ) + (m - 9 / 2) = (m - 5) + (-2) by ring),
        Real.rpow_add hs0, rpow_neg_two hs0]
    have hY : 0 < s ^ (m - 5) := by positivity
    have hS0 : 0 < s ^ 2 := by positivity
    have hδS : |delta w s| * s ^ 2 ≤ Cs / s ^ 2 := by
      calc |delta w s| * s ^ 2 ≤ Cs / s ^ 4 * s ^ 2 := by gcongr
        _ = Cs / s ^ 2 := by field_simp
    have key : |delta w s| * s ^ 2 / 3 + 16 * (k : ℝ) ^ 2 * (s ^ 2)⁻¹ ≤ 1 / 2 := by
      calc |delta w s| * s ^ 2 / 3 + 16 * (k : ℝ) ^ 2 * (s ^ 2)⁻¹ ≤
            Cs / s ^ 2 / 3 + 16 * (k : ℝ) ^ 2 * (s ^ 2)⁻¹ := by gcongr
        _ = (Cs / 3 + 16 * (k : ℝ) ^ 2) / s ^ 2 := by ring
        _ ≤ 1 / 2 := by rw [div_le_iff₀ hS0]; nlinarith
    calc |delta w s| * (s ^ (m - 5 + 2) / 3) +
          2 * k * s ^ (-(5 / 2 : ℝ)) * (4 * k * (2 * s ^ (m - 9 / 2))) =
          s ^ (m - 5) * (|delta w s| * s ^ 2 / 3 + 16 * (k : ℝ) ^ 2 * (s ^ 2)⁻¹) := by
          rw [show 2 * (k : ℝ) * s ^ (-(5 / 2 : ℝ)) * (4 * k * (2 * s ^ (m - 9 / 2))) =
            16 * (k : ℝ) ^ 2 * (s ^ (-(5 / 2 : ℝ)) * s ^ (m - 9 / 2)) by ring, e2, e1]
          ring
      _ ≤ s ^ (m - 5) * (1 / 2) := by gcongr
      _ = 1 / 2 * s ^ (m - 5) := by ring
  have hQ₂ : ∀ s, R < s → 2 * k * s ^ (-(3 / 2 : ℝ)) * (s ^ (m - 5 + 2) / 3) +
      |((k : ℝ) ^ 2 - 9 / 4) / s ^ 2 - 3 * delta w s| * (4 * k * (2 * s ^ (m - 9 / 2))) ≤
        1 / 2 * (4 * k * s ^ (m - 9 / 2)) := by
    intro s hs
    have hs0 := hpos s hs
    have hS := hbig s hs
    have hc := abs_coupling_le_K (κ := (k : ℝ)) (hs1 s hs) hCs (hsharp s (hs1 s hs)).1
    have hS0 : 0 < s ^ 2 := by positivity
    have hc' : |((k : ℝ) ^ 2 - 9 / 4) / s ^ 2 - 3 * delta w s| ≤ 1 / 6 := by
      refine hc.trans ?_
      rw [div_le_iff₀ hS0]; nlinarith
    have e : s ^ (-(3 / 2 : ℝ)) * s ^ (m - 5 + 2) = s ^ (m - 9 / 2) :=
      rpow_mul_rpow_of_add hs0 (by ring)
    have hZ : 0 < s ^ (m - 9 / 2) := by positivity
    calc 2 * (k : ℝ) * s ^ (-(3 / 2 : ℝ)) * (s ^ (m - 5 + 2) / 3) +
          |((k : ℝ) ^ 2 - 9 / 4) / s ^ 2 - 3 * delta w s| * (4 * k * (2 * s ^ (m - 9 / 2))) =
          (2 * k / 3 + 8 * k * |((k : ℝ) ^ 2 - 9 / 4) / s ^ 2 - 3 * delta w s|) *
            s ^ (m - 9 / 2) := by
          rw [← e]; ring
      _ ≤ (2 * k / 3 + 8 * k * (1 / 6)) * s ^ (m - 9 / 2) := by gcongr
      _ ≤ 1 / 2 * (4 * k * s ^ (m - 9 / 2)) := by nlinarith
  have hp : ∀ r ∈ Ioi R, HasDerivAt (algP k m) (algP' k m r) r ∧
      HasDerivAt (algP' k m) (algP'' k m r) r :=
    fun r hr ↦ ⟨hasDerivAt_algP k m (hpos r hr), hasDerivAt_algP' k m (hpos r hr)⟩
  have hq : ∀ r ∈ Ioi R, HasDerivAt (algQ k m) (algQ' k m r) r ∧
      HasDerivAt (algQ' k m) (algQ'' k m r) r :=
    fun r hr ↦ ⟨hasDerivAt_algQ k m (hpos r hr), hasDerivAt_algQ' k m (hpos r hr)⟩
  have hec := continuousOn_residK hw k hR0
    (fun r hr ↦ (hp r hr).1.continuousAt.continuousWithinAt)
    (fun r hr ↦ (hp r hr).2.continuousAt.continuousWithinAt) (continuousOn_algP'' k m hR0.le)
    (fun r hr ↦ (hq r hr).1.continuousAt.continuousWithinAt)
    (fun r hr ↦ (hq r hr).2.continuousAt.continuousWithinAt) (continuousOn_algQ'' k m hR0.le)
  have he₁ : ∀ s, R < s →
      |w s * residK₁ w k (algP k m) (algP' k m) (algP'' k m) (algQ k m) s| ≤ G * s ^ (m - 5) := by
    intro s hs
    refine (abs_residK₁_alg hw hm hm1 hCs (hs1 s hs) (hsharp s (hs1 s hs)).2).trans ?_
    have : 0 ≤ s ^ (m - 5) := by have := hpos s hs; positivity
    gcongr
    linarith
  have he₂ : ∀ s, R < s →
      |w s * √s * residK₂ w k (algP k m) (algQ k m) (algQ' k m) (algQ'' k m) s| ≤
        G * (4 * k * s ^ (m - 9 / 2)) := by
    intro s hs
    have hs' := hsharp s (hs1 s hs)
    refine (abs_residK₂_alg hw hm hCs (hs1 s hs) hs'.2 hs'.1).trans ?_
    have : 0 ≤ s ^ (m - 9 / 2) := by have := hpos s hs; positivity
    have h4 : (1 : ℝ) ≤ 4 * k := by linarith
    calc algG₂ k m Cs * s ^ (m - 9 / 2) ≤ G * s ^ (m - 9 / 2) := by gcongr; linarith
      _ ≤ G * (4 * k * s ^ (m - 9 / 2)) := by
          gcongr; nlinarith
  have hsub : Ioi R ⊆ Ioi 0 := Ioi_subset_Ioi hR0.le
  obtain ⟨u, u', hu, hb⟩ := exists_columnK hw hR1 hT₁ hT₂
    (fun r hr ↦ by have := hpos r hr; positivity) (fun r hr ↦ by have := hpos r hr; positivity)
    (((continuousOn_rpow_const' _).mono hsub).div_const _)
    (continuousOn_const.mul (continuousOn_const.mul ((continuousOn_rpow_const' _).mono hsub)))
    (by norm_num : (0 : ℝ) ≤ 1 / 2) le_rfl hQ₁ hQ₂ (isModeSolution_ansatzK hp hq) hec hG0
    (by simpa using he₁) (by simpa using he₂)
  have hw1 : 0 < w 1 := hw.pos one_pos
  set K := G / w 1 with hK
  have hK0 : 0 ≤ K := by positivity
  set a := algA k m with ha
  set b := algB k m with hbdef
  refine ⟨100 * k * K + |a| + |b| + |a * (m - 2)| + |b * (m - 4)|, u, u', hu, fun r hr ↦ ?_⟩
  obtain ⟨b1, b2, b3, b4⟩ := hb r hr
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at b1 b2 b3 b4
  have hr0 := hpos r hr
  have hr1 := hs1 r hr
  have hwr0 : 0 < w r := hw.pos hr0
  have hwr : w 1 ≤ w r := hw.strictMonoOn.monotoneOn (by simp) (by simp; linarith) hr1
  have hGw : G / w r ≤ K := div_le_div_of_nonneg_left hG0 hw1 hwr
  have hGw0 : 0 ≤ G / w r := by positivity
  have hs0 : 0 < √r := Real.sqrt_pos.2 hr0
  have hsq : √r * √r = r := Real.mul_self_sqrt hr0.le
  have hxt : (√r)⁻¹ * (√r)⁻¹ = r⁻¹ := by rw [← mul_inv, hsq]
  have hx0 : 0 < r⁻¹ := inv_pos.2 hr0
  have hx1 : r⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hr1
  have hP : 0 < r ^ m := by positivity
  have hx0 : 0 < r⁻¹ := inv_pos.2 hr0
  have hx1 : r⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hr1
  have hP : 0 < r ^ m := by positivity
  have e3 : r ^ (m - 5 + 2) = r ^ m * r⁻¹ ^ 3 := by
    rw [show m - 5 + 2 = m - 3 by ring]; exact rpow_sub_three' hr0 m
  have e4 : r ^ (m - 5 + 1) = r ^ m * r⁻¹ ^ 4 := by
    rw [show m - 5 + 1 = m - 4 by ring]; exact rpow_sub_four' hr0 m
  have hg : G * (w r)⁻¹ ≤ K := by rwa [← div_eq_mul_inv]
  have hg0 : 0 ≤ G * (w r)⁻¹ := by positivity
  rw [rpow_sub_nine_halves hr0] at b3 b4
  simp only [algP, algP', algQ, algQ', e3, e4, rpow_sub_one' hr0,
    rpow_sub_two' hr0, rpow_sub_three' hr0, rpow_sub_four' hr0, rpow_sub_five' hr0,
    div_eq_mul_inv, mul_inv, pow_one, ← ha, ← hbdef] at b1 b2 b3 b4 ⊢
  generalize r ^ m = P at b1 b2 b3 b4 hP ⊢
  generalize (√r)⁻¹ = t at b3 b4 hxt ⊢
  generalize r⁻¹ = x at b1 b2 b3 b4 hx0 hx1 hxt ⊢
  generalize (w r)⁻¹ = v at b1 b2 b3 b4 hg hg0
  clear_value K a b G
  have hk0 : (0 : ℝ) ≤ k := by linarith
  have x32 : x ^ 3 ≤ x ^ 2 := pow_le_pow_of_le_one hx0.le hx1 (by norm_num)
  have x43 : x ^ 4 ≤ x ^ 3 := pow_le_pow_of_le_one hx0.le hx1 (by norm_num)
  have x54 : x ^ 5 ≤ x ^ 4 := pow_le_pow_of_le_one hx0.le hx1 (by norm_num)
  have x65 : x ^ 6 ≤ x ^ 5 := pow_le_pow_of_le_one hx0.le hx1 (by norm_num)
  have c1 : |u r 0 - (P + a * (P * x ^ 2))| ≤ K * (P * x ^ 2) := by
    refine b1.trans ?_
    calc 2 * G * (P * x ^ 3 * 3⁻¹) * v = (G * v) * (2 / 3 * (P * x ^ 3)) := by ring
      _ ≤ K * (2 / 3 * (P * x ^ 3)) := mul_le_mul_of_nonneg_right hg (by positivity)
      _ ≤ K * (P * x ^ 2) := mul_le_mul_of_nonneg_left
          (by have := mul_le_mul_of_nonneg_left x32 hP.le
              have : 0 ≤ P * x ^ 3 := by positivity
              linarith) hK0
  have c2 : |u' r 0 - (m * (P * x) + a * (m - 2) * (P * x ^ 3))| ≤ K * (5 * (P * x ^ 3)) := by
    refine b2.trans ?_
    calc 2 * G * (2 * (P * x ^ 4) + P * x ^ 3 * 3⁻¹ * x) * v =
          (G * v) * (14 / 3 * (P * x ^ 4)) := by ring
      _ ≤ K * (14 / 3 * (P * x ^ 4)) := mul_le_mul_of_nonneg_right hg (by positivity)
      _ ≤ K * (5 * (P * x ^ 3)) := mul_le_mul_of_nonneg_left
          (by have := mul_le_mul_of_nonneg_left x43 hP.le
              have : 0 ≤ P * x ^ 4 := by positivity
              linarith) hK0
  have c3 : |u r 1 - (-(k : ℝ) * (P * x ^ 2) + b * (P * x ^ 4))| ≤ K * (16 * k * (P * x ^ 4)) := by
    refine b3.trans ?_
    calc 2 * G * (4 * (k : ℝ) * (2 * (P * x ^ 4 * t))) * (v * t) =
          (G * v) * (16 * k * (P * x ^ 4 * (t * t))) := by ring
      _ = (G * v) * (16 * k * (P * x ^ 5)) := by rw [hxt]; ring
      _ ≤ K * (16 * k * (P * x ^ 5)) := mul_le_mul_of_nonneg_right hg (by positivity)
      _ ≤ K * (16 * k * (P * x ^ 4)) := mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left x54 hP.le) (by positivity)) hK0
  have c4 : |u' r 1 - (-(k : ℝ) * (m - 2) * (P * x ^ 3) + b * (m - 4) * (P * x ^ 5))| ≤
      K * (72 * k * (P * x ^ 5)) := by
    refine b4.trans ?_
    calc 2 * G * (4 * (k : ℝ) * (5 * (P * x ^ 4 * t)) + 2 * (4 * k * (2 * (P * x ^ 4 * t))) * x) *
          (v * t) =
          (G * v) * (40 * k * (P * x ^ 4 * (t * t)) + 32 * k * (P * x ^ 5 * (t * t))) := by
          ring
      _ = (G * v) * (40 * k * (P * x ^ 5) + 32 * k * (P * x ^ 6)) := by rw [hxt]; ring
      _ ≤ K * (40 * k * (P * x ^ 5) + 32 * k * (P * x ^ 6)) :=
          mul_le_mul_of_nonneg_right hg (by positivity)
      _ ≤ K * (72 * k * (P * x ^ 5)) := mul_le_mul_of_nonneg_left
          (by have := mul_le_mul_of_nonneg_left x65 (mul_nonneg hk0 hP.le)
              linarith) hK0
  have hkK : 0 ≤ k * K := by positivity
  have hKk : K ≤ k * K := by
    have := mul_le_mul_of_nonneg_right hk2 hK0
    linarith
  have hX2 : 0 < P * x ^ 2 := by positivity
  have hX3 : 0 < P * x ^ 3 := by positivity
  have hX4 : 0 < P * x ^ 4 := by positivity
  have hX5 : 0 < P * x ^ 5 := by positivity
  have ha0 := abs_nonneg a
  have hb0 := abs_nonneg b
  have ha2 := abs_nonneg (a * (m - 2))
  have hb4 := abs_nonneg (b * (m - 4))
  refine ⟨?_, ?_, ?_, ?_⟩
  · calc |u r 0 - P| = |(u r 0 - (P + a * (P * x ^ 2))) + a * (P * x ^ 2)| := by ring_nf
      _ ≤ K * (P * x ^ 2) + |a| * (P * x ^ 2) :=
          abs_add_le_of c1 (abs_mul_le_of le_rfl (le_of_eq (abs_of_pos hX2)))
      _ = (K + |a|) * (P * x ^ 2) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) hX2.le
  · calc |u r 1 + k * (P * x ^ 2)| =
          |(u r 1 - (-(k : ℝ) * (P * x ^ 2) + b * (P * x ^ 4))) + b * (P * x ^ 4)| := by ring_nf
      _ ≤ K * (16 * k * (P * x ^ 4)) + |b| * (P * x ^ 4) :=
          abs_add_le_of c3 (abs_mul_le_of le_rfl (le_of_eq (abs_of_pos hX4)))
      _ = (16 * (k * K) + |b|) * (P * x ^ 4) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) hX4.le
  · calc |u' r 0 - m * (P * x)| =
          |(u' r 0 - (m * (P * x) + a * (m - 2) * (P * x ^ 3))) + a * (m - 2) * (P * x ^ 3)| := by
          ring_nf
      _ ≤ K * (5 * (P * x ^ 3)) + |a * (m - 2)| * (P * x ^ 3) :=
          abs_add_le_of c2 (abs_mul_le_of le_rfl (le_of_eq (abs_of_pos hX3)))
      _ = (5 * K + |a * (m - 2)|) * (P * x ^ 3) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) hX3.le
  · calc |u' r 1 + k * (m - 2) * (P * x ^ 3)| =
          |(u' r 1 - (-(k : ℝ) * (m - 2) * (P * x ^ 3) + b * (m - 4) * (P * x ^ 5))) +
            b * (m - 4) * (P * x ^ 5)| := by ring_nf
      _ ≤ K * (72 * k * (P * x ^ 5)) + |b * (m - 4)| * (P * x ^ 5) :=
          abs_add_le_of c4 (abs_mul_le_of le_rfl (le_of_eq (abs_of_pos hX5)))
      _ = (72 * (k * K) + |b * (m - 4)|) * (P * x ^ 5) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) hX5.le

end GLSolvability.HigherModeInfinity
