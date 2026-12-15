/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
import GLSolvability.Infra.ModeOne.InfinityColumn

/-!
# The algebraic column at infinity

Node T3 of `BLUEPRINT.md` (Lemma 3.6 of the paper).

The second column of Lemma 3.6 as corrected by erratum E-1: the explicit pair
`p = r + 2r⁻¹ log r`, `q = −r⁻¹ − 2r⁻³ log r − r⁻³` has residual `O(r⁻⁵ log r)` in (3.9), and
`exists_column` corrects it to an exact solution with error `O(r⁻²)` in the first component and
`O(r⁻⁴)` in the second, derivatives included.

## Main results

* `exists_column_alg`
-/

open Set Filter Topology Real MeasureTheory

namespace GLSolvability.ModeOneInfinity

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

variable {w : ℝ → ℝ}

/-! ### Elementary helpers -/

/-- A negative half-integer power written using the reciprocal square root. -/
theorem rpow_neg_half {s : ℝ} (hs : 0 < s) (k : ℕ) : s ^ (-((k : ℝ) / 2)) = (√s)⁻¹ ^ k := by
  rw [Real.sqrt_eq_rpow, ← Real.rpow_neg hs.le, ← Real.rpow_natCast, ← Real.rpow_mul hs.le]
  congr 1
  ring

/-- The power with exponent −7/2 written using the reciprocal square root. -/
theorem rpow_neg_seven_halves {s : ℝ} (hs : 0 < s) : s ^ (-(7 / 2 : ℝ)) = (√s)⁻¹ ^ 7 := by
  rw [← rpow_neg_half hs 7]; norm_num

/-- The power with exponent −5/2 written using the reciprocal square root. -/
theorem rpow_neg_five_halves' {s : ℝ} (hs : 0 < s) : s ^ (-(5 / 2 : ℝ)) = (√s)⁻¹ ^ 5 := by
  rw [← rpow_neg_half hs 5]; norm_num

/-- The power with exponent −3/2 written using the reciprocal square root. -/
theorem rpow_neg_three_halves' {s : ℝ} (hs : 0 < s) : s ^ (-(3 / 2 : ℝ)) = (√s)⁻¹ ^ 3 := by
  rw [← rpow_neg_half hs 3]; norm_num

/-- The power with exponent −1/2 is the reciprocal square root. -/
theorem rpow_neg_one_half {s : ℝ} (hs : 0 < s) : s ^ (-(1 / 2 : ℝ)) = (√s)⁻¹ := by
  rw [← pow_one (√s)⁻¹, ← rpow_neg_half hs 1]; norm_num

/-- A negative integer real power is the reciprocal of the natural power. -/
theorem rpow_neg_natCast' {s : ℝ} (hs : 0 < s) (k : ℕ) : s ^ (-(k : ℝ)) = (s ^ k)⁻¹ := by
  rw [Real.rpow_neg hs.le, Real.rpow_natCast]

private theorem rpow_neg_four {s : ℝ} (hs : 0 < s) : s ^ (-4 : ℝ) = (s ^ 4)⁻¹ := by
  rw [show (-4 : ℝ) = -((4 : ℕ) : ℝ) by norm_num, rpow_neg_natCast' hs]

private theorem rpow_neg_three {s : ℝ} (hs : 0 < s) : s ^ (-3 : ℝ) = (s ^ 3)⁻¹ := by
  rw [show (-3 : ℝ) = -((3 : ℕ) : ℝ) by norm_num, rpow_neg_natCast' hs]

/-- The real power with exponent −2 is the reciprocal of the square. -/
theorem rpow_neg_two {s : ℝ} (hs : 0 < s) : s ^ (-2 : ℝ) = (s ^ 2)⁻¹ := by
  rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, rpow_neg_natCast' hs]

/-- The real power with exponent −1 is the reciprocal. -/
theorem rpow_neg_one' (s : ℝ) : s ^ (-1 : ℝ) = s⁻¹ := by
  rw [Real.rpow_neg_one]

/-- `√s` to even powers. -/
theorem sqrt_pow_even {s : ℝ} (hs : 0 ≤ s) (k : ℕ) : √s ^ (2 * k) = s ^ k := by
  rw [pow_mul, Real.sq_sqrt hs]

/-- A bound on the absolute value of a sum from bounds on its terms. -/
theorem abs_add_le_of {a b A B : ℝ} (ha : |a| ≤ A) (hb : |b| ≤ B) : |a + b| ≤ A + B :=
  (abs_add_le a b).trans (add_le_add ha hb)

/-- A bound on the absolute value of a difference from bounds on its terms. -/
theorem abs_sub_le_of {a b A B : ℝ} (ha : |a| ≤ A) (hb : |b| ≤ B) : |a - b| ≤ A + B :=
  (abs_sub a b).trans (add_le_add ha hb)

/-- A bound on the absolute value of a product from bounds on its factors. -/
theorem abs_mul_le_of {a b A B : ℝ} (ha : |a| ≤ A) (hb : |b| ≤ B) : |a * b| ≤ A * B := by
  rw [abs_mul]; exact mul_le_mul ha hb (abs_nonneg _) ((abs_nonneg _).trans ha)

private theorem one_lt_log_eight : 1 < log 8 := by
  rw [Real.lt_log_iff_exp_lt (by norm_num)]
  have := Real.exp_one_lt_d9
  linarith

/-! ### The ansatz -/

/-- `p = r + 2 r⁻¹ log r`. -/
private noncomputable def algP (r : ℝ) : ℝ := r + 2 * log r / r
/-- `p'`. -/
private noncomputable def algP' (r : ℝ) : ℝ := 1 + 2 / r ^ 2 - 2 * log r / r ^ 2
/-- `p''`. -/
private noncomputable def algP'' (r : ℝ) : ℝ := -6 / r ^ 3 + 4 * log r / r ^ 3
/-- `q = −r⁻¹ − 2 r⁻³ log r − r⁻³`. -/
private noncomputable def algQ (r : ℝ) : ℝ := -1 / r - 2 * log r / r ^ 3 - 1 / r ^ 3
/-- `q'`. -/
private noncomputable def algQ' (r : ℝ) : ℝ := 1 / r ^ 2 + 6 * log r / r ^ 4 + 1 / r ^ 4
/-- `q''`. -/
private noncomputable def algQ'' (r : ℝ) : ℝ := -2 / r ^ 3 - 24 * log r / r ^ 5 + 2 / r ^ 5

private theorem hasDerivAt_algP {r : ℝ} (hr : 0 < r) : HasDerivAt algP (algP' r) r := by
  have h := (hasDerivAt_id' r).add
    (((Real.hasDerivAt_log hr.ne').const_mul 2).div (hasDerivAt_id' r) hr.ne')
  refine h.congr_deriv ?_
  simp only [algP']; field_simp; ring

private theorem hasDerivAt_algP' {r : ℝ} (hr : 0 < r) : HasDerivAt algP' (algP'' r) r := by
  have h := ((hasDerivAt_const r (1 : ℝ)).add ((hasDerivAt_const r (2 : ℝ)).div
    (hasDerivAt_pow 2 r) (by positivity))).sub (((Real.hasDerivAt_log hr.ne').const_mul 2).div
    (hasDerivAt_pow 2 r) (by positivity))
  refine h.congr_deriv ?_
  simp only [algP'']; field_simp; ring

private theorem hasDerivAt_algQ {r : ℝ} (hr : 0 < r) : HasDerivAt algQ (algQ' r) r := by
  have h := (((hasDerivAt_const r (-1 : ℝ)).div (hasDerivAt_id' r) hr.ne').sub
    (((Real.hasDerivAt_log hr.ne').const_mul 2).div (hasDerivAt_pow 3 r) (by positivity))).sub
    ((hasDerivAt_const r (1 : ℝ)).div (hasDerivAt_pow 3 r) (by positivity))
  refine h.congr_deriv ?_
  simp only [algQ']; field_simp; ring

private theorem hasDerivAt_algQ' {r : ℝ} (hr : 0 < r) : HasDerivAt algQ' (algQ'' r) r := by
  have h := (((hasDerivAt_const r (1 : ℝ)).div (hasDerivAt_pow 2 r) (by positivity)).add
    (((Real.hasDerivAt_log hr.ne').const_mul 6).div (hasDerivAt_pow 4 r) (by positivity))).add
    ((hasDerivAt_const r (1 : ℝ)).div (hasDerivAt_pow 4 r) (by positivity))
  refine h.congr_deriv ?_
  simp only [algQ'']; field_simp; ring

private theorem continuousOn_algP'' {R : ℝ} (hR : 0 < R) : ContinuousOn algP'' (Ioi R) := by
  intro r hr
  have hr0 : 0 < r := hR.trans hr
  have : r ≠ 0 := hr0.ne'
  unfold algP''
  fun_prop (disch := positivity)

private theorem continuousOn_algQ'' {R : ℝ} (hR : 0 < R) : ContinuousOn algQ'' (Ioi R) := by
  intro r hr
  have hr0 : 0 < r := hR.trans hr
  have : r ≠ 0 := hr0.ne'
  unfold algQ''
  fun_prop (disch := positivity)

/-- The first residual: `6 r⁻⁵ + 2 (β − r⁻³) p'`. -/
private theorem resid₁_alg (r : ℝ) (hr : 0 < r) :
    resid₁ w algP algP' algP'' algQ r =
      6 / r ^ 5 + 2 * (deriv w r / w r - 1 / r ^ 3) * algP' r := by
  simp only [resid₁, algP, algP', algP'', algQ]
  generalize deriv w r / w r = b
  generalize log r = L
  field_simp
  ring

/-- The second residual: `4r⁻⁵ − 20 r⁻⁵ log r + 12 r⁻⁷ log r + 2 r⁻⁷ + 2 (β − r⁻³) q' + 2 δ q`. -/
private theorem resid₂_alg (r : ℝ) (hr : 0 < r) :
    resid₂ w algP algQ algQ' algQ'' r =
      4 / r ^ 5 - 20 * log r / r ^ 5 + 12 * log r / r ^ 7 + 2 / r ^ 7 +
        2 * (deriv w r / w r - 1 / r ^ 3) * algQ' r + 2 * delta w r * algQ r := by
  simp only [resid₂, algP, algQ, algQ', algQ'', delta]
  generalize deriv w r / w r = b
  generalize log r = L
  generalize w r = W
  field_simp
  ring

/-! ### Residual bounds -/

/-- The logarithm of a positive real number is bounded above by that number. -/
theorem log_le_self' {r : ℝ} (hr : 0 < r) : log r ≤ r :=
  (Real.log_le_sub_one_of_pos hr).trans (by linarith)

private theorem abs_algP'_le {r : ℝ} (hr : 8 ≤ r) : |algP' r| ≤ 3 := by
  have hr0 : 0 < r := by linarith
  have hL0 : 0 ≤ log r := Real.log_nonneg (by linarith)
  have hLr := log_le_self' hr0
  have h1 : log r / r ^ 2 ≤ 1 := by
    rw [div_le_one (by positivity)]; nlinarith
  have h2 : 2 / r ^ 2 ≤ 1 := by
    rw [div_le_one (by positivity)]; nlinarith
  have h3 : 0 ≤ log r / r ^ 2 := by positivity
  have h4 : 0 ≤ 2 / r ^ 2 := by positivity
  unfold algP'
  rw [abs_le, show 2 * log r / r ^ 2 = 2 * (log r / r ^ 2) by ring]
  constructor <;> linarith

private theorem abs_algQ'_le {r : ℝ} (hr : 8 ≤ r) : |algQ' r| ≤ 8 := by
  have hr0 : 0 < r := by linarith
  have hL0 : 0 ≤ log r := Real.log_nonneg (by linarith)
  have hLr := log_le_self' hr0
  have h1 : log r / r ^ 4 ≤ 1 := by
    have : r ^ 1 ≤ r ^ 4 := pow_le_pow_right₀ (by linarith) (by norm_num)
    rw [div_le_one (by positivity)]; linarith [pow_one r]
  have h2 : 1 / r ^ 2 ≤ 1 := by rw [div_le_one (by positivity)]; nlinarith
  have h2' : 1 / r ^ 4 ≤ 1 := by
    rw [div_le_one (by positivity)]; exact one_le_pow₀ (by linarith)
  unfold algQ'
  rw [abs_of_nonneg (by positivity), show 6 * log r / r ^ 4 = 6 * (log r / r ^ 4) by ring]
  linarith

private theorem abs_algQ_le {r : ℝ} (hr : 8 ≤ r) : |algQ r| ≤ 4 := by
  have hr0 : 0 < r := by linarith
  have hL0 : 0 ≤ log r := Real.log_nonneg (by linarith)
  have hLr := log_le_self' hr0
  have h1 : log r / r ^ 3 ≤ 1 := by
    have : r ^ 1 ≤ r ^ 3 := pow_le_pow_right₀ (by linarith) (by norm_num)
    rw [div_le_one (by positivity)]; linarith [pow_one r]
  have h2 : 1 / r ≤ 1 := by rw [div_le_one hr0]; linarith
  have h2' : 1 / r ^ 3 ≤ 1 := by rw [div_le_one (by positivity)]; nlinarith [sq_nonneg r]
  unfold algQ
  rw [show -1 / r - 2 * log r / r ^ 3 - 1 / r ^ 3 = -(1 / r + 2 * (log r / r ^ 3) + 1 / r ^ 3) by
    ring, abs_neg, abs_of_nonneg (by positivity)]
  linarith

private theorem abs_resid₁_alg (hw : IsVortexProfile w) {Cs r : ℝ} (hCs : 0 ≤ Cs) (hr : 8 ≤ r)
    (he : |deriv w r / w r - 1 / r ^ 3| ≤ Cs / r ^ 5) :
    |w r * resid₁ w algP algP' algP'' algQ r| ≤ (6 + 6 * Cs) * r ^ (-4 : ℝ) := by
  have hr0 : 0 < r := by linarith
  have hw1 := hw.abs_lt_one hr0
  rw [rpow_neg_four hr0, resid₁_alg r hr0]
  calc _ ≤ |6 / r ^ 5 + 2 * (deriv w r / w r - 1 / r ^ 3) * algP' r| := by
        rw [abs_mul]; exact mul_le_of_le_one_left (abs_nonneg _) hw1.le
    _ ≤ 6 / r ^ 5 + 2 * (Cs / r ^ 5) * 3 :=
        abs_add_le_of (by rw [abs_of_pos (by positivity)])
          (abs_mul_le_of (abs_mul_le_of (by norm_num) he) (abs_algP'_le hr))
    _ = (6 + 6 * Cs) / r ^ 5 := by ring
    _ ≤ (6 + 6 * Cs) / r ^ 4 :=
        div_le_div_of_nonneg_left (by positivity) (by positivity)
          (pow_le_pow_right₀ (by linarith) (by norm_num))
    _ = _ := by ring

private theorem abs_resid₂_alg (hw : IsVortexProfile w) {Cs r : ℝ} (hCs : 0 ≤ Cs) (hr : 8 ≤ r)
    (he : |deriv w r / w r - 1 / r ^ 3| ≤ Cs / r ^ 5) (hδ : |delta w r| ≤ Cs / r ^ 4) :
    |w r * √r * resid₂ w algP algQ algQ' algQ'' r| ≤ (38 + 24 * Cs) * r ^ (-(7 / 2 : ℝ)) := by
  have hr0 : 0 < r := by linarith
  have hw1 := hw.abs_lt_one hr0
  have hL0 : 0 ≤ log r := Real.log_nonneg (by linarith)
  have hLr := log_le_self' hr0
  have hr1 : 1 ≤ r := by linarith
  have p45 : r ^ 4 ≤ r ^ 5 := pow_le_pow_right₀ hr1 (by norm_num)
  have p47 : r ^ 4 ≤ r ^ 7 := pow_le_pow_right₀ hr1 (by norm_num)
  have hA : |4 / r ^ 5| ≤ 4 / r ^ 4 := by
    rw [abs_of_pos (by positivity)]; gcongr
  have hB : |20 * log r / r ^ 5| ≤ 20 / r ^ 4 := by
    rw [abs_of_nonneg (by positivity), div_le_div_iff₀ (by positivity) (by positivity)]
    have : log r * r ^ 4 ≤ r ^ 5 := by
      calc log r * r ^ 4 ≤ r * r ^ 4 := by gcongr
        _ = r ^ 5 := by ring
    nlinarith
  have hC : |12 * log r / r ^ 7| ≤ 12 / r ^ 4 := by
    rw [abs_of_nonneg (by positivity), div_le_div_iff₀ (by positivity) (by positivity)]
    have : log r * r ^ 4 ≤ r ^ 7 := by
      calc log r * r ^ 4 ≤ r * r ^ 4 := by gcongr
        _ = r ^ 5 := by ring
        _ ≤ r ^ 7 := pow_le_pow_right₀ hr1 (by norm_num)
    nlinarith
  have hD : |2 / r ^ 7| ≤ 2 / r ^ 4 := by
    rw [abs_of_pos (by positivity)]; gcongr
  have hE : |2 * (deriv w r / w r - 1 / r ^ 3) * algQ' r| ≤ 2 * (Cs / r ^ 4) * 8 := by
    refine abs_mul_le_of (abs_mul_le_of (by norm_num) (he.trans ?_)) (abs_algQ'_le hr)
    exact div_le_div_of_nonneg_left hCs (by positivity) p45
  have hF : |2 * delta w r * algQ r| ≤ 2 * (Cs / r ^ 4) * 4 :=
    abs_mul_le_of (abs_mul_le_of (by norm_num) hδ) (abs_algQ_le hr)
  have hres := abs_add_le_of (abs_add_le_of (abs_add_le_of (abs_add_le_of
    (abs_sub_le_of hA hB) hC) hD) hE) hF
  rw [← resid₂_alg r hr0] at hres
  have hs : 0 < √r := Real.sqrt_pos.2 hr0
  calc |w r * √r * resid₂ w algP algQ algQ' algQ'' r| ≤
        √r * |resid₂ w algP algQ algQ' algQ'' r| := by
        rw [abs_mul, abs_mul, abs_of_pos hs]
        exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_left hs.le hw1.le) (abs_nonneg _)
    _ ≤ √r * ((38 + 24 * Cs) / r ^ 4) := by
        gcongr
        exact hres.trans_eq (by ring)
    _ = _ := by
        rw [rpow_neg_seven_halves hr0, ← sqrt_pow_even hr0.le 4]
        field_simp

/-! ### The column -/

/-- `|δ| ≤ 1/(100 s²)` beyond `R` when `100 Cs ≤ R²`. -/
theorem abs_delta_le_of {Cs R s : ℝ} (hR : 8 ≤ R) (hRC : 100 * Cs ≤ R ^ 2) (hRs : R < s)
    (hδ : |delta w s| ≤ Cs / s ^ 4) : |delta w s| ≤ 1 / (100 * s ^ 2) := by
  have hs0 : 0 < s := by linarith
  refine hδ.trans ?_
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have h1 : R ^ 2 ≤ s ^ 2 := pow_le_pow_left₀ (by linarith) hRs.le 2
  nlinarith [mul_le_mul_of_nonneg_right (hRC.trans h1) (sq_nonneg s)]

/-- The coupling coefficient `5/(4s²) + 3δ` is small beyond `R ≥ 8`. -/
private theorem abs_coupling_le {s : ℝ} (hs : 8 ≤ s) (hδ : |delta w s| ≤ 1 / (100 * s ^ 2)) :
    |5 / (4 * s ^ 2) + 3 * delta w s| ≤ 1 / 40 := by
  have h64 : 64 ≤ s ^ 2 := by nlinarith
  have e1 : 5 / (4 * s ^ 2) ≤ 5 / (4 * 64) := by gcongr
  have e2 : 1 / (100 * s ^ 2) ≤ 1 / (100 * 64) := by gcongr
  calc _ ≤ 5 / (4 * s ^ 2) + 3 * |delta w s| := by
        refine (abs_add_le _ _).trans ?_
        rw [abs_of_pos (by positivity), abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3)]
    _ ≤ 1 / 40 := by linarith

/-- Combine real powers of a positive base by adding their exponents. -/
theorem rpow_mul_rpow_of_add {s : ℝ} (hs : 0 < s) {a b c : ℝ} (h : a + b = c) :
    s ^ a * s ^ b = s ^ c := by
  rw [← Real.rpow_add hs, h]

/-- **The algebraic column** (Lemma 3.6 with erratum E-1): a solution
`(r + O(r⁻¹ log r), −r⁻¹ + O(r⁻³ log r))` of (3.9) on `(R, ∞)`, with derivative bounds. -/
theorem exists_column_alg (hw : IsVortexProfile w) {R Cs : ℝ} (hR : 8 ≤ R) (hCs : 0 ≤ Cs)
    (hsharp : ∀ s, 1 ≤ s →
      |delta w s| ≤ Cs / s ^ 4 ∧ |deriv w s / w s - 1 / s ^ 3| ≤ Cs / s ^ 5)
    (hRC : 100 * Cs ≤ R ^ 2) :
    ∃ C : ℝ, ∃ u u' : ℝ → ℝ², IsModeSolution w 1 1 (Ioi R) 0 u u' ∧ ∀ r, R < r →
      |u r 0 - r| ≤ C * log r / r ∧ |u r 1 + r⁻¹| ≤ C * log r / r ^ 3 ∧
      |u' r 0 - 1| ≤ C * log r / r ^ 2 ∧ |u' r 1 - (r ^ 2)⁻¹| ≤ C * log r / r ^ 4 := by
  have hR0 : 0 < R := by linarith
  set G : ℝ := 38 + 24 * Cs with hG
  have hG0 : 0 ≤ G := by positivity
  have hpos : ∀ s, R < s → 0 < s := fun s hs ↦ hR0.trans hs
  have hQ₁ : ∀ s, R < s → |delta w s| * (s ^ (-2 : ℝ) / 3) +
      2 * s ^ (-(5 / 2 : ℝ)) * (8 * s ^ (-(7 / 2 : ℝ))) ≤ 1 / 2 * s ^ (-4 : ℝ) := by
    intro s hs
    have hs0 := hpos s hs
    have hδ := abs_delta_le_of hR hRC hs (hsharp s (by linarith)).1
    have e : 2 * s ^ (-(5 / 2 : ℝ)) * (8 * s ^ (-(7 / 2 : ℝ))) = 16 * ((s ^ 2)⁻¹) ^ 3 := by
      rw [show 2 * s ^ (-(5 / 2 : ℝ)) * (8 * s ^ (-(7 / 2 : ℝ))) =
        16 * (s ^ (-(5 / 2 : ℝ)) * s ^ (-(7 / 2 : ℝ))) by ring,
        rpow_mul_rpow_of_add hs0 (show (-(5 / 2 : ℝ)) + -(7 / 2) = -((6 : ℕ) : ℝ) by norm_num),
        rpow_neg_natCast' hs0]
      ring
    rw [e, rpow_neg_two hs0, rpow_neg_four hs0, show (s ^ 4)⁻¹ = ((s ^ 2)⁻¹) ^ 2 by ring]
    rw [show 1 / (100 * s ^ 2) = (s ^ 2)⁻¹ / 100 by ring] at hδ
    have hy : 0 < (s ^ 2)⁻¹ := by positivity
    have hy64 : (s ^ 2)⁻¹ ≤ 1 / 64 := by
      rw [inv_le_comm₀ (by positivity) (by norm_num)]; norm_num; nlinarith
    generalize (s ^ 2)⁻¹ = y at hy hy64 hδ ⊢
    nlinarith [mul_le_mul_of_nonneg_right hδ (by positivity : (0 : ℝ) ≤ y / 3),
      mul_le_mul_of_nonneg_right hy64 (by positivity : (0 : ℝ) ≤ 16 * y ^ 2)]
  have hQ₂ : ∀ s, R < s → 2 * s ^ (-(3 / 2 : ℝ)) * (s ^ (-2 : ℝ) / 3) +
      |5 / (4 * s ^ 2) + 3 * delta w s| * (8 * s ^ (-(7 / 2 : ℝ))) ≤
        1 / 2 * (8 * s ^ (-(7 / 2 : ℝ))) := by
    intro s hs
    have hs0 := hpos s hs
    have hδ := abs_delta_le_of hR hRC hs (hsharp s (by linarith)).1
    have hc := abs_coupling_le (by linarith) hδ
    rw [show 2 * s ^ (-(3 / 2 : ℝ)) * (s ^ (-2 : ℝ) / 3) =
      2 / 3 * (s ^ (-(3 / 2 : ℝ)) * s ^ (-2 : ℝ)) by ring,
      rpow_mul_rpow_of_add hs0 (show (-(3 / 2 : ℝ)) + -2 = -(7 / 2) by norm_num)]
    have hz : 0 < s ^ (-(7 / 2 : ℝ)) := by positivity
    generalize s ^ (-(7 / 2 : ℝ)) = z at hz ⊢
    nlinarith [mul_le_mul_of_nonneg_right hc (by positivity : (0 : ℝ) ≤ 8 * z)]
  have hp : ∀ r ∈ Ioi R, HasDerivAt algP (algP' r) r ∧ HasDerivAt algP' (algP'' r) r :=
    fun r hr ↦ ⟨hasDerivAt_algP (hpos r hr), hasDerivAt_algP' (hpos r hr)⟩
  have hq : ∀ r ∈ Ioi R, HasDerivAt algQ (algQ' r) r ∧ HasDerivAt algQ' (algQ'' r) r :=
    fun r hr ↦ ⟨hasDerivAt_algQ (hpos r hr), hasDerivAt_algQ' (hpos r hr)⟩
  have hec := continuousOn_resid hw hR0
    (fun r hr ↦ (hp r hr).1.continuousAt.continuousWithinAt)
    (fun r hr ↦ (hp r hr).2.continuousAt.continuousWithinAt) (continuousOn_algP'' hR0)
    (fun r hr ↦ (hq r hr).1.continuousAt.continuousWithinAt)
    (fun r hr ↦ (hq r hr).2.continuousAt.continuousWithinAt) (continuousOn_algQ'' hR0)
  have he₁ : ∀ s, R < s → |w s * resid₁ w algP algP' algP'' algQ s| ≤ G * s ^ (-4 : ℝ) := by
    intro s hs
    refine (abs_resid₁_alg hw hCs (by linarith) (hsharp s (by linarith)).2).trans ?_
    have : 0 ≤ s ^ (-4 : ℝ) := by have := hpos s hs; positivity
    gcongr
    linarith
  have he₂ : ∀ s, R < s → |w s * √s * resid₂ w algP algQ algQ' algQ'' s| ≤
      G * (8 * s ^ (-(7 / 2 : ℝ))) := by
    intro s hs
    have hs1 := hsharp s (by linarith)
    refine (abs_resid₂_alg hw hCs (by linarith) hs1.2 hs1.1).trans ?_
    have : 0 ≤ s ^ (-(7 / 2 : ℝ)) := by have := hpos s hs; positivity
    nlinarith
  obtain ⟨u, u', hu, hb⟩ := exists_column hw (by linarith) (eulerGreen_poly (by linarith))
    ((expGreen_poly (by linarith)).scale (by norm_num : (0 : ℝ) < 8))
    (fun r hr ↦ by have := hpos r hr; positivity) (fun r hr ↦ by have := hpos r hr; positivity)
    (((continuousOn_rpow_const' _).mono (Ioi_subset_Ioi hR0.le)).div_const _)
    (continuousOn_const.mul ((continuousOn_rpow_const' _).mono (Ioi_subset_Ioi hR0.le)))
    (by norm_num : (0 : ℝ) ≤ 1 / 2) le_rfl hQ₁ hQ₂ (isModeSolution_ansatz hp hq) hec hG0
    (by simpa using he₁) (by simpa using he₂)
  refine ⟨100 * (G / w 1) + 10, u, u', hu, fun r hr ↦ ?_⟩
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
  have hL1 : 1 ≤ log r := by
    have := one_lt_log_eight
    have : log 8 ≤ log r := Real.log_le_log (by norm_num) hr8
    linarith
  have hy0 : 0 < r⁻¹ := inv_pos.2 hr0
  have hy1 : r⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
  have hsq : √r ^ 2 = r := Real.sq_sqrt hr0.le
  have hs0 : 0 < √r := Real.sqrt_pos.2 hr0
  have hry : r⁻¹ = (√r)⁻¹ ^ 2 := by rw [inv_pow, hsq]
  have c1 : |u r 0 - algP r| ≤ K * r⁻¹ ^ 2 := by
    refine b1.trans ?_
    calc 2 * G * (r ^ (-2 : ℝ) / 3) / w r = G / w r * (2 / 3 * r⁻¹ ^ 2) := by
          rw [rpow_neg_two hr0]; field_simp
      _ ≤ K * (2 / 3 * r⁻¹ ^ 2) := by gcongr
      _ ≤ K * r⁻¹ ^ 2 := by gcongr; nlinarith [sq_nonneg r⁻¹]
  have c2 : |u' r 0 - algP' r| ≤ K * (5 * r⁻¹ ^ 3) := by
    refine b2.trans ?_
    calc 2 * G * (2 * r ^ (-3 : ℝ) + r ^ (-2 : ℝ) / 3 / r) / w r =
          G / w r * (14 / 3 * r⁻¹ ^ 3) := by
          rw [rpow_neg_two hr0, rpow_neg_three hr0]; field_simp; ring
      _ ≤ K * (14 / 3 * r⁻¹ ^ 3) := by gcongr
      _ ≤ K * (5 * r⁻¹ ^ 3) := by gcongr; norm_num
  have c3 : |u r 1 - algQ r| ≤ K * (16 * r⁻¹ ^ 4) := by
    refine b3.trans ?_
    calc 2 * G * (8 * r ^ (-(7 / 2 : ℝ))) / (w r * √r) = G / w r * (16 * r⁻¹ ^ 4) := by
          rw [rpow_neg_seven_halves hr0, hry]; field_simp; ring
      _ ≤ K * (16 * r⁻¹ ^ 4) := by gcongr
  have c4 : |u' r 1 - algQ' r| ≤ K * (80 * r⁻¹ ^ 4) := by
    refine b4.trans ?_
    calc 2 * G * (8 * (3 * r ^ (-(7 / 2 : ℝ))) + 2 * (8 * r ^ (-(7 / 2 : ℝ))) / r) /
          (w r * √r) = G / w r * (48 * r⁻¹ ^ 4 + 32 * r⁻¹ ^ 5) := by
          rw [rpow_neg_seven_halves hr0, div_eq_mul_inv _ r, hry]
          field_simp; ring
      _ ≤ K * (48 * r⁻¹ ^ 4 + 32 * r⁻¹ ^ 5) := by gcongr
      _ ≤ K * (80 * r⁻¹ ^ 4) := by
          gcongr
          have : r⁻¹ ^ 5 ≤ r⁻¹ ^ 4 := pow_le_pow_of_le_one hy0.le hy1 (by norm_num)
          linarith
  have hL0 : 0 ≤ log r := by linarith
  have yL : ∀ n : ℕ, r⁻¹ ^ (n + 1) ≤ log r * r⁻¹ ^ n := fun n ↦ by
    rw [pow_succ, mul_comm]; exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  have yy : ∀ n : ℕ, r⁻¹ ^ n ≤ log r * r⁻¹ ^ n := fun n ↦ by
    have : 0 ≤ r⁻¹ ^ n := by positivity
    nlinarith
  have y21 : r⁻¹ ^ 2 ≤ log r * r⁻¹ := by simpa using yL 1
  have y32 := yL 2
  have y43 := yL 3
  have n1 : 0 ≤ log r * r⁻¹ := by positivity
  have n2 : 0 ≤ log r * r⁻¹ ^ 2 := by positivity
  have n3 : 0 ≤ log r * r⁻¹ ^ 3 := by positivity
  have n4 : 0 ≤ log r * r⁻¹ ^ 4 := by positivity
  have k1 := mul_le_mul_of_nonneg_left y21 hK0
  have k2 := mul_le_mul_of_nonneg_left y32 hK0
  have k3 := mul_le_mul_of_nonneg_left y43 hK0
  have k4 := mul_le_mul_of_nonneg_left (yy 4) hK0
  have m1 := mul_nonneg hK0 n1
  have m2 := mul_nonneg hK0 n2
  have m3 := mul_nonneg hK0 n3
  have m4 := mul_nonneg hK0 n4
  have y22 := yy 2
  have y33 := yy 3
  have y44 := yy 4
  norm_num only at y32 y43 k2 k3
  refine ⟨?_, ?_, ?_, ?_⟩
  · have e : algP r - r = 2 * log r * r⁻¹ := by unfold algP; ring
    calc |u r 0 - r| = |(u r 0 - algP r) + (algP r - r)| := by rw [sub_add_sub_cancel]
      _ ≤ K * r⁻¹ ^ 2 + 2 * log r * r⁻¹ :=
          abs_add_le_of c1 (by rw [e, abs_of_nonneg (by positivity)])
      _ ≤ (100 * K + 10) * log r / r := by
          rw [div_eq_mul_inv]
          linarith
  · have e : algQ r + r⁻¹ = -(2 * log r * r⁻¹ ^ 3 + r⁻¹ ^ 3) := by unfold algQ; field_simp; ring
    calc |u r 1 + r⁻¹| = |(u r 1 - algQ r) + (algQ r + r⁻¹)| := by ring_nf
      _ ≤ K * (16 * r⁻¹ ^ 4) + (2 * log r * r⁻¹ ^ 3 + r⁻¹ ^ 3) :=
          abs_add_le_of c3 (by rw [e, abs_neg, abs_of_nonneg (by positivity)])
      _ ≤ (100 * K + 10) * log r / r ^ 3 := by
          rw [div_eq_mul_inv, ← inv_pow]
          linarith
  · have e : algP' r - 1 = 2 * r⁻¹ ^ 2 - 2 * log r * r⁻¹ ^ 2 := by unfold algP'; field_simp; ring
    calc |u' r 0 - 1| = |(u' r 0 - algP' r) + (algP' r - 1)| := by rw [sub_add_sub_cancel]
      _ ≤ K * (5 * r⁻¹ ^ 3) + (2 * r⁻¹ ^ 2 + 2 * log r * r⁻¹ ^ 2) := by
          refine abs_add_le_of c2 ?_
          rw [e]
          exact abs_sub_le_of (by rw [abs_of_nonneg (by positivity)])
            (by rw [abs_of_nonneg (by positivity)])
      _ ≤ (100 * K + 10) * log r / r ^ 2 := by
          rw [div_eq_mul_inv, ← inv_pow]
          linarith
  · have e : algQ' r - (r ^ 2)⁻¹ = 6 * log r * r⁻¹ ^ 4 + r⁻¹ ^ 4 := by
      unfold algQ'; field_simp; ring
    calc |u' r 1 - (r ^ 2)⁻¹| = |(u' r 1 - algQ' r) + (algQ' r - (r ^ 2)⁻¹)| := by
          rw [sub_add_sub_cancel]
      _ ≤ K * (80 * r⁻¹ ^ 4) + (6 * log r * r⁻¹ ^ 4 + r⁻¹ ^ 4) :=
          abs_add_le_of c4 (by rw [e, abs_of_nonneg (by positivity)])
      _ ≤ (100 * K + 10) * log r / r ^ 4 := by
          rw [div_eq_mul_inv, ← inv_pow]
          linarith

/-! ### Exponential building blocks (shared with H2) -/

/-- `s^{−9/2} = (√s)⁻¹⁹`. -/
theorem rpow_neg_nine_halves {s : ℝ} (hs : 0 < s) : s ^ (-(9 / 2 : ℝ)) = (√s)⁻¹ ^ 9 := by
  rw [← rpow_neg_half hs 9]; norm_num

/-- `r^a e^{c r}`. -/
noncomputable def fpow (c a r : ℝ) : ℝ := r ^ a * exp (c * r)

/-- The derivative of `r^a e^{cr}`, with `b = a − 1`. -/
theorem hasDerivAt_fpow (c : ℝ) {a b r : ℝ} (hab : a - 1 = b) (hr : 0 < r) :
    HasDerivAt (fpow c a) (a * fpow c b r + c * fpow c a r) r := by
  have h1 := Real.hasDerivAt_rpow_const (x := r) (p := a) (Or.inl hr.ne')
  have h2 := ((hasDerivAt_id r).const_mul c).exp
  refine (h1.mul h2).congr_deriv ?_
  rw [← hab]
  simp only [fpow, id, mul_one]
  ring

/-- `r^a e^{cr}` is continuous on `(R, ∞)` for `R ≥ 0`. -/
theorem continuousOn_fpow (c a : ℝ) {R : ℝ} (hR : 0 ≤ R) :
    ContinuousOn (fpow c a) (Ioi R) :=
  fun _ hr ↦ (hasDerivAt_fpow c rfl (lt_of_le_of_lt hR hr)).continuousAt.continuousWithinAt

/-- `q = r^{−1/2} E`. -/
noncomputable def expQ (c : ℝ) : ℝ → ℝ := fpow c (-(1 / 2))

/-- `q'`. -/
noncomputable def expQ' (c r : ℝ) : ℝ :=
  c * fpow c (-(1 / 2)) r - 1 / 2 * fpow c (-(3 / 2)) r

/-- `q''`. -/
noncomputable def expQ'' (c r : ℝ) : ℝ :=
  2 * fpow c (-(1 / 2)) r - c * fpow c (-(3 / 2)) r + 3 / 4 * fpow c (-(5 / 2)) r

/-- The derivative of `q = r^{−1/2} e^{cr}`. -/
theorem hasDerivAt_expQ (c : ℝ) {r : ℝ} (hr : 0 < r) : HasDerivAt (expQ c) (expQ' c r) r :=
  (hasDerivAt_fpow c (by norm_num : (-(1 / 2) : ℝ) - 1 = -(3 / 2)) hr).congr_deriv
    (by simp only [expQ']; ring)

/-- The second derivative of `q = r^{−1/2} e^{cr}`, for `c² = 2`. -/
theorem hasDerivAt_expQ' {c : ℝ} (hc : c ^ 2 = 2) {r : ℝ} (hr : 0 < r) :
    HasDerivAt (expQ' c) (expQ'' c r) r := by
  have h := ((hasDerivAt_fpow c (by norm_num : (-(1 / 2) : ℝ) - 1 = -(3 / 2)) hr).const_mul c).sub
    ((hasDerivAt_fpow c (by norm_num : (-(3 / 2) : ℝ) - 1 = -(5 / 2)) hr).const_mul (1 / 2))
  refine h.congr_deriv ?_
  simp only [expQ'']
  linear_combination fpow c (-(1 / 2)) r * hc

/-- `q''` is continuous on `(R, ∞)` for `R ≥ 0`. -/
theorem continuousOn_expQ'' (c : ℝ) {R : ℝ} (hR : 0 ≤ R) :
    ContinuousOn (expQ'' c) (Ioi R) :=
  ((continuousOn_const.mul (continuousOn_fpow c _ hR)).sub
    (continuousOn_const.mul (continuousOn_fpow c _ hR))).add
    (continuousOn_const.mul (continuousOn_fpow c _ hR))

/-- `c² = 2` gives `|c| ≤ 3/2`. -/
theorem abs_le_three_halves {c : ℝ} (hc : c ^ 2 = 2) : |c| ≤ 3 / 2 := by
  nlinarith [abs_nonneg c, sq_abs c]

/-- `|k a xⁿ| ≤ K xᵐ` for `0 < x ≤ 1`, `m ≤ n`, `|a| ≤ 3/2` and `|k| · 3/2 ≤ K`. -/
theorem abs_mono_le {x : ℝ} (hx0 : 0 < x) (hx1 : x ≤ 1) {a : ℝ} (ha : |a| ≤ 3 / 2) (k : ℝ)
    {m n : ℕ} (hmn : m ≤ n) (K : ℝ) (hK : |k| * 3 / 2 ≤ K) :
    |k * a * x ^ n| ≤ K * x ^ m := by
  rw [abs_mul, abs_mul, abs_of_pos (pow_pos hx0 n)]
  have h1 : x ^ n ≤ x ^ m := pow_le_pow_of_le_one hx0.le hx1 hmn
  have h2 : |k| * |a| ≤ K := by nlinarith [abs_nonneg k]
  have h3 : 0 ≤ |k| * |a| := by positivity
  calc |k| * |a| * x ^ n ≤ K * x ^ n := mul_le_mul_of_nonneg_right h2 (by positivity)
    _ ≤ K * x ^ m := mul_le_mul_of_nonneg_left h1 (h3.trans h2)

end GLSolvability.ModeOneInfinity
