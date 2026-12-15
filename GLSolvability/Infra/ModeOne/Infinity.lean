/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
import GLSolvability.Infra.ModeOne.InfinityExponential
import GLSolvability.Infra.ModeOne.Translation

/-!
# The basis of mode one at infinity

Node T3 of `BLUEPRINT.md` (Lemma 3.6 of the paper, corrected). Near `∞` the mode-`1` system (3.9)
of type 1 is asymptotic to (3.15)–(3.16): the first component sees the Euler operator
`∂² + r⁻¹∂ − r⁻²` (kernel `r⁻¹`, `r`), the second a modified Bessel operator `∂² + r⁻¹∂ − 2`
(`r^{−1/2} e^{±√2 r}`). The four columns are
* `z₁₁ = (r⁻¹, −w'/w)` (T1, exact),
* `(r + O(r⁻¹ log r), −r⁻¹ + O(r⁻³ log r))`: the correction `2r⁻¹ log r` of the first component
  is forced by `E[r⁻¹ log r] = −2r⁻³` (erratum E-1),
* `(r^{−5/2} e^{√2 r}(1 + O(r⁻¹)), r^{−1/2} e^{√2 r}(1 + O(r⁻¹)))` and the same with `e^{−√2 r}`,
each with derivative bounds, built by Volterra perturbation (M2).

## Main results

* `GLSolvability.IsVortexProfile.exists_modeOne_infinity_basis`
-/

open Set Filter Topology Real

namespace GLSolvability

open ModeOneInfinity

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

variable {w : ℝ → ℝ}

/-- The growing column (`c = √2`). -/
private theorem exists_column_grow (hw : IsVortexProfile w) {R Cs : ℝ} (hR : 8 ≤ R) (hCs : 0 ≤ Cs)
    (hsharp : ∀ s, 1 ≤ s →
      |delta w s| ≤ Cs / s ^ 4 ∧ |deriv w s / w s - 1 / s ^ 3| ≤ Cs / s ^ 5)
    (hRC : 100 * Cs ≤ R ^ 2) :
    ∃ C : ℝ, ∃ u u' : ℝ → ℝ², IsModeSolution w 1 1 (Ioi R) 0 u u' ∧ ∀ r, R < r →
      |u r 0 - r ^ (-(5 / 2 : ℝ)) * exp (√2 * r)| ≤ C * (r ^ (-(7 / 2 : ℝ)) * exp (√2 * r)) ∧
      |u r 1 - r ^ (-(1 / 2 : ℝ)) * exp (√2 * r)| ≤ C * (r ^ (-(3 / 2 : ℝ)) * exp (√2 * r)) ∧
      |u' r 0 - √2 * (r ^ (-(5 / 2 : ℝ)) * exp (√2 * r))| ≤
        C * (r ^ (-(7 / 2 : ℝ)) * exp (√2 * r)) ∧
      |u' r 1 - √2 * (r ^ (-(1 / 2 : ℝ)) * exp (√2 * r))| ≤
        C * (r ^ (-(3 / 2 : ℝ)) * exp (√2 * r)) :=
  exists_column_exp hw (by simp) hR hCs hsharp hRC (eulerGreen_grow (by linarith))
    (expGreen_grow (by linarith))

/-- The decaying column (`c = −√2`). -/
private theorem exists_column_decay (hw : IsVortexProfile w) {R Cs : ℝ} (hR : 8 ≤ R) (hCs : 0 ≤ Cs)
    (hsharp : ∀ s, 1 ≤ s →
      |delta w s| ≤ Cs / s ^ 4 ∧ |deriv w s / w s - 1 / s ^ 3| ≤ Cs / s ^ 5)
    (hRC : 100 * Cs ≤ R ^ 2) :
    ∃ C : ℝ, ∃ u u' : ℝ → ℝ², IsModeSolution w 1 1 (Ioi R) 0 u u' ∧ ∀ r, R < r →
      |u r 0 - r ^ (-(5 / 2 : ℝ)) * exp (-(√2 * r))| ≤
        C * (r ^ (-(7 / 2 : ℝ)) * exp (-(√2 * r))) ∧
      |u r 1 - r ^ (-(1 / 2 : ℝ)) * exp (-(√2 * r))| ≤
        C * (r ^ (-(3 / 2 : ℝ)) * exp (-(√2 * r))) ∧
      |u' r 0 + √2 * (r ^ (-(5 / 2 : ℝ)) * exp (-(√2 * r)))| ≤
        C * (r ^ (-(7 / 2 : ℝ)) * exp (-(√2 * r))) ∧
      |u' r 1 + √2 * (r ^ (-(1 / 2 : ℝ)) * exp (-(√2 * r)))| ≤
        C * (r ^ (-(3 / 2 : ℝ)) * exp (-(√2 * r))) := by
  have hR1 : 1 ≤ R := by linarith
  have h1 : EulerGreen R (eulerOp true R) (eulerOp' true R)
      (fun s ↦ s ^ (-(7 / 2 : ℝ)) * exp (-√2 * s))
      (fun r ↦ 2 * (r ^ (-(7 / 2 : ℝ)) * exp (-√2 * r)))
      (fun r ↦ 4 * (r ^ (-(7 / 2 : ℝ)) * exp (-√2 * r))) := by
    simp only [neg_mul]
    refine (eulerGreen_decay hR1).mono (fun r hr ↦ ?_) (fun r hr ↦ ?_)
    · have : 0 ≤ r ^ (-(7 / 2 : ℝ)) * exp (-(√2 * r)) := by
        have : 0 < r := (by linarith : (0 : ℝ) < R).trans hr
        positivity
      linarith
    · have : 0 ≤ r ^ (-(7 / 2 : ℝ)) * exp (-(√2 * r)) := by
        have : 0 < r := (by linarith : (0 : ℝ) < R).trans hr
        positivity
      linarith
  have h2 : ExpGreen R (expTail R) (expTail' R) (fun s ↦ s ^ (-2 : ℝ) * exp (-√2 * s))
      (fun r ↦ r ^ (-1 : ℝ) * exp (-√2 * r)) (fun r ↦ 2 * (r ^ (-1 : ℝ) * exp (-√2 * r))) := by
    simp only [neg_mul]
    refine (expGreen_decay hR1).mono (fun r hr ↦ ?_) (fun r hr ↦ le_rfl)
    have : 0 ≤ r ^ (-1 : ℝ) * exp (-(√2 * r)) := by
      have : 0 < r := (by linarith : (0 : ℝ) < R).trans hr
      positivity
    linarith
  obtain ⟨C, u, u', hu, hb⟩ := exists_column_exp hw (c := -√2) (by simp) hR hCs hsharp hRC h1 h2
  refine ⟨C, u, u', hu, fun r hr ↦ ?_⟩
  have := hb r hr
  simp only [neg_mul, sub_neg_eq_add] at this
  exact this

/-! ### Independence -/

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

private theorem tendsto_rpow_neg_half_mul_exp :
    Tendsto (fun r : ℝ ↦ r ^ (-(1 / 2 : ℝ)) * exp (√2 * r)) atTop atTop := by
  refine (tendsto_exp_mul_div_rpow_atTop (1 / 2) √2 (by positivity)).congr' ?_
  filter_upwards [eventually_gt_atTop 0] with r hr
  rw [Real.rpow_neg hr.le]
  ring

private theorem abs_le_of_abs_sub_le {a b e : ℝ} (h : |a - b| ≤ e) : |a| ≤ |b| + e := by
  have := abs_sub_abs_le_abs_sub a b
  linarith

private theorem abs_ge_of_abs_sub_le {a b e : ℝ} (h : |a - b| ≤ e) : |b| - e ≤ |a| := by
  have := abs_sub_abs_le_abs_sub b a
  rw [abs_sub_comm] at this
  linarith

/-- **Paper Lemma 3.6, corrected** (blueprint T3): four solutions `u i` of (3.9) on `(0, ∞)`:
`u 0 = z₁₁` (T1), and for `r ≥ R₀` componentwise
`u 1 = (r + O(r⁻¹ log r), −r⁻¹ + O(r⁻³ log r))`,
`u 2 = (r^{−5/2} E + O(r^{−7/2} E), r^{−1/2} E + O(r^{−3/2} E))` with `E = e^{√2 r}`, and `u 3` the
same with `E = e^{−√2 r}`, with the corresponding derivative bounds; they are linearly independent
and span the solutions of (3.9) on `(0, ∞)`. -/
theorem IsVortexProfile.exists_modeOne_infinity_basis (hw : IsVortexProfile w) :
    ∃ u u' : Fin 4 → ℝ → ℝ², (∀ i, IsModeSolution w 1 1 (Ioi 0) 0 (u i) (u' i)) ∧
      u 0 = translationSol w ∧ u' 0 = translationSolDeriv w ∧
      (∃ R₀ ≥ (2 : ℝ), ∃ C : ℝ, ∀ r, R₀ ≤ r →
        (|u 1 r 0 - r| ≤ C * log r / r ∧ |u 1 r 1 + r⁻¹| ≤ C * log r / r ^ 3 ∧
          |u' 1 r 0 - 1| ≤ C * log r / r ^ 2 ∧ |u' 1 r 1 - (r ^ 2)⁻¹| ≤ C * log r / r ^ 4) ∧
        (|u 2 r 0 - r ^ (-(5 / 2 : ℝ)) * exp (√2 * r)| ≤
            C * (r ^ (-(7 / 2 : ℝ)) * exp (√2 * r)) ∧
          |u 2 r 1 - r ^ (-(1 / 2 : ℝ)) * exp (√2 * r)| ≤
            C * (r ^ (-(3 / 2 : ℝ)) * exp (√2 * r)) ∧
          |u' 2 r 0 - √2 * (r ^ (-(5 / 2 : ℝ)) * exp (√2 * r))| ≤
            C * (r ^ (-(7 / 2 : ℝ)) * exp (√2 * r)) ∧
          |u' 2 r 1 - √2 * (r ^ (-(1 / 2 : ℝ)) * exp (√2 * r))| ≤
            C * (r ^ (-(3 / 2 : ℝ)) * exp (√2 * r))) ∧
        (|u 3 r 0 - r ^ (-(5 / 2 : ℝ)) * exp (-(√2 * r))| ≤
            C * (r ^ (-(7 / 2 : ℝ)) * exp (-(√2 * r))) ∧
          |u 3 r 1 - r ^ (-(1 / 2 : ℝ)) * exp (-(√2 * r))| ≤
            C * (r ^ (-(3 / 2 : ℝ)) * exp (-(√2 * r))) ∧
          |u' 3 r 0 + √2 * (r ^ (-(5 / 2 : ℝ)) * exp (-(√2 * r)))| ≤
            C * (r ^ (-(7 / 2 : ℝ)) * exp (-(√2 * r))) ∧
          |u' 3 r 1 + √2 * (r ^ (-(1 / 2 : ℝ)) * exp (-(√2 * r)))| ≤
            C * (r ^ (-(3 / 2 : ℝ)) * exp (-(√2 * r))))) ∧
      (∀ c : Fin 4 → ℝ, EqOn (∑ i, c i • u i) 0 (Ioi 0) → c = 0) ∧
      ∀ v v' : ℝ → ℝ², IsModeSolution w 1 1 (Ioi 0) 0 v v' →
        ∃ c : Fin 4 → ℝ, EqOn v (∑ i, c i • u i) (Ioi 0) ∧ EqOn v' (∑ i, c i • u' i) (Ioi 0) := by
  obtain ⟨Cs₀, hCs₀⟩ := hw.exists_sharp_infinity
  set Cs := max Cs₀ 0 with hCsdef
  have hCs : 0 ≤ Cs := le_max_right _ _
  have hsharp : ∀ s, 1 ≤ s →
      |delta w s| ≤ Cs / s ^ 4 ∧ |deriv w s / w s - 1 / s ^ 3| ≤ Cs / s ^ 5 := by
    intro s hs
    obtain ⟨h1, h2, -⟩ := hCs₀ s hs
    have hs0 : 0 < s := by linarith
    exact ⟨h1.trans (by gcongr; exact le_max_left _ _),
      h2.trans (by gcongr; exact le_max_left _ _)⟩
  set R : ℝ := 8 + 100 * Cs with hRdef
  have hR : 8 ≤ R := by linarith
  have hRC : 100 * Cs ≤ R ^ 2 := by nlinarith
  have hR0 : 0 < R := by linarith
  obtain ⟨C₁, v₁, v₁', hv₁, hb₁⟩ := exists_column_alg hw hR hCs hsharp hRC
  obtain ⟨C₂, v₂, v₂', hv₂, hb₂⟩ := exists_column_grow hw hR hCs hsharp hRC
  obtain ⟨C₃, v₃, v₃', hv₃, hb₃⟩ := exists_column_decay hw hR hCs hsharp hRC
  have ext : ∀ {v v' : ℝ → ℝ²}, IsModeSolution w 1 1 (Ioi R) 0 v v' →
      ∃ z z' : ℝ → ℝ², IsModeSolution w 1 1 (Ioi 0) 0 z z' ∧ EqOn v z (Ioi R) ∧
        EqOn v' z' (Ioi R) :=
    fun hv ↦ hw.exists_isModeSolution_extend isOpen_Ioi ordConnected_Ioi subset_rfl
      continuousOn_const isOpen_Ioi ordConnected_Ioi (Ioi_subset_Ioi hR0.le) nonempty_Ioi hv
  obtain ⟨z₁, z₁', hz₁, e₁, e₁'⟩ := ext hv₁
  obtain ⟨z₂, z₂', hz₂, e₂, e₂'⟩ := ext hv₂
  obtain ⟨z₃, z₃', hz₃, e₃, e₃'⟩ := ext hv₃
  have hb₁' : ∀ r, R < r → |z₁ r 0 - r| ≤ C₁ * log r / r ∧ |z₁ r 1 + r⁻¹| ≤ C₁ * log r / r ^ 3 ∧
      |z₁' r 0 - 1| ≤ C₁ * log r / r ^ 2 ∧ |z₁' r 1 - (r ^ 2)⁻¹| ≤ C₁ * log r / r ^ 4 :=
    fun r hr ↦ by rw [← e₁ (show r ∈ Ioi R from hr), ← e₁' (show r ∈ Ioi R from hr)]; exact hb₁ r hr
  have hb₂' := fun r (hr : R < r) ↦ by
    have := hb₂ r hr
    rw [e₂ (show r ∈ Ioi R from hr), e₂' (show r ∈ Ioi R from hr)] at this
    exact this
  have hb₃' := fun r (hr : R < r) ↦ by
    have := hb₃ r hr
    rw [e₃ (show r ∈ Ioi R from hr), e₃' (show r ∈ Ioi R from hr)] at this
    exact this
  have hsol : ∀ i, IsModeSolution w 1 1 (Ioi 0) 0
      ((![translationSol w, z₁, z₂, z₃] : Fin 4 → ℝ → ℝ²) i)
      ((![translationSolDeriv w, z₁', z₂', z₃'] : Fin 4 → ℝ → ℝ²) i) := by
    intro i
    fin_cases i
    · exact hw.isModeSolution_translationSol
    · exact hz₁
    · exact hz₂
    · exact hz₃
  have hind : ∀ c : Fin 4 → ℝ,
      EqOn (∑ i, c i • (![translationSol w, z₁, z₂, z₃] : Fin 4 → ℝ → ℝ²) i) 0 (Ioi 0) →
        c = 0 := by
    intro c hc
    have hsum : ∀ r, 0 < r → ∀ j : Fin 2,
        c 0 * translationSol w r j + c 1 * z₁ r j + c 2 * z₂ r j + c 3 * z₃ r j = 0 := by
      intro r hr j
      have := congrArg (fun v : ℝ² ↦ v j) (hc (show r ∈ Ioi 0 from hr))
      simpa [Fin.sum_univ_four] using this
    have one_le : ∀ r, R < r → 1 ≤ r := fun r hr ↦ by linarith
    have rp1 : ∀ r, R < r → ∀ a : ℝ, 0 ≤ a → r ^ (-a) ≤ 1 := fun r hr a ha ↦
      Real.rpow_le_one_of_one_le_of_nonpos (one_le r hr) (by linarith)
    have ex1 : ∀ r, R < r → exp (-(√2 * r)) ≤ 1 := fun r hr ↦
      exp_le_one_iff.2 (by have := one_le r hr; nlinarith [Real.sqrt_nonneg 2])
    have bt0 : ∀ r, R < r → |translationSol w r 0| ≤ 1 := fun r hr ↦ by
      rw [translationSol_apply_zero, abs_of_pos (inv_pos.2 (hR0.trans hr))]
      exact inv_le_one_of_one_le₀ (one_le r hr)
    have bt1 : ∀ r, R < r → |translationSol w r 1| ≤ 1 := fun r hr ↦ by
      have hr0 := hR0.trans hr
      rw [translationSol_apply_one, abs_neg, abs_of_pos (hw.logDeriv_pos hr0)]
      have := hw.logDeriv_lt_inv hr0
      have : 1 / r ≤ 1 := by rw [div_le_one hr0]; exact one_le r hr
      linarith
    have bz1 : ∀ r, R < r → |z₁ r 1| ≤ 1 + |C₁| := fun r hr ↦ by
      have hr0 := hR0.trans hr
      have h := abs_le_of_abs_sub_le (a := z₁ r 1) (b := -r⁻¹) (e := C₁ * log r / r ^ 3)
        (by rw [sub_neg_eq_add]; exact (hb₁' r hr).2.1)
      rw [abs_neg, abs_of_pos (inv_pos.2 hr0)] at h
      have h1 : r⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le r hr)
      have h2 : log r / r ^ 3 ≤ 1 := by
        rw [div_le_one (by positivity)]
        have : r ^ 1 ≤ r ^ 3 := pow_le_pow_right₀ (one_le r hr) (by norm_num)
        linarith [log_le_self' hr0, pow_one r]
      have h3 : C₁ * log r / r ^ 3 ≤ |C₁| := by
        rw [mul_div_assoc]
        calc C₁ * (log r / r ^ 3) ≤ |C₁| * (log r / r ^ 3) :=
              mul_le_mul_of_nonneg_right (le_abs_self _)
                (div_nonneg (Real.log_nonneg (one_le r hr)) (by positivity))
          _ ≤ |C₁| * 1 := mul_le_mul_of_nonneg_left h2 (abs_nonneg _)
          _ = |C₁| := mul_one _
      linarith
    have bz3 : ∀ r, R < r → |z₃ r 1| ≤ 1 + |C₃| := fun r hr ↦ by
      have hr0 := hR0.trans hr
      have h := abs_le_of_abs_sub_le (hb₃' r hr).2.1
      have q1 : r ^ (-(1 / 2 : ℝ)) * exp (-(√2 * r)) ≤ 1 :=
        mul_le_one₀ (rp1 r hr _ (by norm_num)) (exp_pos _).le (ex1 r hr)
      have q2 : r ^ (-(3 / 2 : ℝ)) * exp (-(√2 * r)) ≤ 1 :=
        mul_le_one₀ (rp1 r hr _ (by norm_num)) (exp_pos _).le (ex1 r hr)
      have q0 : 0 ≤ r ^ (-(3 / 2 : ℝ)) * exp (-(√2 * r)) := by positivity
      rw [abs_of_pos (show 0 < r ^ (-(1 / 2 : ℝ)) * exp (-(√2 * r)) by positivity)] at h
      have : C₃ * (r ^ (-(3 / 2 : ℝ)) * exp (-(√2 * r))) ≤ |C₃| :=
        (mul_le_mul_of_nonneg_right (le_abs_self _) q0).trans
          (by simpa using mul_le_mul_of_nonneg_left q2 (abs_nonneg C₃))
      linarith
    have bz30 : ∀ r, R < r → |z₃ r 0| ≤ (1 + |C₃|) * (r ^ 2)⁻¹ := fun r hr ↦ by
      have hr0 := hR0.trans hr
      have h := abs_le_of_abs_sub_le (hb₃' r hr).1
      have hE := ex1 r hr
      have hE0 : 0 < exp (-(√2 * r)) := exp_pos _
      have q1 : r ^ (-(5 / 2 : ℝ)) ≤ r ^ (-2 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (one_le r hr) (by norm_num)
      have q2 : r ^ (-(7 / 2 : ℝ)) ≤ r ^ (-2 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (one_le r hr) (by norm_num)
      rw [rpow_neg_two hr0] at q1 q2
      have hp5 : 0 < r ^ (-(5 / 2 : ℝ)) := by positivity
      have hp7 : 0 < r ^ (-(7 / 2 : ℝ)) := by positivity
      rw [abs_of_pos (show 0 < r ^ (-(5 / 2 : ℝ)) * exp (-(√2 * r)) by positivity)] at h
      have s1 : r ^ (-(5 / 2 : ℝ)) * exp (-(√2 * r)) ≤ (r ^ 2)⁻¹ :=
        (mul_le_of_le_one_right hp5.le hE).trans q1
      have s2 : r ^ (-(7 / 2 : ℝ)) * exp (-(√2 * r)) ≤ (r ^ 2)⁻¹ :=
        (mul_le_of_le_one_right hp7.le hE).trans q2
      have s3 : C₃ * (r ^ (-(7 / 2 : ℝ)) * exp (-(√2 * r))) ≤ |C₃| * (r ^ 2)⁻¹ :=
        (mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)).trans
          (mul_le_mul_of_nonneg_left s2 (abs_nonneg _))
      linarith
    have gz2 : ∀ r, max R (2 * |C₂|) < r →
        r ^ (-(1 / 2 : ℝ)) * exp (√2 * r) / 2 ≤ |z₂ r 1| := fun r hr ↦ by
      have hrR : R < r := (le_max_left _ _).trans_lt hr
      have hrC : 2 * |C₂| < r := (le_max_right _ _).trans_lt hr
      have hr0 := hR0.trans hrR
      have h := abs_ge_of_abs_sub_le (hb₂' r hrR).2.1
      have hX : 0 < r ^ (-(1 / 2 : ℝ)) * exp (√2 * r) := by positivity
      rw [abs_of_pos hX] at h
      have e : r ^ (-(3 / 2 : ℝ)) * exp (√2 * r) = r⁻¹ * (r ^ (-(1 / 2 : ℝ)) * exp (√2 * r)) := by
        rw [← rpow_neg_one' r, ← mul_assoc,
          rpow_mul_rpow_of_add hr0 (show (-1 : ℝ) + -(1 / 2) = -(3 / 2) by norm_num)]
      rw [e] at h
      have h1 : C₂ * r⁻¹ ≤ 1 / 2 := by
        have : C₂ * r⁻¹ ≤ |C₂| * r⁻¹ :=
          mul_le_mul_of_nonneg_right (le_abs_self _) (inv_pos.2 hr0).le
        have : |C₂| * r⁻¹ ≤ 1 / 2 := by
          rw [← div_eq_mul_inv, div_le_iff₀ hr0]; linarith
        linarith
      nlinarith
    have gz1 : ∀ r, max R (2 * |C₁|) < r → r / 2 ≤ |z₁ r 0| := fun r hr ↦ by
      have hrR : R < r := (le_max_left _ _).trans_lt hr
      have hrC : 2 * |C₁| < r := (le_max_right _ _).trans_lt hr
      have hr0 := hR0.trans hrR
      have h := abs_ge_of_abs_sub_le (hb₁' r hrR).1
      rw [abs_of_pos hr0] at h
      have h2 : log r / r ≤ 1 := by
        rw [div_le_one hr0]; exact log_le_self' hr0
      have h3 : C₁ * log r / r ≤ |C₁| := by
        rw [mul_div_assoc]
        calc C₁ * (log r / r) ≤ |C₁| * (log r / r) :=
              mul_le_mul_of_nonneg_right (le_abs_self _)
                (div_nonneg (Real.log_nonneg (one_le r hrR)) hr0.le)
          _ ≤ |C₁| * 1 := mul_le_mul_of_nonneg_left h2 (abs_nonneg _)
          _ = |C₁| := mul_one _
      linarith
    -- the coefficient of the growing column vanishes
    have c2 : c 2 = 0 := by
      refine eq_zero_of_abs_mul_le tendsto_rpow_neg_half_mul_exp (R := max R (2 * |C₂|))
        (M := 2 * (|c 0| * 1 + |c 1| * (1 + |C₁|) + |c 3| * (1 + |C₃|))) fun r hr ↦ ?_
      have hrR : R < r := (le_max_left _ _).trans_lt hr
      have e := hsum r (hR0.trans hrR) 1
      have e' : c 2 * z₂ r 1 = -(c 0 * translationSol w r 1 + c 1 * z₁ r 1 + c 3 * z₃ r 1) := by
        linarith
      have hab : |c 2| * |z₂ r 1| ≤ |c 0| * 1 + |c 1| * (1 + |C₁|) + |c 3| * (1 + |C₃|) := by
        rw [← abs_mul, e', abs_neg]
        exact abs_add_le_of (abs_add_le_of (abs_mul_le_of le_rfl (bt1 r hrR))
          (abs_mul_le_of le_rfl (bz1 r hrR))) (abs_mul_le_of le_rfl (bz3 r hrR))
      have := mul_le_mul_of_nonneg_left (gz2 r hr) (abs_nonneg (c 2))
      linarith
    -- the coefficient of the algebraic column vanishes
    have c1 : c 1 = 0 := by
      refine eq_zero_of_abs_mul_le tendsto_id (R := max R (2 * |C₁|))
        (M := 2 * (|c 0| * 1 + |c 3| * (1 + |C₃|))) fun r hr ↦ ?_
      have hrR : R < r := (le_max_left _ _).trans_lt hr
      have hr0 := hR0.trans hrR
      have e := hsum r hr0 0
      rw [c2, zero_mul, add_zero] at e
      have e' : c 1 * z₁ r 0 = -(c 0 * translationSol w r 0 + c 3 * z₃ r 0) := by linarith
      have hz : |z₃ r 0| ≤ 1 + |C₃| := by
        refine (bz30 r hrR).trans ?_
        have : (r ^ 2)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ (one_le r hrR))
        nlinarith [abs_nonneg C₃]
      have hab : |c 1| * |z₁ r 0| ≤ |c 0| * 1 + |c 3| * (1 + |C₃|) := by
        rw [← abs_mul, e', abs_neg]
        exact abs_add_le_of (abs_mul_le_of le_rfl (bt0 r hrR)) (abs_mul_le_of le_rfl hz)
      have := mul_le_mul_of_nonneg_left (gz1 r hr) (abs_nonneg (c 1))
      simp only [id]
      linarith
    -- the coefficient of `z₁₁` vanishes
    have c0 : c 0 = 0 := by
      refine eq_zero_of_abs_mul_le tendsto_id (R := R) (M := |c 3| * (1 + |C₃|)) fun r hr ↦ ?_
      have hr0 := hR0.trans hr
      have e := hsum r hr0 0
      rw [c2, c1, zero_mul, zero_mul, add_zero, add_zero, translationSol_apply_zero] at e
      have e' : c 0 * r⁻¹ = -(c 3 * z₃ r 0) := by linarith
      have hab : |c 0| * r⁻¹ ≤ |c 3| * ((1 + |C₃|) * (r ^ 2)⁻¹) := by
        rw [← abs_of_pos (inv_pos.2 hr0), ← abs_mul, e', abs_neg]
        exact abs_mul_le_of le_rfl (bz30 r hr)
      have h2 := mul_le_mul_of_nonneg_right hab (by positivity : (0 : ℝ) ≤ r ^ 2)
      have l : |c 0| * r⁻¹ * r ^ 2 = |c 0| * r := by field_simp
      have l' : |c 3| * ((1 + |C₃|) * (r ^ 2)⁻¹) * r ^ 2 = |c 3| * (1 + |C₃|) := by field_simp
      simp only [id]
      linarith
    -- the coefficient of the decaying column vanishes
    have c3 : c 3 = 0 := by
      set r := R + |C₃| + 1 with hr
      have hrR : R < r := by have := abs_nonneg C₃; linarith
      have hr0 := hR0.trans hrR
      have e := hsum r hr0 0
      rw [c2, c1, c0, zero_mul, zero_mul, zero_mul, zero_add, zero_add, zero_add] at e
      have hz : z₃ r 0 ≠ 0 := by
        have h := abs_ge_of_abs_sub_le (hb₃' r hrR).1
        have hY : 0 < r ^ (-(5 / 2 : ℝ)) * exp (-(√2 * r)) := by positivity
        rw [abs_of_pos hY] at h
        have eY : r ^ (-(7 / 2 : ℝ)) * exp (-(√2 * r)) =
            r⁻¹ * (r ^ (-(5 / 2 : ℝ)) * exp (-(√2 * r))) := by
          rw [← rpow_neg_one' r, ← mul_assoc,
            rpow_mul_rpow_of_add hr0 (show (-1 : ℝ) + -(5 / 2) = -(7 / 2) by norm_num)]
        rw [eY] at h
        have h1 : C₃ * r⁻¹ < 1 := by
          have : C₃ * r⁻¹ ≤ |C₃| * r⁻¹ :=
            mul_le_mul_of_nonneg_right (le_abs_self _) (inv_pos.2 hr0).le
          have : |C₃| * r⁻¹ < 1 := by
            rw [← div_eq_mul_inv, div_lt_one hr0]; linarith
          linarith
        have : 0 < |z₃ r 0| := by nlinarith
        exact abs_pos.1 this
      exact (mul_eq_zero.1 e).resolve_right hz
    funext i
    fin_cases i
    · exact c0
    · exact c1
    · exact c2
    · exact c3
  refine ⟨![translationSol w, z₁, z₂, z₃], ![translationSolDeriv w, z₁', z₂', z₃'], hsol, rfl, rfl,
    ⟨R + 1, by linarith, max C₁ (max C₂ C₃), fun r hr ↦ ?_⟩, hind,
    fun v v' hv ↦ hw.exists_eqOn_sum_of_isModeSolution isOpen_Ioi ordConnected_Ioi subset_rfl
      hsol hind hv⟩
  have hrR : R < r := by linarith
  have hr0 : 0 < r := hR0.trans hrR
  have hL0 : 0 ≤ log r := Real.log_nonneg (by linarith)
  have hC₁ : C₁ ≤ max C₁ (max C₂ C₃) := le_max_left _ _
  have hC₂ : C₂ ≤ max C₁ (max C₂ C₃) := (le_max_left _ _).trans (le_max_right _ _)
  have hC₃ : C₃ ≤ max C₁ (max C₂ C₃) := (le_max_right _ _).trans (le_max_right _ _)
  have L : ∀ {a C C' X : ℝ}, a ≤ C * X → C ≤ C' → 0 ≤ X → a ≤ C' * X :=
    fun h hC hX ↦ h.trans (mul_le_mul_of_nonneg_right hC hX)
  have L' : ∀ {a C C' : ℝ} (n : ℕ), a ≤ C * log r / r ^ n → C ≤ C' → a ≤ C' * log r / r ^ n :=
    fun _ h hC ↦ h.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hC hL0)
      (by positivity))
  obtain ⟨a1, a2, a3, a4⟩ := hb₁' r hrR
  obtain ⟨b1, b2, b3, b4⟩ := hb₂' r hrR
  obtain ⟨d1, d2, d3, d4⟩ := hb₃' r hrR
  have p1 : 0 ≤ r ^ (-(7 / 2 : ℝ)) * exp (√2 * r) := by positivity
  have p2 : 0 ≤ r ^ (-(3 / 2 : ℝ)) * exp (√2 * r) := by positivity
  have p3 : 0 ≤ r ^ (-(7 / 2 : ℝ)) * exp (-(√2 * r)) := by positivity
  have p4 : 0 ≤ r ^ (-(3 / 2 : ℝ)) * exp (-(√2 * r)) := by positivity
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ⟨L b1 hC₂ p1, L b2 hC₂ p2, L b3 hC₂ p1, L b4 hC₂ p2⟩,
    ⟨L d1 hC₃ p3, L d2 hC₃ p4, L d3 hC₃ p3, L d4 hC₃ p4⟩⟩
  · simpa using L' 1 (by simpa using a1) hC₁
  · exact L' 3 a2 hC₁
  · exact L' 2 a3 hC₁
  · exact L' 4 a4 hC₁

end GLSolvability
