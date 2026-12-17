/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GLSolvability.Proof.Profile.ProfileODE

/-!
# Solutions of the profile equation vanishing at the origin

Node V1 of `BLUEPRINT.md`, the converse half (Note (S1); Hervé–Hervé [9, Prop. 1]). Write
`v = w/r`. Then `w'' + w'/r − w/r² = r⁻² (r³ v')'`, so the profile equation (1.3) reads
`(r³ v')' = r² f` with `f = −(1 − w²) w`. If `w → 0` at `0`, then `r³ v' → 0` there (otherwise
`|w| ≳ 1/r`), hence `r³ v'(r) = ∫₀^r t² f`, `v'` is bounded, and `v = w/r` has a limit `α`.
Two solutions with the same limit agree near `0`, by a Gronwall-type argument for the
difference.

## Main results

* `GLSolvability.exists_tendsto_div_of_solvesProfileODE`
* `GLSolvability.eventuallyEq_of_solvesProfileODE`
-/

@[expose] public section

open Set Filter Topology MeasureTheory
open scoped NNReal

namespace GLSolvability

private theorem tendsto_right_id : Tendsto (fun r : ℝ => r) (𝓝[>] 0) (𝓝 0) :=
  continuousWithinAt_id

private theorem eventually_right_Ioo {a : ℝ} (ha : 0 < a) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), r ∈ Ioo 0 a := Ioo_mem_nhdsGT ha

private theorem exists_small_interval {a : ℝ} (ha : 0 < a) {P : ℝ → Prop}
    (hP : ∀ᶠ r in 𝓝[>] (0 : ℝ), P r) :
    ∃ b > 0, b ≤ a ∧ ∀ r ∈ Ioo 0 b, P r := by
  obtain ⟨b, hb, hsub⟩ :=
    (mem_nhdsGT_iff_exists_Ioo_subset' ha).mp hP
  exact ⟨min a b, lt_min ha hb, min_le_left _ _,
    fun r hr => hsub (Ioo_subset_Ioo_right (min_le_right _ _) hr)⟩

private theorem exists_limit_of_bounded_deriv {v d : ℝ → ℝ} {a L : ℝ} (ha : 0 < a)
    (hL : 0 ≤ L) (hd : ∀ r ∈ Ioo 0 a, HasDerivAt v (d r) r)
    (hb : ∀ r ∈ Ioo 0 a, |d r| ≤ L) :
    ∃ b : ℝ, Tendsto v (𝓝[>] 0) (𝓝 b) := by
  let C : ℝ≥0 := ⟨L, hL⟩
  have hl : LipschitzOnWith C v (Ioo 0 a) :=
    (convex_Ioo 0 a).lipschitzOnWith_of_nnnorm_deriv_le
      (fun r hr => (hd r hr).differentiableAt)
      (fun r hr => by
        apply NNReal.coe_le_coe.mp
        change ‖deriv v r‖ ≤ L
        simpa only [(hd r hr).deriv, Real.norm_eq_abs] using hb r hr)
  obtain ⟨V, hV, he⟩ := hl.extend_real
  exact ⟨V 0, (hV.continuous.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr'
    ((eventually_right_Ioo ha).mono fun _ hr => (he hr).symm)⟩

private theorem bound_interval_integral {g : ℝ → ℝ} {r C : ℝ} {n : ℕ} (hr : 0 < r)
    (hg : ContinuousOn g (Ioo 0 r)) (hb : ∀ t ∈ Ioo 0 r, |g t| ≤ C * t ^ n) :
    IntervalIntegrable g volume 0 r ∧
      |∫ t in 0..r, g t| ≤ C * r ^ (n + 1) / (n + 1) := by
  have hp : IntervalIntegrable (fun t : ℝ => C * t ^ n) volume 0 r :=
    (continuous_const.mul (continuous_id.pow n)).intervalIntegrable _ _
  have hm : ∀ᵐ t ∂volume.restrict (Ioo 0 r), ‖g t‖ ≤ C * t ^ n := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    simpa only [Real.norm_eq_abs] using hb t ht
  have hi : IntervalIntegrable g volume 0 r := by
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hr.le] at hp ⊢
    exact hp.mono' (hg.aestronglyMeasurable measurableSet_Ioo) hm
  refine ⟨hi, ?_⟩
  have hm' : ∀ᵐ t ∂volume, t ∈ Ioc 0 r → ‖g t‖ ≤ C * t ^ n := by
    rw [← ae_restrict_iff' measurableSet_Ioc, ← restrict_Ioo_eq_restrict_Ioc]
    exact hm
  have h := intervalIntegral.norm_integral_le_of_norm_le hr.le hm' hp
  rwa [Real.norm_eq_abs, intervalIntegral.integral_const_mul, integral_pow, zero_pow (by omega),
    sub_zero, ← mul_div_assoc] at h

private theorem flux_limit_nonpos {v B : ℝ → ℝ} {b a : ℝ} (ha : 0 < a)
    (hv : ∀ r ∈ Ioo 0 a, HasDerivAt v (B r / r ^ 3) r)
    (hB : Tendsto B (𝓝[>] 0) (𝓝 b))
    (h0 : Tendsto (fun r => r ^ 2 * v r) (𝓝[>] 0) (𝓝 0)) : b ≤ 0 := by
  by_contra! hb
  obtain ⟨c, hc, hca, hBc⟩ := exists_small_interval ha
    (hB.eventually (eventually_ge_nhds (half_lt_self hb)))
  let f (r : ℝ) := v r + (b / 4) * (r ^ 2)⁻¹
  have hd (r : ℝ) (hr : r ∈ Ioo 0 c) : HasDerivAt f ((B r - b / 2) / r ^ 3) r := by
    have hr₀ := hr.1.ne'
    have hpow : HasDerivAt (fun s : ℝ => s ^ 2) (2 * r) r := by
      simpa using hasDerivAt_pow 2 r
    have h := (hv r ⟨hr.1, hr.2.trans_le hca⟩).add
      ((hpow.inv (pow_ne_zero _ hr₀)).const_mul (b / 4))
    refine h.congr_deriv ?_
    field_simp
    ring
  have hmono : MonotoneOn f (Ioo 0 c) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ioo 0 c)
    · exact fun r hr => (hd r hr).continuousAt.continuousWithinAt
    · rw [isOpen_Ioo.interior_eq]
      exact fun r hr => (hd r hr).differentiableAt.differentiableWithinAt
    · rw [isOpen_Ioo.interior_eq]
      intro r hr
      rw [(hd r hr).deriv]
      exact div_nonneg (sub_nonneg.mpr (hBc r hr)) (by have := hr.1; positivity)
  let r₁ := c / 2
  have hr₁ : r₁ ∈ Ioo 0 c := ⟨half_pos hc, half_lt_self hc⟩
  have hh : ∀ᶠ r in 𝓝[>] (0 : ℝ), r ^ 2 * v r + b / 4 ≤ r ^ 2 * f r₁ := by
    filter_upwards [eventually_right_Ioo hr₁.1] with r hr
    have h := mul_le_mul_of_nonneg_left (hmono ⟨hr.1, hr.2.trans hr₁.2⟩ hr₁ hr.2.le)
      (sq_nonneg r)
    have he : r ^ 2 * f r = r ^ 2 * v r + b / 4 := by
      dsimp [f]
      field_simp [hr.1.ne']
    simpa only [he] using h
  have hleft := h0.add_const (b / 4)
  have hright := (tendsto_right_id.pow 2).mul_const (f r₁)
  have hbad := le_of_tendsto_of_tendsto hleft hright hh
  norm_num at hbad
  linarith

private theorem flux_eq_integral {v B g : ℝ → ℝ} {a C : ℝ} (ha : 0 < a) (hC : 0 ≤ C)
    (hv : ∀ r ∈ Ioo 0 a, HasDerivAt v (B r / r ^ 3) r)
    (hB : ∀ r ∈ Ioo 0 a, HasDerivAt B (r ^ 2 * g r) r)
    (h0 : Tendsto (fun r => r ^ 2 * v r) (𝓝[>] 0) (𝓝 0))
    (hg : ContinuousOn g (Ioo 0 a)) (hgb : ∀ r ∈ Ioo 0 a, |g r| ≤ C) :
    ∀ r ∈ Ioo 0 a, B r = ∫ t in 0..r, t ^ 2 * g t := by
  obtain ⟨b, hb⟩ := exists_limit_of_bounded_deriv ha (show 0 ≤ C * a ^ 2 by positivity) hB
    (fun r hr => by
      rw [abs_mul, abs_of_nonneg (sq_nonneg r)]
      calc
        _ ≤ r ^ 2 * C := mul_le_mul_of_nonneg_left (hgb r hr) (sq_nonneg r)
        _ ≤ a ^ 2 * C :=
          mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hr.1.le hr.2.le 2) hC
        _ = _ := mul_comm _ _)
  have hb₁ := flux_limit_nonpos ha hv hb h0
  have hb₂ : -b ≤ 0 := flux_limit_nonpos (v := fun r => -v r) (B := fun r => -B r)
    ha (fun r hr => by
      have h := (hv r hr).neg
      change HasDerivAt (fun s => -v s) (-(B r / r ^ 3)) r at h
      rwa [← neg_div] at h) hb.neg
    (by simpa only [mul_neg, neg_zero] using h0.neg)
  have hb₀ : b = 0 := le_antisymm hb₁ (by linarith)
  rw [hb₀] at hb
  intro r hr
  have hsub : Ioo 0 r ⊆ Ioo 0 a := Ioo_subset_Ioo_right hr.2.le
  have hi := (bound_interval_integral (n := 2) hr.1
    ((continuousOn_id.pow 2).mul (hg.mono hsub)) (C := C) (fun t ht => by
      change |t ^ 2 * g t| ≤ C * t ^ 2
      rw [abs_mul, abs_of_nonneg (sq_nonneg t), mul_comm C]
      exact mul_le_mul_of_nonneg_left (hgb t (hsub ht)) (sq_nonneg t))).1
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto hr.1
    (fun t ht => hB t (hsub ht)) hi hb
    (hB r hr).continuousAt.continuousWithinAt
  simpa only [sub_zero] using he.symm

private noncomputable def flux (w : ℝ → ℝ) (r : ℝ) : ℝ :=
  r ^ 2 * deriv w r - r * w r

private noncomputable def profileSource (w : ℝ → ℝ) (r : ℝ) : ℝ :=
  -(1 - w r ^ 2) * w r

private theorem hasDerivAt_div_self_of_profile {w : ℝ → ℝ} {a r : ℝ}
    (hw : SolvesProfileODE w (Ioo 0 a)) (hr : r ∈ Ioo 0 a) :
    HasDerivAt (fun t => w t / t) (flux w r / r ^ 3) r := by
  have hr₀ := hr.1.ne'
  have hd := (hw.1.contDiffAt (Ioo_mem_nhds hr.1 hr.2)).differentiableAt (by norm_num)
  have h := hd.hasDerivAt.div (hasDerivAt_id r) hr₀
  change HasDerivAt (fun t => w t / t) ((deriv w r * r - w r * 1) / r ^ 2) r at h
  refine h.congr_deriv ?_
  dsimp [flux]
  field_simp

private theorem hasDerivAt_flux_of_profile {w : ℝ → ℝ} {a r : ℝ}
    (hw : SolvesProfileODE w (Ioo 0 a)) (hr : r ∈ Ioo 0 a) :
    HasDerivAt (flux w) (r ^ 2 * profileSource w r) r := by
  have hr₀ := hr.1.ne'
  have hn := Ioo_mem_nhds hr.1 hr.2
  have hw₁ : ContDiffOn ℝ 1 (deriv w) (Ioo 0 a) :=
    hw.1.deriv_of_isOpen isOpen_Ioo (by norm_num)
  have h₁ := ((hw.1.contDiffAt hn).differentiableAt (by norm_num)).hasDerivAt
  have h₂ := ((hw₁.contDiffAt hn).differentiableAt (by norm_num)).hasDerivAt
  have h := ((hasDerivAt_pow 2 r).mul h₂).sub ((hasDerivAt_id r).mul h₁)
  change HasDerivAt (flux w)
    (((2 : ℝ) * r ^ (2 - 1) * deriv w r + r ^ 2 * deriv (deriv w) r) -
      (1 * w r + r * deriv w r)) r at h
  refine h.congr_deriv ?_
  have he := hw.2 r hr
  change deriv (deriv w) r + (1 / r) * deriv w r - (1 / r ^ 2) * w r +
    (1 - w r ^ 2) * w r = 0 at he
  dsimp [profileSource]
  field_simp at he
  norm_num
  linear_combination he

private theorem continuousOn_profileSource {w : ℝ → ℝ} {a : ℝ}
    (hw : SolvesProfileODE w (Ioo 0 a)) : ContinuousOn (profileSource w) (Ioo 0 a) :=
  (continuousOn_const.sub (hw.1.continuousOn.pow 2)).neg.mul hw.1.continuousOn

private theorem abs_profileSource_le {w : ℝ → ℝ} {r : ℝ} (h : |w r| ≤ 1) :
    |profileSource w r| ≤ |w r| := by
  have hsq : w r ^ 2 ≤ 1 := by
    simpa using (sq_le_sq.mpr (by simpa only [abs_one] using h) :
      w r ^ 2 ≤ (1 : ℝ) ^ 2)
  rw [profileSource, abs_mul, abs_neg, abs_of_nonneg (sub_nonneg.mpr hsq)]
  exact mul_le_of_le_one_left (abs_nonneg _) (sub_le_self _ (sq_nonneg _))

private theorem tendsto_mul_quotient {w : ℝ → ℝ} {α : ℝ}
    (h : Tendsto (fun r => w r / r) (𝓝[>] 0) (𝓝 α)) : Tendsto w (𝓝[>] 0) (𝓝 0) := by
  have ht := tendsto_right_id.mul h
  rw [zero_mul] at ht
  apply ht.congr'
  filter_upwards [eventually_right_Ioo (show (0 : ℝ) < 1 by norm_num)] with r hr
  exact mul_div_cancel₀ _ hr.1.ne'

private theorem tendsto_sq_mul_quotient {w : ℝ → ℝ}
    (h : Tendsto w (𝓝[>] 0) (𝓝 0)) :
    Tendsto (fun r => r ^ 2 * (w r / r)) (𝓝[>] 0) (𝓝 0) := by
  have ht := tendsto_right_id.mul h
  rw [mul_zero] at ht
  apply ht.congr'
  filter_upwards [eventually_right_Ioo (show (0 : ℝ) < 1 by norm_num)] with r hr
  field_simp [hr.1.ne']

private theorem abs_flux_div_le {g B : ℝ → ℝ} {r C : ℝ} {n : ℕ} (hr : 0 < r)
    (hg : ContinuousOn g (Ioo 0 r)) (hgb : ∀ t ∈ Ioo 0 r, |g t| ≤ C * t ^ n)
    (hB : B r = ∫ t in 0..r, t ^ 2 * g t) :
    |B r / r ^ 3| ≤ C * r ^ n / (n + 3) := by
  have hi := (bound_interval_integral (n := n + 2) hr
    ((continuousOn_id.pow 2).mul hg) (C := C) (fun t ht => by
      change |t ^ 2 * g t| ≤ C * t ^ (n + 2)
      rw [abs_mul, abs_of_nonneg (sq_nonneg t)]
      calc
        _ ≤ t ^ 2 * (C * t ^ n) := mul_le_mul_of_nonneg_left (hgb t ht) (sq_nonneg t)
        _ = _ := by rw [pow_add]; ring)).2
  rw [abs_div, abs_of_pos (pow_pos hr 3), hB]
  apply (div_le_iff₀ (pow_pos hr 3)).mpr
  calc
    _ ≤ C * r ^ (n + 2 + 1) / ((↑(n + 2) : ℝ) + 1) := hi
    _ = _ := by
      rw [show n + 2 + 1 = n + 3 by omega, pow_add, Nat.cast_add]
      ring

/-- **Solutions vanishing at the origin are regular** (blueprint V1, first half of the converse).
A solution on `(0, ε)` that tends to `0` at `0` has a limit `α` of `w(r)/r` at `0`, and `w'`
tends to the same limit. -/
theorem exists_tendsto_div_of_solvesProfileODE {w : ℝ → ℝ} {ε : ℝ} (hε : 0 < ε)
    (hw : SolvesProfileODE w (Ioo 0 ε)) (h0 : Tendsto w (𝓝[>] 0) (𝓝 0)) :
    ∃ α : ℝ, Tendsto (fun r ↦ w r / r) (𝓝[>] 0) (𝓝 α) ∧ Tendsto (deriv w) (𝓝[>] 0) (𝓝 α) := by
  obtain ⟨a, ha, haε, hwa⟩ := exists_small_interval hε
    (h0.abs.eventually (eventually_le_nhds (by norm_num : |(0 : ℝ)| < 1)))
  let v (r : ℝ) := w r / r
  let g := profileSource w
  let B := flux w
  have hwa' : SolvesProfileODE w (Ioo 0 a) := hw.mono (Ioo_subset_Ioo_right haε)
  have hg := continuousOn_profileSource hwa'
  have hgb (r : ℝ) (hr : r ∈ Ioo 0 a) : |g r| ≤ 1 :=
    (abs_profileSource_le (hwa r hr)).trans (hwa r hr)
  have hv (r : ℝ) (hr : r ∈ Ioo 0 a) : HasDerivAt v (B r / r ^ 3) r :=
    hasDerivAt_div_self_of_profile hwa' hr
  have hB := flux_eq_integral ha zero_le_one hv
    (fun r hr => hasDerivAt_flux_of_profile hwa' hr) (tendsto_sq_mul_quotient h0) hg hgb
  have hcontrol (r : ℝ) (hr : r ∈ Ioo 0 a) : |B r / r ^ 3| ≤ 1 / 3 := by
    simpa only [pow_zero, mul_one, Nat.cast_zero, zero_add] using
      abs_flux_div_le (n := 0) hr.1 (hg.mono (Ioo_subset_Ioo_right hr.2.le))
        (fun t ht => by simpa only [pow_zero, mul_one] using hgb t ⟨ht.1, ht.2.trans hr.2⟩)
        (hB r hr)
  obtain ⟨α, hα⟩ := exists_limit_of_bounded_deriv ha (by norm_num) hv hcontrol
  have hg₀ : Tendsto g (𝓝[>] 0) (𝓝 0) := by
    change Tendsto (fun r => -(1 - w r ^ 2) * w r) (𝓝[>] 0) (𝓝 0)
    simpa only [sub_zero, zero_pow (show (2 : ℕ) ≠ 0 by decide), mul_zero] using
      ((tendsto_const_nhds.sub (h0.pow 2)).neg.mul h0)
  have hv'₀ : Tendsto (fun r => B r / r ^ 3) (𝓝[>] 0) (𝓝 0) := by
    rw [tendsto_iff_norm_sub_tendsto_zero, Metric.tendsto_nhds]
    intro δ hδ
    obtain ⟨b, hb, hba, hgb'⟩ := exists_small_interval ha
      (hg₀.abs.eventually (eventually_le_nhds (show |(0 : ℝ)| < δ by simpa using hδ)))
    filter_upwards [eventually_right_Ioo hb] with r hr
    rw [sub_zero, Real.norm_eq_abs, Real.dist_eq, sub_zero, abs_abs]
    have h := abs_flux_div_le (n := 0) hr.1
      (hg.mono (Ioo_subset_Ioo_right (hr.2.le.trans hba)))
      (C := δ) (fun t ht => by
        simpa only [pow_zero, mul_one] using hgb' t ⟨ht.1, ht.2.trans hr.2⟩)
      (hB r ⟨hr.1, hr.2.trans_le hba⟩)
    simp only [pow_zero, mul_one, Nat.cast_zero, zero_add] at h
    linarith
  refine ⟨α, hα, ?_⟩
  have ht := hα.add (tendsto_right_id.mul hv'₀)
  simp only [zero_mul, add_zero] at ht
  apply ht.congr'
  filter_upwards [eventually_right_Ioo ha] with r hr
  have hr₀ := hr.1.ne'
  change w r / r + r * (flux w r / r ^ 3) = deriv w r
  dsimp [flux]
  field_simp
  ring

/-- **Uniqueness of solutions vanishing at the origin** (blueprint V1, second half of the
converse). Two solutions on `(0, ε)` with the same limit of `w(r)/r` at `0` agree near `0`. -/
theorem eventuallyEq_of_solvesProfileODE {w₁ w₂ : ℝ → ℝ} {ε α : ℝ} (hε : 0 < ε)
    (hw₁ : SolvesProfileODE w₁ (Ioo 0 ε)) (hw₂ : SolvesProfileODE w₂ (Ioo 0 ε))
    (h₁ : Tendsto (fun r ↦ w₁ r / r) (𝓝[>] 0) (𝓝 α))
    (h₂ : Tendsto (fun r ↦ w₂ r / r) (𝓝[>] 0) (𝓝 α)) :
    ∃ ε' > 0, EqOn w₁ w₂ (Ioo 0 ε') := by
  let v (r : ℝ) := w₁ r / r - w₂ r / r
  let B (r : ℝ) := flux w₁ r - flux w₂ r
  let g (r : ℝ) := profileSource w₁ r - profileSource w₂ r
  have hv₀ : Tendsto v (𝓝[>] 0) (𝓝 0) := by simpa only [sub_self] using h₁.sub h₂
  have hb₁ := (tendsto_mul_quotient h₁).abs.eventually
    (eventually_le_nhds (by norm_num : |(0 : ℝ)| < 1))
  have hb₂ := (tendsto_mul_quotient h₂).abs.eventually
    (eventually_le_nhds (by norm_num : |(0 : ℝ)| < 1))
  have hbv := hv₀.abs.eventually (eventually_le_nhds (by norm_num : |(0 : ℝ)| < 1))
  obtain ⟨a, ha, haε, hsmall⟩ :=
    exists_small_interval (lt_min hε zero_lt_one) (hb₁.and (hb₂.and hbv))
  have haε' := haε.trans (min_le_left ε 1)
  have ha₁ := haε.trans (min_le_right ε 1)
  have hw₁a := hw₁.mono (Ioo_subset_Ioo_right haε')
  have hw₂a := hw₂.mono (Ioo_subset_Ioo_right haε')
  have hv (r : ℝ) (hr : r ∈ Ioo 0 a) : HasDerivAt v (B r / r ^ 3) r := by
    rw [show B r / r ^ 3 = flux w₁ r / r ^ 3 - flux w₂ r / r ^ 3 from sub_div _ _ _]
    exact (hasDerivAt_div_self_of_profile hw₁a hr).sub (hasDerivAt_div_self_of_profile hw₂a hr)
  have hB (r : ℝ) (hr : r ∈ Ioo 0 a) : HasDerivAt B (r ^ 2 * g r) r := by
    rw [show r ^ 2 * g r = r ^ 2 * profileSource w₁ r - r ^ 2 * profileSource w₂ r from
      mul_sub _ _ _]
    exact (hasDerivAt_flux_of_profile hw₁a hr).sub (hasDerivAt_flux_of_profile hw₂a hr)
  have hg : ContinuousOn g (Ioo 0 a) :=
    (continuousOn_profileSource hw₁a).sub (continuousOn_profileSource hw₂a)
  have hgb (r : ℝ) (hr : r ∈ Ioo 0 a) : |g r| ≤ 2 := by
    obtain ⟨h₁r, h₂r, _⟩ := hsmall r hr
    have h := (abs_sub (profileSource w₁ r) (profileSource w₂ r)).trans
      (add_le_add ((abs_profileSource_le h₁r).trans h₁r) ((abs_profileSource_le h₂r).trans h₂r))
    change |profileSource w₁ r - profileSource w₂ r| ≤ 2
    linarith only [h]
  have h0 : Tendsto (fun r => r ^ 2 * v r) (𝓝[>] 0) (𝓝 0) := by
    simpa only [zero_pow (show (2 : ℕ) ≠ 0 by decide), zero_mul] using
      (tendsto_right_id.pow 2).mul hv₀
  have hflux := flux_eq_integral ha (by norm_num) hv hB h0 hg hgb
  have hgdiff (r : ℝ) (hr : r ∈ Ioo 0 a) : |g r| ≤ 4 * r * |v r| := by
    have hr₀ := hr.1.ne'
    have he : w₁ r - w₂ r = r * v r := by
      dsimp [v]
      field_simp
    have hg' : g r = (w₁ r - w₂ r) * (w₁ r ^ 2 + w₁ r * w₂ r + w₂ r ^ 2 - 1) := by
      dsimp [g, profileSource]
      ring
    obtain ⟨h₁r, h₂r, _⟩ := hsmall r hr
    have hsq₁ : |w₁ r ^ 2| ≤ 1 := by
      rw [abs_of_nonneg (sq_nonneg _)]
      simpa using (sq_le_sq.mpr (by simpa only [abs_one] using h₁r) :
        w₁ r ^ 2 ≤ (1 : ℝ) ^ 2)
    have hsq₂ : |w₂ r ^ 2| ≤ 1 := by
      rw [abs_of_nonneg (sq_nonneg _)]
      simpa using (sq_le_sq.mpr (by simpa only [abs_one] using h₂r) :
        w₂ r ^ 2 ≤ (1 : ℝ) ^ 2)
    have hmul : |w₁ r * w₂ r| ≤ 1 := by
      rw [abs_mul]
      simpa only [one_mul] using mul_le_mul h₁r h₂r (abs_nonneg _) zero_le_one
    have hcoef : |w₁ r ^ 2 + w₁ r * w₂ r + w₂ r ^ 2 - 1| ≤ 4 := by
      have h := (abs_sub (w₁ r ^ 2 + w₁ r * w₂ r + w₂ r ^ 2) 1).trans
        (add_le_add ((abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)) le_rfl)
      simp only [abs_one] at h
      linarith only [h, hsq₁, hsq₂, hmul]
    rw [hg', he, abs_mul, abs_mul, abs_of_pos hr.1]
    calc
      _ ≤ (r * |v r|) * 4 := mul_le_mul_of_nonneg_left hcoef (mul_nonneg hr.1.le (abs_nonneg _))
      _ = _ := by ring
  let q := a ^ 2 / 2
  have hq₀ : 0 ≤ q := by dsimp [q]; positivity
  have hq : q < 1 := by
    dsimp [q]
    have h : a ^ 2 ≤ 1 := (pow_le_pow_left₀ ha.le ha₁ 2).trans_eq (one_pow _)
    linarith only [h]
  have hstep {M : ℝ} (hM : 0 ≤ M) (hV : ∀ r ∈ Ioo 0 a, |v r| ≤ M) :
      ∀ r ∈ Ioo 0 a, |v r| ≤ q * M := by
    have hd (r : ℝ) (hr : r ∈ Ioo 0 a) : |B r / r ^ 3| ≤ M * r := by
      have hs : Ioo 0 r ⊆ Ioo 0 a := Ioo_subset_Ioo_right hr.2.le
      have h := abs_flux_div_le (n := 1) hr.1 (hg.mono hs)
        (C := 4 * M) (fun t ht => by
          calc
            _ ≤ 4 * t * |v t| := hgdiff t (hs ht)
            _ ≤ 4 * t * M :=
              mul_le_mul_of_nonneg_left (hV t (hs ht)) (by have := ht.1; positivity)
            _ = _ := by rw [pow_one]; ring)
        (hflux r hr)
      norm_num at h
      linarith only [h]
    intro r hr
    have hs : Ioo 0 r ⊆ Ioo 0 a := Ioo_subset_Ioo_right hr.2.le
    have hcB : ContinuousOn B (Ioo 0 r) :=
      fun t ht => (hB t (hs ht)).continuousAt.continuousWithinAt
    have hdir : ContinuousOn (fun t => B t / t ^ 3) (Ioo 0 r) :=
      hcB.div (continuousOn_id.pow 3) (fun t ht => pow_ne_zero _ ht.1.ne')
    have hi := bound_interval_integral (n := 1) hr.1 hdir (C := M) (fun t ht => by
      simpa only [pow_one] using hd t (hs ht))
    have he := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto hr.1
      (fun t ht => hv t (hs ht)) hi.1 hv₀ (hv r hr).continuousAt.continuousWithinAt
    rw [sub_zero] at he
    calc
      |v r| ≤ M * r ^ 2 / 2 := by
        simpa [he, show (1 : ℝ) + 1 = 2 by norm_num] using hi.2
      _ ≤ q * M := by
        dsimp [q]
        have hh := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr.1.le hr.2.le 2) hM
        linarith only [hh]
  have hiter (n : ℕ) : ∀ r ∈ Ioo 0 a, |v r| ≤ q ^ n := by
    induction n with
    | zero => simpa only [pow_zero] using fun r hr => (hsmall r hr).2.2
    | succ n ih =>
      simpa only [pow_succ, mul_comm (q ^ n) q] using hstep (pow_nonneg hq₀ n) ih
  refine ⟨a, ha, ?_⟩
  intro r hr
  have h := ge_of_tendsto (tendsto_pow_atTop_nhds_zero_of_lt_one hq₀ hq)
    (Eventually.of_forall fun n => hiter n r hr)
  have he : v r = 0 := abs_eq_zero.mp (le_antisymm h (abs_nonneg _))
  exact (div_left_inj' hr.1.ne').mp (sub_eq_zero.mp he)

end GLSolvability
