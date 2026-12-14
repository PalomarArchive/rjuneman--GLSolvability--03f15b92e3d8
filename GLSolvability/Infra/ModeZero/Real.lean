/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
import GLSolvability.Infra.Profile.Estimates

/-!
# Mode 0, real part

Node Z1 of `BLUEPRINT.md` ((2.4) of the paper). With the weight `p = w² r`, the real part of the
mode-`0` equation is `(p ψ')' = p f`, i.e. `ψ'' + (1/r + 2w'/w) ψ' = f` on `(0, ∞)`. The solution
`ψ(r) = ∫₀^r p(s)⁻¹ ∫₀^s p f` (`modeZeroRealSol`) satisfies, when `|f| ≤ A/r` on `(0, 2]` and
`|f| ≤ A/r²` on `[2, ∞)` (the bounds that `‖h‖_**` gives, G4):
`|ψ| ≤ C A r` on `(0, 1]` and `|ψ| ≤ C A (1 + log² r)` on `[1, ∞)`, with `C` depending only on
`w`.

## Main definitions

* `GLSolvability.modeZeroRealSol w f`

## Main results

* `GLSolvability.IsVortexProfile.hasDerivAt_modeZeroRealSol`
* `GLSolvability.IsVortexProfile.exists_modeZeroRealSol_bound`
-/

open Filter MeasureTheory Set Topology intervalIntegral

namespace GLSolvability

/-- The inner integral `P f (s) = ∫₀^s p f` with the weight `p(t) = w(t)² t`. -/
noncomputable def modeZeroFlux (w f : ℝ → ℝ) (s : ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..s, w t ^ 2 * t * f t

/-- The solution `ψ(r) = ∫₀^r p(s)⁻¹ ∫₀^s p f` of `(p ψ')' = p f`, `p = w² r` ((2.4) of the
paper). -/
noncomputable def modeZeroRealSol (w f : ℝ → ℝ) (r : ℝ) : ℝ :=
  ∫ s in (0 : ℝ)..r, (w s ^ 2 * s)⁻¹ * modeZeroFlux w f s

/-- A function continuous on `(0, ∞)` and bounded on `(0, 1]` is interval integrable on `[0, s]`
for every `s > 0`. -/
private theorem intervalIntegrable_zero_of_bounded {h : ℝ → ℝ} (hc : ContinuousOn h (Ioi 0)) {M : ℝ}
    (hM : ∀ t ∈ Ioc (0 : ℝ) 1, |h t| ≤ M) {s : ℝ} (hs : 0 < s) :
    IntervalIntegrable h volume 0 s := by
  have h01 : IntervalIntegrable h volume 0 1 := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
    refine ⟨(hc.mono Ioc_subset_Ioi_self).aestronglyMeasurable measurableSet_Ioc, ?_⟩
    refine HasFiniteIntegral.restrict_of_bounded M measure_Ioc_lt_top ?_
    exact ae_restrict_of_forall_mem measurableSet_Ioc fun t ht ↦ by
      simpa [Real.norm_eq_abs] using hM t ht
  have h1s : IntervalIntegrable h volume 1 s := by
    refine ContinuousOn.intervalIntegrable (hc.mono fun t ht ↦ ?_)
    exact lt_of_lt_of_le (lt_min one_pos hs) ht.1
  exact h01.trans h1s

/-- A bound `|x| ≤ A / s` with `s > 0` forces `A ≥ 0`. -/
private theorem nonneg_of_abs_le_div {A s x : ℝ} (hs : 0 < s) (h : |x| ≤ A / s) : 0 ≤ A := by
  by_contra hA
  have := div_neg_of_neg_of_pos (not_le.mp hA) hs
  linarith [abs_nonneg x]

variable {w f : ℝ → ℝ}

/-- `|∫₀^s p f| ≤ A w(s)² s` when `|f| ≤ A/t` on `(0, s]` (monotonicity of `w`). -/
private theorem abs_modeZeroFlux_le (hw : IsVortexProfile w) {A s : ℝ} (hs : 0 < s)
    (hA : ∀ t ∈ Ioc (0 : ℝ) s, |f t| ≤ A / t) :
    |modeZeroFlux w f s| ≤ A * w s ^ 2 * s := by
  have h := norm_integral_le_of_norm_le_const (a := 0) (b := s) (C := A * w s ^ 2)
    (f := fun t ↦ w t ^ 2 * t * f t) ?_
  · simpa [modeZeroFlux, Real.norm_eq_abs, abs_of_pos hs] using h
  intro t ht
  rw [uIoc_of_le hs.le] at ht
  have ht0 := ht.1
  have hwt := hw.pos ht0
  have hmono : w t ≤ w s :=
    hw.strictMonoOn.monotoneOn (mem_Ici.mpr ht0.le) (mem_Ici.mpr hs.le) ht.2
  have hA0 : 0 ≤ A := nonneg_of_abs_le_div hs (hA s ⟨hs, le_rfl⟩)
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (by positivity : 0 < w t ^ 2),
    abs_of_pos ht0]
  calc w t ^ 2 * t * |f t| ≤ w t ^ 2 * t * (A / t) := by gcongr; exact hA t ht
    _ = A * w t ^ 2 := by field_simp
    _ ≤ A * w s ^ 2 := by gcongr

/-- `|p(s)⁻¹ ∫₀^s p f| ≤ A` when `|f| ≤ A/t` on `(0, s]`. -/
private theorem abs_inv_mul_modeZeroFlux_le (hw : IsVortexProfile w) {A s : ℝ} (hs : 0 < s)
    (hA : ∀ t ∈ Ioc (0 : ℝ) s, |f t| ≤ A / t) :
    |(w s ^ 2 * s)⁻¹ * modeZeroFlux w f s| ≤ A := by
  have hws := hw.pos hs
  have h := abs_modeZeroFlux_le hw hs hA
  have hp : 0 < w s ^ 2 * s := by positivity
  rw [abs_mul, abs_inv, abs_of_pos hp, inv_mul_le_iff₀ hp]
  linarith

/-- FTC for the flux: `(∫₀^r p f)' = p f` at `r > 0`. -/
private theorem hasDerivAt_modeZeroFlux (hw : IsVortexProfile w)
    (hf : ContinuousOn f (Ioi 0)) {A : ℝ} (hA : ∀ r ∈ Ioc (0 : ℝ) 1, |f r| ≤ A / r) {r : ℝ}
    (hr : 0 < r) :
    HasDerivAt (modeZeroFlux w f) (w r ^ 2 * r * f r) r := by
  have hcw : ContinuousOn w (Ioi 0) := fun x hx ↦ (hw.continuousAt hx).continuousWithinAt
  have hg : ContinuousOn (fun t ↦ w t ^ 2 * t * f t) (Ioi 0) :=
    ((hcw.pow 2).mul continuousOn_id).mul hf
  have hA0 : 0 ≤ A := nonneg_of_abs_le_div one_pos (hA 1 ⟨one_pos, le_rfl⟩)
  have hgb : ∀ t ∈ Ioc (0 : ℝ) 1, |w t ^ 2 * t * f t| ≤ A := by
    intro t ht
    have ht0 := ht.1
    have hwt := hw.pos ht0
    have hw1 := hw.lt_one ht0
    rw [abs_mul, abs_mul, abs_of_pos (by positivity : 0 < w t ^ 2), abs_of_pos ht0]
    calc w t ^ 2 * t * |f t| ≤ w t ^ 2 * t * (A / t) := by gcongr; exact hA t ht
      _ = w t ^ 2 * A := by field_simp
      _ ≤ 1 * A := by gcongr; nlinarith
      _ = A := one_mul A
  exact integral_hasDerivAt_right (intervalIntegrable_zero_of_bounded hg hgb hr)
    (hg.stronglyMeasurableAtFilter isOpen_Ioi r hr) (hg.continuousAt (Ioi_mem_nhds hr))

/-- **`modeZeroRealSol` solves the mode-`0` real equation** (blueprint Z1): if `f` is continuous
on `(0, ∞)` with `|f| ≤ A/r` on `(0, 1]`, then on `(0, ∞)`, `ψ' = p⁻¹ ∫₀^r p f` and
`(p⁻¹ ∫₀^r p f)' = f − (1/r + 2w'/w) p⁻¹ ∫₀^r p f`, i.e. `ψ'' + (1/r + 2w'/w) ψ' = f`. -/
theorem IsVortexProfile.hasDerivAt_modeZeroRealSol {w f : ℝ → ℝ} (hw : IsVortexProfile w)
    (hf : ContinuousOn f (Ioi 0)) {A : ℝ} (hA : ∀ r ∈ Ioc (0 : ℝ) 1, |f r| ≤ A / r) {r : ℝ}
    (hr : 0 < r) :
    HasDerivAt (modeZeroRealSol w f) ((w r ^ 2 * r)⁻¹ * modeZeroFlux w f r) r ∧
      HasDerivAt (fun s ↦ (w s ^ 2 * s)⁻¹ * modeZeroFlux w f s)
        (f r - (r⁻¹ + 2 * (deriv w r / w r)) * ((w r ^ 2 * r)⁻¹ * modeZeroFlux w f r)) r := by
  have hq : ∀ x, 0 < x → HasDerivAt (fun s ↦ (w s ^ 2 * s)⁻¹ * modeZeroFlux w f s)
      (f x - (x⁻¹ + 2 * (deriv w x / w x)) * ((w x ^ 2 * x)⁻¹ * modeZeroFlux w f x)) x := by
    intro x hx
    have hwx := hw.pos hx
    have hp : HasDerivAt (fun s ↦ w s ^ 2 * s) (2 * w x * deriv w x * x + w x ^ 2) x := by
      refine (((hw.hasDerivAt hx).pow 2).mul (hasDerivAt_id' x)).congr_deriv ?_
      norm_num [Pi.pow_apply]
    have hpx : w x ^ 2 * x ≠ 0 := by positivity
    refine ((hp.inv hpx).mul (hasDerivAt_modeZeroFlux hw hf hA hx)).congr_deriv ?_
    have hx' := hx.ne'
    have hwx' := hwx.ne'
    simp only [Pi.inv_apply]
    field_simp
    ring
  have hqc : ContinuousOn (fun s ↦ (w s ^ 2 * s)⁻¹ * modeZeroFlux w f s) (Ioi 0) :=
    fun x hx ↦ (hq x hx).continuousAt.continuousWithinAt
  have hqb : ∀ s ∈ Ioc (0 : ℝ) 1, |(w s ^ 2 * s)⁻¹ * modeZeroFlux w f s| ≤ A := fun s hs ↦
    abs_inv_mul_modeZeroFlux_le hw hs.1 fun t ht ↦ hA t ⟨ht.1, ht.2.trans hs.2⟩
  exact ⟨integral_hasDerivAt_right (intervalIntegrable_zero_of_bounded hqc hqb hr)
    (hqc.stronglyMeasurableAtFilter isOpen_Ioi r hr) (hqc.continuousAt (Ioi_mem_nhds hr)),
    hq r hr⟩

/-- **Bounds for the mode-`0` real part** (blueprint Z1, (2.4) of the paper): there is `C`,
depending only on `w`, such that if `f` is continuous on `(0, ∞)` with `|f| ≤ A/r` on `(0, 2]`
and `|f| ≤ A/r²` on `[2, ∞)`, then `|ψ| ≤ C A r` on `(0, 1]` and `|ψ| ≤ C A (1 + log² r)` on
`[1, ∞)`. -/
theorem IsVortexProfile.exists_modeZeroRealSol_bound {w : ℝ → ℝ} (hw : IsVortexProfile w) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (f : ℝ → ℝ) (A : ℝ), ContinuousOn f (Ioi 0) →
      (∀ r ∈ Ioc (0 : ℝ) 2, |f r| ≤ A / r) → (∀ r, 2 ≤ r → |f r| ≤ A / r ^ 2) →
      (∀ r ∈ Ioc (0 : ℝ) 1, |modeZeroRealSol w f r| ≤ C * A * r) ∧
        ∀ r, 1 ≤ r → |modeZeroRealSol w f r| ≤ C * A * (1 + Real.log r ^ 2) := by
  have hw1 := hw.pos one_pos
  set k : ℝ := (w 1 ^ 2)⁻¹ with hk
  have hk0 : 0 < k := by positivity
  refine ⟨1 + 2 * k, by positivity, fun f A hf h2 hinf ↦ ?_⟩
  have hA0 : 0 ≤ A := nonneg_of_abs_le_div one_pos (h2 1 ⟨one_pos, one_le_two⟩)
  have hA1 : ∀ r ∈ Ioc (0 : ℝ) 1, |f r| ≤ A / r := fun r hr ↦ h2 r ⟨hr.1, hr.2.trans one_le_two⟩
  -- `|ψ| ≤ A r` on `(0, 1]`
  have hsmall : ∀ r ∈ Ioc (0 : ℝ) 1, |modeZeroRealSol w f r| ≤ A * r := by
    intro r hr
    have h := norm_integral_le_of_norm_le_const (a := 0) (b := r) (C := A)
      (f := fun s ↦ (w s ^ 2 * s)⁻¹ * modeZeroFlux w f s) ?_
    · simpa [modeZeroRealSol, Real.norm_eq_abs, abs_of_pos hr.1] using h
    intro s hs
    rw [uIoc_of_le hr.1.le] at hs
    rw [Real.norm_eq_abs]
    exact abs_inv_mul_modeZeroFlux_le hw hs.1 fun t ht ↦
      hA1 t ⟨ht.1, ht.2.trans (hs.2.trans hr.2)⟩
  refine ⟨fun r hr ↦ (hsmall r hr).trans ?_, fun r hr ↦ ?_⟩
  · have := hr.1.le
    nlinarith [mul_nonneg (mul_nonneg hA0 hk0.le) this]
  have hr0 : 0 < r := lt_of_lt_of_le one_pos hr
  -- `|∫₀^s p f| ≤ A (1 + 2 log s)` for `s ≥ 1`
  have hFb : ∀ s, 1 ≤ s → |modeZeroFlux w f s| ≤ A * (1 + 2 * Real.log s) := by
    intro s hs
    have h := image_norm_le_of_norm_deriv_right_le_deriv_boundary' (a := 1) (b := s)
      (f := modeZeroFlux w f) (f' := fun x ↦ w x ^ 2 * x * f x)
      (B := fun x ↦ A * (1 + 2 * Real.log x)) (B' := fun x ↦ A * (2 * x⁻¹))
      (fun x hx ↦ (hasDerivAt_modeZeroFlux hw hf hA1
        (lt_of_lt_of_le one_pos hx.1)).continuousAt.continuousWithinAt)
      (fun x hx ↦ (hasDerivAt_modeZeroFlux hw hf hA1
        (lt_of_lt_of_le one_pos hx.1)).hasDerivWithinAt) ?_
      (fun x hx ↦ (continuousAt_const.mul (continuousAt_const.add (continuousAt_const.mul
        (Real.continuousAt_log (lt_of_lt_of_le one_pos hx.1).ne')))).continuousWithinAt)
      (fun x hx ↦ ((((Real.hasDerivAt_log (lt_of_lt_of_le one_pos hx.1).ne').const_mul
        2).const_add 1).const_mul A).hasDerivWithinAt) ?_ ⟨hs, le_rfl⟩
    · simpa [Real.norm_eq_abs] using h
    · have := abs_modeZeroFlux_le hw one_pos fun t ht ↦ hA1 t ht
      have hw1' := hw.lt_one one_pos
      have hw2 : w 1 ^ 2 ≤ 1 := by nlinarith
      rw [Real.norm_eq_abs, Real.log_one]
      nlinarith [mul_le_mul_of_nonneg_left hw2 hA0]
    · intro x hx
      have hx0 : 0 < x := lt_of_lt_of_le one_pos hx.1
      have hwx := hw.pos hx0
      have hwx1 := hw.lt_one hx0
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (by positivity : 0 < w x ^ 2),
        abs_of_pos hx0]
      rcases le_total x 2 with hx2 | hx2
      · calc w x ^ 2 * x * |f x| ≤ w x ^ 2 * x * (A / x) := by
              gcongr; exact h2 x ⟨hx0, hx2⟩
          _ = w x ^ 2 * A := by field_simp
          _ ≤ 1 * A := by gcongr; nlinarith
          _ ≤ A * (2 * x⁻¹) := by
              rw [one_mul, ← div_eq_mul_inv, mul_div_assoc']
              rw [le_div_iff₀ hx0]
              nlinarith
      · calc w x ^ 2 * x * |f x| ≤ w x ^ 2 * x * (A / x ^ 2) := by
              gcongr; exact hinf x hx2
          _ = w x ^ 2 * (A * x⁻¹) := by field_simp
          _ ≤ 1 * (A * x⁻¹) := by gcongr; nlinarith
          _ ≤ A * (2 * x⁻¹) := by
              have : 0 ≤ A * x⁻¹ := by positivity
              nlinarith
  -- `|p⁻¹ ∫₀^s p f| ≤ A k (1 + 2 log s)/s` for `s ≥ 1`
  have hqb : ∀ s, 1 ≤ s → |(w s ^ 2 * s)⁻¹ * modeZeroFlux w f s| ≤
      A * k * (s⁻¹ + 2 * Real.log s * s⁻¹) := by
    intro s hs
    have hs0 : 0 < s := lt_of_lt_of_le one_pos hs
    have hws := hw.pos hs0
    have hmono : w 1 ≤ w s :=
      hw.strictMonoOn.monotoneOn (mem_Ici.mpr zero_le_one) (mem_Ici.mpr hs0.le) hs
    have hlog : 0 ≤ Real.log s := Real.log_nonneg hs
    have hp : 0 < w s ^ 2 * s := by positivity
    rw [abs_mul, abs_inv, abs_of_pos hp]
    calc (w s ^ 2 * s)⁻¹ * |modeZeroFlux w f s| ≤ (w 1 ^ 2 * s)⁻¹ * (A * (1 + 2 * Real.log s)) := by
          refine mul_le_mul (inv_anti₀ (by positivity) ?_) (hFb s hs) (abs_nonneg _)
            (by positivity)
          gcongr
      _ = A * k * (s⁻¹ + 2 * Real.log s * s⁻¹) := by
          rw [hk]; field_simp
  -- comparison for `ψ` on `[1, r]`
  have h := image_norm_le_of_norm_deriv_right_le_deriv_boundary' (a := 1) (b := r)
    (f := modeZeroRealSol w f) (f' := fun s ↦ (w s ^ 2 * s)⁻¹ * modeZeroFlux w f s)
    (B := fun x ↦ A + A * k * (Real.log x + Real.log x ^ 2))
    (B' := fun x ↦ A * k * (x⁻¹ + 2 * Real.log x * x⁻¹))
    (fun x hx ↦ (IsVortexProfile.hasDerivAt_modeZeroRealSol hw hf hA1
      (lt_of_lt_of_le one_pos hx.1)).1.continuousAt.continuousWithinAt)
    (fun x hx ↦ (IsVortexProfile.hasDerivAt_modeZeroRealSol hw hf hA1
      (lt_of_lt_of_le one_pos hx.1)).1.hasDerivWithinAt) ?_
    (fun x hx ↦ (continuousAt_const.add (continuousAt_const.mul
      ((Real.continuousAt_log (lt_of_lt_of_le one_pos hx.1).ne').add
        ((Real.continuousAt_log (lt_of_lt_of_le one_pos hx.1).ne').pow 2)))).continuousWithinAt)
    (fun x hx ↦ by
      have hx0 : x ≠ 0 := (lt_of_lt_of_le one_pos hx.1).ne'
      have hl := Real.hasDerivAt_log hx0
      have := ((hl.add (hl.pow 2)).const_mul (A * k)).const_add A
      refine (this.congr_deriv ?_).hasDerivWithinAt
      simp only [Nat.cast_ofNat]
      ring)
    (fun x hx ↦ by
      rw [Real.norm_eq_abs]
      exact hqb x hx.1) ⟨hr, le_rfl⟩
  · rw [Real.norm_eq_abs] at h
    have hL : 0 ≤ Real.log r := Real.log_nonneg hr
    have h7 : 0 ≤ 2 - Real.log r + Real.log r ^ 2 := by nlinarith [sq_nonneg (Real.log r - 1 / 2)]
    refine h.trans ?_
    nlinarith [mul_nonneg hA0 (sq_nonneg (Real.log r)), mul_nonneg (mul_nonneg hA0 hk0.le) h7]
  · rw [Real.norm_eq_abs]
    simp only [Real.log_one, add_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, mul_zero]
    simpa using hsmall 1 ⟨one_pos, le_rfl⟩

end GLSolvability
