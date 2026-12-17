/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GLSolvability.Preliminaries.Analysis.ODE.Volterra
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Global existence for globally Lipschitz fields on a half-line

If `F : ℝ → E → E` is continuous on `[t₀, ∞) × E`, each `F t` (`t ≥ t₀`) is `K`-Lipschitz, and
`‖F t 0‖ ≤ M`, then `Y' = F(t, Y)` has a solution on all of `[t₀, ∞)` with any initial value. This
is the weighted contraction principle (blueprint M2 (a)) on `I = [t₀, ∞)` with the weight
`exp(2K'(t − t₀))`, applied to `Φ(Y)(t) = Y₀ + ∫_{t₀}^t F(max t₀ s, Y(max t₀ s)) ds`; clamping
both arguments makes the integrand continuous on `ℝ`, so `Φ(Y)` has a two-sided derivative
everywhere.

Mathlib's Picard–Lindelöf theorem gives only short intervals for fields of linear growth, so it
would need gluing; uniqueness is Mathlib's `ODE_solution_unique_of_mem_Icc_right`.

Used by blueprint V3 (the shooting family for the truncated profile equation).

## Main results

* `exists_hasDerivWithinAt_Ici_of_lipschitzWith`
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped NNReal Topology

private theorem continuousOn_of_weighted_limit {E : Type*} [NormedAddCommGroup E]
    {t₀ : ℝ} {w : ℝ → ℝ} (hw : Monotone w) (hw₀ : ∀ t, 0 < w t)
    {u : ℕ → ℝ → E} {v : ℝ → E} (hu : ∀ n, ContinuousOn (u n) (Ici t₀))
    (hv : ∀ ε > 0, ∀ᶠ n in atTop, ∀ t ∈ Ici t₀, ‖u n t - v t‖ ≤ ε * w t) :
    ContinuousOn v (Ici t₀) := by
  intro t ht
  let T := t + 1
  have htT : t < T := lt_add_one t
  have hlim : TendstoUniformlyOn u v atTop (Icc t₀ T) := by
    refine Metric.tendstoUniformlyOn_iff.mpr fun ε hε ↦ ?_
    have hpos : 0 < ε / (2 * w T) := div_pos hε (mul_pos two_pos (hw₀ T))
    filter_upwards [hv _ hpos] with n hn s hs
    rw [dist_eq_norm, norm_sub_rev]
    calc
      _ ≤ (ε / (2 * w T)) * w s := hn s hs.1
      _ ≤ (ε / (2 * w T)) * w T := mul_le_mul_of_nonneg_left (hw hs.2) hpos.le
      _ = ε / 2 := by field_simp [(hw₀ T).ne']
      _ < ε := half_lt_self hε
  have hc := hlim.continuousOn (Frequently.of_forall fun n ↦ (hu n).mono Icc_subset_Ici_self)
  apply (hc t ⟨ht, htT.le⟩).mono_of_mem_nhdsWithin
  have he : Ici t₀ ∩ Iio T ⊆ Icc t₀ T := fun _ h ↦ ⟨h.1, h.2.le⟩
  exact mem_of_superset (inter_mem_nhdsWithin _ (Iio_mem_nhds htT)) (by
    simpa only [inter_comm] using he)

/-- **Global existence on a half-line for globally Lipschitz fields.** If `F` is continuous on
`[t₀, ∞) × E`, each `F t` with `t ≥ t₀` is `K`-Lipschitz and `‖F t 0‖ ≤ M`, then for every `Y₀`
there is `Y`, continuous on `[t₀, ∞)`, with `Y t₀ = Y₀`, a right derivative `F t (Y t)` at every
`t ≥ t₀`, and a derivative `F t (Y t)` at every `t > t₀`. -/
theorem exists_hasDerivWithinAt_Ici_of_lipschitzWith {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {F : ℝ → E → E} {t₀ : ℝ} {K : ℝ≥0} {M : ℝ}
    (hF : ContinuousOn (Function.uncurry F) (Ici t₀ ×ˢ univ))
    (hK : ∀ t ≥ t₀, LipschitzWith K (F t)) (hM : ∀ t ≥ t₀, ‖F t 0‖ ≤ M) (Y₀ : E) :
    ∃ Y : ℝ → E, Y t₀ = Y₀ ∧ ContinuousOn Y (Ici t₀) ∧
      (∀ t ≥ t₀, HasDerivWithinAt Y (F t (Y t)) (Ici t) t) ∧
      ∀ t > t₀, HasDerivAt Y (F t (Y t)) t := by
  let κ : ℝ := (K : ℝ) + 1
  let M₀ := max M 0
  let B := M₀ / (2 * κ)
  let R := 2 * ‖Y₀‖ + 2 * B + 1
  let w (t : ℝ) := Real.exp (2 * κ * (t - t₀))
  let C := {Y : ℝ → E | ContinuousOn Y (Ici t₀)}
  let f (Y : ℝ → E) (s : ℝ) := F (max t₀ s) (Y (max t₀ s))
  let Φ (Y : ℝ → E) (t : ℝ) := Y₀ + ∫ s in t₀..t, f Y s
  have hκ : 0 < κ := by dsimp [κ]; positivity
  have hM₀ : 0 ≤ M₀ := le_max_right ..
  have hB : 0 ≤ B := div_nonneg hM₀ (by positivity)
  have hR : 0 ≤ R := by dsimp [R]; positivity
  have hw₀ (t : ℝ) : 0 < w t := Real.exp_pos _
  have hw₁ {t : ℝ} (ht : t₀ ≤ t) : 1 ≤ w t :=
    Real.one_le_exp_iff.mpr (mul_nonneg (by positivity) (sub_nonneg.mpr ht))
  have hwm : Monotone w := fun s t hst ↦ Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_left (sub_le_sub_right hst t₀) (by positivity))
  have hwc : Continuous w := Real.continuous_exp.comp
    (continuous_const.mul (continuous_id.sub continuous_const))
  have hf (Y : ℝ → E) (hY : Y ∈ C) : Continuous (f Y) := by
    have hc : Continuous (fun s : ℝ ↦ max t₀ s) := continuous_const.max continuous_id
    have hYc := hY.comp_continuous hc (fun s ↦ le_max_left t₀ s)
    exact hF.comp_continuous (hc.prodMk hYc) (fun s ↦ ⟨le_max_left t₀ s, mem_univ _⟩)
  have hΦ' (Y : ℝ → E) (hY : Y ∈ C) (t : ℝ) : HasDerivAt (Φ Y) (f Y t) t := by
    have hc := hf Y hY
    exact (intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable t₀ t)
      hc.stronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt).const_add Y₀
  have hL (s : ℝ) (hs : t₀ ≤ s) (y z : E) : ‖F s y - F s z‖ ≤ κ * ‖y - z‖ := by
    have hh := (hK s hs).dist_le_mul_of_le (le_rfl : dist y z ≤ dist y z)
    simp only [dist_eq_norm] at hh
    exact hh.trans (mul_le_mul_of_nonneg_right (by dsimp [κ]; linarith) (norm_nonneg _))
  have hIntW (D t : ℝ) :
      ∫ s in t₀..t, κ * D * w s = (D / 2) * (w t - 1) := by
    have hd (s : ℝ) :
        HasDerivAt (fun x ↦ (D / 2) * w x) (κ * D * w s) s := by
      have ha := ((hasDerivAt_id s).sub_const t₀).const_mul (2 * κ)
      convert (ha.exp.const_mul (D / 2)) using 1 <;> first | rfl | (dsimp [w, id]; ring)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ hd s)
      ((continuous_const.mul hwc).intervalIntegrable t₀ t)]
    have ht₀ : w t₀ = 1 := by simp [w]
    rw [ht₀]
    ring
  -- The same integral estimate bounds the Picard map and its differences.
  have hInt (g : ℝ → E) (hg : Continuous g) (D A t : ℝ) (ht : t₀ ≤ t)
      (hb : ∀ s ∈ Icc t₀ t, ‖g s‖ ≤ κ * D * w s + A) :
      ‖∫ s in t₀..t, g s‖ ≤ (D / 2) * (w t - 1) + A * (t - t₀) := by
    have hc : Continuous (fun s ↦ κ * D * w s) := continuous_const.mul hwc
    calc
      _ ≤ ∫ s in t₀..t, ‖g s‖ := intervalIntegral.norm_integral_le_integral_norm ht
      _ ≤ ∫ s in t₀..t, (κ * D * w s + A) :=
        intervalIntegral.integral_mono_on ht (hg.norm.intervalIntegrable _ _)
          ((hc.add continuous_const).intervalIntegrable _ _) hb
      _ = _ := by
        rw [intervalIntegral.integral_add (hc.intervalIntegrable _ _)
          (continuous_const.intervalIntegrable _ _), hIntW, intervalIntegral.integral_const]
        simp [smul_eq_mul, mul_comm]
  have hBbound {t : ℝ} (ht : t₀ ≤ t) : M₀ * (t - t₀) ≤ B * w t := by
    have hh : 2 * κ * (t - t₀) ≤ w t :=
      (le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _)
    calc
      _ = B * (2 * κ * (t - t₀)) := by dsimp [B]; field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left hh hB
  have hΦC (Y : ℝ → E) (hY : Y ∈ C) (hYb : ∀ t ∈ Ici t₀, ‖Y t‖ ≤ R * w t) :
      Φ Y ∈ C ∧ ∀ t ∈ Ici t₀, ‖Φ Y t‖ ≤ R * w t := by
    refine ⟨(continuous_iff_continuousAt.mpr fun t ↦ (hΦ' Y hY t).continuousAt).continuousOn, ?_⟩
    intro t ht
    have hb (s : ℝ) (hs : s ∈ Icc t₀ t) : ‖f Y s‖ ≤ κ * R * w s + M₀ := by
      have hs₀ : t₀ ≤ s := hs.1
      dsimp only [f]
      rw [max_eq_right hs₀]
      calc
        ‖F s (Y s)‖ ≤ ‖F s (Y s) - F s 0‖ + ‖F s 0‖ := by
          simpa only [sub_add_cancel] using norm_add_le (F s (Y s) - F s 0) (F s 0)
        _ ≤ κ * ‖Y s‖ + M₀ := by
          have hd := hL s hs₀ (Y s) 0
          rw [sub_zero] at hd
          exact add_le_add hd ((hM s hs₀).trans (le_max_left ..))
        _ ≤ _ := by
          rw [mul_assoc]
          exact add_le_add_left (show κ * ‖Y s‖ ≤ κ * (R * w s) from
            mul_le_mul_of_nonneg_left (hYb s hs₀) hκ.le) _
    have hi := hInt (f Y) (hf Y hY) R M₀ t ht hb
    calc
      ‖Φ Y t‖ ≤ ‖Y₀‖ + ‖∫ s in t₀..t, f Y s‖ := norm_add_le ..
      _ ≤ ‖Y₀‖ + ((R / 2) * (w t - 1) + M₀ * (t - t₀)) := add_le_add_right hi _
      _ ≤ (‖Y₀‖ + R / 2 + B) * w t := by
        have hinit := le_mul_of_one_le_right (norm_nonneg Y₀) (hw₁ ht)
        nlinarith [hBbound ht]
      _ ≤ _ := mul_le_mul_of_nonneg_right (by dsimp [R]; linarith) (hw₀ t).le
  have hΦlip (Y : ℝ → E) (hY : Y ∈ C) (Z : ℝ → E) (hZ : Z ∈ C) (D : ℝ)
      (hD : ∀ t ∈ Ici t₀, ‖Y t - Z t‖ ≤ D * w t) (t : ℝ) (ht : t ∈ Ici t₀) :
      ‖Φ Y t - Φ Z t‖ ≤ (1 / 2) * D * w t := by
    have hD₀ : 0 ≤ D := nonneg_of_mul_nonneg_left
      ((norm_nonneg _).trans (hD t₀ (mem_Ici.mpr le_rfl))) (hw₀ t₀)
    have hb (s : ℝ) (hs : s ∈ Icc t₀ t) : ‖f Y s - f Z s‖ ≤ κ * D * w s + 0 := by
      have hs₀ : t₀ ≤ s := hs.1
      simp only [f, max_eq_right hs₀, add_zero, mul_assoc]
      exact (hL s hs₀ _ _).trans (mul_le_mul_of_nonneg_left (hD s hs₀) hκ.le)
    have hi := hInt (fun s ↦ f Y s - f Z s) ((hf Y hY).sub (hf Z hZ)) D 0 t ht hb
    have he : Φ Y t - Φ Z t = ∫ s in t₀..t, f Y s - f Z s := by
      rw [intervalIntegral.integral_sub ((hf Y hY).intervalIntegrable _ _)
        ((hf Z hZ).intervalIntegrable _ _)]
      dsimp [Φ]
      abel
    rw [he]
    exact hi.trans (by nlinarith)
  obtain ⟨Y, hY, _, hfix, _⟩ := exists_fixedPoint_of_weighted_contraction
    (I := Ici t₀) (ω := w) (R := R) (q := 1 / 2) (fun t _ ↦ hw₀ t) (by norm_num)
    (by norm_num) C (fun _ _ hu hv ↦ continuousOn_of_weighted_limit hwm hw₀ hu hv)
    Φ hΦC (fun Y hY Z hZ _ _ ↦ hΦlip Y hY Z hZ) (u₀ := fun _ ↦ (0 : E))
    continuousOn_const (fun t _ ↦ by simpa using mul_nonneg hR (hw₀ t).le)
  refine ⟨Y, ?_, hY, ?_, ?_⟩
  · rw [← hfix t₀ (mem_Ici.mpr le_rfl)]
    simp [Φ]
  · intro t ht
    have hd : HasDerivAt (Φ Y) (F t (Y t)) t := by
      simpa only [f, max_eq_right ht] using hΦ' Y hY t
    exact hd.hasDerivWithinAt.congr_of_mem (fun s hs ↦ (hfix s (ht.trans hs)).symm)
      (mem_Ici.mpr le_rfl)
  · intro t ht
    have hd : HasDerivAt (Φ Y) (F t (Y t)) t := by
      simpa only [f, max_eq_right ht.le] using hΦ' Y hY t
    exact hd.congr_of_eventuallyEq (by
      filter_upwards [Ioi_mem_nhds ht] with s hs using (hfix s (mem_Ici.mpr (le_of_lt hs))).symm)
