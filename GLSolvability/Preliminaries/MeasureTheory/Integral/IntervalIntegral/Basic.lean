/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Interval integrability up to the origin

A function continuous on `(0, ∞)` and bounded near `0` is interval integrable on every `[0, s]`.
Used by the Green operators of mode `0` (`Proof/ModeZero/`).

## Main results

* `ContinuousOn.intervalIntegrable_zero_of_bounded`
-/

@[expose] public section

open Set MeasureTheory

/-- A function continuous on `(0, ∞)` and bounded on `(0, 1]` is interval integrable on `[0, s]`
for every `s > 0`. -/
theorem ContinuousOn.intervalIntegrable_zero_of_bounded {h : ℝ → ℝ} (hc : ContinuousOn h (Ioi 0))
    {M : ℝ} (hM : ∀ t ∈ Ioc (0 : ℝ) 1, |h t| ≤ M) {s : ℝ} (hs : 0 < s) :
    IntervalIntegrable h volume 0 s := by
  have h01 : IntervalIntegrable h volume 0 1 := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
    refine ⟨(hc.mono Ioc_subset_Ioi_self).aestronglyMeasurable measurableSet_Ioc, ?_⟩
    refine HasFiniteIntegral.restrict_of_bounded M measure_Ioc_lt_top ?_
    exact ae_restrict_of_forall_mem measurableSet_Ioc fun t ht ↦ by
      simpa [Real.norm_eq_abs] using hM t ht
  exact h01.trans
    (hc.mono fun t (ht : t ∈ uIcc 1 s) ↦ lt_of_lt_of_le (lt_min one_pos hs) ht.1).intervalIntegrable
