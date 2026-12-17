/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GLSolvability.Infra.Profile.Basic
public import GLSolvability.Preliminaries.Analysis.Calculus.LocalExtr.SecondDeriv

/-!
# Bounds for vortex profiles

Node V5 of `BLUEPRINT.md`: every profile satisfies `|w| < 1` on `(0, ∞)`. Node V12 (bounds used
downstream) goes in `Estimates.lean`, since it uses V6, whose file imports this one.

The proof is by the maximum principle. If `w ≥ 1` somewhere, `w` has an interior maximum `r₁`
with `w(r₁) ≥ 1`, where `w'(r₁) = 0`, so the equation gives `w''(r₁) = w (1/r₁² - 1 + w²) > 0`,
contradicting `w''(r₁) ≤ 0` (blueprint M3). If `w ≤ -1` somewhere, the same argument at an
interior minimum gives `w'' < 0`.

## Main results

* `IsVortexProfile.abs_lt_one`: `|w r| < 1` for `r > 0` (blueprint V5).
-/

@[expose] public section

open Set Filter Topology

namespace GLSolvability

namespace IsVortexProfile

variable {w : ℝ → ℝ}

private theorem deriv_deriv_at_stationary (hw : IsVortexProfile w) {r : ℝ}
    (hr : 0 < r) (hd : deriv w r = 0) :
    deriv (deriv w) r = w r * (1 / r ^ 2 + (w r ^ 2 - 1)) := by
  rw [hw.deriv_deriv_eq hr, hd, zero_div, sub_zero, div_eq_mul_inv, one_div]
  ring

/-- A profile satisfies `w < 1` on `(0, ∞)` (part of blueprint V5). -/
theorem lt_one (hw : IsVortexProfile w) {r : ℝ} (hr : 0 < r) : w r < 1 := by
  by_contra! h
  have hex : ∃ s > 0, 1 ≤ w s ∧ IsLocalMax w s := by
    by_cases hle : ∀ s > 0, w s ≤ 1
    · refine ⟨r, hr, h, ?_⟩
      have hn : ∀ᶠ s in 𝓝 r, s ∈ Ioi (0 : ℝ) := Ioi_mem_nhds hr
      exact hn.mono fun s hs => (hle s hs).trans h
    · push Not at hle
      obtain ⟨t, ht, hwt⟩ := hle
      obtain ⟨M, htM, hM⟩ :=
        ((eventually_gt_atTop t).and (hw.tendsto_atTop.eventually_lt_const hwt)).exists
      have ht_mem : t ∈ Icc 0 M := ⟨ht.le, htM.le⟩
      obtain ⟨s, hs, hmax⟩ :=
        isCompact_Icc.exists_isMaxOn ⟨t, ht_mem⟩ (hw.continuousOn.mono Icc_subset_Ici_self)
      have hws := hwt.trans_le (hmax ht_mem)
      have hs₀ : 0 < s := lt_of_le_of_ne hs.1 (by
        rintro rfl
        rw [hw.apply_zero] at hws
        norm_num at hws)
      have hsM : s < M := lt_of_le_of_ne hs.2 (by
        rintro rfl
        exact (not_lt_of_ge (hmax ht_mem)) hM)
      exact ⟨s, hs₀, hws.le, hmax.isLocalMax (Icc_mem_nhds hs₀ hsM)⟩
  obtain ⟨s, hs, hws, hmax⟩ := hex
  have hsq : 1 ≤ w s ^ 2 := by
    simpa using sq_le_sq' (show -(w s) ≤ 1 by linarith) hws
  have hfactor : 0 < 1 / s ^ 2 + (w s ^ 2 - 1) :=
    add_pos_of_pos_of_nonneg (by positivity) (sub_nonneg.mpr hsq)
  have hpos : 0 < deriv (deriv w) s := by
    rw [hw.deriv_deriv_at_stationary hs hmax.deriv_eq_zero]
    exact mul_pos (by linarith) hfactor
  exact (not_lt_of_ge (hmax.deriv_deriv_nonpos (hw.continuousAt hs))) hpos

/-- A profile satisfies `-1 < w` on `(0, ∞)` (part of blueprint V5). -/
theorem neg_one_lt (hw : IsVortexProfile w) {r : ℝ} (hr : 0 < r) : -1 < w r := by
  by_contra! h
  obtain ⟨M, hrM, hM⟩ :=
    ((eventually_gt_atTop r).and
      (hw.tendsto_atTop.eventually_const_lt (show (0 : ℝ) < 1 by norm_num))).exists
  have hr_mem : r ∈ Icc 0 M := ⟨hr.le, hrM.le⟩
  obtain ⟨s, hs, hmin⟩ :=
    isCompact_Icc.exists_isMinOn ⟨r, hr_mem⟩ (hw.continuousOn.mono Icc_subset_Ici_self)
  have hws := (hmin hr_mem).trans h
  have hs₀ : 0 < s := lt_of_le_of_ne hs.1 (by
    rintro rfl
    rw [hw.apply_zero] at hws
    norm_num at hws)
  have hsM : s < M := lt_of_le_of_ne hs.2 (by
    rintro rfl
    linarith)
  have hlocal := hmin.isLocalMin (Icc_mem_nhds hs₀ hsM)
  have hsq : 1 ≤ w s ^ 2 := by
    simpa using sq_le_sq' (show -(-w s) ≤ (1 : ℝ) by linarith) (show 1 ≤ -w s by linarith)
  have hfactor : 0 < 1 / s ^ 2 + (w s ^ 2 - 1) :=
    add_pos_of_pos_of_nonneg (by positivity) (sub_nonneg.mpr hsq)
  have hneg : deriv (deriv w) s < 0 := by
    rw [hw.deriv_deriv_at_stationary hs₀ hlocal.deriv_eq_zero]
    exact mul_neg_of_neg_of_pos (by linarith) hfactor
  exact (not_lt_of_ge (hlocal.deriv_deriv_nonneg (hw.continuousAt hs₀))) hneg

/-- **Blueprint V5.** A profile satisfies `|w| < 1` on `(0, ∞)`. -/
theorem abs_lt_one (hw : IsVortexProfile w) {r : ℝ} (hr : 0 < r) : |w r| < 1 :=
  abs_lt.mpr ⟨hw.neg_one_lt hr, hw.lt_one hr⟩

end IsVortexProfile

end GLSolvability
