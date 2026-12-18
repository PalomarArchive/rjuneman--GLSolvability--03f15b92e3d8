/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GLSolvability.Proof.Profile.Positivity
public import GLSolvability.Proof.Profile.Origin
public import GLSolvability.Proof.Profile.ShootingBounds
public import GLSolvability.Preliminaries.Analysis.Calculus.LocalExtr.SecondDeriv

/-!
# Every profile is increasing

Node V7 of `BLUEPRINT.md` ((P2) of the note). For every profile `w`, `w' > 0` on `(0, ∞)`, so
`w` is strictly increasing on `[0, ∞)` (with V5 and V6, `0 < w < 1` on `(0, ∞)`).

`w' > 0` near `0` by V8. If `w'` vanished somewhere, let `T` be its first zero: then `w''(T) < 0`
(the first-critical-point lemma of V4, part 1), so `w(T)² < 1 − 1/T²`, and `w` dips below
`w(T)` just after `T`. Since `w → 1 > w(T)`, `w` attains a minimum on some `[T, R]` at an interior
point `r₂ > T`, where `w'(r₂) = 0` and `w''(r₂) ≥ 0` (M3), so `w(r₂)² ≥ 1 − 1/r₂² > 1 − 1/T²`.
This contradicts `0 < w(r₂) < w(T)`.

## Main results

* `GLSolvability.IsVortexProfile.deriv_pos`
* `GLSolvability.IsVortexProfile.strictMonoOn`
-/

@[expose] public section

open Set Filter Topology

namespace GLSolvability

variable {w : ℝ → ℝ}

/-- (∗): at a critical point `r > 0`, `w''(r) = w(r) (1/r² − 1 + w(r)²)`. -/
private theorem deriv_deriv_eq_of_deriv_eq_zero (hw : IsVortexProfile w) {r : ℝ} (hr : 0 < r)
    (hd : deriv w r = 0) : deriv (deriv w) r = w r * (1 / r ^ 2 - 1 + w r ^ 2) := by
  rw [hw.deriv_deriv_eq hr, hd]
  ring

/-- Step 1: `w' > 0` on some `(0, ρ]`. -/
private theorem exists_deriv_pos_near_zero (hw : IsVortexProfile w) :
    ∃ ρ > 0, ∀ r ∈ Ioc 0 ρ, 0 < deriv w r := by
  obtain ⟨α, hα, -, ρ, hρ, C, hb⟩ := hw.exists_origin_bounds
  set ρ' := min (ρ / 2) (Real.sqrt (α / (2 * |C| + 1))) with hρ'
  have hρ'0 : 0 < ρ' := lt_min (half_pos hρ) (Real.sqrt_pos.mpr (by positivity))
  refine ⟨ρ', hρ'0, fun r hr ↦ ?_⟩
  have hrρ : r < ρ := hr.2.trans_lt ((min_le_left _ _).trans_lt (half_lt_self hρ))
  have h1 := (abs_le.mp (hb r ⟨hr.1, hrρ⟩).2.1).1
  have hr2 : r ^ 2 ≤ α / (2 * |C| + 1) := by
    calc r ^ 2 ≤ Real.sqrt (α / (2 * |C| + 1)) ^ 2 :=
          pow_le_pow_left₀ hr.1.le (hr.2.trans (min_le_right _ _)) 2
      _ = α / (2 * |C| + 1) := Real.sq_sqrt (by positivity)
  have hr2' : (2 * |C| + 1) * r ^ 2 ≤ α := by
    rw [le_div_iff₀ (by positivity)] at hr2; linarith
  have hCr : C * r ^ 2 ≤ |C| * r ^ 2 := mul_le_mul_of_nonneg_right (le_abs_self C) (sq_nonneg r)
  have hr0 : 0 < r ^ 2 := pow_pos hr.1 2
  nlinarith [abs_nonneg C]

/-- **Every profile is increasing** (blueprint V7, (P2) of the note): `w'(r) > 0` for `r > 0`. -/
theorem IsVortexProfile.deriv_pos (hw : IsVortexProfile w) {r : ℝ} (hr : 0 < r) :
    0 < deriv w r := by
  by_contra! hr0
  obtain ⟨ρ, hρ, hnear⟩ := exists_deriv_pos_near_zero hw
  have hρr : ρ < r := by
    by_contra! h
    exact (hnear r ⟨hr, h⟩).not_ge hr0
  -- Step 2: the first zero `T` of `w'`.
  set E := Icc ρ r ∩ deriv w ⁻¹' Iic 0 with hE
  have hEc : IsClosed E :=
    (hw.continuousOn_deriv.mono fun x (hx : x ∈ Icc ρ r) ↦
      hρ.trans_le hx.1).preimage_isClosed_of_isClosed
      isClosed_Icc isClosed_Iic
  have hEne : E.Nonempty := ⟨r, ⟨hρr.le, le_rfl⟩, hr0⟩
  have hEbdd : BddBelow E := ⟨ρ, fun x hx ↦ hx.1.1⟩
  set T := sInf E with hTdef
  have hTE : T ∈ E := hEc.csInf_mem hEne hEbdd
  have hTρ : ρ < T := by
    rcases hTE.1.1.eq_or_lt with h | h
    · exact absurd (h ▸ hTE.2 : deriv w ρ ≤ 0) (hnear ρ ⟨hρ, le_rfl⟩).not_ge
    · exact h
  have hT0 : 0 < T := hρ.trans hTρ
  have hinc : ∀ x ∈ Ioo 0 T, 0 < deriv w x := by
    intro x hx
    rcases le_or_gt x ρ with h | h
    · exact hnear x ⟨hx.1, h⟩
    · by_contra! hx0
      exact (csInf_le hEbdd ⟨⟨h.le, hx.2.le.trans hTE.1.2⟩, hx0⟩).not_gt hx.2
  have hdT : deriv w T = 0 := by
    refine le_antisymm hTE.2 ?_
    have hc : Tendsto (deriv w) (𝓝[<] T) (𝓝 (deriv w T)) :=
      (hw.differentiableAt_deriv hT0).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    refine ge_of_tendsto hc ?_
    filter_upwards [Ioo_mem_nhdsLT hT0] with x hx
    exact (hinc x hx).le
  -- Step 3: `w''(T) < 0`, hence `w(T)² < 1 − 1/T²`.
  have hwT := hw.pos hT0
  have hddT := ((hw.solvesProfileODE.mono Ioo_subset_Ioi_self).deriv_deriv_neg_of_first_critical
    (t := T + 1) ⟨hT0, by linarith⟩ hwT hdT hinc).1
  have hstarT : w T ^ 2 < 1 - 1 / T ^ 2 := by
    rw [deriv_deriv_eq_of_deriv_eq_zero hw hT0 hdT] at hddT
    have : 1 / T ^ 2 - 1 + w T ^ 2 < 0 := by
      by_contra! h
      exact (mul_nonneg hwT.le h).not_gt hddT
    linarith
  have hwT1 : w T < 1 := by
    have : w T ^ 2 < 1 := by have := one_div_pos.mpr (pow_pos hT0 2); linarith
    nlinarith
  -- Step 4: `w' < 0` just right of `T`, so `w(s) < w(T)` for some `s > T`.
  have hsign := eventually_nhdsWithin_sign_eq_of_deriv_neg (f := deriv w) (x₀ := T) hddT hdT
  have hneg : ∀ᶠ x in 𝓝[>] T, deriv w x < 0 :=
    deriv_neg_right_of_sign_deriv (hsign.filter_mono nhdsWithin_le_nhds)
  obtain ⟨u, hu, hneg'⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hneg
  set s := (T + u) / 2 with hs
  have hTs : T < s := by simp only [mem_Ioi] at hu; linarith
  have hsu : s < u := by simp only [mem_Ioi] at hu; linarith
  have hws : w s < w T := by
    have hanti : StrictAntiOn w (Icc T s) := by
      refine strictAntiOn_of_deriv_neg (convex_Icc T s)
        (hw.continuousOn.mono fun x hx ↦ hT0.le.trans hx.1) fun x hx ↦ ?_
      rw [interior_Icc] at hx
      exact hneg' ⟨hx.1, hx.2.trans hsu⟩
    exact hanti ⟨le_rfl, hTs.le⟩ ⟨hTs.le, le_rfl⟩ hTs
  -- Step 5: `w(R) > w(T)` for some `R > s`.
  obtain ⟨R, hwR, hsR⟩ :=
    ((hw.tendsto_atTop.eventually (lt_mem_nhds hwT1)).and (eventually_gt_atTop s)).exists
  -- Step 6: an interior minimum `r₂ ∈ (T, R)`.
  have hTR : T ≤ R := hTs.le.trans hsR.le
  obtain ⟨r₂, hr₂, hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr hTR)
    (hw.continuousOn.mono fun x hx ↦ hT0.le.trans hx.1)
  have hr₂s : w r₂ ≤ w s := hmin ⟨hTs.le, hsR.le⟩
  have hTr₂ : T < r₂ := by
    rcases hr₂.1.eq_or_lt with h | h
    · exact absurd (h ▸ hr₂s) (not_le.mpr hws)
    · exact h
  have hr₂R : r₂ < R := by
    rcases hr₂.2.eq_or_lt with h | h
    · exfalso; rw [h] at hr₂s; linarith
    · exact h
  have hr₂0 : 0 < r₂ := hT0.trans hTr₂
  have hloc : IsLocalMin w r₂ := hmin.isLocalMin (Icc_mem_nhds hTr₂ hr₂R)
  have hd₂ : deriv w r₂ = 0 := hloc.deriv_eq_zero
  have hdd₂ := hloc.deriv_deriv_nonneg (hw.continuousAt hr₂0)
  have hwr₂ := hw.pos hr₂0
  have hstar₂ : 1 - 1 / r₂ ^ 2 ≤ w r₂ ^ 2 := by
    rw [deriv_deriv_eq_of_deriv_eq_zero hw hr₂0 hd₂] at hdd₂
    have : 0 ≤ 1 / r₂ ^ 2 - 1 + w r₂ ^ 2 := by
      by_contra! h
      exact (mul_neg_of_pos_of_neg hwr₂ h).not_ge hdd₂
    linarith
  -- Step 7: contradiction.
  have hinv : 1 / r₂ ^ 2 < 1 / T ^ 2 :=
    one_div_lt_one_div_of_lt (pow_pos hT0 2) (pow_lt_pow_left₀ hTr₂ hT0.le two_ne_zero)
  have hsq : w r₂ ^ 2 < w T ^ 2 :=
    pow_lt_pow_left₀ (hr₂s.trans_lt hws) hwr₂.le two_ne_zero
  linarith

/-- A profile is strictly increasing on `[0, ∞)` (blueprint V7). -/
theorem IsVortexProfile.strictMonoOn (hw : IsVortexProfile w) : StrictMonoOn w (Ici 0) := by
  exact strictMonoOn_of_deriv_pos (convex_Ici 0) hw.continuousOn fun x hx ↦
      hw.deriv_pos (by rwa [interior_Ici] at hx)

end GLSolvability
