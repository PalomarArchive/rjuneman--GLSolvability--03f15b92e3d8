/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GLSolvability.Infra.Profile.Infinity
public import GLSolvability.Infra.Profile.Monotone
public import GLSolvability.Infra.Profile.Bootstrap

/-!
# Profile bounds used downstream

Node V12 of `BLUEPRINT.md`. For every profile `w`:

* `r w' < w` on `(0, ∞)`: `φ = r²w' − rw` has `φ' = −r²(1 − w²)w < 0` and `φ → 0` at `0` (V8);
  so `w/r` is decreasing and `0 < w'/w < 1/r`;
* `w ≍ min r 1` (from `w/r` decreasing, `w` increasing (V7) and `w < 1`);
* `1 − w² ≍ min 1 r⁻²` (V9 at infinity, monotonicity elsewhere);
* `w'/w` is smooth on `(0, ∞)` (V16) and satisfies the Riccati equation
  `(w'/w)' = 1/r² − (w'/w)/r − (1 − w²) − (w'/w)²` (from (1.3));
* `w'/w = 1/r + O(r)` and `(w'/w)' = −1/r² + O(1)` on `(0, 1]` (V8), `w'/w = O(r⁻³)` and
  `(w'/w)' = O(r⁻⁴)` on `[1, ∞)` (V9);
* sharp forms at infinity: `1 − w² = r⁻² + O(r⁻⁴)`, `w'/w = r⁻³ + O(r⁻⁵)` and
  `(w'/w)' = −3r⁻⁴ + O(r⁻⁶)` (V9), used by T1, T3 and H2.

## Main results

* `GLSolvability.IsVortexProfile.mul_deriv_lt`
* `GLSolvability.IsVortexProfile.logDeriv_pos`, `GLSolvability.IsVortexProfile.logDeriv_lt_inv`
* `GLSolvability.IsVortexProfile.exists_bound_min`
* `GLSolvability.IsVortexProfile.exists_one_sub_sq_bound`
* `GLSolvability.IsVortexProfile.contDiffOn_logDeriv`
* `GLSolvability.IsVortexProfile.deriv_logDeriv_eq`
* `GLSolvability.IsVortexProfile.exists_logDeriv_bounds`
* `GLSolvability.IsVortexProfile.exists_sharp_infinity`
-/

@[expose] public section

open Set Filter Topology
open scoped ContDiff

namespace GLSolvability

variable {w : ℝ → ℝ}

private theorem hasDerivAt_phi (hw : IsVortexProfile w) {r : ℝ} (hr : 0 < r) :
    HasDerivAt (fun s ↦ s ^ 2 * deriv w s - s * w s) (-(r ^ 2 * (1 - w r ^ 2) * w r)) r := by
  have h : HasDerivAt (fun s ↦ s ^ 2 * deriv w s - s * w s)
      (↑2 * r ^ (2 - 1) * deriv w r + r ^ 2 * deriv (deriv w) r - (1 * w r + r * deriv w r)) r :=
    ((hasDerivAt_pow 2 r).mul (hw.hasDerivAt_deriv hr)).sub
      ((hasDerivAt_id' r).mul (hw.hasDerivAt hr))
  refine h.congr_deriv ?_
  rw [hw.deriv_deriv_eq hr]
  field_simp
  ring

/-- `r w'(r) < w(r)` for `r > 0` (blueprint V12); with V7, `0 < r w'/w < 1`. -/
theorem IsVortexProfile.mul_deriv_lt (hw : IsVortexProfile w) {r : ℝ} (hr : 0 < r) :
    r * deriv w r < w r := by
  set φ : ℝ → ℝ := fun s ↦ s ^ 2 * deriv w s - s * w s with hφ
  have hanti : StrictAntiOn φ (Ioi 0) := by
    apply strictAntiOn_of_deriv_neg (convex_Ioi 0)
    · exact fun x hx ↦ (hasDerivAt_phi hw hx).continuousAt.continuousWithinAt
    · intro x hx
      rw [interior_Ioi] at hx
      rw [(hasDerivAt_phi hw hx).deriv]
      have h1 := hw.pos hx
      have h2 := hw.lt_one hx
      have h3 : 0 < 1 - w x ^ 2 := by nlinarith
      have : 0 < x ^ 2 * (1 - w x ^ 2) * w x := by have := mem_Ioi.mp hx; positivity
      linarith
  have hlim : Tendsto φ (𝓝[>] 0) (𝓝 0) := by
    obtain ⟨α, -, -, ρ, hρ, C, hb⟩ := hw.exists_origin_bounds
    have ht : Tendsto (fun s : ℝ ↦ 2 * C * s ^ 4) (𝓝[>] 0) (𝓝 0) := by
      have hc : ContinuousAt (fun s : ℝ ↦ 2 * C * s ^ 4) 0 := by fun_prop
      have := hc.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi 0))
      simpa using this
    apply squeeze_zero_norm' _ ht
    filter_upwards [Ioo_mem_nhdsGT hρ] with s hs
    obtain ⟨h0, h1, -⟩ := hb s hs
    have hs0 : 0 < s := hs.1
    have e : φ s = s ^ 2 * (deriv w s - α) - s * (w s - α * s) := by simp only [hφ]; ring
    rw [Real.norm_eq_abs, e]
    calc |s ^ 2 * (deriv w s - α) - s * (w s - α * s)|
        ≤ |s ^ 2 * (deriv w s - α)| + |s * (w s - α * s)| := abs_sub _ _
      _ = s ^ 2 * |deriv w s - α| + s * |w s - α * s| := by
          rw [abs_mul, abs_mul, abs_of_nonneg (by positivity), abs_of_pos hs0]
      _ ≤ s ^ 2 * (C * s ^ 2) + s * (C * s ^ 3) := by gcongr
      _ = 2 * C * s ^ 4 := by ring
  have hhalf : φ (r / 2) ≤ 0 := by
    apply ge_of_tendsto hlim
    filter_upwards [Ioo_mem_nhdsGT (half_pos hr)] with s hs
    exact (hanti hs.1 (mem_Ioi.mpr (half_pos hr)) hs.2).le
  have hlt := hanti (mem_Ioi.mpr (half_pos hr)) (mem_Ioi.mpr hr) (half_lt_self hr)
  have hφr : r * (r * deriv w r - w r) < 0 := by
    have : φ r < 0 := hlt.trans_le hhalf
    simp only [hφ] at this
    linarith [show r * (r * deriv w r - w r) = r ^ 2 * deriv w r - r * w r by ring]
  by_contra hcon
  have : 0 ≤ r * (r * deriv w r - w r) := mul_nonneg hr.le (by linarith [not_lt.mp hcon])
  linarith

/-- `0 < w'/w` on `(0, ∞)` (V6, V7). -/
theorem IsVortexProfile.logDeriv_pos (hw : IsVortexProfile w) {r : ℝ} (hr : 0 < r) :
    0 < deriv w r / w r :=
  div_pos (hw.deriv_pos hr) (hw.pos hr)

/-- `w'/w < 1/r` on `(0, ∞)` (blueprint V12). -/
theorem IsVortexProfile.logDeriv_lt_inv (hw : IsVortexProfile w) {r : ℝ} (hr : 0 < r) :
    deriv w r / w r < 1 / r := by
  rw [div_lt_div_iff₀ (hw.pos hr) hr, one_mul]
  simpa only [mul_comm] using hw.mul_deriv_lt hr

private theorem strictAntiOn_div (hw : IsVortexProfile w) :
    StrictAntiOn (fun r ↦ w r / r) (Ioi 0) := by
  apply strictAntiOn_of_deriv_neg (convex_Ioi 0)
  · exact fun x hx ↦ ((hw.continuousAt hx).div continuousAt_id
      (ne_of_gt (mem_Ioi.mp hx))).continuousWithinAt
  · intro x hx
    rw [interior_Ioi] at hx
    have hx0 : 0 < x := hx
    have hd : HasDerivAt (fun r ↦ w r / r) ((deriv w x * x - w x * 1) / x ^ 2) x :=
      (hw.hasDerivAt hx0).div (hasDerivAt_id' x) hx0.ne'
    rw [hd.deriv]
    have := hw.mul_deriv_lt hx0
    exact div_neg_of_neg_of_pos (by linarith) (by positivity)

/-- `w ≍ min r 1` on `(0, ∞)` (blueprint V12). -/
theorem IsVortexProfile.exists_bound_min (hw : IsVortexProfile w) :
    ∃ c C : ℝ, 0 < c ∧ ∀ r, 0 < r → c * min r 1 ≤ w r ∧ w r ≤ C * min r 1 := by
  obtain ⟨α, hα, hlim, -⟩ := hw.exists_origin_bounds
  have hanti := strictAntiOn_div hw
  have hle : ∀ r, 0 < r → w r / r ≤ α := fun r hr ↦ by
    apply ge_of_tendsto hlim
    filter_upwards [Ioo_mem_nhdsGT hr] with s hs
    exact (hanti hs.1 (mem_Ioi.mpr hr) hs.2).le
  refine ⟨w 1, max α 1, hw.pos one_pos, fun r hr ↦ ?_⟩
  rcases le_total r 1 with h | h
  · rw [min_eq_left h]
    constructor
    · have h1 : w 1 / 1 ≤ w r / r :=
        hanti.antitoneOn (mem_Ioi.mpr hr) (mem_Ioi.mpr one_pos) h
      rwa [div_one, le_div_iff₀ hr] at h1
    · have h2 := hle r hr
      rw [div_le_iff₀ hr] at h2
      nlinarith [le_max_left α 1]
  · rw [min_eq_right h, mul_one, mul_one]
    exact ⟨hw.strictMonoOn.monotoneOn (mem_Ici.mpr zero_le_one) (mem_Ici.mpr hr.le) h,
      (hw.lt_one hr).le.trans (le_max_right _ _)⟩

/-- `1 − w² ≍ min 1 r⁻²` on `(0, ∞)` (blueprint V12). -/
theorem IsVortexProfile.exists_one_sub_sq_bound (hw : IsVortexProfile w) :
    ∃ c C : ℝ, 0 < c ∧ ∀ r, 0 < r →
      c * min 1 (r ^ 2)⁻¹ ≤ 1 - w r ^ 2 ∧ 1 - w r ^ 2 ≤ C * min 1 (r ^ 2)⁻¹ := by
  obtain ⟨R, K, hR, hK⟩ := hw.exists_infinity_bounds
  set R' := max (max R 1) (4 * |K|) with hR'
  have hR'1 : 1 ≤ R' := (le_max_right R 1).trans (le_max_left _ _)
  have hR'R : R ≤ R' := (le_max_left R 1).trans (le_max_left _ _)
  have hR'K : 4 * |K| ≤ R' := le_max_right _ _
  have hR'0 : 0 < R' := by linarith
  set c₀ := 1 - w R' ^ 2 with hc₀
  have hc₀pos : 0 < c₀ := by
    have := hw.pos hR'0; have := hw.lt_one hR'0; nlinarith
  -- monotonicity: `1 - w R'^2 ≤ 1 - w r^2` for `0 < r ≤ R'`
  have hmono : ∀ r, 0 < r → r ≤ R' → c₀ ≤ 1 - w r ^ 2 := fun r hr hrR ↦ by
    have h1 : w r ≤ w R' :=
      hw.strictMonoOn.monotoneOn (mem_Ici.mpr hr.le) (mem_Ici.mpr hR'0.le) hrR
    have := hw.pos hr
    nlinarith
  -- the bounds at infinity
  have hinf : ∀ r, R' ≤ r →
      1 / 4 * (r ^ 2)⁻¹ ≤ 1 - w r ^ 2 ∧ 1 - w r ^ 2 ≤ (1 + 2 * |K|) * (r ^ 2)⁻¹ := by
    intro r hr
    have hr1 : 1 ≤ r := hR'1.trans hr
    have hr0 : 0 < r := by linarith
    have hwpos := hw.pos hr0
    have hw1 := hw.lt_one hr0
    have hb := (hK r (hR'R.trans hr)).1
    set t := (r ^ 2)⁻¹ with ht
    have htpos : 0 < t := by positivity
    have htr : t * r ^ 2 = 1 := inv_mul_cancel₀ (by positivity)
    have e1 : 1 / (2 * r ^ 2) = t / 2 := by rw [ht]; field_simp
    have e2 : K / r ^ 4 = K * t ^ 2 := by rw [ht]; field_simp
    rw [e1, e2] at hb
    have hb' := abs_le.mp hb
    have hKt : |K| * t ≤ 1 / 4 := by
      have : 4 * |K| ≤ r ^ 2 := by nlinarith
      nlinarith
    have hKabs := le_abs_self K
    have hKabs' := neg_abs_le K
    have ht1 : t ≤ 1 := by
      have : 1 ≤ r ^ 2 := by nlinarith
      rw [ht]; exact inv_le_one_of_one_le₀ this
    constructor
    · -- `1 - w ≥ t/2 - K t² ≥ t/4`, and `1 + w ≥ 1`
      have h1 : t / 4 ≤ 1 - w r := by nlinarith
      nlinarith
    · -- `1 - w ≤ t/2 + |K| t² ≤ (1/2 + |K|) t`, and `1 + w ≤ 2`
      have h1 : 1 - w r ≤ (1 / 2 + |K|) * t := by nlinarith
      nlinarith
  refine ⟨min c₀ (1 / 4), max (R' ^ 2) (1 + 2 * |K|), lt_min hc₀pos (by norm_num),
    fun r hr ↦ ?_⟩
  have hcle : min c₀ (1 / 4) ≤ c₀ := min_le_left _ _
  have hcle' : min c₀ (1 / 4) ≤ 1 / 4 := min_le_right _ _
  have hC1 : R' ^ 2 ≤ max (R' ^ 2) (1 + 2 * |K|) := le_max_left _ _
  have hC2 : 1 + 2 * |K| ≤ max (R' ^ 2) (1 + 2 * |K|) := le_max_right _ _
  have hR'sq : 1 ≤ R' ^ 2 := by nlinarith
  have hsq0 : 0 ≤ w r ^ 2 := sq_nonneg _
  rcases le_total r 1 with h | h
  · have hr2 : r ^ 2 ≤ 1 := by nlinarith
    have hmin : min 1 (r ^ 2)⁻¹ = 1 := min_eq_left (one_le_inv₀ (by positivity) |>.mpr hr2)
    rw [hmin, mul_one, mul_one]
    exact ⟨hcle.trans (hmono r hr (h.trans hR'1)), by linarith⟩
  · have hr2 : 1 ≤ r ^ 2 := by nlinarith
    have hmin : min 1 (r ^ 2)⁻¹ = (r ^ 2)⁻¹ := min_eq_right (inv_le_one_of_one_le₀ hr2)
    rw [hmin]
    have ht0 : 0 < (r ^ 2)⁻¹ := by positivity
    have ht1 : (r ^ 2)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hr2
    rcases le_total r R' with h' | h'
    · constructor
      · calc min c₀ (1 / 4) * (r ^ 2)⁻¹ ≤ c₀ * (r ^ 2)⁻¹ := by gcongr
          _ ≤ c₀ := mul_le_of_le_one_right hc₀pos.le ht1
          _ ≤ 1 - w r ^ 2 := hmono r hr h'
      · -- `1 - w² ≤ 1 = r² · r⁻² ≤ R'² r⁻²`
        have hrr : r ^ 2 ≤ R' ^ 2 := pow_le_pow_left₀ hr.le h' 2
        calc 1 - w r ^ 2 ≤ 1 := by linarith
          _ = r ^ 2 * (r ^ 2)⁻¹ := (mul_inv_cancel₀ (by positivity)).symm
          _ ≤ R' ^ 2 * (r ^ 2)⁻¹ := by gcongr
          _ ≤ max (R' ^ 2) (1 + 2 * |K|) * (r ^ 2)⁻¹ := by gcongr
    · obtain ⟨h1, h2⟩ := hinf r h'
      exact ⟨(mul_le_mul_of_nonneg_right hcle' ht0.le).trans h1,
        h2.trans (mul_le_mul_of_nonneg_right hC2 ht0.le)⟩

/-- `w'/w` is smooth on `(0, ∞)` (blueprint V12). -/
theorem IsVortexProfile.contDiffOn_logDeriv (hw : IsVortexProfile w) :
    ContDiffOn ℝ ∞ (fun r ↦ deriv w r / w r) (Ioi 0) := by
  have h := hw.contDiffOn_infty
  have hd : ContDiffOn ℝ ∞ (deriv w) (Ioi 0) := h.deriv_of_isOpen isOpen_Ioi (by simp)
  exact hd.div h fun x hx ↦ (hw.pos hx).ne'

private theorem deriv_logDeriv (hw : IsVortexProfile w) {r : ℝ} (hr : 0 < r) :
    deriv (fun s ↦ deriv w s / w s) r = deriv (deriv w) r / w r - (deriv w r / w r) ^ 2 := by
  have hwr := (hw.pos hr).ne'
  have hd : HasDerivAt (fun s ↦ deriv w s / w s)
      ((deriv (deriv w) r * w r - deriv w r * deriv w r) / w r ^ 2) r :=
    (hw.hasDerivAt_deriv hr).div (hw.hasDerivAt hr) hwr
  rw [hd.deriv]
  field_simp

/-- The Riccati equation for `a = w'/w` (from (1.3) of the paper):
`a' = 1/r² − a/r − (1 − w²) − a²` on `(0, ∞)`. -/
theorem IsVortexProfile.deriv_logDeriv_eq (hw : IsVortexProfile w) {r : ℝ} (hr : 0 < r) :
    deriv (fun s ↦ deriv w s / w s) r =
      1 / r ^ 2 - deriv w r / w r / r - (1 - w r ^ 2) - (deriv w r / w r) ^ 2 := by
  have hwr := (hw.pos hr).ne'
  rw [deriv_logDeriv hw hr, hw.deriv_deriv_eq hr]
  field_simp

/-- **Bounds for `w'/w` and its derivative** (blueprint V12): `w'/w = 1/r + O(r)` and
`(w'/w)' = −1/r² + O(1)` on `(0, 1]`; `w'/w = O(r⁻³)` and `(w'/w)' = O(r⁻⁴)` on `[1, ∞)`. -/
theorem IsVortexProfile.exists_logDeriv_bounds (hw : IsVortexProfile w) :
    ∃ C : ℝ,
      (∀ r ∈ Ioc (0 : ℝ) 1, |deriv w r / w r - 1 / r| ≤ C * r ∧
        |deriv (fun s ↦ deriv w s / w s) r + 1 / r ^ 2| ≤ C) ∧
      ∀ r, 1 ≤ r → |deriv w r / w r| ≤ C / r ^ 3 ∧
        |deriv (fun s ↦ deriv w s / w s) r| ≤ C / r ^ 4 := by
  obtain ⟨α, -, -, ρ, hρ, C₈, hb8⟩ := hw.exists_origin_bounds
  obtain ⟨c, Cb, hc, hbm⟩ := hw.exists_bound_min
  obtain ⟨R, C₉, -, hb9⟩ := hw.exists_infinity_bounds
  set ρ' := min ρ 1 with hρ'
  have hρ'0 : 0 < ρ' := lt_min hρ one_pos
  set C₁ := max (1 / 4 + |C₈|) (1 / ρ' ^ 2) with hC₁
  have hC₁0 : 0 ≤ C₁ := (by positivity : (0 : ℝ) ≤ 1 / 4 + |C₈|).trans (le_max_left _ _)
  -- first bound on `(0, 1]`
  have hA : ∀ r ∈ Ioc (0 : ℝ) 1, |deriv w r / w r - 1 / r| ≤ C₁ * r := by
    intro r ⟨hr0, hr1⟩
    rcases lt_or_ge r ρ' with h | h
    · have hb := (hb8 r ⟨hr0, h.trans_le (min_le_left _ _)⟩).2.2.2.2.2
      have hr3 : r ^ 3 ≤ r := by
        have : r ^ 2 ≤ 1 := by nlinarith
        calc r ^ 3 = r * r ^ 2 := by ring
          _ ≤ r * 1 := by gcongr
          _ = r := mul_one r
      have hC8 : C₈ * r ^ 3 ≤ |C₈| * r := by
        calc C₈ * r ^ 3 ≤ |C₈| * r ^ 3 := by gcongr; exact le_abs_self C₈
          _ ≤ |C₈| * r := by gcongr
      have e : deriv w r / w r - 1 / r = (deriv w r / w r - (1 / r - r / 4)) - r / 4 := by ring
      rw [e]
      calc |deriv w r / w r - (1 / r - r / 4) - r / 4|
          ≤ |deriv w r / w r - (1 / r - r / 4)| + |r / 4| := abs_sub _ _
        _ ≤ |C₈| * r + r / 4 := by
            rw [abs_of_pos (by positivity : 0 < r / 4)]; linarith
        _ = (1 / 4 + |C₈|) * r := by ring
        _ ≤ C₁ * r := by gcongr; exact le_max_left _ _
    · have h1 := hw.logDeriv_pos hr0
      have h2 := hw.logDeriv_lt_inv hr0
      rw [abs_of_neg (by linarith)]
      have h3 : 1 / r ≤ 1 / ρ' ^ 2 * r := by
        have hsq : ρ' ^ 2 ≤ r ^ 2 := pow_le_pow_left₀ hρ'0.le h 2
        rw [div_le_iff₀ hr0, show 1 / ρ' ^ 2 * r * r = r ^ 2 / ρ' ^ 2 by ring,
          le_div_iff₀ (by positivity)]
        linarith
      have h4 : 1 / ρ' ^ 2 * r ≤ C₁ * r := by gcongr; exact le_max_right _ _
      linarith
  set C₂ := 3 * C₁ + C₁ ^ 2 + 1 with hC₂
  -- second bound on `(0, 1]`
  have hB : ∀ r ∈ Ioc (0 : ℝ) 1, |deriv (fun s ↦ deriv w s / w s) r + 1 / r ^ 2| ≤ C₂ := by
    intro r ⟨hr0, hr1⟩
    set e := deriv w r / w r - 1 / r with he
    have key : deriv (fun s ↦ deriv w s / w s) r + 1 / r ^ 2 =
        -3 * (e / r) - e ^ 2 - (1 - w r ^ 2) := by
      rw [hw.deriv_logDeriv_eq hr0, he]
      field_simp
      ring
    have hea := hA r ⟨hr0, hr1⟩
    have h1 : |e / r| ≤ C₁ := by
      rw [abs_div, abs_of_pos hr0, div_le_iff₀ hr0]; exact hea
    have h2 : e ^ 2 ≤ C₁ ^ 2 := by
      have : |e| ≤ C₁ := hea.trans (by nlinarith)
      nlinarith [sq_abs e, abs_nonneg e]
    have h3 := hw.pos hr0
    have h4 := hw.lt_one hr0
    have h5 : 0 ≤ 1 - w r ^ 2 := by nlinarith
    have h6 : 1 - w r ^ 2 ≤ 1 := by nlinarith
    have h7 := abs_le.mp h1
    rw [key, abs_le]
    constructor <;> nlinarith [sq_nonneg e]
  -- bounds on `[1, ∞)`
  set R' := max R 1 with hR'
  have hR'1 : 1 ≤ R' := le_max_right _ _
  set Ca := max (R' ^ 2) ((1 + |C₉|) / c) with hCa
  have hCa0 : 0 ≤ Ca := (by positivity : (0 : ℝ) ≤ R' ^ 2).trans (le_max_left _ _)
  have hwc : ∀ r, 1 ≤ r → c ≤ w r := fun r hr ↦ by
    have := (hbm r (by linarith)).1
    rwa [min_eq_right hr, mul_one] at this
  have hD : ∀ r, 1 ≤ r → |deriv w r / w r| ≤ Ca / r ^ 3 := by
    intro r hr
    have hr0 : 0 < r := by linarith
    rw [abs_of_pos (hw.logDeriv_pos hr0)]
    rcases le_total r R' with h | h
    · have h1 := hw.logDeriv_lt_inv hr0
      have h2 : 1 / r ≤ R' ^ 2 / r ^ 3 := by
        have hsq : r ^ 2 ≤ R' ^ 2 := pow_le_pow_left₀ hr0.le h 2
        rw [div_le_div_iff₀ hr0 (by positivity)]
        calc 1 * r ^ 3 = r ^ 2 * r := by ring
          _ ≤ R' ^ 2 * r := by gcongr
      have h3 : R' ^ 2 / r ^ 3 ≤ Ca / r ^ 3 := by gcongr; exact le_max_left _ _
      linarith
    · have hb := (hb9 r ((le_max_left R 1).trans h)).2.2.1
      have h1 : deriv w r ≤ (1 + |C₉|) / r ^ 3 := by
        have := (abs_le.mp hb).2
        have h5 : C₉ / r ^ 5 ≤ |C₉| / r ^ 3 := by
          rw [div_le_div_iff₀ (by positivity) (by positivity)]
          have : r ^ 3 ≤ r ^ 5 := pow_le_pow_right₀ hr (by norm_num)
          have := le_abs_self C₉
          have := abs_nonneg C₉
          nlinarith [pow_pos hr0 3]
        have e : (1 + |C₉|) / r ^ 3 = 1 / r ^ 3 + |C₉| / r ^ 3 := by ring
        linarith
      have hwr := hwc r hr
      have hdp := hw.deriv_pos hr0
      calc deriv w r / w r ≤ deriv w r / c := by gcongr
        _ ≤ (1 + |C₉|) / r ^ 3 / c := by gcongr
        _ = (1 + |C₉|) / c / r ^ 3 := by ring
        _ ≤ Ca / r ^ 3 := by gcongr; exact le_max_right _ _
  set Cd := max (4 * R' ^ 4) ((3 + |C₉|) / c + Ca ^ 2) with hCd
  have hE : ∀ r, 1 ≤ r → |deriv (fun s ↦ deriv w s / w s) r| ≤ Cd / r ^ 4 := by
    intro r hr
    have hr0 : 0 < r := by linarith
    have ha0 := hw.logDeriv_pos hr0
    have ha1 := hw.logDeriv_lt_inv hr0
    rcases le_total r R' with h | h
    · rw [hw.deriv_logDeriv_eq hr0]
      have h1 : 1 / r ≤ 1 := by rw [div_le_one hr0]; exact hr
      have h2 : 1 / r ^ 2 ≤ 1 := by rw [div_le_one (by positivity)]; nlinarith
      have h3 : 0 < 1 / r ^ 2 := by positivity
      have h4 := hw.pos hr0
      have h5 := hw.lt_one hr0
      have h6 : 0 ≤ 1 - w r ^ 2 := by nlinarith
      have h7 : 1 - w r ^ 2 ≤ 1 := by nlinarith
      have h8 : 0 < deriv w r / w r / r := by positivity
      have h9 : deriv w r / w r / r ≤ 1 := by
        rw [div_le_one hr0]; linarith
      have h10 : (deriv w r / w r) ^ 2 ≤ 1 := pow_le_one₀ ha0.le (by linarith)
      have h10' : 0 ≤ (deriv w r / w r) ^ 2 := sq_nonneg _
      have h11 : 4 ≤ Cd / r ^ 4 := by
        rw [le_div_iff₀ (by positivity)]
        have : r ^ 4 ≤ R' ^ 4 := by gcongr
        have hm := le_max_left (4 * R' ^ 4) ((3 + |C₉|) / c + Ca ^ 2)
        calc 4 * r ^ 4 ≤ 4 * R' ^ 4 := by gcongr
          _ ≤ Cd := hm
      rw [abs_le]
      constructor <;> linarith
    · rw [deriv_logDeriv hw hr0]
      have hb := (hb9 r ((le_max_left R 1).trans h)).2.2.2
      have h1 : |deriv (deriv w) r| ≤ (3 + |C₉|) / r ^ 4 := by
        have e : deriv (deriv w) r = (deriv (deriv w) r + 3 / r ^ 4) - 3 / r ^ 4 := by ring
        rw [e]
        calc |deriv (deriv w) r + 3 / r ^ 4 - 3 / r ^ 4|
            ≤ |deriv (deriv w) r + 3 / r ^ 4| + |3 / r ^ 4| := abs_sub _ _
          _ ≤ C₉ / r ^ 6 + 3 / r ^ 4 := by
              rw [abs_of_pos (by positivity : (0 : ℝ) < 3 / r ^ 4)]; linarith
          _ ≤ |C₉| / r ^ 4 + 3 / r ^ 4 := by
              have : C₉ / r ^ 6 ≤ |C₉| / r ^ 4 := by
                rw [div_le_div_iff₀ (by positivity) (by positivity)]
                have : r ^ 4 ≤ r ^ 6 := pow_le_pow_right₀ hr (by norm_num)
                have := le_abs_self C₉
                have := abs_nonneg C₉
                nlinarith [pow_pos hr0 4]
              linarith
          _ = (3 + |C₉|) / r ^ 4 := by ring
      have hwr := hwc r hr
      have hwpos := hw.pos hr0
      have h2 : |deriv (deriv w) r / w r| ≤ (3 + |C₉|) / c / r ^ 4 := by
        rw [abs_div, abs_of_pos hwpos]
        calc |deriv (deriv w) r| / w r ≤ |deriv (deriv w) r| / c := by gcongr
          _ ≤ (3 + |C₉|) / r ^ 4 / c := by gcongr
          _ = (3 + |C₉|) / c / r ^ 4 := by ring
      have h3 : (deriv w r / w r) ^ 2 ≤ Ca ^ 2 / r ^ 4 := by
        have hd := hD r hr
        rw [abs_of_pos ha0] at hd
        have hr32 : r ^ 2 ≤ r ^ 3 := pow_le_pow_right₀ hr (by norm_num)
        have : Ca / r ^ 3 ≤ Ca / r ^ 2 := div_le_div_of_nonneg_left hCa0 (by positivity) hr32
        calc (deriv w r / w r) ^ 2 ≤ (Ca / r ^ 2) ^ 2 :=
              pow_le_pow_left₀ ha0.le (hd.trans this) 2
          _ = Ca ^ 2 / r ^ 4 := by ring
      calc |deriv (deriv w) r / w r - (deriv w r / w r) ^ 2|
          ≤ |deriv (deriv w) r / w r| + |(deriv w r / w r) ^ 2| := abs_sub _ _
        _ ≤ (3 + |C₉|) / c / r ^ 4 + Ca ^ 2 / r ^ 4 := by
            rw [abs_of_nonneg (sq_nonneg (deriv w r / w r))]; linarith
        _ = ((3 + |C₉|) / c + Ca ^ 2) / r ^ 4 := by ring
        _ ≤ Cd / r ^ 4 := by gcongr; exact le_max_right _ _
  set M := max (max C₁ C₂) (max Ca Cd) with hM
  have hM1 : C₁ ≤ M := (le_max_left _ _).trans (le_max_left _ _)
  have hM2 : C₂ ≤ M := (le_max_right _ _).trans (le_max_left _ _)
  have hM3 : Ca ≤ M := (le_max_left _ _).trans (le_max_right _ _)
  have hM4 : Cd ≤ M := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨M, fun r hr ↦ ⟨?_, ?_⟩, fun r hr ↦ ⟨?_, ?_⟩⟩
  · exact (hA r hr).trans (mul_le_mul_of_nonneg_right hM1 hr.1.le)
  · exact (hB r hr).trans hM2
  · have : 0 < r ^ 3 := by positivity
    exact (hD r hr).trans (div_le_div_of_nonneg_right hM3 this.le)
  · have : 0 < r ^ 4 := by positivity
    exact (hE r hr).trans (div_le_div_of_nonneg_right hM4 this.le)

private theorem mul_inv_pow_eq_div (r : ℝ) (n : ℕ) (a : ℝ) :
    a * r⁻¹ ^ n = a / r ^ n := by rw [inv_pow, div_eq_mul_inv]

private theorem deficit_bounds {r K : ℝ} (hr : 1 ≤ r)
    (h : |w r - (1 - 1 / (2 * r ^ 2))| ≤ K / r ^ 4) :
    |1 - w r - r⁻¹ ^ 2 / 2| ≤ |K| * r⁻¹ ^ 4 ∧
      1 - w r ≤ (1 / 2 + |K|) * r⁻¹ ^ 2 := by
  have hr₀ : 0 < r := zero_lt_one.trans_le hr
  let t := r⁻¹
  have ht₀ : 0 < t := inv_pos.mpr hr₀
  have ht₁ : t ≤ 1 := inv_le_one_of_one_le₀ hr
  have he : 1 / (2 * r ^ 2) = t ^ 2 / 2 := by dsimp [t]; field_simp
  have h₁ : |1 - w r - t ^ 2 / 2| ≤ |K| * t ^ 4 := by
    rw [show 1 - w r - t ^ 2 / 2 = -(w r - (1 - t ^ 2 / 2)) by ring, abs_neg,
      ← he, mul_inv_pow_eq_div]
    exact h.trans (div_le_div_of_nonneg_right (le_abs_self K) (by positivity))
  have h₂ : |K| * t ^ 4 ≤ |K| * t ^ 2 :=
    mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one ht₀.le ht₁ (by norm_num)) (abs_nonneg _)
  exact ⟨h₁, by linarith [(le_abs_self _).trans (h₁.trans h₂)]⟩

private theorem sharp_sq_deficit_bound (hw : IsVortexProfile w) {r K : ℝ} (hr : 1 ≤ r)
    (h : |w r - (1 - 1 / (2 * r ^ 2))| ≤ K / r ^ 4) :
    |1 - w r ^ 2 - 1 / r ^ 2| ≤ (2 * |K| + (1 / 2 + |K|) ^ 2) / r ^ 4 := by
  let t := r⁻¹
  let v := 1 - w r
  have hv : 0 < v := sub_pos.mpr (hw.lt_one (zero_lt_one.trans_le hr))
  obtain ⟨h₁, h₂⟩ := deficit_bounds hr h
  have he : 1 / r ^ 2 = t ^ 2 := by rw [div_eq_mul_inv, one_mul, inv_pow]
  have hv₂ : v ^ 2 ≤ (1 / 2 + |K|) ^ 2 * t ^ 4 := by
    calc v ^ 2 ≤ ((1 / 2 + |K|) * t ^ 2) ^ 2 := pow_le_pow_left₀ hv.le h₂ 2
      _ = _ := by ring
  rw [he, show 1 - w r ^ 2 - t ^ 2 = 2 * (v - t ^ 2 / 2) - v ^ 2 by dsimp [v]; ring]
  calc
    _ ≤ |2 * (v - t ^ 2 / 2)| + |v ^ 2| := abs_sub _ _
    _ = 2 * |v - t ^ 2 / 2| + v ^ 2 := by
      rw [abs_mul, abs_two, abs_of_nonneg (sq_nonneg v)]
    _ ≤ 2 * (|K| * t ^ 4) + (1 / 2 + |K|) ^ 2 * t ^ 4 :=
      add_le_add (mul_le_mul_of_nonneg_left h₁ (by norm_num)) hv₂
    _ = _ := by rw [← mul_inv_pow_eq_div]; change _ = _ * t ^ 4; ring

private theorem sharp_logDeriv_bound (hw : IsVortexProfile w) {r K c : ℝ} (hr : 1 ≤ r)
    (hc : 0 < c) (hwc : c ≤ w r)
    (hv : |w r - (1 - 1 / (2 * r ^ 2))| ≤ K / r ^ 4)
    (hd : |deriv w r - 1 / r ^ 3| ≤ K / r ^ 5) :
    |deriv w r / w r - 1 / r ^ 3| ≤ ((1 / 2 + 2 * |K|) / c) / r ^ 5 := by
  let t := r⁻¹
  let v := 1 - w r
  have hwr := hw.pos (zero_lt_one.trans_le hr)
  have hv₀ : 0 ≤ v := sub_nonneg.mpr (hw.lt_one (zero_lt_one.trans_le hr)).le
  have hvb := (deficit_bounds hr hv).2
  have he : 1 / r ^ 3 = t ^ 3 := by rw [div_eq_mul_inv, one_mul, inv_pow]
  rw [he, ← mul_inv_pow_eq_div] at hd
  have h₁ : |deriv w r - t ^ 3| ≤ |K| * t ^ 5 :=
    hd.trans (mul_le_mul_of_nonneg_right (le_abs_self K) (by positivity))
  have h₂ : |t ^ 3 * v| ≤ (1 / 2 + |K|) * t ^ 5 := by
    rw [abs_of_nonneg (mul_nonneg (by positivity) hv₀)]
    calc t ^ 3 * v ≤ t ^ 3 * ((1 / 2 + |K|) * t ^ 2) :=
          mul_le_mul_of_nonneg_left hvb (by positivity)
      _ = _ := by ring
  have h₃ : |deriv w r - t ^ 3 + t ^ 3 * v| ≤ (1 / 2 + 2 * |K|) * t ^ 5 :=
    (abs_add_le ..).trans ((add_le_add h₁ h₂).trans_eq (by ring))
  have hform : deriv w r / w r - t ^ 3 = (deriv w r - t ^ 3 + t ^ 3 * v) / w r := by
    dsimp only [v]
    field_simp
    ring
  rw [he, hform, abs_div, abs_of_pos hwr]
  calc
    _ ≤ (1 / 2 + 2 * |K|) * t ^ 5 / c := div_le_div₀ (by positivity) h₃ hc hwc
    _ = _ := by rw [← mul_inv_pow_eq_div]; change _ = _ * t ^ 5; ring

private theorem sharp_deriv_logDeriv_bound (hw : IsVortexProfile w) {r K c D : ℝ}
    (hr : 1 ≤ r) (hc : 0 < c) (hwc : c ≤ w r)
    (hv : |w r - (1 - 1 / (2 * r ^ 2))| ≤ K / r ^ 4)
    (hd : |deriv (deriv w) r + 3 / r ^ 4| ≤ K / r ^ 6)
    (hD : |deriv w r / w r| ≤ D / r ^ 3) :
    |deriv (fun s ↦ deriv w s / w s) r + 3 / r ^ 4| ≤
      ((|K| + 3 * (1 / 2 + |K|)) / c + D ^ 2) / r ^ 6 := by
  let t := r⁻¹
  let v := 1 - w r
  have hr₀ : 0 < r := zero_lt_one.trans_le hr
  have hwr := hw.pos hr₀
  have hv₀ : 0 ≤ v := sub_nonneg.mpr (hw.lt_one hr₀).le
  have hvb := (deficit_bounds hr hv).2
  rw [← mul_inv_pow_eq_div, ← mul_inv_pow_eq_div] at hd
  have h₁ : |deriv (deriv w) r + 3 * t ^ 4| ≤ |K| * t ^ 6 :=
    hd.trans (mul_le_mul_of_nonneg_right (le_abs_self K) (by positivity))
  have h₂ : |3 * t ^ 4 * v| ≤ 3 * (1 / 2 + |K|) * t ^ 6 := by
    rw [abs_of_nonneg (mul_nonneg (by positivity) hv₀)]
    calc 3 * t ^ 4 * v ≤ 3 * t ^ 4 * ((1 / 2 + |K|) * t ^ 2) :=
          mul_le_mul_of_nonneg_left hvb (by positivity)
      _ = _ := by ring
  have h₃ : |deriv (deriv w) r + 3 * t ^ 4 - 3 * t ^ 4 * v| ≤
      (|K| + 3 * (1 / 2 + |K|)) * t ^ 6 :=
    (abs_sub _ _).trans ((add_le_add h₁ h₂).trans_eq (by ring))
  have h₄ : (deriv w r / w r) ^ 2 ≤ D ^ 2 * t ^ 6 := by
    rw [← mul_inv_pow_eq_div] at hD
    calc (deriv w r / w r) ^ 2 = |deriv w r / w r| ^ 2 := (sq_abs _).symm
      _ ≤ (D * t ^ 3) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hD 2
      _ = _ := by ring
  have hform : deriv (deriv w) r / w r - (deriv w r / w r) ^ 2 + 3 * t ^ 4 =
      (deriv (deriv w) r + 3 * t ^ 4 - 3 * t ^ 4 * v) / w r - (deriv w r / w r) ^ 2 := by
    dsimp only [v]
    field_simp
    ring
  rw [deriv_logDeriv hw hr₀, ← mul_inv_pow_eq_div r 4 3, hform]
  calc
    _ ≤ |(deriv (deriv w) r + 3 * t ^ 4 - 3 * t ^ 4 * v) / w r| +
        |(deriv w r / w r) ^ 2| := abs_sub _ _
    _ ≤ (|K| + 3 * (1 / 2 + |K|)) * t ^ 6 / c + D ^ 2 * t ^ 6 := by
      rw [abs_div, abs_of_pos hwr, abs_of_nonneg (sq_nonneg (deriv w r / w r))]
      exact add_le_add (div_le_div₀ (by positivity) h₃ hc hwc) h₄
    _ = _ := by rw [← mul_inv_pow_eq_div]; change _ = _ * t ^ 6; ring

/-- Extend a power bound at infinity to the whole ray using continuity on a compact interval. -/
private theorem exists_div_pow_bound_of_eventually {f : ℝ → ℝ} {C : ℝ} {n : ℕ}
    (hf : ContinuousOn f (Ici 1)) (h : ∀ᶠ r in atTop, |f r| ≤ C / r ^ n) :
    ∃ B : ℝ, ∀ r, 1 ≤ r → |f r| ≤ B / r ^ n := by
  obtain ⟨R, hR⟩ := eventually_atTop.mp h
  let T := max R 1
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := (1 : ℝ)) (b := T)).exists_bound_of_continuousOn
    (hf.mono Icc_subset_Ici_self)
  refine ⟨max C (max M 0 * T ^ n), fun r hr ↦ ?_⟩
  have hr₀ : 0 < r := zero_lt_one.trans_le hr
  by_cases hrT : r ≤ T
  · have hb : |f r| ≤ M := by simpa only [Real.norm_eq_abs] using hM r ⟨hr, hrT⟩
    rw [le_div_iff₀ (pow_pos hr₀ n)]
    exact (mul_le_mul (hb.trans (le_max_left ..)) (pow_le_pow_left₀ hr₀.le hrT n)
      (pow_nonneg hr₀.le n) (le_max_right ..)).trans (le_max_right ..)
  · exact (hR r ((le_max_left R 1).trans (le_of_not_ge hrT))).trans
      (div_le_div_of_nonneg_right (le_max_left ..) (pow_nonneg hr₀.le n))

/-- **Sharp asymptotics at infinity** (blueprint V12, for T1, T3, H2): on `[1, ∞)`,
`1 − w² = r⁻² + O(r⁻⁴)`, `w'/w = r⁻³ + O(r⁻⁵)` and `(w'/w)' = −3r⁻⁴ + O(r⁻⁶)`. -/
theorem IsVortexProfile.exists_sharp_infinity (hw : IsVortexProfile w) :
    ∃ C : ℝ, ∀ r, 1 ≤ r →
      |1 - w r ^ 2 - 1 / r ^ 2| ≤ C / r ^ 4 ∧
      |deriv w r / w r - 1 / r ^ 3| ≤ C / r ^ 5 ∧
      |deriv (fun s ↦ deriv w s / w s) r + 3 / r ^ 4| ≤ C / r ^ 6 := by
  obtain ⟨R, K, _, hK⟩ := hw.exists_infinity_bounds
  obtain ⟨c, _, hc, hbound⟩ := hw.exists_bound_min
  obtain ⟨D, _, hD⟩ := hw.exists_logDeriv_bounds
  have hct : ∀ r ≥ (1 : ℝ), c ≤ w r := by
    intro r hr
    simpa only [min_eq_right hr, mul_one] using (hbound r (zero_lt_one.trans_le hr)).1
  have hsub : Ici (1 : ℝ) ⊆ Ioi 0 :=
    fun _ hr ↦ mem_Ioi.mpr (zero_lt_one.trans_le (mem_Ici.mp hr))
  have hwp := hw.contDiffOn.continuousOn.mono hsub
  have hap := hw.contDiffOn_logDeriv.continuousOn.mono hsub
  have had := (hw.contDiffOn_logDeriv.continuousOn_deriv_of_isOpen isOpen_Ioi
    (by simp : (1 : ℕ∞ω) ≤ ∞)).mono hsub
  have hp (k : ℕ) (a : ℝ) : ContinuousOn (fun r : ℝ ↦ a / r ^ k) (Ici 1) :=
    continuousOn_const.div (continuousOn_pow k)
      (fun r hr ↦ pow_ne_zero k ((zero_lt_one.trans_le hr).ne'))
  have hlarge : ∀ᶠ r : ℝ in atTop, 1 ≤ r ∧ R ≤ r :=
    (eventually_ge_atTop (1 : ℝ)).and (eventually_ge_atTop R)
  obtain ⟨C₁, h₁⟩ := exists_div_pow_bound_of_eventually
    ((continuousOn_const.sub (hwp.pow 2)).sub (hp 2 1))
    (hlarge.mono fun r hr ↦ sharp_sq_deficit_bound hw hr.1 (hK r hr.2).1)
  obtain ⟨C₂, h₂⟩ := exists_div_pow_bound_of_eventually (hap.sub (hp 3 1))
    (hlarge.mono fun r hr ↦ sharp_logDeriv_bound hw hr.1 hc (hct r hr.1)
      (hK r hr.2).1 (hK r hr.2).2.2.1)
  obtain ⟨C₃, h₃⟩ := exists_div_pow_bound_of_eventually (had.add (hp 4 3))
    (hlarge.mono fun r hr ↦ sharp_deriv_logDeriv_bound hw hr.1 hc (hct r hr.1)
      (hK r hr.2).1 (hK r hr.2).2.2.2 (hD r hr.1).1)
  let C := max C₁ (max C₂ C₃)
  have hC (r : ℝ) (hr : 1 ≤ r) (n : ℕ) {B : ℝ} (hB : B ≤ C) :
      B / r ^ n ≤ C / r ^ n := div_le_div_of_nonneg_right hB (by positivity)
  exact ⟨C, fun r hr ↦ ⟨(h₁ r hr).trans (hC r hr 4 (le_max_left ..)),
    (h₂ r hr).trans (hC r hr 5 ((le_max_left ..).trans (le_max_right ..))),
    (h₃ r hr).trans (hC r hr 6 ((le_max_right ..).trans (le_max_right ..)))⟩⟩

end GLSolvability
