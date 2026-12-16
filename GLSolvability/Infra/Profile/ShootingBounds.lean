/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GLSolvability.Infra.Profile.ProfileODE

/-!
# Comparison bounds for the shooting argument

Node V4 of `BLUEPRINT.md`, first part: facts about a solution `w` of the profile equation (1.3) on
an interval `(0, t)` with `w(r)/r → α` at `0` (in the quantitative form `|w − αr| ≤ C r³`,
`|w' − α| ≤ C r²` near `0`), used to show that the two shooting sets are open and nonempty without
Bessel functions.

* With `φ = r² w' − r w`, (1.3) gives `φ' = −r² (1 − w²) w`. While `0 < w < 1`, `φ` decreases from
  `φ(0+) = 0`, so `r w' ≤ w` and `w/r ≤ α`; and `φ + α r⁴/4` increases, so
  `w ≥ α r − α r³/8` (`shooting_bounds`).
* Large slopes: if `α ≥ 2`, `w(1) ≥ 7α/8 > 1`, so `0 < w < 1` cannot hold up to `r = 1`.
* Small slopes: if `α ≤ 1/6` and `w' > 0`, `0 < w < 1` up to `r = 3`, then `w ≤ 1/2` and
  `(r w')' = r w (1/r² − 1 + w²) ≤ −r w(2)/2` on `[2, 3]`, while `2 w'(2) ≤ w(2)`; integrating
  gives `3 w'(3) ≤ −w(2)/4 < 0`, a contradiction.
* At a first critical point `T` (`w' > 0` before, `w(T) > 0`), `w''(T) < 0` and `T > 1`; at a first
  time `T` with `w(T) = 1`, `w'(T) > 0` (Chen–Elliott–Qi [1, Lemmas 2.5, 2.6]).
* A solution on `(0, ∞)` with `0 < w < 1` and `w' > 0` tends to `1` ([1, Lemma 2.3]).

## Main results

* `GLSolvability.SolvesProfileODE.shooting_bounds`
* `GLSolvability.SolvesProfileODE.false_of_two_le_slope`
* `GLSolvability.SolvesProfileODE.false_of_slope_le`
* `GLSolvability.SolvesProfileODE.deriv_deriv_neg_of_first_critical`
* `GLSolvability.SolvesProfileODE.deriv_pos_of_first_eq_one`
* `GLSolvability.SolvesProfileODE.tendsto_one_of_deriv_pos`
-/

@[expose] public section

open Set Filter Topology

namespace GLSolvability

private theorem hasDerivAt_of_solves {w : ℝ → ℝ} {s : Set ℝ} (hs : IsOpen s)
    (hw : SolvesProfileODE w s) {r : ℝ} (hr : r ∈ s) : HasDerivAt w (deriv w r) r :=
  ((hw.1.contDiffAt (hs.mem_nhds hr)).differentiableAt (by norm_num)).hasDerivAt

private theorem hasDerivAt_deriv_of_solves {w : ℝ → ℝ} {s : Set ℝ} (hs : IsOpen s)
    (hw : SolvesProfileODE w s) {r : ℝ} (hr : r ∈ s) :
    HasDerivAt (deriv w) (deriv (deriv w) r) r := by
  have hd : ContDiffOn ℝ 1 (deriv w) s := hw.1.deriv_of_isOpen hs (by norm_num)
  exact ((hd.contDiffAt (hs.mem_nhds hr)).differentiableAt (by norm_num)).hasDerivAt

private theorem deriv_deriv_eq_of_solves {w : ℝ → ℝ} {s : Set ℝ} (hw : SolvesProfileODE w s)
    {r : ℝ} (hr : r ∈ s) :
    deriv (deriv w) r = w r / r ^ 2 - deriv w r / r - (1 - w r ^ 2) * w r := by
  have he := hw.2 r hr
  simp only [div_eq_mul_inv] at he ⊢
  linear_combination he

/-- Monotonicity from `0+`: `f' ≥ 0` on `(0, r)` and `f → L` at `0+` give `L ≤ f r`. -/
private theorem le_of_hasDerivAt_nonneg {f f' : ℝ → ℝ} {r L : ℝ} (hr : 0 < r)
    (hf : ∀ x ∈ Ioc 0 r, HasDerivAt f (f' x) x) (hf' : ∀ x ∈ Ioo 0 r, 0 ≤ f' x)
    (hL : Tendsto f (𝓝[>] 0) (𝓝 L)) : L ≤ f r := by
  have hmono : MonotoneOn f (Ioc 0 r) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (f' := f') (convex_Ioc 0 r)
      (fun x hx ↦ (hf x hx).continuousAt.continuousWithinAt) (fun x hx ↦ ?_) (fun x hx ↦ ?_)
    · rw [interior_Ioc] at hx ⊢
      exact (hf x (Ioo_subset_Ioc_self hx)).hasDerivWithinAt
    · rw [interior_Ioc] at hx
      exact hf' x hx
  refine le_of_tendsto hL ?_
  filter_upwards [Ioo_mem_nhdsGT hr] with x hx
  exact hmono (Ioo_subset_Ioc_self hx) ⟨hr, le_rfl⟩ hx.2.le

private theorem tendsto_of_abs_le_pow {f : ℝ → ℝ} {L K ρ : ℝ} {n : ℕ} (hn : n ≠ 0) (hρ : 0 < ρ)
    (h : ∀ x ∈ Ioo 0 ρ, |f x - L| ≤ K * x ^ n) : Tendsto f (𝓝[>] 0) (𝓝 L) := by
  have hK : Tendsto (fun x : ℝ ↦ K * x ^ n) (𝓝[>] 0) (𝓝 0) := by
    have h' : Tendsto (fun x : ℝ ↦ K * x ^ n) (𝓝 0) (𝓝 (K * 0 ^ n)) :=
      (continuous_const.mul (continuous_pow n)).tendsto 0
    rw [zero_pow hn, mul_zero] at h'
    exact h'.mono_left nhdsWithin_le_nhds
  have h2 : Tendsto (fun x ↦ f x - L) (𝓝[>] 0) (𝓝 0) := by
    refine squeeze_zero_norm' ?_ hK
    filter_upwards [Ioo_mem_nhdsGT hρ] with x hx
    rw [Real.norm_eq_abs]
    exact h x hx
  simpa using h2.add_const L

/-- `(r w')' = r w (1/r² − 1 + w²)`. -/
private theorem hasDerivAt_mul_deriv' {w : ℝ → ℝ} {s : Set ℝ} {x : ℝ} (hs : IsOpen s)
    (hw : SolvesProfileODE w s) (hx : x ∈ s) (hx0 : x ≠ 0) :
    HasDerivAt (fun r ↦ r * deriv w r) (x * w x * (1 / x ^ 2 - 1 + w x ^ 2)) x := by
  have h := (hasDerivAt_id' x).mul (hasDerivAt_deriv_of_solves hs hw hx)
  refine h.congr_deriv ?_
  rw [deriv_deriv_eq_of_solves hw hx]
  field_simp
  ring

private theorem hasDerivAt_mul_deriv {w : ℝ → ℝ} {t x : ℝ} (hw : SolvesProfileODE w (Ioo 0 t))
    (hx : x ∈ Ioo 0 t) :
    HasDerivAt (fun r ↦ r * deriv w r) (x * w x * (1 / x ^ 2 - 1 + w x ^ 2)) x :=
  hasDerivAt_mul_deriv' isOpen_Ioo hw hx hx.1.ne'

/-- A point just left of `T` with a property that holds eventually in `𝓝[<] T`. -/
private theorem exists_left {p : ℝ → Prop} {a T : ℝ} (haT : a < T) (h : ∀ᶠ x in 𝓝[<] T, p x) :
    ∃ x ∈ Ioo a T, p x :=
  (h.and (Ioo_mem_nhdsLT haT)).exists.imp fun _ hx ↦ ⟨hx.2, hx.1⟩

/-- **Comparison bounds while `0 < w < 1`** (blueprint V4): `r w' ≤ w`, `w ≤ α r` and
`α r − α r³/8 ≤ w` on `(0, t)`. -/
theorem SolvesProfileODE.shooting_bounds {w : ℝ → ℝ} {t α ρ C : ℝ}
    (hw : SolvesProfileODE w (Ioo 0 t)) (hpos : ∀ r ∈ Ioo 0 t, 0 < w r)
    (hlt : ∀ r ∈ Ioo 0 t, w r < 1) (hρ : 0 < ρ)
    (h0 : ∀ r ∈ Ioo 0 ρ, |w r - α * r| ≤ C * r ^ 3 ∧ |deriv w r - α| ≤ C * r ^ 2) :
    ∀ r ∈ Ioo 0 t, r * deriv w r ≤ w r ∧ w r ≤ α * r ∧ α * r - α / 8 * r ^ 3 ≤ w r := by
  have hsub {r : ℝ} (hr : r ∈ Ioo 0 t) : Ioc 0 r ⊆ Ioo 0 t :=
    fun x hx ↦ ⟨hx.1, hx.2.trans_lt hr.2⟩
  have hsub' {r : ℝ} (hr : r ∈ Ioo 0 t) : Ioo 0 r ⊆ Ioo 0 t :=
    Ioo_subset_Ioc_self.trans (hsub hr)
  have hd1 {x : ℝ} (hx : x ∈ Ioo 0 t) : HasDerivAt w (deriv w x) x :=
    hasDerivAt_of_solves isOpen_Ioo hw hx
  have hd2 {x : ℝ} (hx : x ∈ Ioo 0 t) : HasDerivAt (deriv w) (deriv (deriv w) x) x :=
    hasDerivAt_deriv_of_solves isOpen_Ioo hw hx
  -- `φ = r² w' − r w`
  set φ : ℝ → ℝ := fun x ↦ x ^ 2 * deriv w x - x * w x with hφ
  have hφd {x : ℝ} (hx : x ∈ Ioo 0 t) :
      HasDerivAt φ (-(x ^ 2 * (1 - w x ^ 2) * w x)) x := by
    have h := ((hasDerivAt_pow 2 x).mul (hd2 hx)).sub ((hasDerivAt_id' x).mul (hd1 hx))
    refine h.congr_deriv ?_
    rw [deriv_deriv_eq_of_solves hw hx]
    have hx0 : x ≠ 0 := hx.1.ne'
    field_simp
    push_cast
    ring
  have hφ0 : Tendsto φ (𝓝[>] 0) (𝓝 0) := by
    refine tendsto_of_abs_le_pow (L := 0) (K := 2 * C) (n := 4) (by norm_num) hρ fun x hx ↦ ?_
    obtain ⟨h1, h2⟩ := h0 x hx
    have he : φ x - 0 = x ^ 2 * (deriv w x - α) - x * (w x - α * x) := by
      simp only [hφ]; ring
    rw [he]
    calc
      _ ≤ |x ^ 2 * (deriv w x - α)| + |x * (w x - α * x)| := abs_sub _ _
      _ = x ^ 2 * |deriv w x - α| + x * |w x - α * x| := by
        rw [abs_mul, abs_mul, abs_of_nonneg (sq_nonneg x), abs_of_pos hx.1]
      _ ≤ x ^ 2 * (C * x ^ 2) + x * (C * x ^ 3) := by
        gcongr
        exact hx.1.le
      _ = 2 * C * x ^ 4 := by ring
  -- step (a): `φ ≤ 0`
  have hφle : ∀ r ∈ Ioo 0 t, φ r ≤ 0 := by
    intro r hr
    have h := le_of_hasDerivAt_nonneg (f := fun x ↦ -φ x)
      (f' := fun x ↦ x ^ 2 * (1 - w x ^ 2) * w x) hr.1
      (fun x hx ↦ by
        have h := (hφd (hsub hr hx)).neg
        simp only [neg_neg] at h
        exact h) (fun x hx ↦ ?_) hφ0.neg
    · simpa using h
    · have h1 := hpos x (hsub' hr hx)
      have h2 := hlt x (hsub' hr hx)
      have h3 : 0 ≤ 1 - w x ^ 2 := by nlinarith
      positivity
  -- `w/r → α`
  have hu0 : Tendsto (fun x ↦ w x / x) (𝓝[>] 0) (𝓝 α) := by
    refine tendsto_of_abs_le_pow (K := C) (n := 2) (by norm_num) hρ fun x hx ↦ ?_
    have h1 := (h0 x hx).1
    have hx0 : 0 < x := hx.1
    have he : w x / x - α = (w x - α * x) / x := by field_simp
    rw [he, abs_div, abs_of_pos hx0, div_le_iff₀ hx0]
    calc _ ≤ C * x ^ 3 := h1
      _ = C * x ^ 2 * x := by ring
  have hud {x : ℝ} (hx : x ∈ Ioo 0 t) :
      HasDerivAt (fun x ↦ w x / x) (φ x / x ^ 3) x := by
    have h := (hd1 hx).div (hasDerivAt_id' x) hx.1.ne'
    refine h.congr_deriv ?_
    have hx0 : x ≠ 0 := hx.1.ne'
    simp only [hφ]
    field_simp
  -- step (b): `w ≤ α r`
  have hle : ∀ r ∈ Ioo 0 t, w r ≤ α * r := by
    intro r hr
    have h := le_of_hasDerivAt_nonneg (f := fun x ↦ -(w x / x)) (f' := fun x ↦ -(φ x / x ^ 3))
      hr.1 (fun x hx ↦ (hud (hsub hr hx)).neg) (fun x hx ↦ ?_) hu0.neg
    · have h' : w r / r ≤ α := by simpa using h
      rw [div_le_iff₀ hr.1] at h'
      linarith
    · have := hφle x (hsub' hr hx)
      have : 0 < x ^ 3 := pow_pos hx.1 3
      have : φ x / x ^ 3 ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by assumption) this.le
      linarith
  -- step (c): `φ ≥ −α r⁴/4`
  have hψ : ∀ r ∈ Ioo 0 t, -(α / 4 * r ^ 4) ≤ φ r := by
    intro r hr
    have h := le_of_hasDerivAt_nonneg (f := fun x ↦ φ x + α / 4 * x ^ 4)
      (f' := fun x ↦ -(x ^ 2 * (1 - w x ^ 2) * w x) + α * x ^ 3) hr.1
      (fun x hx ↦ ?_) (fun x hx ↦ ?_) (by simpa using hφ0.add (tendsto_of_abs_le_pow
        (f := fun x : ℝ ↦ α / 4 * x ^ 4) (L := 0) (K := |α| / 4) (n := 4) (by norm_num) one_pos
        fun x hx ↦ by
          rw [sub_zero, abs_mul, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 4),
            abs_of_nonneg (by positivity : (0 : ℝ) ≤ x ^ 4)]))
    · linarith
    · have h := (hφd (hsub hr hx)).add ((hasDerivAt_pow 4 x).const_mul (α / 4))
      refine h.congr_deriv ?_
      push_cast
      ring
    · have hxt := hsub' hr hx
      have h1 := hpos x hxt
      have h2 := hlt x hxt
      have h3 := hle x hxt
      have hx0 := hx.1
      have hw3 : (1 - w x ^ 2) * w x ≤ α * x := by nlinarith [pow_pos h1 3]
      have := mul_le_mul_of_nonneg_left hw3 (sq_nonneg x)
      nlinarith
  -- step (d): `w ≥ α r − α r³/8`
  refine fun r hr ↦ ⟨?_, hle r hr, ?_⟩
  · have h := hφle r hr
    simp only [hφ] at h
    nlinarith [hr.1]
  · have h := le_of_hasDerivAt_nonneg (f := fun x ↦ w x / x - α + α / 8 * x ^ 2)
      (f' := fun x ↦ φ x / x ^ 3 + α / 4 * x) hr.1 (fun x hx ↦ ?_) (fun x hx ↦ ?_)
      (L := 0) ?_
    · have h' : α - α / 8 * r ^ 2 ≤ w r / r := by linarith
      rw [le_div_iff₀ hr.1] at h'
      linarith
    · have h := ((hud (hsub hr hx)).sub_const α).add ((hasDerivAt_pow 2 x).const_mul (α / 8))
      refine h.congr_deriv ?_
      push_cast
      ring
    · have hxt := hsub' hr hx
      have h1 := hψ x hxt
      have hx3 : 0 < x ^ 3 := pow_pos hx.1 3
      have he : φ x / x ^ 3 + α / 4 * x = (φ x + α / 4 * x ^ 4) / x ^ 3 := by
        field_simp
      rw [he]
      exact div_nonneg (by linarith) hx3.le
    · have h1 : Tendsto (fun x : ℝ ↦ α / 8 * x ^ 2) (𝓝[>] 0) (𝓝 0) := by
        have h' : Tendsto (fun x : ℝ ↦ α / 8 * x ^ 2) (𝓝 0) (𝓝 (α / 8 * 0 ^ 2)) :=
          (continuous_const.mul (continuous_pow 2)).tendsto 0
        simpa using h'.mono_left nhdsWithin_le_nhds
      simpa using (hu0.sub_const α).add h1

/-- **Large slopes reach `1` before `r = 1`** (blueprint V4): if `α ≥ 2`, then `0 < w < 1` cannot
hold on `(0, t)` with `t > 1`. -/
theorem SolvesProfileODE.false_of_two_le_slope {w : ℝ → ℝ} {t α ρ C : ℝ} (ht : 1 < t)
    (hw : SolvesProfileODE w (Ioo 0 t)) (hpos : ∀ r ∈ Ioo 0 t, 0 < w r)
    (hlt : ∀ r ∈ Ioo 0 t, w r < 1) (hρ : 0 < ρ)
    (h0 : ∀ r ∈ Ioo 0 ρ, |w r - α * r| ≤ C * r ^ 3 ∧ |deriv w r - α| ≤ C * r ^ 2)
    (hα : 2 ≤ α) : False := by
  have h1 : (1 : ℝ) ∈ Ioo 0 t := ⟨one_pos, ht⟩
  have h := (shooting_bounds hw hpos hlt hρ h0 1 h1).2.2
  have := hlt 1 h1
  norm_num at h
  linarith

/-- **Small slopes turn before `r = 3`** (blueprint V4): if `α ≤ 1/6`, then `w' > 0` and
`0 < w < 1` cannot all hold on `(0, t)` with `t > 3`. -/
theorem SolvesProfileODE.false_of_slope_le {w : ℝ → ℝ} {t α ρ C : ℝ} (ht : 3 < t)
    (hw : SolvesProfileODE w (Ioo 0 t)) (hpos : ∀ r ∈ Ioo 0 t, 0 < w r)
    (hlt : ∀ r ∈ Ioo 0 t, w r < 1) (hinc : ∀ r ∈ Ioo 0 t, 0 < deriv w r) (hρ : 0 < ρ)
    (h0 : ∀ r ∈ Ioo 0 ρ, |w r - α * r| ≤ C * r ^ 3 ∧ |deriv w r - α| ≤ C * r ^ 2)
    (hα : α ≤ 1 / 6) : False := by
  have hb := shooting_bounds hw hpos hlt hρ h0
  have hsub : Icc (2 : ℝ) 3 ⊆ Ioo 0 t := fun x hx ↦ ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have h2 : (2 : ℝ) ∈ Icc (2 : ℝ) 3 := ⟨le_rfl, by norm_num⟩
  have h3 : (3 : ℝ) ∈ Icc (2 : ℝ) 3 := ⟨by norm_num, le_rfl⟩
  -- `w` is increasing on `[2, 3]`
  have hmono : MonotoneOn w (Icc 2 3) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 2 3)
      (fun x hx ↦ (hasDerivAt_of_solves isOpen_Ioo hw (hsub hx)).continuousAt.continuousWithinAt)
      (fun x hx ↦ ?_) (fun x hx ↦ ?_)
    · rw [interior_Icc] at hx
      exact (hasDerivAt_of_solves isOpen_Ioo hw (hsub (Ioo_subset_Icc_self hx))).differentiableAt
        |>.differentiableWithinAt
    · rw [interior_Icc] at hx
      exact (hinc x (hsub (Ioo_subset_Icc_self hx))).le
  -- `f = r w' + w(2) r²/4` is antitone on `[2, 3]`
  set f : ℝ → ℝ := fun x ↦ x * deriv w x + w 2 / 4 * x ^ 2 with hf
  have hfd {x : ℝ} (hx : x ∈ Icc (2 : ℝ) 3) :
      HasDerivAt f (deriv w x + x * deriv (deriv w) x + w 2 / 2 * x) x := by
    have h := ((hasDerivAt_id' x).mul (hasDerivAt_deriv_of_solves isOpen_Ioo hw (hsub hx))).add
      ((hasDerivAt_pow 2 x).const_mul (w 2 / 4))
    refine h.congr_deriv ?_
    push_cast
    ring
  have hanti : AntitoneOn f (Icc 2 3) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos
      (f' := fun x ↦ deriv w x + x * deriv (deriv w) x + w 2 / 2 * x) (convex_Icc 2 3)
      (fun x hx ↦ (hfd hx).continuousAt.continuousWithinAt)
      (fun x hx ↦ ?_) (fun x hx ↦ ?_)
    · rw [interior_Icc] at hx ⊢
      exact (hfd (Ioo_subset_Icc_self hx)).hasDerivWithinAt
    · rw [interior_Icc] at hx
      have hxI := Ioo_subset_Icc_self hx
      have hxt := hsub hxI
      rw [deriv_deriv_eq_of_solves hw hxt]
      have hx0 : 0 < x := by linarith [hx.1]
      have hwx := hpos x hxt
      have hw2 : w 2 ≤ w x := hmono h2 hxI hx.1.le
      have hw2p := hpos 2 (hsub h2)
      have hwle : w x ≤ 1 / 2 := by
        have := (hb x hxt).2.1
        nlinarith [hx.2]
      -- `x w'' + w' = x w (1/x² − 1 + w²)`
      have he : deriv w x + x * (w x / x ^ 2 - deriv w x / x - (1 - w x ^ 2) * w x) =
          x * w x * (1 / x ^ 2 - 1 + w x ^ 2) := by
        field_simp
        ring
      have hinv : 1 / x ^ 2 ≤ 1 / 4 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]
        nlinarith [hx.1]
      have hbr : 1 / x ^ 2 - 1 + w x ^ 2 ≤ -(1 / 2) := by nlinarith
      have hxw : 0 < x * w x := mul_pos hx0 hwx
      have := mul_le_mul_of_nonneg_left hbr hxw.le
      have : x * w 2 ≤ x * w x := mul_le_mul_of_nonneg_left hw2 hx0.le
      rw [he]
      nlinarith
  have hf23 := hanti h2 h3 (by norm_num)
  simp only [hf] at hf23
  have hb2 := (hb 2 (hsub h2)).1
  have hw2p := hpos 2 (hsub h2)
  have hd3 := hinc 3 (hsub h3)
  nlinarith

/-- **The first critical point** (blueprint V4; Chen–Elliott–Qi [1, Lemma 2.5]): if `w' > 0` on
`(0, T)`, `w'(T) = 0` and `w(T) > 0`, then `w''(T) < 0` and `T > 1`. -/
theorem SolvesProfileODE.deriv_deriv_neg_of_first_critical {w : ℝ → ℝ} {t T : ℝ}
    (hw : SolvesProfileODE w (Ioo 0 t)) (hT : T ∈ Ioo 0 t) (hwT : 0 < w T)
    (hd : deriv w T = 0) (hinc : ∀ r ∈ Ioo 0 T, 0 < deriv w r) :
    deriv (deriv w) T < 0 ∧ 1 < T := by
  have hT0 : 0 < T := hT.1
  have hode := deriv_deriv_eq_of_solves hw hT
  rw [hd] at hode
  -- `w''(T) = w(T) g(T)` with `g = w² + 1/r² − 1`
  have hgT : deriv (deriv w) T = w T * (w T ^ 2 + 1 / T ^ 2 - 1) := by
    rw [hode]; field_simp; ring
  have hneg : deriv (deriv w) T < 0 := by
    rcases lt_trichotomy (deriv (deriv w) T) 0 with h | h | h
    · exact h
    · -- degenerate case
      exfalso
      have hg0 : w T ^ 2 + 1 / T ^ 2 - 1 = 0 := by
        rw [h] at hgT
        rcases mul_eq_zero.mp hgT.symm with h' | h'
        · exact absurd h' hwT.ne'
        · exact h'
      set g : ℝ → ℝ := fun r ↦ w r ^ 2 + 1 / r ^ 2 - 1 with hg
      have hgd : HasDerivAt g (2 * w T * deriv w T - 2 / T ^ 3) T := by
        have h1 := ((hasDerivAt_of_solves isOpen_Ioo hw hT).pow 2)
        have h2 := ((hasDerivAt_pow 2 T).inv (pow_ne_zero 2 hT0.ne'))
        have h3 := (h1.add h2).sub_const 1
        refine (h3.congr_deriv ?_).congr_of_eventuallyEq ?_
        · field_simp
          push_cast
          ring
        · exact Eventually.of_forall fun r ↦ by simp [hg, one_div]
      have hgd' : deriv g T < 0 := by
        rw [hgd.deriv, hd]
        have : 0 < 2 / T ^ 3 := by positivity
        linarith
      have hsign := eventually_nhdsWithin_sign_eq_of_deriv_neg hgd' hg0
      have hwpos : ∀ᶠ x in 𝓝 T, 0 < w x :=
        continuousAt_const.eventually_lt
          (hasDerivAt_of_solves isOpen_Ioo hw hT).continuousAt hwT
      have hint : ∀ᶠ x in 𝓝 T, x ∈ Ioo 0 t := isOpen_Ioo.mem_nhds hT
      obtain ⟨a, haT, hev⟩ : ∃ a ∈ Ioo 0 T, ∀ x ∈ Ioo a T,
          SignType.sign (g x) = SignType.sign (T - x) ∧ 0 < w x ∧ x ∈ Ioo 0 t := by
        obtain ⟨l, u, hu, hsu⟩ := mem_nhds_iff_exists_Ioo_subset.mp ((hsign.and hwpos).and hint)
        refine ⟨max l (T / 2), ⟨by positivity, max_lt hu.1 (by linarith)⟩, fun x hx ↦ ?_⟩
        have hx' : x ∈ Ioo l u := ⟨(le_max_left _ _).trans_lt hx.1, hx.2.trans hu.2⟩
        exact ⟨(hsu hx').1.1, (hsu hx').1.2, (hsu hx').2⟩
      -- `r w'` is monotone on `[b, T]`, `b = (a + T)/2`
      set b := (a + T) / 2
      have hab : a < b := by simp only [b]; linarith [haT.2]
      have hbT : b < T := by simp only [b]; linarith [haT.2]
      have hsubI : Icc b T ⊆ Ioo 0 t :=
        fun x hx ↦ ⟨by linarith [haT.1, hx.1], hx.2.trans_lt hT.2⟩
      have hmono : MonotoneOn (fun r ↦ r * deriv w r) (Icc b T) := by
        refine monotoneOn_of_hasDerivWithinAt_nonneg
          (f' := fun x ↦ x * w x * (1 / x ^ 2 - 1 + w x ^ 2)) (convex_Icc b T)
          (fun x hx ↦ (hasDerivAt_mul_deriv hw (hsubI hx)).continuousAt.continuousWithinAt)
          (fun x hx ↦ ?_) (fun x hx ↦ ?_)
        · rw [interior_Icc] at hx ⊢
          exact (hasDerivAt_mul_deriv hw (hsubI (Ioo_subset_Icc_self hx))).hasDerivWithinAt
        · rw [interior_Icc] at hx
          obtain ⟨hs, hwx, hxt⟩ := hev x ⟨hab.trans hx.1, hx.2⟩
          have hgx : 0 < g x := by
            rwa [sign_pos (sub_pos.mpr hx.2), sign_eq_one_iff] at hs
          have hx0 : 0 < x := hxt.1
          have : 0 < x * w x * g x := by positivity
          have hge : g x = 1 / x ^ 2 - 1 + w x ^ 2 := by simp only [hg]; ring
          rw [hge] at this
          exact this.le
      have hbT' := hmono ⟨le_rfl, hbT.le⟩ ⟨hbT.le, le_rfl⟩ hbT.le
      simp only [hd, mul_zero] at hbT'
      have hb0 : 0 < b := by linarith [haT.1]
      have := mul_pos hb0 (hinc b ⟨hb0, hbT⟩)
      linarith
    · -- `w'` would be negative just left of `T`
      exfalso
      have hsign := eventually_nhdsWithin_sign_eq_of_deriv_pos h hd
      obtain ⟨x, hx, hsx⟩ := exists_left hT0 (hsign.filter_mono nhdsWithin_le_nhds)
      have hx' := hinc x hx
      rw [sign_pos hx', eq_comm, sign_eq_one_iff] at hsx
      linarith [hx.2]
  refine ⟨hneg, ?_⟩
  rw [hgT] at hneg
  have hb : w T ^ 2 + 1 / T ^ 2 - 1 < 0 := by
    by_contra hc
    have := mul_nonneg hwT.le (not_lt.mp hc)
    linarith
  by_contra hc
  replace hc := not_lt.mp hc
  have h1 : 1 ≤ 1 / T ^ 2 := by
    rw [le_div_iff₀ (by positivity)]
    nlinarith
  nlinarith [sq_nonneg (w T)]

/-- **The first time `w = 1`** (blueprint V4; Chen–Elliott–Qi [1, Lemma 2.6]): if `w < 1` on
`(0, T)` and `w(T) = 1`, then `w'(T) > 0`. -/
theorem SolvesProfileODE.deriv_pos_of_first_eq_one {w : ℝ → ℝ} {t T : ℝ}
    (hw : SolvesProfileODE w (Ioo 0 t)) (hT : T ∈ Ioo 0 t) (h1 : w T = 1)
    (hlt : ∀ r ∈ Ioo 0 T, w r < 1) : 0 < deriv w T := by
  have hT0 : 0 < T := hT.1
  have hc : ContinuousAt w T := (hasDerivAt_of_solves isOpen_Ioo hw hT).continuousAt
  rcases lt_trichotomy (deriv w T) 0 with h | h | h
  · exfalso
    have hd : deriv (fun x ↦ w x - 1) T < 0 := by rwa [deriv_sub_const]
    have hsign := eventually_nhdsWithin_sign_eq_of_deriv_neg hd (by simp [h1])
    obtain ⟨x, hx, hsx⟩ := exists_left hT0 (hsign.filter_mono nhdsWithin_le_nhds)
    rw [sign_pos (sub_pos.mpr hx.2), sign_eq_one_iff, sub_pos] at hsx
    linarith [hlt x hx]
  · exfalso
    have hode := deriv_deriv_eq_of_solves hw hT
    rw [h, h1] at hode
    have hpos : deriv (deriv w) T > 0 := by
      rw [hode]
      have : 0 < 1 / T ^ 2 := by positivity
      norm_num
      positivity
    have hmin := isLocalMin_of_deriv_deriv_pos hpos h hc
    have hev : ∀ᶠ x in 𝓝[<] T, w T ≤ w x := nhdsWithin_le_nhds hmin
    obtain ⟨x, hx, hsx⟩ := exists_left hT0 hev
    linarith [hlt x hx]
  · exact h

/-- **Increasing solutions below `1` tend to `1`** (blueprint V4; Chen–Elliott–Qi [1, Lemma 2.3]).
-/
theorem SolvesProfileODE.tendsto_one_of_deriv_pos {w : ℝ → ℝ} (hw : SolvesProfileODE w (Ioi 0))
    (hpos : ∀ r > 0, 0 < w r) (hlt : ∀ r > 0, w r < 1) (hinc : ∀ r > 0, 0 < deriv w r) :
    Tendsto w atTop (𝓝 1) := by
  have hd {x : ℝ} (hx : 0 < x) : HasDerivAt w (deriv w x) x :=
    hasDerivAt_of_solves isOpen_Ioi hw hx
  have hmono : MonotoneOn w (Ioi 0) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (f' := deriv w) (convex_Ioi 0)
      (fun x hx ↦ (hd hx).continuousAt.continuousWithinAt) (fun x hx ↦ ?_) (fun x hx ↦ ?_)
    · rw [interior_Ioi] at hx ⊢
      exact (hd hx).hasDerivWithinAt
    · rw [interior_Ioi] at hx
      exact (hinc x hx).le
  have hm1 (x : ℝ) : (0 : ℝ) < max x 1 := one_pos.trans_le (le_max_right _ _)
  set v : ℝ → ℝ := fun x ↦ w (max x 1) with hvdef
  have hv : Monotone v := fun x y hxy ↦ hmono (hm1 x) (hm1 y) (max_le_max hxy le_rfl)
  have hbdd : BddAbove (range v) := ⟨1, by rintro _ ⟨x, rfl⟩; exact (hlt _ (hm1 x)).le⟩
  have hlim := tendsto_atTop_ciSup hv hbdd
  set b := ⨆ x, v x with hbdef
  have hvw : v =ᶠ[atTop] w := by
    filter_upwards [eventually_ge_atTop 1] with x hx
    simp [hvdef, max_eq_left hx]
  have hwlim : Tendsto w atTop (𝓝 b) := hlim.congr' hvw
  have hle (x : ℝ) (hx : 1 ≤ x) : w x ≤ b := by
    have := le_ciSup hbdd x
    simpa [hvdef, max_eq_left hx] using this
  have hb1 : b ≤ 1 := ciSup_le fun x ↦ (hlt _ (hm1 x)).le
  have hw1 : 0 < w 1 := hpos 1 one_pos
  have hb0 : w 1 ≤ b := hle 1 le_rfl
  rcases hb1.lt_or_eq with hb | hb
  · exfalso
    have hb2 : 0 < 1 - b ^ 2 := by nlinarith
    set c := w 1 * (1 - b ^ 2) / 2 with hcdef
    have hc : 0 < c := by positivity
    set R := max 1 (2 / (1 - b ^ 2)) with hRdef
    have hR1 : 1 ≤ R := le_max_left _ _
    have hR2 : 2 / (1 - b ^ 2) ≤ R := le_max_right _ _
    have hfd {x : ℝ} (hx : 0 < x) : HasDerivAt (fun x ↦ x * deriv w x + c / 2 * x ^ 2)
        (x * w x * (1 / x ^ 2 - 1 + w x ^ 2) + c * x) x := by
      have h := (hasDerivAt_mul_deriv' isOpen_Ioi hw hx hx.ne').add
        ((hasDerivAt_pow 2 x).const_mul (c / 2))
      refine h.congr_deriv ?_
      push_cast
      ring
    have hanti : AntitoneOn (fun x ↦ x * deriv w x + c / 2 * x ^ 2) (Ici R) := by
      refine antitoneOn_of_hasDerivWithinAt_nonpos
        (f' := fun x ↦ x * w x * (1 / x ^ 2 - 1 + w x ^ 2) + c * x) (convex_Ici R)
        (fun x hx ↦ (hfd (by linarith [hx.out])).continuousAt.continuousWithinAt)
        (fun x hx ↦ ?_) (fun x hx ↦ ?_)
      · rw [interior_Ici] at hx ⊢
        exact (hfd (by linarith [hx.out])).hasDerivWithinAt
      · rw [interior_Ici] at hx
        have hxR : R < x := hx
        have hx1 : 1 ≤ x := by linarith
        have hx0 : 0 < x := by linarith
        have hwx := hpos x hx0
        have hwb : w x ≤ b := hle x hx1
        have hw1x : w 1 ≤ w x := hmono (Set.mem_Ioi.mpr (one_pos : (0 : ℝ) < 1)) hx0 hx1
        have hinv : 1 / x ^ 2 ≤ (1 - b ^ 2) / 2 := by
          have h2 : 2 / (1 - b ^ 2) ≤ x ^ 2 := by nlinarith
          rw [div_le_iff₀ (by positivity)]
          rw [div_le_iff₀ hb2] at h2
          nlinarith
        have hbr : 1 / x ^ 2 - 1 + w x ^ 2 ≤ -((1 - b ^ 2) / 2) := by nlinarith
        have h1 : x * w x * (1 / x ^ 2 - 1 + w x ^ 2) ≤ x * w x * (-((1 - b ^ 2) / 2)) :=
          mul_le_mul_of_nonneg_left hbr (by positivity)
        have h2 : x * w x * (-((1 - b ^ 2) / 2)) ≤ x * w 1 * (-((1 - b ^ 2) / 2)) := by
          have : x * w 1 ≤ x * w x := mul_le_mul_of_nonneg_left hw1x hx0.le
          nlinarith
        have h3 : x * w 1 * (-((1 - b ^ 2) / 2)) = -(c * x) := by rw [hcdef]; ring
        linarith
    set M := R * deriv w R + c / 2 * R ^ 2 with hM
    set x := max R (2 * M / c + 1) with hx
    have hxR : R ≤ x := le_max_left _ _
    have hxM : 2 * M / c + 1 ≤ x := le_max_right _ _
    have hx1 : 1 ≤ x := hR1.trans hxR
    have hfx := hanti (Set.mem_Ici.mpr le_rfl) (show x ∈ Ici R from hxR) hxR
    simp only at hfx
    have hpx := mul_pos (by linarith : (0 : ℝ) < x) (hinc x (by linarith))
    have hxx : x ≤ x ^ 2 := by nlinarith
    have h2M : 2 * M / c < x ^ 2 := by linarith
    rw [div_lt_iff₀ hc] at h2M
    nlinarith
  · rw [hb] at hwlim
    exact hwlim

end GLSolvability
