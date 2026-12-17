/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GLSolvability.Preliminaries.Analysis.Calculus.LocalExtr.SecondDeriv
public import Mathlib.Analysis.Normed.Group.Bounded
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Topology.Order.Compact

/-!
# The one-dimensional maximum principle

Node M7 of `BLUEPRINT.md`. Let `β` and `γ ≤ 0` be continuous on `[a, b]`, and let `u` be
continuous on `[a, b]` and twice differentiable on `(a, b)`. If
`L u = u'' + β u' + γ u ≥ 0` on `(a, b)`, then `u ≤ max 0 (max (u a) (u b))` on `[a, b]`.

The proof perturbs `u` by `ε e^{α x}` with `α² - α sup |β| - sup |γ| > 0`, so that the perturbed
function satisfies `L v > 0`, and applies the second-derivative condition (blueprint M3) at an
interior positive maximum of `v`; then `ε → 0`.

The comparison form: if `L u ≥ L v` on `(a, b)` and `u ≤ v` at `a` and `b`, then `u ≤ v` on
`[a, b]`.

## Main results

* `le_max_of_secondOrder_nonneg`: the weak maximum principle.
* `le_of_secondOrder_comparison`: the comparison principle.
-/

@[expose] public section

open Set Filter Topology

private theorem le_max_of_secondOrder_pos {v β γ : ℝ → ℝ} {a b x : ℝ}
    (hx : x ∈ Icc a b) (hγ : ∀ y ∈ Icc a b, γ y ≤ 0)
    (hv : ContinuousOn v (Icc a b))
    (hL : ∀ y ∈ Ioo a b, 0 < deriv (deriv v) y + β y * deriv v y + γ y * v y) :
    v x ≤ max 0 (max (v a) (v b)) := by
  obtain ⟨y, hy, hmax⟩ := isCompact_Icc.exists_isMaxOn ⟨x, hx⟩ hv
  refine (hmax hx).trans ?_
  by_contra! h
  have hpos := (le_max_left 0 (max (v a) (v b))).trans_lt h
  have ha := (le_max_of_le_right (le_max_left (v a) (v b))).trans_lt h
  have hb := (le_max_of_le_right (le_max_right (v a) (v b))).trans_lt h
  have hay := lt_of_le_of_ne hy.1 (fun e => (ne_of_lt ha) (congrArg v e))
  have hyb := lt_of_le_of_ne hy.2 (fun e => (ne_of_lt hb) (congrArg v e.symm))
  have hn := Icc_mem_nhds hay hyb
  have hlocal := hmax.isLocalMax hn
  have h₂ := hlocal.deriv_deriv_nonpos ((hv y hy).continuousAt hn)
  have h₀ := mul_nonpos_of_nonpos_of_nonneg (hγ y hy) hpos.le
  have hp := hL y ⟨hay, hyb⟩
  rw [hlocal.deriv_eq_zero, mul_zero, add_zero] at hp
  exact (not_lt_of_ge (add_nonpos h₂ h₀)) hp

private theorem hasDerivAt_mul_exp (c α x : ℝ) :
    HasDerivAt (fun y => c * Real.exp (α * y)) ((c * α) * Real.exp (α * x)) x := by
  have h := ((Real.hasDerivAt_exp (α * x)).comp x ((hasDerivAt_id x).const_mul α)).const_mul c
  simpa only [Function.comp_def, id_eq, mul_one, mul_left_comm, mul_comm, mul_assoc] using h

/-- **One-dimensional weak maximum principle** (blueprint M7). Let `β` and `γ` be continuous on
`[a, b]` with `γ ≤ 0`, and let `u` be continuous on `[a, b]` and twice differentiable on
`(a, b)`. If `u'' + β u' + γ u ≥ 0` on `(a, b)`, then `u ≤ max 0 (max (u a) (u b))` on
`[a, b]`. -/
theorem le_max_of_secondOrder_nonneg {u β γ : ℝ → ℝ} {a b : ℝ}
    (hβ : ContinuousOn β (Icc a b)) (hγ : ContinuousOn γ (Icc a b))
    (hγ_nonpos : ∀ x ∈ Icc a b, γ x ≤ 0)
    (hu : ContinuousOn u (Icc a b)) (hu₁ : ∀ x ∈ Ioo a b, DifferentiableAt ℝ u x)
    (hu₂ : ∀ x ∈ Ioo a b, DifferentiableAt ℝ (deriv u) x)
    (hL : ∀ x ∈ Ioo a b, 0 ≤ deriv (deriv u) x + β x * deriv u x + γ x * u x) :
    ∀ x ∈ Icc a b, u x ≤ max 0 (max (u a) (u b)) := by
  intro x hx
  have hab : a ≤ b := hx.1.trans hx.2
  have ha : a ∈ Icc a b := ⟨le_rfl, hab⟩
  obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn hβ
  obtain ⟨G, hG⟩ := isCompact_Icc.exists_bound_of_continuousOn hγ
  have hB₀ := (norm_nonneg _).trans (hB a ha)
  have hG₀ := (norm_nonneg _).trans (hG a ha)
  let α := B + G + 1
  have hα₁ : 1 ≤ α := by dsimp [α]; linarith
  have hα : 0 < α := by linarith
  refine le_of_forall_pos_le_add fun δ hδ => ?_
  let ε := δ / Real.exp (α * b)
  have hε : 0 < ε := div_pos hδ (Real.exp_pos _)
  let v : ℝ → ℝ := fun y => u y + ε * Real.exp (α * y)
  have hv : ContinuousOn v (Icc a b) :=
    hu.add ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).const_mul
      ε).continuousOn
  have hderiv (y : ℝ) (hy : y ∈ Ioo a b) :
      deriv v y = deriv u y + (ε * α) * Real.exp (α * y) :=
    ((hu₁ y hy).hasDerivAt.add (hasDerivAt_mul_exp ε α y)).deriv
  have hLv (y : ℝ) (hy : y ∈ Ioo a b) :
      0 < deriv (deriv v) y + β y * deriv v y + γ y * v y := by
    have heq : deriv v =ᶠ[𝓝 y] fun z => deriv u z + (ε * α) * Real.exp (α * z) := by
      filter_upwards [Ioo_mem_nhds hy.1 hy.2] with z hz using hderiv z hz
    have hderiv₂ : deriv (deriv v) y =
        deriv (deriv u) y + ((ε * α) * α) * Real.exp (α * y) :=
      heq.deriv_eq.trans (((hu₂ y hy).hasDerivAt.add (hasDerivAt_mul_exp (ε * α) α y)).deriv)
    have hy' := Ioo_subset_Icc_self hy
    have hβ_lower : -B ≤ β y := (abs_le.mp (by simpa only [Real.norm_eq_abs] using hB y hy')).1
    have hγ_lower : -G ≤ γ y := (abs_le.mp (by simpa only [Real.norm_eq_abs] using hG y hy')).1
    have hcoeff : 0 < α ^ 2 + β y * α + γ y := by
      calc
        0 < α := hα
        _ ≤ α ^ 2 + β y * α + γ y := by
          have hβα := mul_le_mul_of_nonneg_right hβ_lower hα.le
          have hGα := mul_nonneg (sub_nonneg.mpr hα₁) hG₀
          have hαsq : α ^ 2 = α * (B + G + 1) := by
            dsimp [α]
            ring
          nlinarith
    rw [hderiv₂, hderiv y hy]
    change 0 < _ + _ + γ y * (u y + ε * Real.exp (α * y))
    calc
      0 < (deriv (deriv u) y + β y * deriv u y + γ y * u y) +
          ε * Real.exp (α * y) * (α ^ 2 + β y * α + γ y) :=
        add_pos_of_nonneg_of_pos (hL y hy) (mul_pos (mul_pos hε (Real.exp_pos _)) hcoeff)
      _ = _ := by ring
  have hpert (y : ℝ) (hy : y ≤ b) : ε * Real.exp (α * y) ≤ δ := by
    calc
      _ ≤ ε * Real.exp (α * b) :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hy hα.le)) hε.le
      _ = δ := div_mul_cancel₀ _ (Real.exp_pos _).ne'
  calc
    u x ≤ v x := le_add_of_nonneg_right (mul_nonneg hε.le (Real.exp_pos _).le)
    _ ≤ max 0 (max (v a) (v b)) := le_max_of_secondOrder_pos hx hγ_nonpos hv hLv
    _ ≤ max 0 (max (u a) (u b)) + δ := by
      refine max_le (by positivity) (max_le ?_ ?_)
      · exact add_le_add (le_max_of_le_right (le_max_left _ _)) (hpert a hab)
      · exact add_le_add (le_max_of_le_right (le_max_right _ _)) (hpert b le_rfl)

/-- **One-dimensional comparison principle** (blueprint M7). Under the hypotheses on `β` and
`γ ≤ 0` of `le_max_of_secondOrder_nonneg`, if `u` and `v` are continuous on `[a, b]`, twice
differentiable on `(a, b)`, `L u ≥ L v` on `(a, b)` for `L = ∂² + β ∂ + γ`, and `u ≤ v` at `a`
and at `b`, then `u ≤ v` on `[a, b]`. -/
theorem le_of_secondOrder_comparison {u v β γ : ℝ → ℝ} {a b : ℝ}
    (hβ : ContinuousOn β (Icc a b)) (hγ : ContinuousOn γ (Icc a b))
    (hγ_nonpos : ∀ x ∈ Icc a b, γ x ≤ 0)
    (hu : ContinuousOn u (Icc a b)) (hu₁ : ∀ x ∈ Ioo a b, DifferentiableAt ℝ u x)
    (hu₂ : ∀ x ∈ Ioo a b, DifferentiableAt ℝ (deriv u) x)
    (hv : ContinuousOn v (Icc a b)) (hv₁ : ∀ x ∈ Ioo a b, DifferentiableAt ℝ v x)
    (hv₂ : ∀ x ∈ Ioo a b, DifferentiableAt ℝ (deriv v) x)
    (hL : ∀ x ∈ Ioo a b, deriv (deriv v) x + β x * deriv v x + γ x * v x ≤
      deriv (deriv u) x + β x * deriv u x + γ x * u x)
    (ha : u a ≤ v a) (hb : u b ≤ v b) :
    ∀ x ∈ Icc a b, u x ≤ v x := by
  let f : ℝ → ℝ := fun y => u y - v y
  have hd (y : ℝ) (hy : y ∈ Ioo a b) : deriv f y = deriv u y - deriv v y :=
    deriv_sub (hu₁ y hy) (hv₁ y hy)
  have heq (y : ℝ) (hy : y ∈ Ioo a b) :
      deriv f =ᶠ[𝓝 y] (deriv u - deriv v) := by
    filter_upwards [Ioo_mem_nhds hy.1 hy.2] with z hz using hd z hz
  have hf₂ (y : ℝ) (hy : y ∈ Ioo a b) : DifferentiableAt ℝ (deriv f) y :=
    ((hu₂ y hy).sub (hv₂ y hy)).congr_of_eventuallyEq (heq y hy)
  have hfL (y : ℝ) (hy : y ∈ Ioo a b) :
      0 ≤ deriv (deriv f) y + β y * deriv f y + γ y * f y := by
    rw [(heq y hy).deriv_eq, deriv_sub (hu₂ y hy) (hv₂ y hy), hd y hy]
    dsimp [f]
    linarith only [hL y hy]
  intro x hx
  have h : f x ≤ max 0 (max (f a) (f b)) :=
    le_max_of_secondOrder_nonneg hβ hγ hγ_nonpos (hu.sub hv)
    (fun y hy => (hu₁ y hy).sub (hv₁ y hy)) hf₂ hfL x hx
  have hbound : max (f a) (f b) ≤ 0 := max_le (sub_nonpos.mpr ha) (sub_nonpos.mpr hb)
  rw [max_eq_left hbound] at h
  exact sub_nonpos.mp h
