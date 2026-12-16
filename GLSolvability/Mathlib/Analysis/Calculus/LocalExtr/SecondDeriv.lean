/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import Mathlib.Analysis.Calculus.DerivativeTest

/-!
# Second-derivative conditions at local extrema

Mathlib has the second-derivative *test* (`isLocalMin_of_deriv_deriv_pos`,
`isLocalMax_of_deriv_deriv_neg`): a sufficient condition for a local extremum. This file adds the
matching *necessary* conditions: at a local maximum `f'' ≤ 0`, and at a local minimum `f'' ≥ 0`.

This is the one-dimensional part of node M3 of `BLUEPRINT.md`.

## Main results

* `IsLocalMax.deriv_deriv_nonpos`: at a local maximum of a function continuous there, `f'' ≤ 0`.
* `IsLocalMin.deriv_deriv_nonneg`: at a local minimum of a function continuous there, `f'' ≥ 0`.
-/

@[expose] public section

open Filter Topology

variable {f : ℝ → ℝ} {a : ℝ}

private theorem deriv_deriv_eq_zero_of_localMin_localMax
    (hmin : IsLocalMin f a) (hmax : IsLocalMax f a) : deriv (deriv f) a = 0 := by
  have heq : f =ᶠ[𝓝 a] fun _ => f a :=
    hmax.mp (hmin.mono fun _ hle hge => le_antisymm hge hle)
  have hderiv : deriv f =ᶠ[𝓝 a] fun _ => (0 : ℝ) := by
    simpa only [deriv_const'] using heq.deriv
  simpa only [deriv_const] using hderiv.deriv_eq

/-- **Second-derivative condition at a local maximum** (blueprint M3): if `f` has a local maximum
at `a` and is continuous at `a`, then `f''(a) ≤ 0`. No differentiability is assumed: if `f''(a)`
does not exist, `deriv (deriv f) a = 0`. -/
theorem IsLocalMax.deriv_deriv_nonpos (h : IsLocalMax f a) (hc : ContinuousAt f a) :
    deriv (deriv f) a ≤ 0 := by
  by_contra! hpos
  have hmin := isLocalMin_of_deriv_deriv_pos hpos h.deriv_eq_zero hc
  exact (ne_of_gt hpos) (deriv_deriv_eq_zero_of_localMin_localMax hmin h)

/-- **Second-derivative condition at a local minimum** (blueprint M3): if `f` has a local minimum
at `a` and is continuous at `a`, then `0 ≤ f''(a)`. -/
theorem IsLocalMin.deriv_deriv_nonneg (h : IsLocalMin f a) (hc : ContinuousAt f a) :
    0 ≤ deriv (deriv f) a := by
  by_contra! hneg
  have hmax := isLocalMax_of_deriv_deriv_neg hneg h.deriv_eq_zero hc
  exact (ne_of_lt hneg) (deriv_deriv_eq_zero_of_localMin_localMax h hmax)
