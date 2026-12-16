/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Deriv

/-!
# `C²` from two derivatives

A function on an open set of `ℝ` with a derivative `u'`, which in turn has a continuous derivative
`u''`, is `C²` there. This is how solutions of second-order ODEs given in the form
`HasDerivAt u (u' t) t ∧ HasDerivAt u' (u'' t) t` are shown to be `C²`.

## Main results

* `contDiffOn_two_of_hasDerivAt`
-/

@[expose] public section

open Set

/-- A function on an open set `s ⊆ ℝ` whose derivative `u'` has a continuous derivative `u''` on
`s` is `C²` on `s`. -/
theorem contDiffOn_two_of_hasDerivAt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {s : Set ℝ} (hs : IsOpen s) {u u' u'' : ℝ → E} (hu : ∀ t ∈ s, HasDerivAt u (u' t) t)
    (hu' : ∀ t ∈ s, HasDerivAt u' (u'' t) t) (hu'' : ContinuousOn u'' s) :
    ContDiffOn ℝ 2 u s := by
  have h1 : ContDiffOn ℝ 1 u' s := by
    rw [show (1 : WithTop ℕ∞) = 0 + 1 from rfl, contDiffOn_succ_iff_deriv_of_isOpen hs]
    refine ⟨fun t ht ↦ (hu' t ht).differentiableAt.differentiableWithinAt, by simp, ?_⟩
    rw [contDiffOn_zero]
    exact hu''.congr fun t ht ↦ (hu' t ht).deriv
  rw [show (2 : WithTop ℕ∞) = 1 + 1 from rfl, contDiffOn_succ_iff_deriv_of_isOpen hs]
  refine ⟨fun t ht ↦ (hu t ht).differentiableAt.differentiableWithinAt, by simp, ?_⟩
  exact h1.congr fun t ht ↦ (hu t ht).deriv
