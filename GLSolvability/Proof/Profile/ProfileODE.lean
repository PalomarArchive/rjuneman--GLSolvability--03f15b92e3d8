/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GLSolvability.Statements.IsVortexProfile

/-!
# The profile equation on a set of radii

The predicate `SolvesProfileODE w s` of node V1 of `BLUEPRINT.md`: `w` is `C²` on `s` and solves
the profile equation (1.3) of the paper, `w'' + w'/r − w/r² + (1 − w²) w = 0`, at every point of
`s`. It is meant for open sets `s ⊆ (0, ∞)`, where Mathlib's `deriv` is the ordinary derivative.

## Main results

* `GLSolvability.IsVortexProfile.solvesProfileODE`: a profile solves (1.3) on `(0, ∞)`.
* `GLSolvability.SolvesProfileODE.mono`: restriction to a smaller set.
-/

@[expose] public section

open Set

namespace GLSolvability

/-- `w` solves the profile equation (1.3) of the paper on `s`: `w` is `C²` on `s` and
`w'' + w'/r − w/r² + (1 − w²) w = 0` at every `r ∈ s`, with Mathlib's `deriv` as in
`IsVortexProfile`. It is meant for open sets `s ⊆ (0, ∞)`. -/
def SolvesProfileODE (w : ℝ → ℝ) (s : Set ℝ) : Prop :=
  ContDiffOn ℝ 2 w s ∧ ∀ r ∈ s,
    deriv (deriv w) r + (1 / r) * deriv w r - (1 / r ^ 2) * w r + (1 - w r ^ 2) * w r = 0

/-- A vortex profile solves the profile equation on `(0, ∞)`. -/
theorem IsVortexProfile.solvesProfileODE {w : ℝ → ℝ} (hw : IsVortexProfile w) :
    SolvesProfileODE w (Ioi 0) :=
  ⟨hw.contDiffOn, fun r hr ↦ hw.ode r hr⟩

/-- A solution on `s` is a solution on every subset of `s`. -/
theorem SolvesProfileODE.mono {w : ℝ → ℝ} {s t : Set ℝ} (hw : SolvesProfileODE w s)
    (hts : t ⊆ s) : SolvesProfileODE w t :=
  ⟨hw.1.mono hts, fun r hr ↦ hw.2 r (hts hr)⟩

end GLSolvability
