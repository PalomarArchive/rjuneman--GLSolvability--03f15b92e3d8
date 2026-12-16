/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GLSolvability.Statements.Psi

/-!
# The norm `‖·‖_**` of (1.16)

**Frozen.** `GLSolvability.normStarStar` is a verbatim copy of `GLChallenge.normStarStar` from
`Challenge.lean` (frozen by the author on 12 Dec 2026), under the library's namespace. The library
is stated in terms of this copy. `Solution.lean` repeats `Challenge.lean` verbatim and closes its
theorems from the library, which typechecks because the two definitions unfold to the same term. Do
not edit; CI compares it with the original (`scripts/check_statements.sh`).
-/

@[expose] public section

open MeasureTheory Filter Set
open scoped ENNReal NNReal Topology ComplexConjugate InnerProductSpace Laplacian

set_option autoImplicit false

noncomputable section

namespace GLSolvability

/-- The plane, `EuclideanSpace ℝ (Fin 2)` (item (i) of Section 1 of the note). -/
local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

/-- The norm `‖h‖_**` of (1.16) (Definition 3.2 of the note), with values in `[0, ∞]`:
`sup_{|x| ≤ 2} |h(x)| + sup_{|x| ≥ 2} |x|² |h₁(x)| + sup_{|x| ≥ 2} |h₂(x)|`. The first supremum
includes the origin and uses `h` itself. -/
def normStarStar (w : ℝ → ℝ) (h : ℝ² → ℂ) : ℝ≥0∞ :=
  (⨆ (x : ℝ²) (_ : ‖x‖ ≤ 2), ‖h x‖ₑ)
    + (⨆ (x : ℝ²) (_ : 2 ≤ ‖x‖), ENNReal.ofReal (‖x‖ ^ 2 * |(psi w h x).re|))
    + (⨆ (x : ℝ²) (_ : 2 ≤ ‖x‖), ‖(psi w h x).im‖ₑ)

end GLSolvability

end
