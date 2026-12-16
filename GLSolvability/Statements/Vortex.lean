/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import Mathlib

/-!
# The degree-one vortex

**Frozen.** `GLSolvability.vortex` is a verbatim copy of `GLChallenge.vortex` from `Challenge.lean`
(frozen by the author on 12 Dec 2026), under the library's namespace. The library is stated in terms
of this copy. `Solution.lean` repeats `Challenge.lean` verbatim and closes its theorems from the
library, which typechecks because the two definitions unfold to the same term. Do not edit; CI
compares it with the original (`scripts/check_statements.sh`).
-/

@[expose] public section

open MeasureTheory Filter Set
open scoped ENNReal NNReal Topology ComplexConjugate InnerProductSpace Laplacian

set_option autoImplicit false

noncomputable section

namespace GLSolvability

/-- The plane, `EuclideanSpace ℝ (Fin 2)` (item (i) of Section 1 of the note). -/
local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

open Classical in
/-- The degree-one vortex (Definition 2.2 of the note): `W(0) = 0` and
`W(x) = w(|x|) (x₁ + i x₂) / |x|` for `x ≠ 0`, that is `W = w(r) e^{iθ}`. -/
def vortex (w : ℝ → ℝ) (x : ℝ²) : ℂ :=
  if x = 0 then 0
  else (w ‖x‖ : ℂ) * ((x 0 : ℂ) + (x 1 : ℂ) * Complex.I) / (‖x‖ : ℂ)

end GLSolvability

end
