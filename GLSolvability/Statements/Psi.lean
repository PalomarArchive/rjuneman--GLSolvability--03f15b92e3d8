/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GLSolvability.Statements.Vortex

/-!
# The quotient `ψ = φ / (iW)`

**Frozen.** `GLSolvability.psi` is a verbatim copy of `GLChallenge.psi` from `Challenge.lean`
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

/-- The quotient `ψ = φ / (iW)` (Definition 3.1 of the note). For `φ` it gives `ψ₁ = Re ψ` and
`ψ₂ = Im ψ`; for `h` it gives `h₁ + i h₂ = h / (iW)`. It is defined at every point, with
`ψ(0) = 0` by Lean's convention `x / 0 = 0`; this value is never used, since every statement
involving `ψ` restricts to `x ≠ 0`, where `W(x) ≠ 0` by Corollary V′. -/
def psi (w : ℝ → ℝ) (φ : ℝ² → ℂ) (x : ℝ²) : ℂ :=
  φ x / (Complex.I * vortex w x)

end GLSolvability

end
