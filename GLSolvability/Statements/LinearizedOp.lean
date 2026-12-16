/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GLSolvability.Statements.Vortex

/-!
# The linearised Ginzburg–Landau operator

**Frozen.** `GLSolvability.linearizedOp` is a verbatim copy of `GLChallenge.linearizedOp` from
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

/-- The linearised operator (Definition 2.3 of the note, (1.5) of the paper):
`L_W[φ] = Δφ + (1 - |W|²) φ - 2 Re(W̄ φ) W`, with Mathlib's Laplacian `Δ` and
`Re(W̄ φ) = ⟪W, φ⟫_ℝ`. It is used only for `φ ∈ C²(ℝ²)`. -/
def linearizedOp (w : ℝ → ℝ) (φ : ℝ² → ℂ) (x : ℝ²) : ℂ :=
  Δ φ x + ((1 - ‖vortex w x‖ ^ 2 : ℝ) : ℂ) * φ x
    - 2 * (⟪vortex w x, φ x⟫_ℝ : ℂ) * vortex w x

end GLSolvability

end
