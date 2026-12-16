/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import Mathlib

/-!
# Local Hölder continuity on the plane

**Frozen.** `GLSolvability.LocallyHolder` is a verbatim copy of `GLChallenge.LocallyHolder` from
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

/--The condition for h to be locally Hölder continuous on ℝ² -/
def LocallyHolder (h : ℝ² → ℂ) : Prop :=
  ∃ β : ℝ≥0, 0 < β ∧ β < 1 ∧ ∀ K : Set ℝ², IsCompact K → ∃ C : ℝ≥0, HolderOnWith C β h K

end GLSolvability

end
