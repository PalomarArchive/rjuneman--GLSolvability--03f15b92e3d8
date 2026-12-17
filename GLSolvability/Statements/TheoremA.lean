/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GLSolvability.Statements.LocallyHolder
public import GLSolvability.Statements.IsVortexProfile
public import GLSolvability.Statements.LinearizedOp
public import GLSolvability.Statements.NormStar
public import GLSolvability.Statements.NormStarStar
public import GLSolvability.Statements.SatisfiesOrthogonality

/-!
# Statement of Theorem A (Theorem 1.1 of the paper)

**Frozen.** The body is the statement of `GLChallenge.exists_solution_of_orthogonal` in
`Challenge.lean` (frozen by the author on 12 Dec 2026), with the same binders, written with the
library's copies of the definitions. `MainTheorems/` proves `GLSolvability.TheoremA`, and
`Solution.lean` closes the theorem of `Challenge.lean` with that proof. Do not edit; CI compares the
two statements (`scripts/check_statements.sh`).
-/

@[expose] public section

open MeasureTheory Filter Set
open scoped ENNReal NNReal Topology ComplexConjugate InnerProductSpace Laplacian

set_option autoImplicit false

noncomputable section

namespace GLSolvability

/-- The plane, `EuclideanSpace ℝ (Fin 2)` (item (i) of Section 1 of the note). -/
local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

/-- **Theorem A** of the note (Theorem 1.1 of the paper), as a proposition. For every `w` with
`IsVortexProfile w` there is a constant `C > 0` such that for every locally Hölder continuous
`h : ℝ² → ℂ` with `‖h‖_** < ∞` that satisfies the orthogonality conditions, there exists
`φ ∈ C²(ℝ²)` with `L_W[φ] = h` on `ℝ²` and `‖φ‖_* ≤ C ‖h‖_**` (1.17). This is the statement of
`GLChallenge.exists_solution_of_orthogonal`. -/
def TheoremA : Prop :=
  ∀ (w : ℝ → ℝ) (_hw : IsVortexProfile w),
    ∃ C : ℝ≥0, 0 < C ∧ ∀ h : ℝ² → ℂ, LocallyHolder h → normStarStar w h < ⊤ →
      SatisfiesOrthogonality w h →
      ∃ φ : ℝ² → ℂ, ContDiff ℝ 2 φ ∧ (∀ x, linearizedOp w φ x = h x) ∧
        normStar w φ ≤ C * normStarStar w h

end GLSolvability

end
