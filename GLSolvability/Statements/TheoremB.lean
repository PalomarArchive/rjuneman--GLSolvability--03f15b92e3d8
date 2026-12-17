/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GLSolvability.Statements.LocallyHolder
public import GLSolvability.Statements.IsVortexProfile
public import GLSolvability.Statements.LinearizedOp
public import GLSolvability.Statements.Psi
public import GLSolvability.Statements.NormStarStar

/-!
# Statement of Theorem B (Remark 1.2 of the paper)

**Frozen.** The body is the statement of `GLChallenge.exists_solution` in `Challenge.lean` (frozen
by the author on 12 Dec 2026), with the same binders, written with the library's copies of the
definitions. `MainTheorems/` proves `GLSolvability.TheoremB`, and `Solution.lean` closes the theorem
of `Challenge.lean` with that proof. Do not edit; CI compares the two statements
(`scripts/check_statements.sh`).
-/

@[expose] public section

open MeasureTheory Filter Set
open scoped ENNReal NNReal Topology ComplexConjugate InnerProductSpace Laplacian

set_option autoImplicit false

noncomputable section

namespace GLSolvability

/-- The plane, `EuclideanSpace ℝ (Fin 2)` (item (i) of Section 1 of the note). -/
local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

/-- **Theorem B** of the note (Remark 1.2 of the paper, with a bound near the origin), as a
proposition. For every `w` with `IsVortexProfile w` there is a constant `C > 0` such that for every
locally Hölder continuous `h : ℝ² → ℂ` with `‖h‖_** < ∞` there exists `φ ∈ C²(ℝ²)` with
`L_W[φ] = h` on `ℝ²`, `sup_{0 < |x| ≤ 2} |ψ(x)| ≤ C ‖h‖_**`, and, for `|x| ≥ 2`,
`|ψ₁(x)| ≤ C |x| ‖h‖_**` and `|ψ₂(x)| ≤ C ‖h‖_**` (1.18). This is the statement of
`GLChallenge.exists_solution`. -/
def TheoremB : Prop :=
  ∀ (w : ℝ → ℝ) (_hw : IsVortexProfile w),
    ∃ C : ℝ≥0, 0 < C ∧ ∀ h : ℝ² → ℂ, LocallyHolder h → normStarStar w h < ⊤ →
      ∃ φ : ℝ² → ℂ, ContDiff ℝ 2 φ ∧ (∀ x, linearizedOp w φ x = h x) ∧
        (⨆ (x : ℝ²) (_ : 0 < ‖x‖ ∧ ‖x‖ ≤ 2), ‖psi w φ x‖ₑ) ≤ C * normStarStar w h ∧
        ∀ x : ℝ², 2 ≤ ‖x‖ →
          ‖(psi w φ x).re‖ₑ ≤ C * ‖x‖ₑ * normStarStar w h ∧
          ‖(psi w φ x).im‖ₑ ≤ C * normStarStar w h

end GLSolvability

end
