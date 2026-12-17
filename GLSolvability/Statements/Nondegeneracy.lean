/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GLSolvability.Statements.IsVortexProfile
public import GLSolvability.Statements.LinearizedOp

/-!
# Statement of the nondegeneracy of the vortex ((A1) of the note)

**Frozen.** The body is the statement of `GLChallenge.exists_eq_of_linearizedOp_eq_zero` in
`Challenge.lean` (added by the author's request on 16 Dec 2026), with the same binders, written with
the library's copies of the definitions. `MainTheorems/` proves `GLSolvability.Nondegeneracy`, and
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

/-- **Nondegeneracy** of the degree-one vortex ((A1) of the note), as a proposition: for every `w`
with `IsVortexProfile w`, every bounded `φ ∈ C²(ℝ²)` with `L_W[φ] = 0` on `ℝ²` is
`a iW + b ∂_{x₁}W + c ∂_{x₂}W` for some `a, b, c ∈ ℝ`. This is the statement of
`GLChallenge.exists_eq_of_linearizedOp_eq_zero`. -/
def Nondegeneracy : Prop :=
  ∀ (w : ℝ → ℝ) (_hw : IsVortexProfile w) (φ : ℝ² → ℂ) (_hφ : ContDiff ℝ 2 φ)
    (_hbdd : ∃ M : ℝ, ∀ x, ‖φ x‖ ≤ M) (_hL : ∀ x, linearizedOp w φ x = 0),
    ∃ a b c : ℝ, ∀ x, φ x = (a : ℂ) * (Complex.I * vortex w x)
      + (b : ℂ) * fderiv ℝ (vortex w) x (EuclideanSpace.single 0 1)
      + (c : ℂ) * fderiv ℝ (vortex w) x (EuclideanSpace.single 1 1)

end GLSolvability

end
