/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GLSolvability.Statements.IsVortexProfile

/-!
# Statement of Theorem V

**Frozen.** The body is the statement of `GLChallenge.isVortexProfile_exists_unique` in
`Challenge.lean` (frozen by the author on 12 Dec 2026), with the same binders, written with the
library's copies of the definitions. `MainTheorems/` proves `GLSolvability.TheoremV`, and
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

/-- **Theorem V** of the note (existence and uniqueness of the degree-one radial profile), as a
proposition: there is a function `w` with `IsVortexProfile w`, and any two such functions agree on
`[0, ∞)`. This is the statement of `GLChallenge.isVortexProfile_exists_unique`. -/
def TheoremV : Prop :=
  (∃ w : ℝ → ℝ, IsVortexProfile w) ∧
    ∀ w₁ w₂ : ℝ → ℝ, IsVortexProfile w₁ → IsVortexProfile w₂ →
      ∀ r : ℝ, 0 ≤ r → w₁ r = w₂ r

end GLSolvability

end
