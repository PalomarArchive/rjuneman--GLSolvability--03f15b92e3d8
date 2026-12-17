/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GLSolvability.Statements.IsVortexProfile
public import GLSolvability.Statements.Vortex

/-!
# Statement of Corollary V′

**Frozen.** The body is the statement of `GLChallenge.IsVortexProfile.pos_and_vortex_ne_zero` in
`Challenge.lean` (frozen by the author on 12 Dec 2026), with the same binders, written with the
library's copies of the definitions. `MainTheorems/` proves `GLSolvability.CorollaryV`, and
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

/-- **Corollary V′** of the note (the vortex vanishes only at the origin), as a proposition: if
`IsVortexProfile w`, then `w(r) > 0` for every `r > 0`, and `W(x) ≠ 0` for every `x ≠ 0`. This is
the statement of `GLChallenge.IsVortexProfile.pos_and_vortex_ne_zero`. -/
def CorollaryV : Prop :=
  ∀ {w : ℝ → ℝ} (_hw : IsVortexProfile w),
    (∀ r : ℝ, 0 < r → 0 < w r) ∧ ∀ x : ℝ², x ≠ 0 → vortex w x ≠ 0

end GLSolvability

end
