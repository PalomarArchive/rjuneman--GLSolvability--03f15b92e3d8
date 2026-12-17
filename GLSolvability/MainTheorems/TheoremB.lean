/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GLSolvability.Proof.Assembly
public import GLSolvability.Statements.TheoremB

/-!
# Proof of Theorem B

Node X3 of `BLUEPRINT.md`: the frozen statement `GLSolvability.TheoremB` (the copy of
`GLChallenge.exists_solution` in `Challenge.lean`, Remark 1.2 of the paper with a bound near the
origin) holds. It is X1's `IsVortexProfile.exists_solution` for each profile.
-/

@[expose] public section

namespace GLSolvability

/-- **Theorem B** (blueprint X3; Remark 1.2 of the paper). -/
theorem theoremB : TheoremB := fun _ hw ↦ hw.exists_solution

end GLSolvability
