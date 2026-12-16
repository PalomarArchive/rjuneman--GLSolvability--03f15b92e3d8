/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GLSolvability.Infra.Assembly
public import GLSolvability.Statements.TheoremA

/-!
# Proof of Theorem A

Node X2 of `BLUEPRINT.md`: the frozen statement `GLSolvability.TheoremA` (the copy of
`GLChallenge.exists_solution_of_orthogonal` in `Challenge.lean`, Theorem 1.1 of the paper) holds.
It is X1's `IsVortexProfile.exists_solution_of_orthogonal` for each profile.
-/

@[expose] public section

namespace GLSolvability

/-- **Theorem A** (blueprint X2; Theorem 1.1 of the paper). -/
theorem theoremA : TheoremA := fun _ hw ↦ hw.exists_solution_of_orthogonal

end GLSolvability
