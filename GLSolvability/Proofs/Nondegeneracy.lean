/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GLSolvability.Infra.Kernel
public import GLSolvability.Statements.Nondegeneracy

/-!
# Proof of the nondegeneracy of the vortex

Node X8 of `BLUEPRINT.md`: the frozen statement `GLSolvability.Nondegeneracy` (the copy of
`GLChallenge.exists_eq_of_linearizedOp_eq_zero` in `Challenge.lean`, (A1) of the note) holds. It
is X7's `IsVortexProfile.exists_eq_of_linearizedOp_eq_zero` for each profile.
-/

@[expose] public section

namespace GLSolvability

/-- **Nondegeneracy** of the vortex (blueprint X8; (A1) of the note). -/
theorem nondegeneracy : Nondegeneracy := fun _ hw _ hφ hbdd hL ↦
  hw.exists_eq_of_linearizedOp_eq_zero hφ hbdd hL

end GLSolvability
