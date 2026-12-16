/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GLSolvability.Infra.Profile.ExistsUnique
public import GLSolvability.Statements.TheoremV

/-!
# Proof of Theorem V

Node X4 of `BLUEPRINT.md`: the frozen statement `GLSolvability.TheoremV` (the copy of
`GLChallenge.isVortexProfile_exists_unique` in `Challenge.lean`) holds. It is V13
(`isVortexProfile_exists_unique`): existence by shooting (V4) and uniqueness (V11).
-/

@[expose] public section

namespace GLSolvability

/-- **Theorem V** (blueprint X4): a degree-one vortex profile exists, and any two profiles agree
on `[0, ∞)`. -/
theorem theoremV : TheoremV :=
  ⟨isVortexProfile_exists_unique.1, fun _ _ hw₁ hw₂ _ hr ↦
    isVortexProfile_exists_unique.2 _ _ hw₁ hw₂ (Set.mem_Ici.mpr hr)⟩

end GLSolvability
