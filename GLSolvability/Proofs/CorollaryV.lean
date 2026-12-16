/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GLSolvability.Infra.Profile.TheoremV
public import GLSolvability.Statements.CorollaryV

/-!
# Proof of Corollary V′

Node X5 of `BLUEPRINT.md`: the frozen statement `GLSolvability.CorollaryV` (the copy of
`GLChallenge.IsVortexProfile.pos_and_vortex_ne_zero` in `Challenge.lean`) holds. It combines V6
(`IsVortexProfile.pos`) and V14 (`IsVortexProfile.vortex_ne_zero`).
-/

@[expose] public section

namespace GLSolvability

/-- **Corollary V′** (blueprint X5): every profile is positive on `(0, ∞)`, and its vortex
vanishes only at the origin. -/
theorem corollaryV : CorollaryV := by
  intro w hw
  exact ⟨fun _ hr => hw.pos hr, fun _ hx => hw.vortex_ne_zero hx⟩

end GLSolvability
