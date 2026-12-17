/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GLSolvability.Proof.Profile.Shooting
public import GLSolvability.Proof.Profile.Uniqueness

/-!
# Theorem V: existence and uniqueness of the profile

Node V13 of `BLUEPRINT.md` (Theorem V of the paper): a degree-one vortex profile exists (V4,
by shooting) and is unique on `[0, ∞)` (V11).

## Main results

* `GLSolvability.isVortexProfile_exists_unique`
-/

@[expose] public section

open Set

namespace GLSolvability

/-- **Theorem V** (blueprint V13): there is a profile `w` (`IsVortexProfile w`), and any two
profiles agree on `[0, ∞)`. -/
theorem isVortexProfile_exists_unique :
    (∃ w : ℝ → ℝ, IsVortexProfile w) ∧
      ∀ w₁ w₂ : ℝ → ℝ, IsVortexProfile w₁ → IsVortexProfile w₂ → EqOn w₁ w₂ (Ici 0) := by
  obtain ⟨w, hw, -⟩ := exists_isVortexProfile
  exact ⟨⟨w, hw⟩, fun _ _ hw₁ hw₂ ↦ hw₁.eqOn_Ici hw₂⟩

end GLSolvability
