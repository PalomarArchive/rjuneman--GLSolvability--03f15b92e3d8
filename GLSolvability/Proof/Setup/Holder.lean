/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GLSolvability.Statements.LocallyHolder

/-!
# Continuity of locally Hölder fields

A field that is Hölder on every compact set (`LocallyHolder`, the regularity class of Theorems A
and B) is continuous, hence measurable. Used by F6, F7 and F8 of `BLUEPRINT.md`.

## Main results

* `GLSolvability.LocallyHolder.continuous`
-/

@[expose] public section

namespace GLSolvability

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

/-- A locally Hölder field is continuous. -/
theorem LocallyHolder.continuous {h : ℝ² → ℂ} (hh : LocallyHolder h) : Continuous h := by
  obtain ⟨β, hβ, -, hK⟩ := hh
  refine continuous_iff_continuousAt.mpr fun x ↦ ?_
  obtain ⟨C, hC⟩ := hK (Metric.closedBall x 1) (isCompact_closedBall x 1)
  exact (hC.continuousOn hβ).continuousAt (Metric.closedBall_mem_nhds x one_pos)

end GLSolvability
