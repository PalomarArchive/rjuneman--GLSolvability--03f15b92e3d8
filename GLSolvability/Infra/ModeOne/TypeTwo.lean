/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GLSolvability.Infra.ModeOne.TypeOne
public import GLSolvability.Infra.ModeSystem.Conjugacy

/-!
# Solvability in mode one, type 2

Node T10 of `BLUEPRINT.md` (Corollary 3.2 of the paper). For locally Hölder `h` with
`‖h‖_** < ∞` whose quotient `h/(iW)` is a single mode `1` of type `2` (form (3.4)) and which is
orthogonal to `∂W/∂x₁`, the equation `Lφ = h` has a solution `φ ∈ C²(ℝ²)` with
`‖φ‖_* ≤ C ‖h‖_**`. The mode-one system of type 2 is conjugate to type 1 by
`J(v₁, v₂) = (v₁, −v₂)` (K2), and F7 turns the orthogonality into T8's condition for `J f`.

## Main results

* `GLSolvability.mode_one_type_two_solvability`
-/

@[expose] public section

open Set Real MeasureTheory
open scoped NNReal ENNReal InnerProductSpace

namespace GLSolvability

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

/-- **Paper Corollary 3.2** (blueprint T10): there is `C`, depending only on `w`, such that for
every locally Hölder `h` with `‖h‖_** < ∞`, `h/(iW)` a single mode `1` of type `2`, and
`⟨h, ∂W/∂x₁⟩ = 0`, the equation `Lφ = h` has a solution `φ ∈ C²(ℝ²)` with
`‖φ‖_* ≤ C ‖h‖_**`. -/
theorem mode_one_type_two_solvability {w : ℝ → ℝ} (hw : IsVortexProfile w) :
    ∃ C : ℝ≥0, ∀ h : ℝ² → ℂ, LocallyHolder h → normStarStar w h < ⊤ →
      IsSingleMode (psi w h) 1 .two (Ioi 0) →
      ∫ x, ⟪h x, fderiv ℝ (vortex w) x (EuclideanSpace.single 0 1)⟫_ℝ = 0 →
      ∃ φ : ℝ² → ℂ, ContDiff ℝ 2 φ ∧ (∀ x, linearizedOp w φ x = h x) ∧
        normStar w φ ≤ C * normStarStar w h := by
  obtain ⟨C, hC, hcore⟩ := hw.exists_modeOne_solution
  refine ⟨(C * (2 + (Real.log 2 ^ 2)⁻¹)).toNNReal, fun h hh hfin hsm horth ↦ ?_⟩
  have hne : normStarStar w h ≠ ⊤ := hfin.ne
  obtain ⟨φ, hφ, hL, -, -, hb⟩ := hcore .two h hh hne hsm
  refine ⟨φ, hφ, hL, normStar_le_of_norm_psi_le hC hne (hb ?_)⟩
  rw [hw.integral_inner_fderiv_vortex_zero_eq hh.continuous hne] at horth
  have hI := (mul_eq_zero.mp horth).resolve_left (neg_ne_zero.mpr pi_ne_zero)
  refine (setIntegral_congr_fun measurableSet_Ioi fun r _ ↦ ?_).trans hI
  simp only [ModeType.sign]
  ring

end GLSolvability
