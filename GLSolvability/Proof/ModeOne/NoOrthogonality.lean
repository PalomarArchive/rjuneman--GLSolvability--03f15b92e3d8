/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GLSolvability.Proof.ModeOne.TypeOne
public import GLSolvability.Proof.ModeSystem.Conjugacy

/-!
# Mode one without orthogonality

Node T11 of `BLUEPRINT.md` (Remark 3.9 of the paper). For locally Hölder `h` with `‖h‖_** < ∞`
whose quotient `h/(iW)` is a single mode `1` of either type, with no orthogonality condition, the
equation `Lφ = h` has a solution `φ ∈ C²(ℝ²)` with the bounds of Theorem B:
`sup_{0 < |x| ≤ 2} |ψ| ≤ C ‖h‖_**`, and `|ψ₁| ≤ C |x| ‖h‖_**`, `|ψ₂| ≤ C ‖h‖_**` for `|x| ≥ 2`
(T8 without orthogonality; type 2 by K2).

## Main results

* `GLSolvability.mode_one_without_orthogonality`
-/

@[expose] public section

open Set Real
open scoped NNReal ENNReal

namespace GLSolvability

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

/-- **Paper Remark 3.9** (blueprint T11): there is `C`, depending only on `w`, such that for every
locally Hölder `h` with `‖h‖_** < ∞` and `h/(iW)` a single mode `1` of either type, the equation
`Lφ = h` has a solution `φ ∈ C²(ℝ²)` with the bounds of Theorem B (1.18). -/
theorem mode_one_without_orthogonality {w : ℝ → ℝ} (hw : IsVortexProfile w) :
    ∃ C : ℝ≥0, ∀ (l : ModeType) (h : ℝ² → ℂ), LocallyHolder h → normStarStar w h < ⊤ →
      IsSingleMode (psi w h) 1 l (Ioi 0) →
      ∃ φ : ℝ² → ℂ, ContDiff ℝ 2 φ ∧ (∀ x, linearizedOp w φ x = h x) ∧
        (⨆ (x : ℝ²) (_ : 0 < ‖x‖ ∧ ‖x‖ ≤ 2), ‖psi w φ x‖ₑ) ≤ C * normStarStar w h ∧
        ∀ x : ℝ², 2 ≤ ‖x‖ →
          ‖(psi w φ x).re‖ₑ ≤ C * ‖x‖ₑ * normStarStar w h ∧
          ‖(psi w φ x).im‖ₑ ≤ C * normStarStar w h := by
  obtain ⟨C, hC, hcore⟩ := hw.exists_modeOne_solution
  refine ⟨C.toNNReal, fun l h hh hfin hsm ↦ ?_⟩
  have hne : normStarStar w h ≠ ⊤ := hfin.ne
  obtain ⟨φ, hφ, hL, hA, hB, -⟩ := hcore l h hh hne hsm
  refine ⟨φ, hφ, hL, iSup₂_le fun x hx ↦ ?_, fun x hx ↦ ⟨?_, ?_⟩⟩
  · rw [← ofReal_norm, ← ofReal_mul_toReal hC hne]
    exact ENNReal.ofReal_le_ofReal (hA x (norm_pos_iff.mp hx.1) hx.2)
  · rw [Real.enorm_eq_ofReal_abs, ← ofReal_norm, ← ENNReal.ofReal_toReal hne]
    change _ ≤ ENNReal.ofReal C * _ * _
    rw [← ENNReal.ofReal_mul hC, ← ENNReal.ofReal_mul (mul_nonneg hC (norm_nonneg _))]
    refine ENNReal.ofReal_le_ofReal ((hB x hx).1.trans (le_of_eq ?_))
    ring
  · rw [Real.enorm_eq_ofReal_abs, ← ofReal_mul_toReal hC hne]
    exact ENNReal.ofReal_le_ofReal (hB x hx).2

end GLSolvability
