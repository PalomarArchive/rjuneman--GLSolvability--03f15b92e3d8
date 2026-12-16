/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GLSolvability.Infra.ModeSystem.Basic

/-!
# Sign conjugacy of the mode systems

Node K2 of `BLUEPRINT.md` (Corollaries 3.2 and 4.2 of the paper). With `J = diag(1, −1)`,
`J M_{k,−σ} = M_{k,σ} J`, so `u` solves the mode system with sign `−σ` and right-hand side `f`
exactly when `Ju` solves the system with sign `σ` and right-hand side `Jf`. Type 2 (`σ = −1`)
therefore reduces to type 1 (`σ = 1`); `J` preserves componentwise absolute values, so bounds
transfer.

## Main definitions

* `GLSolvability.signFlip`: `J = diag(1, −1)`.

## Main results

* `GLSolvability.norm_signFlip`, `GLSolvability.abs_signFlip_apply`
* `GLSolvability.signFlip_modeCoupling`
* `GLSolvability.isModeSolution_neg_iff`
* `GLSolvability.isModeSolution_two_iff`
-/

@[expose] public section

namespace GLSolvability

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

/-- `J = diag(1, −1)` on `ℝ²` (Corollaries 3.2 and 4.2 of the paper). -/
noncomputable def signFlip : ℝ² →L[ℝ] ℝ² :=
  Matrix.toEuclideanCLM (𝕜 := ℝ) !![1, 0; 0, -1]

/-- `J (v₁, v₂) = (v₁, −v₂)`. -/
theorem signFlip_apply (v : ℝ²) : signFlip v = !₂[v 0, -v 1] := by
  ext i
  fin_cases i <;> simp [signFlip, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

/-- `J` is an involution. -/
theorem signFlip_signFlip (v : ℝ²) : signFlip (signFlip v) = v := by
  ext i
  fin_cases i <;> simp [signFlip_apply]

/-- `J` preserves the absolute value of each component. -/
theorem abs_signFlip_apply (v : ℝ²) (i : Fin 2) : |signFlip v i| = |v i| := by
  fin_cases i <;> simp [signFlip_apply]

/-- `J` is an isometry: `|Jv| = |v|`. -/
theorem norm_signFlip (v : ℝ²) : ‖signFlip v‖ = ‖v‖ := by
  simp [EuclideanSpace.norm_eq, Fin.sum_univ_two, signFlip_apply]

/-- `J M_{k,−σ} = M_{k,σ} J`. -/
theorem signFlip_modeCoupling (k : ℕ) (σ m : ℝ) (v : ℝ²) :
    signFlip (modeCoupling k (-σ) m v) = modeCoupling k σ m (signFlip v) := by
  ext i
  fin_cases i
  · simp [signFlip_apply, modeCoupling_apply]
  · simp [signFlip_apply, modeCoupling_apply]
    ring

/-- One direction of the conjugacy, for every sign. -/
private theorem isModeSolution_signFlip {w : ℝ → ℝ} {k : ℕ} {σ : ℝ} {I : Set ℝ}
    {f u u' : ℝ → ℝ²} (h : IsModeSolution w k (-σ) I f u u') :
    IsModeSolution w k σ I (fun r ↦ signFlip (f r)) (fun r ↦ signFlip (u r))
      (fun r ↦ signFlip (u' r)) := by
  intro r hr
  obtain ⟨h₁, h₂⟩ := h r hr
  refine ⟨signFlip.hasFDerivAt.comp_hasDerivAt r h₁,
    (signFlip.hasFDerivAt.comp_hasDerivAt r h₂).congr_deriv ?_⟩
  simp only [map_add, map_sub, map_smul, signFlip_modeCoupling]

/-- **Sign conjugacy** (blueprint K2): `Q_{k,−σ} u = f` if and only if `Q_{k,σ}(Ju) = Jf`. -/
theorem isModeSolution_neg_iff {w : ℝ → ℝ} {k : ℕ} {σ : ℝ} {I : Set ℝ} {f u u' : ℝ → ℝ²} :
    IsModeSolution w k (-σ) I f u u' ↔
      IsModeSolution w k σ I (fun r ↦ signFlip (f r)) (fun r ↦ signFlip (u r))
        (fun r ↦ signFlip (u' r)) := by
  refine ⟨isModeSolution_signFlip, fun h ↦ ?_⟩
  rw [← neg_neg σ] at h
  simpa only [signFlip_signFlip] using isModeSolution_signFlip h

/-- **Type 2 reduces to type 1** (blueprint K2): the type-2 system for `u` and `f` is the type-1
system for `Ju` and `Jf`. -/
theorem isModeSolution_two_iff {w : ℝ → ℝ} {k : ℕ} {I : Set ℝ} {f u u' : ℝ → ℝ²} :
    IsModeSolution w k ModeType.two.sign I f u u' ↔
      IsModeSolution w k ModeType.one.sign I (fun r ↦ signFlip (f r)) (fun r ↦ signFlip (u r))
        (fun r ↦ signFlip (u' r)) := by
  simpa only [ModeType.sign] using isModeSolution_neg_iff (σ := 1)

end GLSolvability
