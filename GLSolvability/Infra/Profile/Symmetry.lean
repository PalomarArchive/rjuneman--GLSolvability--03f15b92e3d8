/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GLSolvability.Infra.Profile.LocalUniqueness

/-!
# Symmetries of the profile equation

Node V2 of `BLUEPRINT.md`. The profile equation (1.3) is odd in `w`: `−w` solves it whenever `w`
does, and `0` solves it. With the uniqueness half of V1 this gives, near `0`: the solution with
`w/r → 0` is `0`, and the solution with `w/r → −α` is minus the one with `w/r → α`. The same
statements for the global shooting family are part of V3 (`Continuation.lean`).

## Main results

* `GLSolvability.SolvesProfileODE.neg`, `GLSolvability.solvesProfileODE_zero`
* `GLSolvability.eqOn_zero_of_solvesProfileODE`, `GLSolvability.eqOn_neg_of_solvesProfileODE`
-/

@[expose] public section

open Set Filter Topology

namespace GLSolvability

/-- The profile equation is odd: `−w` solves it on `s` whenever `w` does. -/
theorem SolvesProfileODE.neg {w : ℝ → ℝ} {s : Set ℝ} (hw : SolvesProfileODE w s) :
    SolvesProfileODE (fun r ↦ -w r) s := by
  refine ⟨hw.1.neg, fun r hr ↦ ?_⟩
  have h1 : deriv (fun r ↦ -w r) = fun r ↦ -deriv w r := deriv.fun_neg'
  rw [h1, deriv.fun_neg]
  have := hw.2 r hr
  linear_combination -this

/-- The zero function solves the profile equation on every set. -/
theorem solvesProfileODE_zero (s : Set ℝ) : SolvesProfileODE (fun _ ↦ 0) s := by
  refine ⟨contDiffOn_const, fun r _ ↦ ?_⟩
  simp

/-- **The regular solution with `α = 0` is `0`** (blueprint V2). A solution on `(0, ε)` with
`w(r)/r → 0` vanishes near `0`. -/
theorem eqOn_zero_of_solvesProfileODE {w : ℝ → ℝ} {ε : ℝ} (hε : 0 < ε)
    (hw : SolvesProfileODE w (Ioo 0 ε)) (h : Tendsto (fun r ↦ w r / r) (𝓝[>] 0) (𝓝 0)) :
    ∃ ε' > 0, EqOn w 0 (Ioo 0 ε') := by
  obtain ⟨ε', hε', he⟩ := eventuallyEq_of_solvesProfileODE hε hw (solvesProfileODE_zero _) h
    (by simp)
  exact ⟨ε', hε', he⟩

/-- **`w_{−α} = −w_α` near the origin** (blueprint V2). If `w₁(r)/r → α` and `w₂(r)/r → −α` for
two solutions on `(0, ε)`, then `w₂ = −w₁` near `0`. -/
theorem eqOn_neg_of_solvesProfileODE {w₁ w₂ : ℝ → ℝ} {ε α : ℝ} (hε : 0 < ε)
    (hw₁ : SolvesProfileODE w₁ (Ioo 0 ε)) (hw₂ : SolvesProfileODE w₂ (Ioo 0 ε))
    (h₁ : Tendsto (fun r ↦ w₁ r / r) (𝓝[>] 0) (𝓝 α))
    (h₂ : Tendsto (fun r ↦ w₂ r / r) (𝓝[>] 0) (𝓝 (-α))) :
    ∃ ε' > 0, EqOn w₂ (fun r ↦ -w₁ r) (Ioo 0 ε') := by
  exact
  eventuallyEq_of_solvesProfileODE hε hw₂ hw₁.neg h₂ (by simpa [neg_div] using h₁.neg)

end GLSolvability
