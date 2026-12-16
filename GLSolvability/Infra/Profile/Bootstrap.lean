/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GLSolvability.Infra.Profile.ProfileODE

/-!
# Smoothness of solutions of the profile equation

Node V16 of `BLUEPRINT.md`. A `C²` solution of the profile equation (1.3),
`w'' = −w'/r + w/r² − (1 − w²) w`, on an open set of positive radii is `C^∞` there: if `w` is
`C^{n+2}`, the right-hand side is `C^{n+1}`, so `w'` is `C^{n+2}` and `w` is `C^{n+3}`.
Differentiating the equation once gives the third derivative,
`w''' = −w''/r + 2w'/r² − 2w/r³ − (1 − 3w²) w'`, which at a critical point with `w'' = 0` is
`−2w/r³` (used by V7).

## Main results

* `GLSolvability.SolvesProfileODE.contDiffOn_infty`
* `GLSolvability.SolvesProfileODE.deriv_deriv_deriv`
* `GLSolvability.IsVortexProfile.contDiffOn_infty`
-/

@[expose] public section

open Set Filter Topology
open scoped ContDiff

namespace GLSolvability

private noncomputable def profileRhs (w : ℝ → ℝ) (r : ℝ) : ℝ :=
  -(1 / r) * deriv w r + (1 / r ^ 2) * w r - (1 - w r ^ 2) * w r

private theorem eqOn_profileRhs {w : ℝ → ℝ} {s : Set ℝ} (hw : SolvesProfileODE w s) :
    EqOn (deriv (deriv w)) (profileRhs w) s := by
  intro r hr
  have := hw.2 r hr
  simp only [profileRhs]
  linarith

/-- **Bootstrap regularity** (blueprint V16): a solution of the profile equation (1.3) on an open
set of positive radii is `C^∞` there. -/
theorem SolvesProfileODE.contDiffOn_infty {w : ℝ → ℝ} {s : Set ℝ} (hs : IsOpen s)
    (hs0 : s ⊆ Ioi 0) (hw : SolvesProfileODE w s) : ContDiffOn ℝ ∞ w s := by
  have key : ∀ n : ℕ, ContDiffOn ℝ (n + 2 : ℕ) w s := by
    intro n
    induction n with
    | zero => simpa using hw.1
    | succ n ih =>
      have hd : ContDiffOn ℝ (n + 1 : ℕ) (deriv w) s :=
        ih.deriv_of_isOpen hs (by norm_cast)
      have hinv : ContDiffOn ℝ (n + 1 : ℕ) (fun r : ℝ ↦ 1 / r) s :=
        (contDiffOn_const.div contDiffOn_id fun r hr ↦ (hs0 hr).ne')
      have hw' : ContDiffOn ℝ (n + 1 : ℕ) w s := ih.of_le (by norm_cast; omega)
      have hg : ContDiffOn ℝ (n + 1 : ℕ) (profileRhs w) s := by
        unfold profileRhs
        exact ((hinv.neg.mul hd).add ((hinv.pow 2).congr (fun r _ ↦ by simp) |>.mul
          hw')).sub ((contDiffOn_const.sub (hw'.pow 2)).mul hw')
      have hdd : ContDiffOn ℝ (n + 1 : ℕ) (deriv (deriv w)) s :=
        hg.congr (eqOn_profileRhs hw)
      have h1 : ContDiffOn ℝ (n + 2 : ℕ) (deriv w) s := by
        rw [show ((n + 2 : ℕ) : WithTop ℕ∞) = ((n + 1 : ℕ) : WithTop ℕ∞) + 1 by norm_cast]
        exact (contDiffOn_succ_iff_deriv_of_isOpen hs).2
          ⟨hd.differentiableOn (by simp), by simp, hdd⟩
      rw [show ((n + 1 + 2 : ℕ) : WithTop ℕ∞) = ((n + 2 : ℕ) : WithTop ℕ∞) + 1 by norm_cast]
      exact (contDiffOn_succ_iff_deriv_of_isOpen hs).2
          ⟨hw'.differentiableOn (by simp), by simp, h1⟩
  exact _root_.contDiffOn_infty.2 fun n ↦ (key n).of_le (by norm_cast; omega)

/-- **The third derivative** (blueprint V16): differentiating (1.3),
`w''' = −w''/r + 2w'/r² − 2w/r³ − (1 − 3w²) w'`. -/
theorem SolvesProfileODE.deriv_deriv_deriv {w : ℝ → ℝ} {s : Set ℝ} (hs : IsOpen s)
    (hs0 : s ⊆ Ioi 0) (hw : SolvesProfileODE w s) {r : ℝ} (hr : r ∈ s) :
    deriv (deriv (deriv w)) r =
      -(1 / r) * deriv (deriv w) r + (2 / r ^ 2) * deriv w r - (2 / r ^ 3) * w r -
        (1 - 3 * w r ^ 2) * deriv w r := by
  have hr0 : r ≠ 0 := (hs0 hr).ne'
  have hev : deriv (deriv w) =ᶠ[𝓝 r] profileRhs w :=
    Filter.eventuallyEq_of_mem (hs.mem_nhds hr) (eqOn_profileRhs hw)
  rw [hev.deriv_eq]
  have hd1 : DifferentiableAt ℝ w r :=
    (hw.1.contDiffAt (hs.mem_nhds hr)).differentiableAt (by norm_num)
  have hd2 : DifferentiableAt ℝ (deriv w) r :=
    ((hw.1.deriv_of_isOpen hs (m := 1) (by norm_num)).contDiffAt
      (hs.mem_nhds hr)).differentiableAt (by norm_num)
  have hinv : HasDerivAt (fun r : ℝ ↦ 1 / r) (-(1 / r ^ 2)) r := by
    simpa [one_div] using hasDerivAt_inv hr0
  have hinv2 : HasDerivAt (fun r : ℝ ↦ 1 / r ^ 2) (-(2 / r ^ 3)) r := by
    have := (hasDerivAt_const r (1 : ℝ)).div (hasDerivAt_pow 2 r) (pow_ne_zero 2 hr0)
    refine this.congr_deriv ?_
    field_simp
    ring
  have h : HasDerivAt (profileRhs w) (-(-(1 / r ^ 2)) * deriv w r + (-(1 / r)) * deriv (deriv w) r +
      ((-(2 / r ^ 3)) * w r + (1 / r ^ 2) * deriv w r) -
      ((0 - 2 * w r * deriv w r) * w r + (1 - w r ^ 2) * deriv w r)) r := by
    have h2 : HasDerivAt (fun x ↦ w x ^ 2) (2 * w r * deriv w r) r := by
      have := (hasDerivAt_pow 2 (w r)).comp r hd1.hasDerivAt
      refine this.congr_deriv ?_
      norm_num
    exact ((hinv.neg.mul hd2.hasDerivAt).add (hinv2.mul hd1.hasDerivAt)).sub
      (((hasDerivAt_const r (1 : ℝ)).sub h2).mul hd1.hasDerivAt)
  rw [h.deriv]
  field_simp
  ring

/-- A vortex profile is `C^∞` on `(0, ∞)` (blueprint V16, used by V7 and V10). -/
theorem IsVortexProfile.contDiffOn_infty {w : ℝ → ℝ} (hw : IsVortexProfile w) :
    ContDiffOn ℝ ∞ w (Ioi 0) :=
  SolvesProfileODE.contDiffOn_infty isOpen_Ioi subset_rfl hw.solvesProfileODE

end GLSolvability
