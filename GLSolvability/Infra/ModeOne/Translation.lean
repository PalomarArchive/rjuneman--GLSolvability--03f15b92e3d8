/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GLSolvability.Infra.ModeSystem.Basic
public import GLSolvability.Preliminaries.Analysis.InnerProductSpace.PiL2

/-!
# The translation solution of the mode-one system

Node T1 of `BLUEPRINT.md` (Section 3 of the paper). The pair `z₁₁ = (1/r, −w'/w)` solves the
homogeneous type-1 mode-1 system (3.9),
`u'' + (1/r + 2w'/w) u' − r⁻² M_{1,1}(w²r²) u = 0`, on `(0, ∞)`; it comes from translating the
vortex. Its derivative is `(−r⁻², −(w'/w)')`. Near `0` it is `(r⁻¹, −r⁻¹ + O(r))`, and near `∞` it
is `(r⁻¹, −r⁻³ + O(r⁻⁵))`, with derivatives; globally `|z₁₁| ≤ C/r` and `|z₁₁'| ≤ C/r²`.

## Main definitions

* `GLSolvability.translationSol`, `GLSolvability.translationSolDeriv`

## Main results

* `GLSolvability.IsVortexProfile.isModeSolution_translationSol`
* `GLSolvability.IsVortexProfile.exists_translationSol_origin`
* `GLSolvability.IsVortexProfile.exists_translationSol_infinity`
* `GLSolvability.IsVortexProfile.exists_norm_translationSol_le`
-/

@[expose] public section

open Set Filter Topology

namespace GLSolvability

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

variable {w : ℝ → ℝ}

/-- The translation solution `z₁₁(r) = (1/r, −w'(r)/w(r))` of (3.9) (blueprint T1). -/
noncomputable def translationSol (w : ℝ → ℝ) (r : ℝ) : ℝ² :=
  !₂[r⁻¹, -(deriv w r / w r)]

/-- The derivative `z₁₁'(r) = (−r⁻², −(w'/w)'(r))` of the translation solution. -/
noncomputable def translationSolDeriv (w : ℝ → ℝ) (r : ℝ) : ℝ² :=
  !₂[-(r ^ 2)⁻¹, -deriv (fun s ↦ deriv w s / w s) r]

/-- The first component of the translation solution is `r⁻¹`. -/
@[simp]
theorem translationSol_apply_zero (r : ℝ) : translationSol w r 0 = r⁻¹ := by
  rfl

/-- The second component of the translation solution is `−w'/w`. -/
@[simp]
theorem translationSol_apply_one (r : ℝ) : translationSol w r 1 = -(deriv w r / w r) := by
  rfl

/-- The first component of the derivative of the translation solution is `−r⁻²`. -/
@[simp]
theorem translationSolDeriv_apply_zero (r : ℝ) : translationSolDeriv w r 0 = -(r ^ 2)⁻¹ := by
  rfl

/-- The second component of the derivative of the translation solution is `−(w'/w)'`. -/
@[simp]
theorem translationSolDeriv_apply_one (r : ℝ) :
    translationSolDeriv w r 1 = -deriv (fun s ↦ deriv w s / w s) r := by
  rfl

/-- `β = w'/w` is differentiable at `r > 0`. -/
private theorem hasDerivAt_logDeriv (hw : IsVortexProfile w) {r : ℝ} (hr : 0 < r) :
    HasDerivAt (fun s ↦ deriv w s / w s) (deriv (fun s ↦ deriv w s / w s) r) r :=
  ((hw.contDiffOn_logDeriv.contDiffAt (Ioi_mem_nhds hr)).differentiableAt (by simp)).hasDerivAt

/-- **The translation solution solves (3.9)** (blueprint T1): `z₁₁` is a homogeneous solution of
the type-1 mode-1 system on `(0, ∞)`, with derivative `translationSolDeriv w`. -/
theorem IsVortexProfile.isModeSolution_translationSol (hw : IsVortexProfile w) :
    IsModeSolution w 1 1 (Ioi 0) 0 (translationSol w) (translationSolDeriv w) := by
  intro r (hr : 0 < r)
  have hr0 : r ≠ 0 := hr.ne'
  have hwr : w r ≠ 0 := (hw.pos hr).ne'
  set β : ℝ → ℝ := fun s ↦ deriv w s / w s with hβdef
  have hβ : HasDerivAt β (deriv β r) r := hasDerivAt_logDeriv hw hr
  refine ⟨hasDerivAt_euclidean_pair (hasDerivAt_inv hr0) hβ.neg, ?_⟩
  -- the Riccati form of `β'` near `r`
  set F : ℝ → ℝ := fun s ↦ 1 / s ^ 2 - β s / s - (1 - w s ^ 2) - β s ^ 2 with hFdef
  have heq : deriv β =ᶠ[𝓝 r] F :=
    Filter.eventually_of_mem (Ioi_mem_nhds hr) fun s hs ↦ hw.deriv_logDeriv_eq hs
  have hF : HasDerivAt F
      ((0 * r ^ 2 - 1 * (↑2 * r ^ (2 - 1))) / (r ^ 2) ^ 2 -
        (deriv β r * r - β r * 1) / r ^ 2 - (0 - ↑2 * w r ^ (2 - 1) * deriv w r) -
          ↑2 * β r ^ (2 - 1) * deriv β r) r :=
    ((((hasDerivAt_const r (1 : ℝ)).div (hasDerivAt_pow 2 r) (pow_ne_zero 2 hr0)).sub
      (hβ.div (hasDerivAt_id' r) hr0)).sub
      ((hasDerivAt_const r (1 : ℝ)).sub ((hw.hasDerivAt hr).pow 2))).sub (hβ.pow 2)
  have h2 := (hF.congr_of_eventuallyEq heq).neg
  have h1 := ((hasDerivAt_pow 2 r).inv (pow_ne_zero 2 hr0)).neg
  refine (hasDerivAt_euclidean_pair h1 h2).congr_deriv ?_
  ext i
  fin_cases i
  · simp [modeCoupling_apply, translationSol, translationSolDeriv]
    field_simp
    ring
  · simp [modeCoupling_apply, translationSol, translationSolDeriv, hβdef]
    field_simp
    ring

/-- The components of `z₁₁` have opposite signs, and `|z₁₁,₂| < z₁₁,₁` (V12). -/
theorem IsVortexProfile.translationSol_apply_one_neg (hw : IsVortexProfile w) {r : ℝ}
    (hr : 0 < r) : translationSol w r 1 < 0 ∧ -translationSol w r 1 < translationSol w r 0 := by
  rw [translationSol_apply_one, translationSol_apply_zero, neg_neg, inv_eq_one_div]
  exact ⟨neg_neg_of_pos (hw.logDeriv_pos hr), hw.logDeriv_lt_inv hr⟩

/-- **`z₁₁` at the origin** (blueprint T1): `z₁₁ = (r⁻¹, −r⁻¹ + O(r))` and
`z₁₁' = (−r⁻², r⁻² + O(1))` on `(0, 1]`. -/
theorem IsVortexProfile.exists_translationSol_origin (hw : IsVortexProfile w) :
    ∃ C : ℝ, ∀ r ∈ Ioc (0 : ℝ) 1,
      |translationSol w r 1 + r⁻¹| ≤ C * r ∧ |translationSolDeriv w r 1 - (r ^ 2)⁻¹| ≤ C := by
  obtain ⟨C, h0, -⟩ := hw.exists_logDeriv_bounds
  refine ⟨C, fun r hr ↦ ?_⟩
  obtain ⟨h1, h2⟩ := h0 r hr
  rw [translationSol_apply_one, translationSolDeriv_apply_one]
  constructor
  · rw [show -(deriv w r / w r) + r⁻¹ = -(deriv w r / w r - 1 / r) by ring, abs_neg]
    exact h1
  · rw [show -deriv (fun s ↦ deriv w s / w s) r - (r ^ 2)⁻¹ =
        -(deriv (fun s ↦ deriv w s / w s) r + 1 / r ^ 2) by ring, abs_neg]
    exact h2

/-- **`z₁₁` at infinity** (blueprint T1): `z₁₁ = (r⁻¹, −r⁻³ + O(r⁻⁵))` and
`z₁₁' = (−r⁻², 3r⁻⁴ + O(r⁻⁶))` on `[1, ∞)`. -/
theorem IsVortexProfile.exists_translationSol_infinity (hw : IsVortexProfile w) :
    ∃ C : ℝ, ∀ r, 1 ≤ r →
      |translationSol w r 1 + (r ^ 3)⁻¹| ≤ C / r ^ 5 ∧
        |translationSolDeriv w r 1 - 3 / r ^ 4| ≤ C / r ^ 6 := by
  obtain ⟨C, hC⟩ := hw.exists_sharp_infinity
  refine ⟨C, fun r hr ↦ ?_⟩
  obtain ⟨-, h1, h2⟩ := hC r hr
  rw [translationSol_apply_one, translationSolDeriv_apply_one]
  constructor
  · rw [show -(deriv w r / w r) + (r ^ 3)⁻¹ = -(deriv w r / w r - 1 / r ^ 3) by ring, abs_neg]
    exact h1
  · rw [show -deriv (fun s ↦ deriv w s / w s) r - 3 / r ^ 4 =
        -(deriv (fun s ↦ deriv w s / w s) r + 3 / r ^ 4) by ring, abs_neg]
    exact h2

/-- **Global envelopes** (blueprint T1): `|z₁₁| ≤ C/r` and `|z₁₁'| ≤ C/r²` on `(0, ∞)`. -/
theorem IsVortexProfile.exists_norm_translationSol_le (hw : IsVortexProfile w) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ r, 0 < r →
      ‖translationSol w r‖ ≤ C / r ∧ ‖translationSolDeriv w r‖ ≤ C / r ^ 2 := by
  obtain ⟨C₀, h0, hinf⟩ := hw.exists_logDeriv_bounds
  refine ⟨2 + |C₀|, by positivity, fun r hr ↦ ⟨?_, ?_⟩⟩
  · have hβ0 := hw.logDeriv_pos hr
    have hβ1 := hw.logDeriv_lt_inv hr
    refine (EuclideanSpace.norm_le_abs_add_abs _).trans ?_
    rw [translationSol_apply_zero, translationSol_apply_one, abs_neg, abs_of_pos hβ0,
      abs_of_pos (inv_pos.mpr hr)]
    have : (2 : ℝ) / r ≤ (2 + |C₀|) / r := by gcongr; linarith [abs_nonneg C₀]
    rw [one_div] at hβ1
    linarith [show (2 : ℝ) / r = r⁻¹ + r⁻¹ by ring]
  · refine (EuclideanSpace.norm_le_abs_add_abs _).trans ?_
    rw [translationSolDeriv_apply_zero, translationSolDeriv_apply_one, abs_neg, abs_neg,
      abs_of_pos (inv_pos.mpr (pow_pos hr 2))]
    set b := deriv (fun s ↦ deriv w s / w s) r
    have hr2 : 0 < r ^ 2 := pow_pos hr 2
    have hC : 0 ≤ |C₀| := abs_nonneg C₀
    have key : |b| ≤ (1 + |C₀|) / r ^ 2 := by
      rcases le_or_gt r 1 with h | h
      · have hb := (h0 r ⟨hr, h⟩).2
        have hb' : |b| ≤ C₀ + 1 / r ^ 2 := by
          have := abs_sub_abs_le_abs_sub b (-(1 / r ^ 2))
          rw [sub_neg_eq_add, abs_neg, abs_of_pos (by positivity : (0 : ℝ) < 1 / r ^ 2)] at this
          linarith
        have hle : r ^ 2 ≤ 1 := by nlinarith
        have : C₀ ≤ |C₀| / r ^ 2 := by
          rw [le_div_iff₀ hr2]
          nlinarith [le_abs_self C₀]
        rw [add_div]
        linarith
      · have hb := (hinf r h.le).2
        have h42 : r ^ 2 ≤ r ^ 4 := pow_le_pow_right₀ h.le (by norm_num)
        have : C₀ / r ^ 4 ≤ |C₀| / r ^ 2 :=
          (div_le_div_of_nonneg_right (le_abs_self C₀) (by positivity)).trans
            (div_le_div_of_nonneg_left hC hr2 h42)
        have : 0 ≤ 1 / r ^ 2 := by positivity
        rw [add_div]
        linarith
    have : (1 + |C₀|) / r ^ 2 + (r ^ 2)⁻¹ = (2 + |C₀|) / r ^ 2 := by field_simp; ring
    linarith

end GLSolvability
