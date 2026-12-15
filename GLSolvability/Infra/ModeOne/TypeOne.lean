/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
import GLSolvability.Infra.ModeOne.Symplectic
import GLSolvability.Infra.ModeOne.Estimates
import GLSolvability.Infra.Fourier.Pairing
import GLSolvability.Infra.Fourier.Lift
import GLSolvability.Infra.Elliptic.RemovableOrigin
import GLSolvability.Infra.Setup.Norms
import GLSolvability.Infra.Setup.Holder
import GLSolvability.Infra.ModeSystem.Conjugacy
import GLSolvability.Mathlib.Analysis.InnerProductSpace.PolarRepresentation

/-!
# Solvability in mode one, type 1

Node T9 of `BLUEPRINT.md` (Proposition 3.1 of the paper). For locally Hölder `h` with
`‖h‖_** < ∞` whose quotient `h/(iW)` is a single mode `1` of type `1` (form (3.1)) and which is
orthogonal to `∂W/∂x₂`, the equation `Lφ = h` has a solution `φ ∈ C²(ℝ²)` with
`‖φ‖_* ≤ C ‖h‖_**`: the mode coefficients of `h/(iW)` are the forcing `f` of the mode-one system
(F4), bounded by G4; the particular solution (3.17) of T7 for the symplectic basis of T6 is
estimated by T8, with the orthogonality condition in the form of F7; the lift solves `Lφ = h` off
the origin (F4), and the origin is removable (E5).

## Main results

* `GLSolvability.mode_one_type_one_solvability`
* `IsVortexProfile.exists_modeOne_solution` gives solutions and bounds for both types.
* `normStar_le_of_norm_psi_le` bounds `‖φ‖_*` from a pointwise bound on `ψ`.
* `ofReal_mul_toReal` converts real bounds involving finite extended nonnegative reals.
-/

open Set Real MeasureTheory
open scoped NNReal ENNReal InnerProductSpace

namespace GLSolvability

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

variable {w : ℝ → ℝ}

/-! ### Step 1: the forcing -/

/-- The angle at which the first coefficient of a mode-one profile of type `l` is read off. -/
private noncomputable def angle₀ : ModeType → ℝ
  | .one => 0
  | .two => π / 2

/-- The angle at which the second coefficient of a mode-one profile of type `l` is read off. -/
private noncomputable def angle₁ : ModeType → ℝ
  | .one => π / 2
  | .two => 0

/-- The coefficients of a mode-one profile are its values at `angle₀`, `angle₁`. -/
private theorem modeProfile_angle (l : ModeType) (v : ℝ²) :
    (modeProfile 1 l v (angle₀ l)).re = v 0 ∧ (modeProfile 1 l v (angle₁ l)).im = v 1 := by
  cases l <;> simp [modeProfile, angle₀, angle₁]

/-- `r ↦ ψ(r e^{iθ})` is continuous on `(0, ∞)` for continuous `h`. -/
private theorem continuousOn_psi_polar (hw : IsVortexProfile w) {h : ℝ² → ℂ} (hh : Continuous h)
    (θ : ℝ) : ContinuousOn (fun r ↦ psi w h (EuclideanSpace.polar r θ)) (Ioi 0) := by
  intro r hr
  have hp : Continuous fun r : ℝ ↦ EuclideanSpace.polar r θ := by
    unfold EuclideanSpace.polar
    fun_prop
  have hne : EuclideanSpace.polar r θ ≠ 0 := by
    intro h0
    have := EuclideanSpace.norm_polar_of_pos (mem_Ioi.mp hr) θ
    rw [h0, norm_zero] at this
    exact (ne_of_gt (mem_Ioi.mp hr)) this.symm
  have hW : Continuous (vortex w) := hw.contDiff_vortex.continuous
  exact ((hh.comp hp).continuousAt.div (continuous_const.mul (hW.comp hp)).continuousAt
    (mul_ne_zero Complex.I_ne_zero (hw.vortex_ne_zero hne))).continuousWithinAt

/-- **Step 1** (T9 design, step 1): for continuous `h` with `‖h‖_** < ∞` and `h/(iW)` a single
mode `1` of type `l`, its coefficients `f` are continuous on `(0, ∞)`, `|f| ≤ C‖h‖_**/r` on
`(0, 2]`, and `|f₁| ≤ C‖h‖_** r⁻²`, `|f₂| ≤ C‖h‖_**` on `[2, ∞)` (G4). -/
private theorem modeOne_forcing (hw : IsVortexProfile w) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (l : ModeType) (h : ℝ² → ℂ), Continuous h → normStarStar w h ≠ ⊤ →
      IsSingleMode (psi w h) 1 l (Ioi 0) →
      ∃ f : ℝ → ℝ², ContinuousOn f (Ioi 0) ∧
        (∀ r ∈ Ioi (0 : ℝ), ∀ θ,
          psi w h (EuclideanSpace.polar r θ) = modeProfile 1 l (f r) θ) ∧
        (∀ r ∈ Ioc (0 : ℝ) 2, ‖f r‖ ≤ C * (normStarStar w h).toReal / r) ∧
        (∀ r, 2 ≤ r → |f r 0| ≤ C * (normStarStar w h).toReal / r ^ 2 ∧
          |f r 1| ≤ C * (normStarStar w h).toReal) := by
  obtain ⟨C₀, hC₀, hpsi⟩ := hw.exists_norm_psi_le_of_normStarStar
  refine ⟨2 * C₀ + 1, by positivity, fun l h hh hne ⟨v, hv⟩ ↦ ?_⟩
  have hH0 : 0 ≤ (normStarStar w h).toReal := ENNReal.toReal_nonneg
  set H := (normStarStar w h).toReal with hH
  set f : ℝ → ℝ² := fun r ↦ !₂[(psi w h (EuclideanSpace.polar r (angle₀ l))).re,
    (psi w h (EuclideanSpace.polar r (angle₁ l))).im] with hf
  have hf0 : ∀ r, f r 0 = (psi w h (EuclideanSpace.polar r (angle₀ l))).re := fun r ↦ by
    simp [hf]
  have hf1 : ∀ r, f r 1 = (psi w h (EuclideanSpace.polar r (angle₁ l))).im := fun r ↦ by
    simp [hf]
  have hfv : ∀ r ∈ Ioi (0 : ℝ), f r = v r := by
    intro r hr
    obtain ⟨e0, e1⟩ := modeProfile_angle l (v r)
    ext i
    fin_cases i
    · rw [show ((⟨0, by norm_num⟩ : Fin 2)) = 0 from rfl, hf0, hv r hr, e0]
    · rw [show ((⟨1, by norm_num⟩ : Fin 2)) = 1 from rfl, hf1, hv r hr, e1]
  refine ⟨f, ?_, fun r hr θ ↦ by rw [hv r hr θ, hfv r hr], ?_, ?_⟩
  · have h0 := Complex.continuous_re.comp_continuousOn (continuousOn_psi_polar hw hh (angle₀ l))
    have h1 := Complex.continuous_im.comp_continuousOn (continuousOn_psi_polar hw hh (angle₁ l))
    have hpair : ContinuousOn (fun r ↦ ![(psi w h (EuclideanSpace.polar r (angle₀ l))).re,
        (psi w h (EuclideanSpace.polar r (angle₁ l))).im]) (Ioi 0) := by
      refine continuousOn_pi.mpr fun i ↦ ?_
      fin_cases i
      · exact h0
      · exact h1
    exact (EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.comp_continuousOn hpair
  · intro r hr
    have hn : ∀ θ, ‖EuclideanSpace.polar r θ‖ = r := EuclideanSpace.norm_polar_of_pos hr.1
    have b : ∀ θ, ‖psi w h (EuclideanSpace.polar r θ)‖ ≤ C₀ * H / r := fun θ ↦ by
      have := hpsi h hne (EuclideanSpace.polar r θ) (by rw [hn]; exact hr.1)
        (by rw [hn]; exact hr.2)
      rwa [hn] at this
    have e0 : |f r 0| ≤ C₀ * H / r := by rw [hf0]; exact (Complex.abs_re_le_norm _).trans (b _)
    have e1 : |f r 1| ≤ C₀ * H / r := by rw [hf1]; exact (Complex.abs_im_le_norm _).trans (b _)
    have hsplit : (2 * C₀ + 1) * H / r = 2 * (C₀ * H / r) + H / r := by ring
    have hHr : 0 ≤ H / r := div_nonneg hH0 hr.1.le
    rw [hsplit]
    exact (ModeOneEstimates.norm_le_abs_add_abs _).trans (by linarith)
  · intro r hr
    have hr0 : 0 < r := by linarith
    have hn : ∀ θ, ‖EuclideanSpace.polar r θ‖ = r := EuclideanSpace.norm_polar_of_pos hr0
    have a0 := abs_re_psi_le_of_normStarStar hne (x := EuclideanSpace.polar r (angle₀ l))
      (by rw [hn]; exact hr)
    have a1 := abs_im_psi_le_of_normStarStar hne (x := EuclideanSpace.polar r (angle₁ l))
      (by rw [hn]; exact hr)
    rw [hn] at a0
    rw [hf0, hf1]
    refine ⟨a0.trans (div_le_div_of_nonneg_right (by nlinarith) (by positivity)), ?_⟩
    exact a1.trans (by nlinarith)

/-! ### Step 2: the radial solution -/

/-- The real inner product of the plane in coordinates (copy of a private lemma of
`Infra/ModeOne/EstimateBounds.lean`). -/
private theorem inner_eq (x y : ℝ²) : inner ℝ x y = x 0 * y 0 + x 1 * y 1 := by
  simp [PiLp.inner_apply, Fin.sum_univ_two]
  ring

/-- `r |log r| ≤ 1` on `(0, 1]`. -/
private theorem mul_abs_log_le_one {r : ℝ} (hr : 0 < r) (hr1 : r ≤ 1) : r * |log r| ≤ 1 := by
  have := Real.abs_log_mul_self_lt r hr hr1
  rw [abs_mul, abs_of_pos hr] at this
  linarith

/-- The radial solution of type 1: T6, T7 and T8. -/
private theorem modeOne_ode_one (hw : IsVortexProfile w) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (f : ℝ → ℝ²) (A : ℝ), ContinuousOn f (Ioi 0) →
      (∀ r ∈ Ioc (0 : ℝ) 2, ‖f r‖ ≤ A / r) →
      (∀ r, 2 ≤ r → |f r 0| ≤ A / r ^ 2 ∧ |f r 1| ≤ A) →
      ∃ u u' : ℝ → ℝ², IsModeSolution w 1 1 (Ioi 0) f u u' ∧
        (∀ r ∈ Ioc (0 : ℝ) (1 / 2), ‖u r‖ ≤ C * A) ∧
        (∀ r, 1 / 2 ≤ r → |u r 0| ≤ C * A * r ∧ |u r 1| ≤ C * A) ∧
        ((∫ s in Ioi 0, w s ^ 2 * s * (f s 0 * s⁻¹ - f s 1 * (deriv w s / w s))) = 0 →
          ∀ r, 0 < r → ‖u r‖ ≤ C * A) := by
  obtain ⟨z, z', hz, hs⟩ := hw.exists_modeOne_symplecticBasis
  obtain ⟨C, hC, hest⟩ := hz.exists_modeOne_estimates hw
  refine ⟨C, hC, fun f A hfc hf₀ hf₁ ↦ ?_⟩
  have hA : 0 ≤ A := by
    have := hf₀ 1 ⟨one_pos, by norm_num⟩
    rw [div_one] at this
    exact (norm_nonneg _).trans this
  have hCA : 0 ≤ C * A := mul_nonneg hC hA
  have hf₀' : ∀ r ∈ Ioc (0 : ℝ) 2, ‖f r‖ ≤ 2 * A / r := fun r hr ↦
    (hf₀ r hr).trans (div_le_div_of_nonneg_right (by linarith) hr.1.le)
  have hf₁' : ∀ r, 2 ≤ r → ‖f r‖ ≤ 2 * A := by
    intro r hr
    obtain ⟨a, b⟩ := hf₁ r hr
    have : A / r ^ 2 ≤ A := div_le_self hA (by nlinarith)
    exact (ModeOneEstimates.norm_le_abs_add_abs _).trans (by linarith)
  obtain ⟨e₀, e₁, e₂⟩ := hest f A hfc hf₀ hf₁
  have hsmall : ∀ r ∈ Ioc (0 : ℝ) (1 / 2),
      ‖variationOfParameters z (modeOneCoeff w z f) r‖ ≤ C * A := by
    intro r hr
    have hl := mul_abs_log_le_one hr.1 (by linarith [hr.2])
    have hl0 : 0 ≤ r * |log r| := mul_nonneg hr.1.le (abs_nonneg _)
    refine (e₀ r hr).trans ?_
    nlinarith
  refine ⟨_, _, hw.mode_one_representation hz hs hfc hf₀' hf₁', hsmall, e₁, ?_⟩
  intro horth r hr
  have horth' : (∫ s in Ioi 0, w s ^ 2 * s * inner ℝ (f s) (z 0 s)) = 0 := by
    refine (setIntegral_congr_fun measurableSet_Ioi fun s _ ↦ ?_).trans horth
    rw [hz.2.1, inner_eq, translationSol_apply_zero, translationSol_apply_one]
    ring
  rcases le_or_gt r (1 / 2) with h | h
  · exact hsmall r ⟨hr, h⟩
  · exact e₂ horth' r h.le

/-- **Step 2** (T9 design, steps 2–3; T10 for type 2): for a forcing with G4's bounds there is a
solution `u` of the mode-one system of type `l` on `(0, ∞)` with `|u| ≤ C A` on `(0, 1/2]`,
`|u₁| ≤ C A r`, `|u₂| ≤ C A` on `[1/2, ∞)`, and `|u| ≤ C A` on `(0, ∞)` under the orthogonality
condition `∫₀^∞ w² s (f₁/s − σ f₂ w'/w) ds = 0` (`σ` the sign of `l`). -/
private theorem modeOne_ode (hw : IsVortexProfile w) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (l : ModeType) (f : ℝ → ℝ²) (A : ℝ), ContinuousOn f (Ioi 0) →
      (∀ r ∈ Ioc (0 : ℝ) 2, ‖f r‖ ≤ A / r) →
      (∀ r, 2 ≤ r → |f r 0| ≤ A / r ^ 2 ∧ |f r 1| ≤ A) →
      ∃ u u' : ℝ → ℝ², IsModeSolution w 1 l.sign (Ioi 0) f u u' ∧
        (∀ r ∈ Ioc (0 : ℝ) (1 / 2), ‖u r‖ ≤ C * A) ∧
        (∀ r, 1 / 2 ≤ r → |u r 0| ≤ C * A * r ∧ |u r 1| ≤ C * A) ∧
        ((∫ s in Ioi 0, w s ^ 2 * s *
            (f s 0 * s⁻¹ - l.sign * f s 1 * (deriv w s / w s))) = 0 →
          ∀ r, 0 < r → ‖u r‖ ≤ C * A) := by
  obtain ⟨C, hC, H⟩ := modeOne_ode_one hw
  refine ⟨C, hC, fun l f A hfc hf₀ hf₁ ↦ ?_⟩
  cases l
  · obtain ⟨u, u', hu, b₀, b₁, b₂⟩ := H f A hfc hf₀ hf₁
    refine ⟨u, u', hu, b₀, b₁, fun horth ↦ b₂ ?_⟩
    simpa only [ModeType.sign, one_mul] using horth
  · set g : ℝ → ℝ² := fun r ↦ signFlip (f r) with hg
    have hgc : ContinuousOn g (Ioi 0) := signFlip.continuous.comp_continuousOn hfc
    have hg₀ : ∀ r ∈ Ioc (0 : ℝ) 2, ‖g r‖ ≤ A / r := fun r hr ↦ by
      rw [hg, norm_signFlip]; exact hf₀ r hr
    have hg₁ : ∀ r, 2 ≤ r → |g r 0| ≤ A / r ^ 2 ∧ |g r 1| ≤ A := fun r hr ↦ by
      rw [hg, abs_signFlip_apply, abs_signFlip_apply]; exact hf₁ r hr
    obtain ⟨u, u', hu, b₀, b₁, b₂⟩ := H g A hgc hg₀ hg₁
    refine ⟨fun r ↦ signFlip (u r), fun r ↦ signFlip (u' r), ?_, fun r hr ↦ ?_,
      fun r hr ↦ ?_, fun horth r hr ↦ ?_⟩
    · rw [isModeSolution_two_iff]
      simp only [signFlip_signFlip, ModeType.sign]
      exact hu
    · rw [norm_signFlip]; exact b₀ r hr
    · rw [abs_signFlip_apply, abs_signFlip_apply]; exact b₁ r hr
    · rw [norm_signFlip]
      refine b₂ ((setIntegral_congr_fun measurableSet_Ioi fun s _ ↦ ?_).trans horth) r hr
      simp only [hg, signFlip_apply, ModeType.sign]
      simp

/-! ### Step 3: the lift and the origin -/

/-- **Step 3** (T9 design, steps 4–5): if `h/(iW)` is the mode-one profile of type `l` with
coefficients `f`, and `u` solves the mode-one system of type `l` with forcing `f` on `(0, ∞)` and
is bounded on `(0, 1/2]`, then `Lφ = h` on `ℝ²` for some `φ ∈ C²(ℝ²)` with
`φ/(iW) = modeLift 1 l u` off the origin (F4, E5). -/
private theorem modeOne_lift (hw : IsVortexProfile w) {l : ModeType} {h : ℝ² → ℂ}
    (hh : LocallyHolder h) {f u u' : ℝ → ℝ²} (hfc : ContinuousOn f (Ioi 0))
    (hf : ∀ r ∈ Ioi (0 : ℝ), ∀ θ, psi w h (EuclideanSpace.polar r θ) = modeProfile 1 l (f r) θ)
    (hu : IsModeSolution w 1 l.sign (Ioi 0) f u u') {M : ℝ}
    (hM : ∀ r ∈ Ioc (0 : ℝ) (1 / 2), ‖u r‖ ≤ M) :
    ∃ φ : ℝ² → ℂ, ContDiff ℝ 2 φ ∧ (∀ x, linearizedOp w φ x = h x) ∧
      ∀ x : ℝ², x ≠ 0 → psi w φ x = modeLift 1 l u x := by
  set φ₀ : ℝ² → ℂ := fun y ↦ Complex.I * vortex w y * modeLift 1 l u y with hφ₀
  have hF4 : ∀ x : ℝ², x ≠ 0 → ContDiffAt ℝ 2 φ₀ x ∧ linearizedOp w φ₀ x = h x := by
    intro x hx
    obtain ⟨hC2, heq⟩ := linearizedOp_iW_modeLift hw 1 l isOpen_Ioi subset_rfl hfc hu
      (x := x) (norm_pos_iff.mpr hx)
    refine ⟨hC2, heq.trans ?_⟩
    rw [modeLift_eq_of_polar hf hx (norm_pos_iff.mpr hx), psi,
      mul_div_cancel₀ _ (mul_ne_zero Complex.I_ne_zero (hw.vortex_ne_zero hx))]
  have hbdd : ∃ a > (0 : ℝ), ∃ M : ℝ, ∀ x ∈ Metric.ball (0 : ℝ²) a \ {0}, ‖φ₀ x‖ ≤ M := by
    refine ⟨1 / 2, by norm_num, M, fun x hx ↦ ?_⟩
    have hx0 : x ≠ 0 := hx.2
    have hxp : 0 < ‖x‖ := norm_pos_iff.mpr hx0
    have hx1 : ‖x‖ < 1 / 2 := by simpa using hx.1
    have hW : ‖vortex w x‖ ≤ 1 := by
      rw [hw.norm_vortex_eq hx0]
      exact (hw.lt_one hxp).le
    have hl : ‖modeLift 1 l u x‖ ≤ M :=
      (norm_modeLift_le 1 l u x).trans (hM ‖x‖ ⟨hxp, hx1.le⟩)
    rw [hφ₀]
    simp only [norm_mul, Complex.norm_I, one_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) hW).trans hl
  obtain ⟨c, hφC2, hφeq⟩ := linearizedOp_removable_origin_of_locallyHolder hw
    (fun x hx ↦ (hF4 x hx).1) hbdd hh (fun x hx ↦ (hF4 x hx).2)
  refine ⟨Function.update φ₀ 0 c, hφC2, hφeq, fun x hx ↦ ?_⟩
  have he : psi w (Function.update φ₀ 0 c) x = psi w φ₀ x := by
    simp only [psi, Function.update_of_ne hx]
  rw [he, hφ₀, psi_iW_mul hw _ hx]

/-! ### The core statement -/

/-- **Mode one, both types** (core of T9–T11): there is `C`, depending only on `w`, such that for
every locally Hölder `h` with `‖h‖_** < ∞` and `h/(iW)` a single mode `1` of type `l`, `Lφ = h`
has a solution `φ ∈ C²(ℝ²)` with `|ψ| ≤ C‖h‖_**` on `0 < |x| ≤ 2`, `|ψ₁| ≤ C‖h‖_** |x|` and
`|ψ₂| ≤ C‖h‖_**` on `|x| ≥ 2` (Remark 3.9), and `|ψ| ≤ C‖h‖_**` off the origin under the
orthogonality condition in the form of F7 ((3.18), (3.19)). -/
theorem IsVortexProfile.exists_modeOne_solution (hw : IsVortexProfile w) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (l : ModeType) (h : ℝ² → ℂ), LocallyHolder h →
      normStarStar w h ≠ ⊤ → IsSingleMode (psi w h) 1 l (Ioi 0) →
      ∃ φ : ℝ² → ℂ, ContDiff ℝ 2 φ ∧ (∀ x, linearizedOp w φ x = h x) ∧
        (∀ x : ℝ², x ≠ 0 → ‖x‖ ≤ 2 → ‖psi w φ x‖ ≤ C * (normStarStar w h).toReal) ∧
        (∀ x : ℝ², 2 ≤ ‖x‖ →
          |(psi w φ x).re| ≤ C * (normStarStar w h).toReal * ‖x‖ ∧
          |(psi w φ x).im| ≤ C * (normStarStar w h).toReal) ∧
        ((∫ r in Ioi 0, w r ^ 2 * r * (modeCoeff (psi w h) 1 l r 0 * r⁻¹ -
            l.sign * modeCoeff (psi w h) 1 l r 1 * (deriv w r / w r))) = 0 →
          ∀ x : ℝ², x ≠ 0 → ‖psi w φ x‖ ≤ C * (normStarStar w h).toReal) := by
  obtain ⟨C₁, hC₁, hF⟩ := modeOne_forcing hw
  obtain ⟨C₂, hC₂, hO⟩ := modeOne_ode hw
  refine ⟨3 * C₂ * C₁, by positivity, fun l h hh hne hsm ↦ ?_⟩
  have hH0 : 0 ≤ (normStarStar w h).toReal := ENNReal.toReal_nonneg
  set H := (normStarStar w h).toReal with hH
  obtain ⟨f, hfc, hf, hf₀, hf₁⟩ := hF l h hh.continuous hne hsm
  obtain ⟨u, u', hu, b₀, b₁, b₂⟩ := hO l f (C₁ * H) hfc hf₀ hf₁
  obtain ⟨φ, hφ, hL, hψ⟩ := modeOne_lift hw hh hfc hf hu b₀
  have hA : 0 ≤ C₂ * (C₁ * H) := by positivity
  have e3 : 3 * C₂ * C₁ * H = 3 * (C₂ * (C₁ * H)) := by ring
  refine ⟨φ, hφ, hL, fun x hx hx2 ↦ ?_, fun x hx ↦ ?_, fun horth x hx ↦ ?_⟩
  · rw [hψ x hx, e3]
    refine (norm_modeLift_le 1 l u x).trans ?_
    have hxp : 0 < ‖x‖ := norm_pos_iff.mpr hx
    rcases le_or_gt ‖x‖ (1 / 2) with h1 | h1
    · have := b₀ ‖x‖ ⟨hxp, h1⟩
      linarith
    · obtain ⟨c0, c1⟩ := b₁ ‖x‖ h1.le
      refine (ModeOneEstimates.norm_le_abs_add_abs _).trans ?_
      nlinarith [mul_nonneg hA (sub_nonneg.mpr hx2)]
  · have hx0 : x ≠ 0 := norm_pos_iff.mp (by linarith)
    rw [hψ x hx0, e3]
    obtain ⟨c0, c1⟩ := b₁ ‖x‖ (by linarith)
    have hAx : 0 ≤ C₂ * (C₁ * H) * ‖x‖ := mul_nonneg hA (norm_nonneg _)
    exact ⟨(abs_re_modeLift_le 1 l u x).trans (by nlinarith),
      (abs_im_modeLift_le 1 l u x).trans (by nlinarith)⟩
  · rw [hψ x hx, e3]
    have horth' : (∫ s in Ioi 0, w s ^ 2 * s *
        (f s 0 * s⁻¹ - l.sign * f s 1 * (deriv w s / w s))) = 0 := by
      refine (setIntegral_congr_fun measurableSet_Ioi fun r hr ↦ ?_).trans horth
      have hm := (modeCoeff_modeProfile le_rfl (hf r hr)).1 1 le_rfl l
      rw [if_pos ⟨rfl, rfl⟩] at hm
      rw [hm]
    refine (norm_modeLift_le 1 l u x).trans ((b₂ horth' ‖x‖ (norm_pos_iff.mpr hx)).trans ?_)
    linarith

/-! ### Proposition 3.1 -/

/-- `ofReal (C a) = C₊ · a` for finite `a`. -/
theorem ofReal_mul_toReal {C : ℝ} (hC : 0 ≤ C) {a : ℝ≥0∞} (ha : a ≠ ⊤) :
    ENNReal.ofReal (C * a.toReal) = (C.toNNReal : ℝ≥0∞) * a := by
  rw [ENNReal.ofReal_mul hC, ENNReal.ofReal_toReal ha]
  rfl

/-- `‖φ‖_* ≤ C' ‖h‖_**` from the core's bound `|ψ| ≤ C‖h‖_**` off the origin. -/
theorem normStar_le_of_norm_psi_le {φ : ℝ² → ℂ} {C : ℝ} (hC : 0 ≤ C) {a : ℝ≥0∞} (ha : a ≠ ⊤)
    (hb : ∀ x : ℝ², x ≠ 0 → ‖psi w φ x‖ ≤ C * a.toReal) :
    normStar w φ ≤ ((C * (2 + (Real.log 2 ^ 2)⁻¹)).toNNReal : ℝ≥0∞) * a := by
  have ha0 : 0 ≤ a.toReal := ENNReal.toReal_nonneg
  have hCa : 0 ≤ C * a.toReal := mul_nonneg hC ha0
  have hl2 : 0 < Real.log 2 ^ 2 := pow_pos (Real.log_pos one_lt_two) 2
  have hA : ∀ x : ℝ², 0 < ‖x‖ → ‖x‖ ≤ 2 → ‖psi w φ x‖ ≤ C * a.toReal :=
    fun x hx _ ↦ hb x (norm_pos_iff.mp hx)
  have hB : ∀ x : ℝ², 2 ≤ ‖x‖ →
      |(psi w φ x).re| ≤ C * a.toReal / Real.log 2 ^ 2 * Real.log ‖x‖ ^ 2 := by
    intro x hx
    have hx0 : x ≠ 0 := norm_pos_iff.mp (by linarith)
    have hl : Real.log 2 ≤ Real.log ‖x‖ := Real.log_le_log (by norm_num) hx
    have hl' : Real.log 2 ^ 2 ≤ Real.log ‖x‖ ^ 2 :=
      pow_le_pow_left₀ (Real.log_pos one_lt_two).le hl 2
    have h1 : C * a.toReal ≤ C * a.toReal / Real.log 2 ^ 2 * Real.log ‖x‖ ^ 2 := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hl2]
      exact mul_le_mul_of_nonneg_left hl' hCa
    exact (Complex.abs_re_le_norm _).trans ((hb x hx0).trans h1)
  have hD : ∀ x : ℝ², 2 ≤ ‖x‖ → |(psi w φ x).im| ≤ C * a.toReal := fun x hx ↦
    (Complex.abs_im_le_norm _).trans (hb x (norm_pos_iff.mp (by linarith)))
  refine (normStar_le_of_bounds hA hB hD).trans (le_of_eq ?_)
  rw [← ENNReal.ofReal_add hCa (by positivity), ← ENNReal.ofReal_add (by positivity) hCa,
    ← ofReal_mul_toReal (by positivity) ha]
  congr 1
  field_simp
  ring

/-- **Paper Proposition 3.1** (blueprint T9): there is `C`, depending only on `w`, such that for
every locally Hölder `h` with `‖h‖_** < ∞`, `h/(iW)` a single mode `1` of type `1`, and
`⟨h, ∂W/∂x₂⟩ = 0`, the equation `Lφ = h` has a solution `φ ∈ C²(ℝ²)` with
`‖φ‖_* ≤ C ‖h‖_**`. -/
theorem mode_one_type_one_solvability {w : ℝ → ℝ} (hw : IsVortexProfile w) :
    ∃ C : ℝ≥0, ∀ h : ℝ² → ℂ, LocallyHolder h → normStarStar w h < ⊤ →
      IsSingleMode (psi w h) 1 .one (Ioi 0) →
      ∫ x, ⟪h x, fderiv ℝ (vortex w) x (EuclideanSpace.single 1 1)⟫_ℝ = 0 →
      ∃ φ : ℝ² → ℂ, ContDiff ℝ 2 φ ∧ (∀ x, linearizedOp w φ x = h x) ∧
        normStar w φ ≤ C * normStarStar w h := by
  obtain ⟨C, hC, hcore⟩ := hw.exists_modeOne_solution
  refine ⟨(C * (2 + (Real.log 2 ^ 2)⁻¹)).toNNReal, fun h hh hfin hsm horth ↦ ?_⟩
  have hne : normStarStar w h ≠ ⊤ := hfin.ne
  obtain ⟨φ, hφ, hL, -, -, hb⟩ := hcore .one h hh hne hsm
  refine ⟨φ, hφ, hL, normStar_le_of_norm_psi_le hC hne (hb ?_)⟩
  rw [hw.integral_inner_fderiv_vortex_one_eq hh.continuous hne] at horth
  have hI := (mul_eq_zero.mp horth).resolve_left pi_ne_zero
  simpa only [ModeType.sign, one_mul] using hI

end GLSolvability
