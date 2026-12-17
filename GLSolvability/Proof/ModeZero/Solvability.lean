/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GLSolvability.Proof.ModeZero.Green
public import GLSolvability.Proof.ModeZero.Real
public import GLSolvability.Proof.Fourier.Lift
public import GLSolvability.Proof.Elliptic.RemovableOrigin
public import GLSolvability.Proof.Setup.Norms
public import GLSolvability.Proof.Setup.Holder
public import GLSolvability.Preliminaries.Analysis.InnerProductSpace.PolarRepresentation

/-!
# Solvability in mode zero

Node Z7 of `BLUEPRINT.md` (Proposition 2.1 of the paper). For locally Hölder `h` with
`‖h‖_** < ∞` whose quotient `h/(iW)` is radial (a single mode `0`), the equation `Lφ = h` has a
solution `φ ∈ C²(ℝ²)` with `‖φ‖_* ≤ C ‖h‖_**`: the real part of `ψ = φ/(iW)` solves (2.4) (Z1),
the imaginary part (2.5) (Z6), the lift solves `Lφ = h` off the origin (F4), and the origin is
removable (E5).

## Main results

* `GLSolvability.mode_zero_solvability`
-/

@[expose] public section

open Set Real
open scoped NNReal ENNReal

namespace GLSolvability

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

private theorem modeZeroProfile_pair (a b : ℝ) :
    modeZeroProfile !₂[a, b] = (a : ℂ) + (b : ℂ) * Complex.I := by
  simp [modeZeroProfile]

private theorem norm_ofReal_add_mul_I_le (a b : ℝ) :
    ‖(a : ℂ) + (b : ℂ) * Complex.I‖ ≤ |a| + |b| :=
  (norm_add_le _ _).trans (by simp)

/-- On `(0, 2]`, `|ψ₁| ≤ 2 C A` from the bounds of Z1. -/
private theorem abs_le_of_Z1_small {C A ψ r : ℝ} (hCA : 0 ≤ C * A) (hr : 0 < r) (hr2 : r ≤ 2)
    (h1 : r ≤ 1 → |ψ| ≤ C * A * r) (h2 : 1 ≤ r → |ψ| ≤ C * A * (1 + Real.log r ^ 2)) :
    |ψ| ≤ 2 * C * A := by
  rcases le_total r 1 with hr1 | hr1
  · have := h1 hr1
    nlinarith
  · have hl0 : 0 ≤ Real.log r := Real.log_nonneg hr1
    have hl1 : Real.log r ≤ 1 := (Real.log_le_sub_one_of_pos hr).trans (by linarith)
    have := h2 hr1
    have : Real.log r ^ 2 ≤ 1 := by nlinarith
    nlinarith

/-- On `[2, ∞)`, `C A (1 + log² r) ≤ 5 C A log² r`. -/
private theorem le_five_mul_log_sq {C A ψ r : ℝ} (hCA : 0 ≤ C * A) (hr : 2 ≤ r)
    (h2 : |ψ| ≤ C * A * (1 + Real.log r ^ 2)) : |ψ| ≤ 5 * C * A * Real.log r ^ 2 := by
  have hl : Real.log 2 ≤ Real.log r := Real.log_le_log (by norm_num) hr
  have h2' := Real.log_two_gt_d9
  have : 1 / 2 < Real.log r := by linarith
  have : 1 ≤ 4 * Real.log r ^ 2 := by nlinarith
  nlinarith

/-- **Paper Proposition 2.1** (blueprint Z7): there is `C`, depending only on `w`, such that for
every locally Hölder `h` with `‖h‖_** < ∞` and `h/(iW)` a single mode `0` (on every circle,
`h/(iW) = v₁(r) + i v₂(r)`), the equation `Lφ = h` has a solution `φ ∈ C²(ℝ²)` with
`‖φ‖_* ≤ C ‖h‖_**`. -/
theorem mode_zero_solvability {w : ℝ → ℝ} (hw : IsVortexProfile w) :
    ∃ C : ℝ≥0, ∀ h : ℝ² → ℂ, LocallyHolder h → normStarStar w h < ⊤ →
      (∃ v : ℝ → ℝ², ∀ r ∈ Ioi (0 : ℝ), ∀ θ : ℝ,
        psi w h (EuclideanSpace.polar r θ) = modeZeroProfile (v r)) →
      ∃ φ : ℝ² → ℂ, ContDiff ℝ 2 φ ∧ (∀ x, linearizedOp w φ x = h x) ∧
        normStar w φ ≤ C * normStarStar w h := by
  obtain ⟨C₀, hC₀, hpsi⟩ := hw.exists_norm_psi_le_of_normStarStar
  obtain ⟨C₁, hC₁, hZ1⟩ := hw.exists_modeZeroRealSol_bound
  obtain ⟨C₂, hC₂, hZ6⟩ := hw.exists_modeZero_imag_solution
  obtain ⟨K, hK⟩ : ∃ K : ℝ, K = (7 * C₁ + 2 * C₂) * (C₀ + 1) := ⟨_, rfl⟩
  have hK0 : 0 ≤ K := by rw [hK]; positivity
  refine ⟨K.toNNReal, fun h hh hfin ⟨v, hv⟩ ↦ ?_⟩
  have hne : normStarStar w h ≠ ⊤ := hfin.ne
  obtain ⟨H, hH⟩ : ∃ H : ℝ, H = (normStarStar w h).toReal := ⟨_, rfl⟩
  have hH0 : 0 ≤ H := hH ▸ ENNReal.toReal_nonneg
  obtain ⟨A, hA⟩ : ∃ A : ℝ, A = (C₀ + 1) * H := ⟨_, rfl⟩
  have hA0 : 0 ≤ A := by rw [hA]; positivity
  have hHA : H ≤ A := by rw [hA]; nlinarith
  have hC₀A : C₀ * H ≤ A := by rw [hA]; nlinarith
  have hcont := hh.continuous
  -- Step 1: the radial coefficients `g r = (h/(iW))(r, 0)`.
  obtain ⟨g, hg⟩ : ∃ g : ℝ → ℂ, g = fun r ↦ psi w h (EuclideanSpace.polar r 0) := ⟨_, rfl⟩
  have hpolar_ne : ∀ r : ℝ, 0 < r → EuclideanSpace.polar r 0 ≠ 0 := fun r hr h0 ↦ by
    have := EuclideanSpace.norm_polar_of_pos hr 0
    rw [h0, norm_zero] at this
    exact hr.ne this
  have hgc : ContinuousOn g (Ioi 0) := by
    intro r hr
    have hp : Continuous fun r : ℝ ↦ EuclideanSpace.polar r 0 := by
      unfold EuclideanSpace.polar
      fun_prop
    have hW : Continuous (vortex w) := hw.contDiff_vortex.continuous
    rw [hg]
    refine ContinuousAt.continuousWithinAt ?_
    exact (hcont.comp hp).continuousAt.div (continuous_const.mul (hW.comp hp)).continuousAt
      (mul_ne_zero Complex.I_ne_zero (hw.vortex_ne_zero (hpolar_ne r hr)))
  have hpsix : ∀ x : ℝ², x ≠ 0 → psi w h x = g ‖x‖ := by
    intro x hx
    obtain ⟨θ, hθ⟩ := EuclideanSpace.exists_polar x
    have hr : (0 : ℝ) < ‖x‖ := norm_pos_iff.mpr hx
    rw [hg]
    show psi w h x = psi w h (EuclideanSpace.polar ‖x‖ 0)
    rw [hv ‖x‖ hr 0]
    conv_lhs => rw [← hθ]
    exact hv ‖x‖ hr θ
  have hgsmall : ∀ r ∈ Ioc (0 : ℝ) 2, ‖g r‖ ≤ A / r := by
    intro r hr
    have hn := EuclideanSpace.norm_polar_of_pos hr.1 0
    have hb := hpsi h hne (EuclideanSpace.polar r 0)
      (by rw [hn]; exact hr.1) (by rw [hn]; exact hr.2)
    rw [hn, ← hH] at hb
    rw [hg]
    exact hb.trans (div_le_div_of_nonneg_right hC₀A hr.1.le)
  set f₁ : ℝ → ℝ := fun r ↦ (g r).re with hf₁
  set f₂ : ℝ → ℝ := fun r ↦ (g r).im with hf₂
  have hf₁c : ContinuousOn f₁ (Ioi 0) := Complex.continuous_re.comp_continuousOn hgc
  have hf₂c : ContinuousOn f₂ (Ioi 0) := Complex.continuous_im.comp_continuousOn hgc
  have hf₁s : ∀ r ∈ Ioc (0 : ℝ) 2, |f₁ r| ≤ A / r := fun r hr ↦
    (Complex.abs_re_le_norm _).trans (hgsmall r hr)
  have hf₂s : ∀ r ∈ Ioc (0 : ℝ) 2, |f₂ r| ≤ A / r := fun r hr ↦
    (Complex.abs_im_le_norm _).trans (hgsmall r hr)
  have hf₁l : ∀ r, 2 ≤ r → |f₁ r| ≤ A / r ^ 2 := by
    intro r hr
    have hr0 : 0 < r := by linarith
    have hb := abs_re_psi_le_of_normStarStar hne (x := EuclideanSpace.polar r 0)
      (by rw [EuclideanSpace.norm_polar_of_pos hr0 0]; exact hr)
    rw [EuclideanSpace.norm_polar_of_pos hr0 0, ← hH] at hb
    simp only [hf₁, hg]
    exact hb.trans (div_le_div_of_nonneg_right hHA (by positivity))
  have hf₂l : ∀ r, 2 ≤ r → |f₂ r| ≤ A := by
    intro r hr
    have hr0 : 0 < r := by linarith
    have hb := abs_im_psi_le_of_normStarStar hne (x := EuclideanSpace.polar r 0)
      (by rw [EuclideanSpace.norm_polar_of_pos hr0 0]; exact hr)
    rw [← hH] at hb
    simp only [hf₂, hg]
    exact hb.trans hHA
  -- Step 2: the radial solutions (Z1 and Z6).
  obtain ⟨hb₁s, hb₁l⟩ := hZ1 f₁ A hf₁c hf₁s hf₁l
  obtain ⟨ψ, ψ', hψd, hψb⟩ := hZ6 f₂ A hf₂c hf₂s hf₂l
  set F : ℝ → ℝ² := fun r ↦ !₂[f₁ r, f₂ r] with hF
  set u : ℝ → ℝ² := fun r ↦ !₂[modeZeroRealSol w f₁ r, ψ r] with hu
  set u' : ℝ → ℝ² := fun r ↦ !₂[(w r ^ 2 * r)⁻¹ * modeZeroFlux w f₁ r, ψ' r] with hu'
  have hFc : ContinuousOn F (Ioi 0) := by
    have hpair : ContinuousOn (fun r ↦ ![f₁ r, f₂ r]) (Ioi 0) := by
      refine continuousOn_pi.mpr fun i ↦ ?_
      fin_cases i
      · exact hf₁c
      · exact hf₂c
    exact (EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.comp_continuousOn hpair
  have hsys : ∀ r ∈ Ioi (0 : ℝ), HasDerivAt u (u' r) r ∧
      HasDerivAt u' (F r - (r⁻¹ + 2 * (deriv w r / w r)) • u' r +
        (r ^ 2)⁻¹ • modeCoupling 0 1 (w r ^ 2 * r ^ 2) (u r)) r := by
    intro r hr
    obtain ⟨d₁, d₁'⟩ := hw.hasDerivAt_modeZeroRealSol hf₁c
      (fun s hs ↦ hf₁s s ⟨hs.1, hs.2.trans one_le_two⟩) hr
    obtain ⟨d₂, d₂'⟩ := hψd r hr
    refine ⟨hasDerivAt_euclidean_pair d₁ d₂, (hasDerivAt_euclidean_pair d₁' d₂').congr_deriv ?_⟩
    have hr0 : r ≠ 0 := (mem_Ioi.mp hr).ne'
    ext i
    fin_cases i
    · simp [hF, hu, hu', modeCoupling_apply]
    · simp [hF, hu, hu', modeCoupling_apply]
      field_simp
      ring
  -- Step 3: off the origin (F4).
  set φ₀ : ℝ² → ℂ := fun y ↦ Complex.I * vortex w y * modeZeroLift u y with hφ₀
  have hF4 : ∀ x : ℝ², x ≠ 0 → ContDiffAt ℝ 2 φ₀ x ∧ linearizedOp w φ₀ x = h x := by
    intro x hx
    obtain ⟨hC2, heq⟩ := linearizedOp_iW_modeZeroLift hw isOpen_Ioi subset_rfl hFc hsys
      (x := x) (norm_pos_iff.mpr hx)
    refine ⟨hC2, heq.trans ?_⟩
    have hlift : modeZeroLift F x = psi w h x := by
      rw [hpsix x hx, modeZeroLift, hF, modeZeroProfile_pair]
      exact Complex.re_add_im _
    rw [hlift, psi, mul_div_cancel₀ _
      (mul_ne_zero Complex.I_ne_zero (hw.vortex_ne_zero hx))]
  -- Step 4: the origin (E5).
  have hbdd : ∃ a > (0 : ℝ), ∃ M : ℝ, ∀ x ∈ Metric.ball (0 : ℝ²) a \ {0}, ‖φ₀ x‖ ≤ M := by
    refine ⟨1, one_pos, C₁ * A + C₂ * A, fun x hx ↦ ?_⟩
    have hx0 : x ≠ 0 := hx.2
    have hxp : 0 < ‖x‖ := norm_pos_iff.mpr hx0
    have hx1 : ‖x‖ < 1 := by simpa using hx.1
    have hW : ‖vortex w x‖ ≤ 1 := by
      rw [hw.norm_vortex_eq hx0]
      exact (hw.lt_one hxp).le
    have h₁ : |modeZeroRealSol w f₁ ‖x‖| ≤ C₁ * A := by
      have := hb₁s ‖x‖ ⟨hxp, hx1.le⟩
      have : 0 ≤ C₁ * A := by positivity
      nlinarith
    have h₂ : |ψ ‖x‖| ≤ C₂ * A := (hψb ‖x‖ hxp).1
    have hl : ‖modeZeroLift u x‖ ≤ C₁ * A + C₂ * A := by
      rw [modeZeroLift, hu, modeZeroProfile_pair]
      exact (norm_ofReal_add_mul_I_le _ _).trans (add_le_add h₁ h₂)
    rw [hφ₀]
    simp only [norm_mul, Complex.norm_I, one_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) hW).trans hl
  obtain ⟨c, hφC2, hφeq⟩ := linearizedOp_removable_origin_of_locallyHolder hw
    (fun x hx ↦ (hF4 x hx).1) hbdd hh (fun x hx ↦ (hF4 x hx).2)
  refine ⟨Function.update φ₀ 0 c, hφC2, hφeq, ?_⟩
  -- Step 5: the norm.
  have hψφ : ∀ x : ℝ², x ≠ 0 → psi w (Function.update φ₀ 0 c) x =
      (modeZeroRealSol w f₁ ‖x‖ : ℂ) + (ψ ‖x‖ : ℂ) * Complex.I := by
    intro x hx
    have he : psi w (Function.update φ₀ 0 c) x = psi w φ₀ x := by
      simp only [psi, Function.update_of_ne hx]
    rw [he, hφ₀, psi_iW_mul hw _ hx, modeZeroLift, hu, modeZeroProfile_pair]
  have hC₁A : 0 ≤ C₁ * A := by positivity
  have hA' : ∀ x : ℝ², 0 < ‖x‖ → ‖x‖ ≤ 2 →
      ‖psi w (Function.update φ₀ 0 c) x‖ ≤ (2 * C₁ + C₂) * A := by
    intro x hx hx2
    rw [hψφ x (norm_pos_iff.mp hx)]
    have h₁ := abs_le_of_Z1_small hC₁A hx hx2 (fun h1 ↦ hb₁s ‖x‖ ⟨hx, h1⟩) (hb₁l ‖x‖)
    have h₂ := (hψb ‖x‖ hx).1
    refine (norm_ofReal_add_mul_I_le _ _).trans ?_
    linarith
  have hB' : ∀ x : ℝ², 2 ≤ ‖x‖ →
      |(psi w (Function.update φ₀ 0 c) x).re| ≤ 5 * C₁ * A * Real.log ‖x‖ ^ 2 := by
    intro x hx
    have hx0 : x ≠ 0 := norm_pos_iff.mp (by linarith)
    rw [hψφ x hx0]
    simpa using le_five_mul_log_sq hC₁A hx (hb₁l ‖x‖ (by linarith))
  have hD' : ∀ x : ℝ², 2 ≤ ‖x‖ → |(psi w (Function.update φ₀ 0 c) x).im| ≤ C₂ * A := by
    intro x hx
    have hx0 : x ≠ 0 := norm_pos_iff.mp (by linarith)
    rw [hψφ x hx0]
    simpa using (hψb ‖x‖ (show (0 : ℝ) < ‖x‖ by linarith)).1
  refine (normStar_le_of_bounds (w := w) hA' hB' hD').trans (le_of_eq ?_)
  rw [← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity),
    show (2 * C₁ + C₂) * A + 5 * C₁ * A + C₂ * A = K * H by rw [hK, hA]; ring,
    ENNReal.ofReal_mul hK0, hH, ENNReal.ofReal_toReal hne]
  rfl

end GLSolvability
