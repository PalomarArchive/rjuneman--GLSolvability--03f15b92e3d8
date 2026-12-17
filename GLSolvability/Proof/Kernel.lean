/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GLSolvability.Proof.ModeZero.Kernel
public import GLSolvability.Proof.ModeOne.Nondegeneracy
public import GLSolvability.Proof.HigherModes.Nondegeneracy
public import GLSolvability.Proof.ModeSystem.Conjugacy
public import GLSolvability.Proof.Fourier.ModeODE
public import GLSolvability.Proof.Fourier.Reduction
public import GLSolvability.Proof.Setup.PartialVortex

/-!
# Nondegeneracy of the vortex in `L^∞`

Node X7 of `BLUEPRINT.md`, (A1) of the note: a bounded `φ ∈ C²(ℝ²)` with `L_W[φ] = 0` is
`a iW + b ∂_{x₁}W + c ∂_{x₂}W` for real `a, b, c`. The mode coefficients of `ψ = φ/(iW)` solve the
homogeneous mode systems and are `O(r⁻¹)` at `0` and bounded at `∞`; modes `k ≥ 2` vanish (H3),
mode `1` is a multiple of the translation solution in each type (T4, with K2 for type 2), and
mode `0` is a constant phase (Z8). These are the modes of `(a iW + b ∂_{x₁}W + c ∂_{x₂}W)/(iW)`
(G2), so Fourier uniqueness (F5) and continuity at the origin finish.

## Main results

* `GLSolvability.norm_modeZeroCoeff_le_of_circle`, `GLSolvability.modeCoeff_eq_add_of_slice`,
  `GLSolvability.modeZeroCoeff_eq_add_of_slice`, `GLSolvability.modeCoeff_const`,
  `GLSolvability.modeZeroCoeff_const`: bounds and linearity of the mode coefficients.
* `GLSolvability.IsVortexProfile.mode_one_kernel_two`: T4 for type 2.
* `GLSolvability.IsVortexProfile.exists_eq_of_linearizedOp_eq_zero`: (A1), the kernel inclusion.
-/

@[expose] public section

open Set Filter Topology Real Asymptotics
open EuclideanSpace (polar)

namespace GLSolvability

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

variable {w : ℝ → ℝ}

/-! ### Bounds and linearity of the mode coefficients -/

/-- The mode-`0` coefficients at `r` of a function bounded by `M` on the circle of radius `r` are
bounded by `2M`. -/
theorem norm_modeZeroCoeff_le_of_circle {q : ℝ² → ℂ} {M r : ℝ}
    (hq : ∀ θ, ‖q (polar r θ)‖ ≤ M) : ‖modeZeroCoeff q r‖ ≤ 2 * M := by
  have h (f : ℝ → ℝ) (hf : ∀ θ, |f θ| ≤ M) : |(2 * π)⁻¹ * ∫ θ in -π..π, f θ| ≤ M := by
    have h2 := abs_inv_pi_mul_integral_le hf
    have e : (2 * π)⁻¹ * ∫ θ in -π..π, f θ = 2⁻¹ * (π⁻¹ * ∫ θ in -π..π, f θ) := by
      rw [mul_inv]
      ring
    rw [e, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2⁻¹)]
    linarith
  refine (EuclideanSpace.norm_le_abs_add_abs _).trans ?_
  have h0 := h _ fun θ ↦ (Complex.abs_re_le_norm _).trans (hq θ)
  have h1 := h _ fun θ ↦ (Complex.abs_im_le_norm _).trans (hq θ)
  simp only [modeZeroCoeff, PiLp.toLp_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  linarith

/-- The mode coefficients at `r` are additive on functions continuous on the circle of radius `r`
(they depend only on the values on that circle). -/
theorem modeCoeff_eq_add_of_slice {q q₁ q₂ : ℝ² → ℂ} {r : ℝ}
    (h₁ : Continuous fun θ ↦ q₁ (polar r θ)) (h₂ : Continuous fun θ ↦ q₂ (polar r θ))
    (h : ∀ θ, q (polar r θ) = q₁ (polar r θ) + q₂ (polar r θ)) (k : ℕ) (l : ModeType) :
    modeCoeff q k l r = modeCoeff q₁ k l r + modeCoeff q₂ k l r := by
  have hi (q : ℝ² → ℂ) (hq : Continuous fun θ ↦ q (polar r θ)) (c : ℝ → ℝ) (hc : Continuous c) :
      IntervalIntegrable (fun θ ↦ (q (polar r θ)).re * c θ) MeasureTheory.volume (-π) π ∧
      IntervalIntegrable (fun θ ↦ (q (polar r θ)).im * c θ) MeasureTheory.volume (-π) π :=
    ⟨((Complex.continuous_re.comp hq).mul hc).intervalIntegrable _ _,
      ((Complex.continuous_im.comp hq).mul hc).intervalIntegrable _ _⟩
  have hcos : Continuous fun θ : ℝ ↦ cos (k * θ) := by fun_prop
  have hsin : Continuous fun θ : ℝ ↦ sin (k * θ) := by fun_prop
  cases l <;> ext i <;> fin_cases i <;>
    simp only [modeCoeff, h, Complex.add_re, Complex.add_im, add_mul] <;>
    simp [intervalIntegral.integral_add (hi q₁ h₁ _ hcos).1 (hi q₂ h₂ _ hcos).1,
      intervalIntegral.integral_add (hi q₁ h₁ _ hcos).2 (hi q₂ h₂ _ hcos).2,
      intervalIntegral.integral_add (hi q₁ h₁ _ hsin).1 (hi q₂ h₂ _ hsin).1,
      intervalIntegral.integral_add (hi q₁ h₁ _ hsin).2 (hi q₂ h₂ _ hsin).2, mul_add]

/-- The mode-`0` coefficients at `r` are additive on functions continuous on the circle of
radius `r`. -/
theorem modeZeroCoeff_eq_add_of_slice {q q₁ q₂ : ℝ² → ℂ} {r : ℝ}
    (h₁ : Continuous fun θ ↦ q₁ (polar r θ)) (h₂ : Continuous fun θ ↦ q₂ (polar r θ))
    (h : ∀ θ, q (polar r θ) = q₁ (polar r θ) + q₂ (polar r θ)) :
    modeZeroCoeff q r = modeZeroCoeff q₁ r + modeZeroCoeff q₂ r := by
  have hre (q : ℝ² → ℂ) (hq : Continuous fun θ ↦ q (polar r θ)) :
      IntervalIntegrable (fun θ ↦ (q (polar r θ)).re) MeasureTheory.volume (-π) π :=
    (Complex.continuous_re.comp hq).intervalIntegrable _ _
  have him (q : ℝ² → ℂ) (hq : Continuous fun θ ↦ q (polar r θ)) :
      IntervalIntegrable (fun θ ↦ (q (polar r θ)).im) MeasureTheory.volume (-π) π :=
    (Complex.continuous_im.comp hq).intervalIntegrable _ _
  ext i
  fin_cases i <;>
    simp [modeZeroCoeff, h, intervalIntegral.integral_add (hre q₁ h₁) (hre q₂ h₂),
      intervalIntegral.integral_add (him q₁ h₁) (him q₂ h₂), mul_add]

/-- The modes `k ≥ 1` of a function constant on the circle of radius `r` vanish. -/
theorem modeCoeff_const {q : ℝ² → ℂ} {r : ℝ} {c : ℂ} (hq : ∀ θ, q (polar r θ) = c) {k : ℕ}
    (hk : 1 ≤ k) (l : ModeType) : modeCoeff q k l r = 0 := by
  have hk0 : (k : ℝ) ≠ 0 := by exact_mod_cast (show k ≠ 0 by omega)
  have hc : ∫ θ in -π..π, cos (k * θ) = 0 := by
    rw [intervalIntegral.integral_comp_mul_left (fun t ↦ cos t) hk0, integral_cos]
    simp [mul_neg, sin_neg, Real.sin_nat_mul_pi]
  have hs : ∫ θ in -π..π, sin (k * θ) = 0 := by
    rw [intervalIntegral.integral_comp_mul_left (fun t ↦ sin t) hk0, integral_sin]
    simp [mul_neg, cos_neg]
  cases l <;> ext i <;> fin_cases i <;>
    simp [modeCoeff, hq, intervalIntegral.integral_const_mul, hc, hs]

/-- The mode-`0` coefficients of a function equal to `c` on the circle of radius `r` are
`(Re c, Im c)`. -/
theorem modeZeroCoeff_const {q : ℝ² → ℂ} {r : ℝ} {c : ℂ} (hq : ∀ θ, q (polar r θ) = c) :
    modeZeroCoeff q r = !₂[c.re, c.im] := by
  have hπ : π ≠ 0 := pi_ne_zero
  ext i
  fin_cases i <;> simp [modeZeroCoeff, hq] <;> field_simp <;> ring

private theorem continuous_modeProfile (k : ℕ) (l : ModeType) (v : ℝ²) :
    Continuous (modeProfile k l v) := by
  cases l
  · change Continuous fun θ : ℝ ↦
      ((v 0 * cos (k * θ) : ℝ) : ℂ) + ((v 1 * sin (k * θ) : ℝ) : ℂ) * Complex.I
    fun_prop
  · change Continuous fun θ : ℝ ↦
      ((v 0 * sin (k * θ) : ℝ) : ℂ) + ((v 1 * cos (k * θ) : ℝ) : ℂ) * Complex.I
    fun_prop

/-- Coefficients bounded by `B / min(r, 1)` are `O(r⁻¹)` at `0⁺` and bounded at `∞`. -/
private theorem isBigO_of_le_div_min {f : ℝ → ℝ²} {B : ℝ}
    (hf : ∀ r, 0 < r → ‖f r‖ ≤ B / min r 1) :
    (f =O[𝓝[>] 0] fun r ↦ r⁻¹) ∧ f =O[atTop] fun _ ↦ (1 : ℝ) := by
  constructor
  · refine IsBigO.of_bound B ?_
    filter_upwards [Ioo_mem_nhdsGT one_pos] with r hr
    rw [Real.norm_eq_abs, abs_of_pos (inv_pos.2 hr.1)]
    simpa [min_eq_left hr.2.le, div_eq_mul_inv] using hf r hr.1
  · refine IsBigO.of_bound B ?_
    filter_upwards [eventually_ge_atTop 1] with r hr
    simpa [min_eq_right hr] using hf r (by linarith)

/-! ### The kernel -/

/-- **The bounded kernel in mode `1`, type 2** (blueprint X7; T4 through K2): a homogeneous
type-2 solution of the mode-`1` system on `(0, ∞)` that is `O(r⁻¹)` at `0⁺` and bounded at `∞` is
a multiple of `J z₁₁ = (r⁻¹, w'/w)`. -/
theorem IsVortexProfile.mode_one_kernel_two (hw : IsVortexProfile w) {v v' : ℝ → ℝ²}
    (hv : IsModeSolution w 1 ModeType.two.sign (Ioi 0) 0 v v')
    (h0 : v =O[𝓝[>] 0] fun r ↦ r⁻¹) (hinf : v =O[atTop] fun _ ↦ (1 : ℝ)) :
    ∃ a : ℝ, EqOn v (fun r ↦ a • signFlip (translationSol w r)) (Ioi 0) := by
  have h := isModeSolution_two_iff.1 hv
  have hf : (fun r ↦ signFlip ((0 : ℝ → ℝ²) r)) = 0 := by
    funext r
    simp
  rw [hf] at h
  have hn : ∀ r, ‖signFlip (v r)‖ ≤ ‖v r‖ := fun r ↦ (norm_signFlip _).le
  obtain ⟨a, ha, -⟩ := hw.mode_one_kernel h
    ((IsBigO.of_norm_eventuallyLE (Eventually.of_forall hn)).trans h0.norm_left)
    ((IsBigO.of_norm_eventuallyLE (Eventually.of_forall hn)).trans hinf.norm_left)
  refine ⟨a, fun r hr ↦ ?_⟩
  simpa [signFlip_signFlip] using congrArg signFlip (ha hr)

/-- `Φ/(iW)` for `Φ = a iW − b ∂_{x₁}W + c ∂_{x₂}W`, at `r e^{iθ}` (blueprint X7, step 6). -/
private theorem candidate_div (hw : IsVortexProfile w) (a b c : ℝ) {r : ℝ} (hr : 0 < r) (θ : ℝ) :
    ((a : ℂ) * (Complex.I * vortex w (polar r θ))
      + ((-b : ℝ) : ℂ) * fderiv ℝ (vortex w) (polar r θ) (EuclideanSpace.single 0 1)
      + (c : ℂ) * fderiv ℝ (vortex w) (polar r θ) (EuclideanSpace.single 1 1)) /
        (Complex.I * vortex w (polar r θ)) =
      (a : ℂ) + modeProfile 1 .one (c • translationSol w r) θ
        + modeProfile 1 .two (b • signFlip (translationSol w r)) θ := by
  have hx : polar r θ ≠ 0 := by
    rw [← norm_ne_zero_iff, EuclideanSpace.norm_polar_of_pos hr]
    exact hr.ne'
  have hne : Complex.I * vortex w (polar r θ) ≠ 0 :=
    mul_ne_zero Complex.I_ne_zero (hw.vortex_ne_zero hx)
  rw [hw.fderiv_vortex_single_zero hr, hw.fderiv_vortex_single_one hr, div_eq_iff hne]
  simp only [modeProfile, translationSol, signFlip_apply, PiLp.smul_apply, smul_eq_mul,
    Nat.cast_one, one_mul]
  simp
  ring

/-- **Nondegeneracy** of the vortex ((A1) of the note; blueprint X7): a bounded `φ ∈ C²(ℝ²)`
with `L_W[φ] = 0` on `ℝ²` is `a iW + b ∂_{x₁}W + c ∂_{x₂}W` on `ℝ²` for some real `a, b, c`. -/
theorem IsVortexProfile.exists_eq_of_linearizedOp_eq_zero (hw : IsVortexProfile w)
    {φ : ℝ² → ℂ} (hφ : ContDiff ℝ 2 φ) (hbdd : ∃ M : ℝ, ∀ x, ‖φ x‖ ≤ M)
    (hL : ∀ x, linearizedOp w φ x = 0) :
    ∃ a b c : ℝ, ∀ x, φ x = (a : ℂ) * (Complex.I * vortex w x)
      + (b : ℂ) * fderiv ℝ (vortex w) x (EuclideanSpace.single 0 1)
      + (c : ℂ) * fderiv ℝ (vortex w) x (EuclideanSpace.single 1 1) := by
  obtain ⟨M, hM⟩ := hbdd
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  obtain ⟨cw, Cw, hcw, hwb⟩ := hw.exists_bound_min
  set ψ := psi w φ with hψdef
  have hpolar : ∀ {r : ℝ}, 0 < r → ∀ θ, polar r θ ≠ 0 := fun hr θ ↦ by
    rw [← norm_ne_zero_iff, EuclideanSpace.norm_polar_of_pos hr]
    exact hr.ne'
  have hW := hw.contDiff_vortex
  have hIW : Continuous fun x ↦ Complex.I * vortex w x := continuous_const.mul hW.continuous
  -- a function continuous off the origin, divided by `iW`, is continuous on each circle
  have hsl : ∀ {f : ℝ² → ℂ}, Continuous f → ∀ {r : ℝ}, 0 < r →
      Continuous fun θ ↦ psi w f (polar r θ) := fun hf r hr ↦
    ContinuousOn.continuous_comp_polar hr fun x hx ↦ by
      have hx0 : x ≠ 0 := by
        rw [← norm_ne_zero_iff, mem_sphere_zero_iff_norm.1 hx]
        exact hr.ne'
      exact (hf.continuousAt.div hIW.continuousAt
        (mul_ne_zero Complex.I_ne_zero (hw.vortex_ne_zero hx0))).continuousWithinAt
  -- step 1: bounds on the circles
  have hψb : ∀ r, 0 < r → ∀ θ, ‖ψ (polar r θ)‖ ≤ M / cw / min r 1 := by
    intro r hr θ
    have hx := hpolar hr θ
    rw [hψdef, psi, norm_div, norm_mul, Complex.norm_I, one_mul, hw.norm_vortex_eq hx,
      EuclideanSpace.norm_polar_of_pos hr, div_div]
    exact div_le_div₀ hM0 (hM _) (by positivity) (hwb r hr).1
  have hO : ∀ k l, (modeCoeff ψ k l =O[𝓝[>] 0] fun r ↦ r⁻¹) ∧
      modeCoeff ψ k l =O[atTop] fun _ ↦ (1 : ℝ) := fun k l ↦
    isBigO_of_le_div_min (B := 4 * (M / cw)) fun r hr ↦ by
      rw [mul_div_assoc]
      exact norm_modeCoeff_le_of_circle (hψb r hr) k l
  have hO₀ : (modeZeroCoeff ψ =O[𝓝[>] 0] fun r ↦ r⁻¹) ∧
      modeZeroCoeff ψ =O[atTop] fun _ ↦ (1 : ℝ) :=
    isBigO_of_le_div_min (B := 2 * (M / cw)) fun r hr ↦ by
      rw [mul_div_assoc]
      exact norm_modeZeroCoeff_le_of_circle (hψb r hr)
  -- step 2: the mode equations
  have hψd : ∀ x : ℝ², ‖x‖ ∈ Ioi (0 : ℝ) → ContDiffAt ℝ 2 ψ x := fun x hx ↦
    hw.contDiffAt_psi (norm_pos_iff.1 hx) hφ.contDiffAt
  have hψeq : ∀ x : ℝ², ‖x‖ ∈ Ioi (0 : ℝ) →
      reducedOp (fun r ↦ deriv w r / w r) (fun r ↦ w r ^ 2) ψ x = (0 : ℝ² → ℂ) x := by
    intro x hx
    have h := (linearizedOp_eq_iff (h := 0) hw (norm_pos_iff.1 hx) hφ.contDiffAt).1 (hL x)
    simpa [psi] using h
  have hsol : ∀ (k : ℕ) (l : ModeType), IsModeSolution w k l.sign (Ioi 0) 0 (modeCoeff ψ k l)
      (modeCoeff (radialDeriv ψ) k l) := by
    intro k l r hr
    obtain ⟨h1, h2⟩ := hasDerivAt_modeCoeff_of_reducedOp (β := fun r ↦ deriv w r / w r)
      (γ := fun r ↦ w r ^ 2) (g := 0) isOpen_Ioi subset_rfl hψd hψeq k l hr
    refine ⟨h1, h2.congr_deriv ?_⟩
    have h0 : modeCoeff (0 : ℝ² → ℂ) k l r = 0 := by
      cases l <;> ext i <;> fin_cases i <;> simp [modeCoeff]
    simp only [h0, Pi.zero_apply]
  have hsol₀ : IsModeSolution w 0 1 (Ioi 0) 0 (modeZeroCoeff ψ)
      (modeZeroCoeff (radialDeriv ψ)) := by
    intro r hr
    obtain ⟨h1, h2⟩ := hasDerivAt_modeZeroCoeff_of_reducedOp (β := fun r ↦ deriv w r / w r)
      (γ := fun r ↦ w r ^ 2) (g := 0) isOpen_Ioi subset_rfl hψd hψeq hr
    refine ⟨h1, h2.congr_deriv ?_⟩
    have h0 : modeZeroCoeff (0 : ℝ² → ℂ) r = 0 := by
      ext i
      fin_cases i <;> simp [modeZeroCoeff]
    simp only [h0, Pi.zero_apply]
  -- steps 3–5: the modes of `ψ`
  have hk2 : ∀ k, 2 ≤ k → ∀ l, ∀ r, 0 < r → modeCoeff ψ k l r = 0 := fun k hk l r hr ↦
    (hw.higher_mode_kernel_trivial_of_sq_eq_one hk (ModeType.sign_sq l) (hsol k l) (hO k l).1
      (hO k l).2).1 (mem_Ioi.2 hr)
  obtain ⟨c, hc, -⟩ := hw.mode_one_kernel (hsol 1 .one) (hO 1 .one).1 (hO 1 .one).2
  obtain ⟨b, hb⟩ := hw.mode_one_kernel_two (hsol 1 .two) (hO 1 .two).1 (hO 1 .two).2
  obtain ⟨a, ha⟩ := hw.mode_zero_kernel hsol₀ hO₀.1 hO₀.2
  -- step 6: the candidate
  set D : Fin 2 → ℝ² → ℂ := fun j x ↦ fderiv ℝ (vortex w) x (EuclideanSpace.single j 1)
    with hD
  have hDc : ∀ j, Continuous (D j) := fun j ↦
    (hW.continuous_fderiv (by simp)).clm_apply continuous_const
  set Φ : ℝ² → ℂ := fun x ↦ (a : ℂ) * (Complex.I * vortex w x) + ((-b : ℝ) : ℂ) * D 0 x
    + (c : ℂ) * D 1 x with hΦ
  have hΦc : Continuous Φ :=
    ((continuous_const.mul hIW).add (continuous_const.mul (hDc 0))).add
      (continuous_const.mul (hDc 1))
  set χ : ℝ² → ℂ := fun x ↦ φ x - Φ x with hχdef
  have hχc : Continuous χ := hφ.continuous.sub hΦc
  set u₁ : ℝ → ℝ² := fun r ↦ c • translationSol w r
  set u₂ : ℝ → ℝ² := fun r ↦ b • signFlip (translationSol w r)
  -- step 7: every mode of `χ/(iW)` vanishes
  have hzero : ∀ r, 0 < r → modeZeroCoeff (psi w χ) r = 0 ∧
      ∀ k, 1 ≤ k → ∀ l, modeCoeff (psi w χ) k l r = 0 := by
    intro r hr
    have hs₁ : Continuous fun θ ↦ modeLift 1 .one u₁ (polar r θ) := by
      simpa only [modeLift_polar 1 .one u₁ hr] using continuous_modeProfile 1 .one (u₁ r)
    have hs₂ : Continuous fun θ ↦ modeLift 1 .two u₂ (polar r θ) := by
      simpa only [modeLift_polar 1 .two u₂ hr] using continuous_modeProfile 1 .two (u₂ r)
    set Q₀ : ℝ² → ℂ := fun _ ↦ (a : ℂ) with hQ₀
    set S₀₁ : ℝ² → ℂ := fun x ↦ Q₀ x + modeLift 1 .one u₁ x with hS₀₁
    set S : ℝ² → ℂ := fun x ↦ S₀₁ x + modeLift 1 .two u₂ x with hS
    have hs₀ : Continuous fun θ ↦ Q₀ (polar r θ) := continuous_const
    have hs₀₁ : Continuous fun θ ↦ S₀₁ (polar r θ) := hs₀.add hs₁
    have hsS : Continuous fun θ ↦ S (polar r θ) := hs₀₁.add hs₂
    have hsplit : ∀ θ, ψ (polar r θ) = psi w χ (polar r θ) + S (polar r θ) := by
      intro θ
      have h := candidate_div hw a b c hr θ
      simp only [hS, hS₀₁, hQ₀, modeLift_polar 1 .one u₁ hr, modeLift_polar 1 .two u₂ hr]
      rw [← h, hψdef, psi, psi]
      simp only [hχdef, hΦ, hD]
      ring
    obtain ⟨hQ₁, hQ₁₀⟩ := modeCoeff_modeProfile (k := 1) le_rfl
      (fun θ ↦ modeLift_polar 1 .one u₁ hr θ)
    obtain ⟨hQ₂, hQ₂₀⟩ := modeCoeff_modeProfile (k := 1) le_rfl
      (fun θ ↦ modeLift_polar 1 .two u₂ hr θ)
    have e (k : ℕ) (l : ModeType) : modeCoeff ψ k l r = modeCoeff (psi w χ) k l r +
        ((modeCoeff Q₀ k l r + modeCoeff (modeLift 1 .one u₁) k l r) +
          modeCoeff (modeLift 1 .two u₂) k l r) := by
      rw [modeCoeff_eq_add_of_slice (q₂ := S) (hsl hχc hr) hsS hsplit,
        modeCoeff_eq_add_of_slice (q := S) (q₁ := S₀₁) hs₀₁ hs₂ (fun θ ↦ rfl),
        modeCoeff_eq_add_of_slice (q := S₀₁) (q₁ := Q₀) hs₀ hs₁ (fun θ ↦ rfl)]
    have e₀ : modeZeroCoeff ψ r = modeZeroCoeff (psi w χ) r +
        ((modeZeroCoeff Q₀ r + modeZeroCoeff (modeLift 1 .one u₁) r) +
          modeZeroCoeff (modeLift 1 .two u₂) r) := by
      rw [modeZeroCoeff_eq_add_of_slice (q₂ := S) (hsl hχc hr) hsS hsplit,
        modeZeroCoeff_eq_add_of_slice (q := S) (q₁ := S₀₁) hs₀₁ hs₂ (fun θ ↦ rfl),
        modeZeroCoeff_eq_add_of_slice (q := S₀₁) (q₁ := Q₀) hs₀ hs₁ (fun θ ↦ rfl)]
    refine ⟨?_, fun k hk l ↦ ?_⟩
    · rw [ha (mem_Ioi.2 hr), modeZeroCoeff_const (q := Q₀) (fun _ ↦ rfl), hQ₁₀, hQ₂₀] at e₀
      simpa using e₀
    · have e := e k l
      rw [modeCoeff_const (q := Q₀) (fun _ ↦ rfl) hk, hQ₁ k hk l, hQ₂ k hk l] at e
      rcases (show k = 1 ∨ 2 ≤ k by omega) with rfl | hk2'
      · cases l
        · rw [hc (mem_Ioi.2 hr), show u₁ r = c • translationSol w r from rfl] at e
          simpa using e
        · rw [hb (mem_Ioi.2 hr)] at e
          simpa using e
      · rw [hk2 k hk2' l r hr] at e
        have hk1 : k ≠ 1 := by omega
        simp [hk1] at e
        exact e.symm
  -- step 8: `χ = 0` off the origin, hence everywhere
  have hχ0 : ∀ x : ℝ², x ≠ 0 → χ x = 0 := by
    intro x hx
    have hr : 0 < ‖x‖ := norm_pos_iff.2 hx
    obtain ⟨h0, h1⟩ := hzero ‖x‖ hr
    have hcont : ContinuousOn (psi w χ) (Metric.sphere 0 ‖x‖) := fun y hy ↦ by
      have hy0 : y ≠ 0 := by
        rw [← norm_ne_zero_iff, mem_sphere_zero_iff_norm.1 hy]
        exact hr.ne'
      exact (hχc.continuousAt.div hIW.continuousAt
        (mul_ne_zero Complex.I_ne_zero (hw.vortex_ne_zero hy0))).continuousWithinAt
    have hq := eq_zero_of_modeCoeff_eq_zero hr hcont h0 h1 x (mem_sphere_zero_iff_norm.2 rfl)
    have hne : Complex.I * vortex w x ≠ 0 := mul_ne_zero Complex.I_ne_zero (hw.vortex_ne_zero hx)
    rw [psi, div_eq_zero_iff] at hq
    exact hq.resolve_right hne
  have hχ : χ = 0 :=
    Continuous.ext_on (dense_compl_singleton 0) hχc continuous_const fun x hx ↦ hχ0 x hx
  refine ⟨a, -b, c, fun x ↦ ?_⟩
  have h := congrFun hχ x
  simp only [hχdef, Pi.zero_apply, sub_eq_zero] at h
  rw [h]

end GLSolvability
