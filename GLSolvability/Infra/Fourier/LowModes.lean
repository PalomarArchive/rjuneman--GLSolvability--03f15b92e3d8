/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
import GLSolvability.Infra.Fourier.Modes
import GLSolvability.Infra.Setup.Holder
import GLSolvability.Infra.Setup.Norms
import GLSolvability.Infra.Setup.Vortex
import GLSolvability.Mathlib.Analysis.InnerProductSpace.PolarRepresentation

/-!
# Low-mode projections and the high-mode datum

Node F6 of `BLUEPRINT.md` (Note §6(d), first part). A right-hand side `h` is split as
`h = h⁰ + h¹₁ + h²₁ + h¹₂ + h²₂ + H`, where `h⁰/(iW)` is the mode `0` of `ψ = h/(iW)`,
`hˡₖ/(iW)` its mode `k` of type `l` ((1.20) of the paper), and `H/(iW)` has modes `≥ 3`.

Each piece is a *rotation average* `A_κ g(x) = (2π)⁻¹ ∫_{−π}^{π} κ(t) e^{it} g(R_{−t} x) dt`, so it
is defined on all of `ℝ²`, including the origin where `ψ` is singular. Since
`W(R_{−t} x) = e^{−it} W(x)` (G1), `A_κ g/(iW)` is the circular convolution of `κ` with `g/(iW)`.
With `κ = 1` this gives the mode `0`; with `κ(t) = 2 cos kt` the modes `±k`. The two types are
separated by the reflection `σq(θ) = conj q(−θ)` of the paper, whose lift is
`σ̃h(x) = −conj h(Sx)` (`S` the reflection `(x₁, x₂) ↦ (x₁, −x₂)`): type 1 is the part of the
modes `±k` fixed by `σ`, type 2 the part it negates.

## Main definitions

* `GLSolvability.rotationAverage`, `GLSolvability.reflectionConj`
* `GLSolvability.modeZeroProjection`, `GLSolvability.lowModeProjection`,
  `GLSolvability.highModeRemainder`

## Main results

* `GLSolvability.IsVortexProfile.psi_modeZeroProjection_polar`,
  `GLSolvability.IsVortexProfile.psi_lowModeProjection_polar`: the pieces are single modes
* `GLSolvability.highModeRemainder_apply_zero`,
  `GLSolvability.IsVortexProfile.hasModesAtLeast_highModeRemainder`

The Hölder and `‖·‖_**` bounds of the pieces are in `Infra/Fourier/LowModesBounds.lean`.
-/

open Set Real
open EuclideanSpace (polar planeRotation planeReflection)
open scoped NNReal ENNReal

noncomputable section

namespace GLSolvability

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

variable {w : ℝ → ℝ}

/-- The rotation average `A_κ g(x) = (2π)⁻¹ ∫_{−π}^{π} κ(t) e^{it} g(R_{−t} x) dt`
(blueprint F6). -/
def rotationAverage (κ : ℝ → ℂ) (g : ℝ² → ℂ) (x : ℝ²) : ℂ :=
  (2 * π)⁻¹ • ∫ t in -π..π, κ t * (Complex.exp (t * Complex.I) * g (planeRotation (-t) x))

/-- The lift `σ̃h(x) = −conj h(Sx)` of the reflection `σq(θ) = conj q(−θ)` (blueprint F6). -/
def reflectionConj (h : ℝ² → ℂ) (x : ℝ²) : ℂ :=
  -starRingEnd ℂ (h (planeReflection x))

/-- The mode-`0` projection `h⁰ = A_1 h` (blueprint F6). -/
def modeZeroProjection (h : ℝ² → ℂ) : ℝ² → ℂ :=
  rotationAverage (fun _ ↦ 1) h

/-- The projection `hˡₖ = A_{2 cos k·} ((h ± σ̃h)/2)` onto mode `k ≥ 1` of type `l` (blueprint F6;
`+` for type 1, `−` for type 2). -/
def lowModeProjection (k : ℕ) (l : ModeType) (h : ℝ² → ℂ) : ℝ² → ℂ :=
  rotationAverage (fun t ↦ ((2 * cos (k * t) : ℝ) : ℂ))
    (fun x ↦ (h x + (l.sign : ℂ) * reflectionConj h x) / 2)

/-- The high-mode datum `H = h − h⁰ − h¹₁ − h²₁ − h¹₂ − h²₂` (blueprint F6). -/
def highModeRemainder (h : ℝ² → ℂ) (x : ℝ²) : ℂ :=
  h x - modeZeroProjection h x -
    ∑ k ∈ Finset.Icc 1 2, (lowModeProjection k .one h x + lowModeProjection k .two h x)

/-! ### Exponentials and coefficients on `[−π, π]` -/

/-- `e_m(φ) = e^{imφ}`. -/
private def ef (m : ℤ) (φ : ℝ) : ℂ := Complex.exp (m * φ * Complex.I)

@[fun_prop]
private theorem continuous_ef (m : ℤ) : Continuous (ef m) := by
  unfold ef
  fun_prop

private theorem ef_eq (m : ℤ) (φ : ℝ) :
    ef m φ = (cos (m * φ) : ℂ) + (sin (m * φ) : ℂ) * Complex.I := by
  rw [ef, show (m : ℂ) * (φ : ℂ) = ((m * φ : ℝ) : ℂ) by push_cast; ring, Complex.exp_mul_I,
    ← Complex.ofReal_cos, ← Complex.ofReal_sin]

private theorem ef_mul (a b : ℤ) (φ : ℝ) : ef a φ * ef b φ = ef (a + b) φ := by
  rw [ef, ef, ef, ← Complex.exp_add]
  congr 1
  push_cast
  ring

private theorem ef_zero (φ : ℝ) : ef 0 φ = 1 := by
  simp [ef]

private theorem ef_one (φ : ℝ) : ef 1 φ = Complex.exp (φ * Complex.I) := by
  simp [ef]

private theorem integral_ef (m : ℤ) :
    ∫ φ in -π..π, ef m φ = if m = 0 then (2 * π : ℂ) else 0 := by
  split_ifs with hm
  · subst hm
    simp only [ef_zero, intervalIntegral.integral_const, Complex.real_smul, mul_one]
    push_cast
    ring
  · have hc : (m : ℂ) * Complex.I ≠ 0 := mul_ne_zero (by exact_mod_cast hm) Complex.I_ne_zero
    have he : ∀ φ : ℝ, ef m φ = Complex.exp ((m : ℂ) * Complex.I * φ) := fun φ ↦ by
      rw [ef]
      ring_nf
    simp_rw [he]
    rw [integral_exp_mul_complex hc]
    have hp : Complex.exp ((m : ℂ) * Complex.I * (π : ℝ)) =
        Complex.exp ((m : ℂ) * Complex.I * ((-π : ℝ) : ℂ)) := by
      rw [show (m : ℂ) * Complex.I * (π : ℝ) =
          (m : ℂ) * Complex.I * ((-π : ℝ) : ℂ) + m * (2 * π * Complex.I) by push_cast; ring,
        Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
    rw [hp, sub_self, zero_div]

/-- The coefficient `(2π)⁻¹ ∫_{−π}^{π} e^{−ijφ} f(φ) dφ`. -/
private def coef (f : ℝ → ℂ) (j : ℤ) : ℂ := (2 * π)⁻¹ • ∫ φ in -π..π, ef (-j) φ * f φ

private theorem fourier_eq_ef (j : ℤ) (θ : ℝ) :
    @fourier (2 * π) j (θ : AddCircle (2 * π)) = ef j θ := by
  rw [fourier_coe_apply, ef, Complex.ofReal_mul, Complex.ofReal_ofNat]
  congr 1
  field_simp [Real.pi_ne_zero]

private theorem angularMode_eq_coef (q : ℝ² → ℂ) (j : ℤ) (r : ℝ) :
    angularMode q j r = coef (fun φ ↦ q (polar r φ)) j := by
  rw [angularMode, fourierCoeffOn_eq_integral _ _ (neg_lt_self pi_pos),
    show π - -π = 2 * π by ring, one_div]
  simp only [fourier_eq_ef, smul_eq_mul, coef]

private theorem coef_lin {f g : ℝ → ℂ} (hf : Continuous f) (hg : Continuous g) (c : ℂ) (j : ℤ) :
    coef (fun φ ↦ (f φ + c * g φ) / 2) j = (coef f j + c * coef g j) / 2 := by
  have hif : IntervalIntegrable (fun φ ↦ ef (-j) φ * f φ) MeasureTheory.volume (-π) π :=
    ((continuous_ef (-j)).mul hf).intervalIntegrable _ _
  have hig : IntervalIntegrable (fun φ ↦ ef (-j) φ * g φ) MeasureTheory.volume (-π) π :=
    ((continuous_ef (-j)).mul hg).intervalIntegrable _ _
  have he : ∀ φ, ef (-j) φ * ((f φ + c * g φ) / 2) =
      (1 / 2 : ℂ) * (ef (-j) φ * f φ) + (c / 2) * (ef (-j) φ * g φ) := fun φ ↦ by ring
  simp only [coef]
  simp_rw [he]
  rw [intervalIntegral.integral_add (hif.const_mul _) (hig.const_mul _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  simp only [Complex.real_smul]
  ring

private theorem coef_conj_neg (f : ℝ → ℂ) (j : ℤ) :
    coef (fun φ ↦ starRingEnd ℂ (f (-φ))) j = starRingEnd ℂ (coef f j) := by
  have h1 : ∫ φ in -π..π, ef (-j) φ * starRingEnd ℂ (f (-φ)) =
      ∫ φ in -π..π, starRingEnd ℂ (ef (-j) (-φ) * f (-φ)) := by
    congr 1
    funext φ
    simp only [map_mul, ef, ← Complex.exp_conj, Complex.conj_I, Complex.conj_ofReal, map_intCast]
    congr 2
    push_cast
    ring
  have h2 := intervalIntegral.integral_comp_neg (a := -π) (b := π)
    (fun ψ ↦ starRingEnd ℂ (ef (-j) ψ * f ψ))
  simp only [neg_neg] at h2
  have hle : -π ≤ π := by linarith [pi_pos]
  simp only [coef]
  rw [h1, h2, intervalIntegral.integral_of_le hle,
    intervalIntegral.integral_of_le hle, integral_conj, Complex.real_smul, Complex.real_smul,
    map_mul, Complex.conj_ofReal]

private theorem coef_sub_sum {f : ℝ → ℂ} (hf : Continuous f) (S : Finset ℤ) (c : ℤ → ℂ)
    (j : ℤ) :
    coef (fun φ ↦ f φ - ∑ m ∈ S, c m * ef m φ) j = coef f j - if j ∈ S then c j else 0 := by
  have hi (m : ℤ) : IntervalIntegrable (fun φ ↦ ef (-j) φ * (c m * ef m φ))
      MeasureTheory.volume (-π) π := by
    apply Continuous.intervalIntegrable
    fun_prop
  have hif : IntervalIntegrable (fun φ ↦ ef (-j) φ * f φ) MeasureTheory.volume (-π) π :=
    ((continuous_ef _).mul hf).intervalIntegrable _ _
  have his : IntervalIntegrable (fun φ ↦ ef (-j) φ * ∑ m ∈ S, c m * ef m φ)
      MeasureTheory.volume (-π) π := by
    apply Continuous.intervalIntegrable
    fun_prop
  simp only [coef, mul_sub]
  rw [intervalIntegral.integral_sub hif his, smul_sub]
  congr 1
  simp_rw [Finset.mul_sum]
  rw [intervalIntegral.integral_finsetSum (fun m _ ↦ hi m), Finset.smul_sum]
  have hterm (m : ℤ) : (2 * π)⁻¹ • ∫ φ in -π..π, ef (-j) φ * (c m * ef m φ) =
      if j = m then c m else 0 := by
    have he : ∀ φ, ef (-j) φ * (c m * ef m φ) = c m * ef (-j + m) φ := fun φ ↦ by
      rw [← ef_mul]
      ring
    simp_rw [he]
    rw [intervalIntegral.integral_const_mul, integral_ef]
    by_cases hjm : j = m
    · subst hjm
      simp only [neg_add_cancel, if_true, Complex.real_smul]
      push_cast
      field_simp
    · rw [if_neg (by omega), if_neg hjm, mul_zero, smul_zero]
  simp_rw [hterm]
  rw [Finset.sum_ite_eq]

/-! ### Periodic substitution and convolution with `2 cos k·` -/

private theorem integral_comp_sub_of_periodic {F : ℝ → ℂ} (hF : Function.Periodic F (2 * π))
    (θ : ℝ) : ∫ t in -π..π, F (θ - t) = ∫ t in -π..π, F t := by
  rw [intervalIntegral.integral_comp_sub_left, show θ - -π = θ - π + 2 * π by ring,
    hF.intervalIntegral_add_eq (θ - π) (-π), show -π + 2 * π = π by ring]

private theorem two_cos_sub (k : ℕ) (θ φ : ℝ) :
    ((2 * cos (k * (θ - φ)) : ℝ) : ℂ) = ef k θ * ef (-k) φ + ef (-k) θ * ef k φ := by
  rw [Complex.ofReal_mul, Complex.ofReal_ofNat, Complex.ofReal_cos, Complex.two_cos, ef, ef, ef,
    ef, ← Complex.exp_add, ← Complex.exp_add]
  congr 2 <;> push_cast <;> ring

private theorem conv_two_cos (k : ℕ) {f : ℝ → ℂ} (hf : Continuous f)
    (hp : Function.Periodic f (2 * π)) (θ : ℝ) :
    (2 * π)⁻¹ • ∫ t in -π..π, ((2 * cos (k * t) : ℝ) : ℂ) * f (θ - t) =
      coef f k * ef k θ + coef f (-k) * ef (-k) θ := by
  set G : ℝ → ℂ := fun φ ↦ ((2 * cos (k * (θ - φ)) : ℝ) : ℂ) * f φ with hG
  have hGp : Function.Periodic G (2 * π) := by
    intro φ
    simp only [hG, hp φ]
    rw [show (k : ℝ) * (θ - (φ + 2 * π)) = k * (θ - φ) - (k : ℕ) * (2 * π) by ring,
      cos_sub_nat_mul_two_pi]
  have h1 : ∫ t in -π..π, ((2 * cos (k * t) : ℝ) : ℂ) * f (θ - t) =
      ∫ t in -π..π, G (θ - t) := by
    congr 1
    funext t
    simp only [hG, sub_sub_cancel]
  rw [h1, integral_comp_sub_of_periodic hGp]
  have hi (j : ℤ) : IntervalIntegrable (fun φ ↦ ef j φ * f φ) MeasureTheory.volume (-π) π :=
    ((continuous_ef j).mul hf).intervalIntegrable _ _
  have h2 : ∀ φ, G φ = ef k θ * (ef (-k) φ * f φ) + ef (-k) θ * (ef k φ * f φ) := by
    intro φ
    simp only [hG, two_cos_sub]
    ring
  simp_rw [h2]
  rw [intervalIntegral.integral_add ((hi _).const_mul _) ((hi _).const_mul _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, coef, coef, neg_neg]
  simp only [Complex.real_smul]
  ring

/-! ### Polar geometry -/

private theorem planeRotation_neg_polar (t r θ : ℝ) :
    planeRotation (-t) (polar r θ) = polar r (θ - t) := by
  rw [EuclideanSpace.planeRotation_polar, sub_eq_add_neg]

private theorem planeReflection_polar (r θ : ℝ) : planeReflection (polar r θ) = polar r (-θ) := by
  rw [EuclideanSpace.planeReflection_apply]
  ext i
  fin_cases i <;> simp [EuclideanSpace.polar, cos_neg, sin_neg]

private theorem continuous_polar_angle (r : ℝ) : Continuous (fun θ ↦ polar r θ) := by
  unfold EuclideanSpace.polar
  fun_prop

private theorem periodic_polar (q : ℝ² → ℂ) (r : ℝ) :
    Function.Periodic (fun φ ↦ q (polar r φ)) (2 * π) := by
  intro φ
  simp only [EuclideanSpace.polar, cos_add_two_pi, sin_add_two_pi]

private theorem continuousAt_vortex (hw : IsVortexProfile w) {x : ℝ²} (hx : x ≠ 0) :
    ContinuousAt (vortex w) x := by
  have hev : vortex w =ᶠ[nhds x]
      fun y ↦ (w ‖y‖ : ℂ) * ((y 0 : ℂ) + (y 1 : ℂ) * Complex.I) / (‖y‖ : ℂ) := by
    filter_upwards [isOpen_ne.mem_nhds hx] with y hy
    rw [vortex, if_neg hy]
  refine ContinuousAt.congr ?_ hev.symm
  have hwn : Continuous (fun y : ℝ² ↦ w ‖y‖) :=
    hw.continuousOn.comp_continuous continuous_norm fun y ↦ norm_nonneg y
  refine ContinuousAt.div ?_ (by fun_prop) (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hx))
  exact ((Complex.continuous_ofReal.comp hwn).mul (by fun_prop)).continuousAt

private theorem continuousOn_psi_sphere (hw : IsVortexProfile w) {g : ℝ² → ℂ} (hg : Continuous g)
    {r : ℝ} (hr : 0 < r) : ContinuousOn (psi w g) (Metric.sphere 0 r) := by
  intro x hx
  have hx0 : x ≠ 0 := by
    rintro rfl
    simp only [mem_sphere_zero_iff_norm, norm_zero] at hx
    linarith
  exact (hg.continuousAt.div (continuousAt_const.mul (continuousAt_vortex hw hx0))
    (mul_ne_zero Complex.I_ne_zero (hw.vortex_ne_zero hx0))).continuousWithinAt

/-- On a circle of radius `r > 0`, `θ ↦ (g/(iW))(r e^{iθ})` is continuous when `g` is
(blueprint F6). -/
theorem IsVortexProfile.continuous_psi_polar (hw : IsVortexProfile w) {g : ℝ² → ℂ}
    (hg : Continuous g) {r : ℝ} (hr : 0 < r) : Continuous (fun θ ↦ psi w g (polar r θ)) := by
  have hwr : (w r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hw.pos hr).ne'
  have he : (fun φ ↦ psi w g (polar r φ)) =
      fun φ ↦ g (polar r φ) / (Complex.I * (w r * Complex.exp (φ * Complex.I))) := by
    funext φ
    rw [psi, vortex_polar w hr]
  rw [he]
  exact (hg.comp (continuous_polar_angle r)).div (by fun_prop)
    fun φ ↦ mul_ne_zero Complex.I_ne_zero (mul_ne_zero hwr (Complex.exp_ne_zero _))

/-! ### The quotient of a rotation average and of the lifted reflection -/

private theorem psi_rotationAverage_apply (κ : ℝ → ℂ) (g : ℝ² → ℂ) (x : ℝ²) :
    psi w (rotationAverage κ g) x =
      (2 * π)⁻¹ • ∫ t in -π..π, κ t * psi w g (planeRotation (-t) x) := by
  have key : ∀ t : ℝ, κ t * psi w g (planeRotation (-t) x) =
      κ t * (Complex.exp (t * Complex.I) * g (planeRotation (-t) x)) /
        (Complex.I * vortex w x) := by
    intro t
    rw [psi, vortex_planeRotation, show ((-t : ℝ) : ℂ) * Complex.I = -(t * Complex.I) by
      push_cast; ring, Complex.exp_neg]
    by_cases hW : vortex w x = 0
    · simp [hW]
    · have hE := Complex.exp_ne_zero (t * Complex.I)
      field_simp
  simp_rw [key]
  rw [intervalIntegral.integral_div, psi, rotationAverage, smul_div_assoc]

/-- **Rotation averages are convolutions** (blueprint F6): on every circle,
`A_κ g/(iW)` is the convolution of `κ` with `g/(iW)`. -/
theorem psi_rotationAverage_polar (w : ℝ → ℝ) (κ : ℝ → ℂ) (g : ℝ² → ℂ) (r θ : ℝ) :
    psi w (rotationAverage κ g) (polar r θ) =
      (2 * π)⁻¹ • ∫ t in -π..π, κ t * psi w g (polar r (θ - t)) := by
  rw [psi_rotationAverage_apply]
  simp_rw [planeRotation_neg_polar]

/-- `σ̃h/(iW)` at `x` is the conjugate of `h/(iW)` at the reflected point `Sx` (blueprint F6). -/
theorem psi_reflectionConj (w : ℝ → ℝ) (h : ℝ² → ℂ) (x : ℝ²) :
    psi w (reflectionConj h) x = starRingEnd ℂ (psi w h (planeReflection x)) := by
  rw [psi, psi, reflectionConj, vortex_planeReflection, map_div₀, map_mul, Complex.conj_I,
    Complex.conj_conj, neg_mul, div_neg, neg_div]

/-- **The lifted reflection** (blueprint F6): `σ̃h/(iW) = σ(h/(iW))`, i.e.
`ψ_{σ̃h}(r e^{iθ}) = conj ψ_h(r e^{−iθ})`. -/
theorem psi_reflectionConj_polar (w : ℝ → ℝ) (h : ℝ² → ℂ) (r θ : ℝ) :
    psi w (reflectionConj h) (polar r θ) = starRingEnd ℂ (psi w h (polar r (-θ))) := by
  rw [psi_reflectionConj, planeReflection_polar]

private theorem psi_symm_part (h : ℝ² → ℂ) (s : ℂ) (y : ℝ²) :
    psi w (fun x ↦ (h x + s * reflectionConj h x) / 2) y =
      (psi w h y + s * starRingEnd ℂ (psi w h (planeReflection y))) / 2 := by
  rw [← psi_reflectionConj]
  simp only [psi]
  ring

/-! ### The modes of the pieces -/

private theorem psi_modeZeroProjection_polar_coef (w : ℝ → ℝ) (h : ℝ² → ℂ) (r θ : ℝ) :
    psi w (modeZeroProjection h) (polar r θ) = coef (fun φ ↦ psi w h (polar r φ)) 0 := by
  rw [modeZeroProjection, psi_rotationAverage_polar w]
  simp only [one_mul]
  rw [integral_comp_sub_of_periodic (periodic_polar (psi w h) r) θ, coef]
  simp [ef_zero]

/-- **The mode-`0` piece** (blueprint F6): `h⁰/(iW)` is the mode `0` of `h/(iW)`, (1.20). -/
theorem IsVortexProfile.psi_modeZeroProjection_polar (hw : IsVortexProfile w) {h : ℝ² → ℂ}
    (hh : Continuous h) {r : ℝ} (hr : 0 < r) (θ : ℝ) :
    psi w (modeZeroProjection h) (polar r θ) = modeZeroProfile (modeZeroCoeff (psi w h) r) := by
  rw [modeZeroCoeff_eq_angularMode hr (continuousOn_psi_sphere hw hh hr), angularMode_eq_coef,
    psi_modeZeroProjection_polar_coef w h r θ]
  simp [modeZeroProfile, Complex.re_add_im]

private theorem psi_lowModeProjection_polar_coef (hw : IsVortexProfile w) {h : ℝ² → ℂ}
    (hh : Continuous h) (k : ℕ) (l : ModeType) {r : ℝ} (hr : 0 < r) (θ : ℝ) :
    psi w (lowModeProjection k l h) (polar r θ) =
      (coef (fun φ ↦ psi w h (polar r φ)) k +
          (l.sign : ℂ) * starRingEnd ℂ (coef (fun φ ↦ psi w h (polar r φ)) k)) / 2 * ef k θ +
        (coef (fun φ ↦ psi w h (polar r φ)) (-k) +
          (l.sign : ℂ) * starRingEnd ℂ (coef (fun φ ↦ psi w h (polar r φ)) (-k))) / 2 *
            ef (-k) θ := by
  set q : ℝ → ℂ := fun φ ↦ psi w h (polar r φ) with hq
  have hqc : Continuous q := hw.continuous_psi_polar hh hr
  set F : ℝ → ℂ := fun φ ↦ (q φ + (l.sign : ℂ) * starRingEnd ℂ (q (-φ))) / 2 with hF
  have hqn : Continuous fun φ ↦ starRingEnd ℂ (q (-φ)) :=
    Complex.continuous_conj.comp (hqc.comp continuous_neg)
  have hFc : Continuous F := by
    simp only [hF]
    fun_prop
  have hFp : Function.Periodic F (2 * π) := by
    intro φ
    simp only [hF, hq, neg_add, periodic_polar (psi w h) r φ]
    rw [show -φ + -(2 * π) = -φ - 2 * π by ring,
      (periodic_polar (psi w h) r).sub_eq (-φ)]
  have hslice : ∀ φ, psi w (fun x ↦ (h x + (l.sign : ℂ) * reflectionConj h x) / 2)
      (polar r φ) = F φ := by
    intro φ
    rw [psi_symm_part, planeReflection_polar]
  rw [lowModeProjection, psi_rotationAverage_polar w]
  simp_rw [hslice]
  rw [conv_two_cos k hFc hFp θ, hF, coef_lin hqc hqn, coef_lin hqc hqn, coef_conj_neg,
    coef_conj_neg]

/-- The two types of mode `k` add up to the full modes `±k`. -/
private theorem psi_lowModeProjection_add_polar (hw : IsVortexProfile w) {h : ℝ² → ℂ}
    (hh : Continuous h) (k : ℕ) {r : ℝ} (hr : 0 < r) (θ : ℝ) :
    psi w (lowModeProjection k .one h) (polar r θ) +
        psi w (lowModeProjection k .two h) (polar r θ) =
      coef (fun φ ↦ psi w h (polar r φ)) k * ef k θ +
        coef (fun φ ↦ psi w h (polar r φ)) (-k) * ef (-k) θ := by
  rw [psi_lowModeProjection_polar_coef hw hh k .one hr θ,
    psi_lowModeProjection_polar_coef hw hh k .two hr θ]
  simp only [ModeType.sign]
  push_cast
  ring

private theorem combine_one (k : ℕ) (a b : ℂ) (θ : ℝ) :
    (a + ((ModeType.one.sign : ℝ) : ℂ) * starRingEnd ℂ a) / 2 * ef k θ +
        (b + ((ModeType.one.sign : ℝ) : ℂ) * starRingEnd ℂ b) / 2 * ef (-k) θ =
      modeProfile k .one !₂[(a + b).re, (a - b).re] θ := by
  rw [ef_eq, ef_eq]
  apply Complex.ext <;>
    simp [modeProfile, ModeType.sign, Complex.mul_re, Complex.mul_im, cos_neg, sin_neg] <;> ring

private theorem combine_two (k : ℕ) (a b : ℂ) (θ : ℝ) :
    (a + ((ModeType.two.sign : ℝ) : ℂ) * starRingEnd ℂ a) / 2 * ef k θ +
        (b + ((ModeType.two.sign : ℝ) : ℂ) * starRingEnd ℂ b) / 2 * ef (-k) θ =
      modeProfile k .two !₂[(b - a).im, (a + b).im] θ := by
  rw [ef_eq, ef_eq]
  apply Complex.ext <;>
    simp [modeProfile, ModeType.sign, Complex.mul_re, Complex.mul_im, cos_neg, sin_neg] <;> ring

/-- **The mode-`k` pieces** (blueprint F6): for `k ≥ 1`, `hˡₖ/(iW)` is the mode `k` of type `l` of
`h/(iW)`, (1.20). -/
theorem IsVortexProfile.psi_lowModeProjection_polar (hw : IsVortexProfile w) {h : ℝ² → ℂ}
    (hh : Continuous h) {k : ℕ} (hk : 1 ≤ k) (l : ModeType) {r : ℝ} (hr : 0 < r) (θ : ℝ) :
    psi w (lowModeProjection k l h) (polar r θ) =
      modeProfile k l (modeCoeff (psi w h) k l r) θ := by
  obtain ⟨h1, h2⟩ := modeCoeff_eq_angularMode hr (continuousOn_psi_sphere hw hh hr) hk
  simp only [angularMode_eq_coef] at h1 h2
  rw [psi_lowModeProjection_polar_coef hw hh k l hr θ]
  cases l
  · rw [h1, combine_one]
  · rw [h2, combine_two]

/-! ### The origin -/

private theorem two_cos_eq (k : ℕ) (t : ℝ) :
    ((2 * cos (k * t) : ℝ) : ℂ) = ef k t + ef (-k) t := by
  have := two_cos_sub k t 0
  simp only [sub_zero, ef, Int.cast_natCast, Complex.ofReal_zero, mul_zero, zero_mul,
    Complex.exp_zero, mul_one] at this ⊢
  exact this

private theorem modeZeroProjection_apply_zero (h : ℝ² → ℂ) : modeZeroProjection h 0 = 0 := by
  have he : ∀ t : ℝ, (fun _ ↦ (1 : ℂ)) t *
      (Complex.exp (t * Complex.I) * h (planeRotation (-t) 0)) = ef 1 t * h 0 := by
    intro t
    rw [map_zero, ef_one, one_mul]
  rw [modeZeroProjection, rotationAverage]
  simp_rw [he]
  rw [intervalIntegral.integral_mul_const, integral_ef, if_neg one_ne_zero, zero_mul, smul_zero]

private theorem lowModeProjection_apply_zero (k : ℕ) (l : ModeType) (h : ℝ² → ℂ) :
    lowModeProjection k l h 0 =
      if k = 1 then (h 0 - (l.sign : ℂ) * starRingEnd ℂ (h 0)) / 2 else 0 := by
  have he : ∀ t : ℝ, ((2 * cos (k * t) : ℝ) : ℂ) * (Complex.exp (t * Complex.I) *
      ((h (planeRotation (-t) 0) + (l.sign : ℂ) * reflectionConj h (planeRotation (-t) 0)) / 2)) =
      (ef (k + 1) t + ef (-k + 1) t) * ((h 0 - (l.sign : ℂ) * starRingEnd ℂ (h 0)) / 2) := by
    intro t
    rw [map_zero, reflectionConj, map_zero, two_cos_eq, ← ef_one, ← ef_mul, ← ef_mul]
    ring
  have hi (m : ℤ) : IntervalIntegrable (ef m) MeasureTheory.volume (-π) π :=
    (continuous_ef m).intervalIntegrable _ _
  rw [lowModeProjection, rotationAverage]
  simp_rw [he]
  rw [intervalIntegral.integral_mul_const, intervalIntegral.integral_add (hi _) (hi _),
    integral_ef, integral_ef, if_neg (by omega)]
  by_cases hk : k = 1
  · subst hk
    simp only [if_true, Nat.cast_one, neg_add_cancel, zero_add, Complex.real_smul]
    push_cast
    field_simp
  · rw [if_neg (by omega), if_neg hk, add_zero, zero_mul, smul_zero]

/-- The high-mode datum with the sum over `k ∈ {1, 2}` unfolded (blueprint F6). -/
theorem highModeRemainder_eq_sub (h : ℝ² → ℂ) (x : ℝ²) :
    highModeRemainder h x = h x - modeZeroProjection h x -
      (lowModeProjection 1 .one h x + lowModeProjection 1 .two h x) -
      (lowModeProjection 2 .one h x + lowModeProjection 2 .two h x) := by
  rw [highModeRemainder, show Finset.Icc 1 2 = {1, 2} by decide, Finset.sum_pair (by norm_num)]
  ring

/-- The decomposition `h = h⁰ + ∑ hˡₖ + H` (blueprint F6). -/
theorem eq_add_highModeRemainder (h : ℝ² → ℂ) (x : ℝ²) :
    h x = modeZeroProjection h x +
      ∑ k ∈ Finset.Icc 1 2, (lowModeProjection k .one h x + lowModeProjection k .two h x) +
      highModeRemainder h x := by
  rw [highModeRemainder]
  ring

/-- **The remainder vanishes at the origin** (blueprint F6): `H(0) = 0`, with no hypothesis on
`h` (at `0` the mode-`1` pieces add up to `h(0)` and the others vanish). -/
theorem highModeRemainder_apply_zero (h : ℝ² → ℂ) : highModeRemainder h 0 = 0 := by
  rw [highModeRemainder_eq_sub, modeZeroProjection_apply_zero, lowModeProjection_apply_zero,
    lowModeProjection_apply_zero, lowModeProjection_apply_zero, lowModeProjection_apply_zero]
  simp only [if_true, show (2 : ℕ) ≠ 1 by norm_num, if_false, ModeType.sign]
  push_cast
  ring

/-- **The remainder has modes `≥ 3`** (blueprint F6). -/
theorem IsVortexProfile.hasModesAtLeast_highModeRemainder (hw : IsVortexProfile w)
    {h : ℝ² → ℂ} (hh : Continuous h) :
    HasModesAtLeast (psi w (highModeRemainder h)) 3 (Ioi 0) := by
  intro r hr j hj
  set q : ℝ → ℂ := fun φ ↦ psi w h (polar r φ) with hq
  have hqc : Continuous q := hw.continuous_psi_polar hh hr
  have hslice : (fun φ ↦ psi w (highModeRemainder h) (polar r φ)) =
      fun φ ↦ q φ - ∑ m ∈ Finset.Icc (-2 : ℤ) 2, coef q m * ef m φ := by
    funext φ
    have hpsi : psi w (highModeRemainder h) (polar r φ) =
        psi w h (polar r φ) - psi w (modeZeroProjection h) (polar r φ) -
          (psi w (lowModeProjection 1 .one h) (polar r φ) +
            psi w (lowModeProjection 1 .two h) (polar r φ)) -
          (psi w (lowModeProjection 2 .one h) (polar r φ) +
            psi w (lowModeProjection 2 .two h) (polar r φ)) := by
      simp only [psi, highModeRemainder_eq_sub]
      ring
    rw [hpsi, psi_modeZeroProjection_polar_coef w h r, psi_lowModeProjection_add_polar hw hh 1 hr,
      psi_lowModeProjection_add_polar hw hh 2 hr,
      show Finset.Icc (-2 : ℤ) 2 = {-2, -1, 0, 1, 2} by decide]
    simp [ef_zero]
    ring
  rw [angularMode_eq_coef, hslice, coef_sub_sum hqc, if_pos]
  · exact sub_self _
  · rw [Finset.mem_Icc]
    have := abs_lt.mp hj
    push_cast at this
    omega

end GLSolvability
