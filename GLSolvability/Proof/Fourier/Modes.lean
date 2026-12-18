/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GLSolvability.Preliminaries.Analysis.Fourier.Circle
public import GLSolvability.Preliminaries.Analysis.InnerProductSpace.LaplacianPolar
public import GLSolvability.Preliminaries.Analysis.InnerProductSpace.PiL2

/-!
# Angular Fourier modes

Nodes F2 and F5 of `BLUEPRINT.md`. For `q : ℝ² → ℂ` (in practice `q = h/(iW)` or `ψ = φ/(iW)`)
and a radius `r > 0`, the complex angular modes are `q̂_j(r) = ⨍ q(r e^{iθ}) e^{−ijθ} dθ`
(global invariant 4 of the blueprint). Paper (1.19)–(1.22) splits `q = q₁ + i q₂` into

* mode `0`: `q⁰₁(r) + i q⁰₂(r)`;
* mode `k ≥ 1`, type 1: `q¹_{k1}(r) cos kθ + i q¹_{k2}(r) sin kθ`;
* mode `k ≥ 1`, type 2: `q²_{k1}(r) sin kθ + i q²_{k2}(r) cos kθ`,

with real coefficient vectors `(q^l_{k1}, q^l_{k2}) ∈ ℝ² = EuclideanSpace ℝ (Fin 2)`.

## Main definitions

* `GLSolvability.angularMode q j r`: the complex mode `q̂_j(r)`.
* `GLSolvability.ModeType`: the two types; `ModeType.sign` is `σ = (−1)^{l+1}` of (1.23).
* `GLSolvability.modeProfile k l v θ`, `GLSolvability.modeZeroProfile v`: the angular profiles.
* `GLSolvability.modeCoeff q k l r`, `GLSolvability.modeZeroCoeff q r`: the real coefficients
  (1.20), (1.22).
* `GLSolvability.IsSingleMode`, `GLSolvability.HasModesAtLeast`,
  `GLSolvability.IsFiniteAngularSum`: the mode classes, on a set of radii.

## Main results

* `GLSolvability.modeCoeff_eq_angularMode`, `GLSolvability.modeZeroCoeff_eq_angularMode`: the
  real coefficients in terms of the complex modes.
* `GLSolvability.angularMode_modeProfile`, `GLSolvability.modeCoeff_modeProfile`: the modes of a
  single mode.
* `GLSolvability.continuousOn_angularMode`: the modes are continuous in `r`.
* `GLSolvability.eq_zero_of_angularMode_eq_zero`, `GLSolvability.eq_zero_of_modeCoeff_eq_zero`:
  Fourier uniqueness on a circle (F5).
-/

@[expose] public section

open Real Set Metric MeasureTheory Function
open EuclideanSpace (polar)

noncomputable section

namespace GLSolvability

/-- The complex angular mode `q̂_j(r) = (2π)⁻¹ ∫_{−π}^{π} q(r e^{iθ}) e^{−ijθ} dθ` (global
invariant 4 of the blueprint). -/
def angularMode (q : EuclideanSpace ℝ (Fin 2) → ℂ) (j : ℤ) (r : ℝ) : ℂ :=
  AddCircle.fourierCoeffOn (neg_lt_self pi_pos) (fun θ ↦ q (polar r θ)) j

/-- The two types of angular modes `k ≥ 1` in (1.20) and (1.22) of the paper. -/
inductive ModeType
  /-- Type 1: `v₁ cos kθ + i v₂ sin kθ`. -/
  | one
  /-- Type 2: `v₁ sin kθ + i v₂ cos kθ`. -/
  | two
  deriving DecidableEq

/-- The sign `σ = (−1)^{l+1}` of the coupling in (1.23): `+1` for type 1 and `−1` for type 2. -/
def ModeType.sign : ModeType → ℝ
  | .one => 1
  | .two => -1

/-- The angular profile of mode `k` and type `l` with coefficients `v = (v₁, v₂)`, (1.20) of the
paper: `v₁ cos kθ + i v₂ sin kθ` for type 1 and `v₁ sin kθ + i v₂ cos kθ` for type 2. -/
def modeProfile (k : ℕ) : ModeType → EuclideanSpace ℝ (Fin 2) → ℝ → ℂ
  | .one, v, θ => ((v 0 * cos (k * θ) : ℝ) : ℂ) + ((v 1 * sin (k * θ) : ℝ) : ℂ) * Complex.I
  | .two, v, θ => ((v 0 * sin (k * θ) : ℝ) : ℂ) + ((v 1 * cos (k * θ) : ℝ) : ℂ) * Complex.I

/-- The mode-`0` profile `v₁ + i v₂`, (1.20) of the paper. -/
def modeZeroProfile (v : EuclideanSpace ℝ (Fin 2)) : ℂ :=
  (v 0 : ℂ) + (v 1 : ℂ) * Complex.I

/-- The real coefficients `(q^l_{k1}(r), q^l_{k2}(r))` of mode `k ≥ 1` and type `l`, (1.20) and
(1.22) of the paper: `(π⁻¹∫ q₁ cos kθ, π⁻¹∫ q₂ sin kθ)` for type 1 and
`(π⁻¹∫ q₁ sin kθ, π⁻¹∫ q₂ cos kθ)` for type 2, where `q₁ + i q₂ = q(r e^{iθ})` and the integrals
are over `[−π, π]`. -/
def modeCoeff (q : EuclideanSpace ℝ (Fin 2) → ℂ) (k : ℕ) (l : ModeType) (r : ℝ) :
    EuclideanSpace ℝ (Fin 2) :=
  match l with
  | .one => !₂[π⁻¹ * ∫ θ in -π..π, (q (polar r θ)).re * cos (k * θ),
      π⁻¹ * ∫ θ in -π..π, (q (polar r θ)).im * sin (k * θ)]
  | .two => !₂[π⁻¹ * ∫ θ in -π..π, (q (polar r θ)).re * sin (k * θ),
      π⁻¹ * ∫ θ in -π..π, (q (polar r θ)).im * cos (k * θ)]

/-- The real coefficients `(q⁰₁(r), q⁰₂(r))` of mode `0`, (1.20) of the paper: the circle means
of `q₁` and `q₂`. -/
def modeZeroCoeff (q : EuclideanSpace ℝ (Fin 2) → ℂ) (r : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  !₂[(2 * π)⁻¹ * ∫ θ in -π..π, (q (polar r θ)).re, (2 * π)⁻¹ * ∫ θ in -π..π, (q (polar r θ)).im]

/-- `q` is a single mode `k` of type `l` on the radii `s`: there are coefficients `v(r)` with
`q(r e^{iθ}) = modeProfile k l (v r) θ` for all `r ∈ s` and all `θ`. -/
def IsSingleMode (q : EuclideanSpace ℝ (Fin 2) → ℂ) (k : ℕ) (l : ModeType) (s : Set ℝ) : Prop :=
  ∃ v : ℝ → EuclideanSpace ℝ (Fin 2), ∀ r ∈ s, ∀ θ, q (polar r θ) = modeProfile k l (v r) θ

/-- `q` is supported in modes `≥ m` on the radii `s`: `q̂_j(r) = 0` for `|j| < m` and `r ∈ s`.
"Supported in modes `≥ 3`" in the blueprint is `HasModesAtLeast q 3 s`. -/
def HasModesAtLeast (q : EuclideanSpace ℝ (Fin 2) → ℂ) (m : ℕ) (s : Set ℝ) : Prop :=
  ∀ r ∈ s, ∀ j : ℤ, |j| < m → angularMode q j r = 0

/-- `q` is a finite angular sum with modes `|j| ≤ N` on the radii `s`, with radial coefficients
continuous on `s`: `q(r e^{iθ}) = ∑_{|j| ≤ N} c_j(r) e^{ijθ}` for `r ∈ s`. A real function `v` is
a finite angular sum when `fun x ↦ (v x : ℂ)` is. -/
def IsFiniteAngularSum (q : EuclideanSpace ℝ (Fin 2) → ℂ) (N : ℕ) (s : Set ℝ) : Prop :=
  ∃ c : ℤ → ℝ → ℂ, (∀ j, ContinuousOn (c j) s) ∧ ∀ r ∈ s, ∀ θ,
    q (polar r θ) = ∑ j ∈ Finset.Icc (-(N : ℤ)) N, c j r * Complex.exp (j * θ * Complex.I)

private abbrev Plane := EuclideanSpace ℝ (Fin 2)

/-- A function continuous on the circle of radius `r > 0` is continuous in the angle. -/
theorem ContinuousOn.continuous_comp_polar {q : EuclideanSpace ℝ (Fin 2) → ℂ} {r : ℝ}
    (hr : 0 < r)
    (hq : ContinuousOn q (sphere 0 r)) : Continuous (fun θ ↦ q (polar r θ)) := by
  rw [← continuousOn_univ]
  exact hq.comp
    (EuclideanSpace.continuous_polar.comp (continuous_const.prodMk continuous_id)).continuousOn
    (fun θ _ ↦ by simp [EuclideanSpace.norm_polar, abs_of_pos hr])

/-- The exponential `e^{ijθ}` at integer frequency `j`. -/
noncomputable def frequency (j : ℤ) (θ : ℝ) : ℂ := Complex.exp (j * θ * Complex.I)

/-- Each frequency has modulus one. -/
theorem norm_frequency (j : ℤ) (θ : ℝ) : ‖frequency j θ‖ = 1 := by
  rw [frequency, show (j : ℂ) * (θ : ℂ) = ((j * θ : ℝ) : ℂ) by push_cast; rfl]
  exact Complex.norm_exp_ofReal_mul_I _

/-- Each frequency `e^{ijθ}` is continuous. -/
theorem continuous_frequency (j : ℤ) : Continuous (frequency j) := by
  unfold frequency
  fun_prop

/-- The frequency `e^{ijθ}` is the Fourier character of the circle of length `2π`. -/
theorem frequency_eq_fourier (j : ℤ) (θ : ℝ) :
    frequency j θ = @AddCircle.fourier (2 * π) j (θ : AddCircle (2 * π)) := by
  rw [AddCircle.fourier_coe_apply, frequency, Complex.ofReal_mul, Complex.ofReal_ofNat]
  congr 1
  field_simp [Real.pi_ne_zero]

/-- Integrating against the negative frequency computes the coefficient on one period. -/
theorem fourierCoeffOn_eq_integral_frequency (g : ℝ → ℂ) (j : ℤ) :
    AddCircle.fourierCoeffOn (neg_lt_self pi_pos) g j =
      (2 * π)⁻¹ • ∫ θ in -π..π, frequency (-j) θ * g θ := by
  rw [AddCircle.fourierCoeffOn_eq_integral, show π - -π = 2 * π by ring, one_div]
  simp only [← frequency_eq_fourier, smul_eq_mul]

private theorem frequency_nat (k : ℕ) (θ : ℝ) :
    frequency k θ = (cos (k * θ) : ℂ) + (sin (k * θ) : ℂ) * Complex.I := by
  rw [frequency, show (↑(k : ℤ) : ℂ) * (θ : ℂ) = ((k * θ : ℝ) : ℂ) by push_cast; rfl,
    Complex.exp_mul_I, Complex.ofReal_cos, Complex.ofReal_sin]

private theorem frequency_neg_nat (k : ℕ) (θ : ℝ) :
    frequency (-k) θ = (cos (k * θ) : ℂ) - (sin (k * θ) : ℂ) * Complex.I := by
  rw [frequency, show (↑(-(k : ℤ)) : ℂ) * (θ : ℂ) = ((-(k * θ) : ℝ) : ℂ) by
    push_cast; ring, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
    cos_neg, sin_neg, Complex.ofReal_neg, neg_mul, sub_eq_add_neg]

/-- The sum and difference of the two opposite coefficients isolate cosine and sine. -/
private theorem coeff_sum_sub {g : ℝ → ℂ} (hg : Continuous g) (k : ℕ) :
    let p := AddCircle.fourierCoeffOn (neg_lt_self pi_pos) g k
    let m := AddCircle.fourierCoeffOn (neg_lt_self pi_pos) g (-k)
    p + m = π⁻¹ • (∫ θ in -π..π, (cos (k * θ) : ℂ) * g θ) ∧
      m - p = π⁻¹ • (∫ θ in -π..π, (sin (k * θ) : ℂ) * Complex.I * g θ) := by
  dsimp only
  have hi (j : ℤ) : IntervalIntegrable (fun θ ↦ frequency j θ * g θ) volume (-π) π :=
    ((continuous_frequency j).mul hg).intervalIntegrable ..
  have htwo (z : ℂ) : (2 : ℂ) * z = (2 : ℝ) • z := by norm_num [Complex.real_smul]
  simp only [fourierCoeffOn_eq_integral_frequency, neg_neg]
  constructor
  · rw [← smul_add, ← intervalIntegral.integral_add (hi (-(k : ℤ))) (hi k)]
    have h (θ : ℝ) :
        frequency (-k) θ * g θ + frequency k θ * g θ = 2 * ((cos (k * θ) : ℂ) * g θ) := by
      rw [frequency_nat, frequency_neg_nat]
      ring
    simp_rw [h, intervalIntegral.integral_const_mul, htwo, smul_smul]
    congr 1
    field_simp
  · rw [← smul_sub, ← intervalIntegral.integral_sub (hi k) (hi (-(k : ℤ)))]
    have h (θ : ℝ) :
        frequency k θ * g θ - frequency (-k) θ * g θ =
          2 * ((sin (k * θ) : ℂ) * Complex.I * g θ) := by
      rw [frequency_nat, frequency_neg_nat]
      ring
    simp_rw [h, intervalIntegral.integral_const_mul, htwo, smul_smul]
    congr 1
    field_simp

/-- The conversion to real coefficients needs continuity of the angular slice only. -/
private theorem modeCoeff_of_continuous_slice {q : Plane → ℂ} {r : ℝ}
    (hg : Continuous (fun θ ↦ q (polar r θ))) (k : ℕ) :
    modeCoeff q k .one r =
        !₂[(angularMode q k r + angularMode q (-k) r).re,
          (angularMode q k r - angularMode q (-k) r).re] ∧
      modeCoeff q k .two r =
        !₂[(angularMode q (-k) r - angularMode q k r).im,
          (angularMode q k r + angularMode q (-k) r).im] := by
  let g (θ : ℝ) := q (polar r θ)
  obtain ⟨hp, hm⟩ := coeff_sum_sub hg k
  change angularMode q k r + angularMode q (-k) r =
    π⁻¹ • (∫ θ in -π..π, (cos (k * θ) : ℂ) * g θ) at hp
  change angularMode q (-k) r - angularMode q k r =
    π⁻¹ • (∫ θ in -π..π, (sin (k * θ) : ℂ) * Complex.I * g θ) at hm
  have hi₁ : IntervalIntegrable (fun θ ↦ (cos (k * θ) : ℂ) * g θ) MeasureTheory.volume (-π) π :=
    ((show Continuous (fun θ ↦ (cos (k * θ) : ℂ)) by fun_prop).mul hg).intervalIntegrable ..
  have hi₂ : IntervalIntegrable (fun θ ↦ (sin (k * θ) : ℂ) * Complex.I * g θ)
      MeasureTheory.volume (-π) π :=
    ((show Continuous (fun θ ↦ (sin (k * θ) : ℂ) * Complex.I) by fun_prop).mul hg)
      |>.intervalIntegrable (μ := volume) (-π) π
  have hre₁ : (∫ θ in -π..π, (cos (k * θ) : ℂ) * g θ).re =
      ∫ θ in -π..π, (g θ).re * cos (k * θ) := by
    refine (Complex.reCLM.intervalIntegral_comp_comm hi₁).symm.trans ?_
    apply intervalIntegral.integral_congr
    intro θ _
    simp only [Complex.reCLM_apply, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]
    ring
  have him₁ : (∫ θ in -π..π, (cos (k * θ) : ℂ) * g θ).im =
      ∫ θ in -π..π, (g θ).im * cos (k * θ) := by
    refine (Complex.imCLM.intervalIntegral_comp_comm hi₁).symm.trans ?_
    apply intervalIntegral.integral_congr
    intro θ _
    simp only [Complex.imCLM_apply, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]
    ring
  have hre₂ : (∫ θ in -π..π, (sin (k * θ) : ℂ) * Complex.I * g θ).re =
      -(∫ θ in -π..π, (g θ).im * sin (k * θ)) := by
    rw [← intervalIntegral.integral_neg]
    refine (Complex.reCLM.intervalIntegral_comp_comm hi₂).symm.trans ?_
    apply intervalIntegral.integral_congr
    intro θ _
    simp only [Complex.reCLM_apply, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im]
    ring
  have him₂ : (∫ θ in -π..π, (sin (k * θ) : ℂ) * Complex.I * g θ).im =
      ∫ θ in -π..π, (g θ).re * sin (k * θ) := by
    refine (Complex.imCLM.intervalIntegral_comp_comm hi₂).symm.trans ?_
    apply intervalIntegral.integral_congr
    intro θ _
    simp only [Complex.imCLM_apply, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im]
    ring
  have hsub : angularMode q k r - angularMode q (-k) r =
      -(angularMode q (-k) r - angularMode q k r) := (neg_sub _ _).symm
  constructor <;> ext i <;> fin_cases i
  · change π⁻¹ * (∫ θ in -π..π, (g θ).re * cos (k * θ)) = (_ + _ : ℂ).re
    rw [hp, Complex.smul_re, hre₁, smul_eq_mul]
  · change π⁻¹ * (∫ θ in -π..π, (g θ).im * sin (k * θ)) = (_ - _ : ℂ).re
    rw [hsub, hm, Complex.neg_re, Complex.smul_re, hre₂, smul_eq_mul, mul_neg, neg_neg]
  · change π⁻¹ * (∫ θ in -π..π, (g θ).re * sin (k * θ)) = (_ - _ : ℂ).im
    rw [hm, Complex.smul_im, him₂, smul_eq_mul]
  · change π⁻¹ * (∫ θ in -π..π, (g θ).im * cos (k * θ)) = (_ + _ : ℂ).im
    rw [hp, Complex.smul_im, him₁, smul_eq_mul]

private theorem modeZeroCoeff_of_continuous_slice {q : Plane → ℂ} {r : ℝ}
    (hg : Continuous (fun θ ↦ q (polar r θ))) :
    modeZeroCoeff q r = !₂[(angularMode q 0 r).re, (angularMode q 0 r).im] := by
  have hi := hg.intervalIntegrable (μ := volume) (-π) π
  have hre : (∫ θ in -π..π, q (polar r θ)).re = ∫ θ in -π..π, (q (polar r θ)).re :=
    (Complex.reCLM.intervalIntegral_comp_comm hi).symm
  have him : (∫ θ in -π..π, q (polar r θ)).im = ∫ θ in -π..π, (q (polar r θ)).im :=
    (Complex.imCLM.intervalIntegral_comp_comm hi).symm
  have h : angularMode q 0 r = (2 * π)⁻¹ • ∫ θ in -π..π, q (polar r θ) := by
    simp [angularMode, fourierCoeffOn_eq_integral_frequency, frequency]
  ext i
  fin_cases i
  · simp only [modeZeroCoeff, h, Complex.smul_re, hre]
    rfl
  · simp only [modeZeroCoeff, h, Complex.smul_im, him]
    rfl

/-- The real coefficients of mode `k ≥ 1` in terms of the complex modes `q̂_{±k}`:
type 1 is `(Re(q̂_k + q̂_{−k}), Re(q̂_k − q̂_{−k}))` and type 2 is
`(Im(q̂_{−k} − q̂_k), Im(q̂_k + q̂_{−k}))`. -/
theorem modeCoeff_eq_angularMode {q : EuclideanSpace ℝ (Fin 2) → ℂ} {r : ℝ} (hr : 0 < r)
    (hq : ContinuousOn q (sphere 0 r)) {k : ℕ} (hk : 1 ≤ k) :
    modeCoeff q k .one r =
        !₂[(angularMode q k r + angularMode q (-k) r).re,
          (angularMode q k r - angularMode q (-k) r).re] ∧
      modeCoeff q k .two r =
        !₂[(angularMode q (-k) r - angularMode q k r).im,
          (angularMode q k r + angularMode q (-k) r).im] := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
  exact modeCoeff_of_continuous_slice (ContinuousOn.continuous_comp_polar hr hq) (1 + m)

/-- The mode-`0` coefficients are the real and imaginary parts of `q̂_0`. -/
theorem modeZeroCoeff_eq_angularMode {q : EuclideanSpace ℝ (Fin 2) → ℂ} {r : ℝ} (hr : 0 < r)
    (hq : ContinuousOn q (sphere 0 r)) :
    modeZeroCoeff q r = !₂[(angularMode q 0 r).re, (angularMode q 0 r).im] :=
  modeZeroCoeff_of_continuous_slice (ContinuousOn.continuous_comp_polar hr hq)

/-- The normalized integral of two opposite-sign frequencies is their orthogonality relation. -/
private theorem integral_frequencies (j n : ℤ) :
    (2 * π)⁻¹ • (∫ θ in -π..π, frequency (-n) θ * frequency j θ) =
      if n = j then (1 : ℂ) else 0 := by
  let : Fact (0 < 2 * π) := ⟨two_pi_pos⟩
  have h := congrFun (AddCircle.fourierCoeff_fourier (T := 2 * π) j) n
  rw [AddCircle.fourierCoeff_eq_intervalIntegral _ _ (-π), show -π + 2 * π = π by ring] at h
  simpa only [one_div, ← frequency_eq_fourier, smul_eq_mul, Pi.single_apply, eq_comm] using h

/-- The Fourier coefficient of a linear combination of two frequencies. -/
private theorem coeff_two_frequencies (a b : ℂ) (j k n : ℤ) :
    AddCircle.fourierCoeffOn (neg_lt_self pi_pos)
        (fun θ ↦ a * frequency j θ + b * frequency k θ) n =
      (if n = j then a else 0) + (if n = k then b else 0) := by
  have hi (c : ℂ) (m : ℤ) : IntervalIntegrable
      (fun θ ↦ c * (frequency (-n) θ * frequency m θ)) volume (-π) π :=
    (continuous_const.mul ((continuous_frequency _).mul (continuous_frequency _)))
      |>.intervalIntegrable (-π) π
  rw [fourierCoeffOn_eq_integral_frequency]
  have he (θ : ℝ) : frequency (-n) θ * (a * frequency j θ + b * frequency k θ) =
      a * (frequency (-n) θ * frequency j θ) + b * (frequency (-n) θ * frequency k θ) := by ring
  simp_rw [he, intervalIntegral.integral_add (hi a j) (hi b k), smul_add,
    intervalIntegral.integral_const_mul, ← mul_smul_comm, integral_frequencies]
  split <;> split <;> simp

private def positiveAmplitude (l : ModeType) (v : Plane) : ℂ :=
  match l with
  | .one => ((v 0 + v 1) / 2 : ℝ)
  | .two => ((v 1 - v 0) / 2 : ℝ) * Complex.I

private def negativeAmplitude (l : ModeType) (v : Plane) : ℂ :=
  match l with
  | .one => ((v 0 - v 1) / 2 : ℝ)
  | .two => ((v 0 + v 1) / 2 : ℝ) * Complex.I

/-- A real mode profile has exactly the two opposite exponential frequencies. -/
private theorem modeProfile_eq_frequencies (k : ℕ) (l : ModeType) (v : Plane) (θ : ℝ) :
    modeProfile k l v θ =
      positiveAmplitude l v * frequency k θ + negativeAmplitude l v * frequency (-k) θ := by
  rw [frequency_nat, frequency_neg_nat]
  cases l <;> apply Complex.ext <;>
    simp [positiveAmplitude, negativeAmplitude, modeProfile, Complex.mul_re, Complex.mul_im] <;>
    ring

/-- The complex modes of a single mode `k ≥ 1`: for type 1, `q̂_k = (v₁ + v₂)/2` and
`q̂_{−k} = (v₁ − v₂)/2`; for type 2, `q̂_k = i(v₂ − v₁)/2` and `q̂_{−k} = i(v₁ + v₂)/2`; all other
modes vanish. -/
theorem angularMode_modeProfile {q : EuclideanSpace ℝ (Fin 2) → ℂ} {r : ℝ} {k : ℕ} (hk : 1 ≤ k)
    {l : ModeType} {v : EuclideanSpace ℝ (Fin 2)} (hq : ∀ θ, q (polar r θ) = modeProfile k l v θ)
    (j : ℤ) :
    angularMode q j r =
      if j = k then
        (match l with
          | .one => ((v 0 + v 1) / 2 : ℝ)
          | .two => ((v 1 - v 0) / 2 : ℝ) * Complex.I)
      else if j = -k then
        (match l with
          | .one => ((v 0 - v 1) / 2 : ℝ)
          | .two => ((v 0 + v 1) / 2 : ℝ) * Complex.I)
      else 0 := by
  have he : (fun θ ↦ q (polar r θ)) = fun θ ↦
      positiveAmplitude l v * frequency k θ + negativeAmplitude l v * frequency (-k) θ :=
    funext fun θ ↦ (hq θ).trans (modeProfile_eq_frequencies k l v θ)
  rw [angularMode, he, coeff_two_frequencies]
  by_cases h : j = (k : ℤ)
  · have hn : (k : ℤ) ≠ -(k : ℤ) := by omega
    cases l <;> simp only [h, ite_eq_right hn, add_zero, positiveAmplitude]
  · cases l <;> simp [h, negativeAmplitude]

/-- The real coefficients of a single mode `k ≥ 1` of type `l` with coefficients `v`: `v` in mode
`k` and type `l`, and `0` in every other mode and type, including mode `0`. -/
theorem modeCoeff_modeProfile {q : EuclideanSpace ℝ (Fin 2) → ℂ} {r : ℝ} {k : ℕ} (hk : 1 ≤ k)
    {l : ModeType} {v : EuclideanSpace ℝ (Fin 2)} (hq : ∀ θ, q (polar r θ) = modeProfile k l v θ) :
    (∀ k' : ℕ, 1 ≤ k' → ∀ l' : ModeType,
      modeCoeff q k' l' r = if k' = k ∧ l' = l then v else 0) ∧ modeZeroCoeff q r = 0 := by
  have hg : Continuous (fun θ ↦ q (polar r θ)) := by
    simp_rw [hq, modeProfile_eq_frequencies]
    exact (continuous_const.mul (continuous_frequency _)).add
      (continuous_const.mul (continuous_frequency _))
  have hneg : -(k : ℤ) ≠ (k : ℤ) := by omega
  have hzero : angularMode q 0 r = 0 := by
    rw [angularMode_modeProfile hk hq]
    simp [show (0 : ℤ) ≠ (k : ℤ) by omega, show (0 : ℤ) ≠ -(k : ℤ) by omega]
  constructor
  · intro k' hk' l'
    have hm := modeCoeff_of_continuous_slice hg k'
    by_cases hkk : k' = k
    · subst k'
      have hplus := angularMode_modeProfile hk hq (k : ℤ)
      have hminus := angularMode_modeProfile hk hq (-(k : ℤ))
      simp only [ite_eq_right hneg] at hminus
      cases l <;> cases l' <;> (first | rw [hm.1] | rw [hm.2]) <;>
        simp only [hplus, hminus] <;> ext i <;> fin_cases i <;> simp <;> ring
    · have hplus : angularMode q k' r = 0 := by
        rw [angularMode_modeProfile hk hq]
        simp [show (k' : ℤ) ≠ (k : ℤ) by omega, show (k' : ℤ) ≠ -(k : ℤ) by omega]
      have hminus : angularMode q (-k') r = 0 := by
        rw [angularMode_modeProfile hk hq]
        simp [show -(k' : ℤ) ≠ (k : ℤ) by omega, show -(k' : ℤ) ≠ -(k : ℤ) by omega]
      cases l' <;> (first | rw [hm.1] | rw [hm.2]) <;>
        simp [hkk, hplus, hminus]
  · rw [modeZeroCoeff_of_continuous_slice hg, hzero]
    ext i
    fin_cases i <;> rfl

/-- The modes of a function continuous on an annulus are continuous in the radius. -/
theorem continuousOn_angularMode {q : EuclideanSpace ℝ (Fin 2) → ℂ} {r₁ r₂ : ℝ} (hr₁ : 0 ≤ r₁)
    (hq : ContinuousOn q {x | r₁ < ‖x‖ ∧ ‖x‖ < r₂}) (j : ℤ) :
    ContinuousOn (angularMode q j) (Ioo r₁ r₂) := by
  let S := Ioo r₁ r₂
  let p (z : S × ℝ) := polar z.1 z.2
  have hp : Continuous p :=
    EuclideanSpace.continuous_polar.comp
      ((continuous_subtypeVal.comp continuous_fst).prodMk continuous_snd)
  have hmem (z : S × ℝ) : p z ∈ {x | r₁ < ‖x‖ ∧ ‖x‖ < r₂} := by
    have hz : 0 < (z.1 : ℝ) := hr₁.trans_lt z.1.2.1
    change r₁ < ‖polar z.1 z.2‖ ∧ ‖polar z.1 z.2‖ < r₂
    rw [EuclideanSpace.norm_polar, abs_of_pos hz]
    exact z.1.2
  have hcont : Continuous (fun z : S × ℝ ↦ frequency (-j) z.2 * q (p z)) :=
    ((continuous_frequency _).comp continuous_snd).mul (hq.comp_continuous hp hmem)
  have hI := intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (μ := volume) (f := fun (r : S) θ ↦ frequency (-j) θ * q (polar r θ)) hcont (-π) π
  apply continuousOn_iff_continuous_domRestrict.mpr
  have he : S.domRestrict (angularMode q j) = fun r : S ↦
      (2 * π)⁻¹ • ∫ θ in -π..π, frequency (-j) θ * q (polar r θ) :=
    funext fun _ ↦ fourierCoeffOn_eq_integral_frequency _ _
  rw [he]
  exact hI.const_smul ((2 * π)⁻¹ : ℝ)

/-- **Fourier uniqueness on a circle** (blueprint F5): a function continuous on the circle of
radius `r > 0` whose complex modes at `r` all vanish is zero on that circle. -/
theorem eq_zero_of_angularMode_eq_zero {q : EuclideanSpace ℝ (Fin 2) → ℂ} {r : ℝ} (hr : 0 < r)
    (hq : ContinuousOn q (sphere 0 r)) (h : ∀ j : ℤ, angularMode q j r = 0) :
    ∀ x ∈ sphere (0 : EuclideanSpace ℝ (Fin 2)) r, q x = 0 := by
  have hp : Function.Periodic (fun θ ↦ q (polar r θ)) (2 * π) := by
    intro θ
    simp only [polar, cos_add_two_pi, sin_add_two_pi]
  have hzero := eq_zero_of_fourierCoeffOn_eq_zero (ContinuousOn.continuous_comp_polar hr hq) hp h
  intro x hx
  let e := Complex.orthonormalBasisOneI.repr
  let z := e.symm x
  have hnorm : ‖z‖ = r := e.symm.norm_map x |>.trans (by simpa using hx)
  have hz : e z = x := e.apply_symm_apply x
  have he : polar r (Complex.arg z) = e z := by
    ext i
    change (polar r (Complex.arg z)).ofLp i = (Complex.orthonormalBasisOneI.repr z).ofLp i
    rw [Complex.orthonormalBasisOneI_repr_apply, ← hnorm]
    fin_cases i
    · exact Complex.norm_mul_cos_arg z
    · exact Complex.norm_mul_sin_arg z
  rw [← hz, ← he]
  exact congrFun hzero (Complex.arg z)

/-- **Fourier uniqueness on a circle, real form** (blueprint F5): if the mode-`0` coefficients and
the coefficients of every mode `k ≥ 1` and type vanish at `r > 0`, then `q = 0` on that circle. -/
theorem eq_zero_of_modeCoeff_eq_zero {q : EuclideanSpace ℝ (Fin 2) → ℂ} {r : ℝ} (hr : 0 < r)
    (hq : ContinuousOn q (sphere 0 r)) (h₀ : modeZeroCoeff q r = 0)
    (h : ∀ k : ℕ, 1 ≤ k → ∀ l : ModeType, modeCoeff q k l r = 0) :
    ∀ x ∈ sphere (0 : EuclideanSpace ℝ (Fin 2)) r, q x = 0 := by
  apply eq_zero_of_angularMode_eq_zero hr hq
  have hzero : angularMode q 0 r = 0 := by
    have he := (modeZeroCoeff_eq_angularMode hr hq).symm.trans h₀
    apply Complex.ext
    · exact congrArg (fun v : Plane ↦ v 0) he
    · exact congrArg (fun v : Plane ↦ v 1) he
  have hpair (k : ℕ) (hk : 1 ≤ k) :
      angularMode q k r = 0 ∧ angularMode q (-k) r = 0 := by
    obtain ⟨h₁, h₂⟩ := modeCoeff_eq_angularMode hr hq hk
    have ha := h₁.symm.trans (h k hk .one)
    have hb := h₂.symm.trans (h k hk .two)
    have hre₁ : (angularMode q k r + angularMode q (-k) r).re = 0 :=
      congrArg (fun v : Plane ↦ v 0) ha
    have hre₂ : (angularMode q k r - angularMode q (-k) r).re = 0 :=
      congrArg (fun v : Plane ↦ v 1) ha
    have him₁ : (angularMode q (-k) r - angularMode q k r).im = 0 :=
      congrArg (fun v : Plane ↦ v 0) hb
    have him₂ : (angularMode q k r + angularMode q (-k) r).im = 0 :=
      congrArg (fun v : Plane ↦ v 1) hb
    simp only [Complex.add_re, Complex.sub_re, Complex.add_im, Complex.sub_im] at *
    constructor <;> apply Complex.ext <;>
      simp only [Complex.zero_re, Complex.zero_im] <;> linarith
  intro j
  by_cases hj : j = 0
  · simpa only [hj] using hzero
  · have hk : 1 ≤ j.natAbs := by omega
    have hh := hpair j.natAbs hk
    rcases (show j = (j.natAbs : ℤ) ∨ j = -(j.natAbs : ℤ) by omega) with he | he
    · rw [he]
      exact hh.1
    · rw [he]
      exact hh.2

/-! ### Bounds on the mode coefficients -/

/-- `|π⁻¹ ∫_{−π}^{π} f| ≤ 2M` for `|f| ≤ M`. -/
theorem abs_inv_pi_mul_integral_le {f : ℝ → ℝ} {M : ℝ} (hf : ∀ θ, |f θ| ≤ M) :
    |π⁻¹ * ∫ θ in -π..π, f θ| ≤ 2 * M := by
  have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := -π) (b := π)
    (fun θ _ ↦ (Real.norm_eq_abs (f θ)).symm ▸ hf θ)
  rw [Real.norm_eq_abs, show π - -π = 2 * π by ring, abs_of_pos two_pi_pos] at h
  rw [abs_mul, abs_of_pos (inv_pos.mpr pi_pos)]
  calc π⁻¹ * |∫ θ in -π..π, f θ| ≤ π⁻¹ * (M * (2 * π)) :=
        mul_le_mul_of_nonneg_left h (inv_pos.mpr pi_pos).le
    _ = 2 * M := by field_simp

/-- The mode coefficients at `r` of a function bounded by `M` on the circle of radius `r` are
bounded by `4M`. -/
theorem norm_modeCoeff_le_of_circle {q : EuclideanSpace ℝ (Fin 2) → ℂ} {M r : ℝ}
    (hq : ∀ θ, ‖q (polar r θ)‖ ≤ M)
    (k : ℕ) (l : ModeType) : ‖modeCoeff q k l r‖ ≤ 4 * M := by
  have hre (c : ℝ → ℝ) (hc : ∀ θ, |c θ| ≤ 1) (θ : ℝ) : |(q (polar r θ)).re * c θ| ≤ M := by
    rw [abs_mul]
    nlinarith [Complex.abs_re_le_norm (q (polar r θ)), hq θ, hc θ, abs_nonneg (c θ),
      abs_nonneg (q (polar r θ)).re]
  have him (c : ℝ → ℝ) (hc : ∀ θ, |c θ| ≤ 1) (θ : ℝ) : |(q (polar r θ)).im * c θ| ≤ M := by
    rw [abs_mul]
    nlinarith [Complex.abs_im_le_norm (q (polar r θ)), hq θ, hc θ, abs_nonneg (c θ),
      abs_nonneg (q (polar r θ)).im]
  have hcos : ∀ θ, |cos (k * θ)| ≤ 1 := fun θ ↦ abs_cos_le_one _
  have hsin : ∀ θ, |sin (k * θ)| ≤ 1 := fun θ ↦ abs_sin_le_one _
  refine (EuclideanSpace.norm_le_abs_add_abs _).trans ?_
  cases l
  · have h0 := abs_inv_pi_mul_integral_le (hre _ hcos)
    have h1 := abs_inv_pi_mul_integral_le (him _ hsin)
    simp only [modeCoeff, PiLp.toLp_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    linarith
  · have h0 := abs_inv_pi_mul_integral_le (hre _ hsin)
    have h1 := abs_inv_pi_mul_integral_le (him _ hcos)
    simp only [modeCoeff, PiLp.toLp_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    linarith

/-- The mode coefficients of a function bounded by `M` away from `0` are bounded by `4M`. -/
theorem norm_modeCoeff_le {q : EuclideanSpace ℝ (Fin 2) → ℂ} {M : ℝ}
    (hM : ∀ x : EuclideanSpace ℝ (Fin 2), x ≠ 0 → ‖q x‖ ≤ M)
    (k : ℕ) (l : ModeType) {r : ℝ} (hr : 0 < r) : ‖modeCoeff q k l r‖ ≤ 4 * M :=
  norm_modeCoeff_le_of_circle (fun θ ↦ hM _ (by
    rw [← norm_pos_iff, EuclideanSpace.norm_polar_of_pos hr]
    exact hr)) k l

end GLSolvability
