/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GLSolvability.Infra.Fourier.Reduction
public import GLSolvability.Infra.Fourier.Modes
public import GLSolvability.Preliminaries.Analysis.InnerProductSpace.Laplacian

/-!
# The reduced operator in coefficient form under rescaling

Node D8 of `BLUEPRINT.md`. The decomposition of `reducedOp` in the form used by E6,
its rescaling identity, and continuity and Hölder bounds for the coefficients.

## Main definitions

* `mulI`, `imI`
* `redB`, `redQ`

## Main results

* `reducedOp_eq_sum`
* `reducedOp_comp_smul`
* `norm_redB_sub_le`, `norm_redQ_le`
* `continuousOn_redB`, `continuousOn_redQ`
* `contDiffAt_redB_inv`, `holder_redB_inv`
-/

@[expose] public section

open Set Filter Topology Metric
open scoped Laplacian ContDiff NNReal

noncomputable section

namespace GLSolvability.ReducedOpForm

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

/-- Multiplication by `i`, as a real-linear map of `ℂ`. -/
def mulI : ℂ →L[ℝ] ℂ := ContinuousLinearMap.mul ℝ ℂ Complex.I

/-- The value of the map for multiplication by `i`. -/
@[simp] theorem mulI_apply (z : ℂ) : mulI z = Complex.I * z := rfl

/-- `z ↦ i Im z`, as a real-linear map of `ℂ`. -/
def imI : ℂ →L[ℝ] ℂ := mulI ∘L Complex.ofRealCLM ∘L Complex.imCLM

/-- The value of `z ↦ i Im z`. -/
@[simp] theorem imI_apply (z : ℂ) : imI z = Complex.I * (z.im : ℂ) := rfl

/-- The first-order coefficient `Bⱼ` of `reducedOp β γ` in E6's form. -/
def redB (β : ℝ → ℝ) (j : Fin 2) (y : ℝ²) : ℂ →L[ℝ] ℂ :=
  (2 * β ‖y‖ * (‖y‖⁻¹ * y j)) • ContinuousLinearMap.id ℝ ℂ +
    (2 * (‖y‖ ^ 2)⁻¹ * (!₂[-y 1, y 0] : ℝ²) j) • mulI

/-- The zeroth-order coefficient `Q` of `reducedOp β γ` in E6's form. -/
def redQ (γ : ℝ → ℝ) (y : ℝ²) : ℂ →L[ℝ] ℂ :=
  (-2 * γ ‖y‖) • imI

/-- Evaluate a real-linear map on a vector using its two coordinate directions. -/
theorem fderiv_decomp (D : ℝ² →L[ℝ] ℂ) (v : ℝ²) :
    D v = v 0 • D (EuclideanSpace.single 0 1) + v 1 • D (EuclideanSpace.single 1 1) := by
  rw [← map_smul, ← map_smul, ← map_add]
  congr 1
  ext i
  fin_cases i <;> simp

/-- **`reducedOp` in E6's form**: an identity, for every `q` and `y`. -/
theorem reducedOp_eq_sum (β γ : ℝ → ℝ) (q : ℝ² → ℂ) (y : ℝ²) :
    reducedOp β γ q y = Δ q y +
      ∑ j, redB β j y (fderiv ℝ q y (EuclideanSpace.single j 1)) + redQ γ y (q y) := by
  simp only [reducedOp, radialDeriv, angularDeriv, Fin.sum_univ_two, redB, redQ]
  rw [fderiv_decomp (fderiv ℝ q y) (‖y‖⁻¹ • y), fderiv_decomp (fderiv ℝ q y) !₂[-y 1, y 0]]
  simp only [FunLike.coe_add, FunLike.coe_smul, Pi.add_apply,
    Pi.smul_apply, ContinuousLinearMap.id_apply, mulI_apply, imI_apply, Complex.real_smul,
    PiLp.smul_apply, smul_eq_mul]
  simp
  ring

/-- **Rescaling** `q(y) = ψ(c y)`, `c > 0`:
`reducedOp (c β(c ·)) (c² γ(c ·)) q (y) = c² reducedOp β γ ψ (c y)`. -/
theorem reducedOp_comp_smul (β γ : ℝ → ℝ) (ψ : ℝ² → ℂ) {c : ℝ} (hc : 0 < c) (y : ℝ²) :
    reducedOp (fun r ↦ c * β (c * r)) (fun r ↦ c ^ 2 * γ (c * r)) (fun z ↦ ψ (c • z)) y =
      ((c ^ 2 : ℝ) : ℂ) * reducedOp β γ ψ (c • y) := by
  have hlap : Δ (fun z ↦ ψ (c • z)) y = (c ^ 2) • Δ ψ (c • y) := by
    simpa using laplacian_comp_add_smul ψ 0 c y
  let e : ℝ² ≃L[ℝ] ℝ² := ContinuousLinearEquiv.smulLeft (Units.mk0 c hc.ne')
  have hD (v : ℝ²) : fderiv ℝ (fun z ↦ ψ (c • z)) y v = c • fderiv ℝ ψ (c • y) v := by
    have h := e.comp_right_fderiv (f := ψ) (x := y)
    have he : (fun z ↦ ψ (c • z)) = ψ ∘ e := rfl
    rw [he, h]
    change fderiv ℝ ψ (c • y) (c • v) = _
    rw [map_smul]
  have hn : ‖c • y‖ = c * ‖y‖ := by rw [norm_smul, Real.norm_of_nonneg hc.le]
  have hrad : (c * ‖y‖)⁻¹ • (c • y) = ‖y‖⁻¹ • y := by
    rw [smul_smul, mul_inv_rev, mul_assoc, inv_mul_cancel₀ hc.ne', mul_one]
  have hang : (!₂[-(c • y) 1, (c • y) 0] : ℝ²) = c • !₂[-y 1, y 0] := by
    ext i
    fin_cases i <;> simp
  have hc0 : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc.ne'
  rw [reducedOp, reducedOp, radialDeriv, radialDeriv, angularDeriv, angularDeriv, hang, hlap,
    hD, hD, hn, hrad]
  simp only [map_smul, Complex.real_smul]
  rw [mul_pow, mul_inv]
  push_cast
  field_simp

/-- `|‖y‖⁻¹ yⱼ| ≤ 1`. -/
theorem abs_inv_norm_mul_apply_le (y : ℝ²) (j : Fin 2) : |‖y‖⁻¹ * y j| ≤ 1 := by
  have h := PiLp.norm_apply_le y j
  rw [Real.norm_eq_abs] at h
  rcases eq_or_ne y 0 with rfl | hy
  · simp
  have hy' : 0 < ‖y‖ := norm_pos_iff.mpr hy
  rw [abs_mul, abs_inv, abs_norm, inv_mul_le_iff₀ hy', mul_one]
  exact h

/-- `‖Bⱼ(β) − Bⱼ(β')‖ ≤ 2 |β(|y|) − β'(|y|)|`. -/
theorem norm_redB_sub_le (β β' : ℝ → ℝ) (j : Fin 2) (y : ℝ²) :
    ‖redB β j y - redB β' j y‖ ≤ 2 * |β ‖y‖ - β' ‖y‖| := by
  have he : redB β j y - redB β' j y =
      (2 * (β ‖y‖ - β' ‖y‖) * (‖y‖⁻¹ * y j)) • ContinuousLinearMap.id ℝ ℂ := by
    ext z
    simp only [redB]
    simp
    ring
  rw [he, norm_smul, Real.norm_eq_abs, abs_mul, abs_mul, abs_two]
  have h1 := abs_inv_norm_mul_apply_le y j
  have h2 : ‖ContinuousLinearMap.id ℝ ℂ‖ ≤ 1 := ContinuousLinearMap.norm_id_le
  have h3 : 0 ≤ 2 * |β ‖y‖ - β' ‖y‖| := by positivity
  calc 2 * |β ‖y‖ - β' ‖y‖| * |‖y‖⁻¹ * y j| * ‖ContinuousLinearMap.id ℝ ℂ‖
      ≤ 2 * |β ‖y‖ - β' ‖y‖| * 1 * 1 := by gcongr
    _ = 2 * |β ‖y‖ - β' ‖y‖| := by ring

/-- `‖Q(γ)(y)‖ ≤ 2 |γ(|y|)|`. -/
theorem norm_redQ_le (γ : ℝ → ℝ) (y : ℝ²) : ‖redQ γ y‖ ≤ 2 * |γ ‖y‖| := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun z ↦ ?_
  simp only [redQ, FunLike.coe_smul, Pi.smul_apply, imI_apply, norm_smul, norm_mul,
    Complex.norm_I, Complex.norm_real, Real.norm_eq_abs, one_mul]
  have h2 : |(-2 : ℝ)| = 2 := by norm_num
  rw [h2]
  have := Complex.abs_im_le_norm z
  have h0 : 0 ≤ 2 * |γ ‖y‖| := by positivity
  nlinarith [mul_le_mul_of_nonneg_left this h0]

/-- `Q(0) = 0`. -/
@[simp] theorem redQ_zero (y : ℝ²) : redQ 0 y = 0 := by
  rw [redQ, Pi.zero_apply, mul_zero]
  exact zero_smul ℝ imI

/-- `Bⱼ(β)` is continuous off the origin when `β` is continuous on `(0, ∞)`. -/
theorem continuousOn_redB {β : ℝ → ℝ} (hβ : ContinuousOn β (Ioi 0)) (j : Fin 2) :
    ContinuousOn (redB β j) {0}ᶜ := by
  have hn : ContinuousOn (fun y : ℝ² ↦ ‖y‖) {0}ᶜ := continuous_norm.continuousOn
  have hn0 : ∀ y ∈ ({0}ᶜ : Set ℝ²), ‖y‖ ≠ 0 := fun y hy ↦ norm_ne_zero_iff.mpr hy
  have hβn : ContinuousOn (fun y : ℝ² ↦ β ‖y‖) {0}ᶜ :=
    hβ.comp hn fun y hy ↦ norm_pos_iff.mpr hy
  have hj : Continuous (fun y : ℝ² ↦ y j) := by fun_prop
  have ha : Continuous (fun y : ℝ² ↦ (!₂[-y 1, y 0] : ℝ²) j) := by
    fin_cases j <;> simp <;> fun_prop
  have h1 : ContinuousOn (fun y : ℝ² ↦ 2 * β ‖y‖ * (‖y‖⁻¹ * y j)) {0}ᶜ :=
    (continuousOn_const.mul hβn).mul ((hn.inv₀ hn0).mul hj.continuousOn)
  have h2 : ContinuousOn (fun y : ℝ² ↦ 2 * (‖y‖ ^ 2)⁻¹ * (!₂[-y 1, y 0] : ℝ²) j) {0}ᶜ :=
    (continuousOn_const.mul ((hn.pow 2).inv₀ fun y hy ↦ pow_ne_zero 2 (hn0 y hy))).mul
      ha.continuousOn
  exact fun y hy ↦ ((h1 y hy).smul continuousWithinAt_const).add
    ((h2 y hy).smul continuousWithinAt_const)

/-- `Q(γ)` is continuous off the origin when `γ` is continuous on `(0, ∞)`. -/
theorem continuousOn_redQ {γ : ℝ → ℝ} (hγ : ContinuousOn γ (Ioi 0)) :
    ContinuousOn (redQ γ) {0}ᶜ := by
  have hγn : ContinuousOn (fun y : ℝ² ↦ γ ‖y‖) {0}ᶜ :=
    hγ.comp continuous_norm.continuousOn fun y hy ↦ norm_pos_iff.mpr hy
  exact fun y hy ↦ ((continuousOn_const.mul hγn) y hy).smul continuousWithinAt_const

/-- The model coefficients `Bⱼ(1/r)` are smooth off the origin. -/
theorem contDiffAt_redB_inv (j : Fin 2) {y : ℝ²} (hy : y ≠ 0) :
    ContDiffAt ℝ 1 (redB (fun r ↦ r⁻¹) j) y := by
  have hn : ContDiffAt ℝ 1 (fun y : ℝ² ↦ ‖y‖) y := contDiffAt_norm ℝ hy
  have hn0 : ‖y‖ ≠ 0 := norm_ne_zero_iff.mpr hy
  have hinv : ContDiffAt ℝ 1 (fun y : ℝ² ↦ ‖y‖⁻¹) y := hn.inv hn0
  have hinv2 : ContDiffAt ℝ 1 (fun y : ℝ² ↦ (‖y‖ ^ 2)⁻¹) y := (hn.pow 2).inv (pow_ne_zero 2 hn0)
  have hj : ContDiffAt ℝ 1 (fun y : ℝ² ↦ y j) y := by
    have : ContDiff ℝ 1 (fun y : ℝ² ↦ y j) := by fun_prop
    exact this.contDiffAt
  have ha : ContDiffAt ℝ 1 (fun y : ℝ² ↦ (!₂[-y 1, y 0] : ℝ²) j) y := by
    have : ContDiff ℝ 1 (fun y : ℝ² ↦ (!₂[-y 1, y 0] : ℝ²) j) := by
      fin_cases j <;> simp <;> fun_prop
    exact this.contDiffAt
  unfold redB
  exact (((contDiffAt_const.mul hinv).mul (hinv.mul hj)).smul contDiffAt_const).add
    (((contDiffAt_const.mul hinv2).mul ha).smul contDiffAt_const)

/-- The model coefficients are Hölder (exponent `1`) near each point off the origin. -/
theorem holder_redB_inv (j : Fin 2) {y : ℝ²} (hy : y ≠ 0) :
    ∃ U ∈ 𝓝 y, ∃ C β : ℝ≥0, 0 < β ∧ HolderOnWith C β (redB (fun r ↦ r⁻¹) j) U := by
  obtain ⟨K, t, ht, hL⟩ := (contDiffAt_redB_inv j hy).exists_lipschitzOnWith
  exact ⟨t, ht, K, 1, one_pos, hL.holderOnWith⟩

/-- Constant functions are Hölder. -/
theorem holder_const {X : Type*} [NormedAddCommGroup X] (c : X) (y : ℝ²) :
    ∃ U ∈ 𝓝 y, ∃ C β : ℝ≥0, 0 < β ∧ HolderOnWith C β (fun _ : ℝ² ↦ c) U :=
  ⟨univ, univ_mem, 0, 1, one_pos, (LipschitzWith.const c).lipschitzOnWith.holderOnWith⟩

end GLSolvability.ReducedOpForm
