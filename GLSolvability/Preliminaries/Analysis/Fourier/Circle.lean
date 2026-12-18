/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.Fourier.AddCircle
public import Mathlib.Analysis.Normed.Group.Bounded

/-!
# Fourier coefficients of periodic functions on the circle

Node M4 of `BLUEPRINT.md`. The angular Fourier modes of the paper are the coefficients
`AddCircle.fourierCoeffOn (neg_lt_self pi_pos) f n = (2π)⁻¹ ∫_{-π}^{π} e^{-inθ} f(θ) dθ` of a
`2π`-periodic function `f : ℝ → ℂ` (blueprint, global invariant 4). This file proves:

1. a continuous `2π`-periodic function whose coefficients all vanish is zero;
2. the coefficients of the derivative of a `C¹` periodic function are `i n f̂ₙ`;
3. for `q` jointly `C¹` on `(a, b) × ℝ`, the coefficients of `q r` are differentiable in `r`, with
   derivative the coefficients of `∂_r q` (applying this twice gives the `C²` statement of the
   blueprint).

## Main results

* `eq_zero_of_fourierCoeffOn_eq_zero`
* `fourierCoeffOn_deriv`
* `hasDerivAt_fourierCoeffOn_of_contDiffOn`
-/

@[expose] public section

open Real Set MeasureTheory Filter Topology

/-- **Uniqueness of Fourier coefficients** (blueprint M4 (i)): a continuous `2π`-periodic function
whose Fourier coefficients on `[-π, π]` all vanish is zero. -/
theorem eq_zero_of_fourierCoeffOn_eq_zero {f : ℝ → ℂ} (hf : Continuous f)
    (hper : Function.Periodic f (2 * π))
    (h : ∀ n : ℤ, AddCircle.fourierCoeffOn (neg_lt_self pi_pos) f n = 0) : f = 0 := by
  let T := π - (-π)
  let : Fact (0 < T) := ⟨sub_pos.mpr (neg_lt_self pi_pos)⟩
  have hp : Function.Periodic f T := by
    convert hper using 1
    dsimp [T]
    ring
  let F : C(AddCircle T, ℂ) :=
    ⟨AddCircle.liftIoc T (-π) f, AddCircle.liftIoc_continuous (hp (-π)).symm hf.continuousOn⟩
  have hF (n : ℤ) : AddCircle.fourierCoeff F n = 0 := h n
  have hsum : HasSum (fun _ : ℤ => (0 : C(AddCircle T, ℂ))) F := by
    have hs : Summable (AddCircle.fourierCoeff F) := by
      rw [show AddCircle.fourierCoeff F = fun _ => 0 from funext hF]
      exact summable_zero
    simpa only [hF, zero_smul] using AddCircle.hasSum_fourier_series_of_summable hs
  have hzero : F = 0 := hsum.unique hasSum_zero
  have hlift : (F : AddCircle T → ℂ) = hp.lift := by
    rw [← eqOn_univ, ← AddCircle.coe_image_Ioc_eq T (-π)]
    rintro z ⟨x, hx, rfl⟩
    exact (AddCircle.liftIoc_coe_apply hx).trans (hp.lift_coe x).symm
  funext x
  rw [← hp.lift_coe x, ← hlift, hzero]
  rfl

/-- **Coefficients of a derivative** (blueprint M4 (ii)): for a `2π`-periodic `f` with continuous
derivative `f'`, the coefficients of `f'` are `i n f̂ₙ`. -/
theorem fourierCoeffOn_deriv {f f' : ℝ → ℂ} (hf : ∀ x, HasDerivAt f (f' x) x)
    (hf' : Continuous f') (hper : Function.Periodic f (2 * π)) (n : ℤ) :
    AddCircle.fourierCoeffOn (neg_lt_self pi_pos) f' n =
      (n * Complex.I) * AddCircle.fourierCoeffOn (neg_lt_self pi_pos) f n := by
  have hend : f π = f (-π) := by
    convert hper (-π) using 1
    congr 1
    ring
  by_cases hn : n = 0
  · subst n
    rw [AddCircle.fourierCoeffOn_eq_integral]
    simp only [neg_zero, AddCircle.fourier_zero, one_smul, Int.cast_zero, zero_mul]
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hf x)
      (hf'.intervalIntegrable _ _), hend, sub_self, smul_zero]
  · have he := AddCircle.fourierCoeffOn_of_hasDerivAt (neg_lt_self pi_pos) hn
      (fun x _ => hf x) (hf'.intervalIntegrable (-π) π)
    rw [hend, sub_self, mul_zero, zero_sub, one_div, ← div_eq_inv_mul] at he
    have hπ : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr pi_pos.ne'
    have hn' : (n : ℂ) ≠ 0 := Int.cast_ne_zero.mpr hn
    have hd : (-2 * (π : ℂ) * Complex.I * n) ≠ 0 :=
      mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hπ) Complex.I_ne_zero) hn'
    rw [eq_div_iff hd] at he
    push_cast at he
    apply mul_left_cancel₀ (show (-2 * (π : ℂ)) ≠ 0 from mul_ne_zero (by norm_num) hπ)
    linear_combination -he

/-- **Differentiating coefficients in a parameter** (blueprint M4 (iii)): if `q` is `C¹` on
`(a, b) × ℝ`, then `r ↦ q̂ₙ(r)` is differentiable on `(a, b)`, with derivative the coefficient of
`∂_r q`. -/
theorem hasDerivAt_fourierCoeffOn_of_contDiffOn {q : ℝ → ℝ → ℂ} {a b r : ℝ} (hr : r ∈ Ioo a b)
    (hq : ContDiffOn ℝ 1 (Function.uncurry q) (Ioo a b ×ˢ univ)) (n : ℤ) :
    HasDerivAt (fun s ↦ AddCircle.fourierCoeffOn (neg_lt_self pi_pos) (q s) n)
      (AddCircle.fourierCoeffOn (neg_lt_self pi_pos) (fun θ ↦ deriv (fun s ↦ q s θ) r) n) r := by
  let S : Set (ℝ × ℝ) := Ioo a b ×ˢ univ
  have hS : IsOpen S := isOpen_Ioo.prod isOpen_univ
  let D (p : ℝ × ℝ) := fderiv ℝ (Function.uncurry q) p (1, 0)
  have hD : ContinuousOn D S :=
    (hq.continuousOn_fderiv_of_isOpen hS le_rfl).clm_apply continuousOn_const
  have hd (s : ℝ) (hs : s ∈ Ioo a b) (θ : ℝ) :
      HasDerivAt (fun t => q t θ) (D (s, θ)) s := by
    have hc := hq.contDiffAt (hS.mem_nhds (show (s, θ) ∈ S from ⟨hs, mem_univ θ⟩))
    have hline : HasDerivAt (fun t : ℝ => (t, θ)) ((1, 0) : ℝ × ℝ) s :=
      HasDerivAt.prodMk (hasDerivAt_id s) (hasDerivAt_const s θ)
    exact (hc.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt s hline
  let J := Icc ((a + r) / 2) ((r + b) / 2)
  have hJ : J ∈ 𝓝 r := Icc_mem_nhds (by linarith [hr.1]) (by linarith [hr.2])
  have hsub : J ⊆ Ioo a b := by
    intro s hs
    exact ⟨by linarith [hr.1, hs.1], by linarith [hr.2, hs.2]⟩
  have hrJ : r ∈ J := mem_of_mem_nhds hJ
  obtain ⟨B, hB⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn
    (hD.mono (show J ×ˢ Icc (-π) π ⊆ S from fun _ hp => ⟨hsub hp.1, mem_univ _⟩))
  let K (θ : ℝ) := AddCircle.fourier (-n) (θ : AddCircle (π - (-π)))
  have hK : Continuous K :=
    (AddCircle.fourier (-n)).continuous.comp (AddCircle.continuous_mk' _)
  have hslice (s : ℝ) (hs : s ∈ Ioo a b) :
      Continuous (fun θ => K θ • q s θ) := by
    apply hK.smul
    exact hq.continuousOn.comp_continuous (continuous_const.prodMk continuous_id)
      (fun θ => ⟨hs, mem_univ θ⟩)
  have hsliceD : Continuous (fun θ => K θ • D (r, θ)) :=
    hK.smul (hD.comp_continuous (continuous_const.prodMk continuous_id)
      (fun θ => ⟨hr, mem_univ θ⟩))
  have hθ : -π ≤ π := (neg_lt_self pi_pos).le
  have hi := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume) (a := -π) (b := π) (F := fun s θ => K θ • q s θ)
    (F' := fun s θ => K θ • D (s, θ)) (bound := fun _ => B) hJ
    (by filter_upwards [hJ] with s hs using (hslice s (hsub hs)).aestronglyMeasurable)
    ((hslice r hr).intervalIntegrable _ _) hsliceD.aestronglyMeasurable
    (ae_of_all _ fun θ hθ' s hs => by
      rw [uIoc_of_le hθ] at hθ'
      rw [norm_smul, show ‖K θ‖ = 1 from Circle.norm_coe _, one_mul]
      exact hB (s, θ) ⟨hs, Ioc_subset_Icc_self hθ'⟩)
    (intervalIntegrable_const)
    (ae_of_all _ fun θ _ s hs => (hd s (hsub hs) θ).const_smul (K θ))
  simp_rw [AddCircle.fourierCoeffOn_eq_integral]
  have hpartial (θ : ℝ) : deriv (fun s => q s θ) r = D (r, θ) := (hd r hr θ).deriv
  simp_rw [hpartial]
  exact hi.2.const_smul (1 / (π - (-π)))
