/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
import GLSolvability.Infra.Profile.Bootstrap
import GLSolvability.Infra.Profile.Origin
import GLSolvability.Infra.Setup.Vortex
import GLSolvability.Mathlib.Analysis.InnerProductSpace.Laplacian
import GLSolvability.Mathlib.Analysis.InnerProductSpace.LaplacianPolar

/-!
# Smoothness of the vortex and the vortex equation

Node V10 of `BLUEPRINT.md` ((P5) of the note). For a profile `w`, the vortex
`W = vortex w` is `C^∞` on `ℝ²` and solves `ΔW + (1 − |W|²) W = 0` on `ℝ²`.

* Away from `0`, `W(x) = (w(|x|)/|x|)(x₁ + i x₂)` with `w` smooth on `(0, ∞)` (V16) and `|·|`
  smooth off `0`.
* Near `0`, V8 gives `w(r) = r a(r²)` on `[0, √δ)` with `a` smooth on `(−δ, δ)`, so
  `W(x) = a(|x|²)(x₁ + i x₂)` for `|x| < √δ` (both sides vanish at `0`), a composition of smooth
  maps.
* Off `0`, the polar form `W(r e^{iθ}) = w(r) e^{iθ}` (G1) and the polar Laplacian (M6) give
  `ΔW = (w'' + w'/r − w/r²) e^{iθ} = −(1 − w²) w e^{iθ} = −(1 − |W|²) W`. At `0` the identity
  follows by continuity, since `ΔW` is continuous and `ℝ² \ {0}` is dense.

## Main results

* `GLSolvability.IsVortexProfile.contDiff_vortex`
* `GLSolvability.IsVortexProfile.laplacian_vortex`
-/

open Set Filter Topology
open scoped ContDiff Laplacian

namespace GLSolvability

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

private theorem contDiff_toComplex :
    ContDiff ℝ ∞ (fun y : ℝ² ↦ (y 0 : ℂ) + (y 1 : ℂ) * Complex.I) := by
  have h : (fun y : ℝ² ↦ (y 0 : ℂ) + (y 1 : ℂ) * Complex.I) =
      Complex.orthonormalBasisOneI.repr.symm := by
    funext y; simp
  rw [h]
  exact Complex.orthonormalBasisOneI.repr.symm.contDiff

private theorem vortex_eventuallyEq {w : ℝ → ℝ} {x : ℝ²} (hx : x ≠ 0) :
    vortex w =ᶠ[𝓝 x] fun y ↦ ((w ‖y‖ / ‖y‖ : ℝ) : ℂ) * ((y 0 : ℂ) + (y 1 : ℂ) * Complex.I) := by
  filter_upwards [isOpen_compl_singleton.mem_nhds hx] with y hy
  rw [vortex, if_neg (mem_compl_singleton_iff.mp hy)]
  push_cast
  ring

private theorem contDiffAt_vortex_of_ne {w : ℝ → ℝ} (hsm : ContDiffOn ℝ ∞ w (Ioi 0)) {x : ℝ²}
    (hx : x ≠ 0) : ContDiffAt ℝ ∞ (vortex w) x := by
  have hn : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have h1 : ContDiffAt ℝ ∞ (fun y : ℝ² ↦ ‖y‖) x := contDiffAt_norm ℝ hx
  have h2 : ContDiffAt ℝ ∞ (fun y : ℝ² ↦ w ‖y‖) x :=
    (hsm.contDiffAt (Ioi_mem_nhds hn)).comp x h1
  have h3 : ContDiffAt ℝ ∞ (fun y : ℝ² ↦ w ‖y‖ / ‖y‖) x := h2.div h1 hn.ne'
  have h4 : ContDiffAt ℝ ∞ (fun y : ℝ² ↦ ((w ‖y‖ / ‖y‖ : ℝ) : ℂ)) x :=
    Complex.ofRealCLM.contDiff.contDiffAt.comp x h3
  exact (h4.mul contDiff_toComplex.contDiffAt).congr_of_eventuallyEq (vortex_eventuallyEq hx)

private theorem contDiffAt_vortex_zero {w : ℝ → ℝ} (hw : IsVortexProfile w) :
    ContDiffAt ℝ ∞ (vortex w) 0 := by
  obtain ⟨α, -, -, δ, hδ, a, ha, -, -, -, hrep⟩ := hw.exists_origin_expansion
  have hev : vortex w =ᶠ[𝓝 0]
      fun y ↦ (a (‖y‖ ^ 2) : ℂ) * ((y 0 : ℂ) + (y 1 : ℂ) * Complex.I) := by
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ²) (Real.sqrt_pos.mpr hδ)] with y hy
    rw [mem_ball_zero_iff] at hy
    by_cases hy0 : y = 0
    · subst hy0
      simp [vortex]
    · rw [vortex, if_neg hy0, hrep ‖y‖ ⟨norm_nonneg y, hy⟩]
      have : (‖y‖ : ℂ) ≠ 0 := by exact_mod_cast (norm_pos_iff.mpr hy0).ne'
      push_cast
      field_simp
  have ha0 : ContDiffAt ℝ ∞ a ((fun y : ℝ² ↦ ‖y‖ ^ 2) 0) := by
    simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
    exact ha.contDiffAt (Ioo_mem_nhds (by linarith) hδ)
  have h1 : ContDiffAt ℝ ∞ (fun y : ℝ² ↦ a (‖y‖ ^ 2)) 0 :=
    ha0.comp 0 (contDiff_norm_sq ℝ).contDiffAt
  have h2 : ContDiffAt ℝ ∞ (fun y : ℝ² ↦ (a (‖y‖ ^ 2) : ℂ)) 0 :=
    Complex.ofRealCLM.contDiff.contDiffAt.comp 0 h1
  exact (h2.mul contDiff_toComplex.contDiffAt).congr_of_eventuallyEq hev

/-- **Smoothness of the vortex** (blueprint V10): `W = vortex w` is `C^∞` on `ℝ²`. -/
theorem IsVortexProfile.contDiff_vortex {w : ℝ → ℝ} (hw : IsVortexProfile w) :
    ContDiff ℝ ∞ (vortex w) := by
  rw [contDiff_iff_contDiffAt]
  intro x
  by_cases hx : x = 0
  · subst hx; exact contDiffAt_vortex_zero hw
  · exact contDiffAt_vortex_of_ne hw.contDiffOn_infty hx

private theorem exists_polar_of_ne_zero {x : ℝ²} (hx : x ≠ 0) :
    ∃ r θ : ℝ, 0 < r ∧ EuclideanSpace.polar r θ = x := by
  let z : ℂ := (x 0 : ℂ) + (x 1 : ℂ) * Complex.I
  have hz : ‖z‖ = ‖x‖ := by
    rw [Complex.norm_add_mul_I, EuclideanSpace.norm_eq, Fin.sum_univ_two]
    simp only [Real.norm_eq_abs, sq_abs]
  refine ⟨‖x‖, Complex.arg z, norm_pos_iff.mpr hx, ?_⟩
  ext i
  fin_cases i
  · change ‖x‖ * Real.cos (Complex.arg z) = x 0
    rw [← hz, Complex.norm_mul_cos_arg]
    simp [z]
  · change ‖x‖ * Real.sin (Complex.arg z) = x 1
    rw [← hz, Complex.norm_mul_sin_arg]
    simp [z]

/-- The derivative of `φ ↦ e^{iφ}`. -/
theorem hasDerivAt_exp_mul_I (φ : ℝ) :
    HasDerivAt (fun φ : ℝ ↦ Complex.exp (φ * Complex.I))
      (Complex.exp (φ * Complex.I) * Complex.I) φ := by
  have := (((hasDerivAt_id φ).ofReal_comp).mul_const Complex.I).cexp
  simpa using this

private theorem laplacian_vortex_of_ne {w : ℝ → ℝ} (hw : IsVortexProfile w)
    (hW : ContDiff ℝ ∞ (vortex w)) {x : ℝ²} (hx : x ≠ 0) :
    Δ (vortex w) x + ((1 - ‖vortex w x‖ ^ 2 : ℝ) : ℂ) * vortex w x = 0 := by
  have hsm := hw.contDiffOn_infty
  obtain ⟨r, θ, hr, rfl⟩ := exists_polar_of_ne_zero hx
  set e : ℂ := Complex.exp (θ * Complex.I) with he
  have hWx : vortex w (EuclideanSpace.polar r θ) = w r * e := vortex_polar w hr θ
  have hnorm : ‖vortex w (EuclideanSpace.polar r θ)‖ ^ 2 = w r ^ 2 := by
    rw [hWx, norm_mul, Complex.norm_real, he, Complex.norm_exp_ofReal_mul_I, mul_one,
      Real.norm_eq_abs, sq_abs]
  have hlap := laplacian_eq_polar (θ := θ) hr.ne'
    (hW.contDiffAt.of_le (WithTop.coe_le_coe.mpr le_top))
  -- the radial derivatives
  have hdiff : ∀ s, 0 < s → DifferentiableAt ℝ w s := fun s hs ↦
    (hsm.contDiffAt (Ioi_mem_nhds hs)).differentiableAt (by simp)
  have hdiff' : ∀ s, 0 < s → DifferentiableAt ℝ (deriv w) s := fun s hs ↦
    ((hsm.deriv_of_isOpen isOpen_Ioi (m := ∞) (by simp)).contDiffAt
      (Ioi_mem_nhds hs)).differentiableAt (by simp)
  have hrad : (fun s ↦ vortex w (EuclideanSpace.polar s θ)) =ᶠ[𝓝 r]
      fun s ↦ (w s : ℂ) * e := by
    filter_upwards [Ioi_mem_nhds hr] with s hs using vortex_polar w hs θ
  have hrad1 : deriv (fun s ↦ vortex w (EuclideanSpace.polar s θ)) =ᶠ[𝓝 r]
      fun s ↦ ((deriv w s : ℝ) : ℂ) * e := by
    filter_upwards [hrad.deriv, Ioi_mem_nhds hr] with s hs hs'
    rw [hs]
    exact ((hdiff s hs').hasDerivAt.ofReal_comp.mul_const e).deriv
  have hU_r : deriv (fun s ↦ vortex w (EuclideanSpace.polar s θ)) r = ((deriv w r : ℝ) : ℂ) * e :=
    hrad1.self_of_nhds
  have hU_rr : deriv (deriv fun s ↦ vortex w (EuclideanSpace.polar s θ)) r =
      ((deriv (deriv w) r : ℝ) : ℂ) * e := by
    rw [hrad1.deriv_eq]
    exact ((hdiff' r hr).hasDerivAt.ofReal_comp.mul_const e).deriv
  -- the angular derivatives
  have hang : (fun φ ↦ vortex w (EuclideanSpace.polar r φ)) =
      fun φ : ℝ ↦ (w r : ℂ) * Complex.exp (φ * Complex.I) :=
    funext fun φ ↦ vortex_polar w hr φ
  have hang1 : deriv (fun φ ↦ vortex w (EuclideanSpace.polar r φ)) =
      fun φ : ℝ ↦ (w r : ℂ) * (Complex.exp (φ * Complex.I) * Complex.I) := by
    rw [hang]
    funext φ
    exact ((hasDerivAt_exp_mul_I φ).const_mul _).deriv
  have hU_θθ : deriv (deriv fun φ ↦ vortex w (EuclideanSpace.polar r φ)) θ = -((w r : ℂ) * e) := by
    rw [hang1, (((hasDerivAt_exp_mul_I θ).mul_const Complex.I).const_mul (w r : ℂ)).deriv, he,
      mul_assoc, Complex.I_mul_I]
    ring
  rw [hlap, hU_r, hU_rr, hU_θθ, hnorm, hWx]
  have hode : ((deriv (deriv w) r + (1 / r) * deriv w r - (1 / r ^ 2) * w r +
      (1 - w r ^ 2) * w r : ℝ) : ℂ) = 0 := by
    exact_mod_cast hw.ode r hr
  simp only [Complex.real_smul]
  push_cast at hode ⊢
  linear_combination e * hode

/-- **The vortex equation** (blueprint V10): `ΔW + (1 − |W|²) W = 0` on all of `ℝ²`. -/
theorem IsVortexProfile.laplacian_vortex {w : ℝ → ℝ} (hw : IsVortexProfile w)
    (x : EuclideanSpace ℝ (Fin 2)) :
    Δ (vortex w) x + ((1 - ‖vortex w x‖ ^ 2 : ℝ) : ℂ) * vortex w x = 0 := by
  have hW := hw.contDiff_vortex
  have hc : Continuous fun x ↦
      Δ (vortex w) x + ((1 - ‖vortex w x‖ ^ 2 : ℝ) : ℂ) * vortex w x :=
    (hW.of_le (WithTop.coe_le_coe.mpr le_top)).continuous_laplacian.add
      ((Complex.continuous_ofReal.comp (continuous_const.sub (hW.continuous.norm.pow 2))).mul
        hW.continuous)
  have h := Continuous.ext_on (dense_compl_singleton (0 : ℝ²)) hc continuous_const
    (fun y hy ↦ laplacian_vortex_of_ne hw hW hy)
  exact congrFun h x

section Polar

open Real
open EuclideanSpace (polar)

/-- `∂_r W = w'(r) e^{iθ}`. -/
theorem fderiv_vortex_radial {w : ℝ → ℝ} (hw : IsVortexProfile w) {r : ℝ} (hr : 0 < r)
    (θ : ℝ) :
    fderiv ℝ (vortex w) (polar r θ) !₂[cos θ, sin θ] =
      ((deriv w r : ℝ) : ℂ) * Complex.exp (θ * Complex.I) := by
  have hW1 : DifferentiableAt ℝ (vortex w) (polar r θ) :=
    hw.contDiff_vortex.contDiffAt.differentiableAt (by simp)
  have h1 := hasDerivAt_comp_polar_radial hW1
  have hdw : DifferentiableAt ℝ w r :=
    (hw.contDiffOn.contDiffAt (Ioi_mem_nhds hr)).differentiableAt (by norm_num)
  have h2 : HasDerivAt (fun s ↦ vortex w (polar s θ))
      (((deriv w r : ℝ) : ℂ) * Complex.exp (θ * Complex.I)) r := by
    have h := hdw.hasDerivAt.ofReal_comp.mul_const (Complex.exp (θ * Complex.I))
    refine h.congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds hr] with s hs using vortex_polar w hs θ
  exact h1.unique h2

/-- `∂_θ W = i w(r) e^{iθ}`. -/
theorem fderiv_vortex_angular {w : ℝ → ℝ} (hw : IsVortexProfile w) {r : ℝ} (hr : 0 < r)
    (θ : ℝ) :
    fderiv ℝ (vortex w) (polar r θ) !₂[-(r * sin θ), r * cos θ] =
      (w r : ℂ) * (Complex.exp (θ * Complex.I) * Complex.I) := by
  have hW1 : DifferentiableAt ℝ (vortex w) (polar r θ) :=
    hw.contDiff_vortex.contDiffAt.differentiableAt (by simp)
  have h1 := hasDerivAt_comp_polar_angular hW1
  have h2 : HasDerivAt (fun φ ↦ vortex w (polar r φ))
      ((w r : ℂ) * (Complex.exp (θ * Complex.I) * Complex.I)) θ := by
    have h := (hasDerivAt_exp_mul_I θ).const_mul (w r : ℂ)
    have he : (fun φ ↦ vortex w (polar r φ)) =
        fun φ : ℝ ↦ (w r : ℂ) * Complex.exp (φ * Complex.I) :=
      funext fun φ ↦ vortex_polar w hr φ
    rw [he]; exact h
  exact h1.unique h2

end Polar

end GLSolvability
