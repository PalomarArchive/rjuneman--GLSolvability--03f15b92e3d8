/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
import GLSolvability.Infra.Profile.Smooth
import GLSolvability.Infra.Profile.TheoremV
import GLSolvability.Statements.LinearizedOp
import GLSolvability.Statements.Psi

/-!
# Polar reduction of the linearised operator

Node F1 of `BLUEPRINT.md` ((1.14) and (5.4)–(5.5) of the paper). Off the origin, for `ψ` of class
`C²`,
`L[iWψ] = iW (Δψ + 2(w'/w) ∂_rψ + 2i r⁻² ∂_θψ − 2i w² ψ₂)`,
where `∂_rψ(x) = Dψ(x)(x/|x|)` and `∂_θψ(x) = Dψ(x)(−x₂, x₁)`. The operator in brackets is
`reducedOp β γ` with `β = w'/w` and `γ = w²`; F3 treats general `β`, `γ`. Its real and
imaginary parts are (5.4)–(5.5).

Proof: in polar coordinates `iWψ = i w(r) e^{iθ} Ψ(r, θ)` (G1), and the polar Laplacian (M6)
applied to this product gives
`Δ(iWψ) = iW (Δψ + 2(w'/w)Ψ_r + 2i r⁻² Ψ_θ + (w'' + w'/r − w/r²)/w · ψ)`; the profile equation
turns the last term into `−(1 − w²)ψ`, which cancels against `(1 − |W|²) iWψ`, and
`−2 Re(W̄ iWψ) W = iW (−2i w² ψ₂)`.

## Main definitions

* `GLSolvability.radialDeriv`, `GLSolvability.angularDeriv`: `∂_r` and `∂_θ` off the origin.
* `GLSolvability.reducedOp`: `Δψ + 2β ∂_rψ + 2i r⁻² ∂_θψ − 2iγ ψ₂`.

## Main results

* `GLSolvability.linearizedOp_iW_mul`
* `GLSolvability.linearizedOp_eq_iW_mul_reducedOp_psi`
* `GLSolvability.reducedOp_re`, `GLSolvability.reducedOp_im`: (5.4)–(5.5).
* `GLSolvability.reducedOp_polar`, `GLSolvability.linearizedOp_eq_iff`.
-/

open Set Filter Topology Real
open scoped ContDiff Laplacian InnerProductSpace ComplexConjugate

noncomputable section

namespace GLSolvability

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

open EuclideanSpace (polar)
open InnerProductSpace (laplacian_smul laplacian_congr_nhds)

/-- Local copy of the private lemma of `Smooth.lean`. -/
private theorem exists_polar_of_ne_zero {x : ℝ²} (hx : x ≠ 0) :
    ∃ r θ : ℝ, 0 < r ∧ polar r θ = x := by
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

private theorem contDiff_polar_radial (θ : ℝ) : ContDiff ℝ ∞ (fun s ↦ polar s θ) := by
  refine contDiff_euclidean.mpr fun i ↦ ?_
  fin_cases i <;> simp [EuclideanSpace.polar] <;> fun_prop

private theorem contDiff_polar_angular (r : ℝ) : ContDiff ℝ ∞ (polar r) := by
  refine contDiff_euclidean.mpr fun i ↦ ?_
  fin_cases i <;> simp [EuclideanSpace.polar] <;> fun_prop

/-- `deriv a` is differentiable at `t` when `a` is `C²` at `t`. -/
private theorem differentiableAt_deriv_of_contDiffAt {a : ℝ → ℂ} {t : ℝ} (ha : ContDiffAt ℝ 2 a t) :
    DifferentiableAt ℝ (deriv a) t := by
  have h := (ha.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have he : deriv a = fun s ↦ fderiv ℝ a s 1 := funext fun s ↦ rfl
  rw [he]
  exact h.clm_apply (differentiableAt_const _)

/-- Second derivative of a product of two `C²` functions of one variable. -/
private theorem deriv_deriv_mul {a b : ℝ → ℂ} {t : ℝ} (ha : ContDiffAt ℝ 2 a t)
    (hb : ContDiffAt ℝ 2 b t) :
    deriv (deriv fun s ↦ a s * b s) t =
      deriv (deriv a) t * b t + 2 * (deriv a t * deriv b t) + a t * deriv (deriv b) t := by
  have hev : deriv (fun s ↦ a s * b s) =ᶠ[𝓝 t] fun s ↦ deriv a s * b s + a s * deriv b s := by
    filter_upwards [ha.eventually (by simp), hb.eventually (by simp)] with s has hbs
    exact deriv_mul (has.differentiableAt (by norm_num)) (hbs.differentiableAt (by norm_num))
  have hda := differentiableAt_deriv_of_contDiffAt ha
  have hdb := differentiableAt_deriv_of_contDiffAt hb
  have hda0 := ha.differentiableAt (by norm_num)
  have hdb0 := hb.differentiableAt (by norm_num)
  rw [hev.deriv_eq]
  refine ((hda.hasDerivAt.mul hdb0.hasDerivAt).add
    (hda0.hasDerivAt.mul hdb.hasDerivAt)).deriv.trans ?_
  ring

/-- **Polar product rule for the Laplacian.** -/
private theorem laplacian_mul_polar {f g : ℝ² → ℂ} {r θ : ℝ} (hr : r ≠ 0)
    (hf : ContDiffAt ℝ 2 f (polar r θ)) (hg : ContDiffAt ℝ 2 g (polar r θ)) :
    Δ (fun y ↦ f y * g y) (polar r θ) =
      Δ f (polar r θ) * g (polar r θ) + f (polar r θ) * Δ g (polar r θ) +
        2 * (fderiv ℝ f (polar r θ) !₂[cos θ, sin θ] * fderiv ℝ g (polar r θ) !₂[cos θ, sin θ] +
          ((r ^ 2)⁻¹ : ℝ) * (fderiv ℝ f (polar r θ) !₂[-(r * sin θ), r * cos θ] *
            fderiv ℝ g (polar r θ) !₂[-(r * sin θ), r * cos θ])) := by
  have hfs : ContDiffAt ℝ 2 (fun s ↦ f (polar s θ)) r :=
    hf.comp r ((contDiff_polar_radial θ).contDiffAt.of_le (WithTop.coe_le_coe.mpr le_top))
  have hgs : ContDiffAt ℝ 2 (fun s ↦ g (polar s θ)) r :=
    hg.comp r ((contDiff_polar_radial θ).contDiffAt.of_le (WithTop.coe_le_coe.mpr le_top))
  have hfa : ContDiffAt ℝ 2 (fun φ ↦ f (polar r φ)) θ :=
    hf.comp θ ((contDiff_polar_angular r).contDiffAt.of_le (WithTop.coe_le_coe.mpr le_top))
  have hga : ContDiffAt ℝ 2 (fun φ ↦ g (polar r φ)) θ :=
    hg.comp θ ((contDiff_polar_angular r).contDiffAt.of_le (WithTop.coe_le_coe.mpr le_top))
  have hf1 := hf.differentiableAt (by norm_num)
  have hg1 := hg.differentiableAt (by norm_num)
  rw [laplacian_eq_polar hr (hf.mul hg), laplacian_eq_polar hr hf, laplacian_eq_polar hr hg]
  rw [deriv_deriv_mul hfs hgs, deriv_deriv_mul hfa hga,
    deriv_fun_mul (hfs.differentiableAt (by norm_num)) (hgs.differentiableAt (by norm_num)),
    (hasDerivAt_comp_polar_radial hf1).deriv, (hasDerivAt_comp_polar_radial hg1).deriv,
    (hasDerivAt_comp_polar_angular hf1).deriv, (hasDerivAt_comp_polar_angular hg1).deriv]
  simp only [Complex.real_smul]
  push_cast
  ring

private theorem hasDerivAt_exp_mul_I (φ : ℝ) :
    HasDerivAt (fun φ : ℝ ↦ Complex.exp (φ * Complex.I))
      (Complex.exp (φ * Complex.I) * Complex.I) φ := by
  have := (((hasDerivAt_id φ).ofReal_comp).mul_const Complex.I).cexp
  simpa using this

/-- `∂_r W = w'(r) e^{iθ}`. -/
private theorem fderiv_vortex_radial {w : ℝ → ℝ} (hw : IsVortexProfile w) {r : ℝ} (hr : 0 < r)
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
private theorem fderiv_vortex_angular {w : ℝ → ℝ} (hw : IsVortexProfile w) {r : ℝ} (hr : 0 < r)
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

/-- The radial derivative `∂_rψ(x) = Dψ(x)(x/|x|)` (meaningful for `x ≠ 0`). -/
def radialDeriv (ψ : ℝ² → ℂ) (x : ℝ²) : ℂ :=
  fderiv ℝ ψ x (‖x‖⁻¹ • x)

/-- The angular derivative `∂_θψ(x) = Dψ(x)(−x₂, x₁)`. -/
def angularDeriv (ψ : ℝ² → ℂ) (x : ℝ²) : ℂ :=
  fderiv ℝ ψ x !₂[-x 1, x 0]

/-- The reduced operator `Δψ + 2β(r) ∂_rψ + 2i r⁻² ∂_θψ − 2iγ(r) ψ₂` with `r = |x|` and
`ψ₂ = Im ψ` ((1.14) of the paper for `β = w'/w`, `γ = w²`; (5.20) for `β = 1/r`, `γ = 0`). -/
def reducedOp (β γ : ℝ → ℝ) (ψ : ℝ² → ℂ) (x : ℝ²) : ℂ :=
  Δ ψ x + 2 * (β ‖x‖ : ℂ) * radialDeriv ψ x
    + 2 * Complex.I * ((‖x‖ ^ 2)⁻¹ : ℝ) * angularDeriv ψ x
    - 2 * Complex.I * (γ ‖x‖ : ℂ) * ((ψ x).im : ℂ)

/-- In polar coordinates, `∂_r` is the derivative along the ray (compare M6). -/
theorem radialDeriv_polar (ψ : ℝ² → ℂ) {r : ℝ} (hr : 0 < r) (θ : ℝ) :
    radialDeriv ψ (EuclideanSpace.polar r θ) =
      fderiv ℝ ψ (EuclideanSpace.polar r θ) !₂[cos θ, sin θ] := by
  have hn : ‖EuclideanSpace.polar r θ‖ = r :=
    (EuclideanSpace.norm_polar r θ).trans (abs_of_pos hr)
  rw [radialDeriv, hn]
  congr 1
  ext i
  fin_cases i <;> simp [EuclideanSpace.polar, hr.ne']

/-- In polar coordinates, `∂_θ` is the derivative along the circle (compare M6). -/
theorem angularDeriv_polar (ψ : ℝ² → ℂ) (r θ : ℝ) :
    angularDeriv ψ (EuclideanSpace.polar r θ) =
      fderiv ℝ ψ (EuclideanSpace.polar r θ) !₂[-(r * sin θ), r * cos θ] := by
  rfl

/-- Real part of the reduced operator ((5.4) of the paper). -/
theorem reducedOp_re (β γ : ℝ → ℝ) (ψ : ℝ² → ℂ) (x : ℝ²) :
    (reducedOp β γ ψ x).re = (Δ ψ x).re + 2 * β ‖x‖ * (radialDeriv ψ x).re
      - 2 * (‖x‖ ^ 2)⁻¹ * (angularDeriv ψ x).im := by
  simp only [reducedOp, Complex.sub_re, Complex.add_re, Complex.mul_re, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.re_ofNat,
    Complex.im_ofNat]
  ring

/-- Imaginary part of the reduced operator ((5.5) of the paper). -/
theorem reducedOp_im (β γ : ℝ → ℝ) (ψ : ℝ² → ℂ) (x : ℝ²) :
    (reducedOp β γ ψ x).im = (Δ ψ x).im + 2 * β ‖x‖ * (radialDeriv ψ x).im
      + 2 * (‖x‖ ^ 2)⁻¹ * (angularDeriv ψ x).re - 2 * γ ‖x‖ * (ψ x).im := by
  simp only [reducedOp, Complex.sub_im, Complex.add_im, Complex.mul_re, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.re_ofNat,
    Complex.im_ofNat]
  ring

/-- The reduced operator in polar coordinates: with `Ψ(s, φ) = ψ(polar s φ)`,
`Ψ_rr + (1/r + 2β) Ψ_r + r⁻² Ψ_θθ + 2i r⁻² Ψ_θ − 2iγ Ψ₂` (the form F3 integrates against
`e^{−ijθ}`). -/
theorem reducedOp_polar (β γ : ℝ → ℝ) {ψ : ℝ² → ℂ} {r θ : ℝ} (hr : 0 < r)
    (hψ : ContDiffAt ℝ 2 ψ (EuclideanSpace.polar r θ)) :
    reducedOp β γ ψ (EuclideanSpace.polar r θ) =
      deriv (deriv fun s ↦ ψ (EuclideanSpace.polar s θ)) r +
        ((r⁻¹ + 2 * β r : ℝ) : ℂ) * deriv (fun s ↦ ψ (EuclideanSpace.polar s θ)) r +
        ((r ^ 2)⁻¹ : ℝ) * deriv (deriv fun φ ↦ ψ (EuclideanSpace.polar r φ)) θ +
        2 * Complex.I * ((r ^ 2)⁻¹ : ℝ) * deriv (fun φ ↦ ψ (EuclideanSpace.polar r φ)) θ -
        2 * Complex.I * (γ r : ℂ) * ((ψ (EuclideanSpace.polar r θ)).im : ℂ) := by
  have hn : ‖polar r θ‖ = r := (EuclideanSpace.norm_polar r θ).trans (abs_of_pos hr)
  have h1 := hψ.differentiableAt (by norm_num)
  rw [reducedOp, laplacian_eq_polar hr.ne' hψ, radialDeriv_polar ψ hr, angularDeriv_polar, hn,
    (hasDerivAt_comp_polar_radial h1).deriv, (hasDerivAt_comp_polar_angular h1).deriv]
  simp only [Complex.real_smul]
  push_cast
  ring

/-- **Polar reduction** (blueprint F1, (1.14) of the paper): off the origin, for `ψ` of class `C²`,
`L[iWψ] = iW (Δψ + 2(w'/w) ∂_rψ + 2i r⁻² ∂_θψ − 2i w² ψ₂)`. -/
theorem linearizedOp_iW_mul {w : ℝ → ℝ} (hw : IsVortexProfile w) {ψ : ℝ² → ℂ} {x : ℝ²}
    (hx : x ≠ 0) (hψ : ContDiffAt ℝ 2 ψ x) :
    linearizedOp w (fun y ↦ Complex.I * vortex w y * ψ y) x =
      Complex.I * vortex w x * reducedOp (fun r ↦ deriv w r / w r) (fun r ↦ w r ^ 2) ψ x := by
  obtain ⟨r, θ, hr, rfl⟩ := exists_polar_of_ne_zero hx
  set x := polar r θ with hxdef
  set E : ℂ := Complex.exp (θ * Complex.I) with hE
  have hW2 : ContDiffAt ℝ 2 (vortex w) x :=
    hw.contDiff_vortex.contDiffAt.of_le (WithTop.coe_le_coe.mpr le_top)
  have hn : ‖x‖ = r := (EuclideanSpace.norm_polar r θ).trans (abs_of_pos hr)
  have hWx : vortex w x = w r * E := vortex_polar w hr θ
  have hnW : ‖vortex w x‖ = w r := by rw [hw.norm_vortex_eq hx, hn]
  have hwr : (w r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hw.pos hr).ne'
  -- the Laplacian of the product
  have hfun : (fun y ↦ Complex.I * vortex w y * ψ y) =
      Complex.I • fun y ↦ vortex w y * ψ y := by
    funext y; simp [mul_assoc]
  have hlapU : Δ (fun y ↦ Complex.I * vortex w y * ψ y) x =
      Complex.I * Δ (fun y ↦ vortex w y * ψ y) x := by
    rw [hfun, laplacian_smul _ (hW2.mul hψ), smul_eq_mul]
  have hΔW := hw.laplacian_vortex x
  rw [linearizedOp, hlapU, laplacian_mul_polar hr.ne' hW2 hψ, fderiv_vortex_radial hw hr,
    fderiv_vortex_angular hw hr, reducedOp, radialDeriv_polar ψ hr, angularDeriv_polar, hn,
    Complex.inner, hnW, hWx]
  rw [hnW, hWx] at hΔW
  -- the real inner product
  have hEE : E * conj E = 1 := by
    rw [Complex.mul_conj', hE, Complex.norm_exp_ofReal_mul_I]; simp
  have hinner : (Complex.I * (w r * E) * ψ x * conj ((w r : ℂ) * E)).re =
      -(w r ^ 2 * (ψ x).im) := by
    have : Complex.I * (w r * E) * ψ x * conj ((w r : ℂ) * E) =
        Complex.I * ((w r ^ 2 : ℝ) : ℂ) * ψ x * (E * conj E) := by
      rw [map_mul, Complex.conj_ofReal]; push_cast; ring
    rw [this, hEE, mul_one, mul_comm Complex.I, mul_assoc, Complex.re_ofReal_mul,
      Complex.I_mul_re]
    ring
  rw [hinner, ← hxdef, ← hE]
  have hq : ((deriv w r / w r : ℝ) : ℂ) * (w r : ℂ) = ((deriv w r : ℝ) : ℂ) := by
    push_cast; field_simp
  push_cast at hΔW hq ⊢
  linear_combination (Complex.I * ψ x) * hΔW
    - (2 * Complex.I * E * fderiv ℝ ψ x !₂[cos θ, sin θ]) * hq
    + (2 * (w r : ℂ) ^ 3 * E * ((ψ x).im : ℂ)) * Complex.I_sq

/-- Off the origin, `ψ = φ/(iW)` is `C²` wherever `φ` is (blueprint F1). -/
theorem IsVortexProfile.contDiffAt_psi {w : ℝ → ℝ} (hw : IsVortexProfile w) {φ : ℝ² → ℂ}
    {x : ℝ²} (hx : x ≠ 0) (hφ : ContDiffAt ℝ 2 φ x) : ContDiffAt ℝ 2 (psi w φ) x := by
  have hW : ContDiffAt ℝ 2 (fun y ↦ Complex.I * vortex w y) x :=
    contDiffAt_const.mul (hw.contDiff_vortex.contDiffAt.of_le (WithTop.coe_le_coe.mpr le_top))
  have hne : Complex.I * vortex w x ≠ 0 := mul_ne_zero Complex.I_ne_zero (hw.vortex_ne_zero hx)
  have h := hφ.mul (hW.fun_inv hne)
  simp only [← div_eq_mul_inv] at h
  exact h

/-- **Polar reduction for `ψ = φ/(iW)`** (blueprint F1): off the origin, for `φ` of class `C²`,
`Lφ = iW (Δψ + 2(w'/w) ∂_rψ + 2i r⁻² ∂_θψ − 2i w² ψ₂)`. So `Lφ = h` there if and only if the
reduced operator applied to `ψ` equals `h/(iW)`. -/
theorem linearizedOp_eq_iW_mul_reducedOp_psi {w : ℝ → ℝ} (hw : IsVortexProfile w)
    {φ : ℝ² → ℂ} {x : ℝ²} (hx : x ≠ 0) (hφ : ContDiffAt ℝ 2 φ x) :
    linearizedOp w φ x =
      Complex.I * vortex w x *
        reducedOp (fun r ↦ deriv w r / w r) (fun r ↦ w r ^ 2) (psi w φ) x := by
  have hev : φ =ᶠ[𝓝 x] fun y ↦ Complex.I * vortex w y * psi w φ y := by
    filter_upwards [isOpen_compl_singleton.mem_nhds hx] with y hy
    have hne : Complex.I * vortex w y ≠ 0 :=
      mul_ne_zero Complex.I_ne_zero (hw.vortex_ne_zero hy)
    rw [psi, mul_div_cancel₀ _ hne]
  rw [← linearizedOp_iW_mul hw hx (IsVortexProfile.contDiffAt_psi hw hx hφ), linearizedOp,
    linearizedOp, (laplacian_congr_nhds hev).self_of_nhds, hev.self_of_nhds]

/-- Off the origin, `Lφ = h` if and only if the reduced operator applied to `ψ = φ/(iW)` equals
`h/(iW)` (blueprint F1). -/
theorem linearizedOp_eq_iff {w : ℝ → ℝ} (hw : IsVortexProfile w) {φ h : ℝ² → ℂ} {x : ℝ²}
    (hx : x ≠ 0) (hφ : ContDiffAt ℝ 2 φ x) :
    linearizedOp w φ x = h x ↔
      reducedOp (fun r ↦ deriv w r / w r) (fun r ↦ w r ^ 2) (psi w φ) x = psi w h x := by
  have hne : Complex.I * vortex w x ≠ 0 := mul_ne_zero Complex.I_ne_zero (hw.vortex_ne_zero hx)
  rw [linearizedOp_eq_iW_mul_reducedOp_psi hw hx hφ, psi, eq_div_iff hne, mul_comm]

end GLSolvability
