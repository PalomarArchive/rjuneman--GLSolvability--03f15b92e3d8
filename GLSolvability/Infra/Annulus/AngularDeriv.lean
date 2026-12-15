/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
import GLSolvability.Infra.Elliptic.AnnulusDirichlet
import GLSolvability.Mathlib.Analysis.InnerProductSpace.PlaneRotation
import GLSolvability.Mathlib.Analysis.InnerProductSpace.PolarRepresentation

/-!
# Rotation derivatives of finite angular sums

The rotation derivative `rotDeriv q x = d/dt q(R_t x)|_{t=0}`, its value on finite angular sums
(no differentiability needed), the chain rule `rotDeriv q x = Dq(x)(−x₂, x₁)` for `q`
differentiable at `x`, finite sums under `Re`, `Im` and radial factors, the scaling of mode
solutions, and the commutation of `∂_θ` with E8's Dirichlet problems. These results support node
R8 of `BLUEPRINT.md`.

## Main results

* `rotDeriv_eq_fderiv` and `norm_rotDeriv_le`: the chain rule and the angular derivative bound.
* `IsFiniteAngularSum.rotDeriv` and `angularMode_rotDeriv`: angular differentiation of finite sums.
* `IsVortexProfile.exists_annulus_dirichlet_rotDeriv`: angular differentiation commutes with the
  annular Dirichlet solution operator for finite-mode data.
-/

open Set Real Filter Topology
open EuclideanSpace (polar planeRotation)

noncomputable section

namespace GLSolvability

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The rotation derivative `∂_θ q(x) = d/dt q(R_t x)|_{t = 0}`, where `R_t` is the rotation by
the angle `t`. Off the origin and for `q` differentiable at `x` it is `angularDeriv`. -/
def rotDeriv (q : ℝ² → F) (x : ℝ²) : F :=
  deriv (fun t ↦ q (planeRotation t x)) 0

/-- In polar coordinates, the rotation derivative is the derivative in the angle. -/
theorem rotDeriv_polar (q : ℝ² → F) (r θ : ℝ) :
    rotDeriv q (polar r θ) = deriv (fun φ ↦ q (polar r φ)) θ := by
  have h : (fun t ↦ q (planeRotation t (polar r θ))) = fun t ↦ (fun φ ↦ q (polar r φ)) (t + θ) :=
    funext fun t ↦ by rw [EuclideanSpace.planeRotation_polar, add_comm]
  rw [rotDeriv, h]
  exact (deriv_comp_add_const (fun φ ↦ q (polar r φ)) θ 0).trans (by rw [zero_add])

/-- The rotation derivative commutes with the cast `ℝ → ℂ`. -/
theorem rotDeriv_ofReal (q : ℝ² → ℝ) (x : ℝ²) :
    rotDeriv (fun y ↦ (q y : ℂ)) x = ((rotDeriv q x : ℝ) : ℂ) := by
  unfold rotDeriv
  set g : ℝ → ℝ := fun t ↦ q (planeRotation t x) with hg
  change deriv (fun t ↦ (g t : ℂ)) 0 = ((deriv g 0 : ℝ) : ℂ)
  by_cases hd : DifferentiableAt ℝ g 0
  · exact hd.hasDerivAt.ofReal_comp.deriv
  · have hd' : ¬DifferentiableAt ℝ (fun t ↦ (g t : ℂ)) 0 := fun h ↦ by
      have h2 := Complex.reCLM.differentiableAt.comp 0 h
      have he : (Complex.reCLM ∘ fun t ↦ (g t : ℂ)) = g := funext fun t ↦ by simp
      rw [he] at h2
      exact hd h2
    rw [deriv_zero_of_not_differentiableAt hd, deriv_zero_of_not_differentiableAt hd',
      Complex.ofReal_zero]

/-- **Chain rule** (blueprint R8, step 1(c)): for `q` differentiable at `x`,
`rotDeriv q x = Dq(x)(−x₂, x₁)`. -/
theorem rotDeriv_eq_fderiv {q : ℝ² → F} {x : ℝ²} (hq : DifferentiableAt ℝ q x) :
    rotDeriv q x = fderiv ℝ q x !₂[-x 1, x 0] := by
  obtain ⟨θ, hθ⟩ := EuclideanSpace.exists_polar x
  rw [← hθ] at hq ⊢
  rw [rotDeriv_polar, (hasDerivAt_comp_polar_angular hq).deriv]
  rfl

/-- `‖(−x₂, x₁)‖ = ‖x‖`. -/
theorem norm_rotVec (x : ℝ²) : ‖(!₂[-x 1, x 0] : ℝ²)‖ = ‖x‖ := by
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq, Fin.sum_univ_two, Fin.sum_univ_two]
  simp only [Real.norm_eq_abs, sq_abs]
  congr 1
  simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one, neg_sq]
  ring

/-- `|∂_θ q(x)| ≤ |x| ‖Dq(x)‖` for `q` differentiable at `x`. -/
theorem norm_rotDeriv_le {q : ℝ² → F} {x : ℝ²} (hq : DifferentiableAt ℝ q x) :
    ‖rotDeriv q x‖ ≤ ‖x‖ * ‖fderiv ℝ q x‖ := by
  rw [rotDeriv_eq_fderiv hq, mul_comm, ← norm_rotVec x]
  exact (fderiv ℝ q x).le_opNorm _

/-- A radial factor passes through the rotation derivative: `∂_θ (g(|x|) q) = g(|x|) ∂_θ q`. -/
theorem rotDeriv_radial_mul (g : ℝ → ℝ) (q : ℝ² → ℝ) (x : ℝ²) :
    rotDeriv (fun y ↦ g ‖y‖ * q y) x = g ‖x‖ * rotDeriv q x := by
  unfold rotDeriv
  have h : (fun t ↦ g ‖planeRotation t x‖ * q (planeRotation t x)) =
      fun t ↦ g ‖x‖ * q (planeRotation t x) :=
    funext fun t ↦ by rw [LinearIsometryEquiv.norm_map]
  rw [h, deriv_const_mul_field']

/-- `∂_θ Re ψ = Re ∂_θψ` for `ψ` differentiable at `x` (blueprint R8, step 1(c)). -/
theorem rotDeriv_re {ψ : ℝ² → ℂ} {x : ℝ²} (hψ : DifferentiableAt ℝ ψ x) :
    rotDeriv (fun y ↦ (ψ y).re) x = (angularDeriv ψ x).re := by
  have hd : DifferentiableAt ℝ (fun y ↦ (ψ y).re) x := Complex.reCLM.differentiableAt.comp x hψ
  rw [rotDeriv_eq_fderiv hd, angularDeriv]
  have h := (Complex.reCLM.hasFDerivAt.comp x hψ.hasFDerivAt).fderiv
  exact congrArg (fun L : ℝ² →L[ℝ] ℝ ↦ L !₂[-x 1, x 0]) h

/-- `∂_θ Im ψ = Im ∂_θψ` for `ψ` differentiable at `x` (blueprint R8, step 1(c)). -/
theorem rotDeriv_im {ψ : ℝ² → ℂ} {x : ℝ²} (hψ : DifferentiableAt ℝ ψ x) :
    rotDeriv (fun y ↦ (ψ y).im) x = (angularDeriv ψ x).im := by
  have hd : DifferentiableAt ℝ (fun y ↦ (ψ y).im) x := Complex.imCLM.differentiableAt.comp x hψ
  rw [rotDeriv_eq_fderiv hd, angularDeriv]
  have h := (Complex.imCLM.hasFDerivAt.comp x hψ.hasFDerivAt).fderiv
  exact congrArg (fun L : ℝ² →L[ℝ] ℝ ↦ L !₂[-x 1, x 0]) h

/-! ### Finite angular sums -/

private theorem hasDerivAt_exp_int (k : ℤ) (φ : ℝ) :
    HasDerivAt (fun φ : ℝ ↦ Complex.exp (k * φ * Complex.I))
      (Complex.exp (k * φ * Complex.I) * (k * Complex.I)) φ := by
  have h := (((hasDerivAt_id' φ).ofReal_comp.const_mul (k : ℂ)).mul_const Complex.I).cexp
  convert h using 1
  simp only [Complex.ofReal_one, mul_one]

private theorem conj_exp_int (k : ℤ) (θ : ℝ) :
    starRingEnd ℂ (Complex.exp (k * θ * Complex.I)) = Complex.exp (↑(-k) * θ * Complex.I) := by
  rw [← Complex.exp_conj]
  congr 1
  simp only [map_mul, Complex.conj_I, Complex.conj_ofReal, map_intCast, Int.cast_neg]
  ring

private theorem sum_neg (N : ℕ) (g : ℤ → ℂ) :
    ∑ k ∈ Finset.Icc (-(N : ℤ)) N, g (-k) = ∑ k ∈ Finset.Icc (-(N : ℤ)) N, g k :=
  Finset.sum_nbij' (fun k ↦ -k) (fun k ↦ -k)
    (fun k hk ↦ by simp only [Finset.mem_Icc] at hk ⊢; omega)
    (fun k hk ↦ by simp only [Finset.mem_Icc] at hk ⊢; omega)
    (fun k _ ↦ neg_neg k) (fun k _ ↦ neg_neg k) (fun k _ ↦ rfl)

/-- **Rotation derivative of a finite sum** (blueprint R8, step 1(b)): if
`q(r e^{iθ}) = ∑ c_j e^{ijθ}` for all `θ`, then `∂_θ q(r e^{iθ}) = ∑ ij c_j e^{ijθ}`. No
differentiability of `q` is needed. -/
theorem rotDeriv_polar_eq_sum {q : ℝ² → ℂ} {N : ℕ} {r : ℝ} {c : ℤ → ℂ}
    (hq : ∀ θ : ℝ, q (polar r θ) =
      ∑ j ∈ Finset.Icc (-(N : ℤ)) N, c j * Complex.exp (j * θ * Complex.I)) (θ : ℝ) :
    rotDeriv q (polar r θ) =
      ∑ j ∈ Finset.Icc (-(N : ℤ)) N, j * Complex.I * c j * Complex.exp (j * θ * Complex.I) := by
  rw [rotDeriv_polar, funext hq]
  refine (HasDerivAt.fun_sum fun k _ ↦ (hasDerivAt_exp_int k θ).const_mul (c k)).deriv.trans ?_
  exact Finset.sum_congr rfl fun k _ ↦ by ring

/-- Finite angular sums restrict to smaller sets of radii (for D6: from D2's radii to
`[ρ, R]`). -/
theorem IsFiniteAngularSum.mono {q : ℝ² → ℂ} {N : ℕ} {s t : Set ℝ}
    (hq : IsFiniteAngularSum q N s) (hts : t ⊆ s) : IsFiniteAngularSum q N t := by
  obtain ⟨c, hc, hqs⟩ := hq
  exact ⟨c, fun j ↦ (hc j).mono hts, fun r hr ↦ hqs r (hts hr)⟩

/-- A finite angular sum in terms of its modes. -/
theorem polar_eq_sum_angularMode {q : ℝ² → ℂ} {N : ℕ} {r : ℝ} {c : ℤ → ℂ}
    (hq : ∀ θ : ℝ, q (polar r θ) =
      ∑ j ∈ Finset.Icc (-(N : ℤ)) N, c j * Complex.exp (j * θ * Complex.I)) (θ : ℝ) :
    q (polar r θ) =
      ∑ j ∈ Finset.Icc (-(N : ℤ)) N, angularMode q j r * Complex.exp (j * θ * Complex.I) := by
  rw [hq θ]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  rw [angularMode_eq_of_finiteSum hq k, if_pos (abs_le.mpr (Finset.mem_Icc.mp hk))]

/-- **Rotation derivatives of finite sums** (blueprint R8, step 1(b)). -/
theorem IsFiniteAngularSum.rotDeriv {q : ℝ² → ℂ} {N : ℕ} {s : Set ℝ}
    (hq : IsFiniteAngularSum q N s) : IsFiniteAngularSum (GLSolvability.rotDeriv q) N s := by
  obtain ⟨c, hc, hqs⟩ := hq
  exact ⟨fun j r ↦ j * Complex.I * c j r, fun j ↦ continuousOn_const.mul (hc j),
    fun r hr θ ↦ rotDeriv_polar_eq_sum (c := fun j ↦ c j r) (hqs r hr) θ⟩

/-- The modes of `∂_θ q` for a finite sum `q`: `(∂_θ q)^_j = ij q̂_j`. -/
theorem angularMode_rotDeriv {q : ℝ² → ℂ} {N : ℕ} {s : Set ℝ} (hq : IsFiniteAngularSum q N s)
    {r : ℝ} (hr : r ∈ s) (j : ℤ) :
    angularMode (GLSolvability.rotDeriv q) j r = j * Complex.I * angularMode q j r := by
  obtain ⟨c, -, hqs⟩ := hq
  rw [angularMode_eq_of_finiteSum (rotDeriv_polar_eq_sum (c := fun j ↦ c j r) (hqs r hr)) j,
    angularMode_eq_of_finiteSum (c := fun j ↦ c j r) (hqs r hr) j]
  split_ifs <;> simp

private theorem re_sum (N : ℕ) (c : ℤ → ℂ) (θ : ℝ) :
    (((∑ j ∈ Finset.Icc (-(N : ℤ)) N, c j * Complex.exp (j * θ * Complex.I)).re : ℝ) : ℂ) =
      ∑ j ∈ Finset.Icc (-(N : ℤ)) N,
        ((c j + starRingEnd ℂ (c (-j))) / 2) * Complex.exp (j * θ * Complex.I) := by
  rw [Complex.re_eq_add_conj, map_sum]
  have h1 : ∑ k ∈ Finset.Icc (-(N : ℤ)) N, starRingEnd ℂ (c k * Complex.exp (k * θ * Complex.I)) =
      ∑ k ∈ Finset.Icc (-(N : ℤ)) N, starRingEnd ℂ (c (-k)) * Complex.exp (k * θ * Complex.I) := by
    rw [← sum_neg N]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [map_mul, conj_exp_int, neg_neg]
  rw [h1, ← Finset.sum_add_distrib, Finset.sum_div]
  exact Finset.sum_congr rfl fun k _ ↦ by ring

private theorem im_sum (N : ℕ) (c : ℤ → ℂ) (θ : ℝ) :
    (((∑ j ∈ Finset.Icc (-(N : ℤ)) N, c j * Complex.exp (j * θ * Complex.I)).im : ℝ) : ℂ) =
      ∑ j ∈ Finset.Icc (-(N : ℤ)) N,
        ((c j - starRingEnd ℂ (c (-j))) / (2 * Complex.I)) * Complex.exp (j * θ * Complex.I) := by
  rw [Complex.im_eq_sub_conj, map_sum]
  have h1 : ∑ k ∈ Finset.Icc (-(N : ℤ)) N, starRingEnd ℂ (c k * Complex.exp (k * θ * Complex.I)) =
      ∑ k ∈ Finset.Icc (-(N : ℤ)) N, starRingEnd ℂ (c (-k)) * Complex.exp (k * θ * Complex.I) := by
    rw [← sum_neg N]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [map_mul, conj_exp_int, neg_neg]
  rw [h1, ← Finset.sum_sub_distrib, Finset.sum_div]
  exact Finset.sum_congr rfl fun k _ ↦ by ring

/-- **Real parts of finite sums** (blueprint R8, step 1(a)). -/
theorem IsFiniteAngularSum.re {q : ℝ² → ℂ} {N : ℕ} {s : Set ℝ} (hq : IsFiniteAngularSum q N s) :
    IsFiniteAngularSum (fun x ↦ ((q x).re : ℂ)) N s := by
  obtain ⟨c, hc, hqs⟩ := hq
  refine ⟨fun j r ↦ (c j r + starRingEnd ℂ (c (-j) r)) / 2,
    fun j ↦ ((hc j).add (Complex.continuous_conj.comp_continuousOn (hc (-j)))).div_const _,
    fun r hr θ ↦ ?_⟩
  beta_reduce
  rw [hqs r hr θ]
  exact re_sum N (fun j ↦ c j r) θ

/-- **Imaginary parts of finite sums** (blueprint R8, step 1(a)). -/
theorem IsFiniteAngularSum.im {q : ℝ² → ℂ} {N : ℕ} {s : Set ℝ} (hq : IsFiniteAngularSum q N s) :
    IsFiniteAngularSum (fun x ↦ ((q x).im : ℂ)) N s := by
  obtain ⟨c, hc, hqs⟩ := hq
  refine ⟨fun j r ↦ (c j r - starRingEnd ℂ (c (-j) r)) / (2 * Complex.I),
    fun j ↦ ((hc j).sub (Complex.continuous_conj.comp_continuousOn (hc (-j)))).div_const _,
    fun r hr θ ↦ ?_⟩
  beta_reduce
  rw [hqs r hr θ]
  exact im_sum N (fun j ↦ c j r) θ

/-- The real part of a finite sum without mode `0` has no mode `0`. -/
theorem angularMode_re_zero {q : ℝ² → ℂ} {N : ℕ} {s : Set ℝ} (hq : IsFiniteAngularSum q N s)
    {r : ℝ} (hr : r ∈ s) (h0 : angularMode q 0 r = 0) :
    angularMode (fun x ↦ ((q x).re : ℂ)) 0 r = 0 := by
  obtain ⟨c, -, hqs⟩ := hq
  have hc0 : c 0 r = 0 := by
    have h := angularMode_eq_of_finiteSum (c := fun j ↦ c j r) (hqs r hr) 0
    rw [if_pos (by simp)] at h
    rw [← h, h0]
  have h := angularMode_eq_of_finiteSum (q := fun x ↦ ((q x).re : ℂ))
    (c := fun j ↦ (c j r + starRingEnd ℂ (c (-j) r)) / 2)
    (fun θ ↦ by rw [hqs r hr θ]; exact re_sum N (fun j ↦ c j r) θ) 0
  rw [h, if_pos (by simp)]
  simp [hc0]

/-- The imaginary part of a finite sum without mode `0` has no mode `0`. -/
theorem angularMode_im_zero {q : ℝ² → ℂ} {N : ℕ} {s : Set ℝ} (hq : IsFiniteAngularSum q N s)
    {r : ℝ} (hr : r ∈ s) (h0 : angularMode q 0 r = 0) :
    angularMode (fun x ↦ ((q x).im : ℂ)) 0 r = 0 := by
  obtain ⟨c, -, hqs⟩ := hq
  have hc0 : c 0 r = 0 := by
    have h := angularMode_eq_of_finiteSum (c := fun j ↦ c j r) (hqs r hr) 0
    rw [if_pos (by simp)] at h
    rw [← h, h0]
  have h := angularMode_eq_of_finiteSum (q := fun x ↦ ((q x).im : ℂ))
    (c := fun j ↦ (c j r - starRingEnd ℂ (c (-j) r)) / (2 * Complex.I))
    (fun θ ↦ by rw [hqs r hr θ]; exact im_sum N (fun j ↦ c j r) θ) 0
  rw [h, if_pos (by simp)]
  simp [hc0]

/-- **Radial factors** (blueprint R8, step 1(a)): `g(|x|) q` is a finite sum on `s ⊆ [0, ∞)` when
`q` is and `g` is continuous on `s`. -/
theorem IsFiniteAngularSum.radial_mul {q : ℝ² → ℂ} {N : ℕ} {s : Set ℝ}
    (hq : IsFiniteAngularSum q N s) {g : ℝ → ℝ} (hg : ContinuousOn g s) (hs : ∀ r ∈ s, 0 ≤ r) :
    IsFiniteAngularSum (fun x ↦ (g ‖x‖ : ℂ) * q x) N s := by
  obtain ⟨c, hc, hqs⟩ := hq
  refine ⟨fun j r ↦ (g r : ℂ) * c j r,
    fun j ↦ (Complex.continuous_ofReal.comp_continuousOn hg).mul (hc j), fun r hr θ ↦ ?_⟩
  beta_reduce
  rw [EuclideanSpace.norm_polar, abs_of_nonneg (hs r hr), hqs r hr θ, Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ ↦ by ring

/-- The modes of `g(|x|) q` at `r ≥ 0` are `g(r) q̂_j(r)`. -/
theorem angularMode_radial_mul (g : ℝ → ℝ) (q : ℝ² → ℂ) {r : ℝ} (hr : 0 ≤ r) (j : ℤ) :
    angularMode (fun x ↦ (g ‖x‖ : ℂ) * q x) j r = g r * angularMode q j r := by
  unfold angularMode
  simp only [EuclideanSpace.norm_polar, abs_of_nonneg hr]
  exact fourierCoeffOn.const_mul _ _ _ _

/-- The modes on a circle of a function vanishing there are zero. -/
theorem angularMode_eq_zero_of_eq_zero {q : ℝ² → ℂ} {r : ℝ} (hr : 0 < r)
    (hq : ∀ x : ℝ², ‖x‖ = r → q x = 0) (j : ℤ) : angularMode q j r = 0 := by
  have h := angularMode_eq_of_finiteSum (q := q) (N := 0) (c := fun _ ↦ 0)
    (fun θ ↦ by rw [hq _ (EuclideanSpace.norm_polar_of_pos hr θ)]; simp) j
  rw [h]
  simp

/-! ### Mode solutions -/

variable {w : ℝ → ℝ}

/-- **Scaling of mode solutions** (blueprint R8, step 1(d)). -/
theorem IsAnnularModeSolution.const_mul {m : ℝ} {j : ℤ} {ρ R : ℝ} {f c : ℝ → ℂ}
    (h : IsAnnularModeSolution w m j ρ R f c) (a : ℂ) :
    IsAnnularModeSolution w m j ρ R (fun r ↦ a * f r) (fun r ↦ a * c r) := by
  obtain ⟨hc, c', hc'⟩ := h
  refine ⟨continuousOn_const.mul hc, fun r ↦ a * c' r, fun r hr ↦
    ⟨(hc' r hr).1.const_mul a, ((hc' r hr).2.const_mul a).congr_deriv ?_⟩⟩
  simp only [Complex.real_smul]
  ring

/-- The right-hand side of a mode equation only matters on `(ρ, R)`. -/
theorem IsAnnularModeSolution.congr_source {m : ℝ} {j : ℤ} {ρ R : ℝ} {f f' c : ℝ → ℂ}
    (h : IsAnnularModeSolution w m j ρ R f c) (hf : EqOn f f' (Ioo ρ R)) :
    IsAnnularModeSolution w m j ρ R f' c := by
  obtain ⟨hc, c', hc'⟩ := h
  exact ⟨hc, c', fun r hr ↦ ⟨(hc' r hr).1, (hc' r hr).2.congr_deriv (by rw [hf hr])⟩⟩

/-! ### Angular derivatives of E8 solutions -/

private theorem isFiniteAngularSum_zero' (N : ℕ) (s : Set ℝ) :
    IsFiniteAngularSum (fun x : ℝ² ↦ (((fun _ : ℝ² ↦ (0 : ℝ)) x : ℝ) : ℂ)) N s :=
  ⟨fun _ _ ↦ 0, fun _ ↦ continuousOn_const, fun r _ θ ↦ by simp⟩

/-- **Angular derivatives of E8 solutions** (blueprint R8, step 2): for `0 < ρ < R`, `m ≥ 0` and
a real forcing `f` that is a finite angular sum on `[ρ, R]`, E8 gives `v` with `D_m v = f` and
zero data, and `u` with `D_m u = ∂_θ f` and zero data, both continuous on the closed annulus and
`C²` inside; and `u = ∂_θ v` on the closed annulus. So `∂_θ v` is `C²` inside and continuous up
to both circles, although `v` is only known to be `C²`. -/
theorem IsVortexProfile.exists_annulus_dirichlet_rotDeriv (hw : IsVortexProfile w) {m : ℝ}
    (hm : 0 ≤ m) {ρ R : ℝ} (hρ : 0 < ρ) (hρR : ρ < R) {N : ℕ} {f : ℝ² → ℝ}
    (hf : IsFiniteAngularSum (fun x ↦ (f x : ℂ)) N (Icc ρ R)) :
    ∃ v u : ℝ² → ℝ, ContinuousOn v {x | ‖x‖ ∈ Icc ρ R} ∧
      (∀ x : ℝ², ‖x‖ ∈ Ioo ρ R → ContDiffAt ℝ 2 v x) ∧
      (∀ x : ℝ², ‖x‖ ∈ Ioo ρ R → annularScalarOp w m v x = f x) ∧
      (∀ x : ℝ², ‖x‖ = ρ ∨ ‖x‖ = R → v x = 0) ∧
      ContinuousOn u {x | ‖x‖ ∈ Icc ρ R} ∧
      (∀ x : ℝ², ‖x‖ ∈ Ioo ρ R → ContDiffAt ℝ 2 u x) ∧
      (∀ x : ℝ², ‖x‖ ∈ Ioo ρ R → annularScalarOp w m u x = rotDeriv f x) ∧
      (∀ x : ℝ², ‖x‖ = ρ ∨ ‖x‖ = R → u x = 0) ∧
      ∀ x : ℝ², ‖x‖ ∈ Icc ρ R → u x = rotDeriv v x := by
  have he : GLSolvability.rotDeriv (fun x ↦ (f x : ℂ)) = fun x ↦ ((rotDeriv f x : ℝ) : ℂ) :=
    funext (rotDeriv_ofReal f)
  have hfd : IsFiniteAngularSum (fun x ↦ ((rotDeriv f x : ℝ) : ℂ)) N (Icc ρ R) := by
    rw [← he]
    exact IsFiniteAngularSum.rotDeriv hf
  obtain ⟨v, hv, hv₂, hveq, hvρ, hvR, hvfs, hvm⟩ :=
    hw.exists_annulus_dirichlet (g₁ := fun _ ↦ 0) (g₂ := fun _ ↦ 0) hm hρ hρR hf
      (isFiniteAngularSum_zero' N _) (isFiniteAngularSum_zero' N _)
  obtain ⟨u, hu, hu₂, hueq, huρ, huR, hufs, hum⟩ :=
    hw.exists_annulus_dirichlet (g₁ := fun _ ↦ 0) (g₂ := fun _ ↦ 0) hm hρ hρR hfd
      (isFiniteAngularSum_zero' N _) (isFiniteAngularSum_zero' N _)
  have hR : 0 < R := hρ.trans hρR
  -- The modes of `u` are `ij` times those of `v`.
  have hmode (j : ℤ) : EqOn (angularMode (fun x ↦ (u x : ℂ)) j)
      (fun r ↦ j * Complex.I * angularMode (fun x ↦ (v x : ℂ)) j r) (Icc ρ R) := by
    refine hw.eqOn_of_isAnnularModeSolution hm hρ (hum j)
      (IsAnnularModeSolution.congr_source (IsAnnularModeSolution.const_mul (hvm j)
        (j * Complex.I)) fun r hr ↦ ?_) ?_ ?_
    · rw [← he, angularMode_rotDeriv hf (Ioo_subset_Icc_self hr)]
    · rw [angularMode_eq_zero_of_eq_zero hρ (fun x hx ↦ by simp [huρ x hx]),
        angularMode_eq_zero_of_eq_zero hρ (fun x hx ↦ by simp [hvρ x hx]), mul_zero]
    · rw [angularMode_eq_zero_of_eq_zero hR (fun x hx ↦ by simp [huR x hx]),
        angularMode_eq_zero_of_eq_zero hR (fun x hx ↦ by simp [hvR x hx]), mul_zero]
  have hid : ∀ x : ℝ², ‖x‖ ∈ Icc ρ R → u x = rotDeriv v x := by
    intro x hx
    obtain ⟨θ, hθ⟩ := EuclideanSpace.exists_polar x
    obtain ⟨a, -, ha⟩ := hufs
    obtain ⟨b, -, hb⟩ := hvfs
    apply Complex.ofReal_injective
    rw [← rotDeriv_ofReal, ← hθ]
    have h1 : ((u (polar ‖x‖ θ) : ℝ) : ℂ) = ∑ j ∈ Finset.Icc (-(N : ℤ)) N,
        angularMode (fun x ↦ (u x : ℂ)) j ‖x‖ * Complex.exp (j * θ * Complex.I) :=
      polar_eq_sum_angularMode (q := fun y ↦ (u y : ℂ)) (c := fun j ↦ a j ‖x‖) (ha ‖x‖ hx) θ
    have h2 := rotDeriv_polar_eq_sum (q := fun y ↦ (v y : ℂ))
      (polar_eq_sum_angularMode (q := fun y ↦ (v y : ℂ)) (c := fun j ↦ b j ‖x‖) (hb ‖x‖ hx)) θ
    rw [h1, h2]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [hmode k hx]
  refine ⟨v, u, hv, hv₂, hveq, fun x hx ↦ hx.elim (hvρ x) (hvR x), hu, hu₂, hueq,
    fun x hx ↦ hx.elim (huρ x) (huR x), hid⟩

end GLSolvability
