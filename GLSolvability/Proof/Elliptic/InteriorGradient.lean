/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GLSolvability.Proof.Elliptic.GradientLaplace

/-!
# Interior gradient estimate for systems with drift

Node E2 of `BLUEPRINT.md` (Note §6 (A3)). Let `F` be a finite-dimensional real inner product space
(in the paper `F = ℝ` or `F = ℂ ≅ ℝ²`). If `u : ℝ² → F` is `C²` on the unit disc and solves
`Δu + ∑ⱼ Bⱼ ∂ⱼu + Q u = f` there, with `‖Bⱼ‖, ‖Q‖ ≤ Λ`, `‖u‖ ≤ U` and `‖f‖ ≤ G`, then
`‖∇u(0)‖ ≤ K(Λ) (U + G)`.

The proof applies E1 to each component of `u` on the discs `B(x, ε d(x))`, where
`d(x) = 1/2 - |x|`, and absorbs the drift term into the weighted seminorm
`sup_{|x| < 1/2} d(x) ‖∇u(x)‖` for a small `ε = ε(Λ)`.

## Main results

* `GLSolvability.interior_gradient_estimate`
-/

@[expose] public section

open Metric Set Function InnerProductSpace
open scoped Laplacian RealInnerProductSpace

namespace GLSolvability

private abbrev Plane := EuclideanSpace ℝ (Fin 2)

/-- The scalar Poisson estimate extends to a finite-dimensional target by orthonormal expansion. -/
private theorem fderiv_le_of_laplacian (F : Type*) [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [FiniteDimensional ℝ F] :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ (u : Plane → F) (x : Plane) (r U G : ℝ),
      0 < r → (∀ y ∈ ball x r, ContDiffAt ℝ 2 u y) →
      (∀ y ∈ ball x r, ‖u y‖ ≤ U) → (∀ y ∈ ball x r, ‖Δ u y‖ ≤ G) →
      ‖fderiv ℝ u x‖ ≤ A * (U / r + r * G) := by
  obtain ⟨C, hC⟩ := gradient_le_of_laplacian
  let C' := max C 0
  let e := stdOrthonormalBasis ℝ F
  refine ⟨(Module.finrank ℝ F : ℝ) * C', mul_nonneg (by positivity) (le_max_right _ _),
    fun u x r U G hr hu hU hG ↦ ?_⟩
  have hx : x ∈ ball x r := mem_ball_self hr
  have hU₀ := (norm_nonneg (u x)).trans (hU x hx)
  have hG₀ := (norm_nonneg (Δ u x)).trans (hG x hx)
  have hUG : 0 ≤ U / r + r * G := by positivity
  let w (i : Fin (Module.finrank ℝ F)) : Plane → ℝ := innerSL ℝ (e i) ∘ u
  have hinner (i : Fin (Module.finrank ℝ F)) (z : F) : |innerSL ℝ (e i) z| ≤ ‖z‖ := by
    simpa only [innerSL_apply_apply, e.norm_eq_one, one_mul] using abs_real_inner_le_norm (e i) z
  have hcomponent (i : Fin (Module.finrank ℝ F)) :
      ‖fderiv ℝ (w i) x‖ ≤ C' * (U / r + r * G) := by
    have hh := hC (w i) x r U G hr
      (fun y hy ↦ (innerSL ℝ (e i)).contDiff.contDiffAt.comp y (hu y hy))
      (fun y hy ↦ (hinner i (u y)).trans (hU y hy))
      (fun y hy ↦ by
        change |Δ ((innerSL ℝ (e i)) ∘ u) y| ≤ _
        rw [(hu y hy).laplacian_CLM_comp_left]
        exact (hinner i (Δ u y)).trans (hG y hy))
    rw [gradient, LinearIsometryEquiv.norm_map] at hh
    exact hh.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hUG)
  have hd (i : Fin (Module.finrank ℝ F)) (v : Plane) :
      fderiv ℝ (w i) x v = ⟪e i, fderiv ℝ u x v⟫ := by
    have h := (innerSL ℝ (e i)).hasFDerivAt.comp x
      ((hu x hx).differentiableAt (by norm_num)).hasFDerivAt
    change fderiv ℝ ((innerSL ℝ (e i)) ∘ u) x v = _
    rw [h.fderiv]
    rfl
  apply ContinuousLinearMap.opNorm_le_bound _
    (mul_nonneg (mul_nonneg (by positivity) (le_max_right C 0)) hUG)
  intro v
  calc
    ‖fderiv ℝ u x v‖ = ‖∑ i, fderiv ℝ (w i) x v • e i‖ := by
      simp only [hd, e.sum_repr']
    _ ≤ ∑ i, ‖fderiv ℝ (w i) x v • e i‖ := norm_sum_le _ _
    _ ≤ ∑ _i : Fin (Module.finrank ℝ F), C' * (U / r + r * G) * ‖v‖ := by
      apply Finset.sum_le_sum
      intro i _
      rw [norm_smul, e.norm_eq_one, mul_one]
      exact ((fderiv ℝ (w i) x).le_opNorm v).trans
        (mul_le_mul_of_nonneg_right (hcomponent i) (norm_nonneg v))
    _ = _ := by simp [C', mul_assoc]

/-- The equation bounds the Laplacian by the forcing, drift, and zeroth-order terms. -/
private theorem norm_laplacian_le {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {u : Plane → F} {y : Plane} {f : F} {B : Fin 2 → F →L[ℝ] F} {Q : F →L[ℝ] F}
    {Λ : ℝ} (hB : ∀ j, ‖B j‖ ≤ Λ) (hQ : ‖Q‖ ≤ Λ)
    (heq : Δ u y + ∑ j, B j (fderiv ℝ u y (EuclideanSpace.single j 1)) + Q (u y) = f) :
    ‖Δ u y‖ ≤ ‖f‖ + 2 * Λ * ‖fderiv ℝ u y‖ + Λ * ‖u y‖ := by
  let L := fderiv ℝ u y
  let b := ∑ j, B j (L (EuclideanSpace.single j 1))
  have hΛ : 0 ≤ Λ := (norm_nonneg Q).trans hQ
  have hsum : ‖b‖ ≤ 2 * Λ * ‖L‖ := by
    calc
      ‖b‖ ≤ ∑ j, ‖B j (L (EuclideanSpace.single j 1))‖ := norm_sum_le _ _
      _ ≤ ∑ _j : Fin 2, Λ * ‖L‖ := by
        apply Finset.sum_le_sum
        intro j _
        have hh : ‖L (EuclideanSpace.single j 1)‖ ≤ ‖L‖ := by
          simpa [EuclideanSpace.single, PiLp.norm_single] using
            L.le_opNorm (EuclideanSpace.single j 1)
        exact ((B j).le_opNorm _).trans (mul_le_mul (hB j) hh (norm_nonneg _) hΛ)
      _ = _ := by simp [Finset.sum_const, nsmul_eq_mul, mul_assoc]
  have hzeroth := (Q.le_opNorm (u y)).trans (mul_le_mul_of_nonneg_right hQ (norm_nonneg _))
  have hΔ : Δ u y = f - Q (u y) - b := eq_sub_of_add_eq (eq_sub_of_add_eq heq)
  rw [hΔ]
  calc
    ‖f - Q (u y) - b‖ ≤ ‖f - Q (u y)‖ + ‖b‖ := norm_sub_le _ _
    _ ≤ (‖f‖ + ‖Q (u y)‖) + ‖b‖ := add_le_add (norm_sub_le _ _) le_rfl
    _ ≤ _ := by
      change _ ≤ ‖f‖ + 2 * Λ * ‖L‖ + Λ * ‖u y‖
      linarith only [hsum, hzeroth]

/-- **Interior gradient estimate with drift** (blueprint E2, Note §6 (A3)). The constant `K`
depends only on `F` and `Λ`. Here `∂ⱼu(y) = fderiv ℝ u y (EuclideanSpace.single j 1)`. -/
theorem interior_gradient_estimate (F : Type*) [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [FiniteDimensional ℝ F] (Λ : ℝ) :
    ∃ K : ℝ, ∀ (u f : EuclideanSpace ℝ (Fin 2) → F)
      (B : Fin 2 → EuclideanSpace ℝ (Fin 2) → F →L[ℝ] F)
      (Q : EuclideanSpace ℝ (Fin 2) → F →L[ℝ] F) (U G : ℝ),
      (∀ y ∈ ball (0 : EuclideanSpace ℝ (Fin 2)) 1, ContDiffAt ℝ 2 u y) →
      (∀ j, ∀ y ∈ ball (0 : EuclideanSpace ℝ (Fin 2)) 1, ‖B j y‖ ≤ Λ) →
      (∀ y ∈ ball (0 : EuclideanSpace ℝ (Fin 2)) 1, ‖Q y‖ ≤ Λ) →
      (∀ y ∈ ball (0 : EuclideanSpace ℝ (Fin 2)) 1,
        Δ u y + ∑ j, B j y (fderiv ℝ u y (EuclideanSpace.single j 1)) + Q y (u y) = f y) →
      (∀ y ∈ ball (0 : EuclideanSpace ℝ (Fin 2)) 1, ‖u y‖ ≤ U) →
      (∀ y ∈ ball (0 : EuclideanSpace ℝ (Fin 2)) 1, ‖f y‖ ≤ G) →
      ‖fderiv ℝ u 0‖ ≤ K * (U + G) := by
  obtain ⟨A, hA, hPoisson⟩ := fderiv_le_of_laplacian F
  let ε : ℝ := (2 + 8 * A * max Λ 0)⁻¹
  have hden : 0 < 2 + 8 * A * max Λ 0 := by positivity
  have hε : 0 < ε := inv_pos.mpr hden
  have hεhalf : ε ≤ 1 / 2 := by
    change (2 + 8 * A * max Λ 0)⁻¹ ≤ 1 / 2
    rw [inv_eq_one_div, div_le_div_iff₀ hden (by norm_num : (0 : ℝ) < 2)]
    nlinarith only [mul_nonneg hA (le_max_right Λ 0)]
  refine ⟨4 * A * (1 / ε + 1 + max Λ 0), fun u f B Q U G hu hB hQ heq hU hG ↦ ?_⟩
  let D := ball (0 : Plane) (1 / 2)
  have h0 : (0 : Plane) ∈ D := mem_ball_self (by norm_num)
  have hD₁ : D ⊆ ball 0 1 := ball_subset_ball (by norm_num)
  have hΛ : 0 ≤ Λ := (norm_nonneg (Q 0)).trans (hQ 0 (hD₁ h0))
  have hU₀ : 0 ≤ U := (norm_nonneg (u 0)).trans (hU 0 (hD₁ h0))
  have hG₀ : 0 ≤ G := (norm_nonneg (f 0)).trans (hG 0 (hD₁ h0))
  have habsorb : 4 * A * Λ * ε ≤ 1 / 2 := by
    dsimp [ε]
    rw [max_eq_left hΛ, ← div_eq_mul_inv, div_le_div_iff₀
      (by positivity : 0 < 2 + 8 * A * Λ) (by norm_num : (0 : ℝ) < 2)]
    linarith
  let d (x : Plane) := 1 / 2 - ‖x‖
  let W (x : Plane) := d x * ‖fderiv ℝ u x‖
  let S := sSup (W '' D)
  have hdc (x : Plane) (hx : x ∈ D) : 0 < d x :=
    sub_pos.mpr (mem_ball_zero_iff.mp hx)
  have hdle (x : Plane) : d x ≤ 1 := by dsimp [d]; linarith [norm_nonneg x]
  have hbdd : BddAbove (W '' D) := by
    have hcont : ContinuousOn W (closedBall 0 (1 / 2)) := by
      intro x hx
      have hx₁ := closedBall_subset_ball (by norm_num : (1 / 2 : ℝ) < 1) hx
      have hh := (hu x hx₁).continuousAt_fderiv (by norm_num)
      exact (((continuous_const.sub continuous_norm).continuousAt).mul hh.norm).continuousWithinAt
    obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : Plane) (1 / 2)).exists_bound_of_continuousOn hcont
    refine ⟨M, ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    exact (le_abs_self (W x)).trans (hM x (ball_subset_closedBall hx))
  have hWS (x : Plane) (hx : x ∈ D) : W x ≤ S := le_csSup hbdd ⟨x, hx, rfl⟩
  have hS₀ : 0 ≤ S := (mul_nonneg (hdc 0 h0).le (norm_nonneg _)).trans (hWS 0 h0)
  have hstep (x : Plane) (hx : x ∈ D) :
      W x ≤ A * (U / ε + G + Λ * U) + S / 2 := by
    let r := ε * d x
    have hdx := hdc x hx
    have hr : 0 < r := mul_pos hε hdx
    have hdy (y : Plane) (hy : y ∈ ball x r) : d x / 2 ≤ d y := by
      have hd' := mem_ball.mp hy
      have ht := dist_triangle y x (0 : Plane)
      rw [dist_zero_right, dist_zero_right] at ht
      have hh : r ≤ d x / 2 :=
        (mul_le_mul_of_nonneg_right hεhalf hdx.le).trans_eq (by ring)
      dsimp [d]
      change _ ≤ (1 / 2 : ℝ) - ‖y‖
      dsimp [d] at hh
      linarith only [hd', ht, hh]
    have hball (y : Plane) (hy : y ∈ ball x r) : y ∈ D :=
      mem_ball_zero_iff.mpr (sub_pos.mp ((half_pos hdx).trans_le (hdy y hy)))
    have hfirst (y : Plane) (hy : y ∈ ball x r) :
        ‖fderiv ℝ u y‖ ≤ 2 * S / d x := by
      apply (le_div_iff₀ hdx).mpr
      have hh := mul_le_mul_of_nonneg_right (hdy y hy) (norm_nonneg (fderiv ℝ u y))
      have hs := hWS y (hball y hy)
      change d y * ‖fderiv ℝ u y‖ ≤ S at hs
      nlinarith only [hh, hs]
    have hLap (y : Plane) (hy : y ∈ ball x r) :
        ‖Δ u y‖ ≤ G + 4 * Λ * S / d x + Λ * U := by
      have hy₁ := hD₁ (hball y hy)
      have hh := norm_laplacian_le (fun j ↦ hB j y hy₁) (hQ y hy₁) (heq y hy₁)
      have hd := mul_le_mul_of_nonneg_left (hfirst y hy) (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hΛ)
      have hq := mul_le_mul_of_nonneg_left (hU y hy₁) hΛ
      rw [show 2 * Λ * (2 * S / d x) = 4 * Λ * S / d x by ring] at hd
      linarith only [hh, hd, hq, hG y hy₁]
    have hAest := hPoisson u x r U (G + 4 * Λ * S / d x + Λ * U) hr
      (fun y hy ↦ hu y (hD₁ (hball y hy))) (fun y hy ↦ hU y (hD₁ (hball y hy))) hLap
    have hd₁ := hdle x
    have hsquare : ε * d x ^ 2 ≤ 1 := by
      have hε₁ : ε ≤ 1 := hεhalf.trans (by norm_num)
      have hh : d x ^ 2 ≤ 1 := by nlinarith [mul_nonneg hdx.le (sub_nonneg.mpr hd₁)]
      exact (mul_le_mul hε₁ hh (sq_nonneg _) zero_le_one).trans_eq (one_mul _)
    have hcoef : 4 * A * Λ * ε * d x ≤ 1 / 2 :=
      (mul_le_mul_of_nonneg_left hd₁ (by positivity)).trans_eq (mul_one _) |>.trans habsorb
    calc
      W x ≤ d x * (A * (U / r + r * (G + 4 * Λ * S / d x + Λ * U))) :=
        mul_le_mul_of_nonneg_left hAest hdx.le
      _ = A * (U / ε + (ε * d x ^ 2) * (G + Λ * U)) + (4 * A * Λ * ε * d x) * S := by
        dsimp only [r]
        field_simp [hdx.ne', hε.ne']
        ring
      _ ≤ A * (U / ε + G + Λ * U) + S / 2 := by
        have hmain := mul_le_mul_of_nonneg_right hsquare (add_nonneg hG₀ (mul_nonneg hΛ hU₀))
        have hdrift := mul_le_mul_of_nonneg_right hcoef hS₀
        calc
          _ ≤ A * (U / ε + 1 * (G + Λ * U)) + (1 / 2 : ℝ) * S :=
            add_le_add (mul_le_mul_of_nonneg_left (add_le_add_right hmain (U / ε)) hA) hdrift
          _ = _ := by ring
  have hsup : S ≤ A * (U / ε + G + Λ * U) + S / 2 := by
    have hn : (W '' D).Nonempty := ⟨W 0, ⟨0, h0, rfl⟩⟩
    exact csSup_le hn (by
      rintro _ ⟨x, hx, rfl⟩
      exact hstep x hx)
  have hcenter := hWS 0 h0
  change (1 / 2 - ‖(0 : Plane)‖) * ‖fderiv ℝ u 0‖ ≤ S at hcenter
  rw [norm_zero, sub_zero] at hcenter
  rw [max_eq_left hΛ]
  calc
    ‖fderiv ℝ u 0‖ ≤ 4 * A * (U / ε + G + Λ * U) := by linarith only [hcenter, hsup]
    _ ≤ 4 * A * (1 / ε + 1 + Λ) * (U + G) := by
      rw [mul_assoc (4 * A)]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      rw [div_eq_mul_inv, one_div]
      nlinarith only [mul_nonneg hΛ hG₀, mul_nonneg (inv_nonneg.mpr hε.le) hG₀, hU₀]

end GLSolvability
