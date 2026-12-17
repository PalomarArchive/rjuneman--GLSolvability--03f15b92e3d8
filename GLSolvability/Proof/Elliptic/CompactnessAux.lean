/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GLSolvability.Proof.Elliptic.InteriorGradientScaled
public import GLSolvability.Preliminaries.Analysis.InnerProductSpace.GreenIdentity

/-!
# Ingredients of elliptic compactness

Node E6 of `BLUEPRINT.md`, first part.

* `integral_weak_form_of_contDiffAt`: a classical `C²` solution of
  `Δu + ∑ⱼ Bⱼ ∂ⱼu + Q u = f` on an open `U`, with `f` continuous, satisfies the weak form used by E4
  for test functions supported in `U` (Green's identity, componentwise in an orthonormal basis of
  `F`; Mathlib's `ContDiffAt.laplacian_CLM_comp_left` commutes `Δ` with `⟪b i, ·⟫`).
* `lipschitzOnWith_of_thickening`: a bound `G` on the derivative on the `δ`-thickening of `K` and
  a bound `C` on `K` give the Lipschitz constant `max G (2C/δ)` on `K` (mean value inequality on
  balls of radius `δ` for close points, the sup bound for far ones).
* `eventually_norm_fderiv_le`, `eventually_lipschitzOnWith`: for solutions on sets `Ωₙ` that
  eventually contain each compact subset of `Ω`, with eventual bounds for `u n` and the coefficients
  on compacts, the scaled interior gradient estimate E3 bounds `∇u n` on each compact eventually,
  hence the `u n` are eventually equi-Lipschitz on each compact.

## Main results

* `GLSolvability.integral_weak_form_of_contDiffAt`
* `GLSolvability.lipschitzOnWith_of_thickening`
* `GLSolvability.eventually_norm_fderiv_le`
* `GLSolvability.eventually_lipschitzOnWith`
-/

@[expose] public section

open Filter InnerProductSpace MeasureTheory Metric Set
open scoped ContDiff Laplacian NNReal Topology

namespace GLSolvability

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]

private abbrev Plane := EuclideanSpace ℝ (Fin 2)

omit [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] in
private theorem integrable_of_continuousOn_of_support {g : Plane → F} {K : Set Plane}
    (hK : IsCompact K) (hg : ContinuousOn g K) (hs : Function.support g ⊆ K) : Integrable g :=
  (integrableOn_iff_integrable_of_support_subset hs).mp (hg.integrableOn_compact hK)

/-- **The weak form of a classical solution** (blueprint E6): if `u` is `C²` on the open set `U`
and `Δu + ∑ⱼ Bⱼ ∂ⱼu + Q u = f` on `U` with `f` continuous on `U`, then for every smooth `η` with
compact support in `U`, `∫ (Δη • u + η • (∑ⱼ Bⱼ ∂ⱼu + Q u)) = ∫ η • f` (the hypothesis `hweak` of
`contDiffOn_of_weak_solution`, E4). -/
theorem integral_weak_form_of_contDiffAt {U : Set (EuclideanSpace ℝ (Fin 2))} (hU : IsOpen U)
    {u f : EuclideanSpace ℝ (Fin 2) → F} {B : Fin 2 → EuclideanSpace ℝ (Fin 2) → F →L[ℝ] F}
    {Q : EuclideanSpace ℝ (Fin 2) → F →L[ℝ] F} (hu : ∀ x ∈ U, ContDiffAt ℝ 2 u x)
    (hf : ContinuousOn f U)
    (heq : ∀ x ∈ U,
      Δ u x + ∑ j, B j x (fderiv ℝ u x (EuclideanSpace.single j 1)) + Q x (u x) = f x)
    {η : EuclideanSpace ℝ (Fin 2) → ℝ} (hη : ContDiff ℝ ∞ η) (hηc : HasCompactSupport η)
    (hηU : tsupport η ⊆ U) :
    ∫ x, (Δ η x • u x + η x • (∑ j, B j x (fderiv ℝ u x (EuclideanSpace.single j 1)) +
      Q x (u x))) = ∫ x, η x • f x := by
  have hη2 : ContDiff ℝ 2 η := hη.of_le (WithTop.coe_le_coe.mpr le_top)
  have hK : IsCompact (tsupport η) := hηc
  have h0 : ∀ x, x ∉ U → η x = 0 := fun x hx ↦
    image_eq_zero_of_notMem_tsupport (fun h ↦ hx (hηU h))
  have huc : ContinuousOn u U := fun x hx ↦ (hu x hx).continuousAt.continuousWithinAt
  have hΔu : ContinuousOn (Δ u) U := continuousOn_laplacian_of_contDiffAt hu
  have hΔη : Continuous (Δ η) := hη2.continuous_laplacian
  have hsη : Function.support η ⊆ tsupport η := subset_tsupport η
  have I1 : Integrable (fun x ↦ Δ η x • u x) := by
    refine integrable_of_continuousOn_of_support hK
      (hΔη.continuousOn.smul (huc.mono hηU)) ?_
    exact (Function.support_smul_subset_left _ _).trans
      ((subset_tsupport _).trans (tsupport_laplacian_subset η))
  have I2 : Integrable (fun x ↦ η x • f x) :=
    integrable_of_continuousOn_of_support hK (hη2.continuous.continuousOn.smul (hf.mono hηU))
      ((Function.support_smul_subset_left _ _).trans hsη)
  have I3 : Integrable (fun x ↦ η x • Δ u x) :=
    integrable_of_continuousOn_of_support hK (hη2.continuous.continuousOn.smul (hΔu.mono hηU))
      ((Function.support_smul_subset_left _ _).trans hsη)
  have hpt : ∀ x, Δ η x • u x + η x •
      (∑ j, B j x (fderiv ℝ u x (EuclideanSpace.single j 1)) + Q x (u x)) =
        (Δ η x • u x + η x • f x) - η x • Δ u x := by
    intro x
    by_cases hx : x ∈ U
    · rw [← heq x hx]
      simp only [smul_add]
      abel
    · simp [h0 x hx]
  have hgreen : ∫ x, Δ η x • u x = ∫ x, η x • Δ u x := by
    refine ext_inner_left ℝ fun c ↦ ?_
    have e1 := (innerSL ℝ c).integral_comp_comm I1
    have e3 := (innerSL ℝ c).integral_comp_comm I3
    simp only [innerSL_apply_apply] at e1 e3
    rw [← e1, ← e3]
    simp only [inner_smul_right]
    have hc : ∀ x ∈ U, ContDiffAt ℝ 2 (fun y ↦ inner ℝ c (u y)) x := fun x hx ↦
      (innerSL ℝ c).contDiff.contDiffAt.comp x (hu x hx)
    have hG := integral_mul_laplacian_eq_integral_laplacian_mul (μ := volume) hU hc hη2 hηc hηU
    have hΔc : ∀ x ∈ U, Δ (fun y ↦ inner ℝ c (u y)) x = inner ℝ c (Δ u x) := fun x hx ↦ by
      simpa [Function.comp_def] using (hu x hx).laplacian_CLM_comp_left (l := innerSL ℝ c)
    calc ∫ x, Δ η x * inner ℝ c (u x) = ∫ x, inner ℝ c (u x) * Δ η x := by
          simp_rw [mul_comm]
      _ = ∫ x, Δ (fun y ↦ inner ℝ c (u y)) x * η x := hG
      _ = ∫ x, η x * inner ℝ c (Δ u x) := by
        congr 1
        ext x
        by_cases hx : x ∈ U
        · rw [hΔc x hx, mul_comm]
        · simp [h0 x hx]
  simp_rw [hpt]
  rw [integral_sub (f := fun x ↦ Δ η x • u x + η x • f x) (I1.add I2) I3,
    integral_add I1 I2, hgreen]
  abel

/-- **Lipschitz bound from a derivative bound on a thickening** (blueprint E6): if `u` is
differentiable with `‖Du‖ ≤ G` on the `δ`-thickening of `K` and `‖u‖ ≤ C` on `K`, then `u` is
`max G (2C/δ)`-Lipschitz on `K`. -/
theorem lipschitzOnWith_of_thickening {E G' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup G'] [NormedSpace ℝ G'] {u : E → G'} {K : Set E} {δ G C : ℝ}
    (hδ : 0 < δ) (hd : ∀ x ∈ thickening δ K, DifferentiableAt ℝ u x ∧ ‖fderiv ℝ u x‖ ≤ G)
    (hC : ∀ x ∈ K, ‖u x‖ ≤ C) : LipschitzOnWith (Real.toNNReal (max G (2 * C / δ))) u K := by
  refine LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦ ?_
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC x hx)
  have hm : max G (2 * C / δ) ≤ (Real.toNNReal (max G (2 * C / δ)) : ℝ) :=
    Real.le_coe_toNNReal _
  have hd0 : 0 ≤ dist x y := dist_nonneg
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hm hd0)
  rcases lt_or_ge (dist x y) δ with hxy | hxy
  · have hsub : ball x δ ⊆ thickening δ K := ball_subset_thickening hx δ
    have h := (convex_ball x δ).norm_image_sub_le_of_norm_fderiv_le
      (fun z hz ↦ (hd z (hsub hz)).1) (fun z hz ↦ (hd z (hsub hz)).2)
      (mem_ball_self hδ) (mem_ball'.mpr hxy)
    rw [dist_eq_norm, dist_eq_norm, norm_sub_rev (u x), norm_sub_rev x]
    exact h.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))
  · calc dist (u x) (u y) ≤ ‖u x‖ + ‖u y‖ := by
          rw [dist_eq_norm]; exact norm_sub_le _ _
      _ ≤ 2 * C := by linarith [hC x hx, hC y hy]
      _ = 2 * C / δ * δ := by field_simp
      _ ≤ 2 * C / δ * dist x y := mul_le_mul_of_nonneg_left hxy (by positivity)
      _ ≤ max G (2 * C / δ) * dist x y := mul_le_mul_of_nonneg_right (le_max_right _ _) hd0

/-- **Eventual gradient bounds on compacts** (blueprint E6, from E3): for classical solutions
`u n` on open sets `Ωₙ n` that eventually contain each compact subset of `Ω`, with eventual bounds
on compacts for `u n` and the coefficients, the derivatives of `u n` are eventually bounded on each
compact subset of `Ω`. -/
theorem eventually_norm_fderiv_le {Ω : Set (EuclideanSpace ℝ (Fin 2))} (hΩ : IsOpen Ω)
    {Ωₙ : ℕ → Set (EuclideanSpace ℝ (Fin 2))}
    (hexh : ∀ K ⊆ Ω, IsCompact K → ∀ᶠ n in atTop, K ⊆ Ωₙ n)
    {u f : ℕ → EuclideanSpace ℝ (Fin 2) → F}
    {B : ℕ → Fin 2 → EuclideanSpace ℝ (Fin 2) → F →L[ℝ] F}
    {Q : ℕ → EuclideanSpace ℝ (Fin 2) → F →L[ℝ] F}
    (hu : ∀ n, ∀ x ∈ Ωₙ n, ContDiffAt ℝ 2 (u n) x)
    (heq : ∀ n, ∀ x ∈ Ωₙ n, Δ (u n) x +
      ∑ j, B n j x (fderiv ℝ (u n) x (EuclideanSpace.single j 1)) + Q n x (u n x) = f n x)
    (hbdd : ∀ K ⊆ Ω, IsCompact K → ∃ C : ℝ, ∀ᶠ n in atTop, ∀ x ∈ K, ‖u n x‖ ≤ C)
    (hcoef : ∀ K ⊆ Ω, IsCompact K → ∃ M : ℝ, ∀ᶠ n in atTop, ∀ x ∈ K,
      (∀ j, ‖B n j x‖ ≤ M) ∧ ‖Q n x‖ ≤ M ∧ ‖f n x‖ ≤ M) :
    ∀ K ⊆ Ω, IsCompact K → ∃ G : ℝ,
      ∀ᶠ n in atTop, ∀ x ∈ K, DifferentiableAt ℝ (u n) x ∧ ‖fderiv ℝ (u n) x‖ ≤ G := by
  intro K hKΩ hK
  obtain ⟨δ, hδ, hδΩ⟩ := hK.exists_cthickening_subset_open hΩ hKΩ
  have hK' : IsCompact (cthickening δ K) := hK.cthickening
  obtain ⟨C, hC⟩ := hbdd _ hδΩ hK'
  obtain ⟨M, hM⟩ := hcoef _ hδΩ hK'
  obtain ⟨Kc, hKc⟩ := GLSolvability.interior_gradient_estimate_scaled F (max (δ * M) (δ ^ 2 * M))
  refine ⟨Kc * (C / δ + δ * M), ?_⟩
  filter_upwards [hexh _ hδΩ hK', hC, hM] with n hn hCn hMn
  intro x hx
  have hball : ball x δ ⊆ cthickening δ K :=
    (ball_subset_thickening hx δ).trans (thickening_subset_cthickening δ K)
  refine ⟨(hu n x (hn (self_subset_cthickening K hx))).differentiableAt (by norm_num), ?_⟩
  exact hKc (u n) (f n) (B n) (Q n) x δ C M hδ (fun y hy ↦ hu n y (hn (hball hy)))
    (fun j y hy ↦ (mul_le_mul_of_nonneg_left ((hMn y (hball hy)).1 j) hδ.le).trans
      (le_max_left _ _))
    (fun y hy ↦ (mul_le_mul_of_nonneg_left (hMn y (hball hy)).2.1 (by positivity)).trans
      (le_max_right _ _))
    (fun y hy ↦ heq n y (hn (hball hy))) (fun y hy ↦ hCn y (hball hy))
    (fun y hy ↦ (hMn y (hball hy)).2.2)

/-- **Eventual equi-Lipschitz bounds on compacts** (blueprint E6): under the hypotheses of
`eventually_norm_fderiv_le`, the `u n` are eventually Lipschitz with a common constant on each
compact subset of `Ω`. -/
theorem eventually_lipschitzOnWith {Ω : Set (EuclideanSpace ℝ (Fin 2))} (hΩ : IsOpen Ω)
    {Ωₙ : ℕ → Set (EuclideanSpace ℝ (Fin 2))}
    (hexh : ∀ K ⊆ Ω, IsCompact K → ∀ᶠ n in atTop, K ⊆ Ωₙ n)
    {u f : ℕ → EuclideanSpace ℝ (Fin 2) → F}
    {B : ℕ → Fin 2 → EuclideanSpace ℝ (Fin 2) → F →L[ℝ] F}
    {Q : ℕ → EuclideanSpace ℝ (Fin 2) → F →L[ℝ] F}
    (hu : ∀ n, ∀ x ∈ Ωₙ n, ContDiffAt ℝ 2 (u n) x)
    (heq : ∀ n, ∀ x ∈ Ωₙ n, Δ (u n) x +
      ∑ j, B n j x (fderiv ℝ (u n) x (EuclideanSpace.single j 1)) + Q n x (u n x) = f n x)
    (hbdd : ∀ K ⊆ Ω, IsCompact K → ∃ C : ℝ, ∀ᶠ n in atTop, ∀ x ∈ K, ‖u n x‖ ≤ C)
    (hcoef : ∀ K ⊆ Ω, IsCompact K → ∃ M : ℝ, ∀ᶠ n in atTop, ∀ x ∈ K,
      (∀ j, ‖B n j x‖ ≤ M) ∧ ‖Q n x‖ ≤ M ∧ ‖f n x‖ ≤ M) :
    ∀ K ⊆ Ω, IsCompact K → ∃ L : ℝ≥0, ∀ᶠ n in atTop, LipschitzOnWith L (u n) K := by
  intro K hKΩ hK
  obtain ⟨δ, hδ, hδΩ⟩ := hK.exists_cthickening_subset_open hΩ hKΩ
  obtain ⟨G, hG⟩ := eventually_norm_fderiv_le hΩ hexh hu heq hbdd hcoef _ hδΩ hK.cthickening
  obtain ⟨C, hC⟩ := hbdd K hKΩ hK
  refine ⟨Real.toNNReal (max G (2 * C / δ)), ?_⟩
  filter_upwards [hG, hC] with n hGn hCn
  exact lipschitzOnWith_of_thickening hδ
    (fun x hx ↦ hGn x (thickening_subset_cthickening δ K hx)) hCn

end GLSolvability
