/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
import GLSolvability.Infra.Elliptic.InteriorGradient

/-!
# Interior gradient estimate with drift at scale `s`

Node E3 of `BLUEPRINT.md`: the scaled form of E2 (Note §5 (A3)). On the disc `B(x, s)`, if
`s ‖Bⱼ‖ ≤ Λ` and `s² ‖Q‖ ≤ Λ`, then `‖∇u(x)‖ ≤ K(Λ) (s⁻¹ sup ‖u‖ + s sup ‖f‖)`.
The proof applies E2 to `z ↦ u (x + s z)` on the unit disc.

## Main results

* `GLSolvability.interior_gradient_estimate_scaled`
-/

open Metric Set Function InnerProductSpace
open scoped Laplacian

namespace GLSolvability

private abbrev Plane := EuclideanSpace ℝ (Fin 2)

/-- The Laplacian gains two powers of the scale under an affine change of variables. -/
private theorem laplacian_affine {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (u : Plane → F) (x y : Plane) {s : ℝ} (hs : s ≠ 0) :
    Δ (fun z ↦ u (x + s • z)) y = s ^ 2 • Δ u (x + s • y) := by
  let e : Plane ≃L[ℝ] Plane := ContinuousLinearEquiv.smulLeft (Units.mk0 s hs)
  let b := EuclideanSpace.basisFun (Fin 2) ℝ
  let f (z : Plane) := u (x + z)
  have h := e.iteratedFDerivWithin_comp_right f uniqueDiffOn_univ (Set.mem_univ (e y)) 2
  simp only [preimage_univ, iteratedFDerivWithin_univ] at h
  change Δ (f ∘ e) y = _
  rw [laplacian_eq_iteratedFDeriv_orthonormalBasis _ b,
    laplacian_eq_iteratedFDeriv_orthonormalBasis u b]
  simp only [h, Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [ContinuousMultilinearMap.compContinuousLinearMap_apply]
  change iteratedFDeriv ℝ 2 f (s • y) (fun j ↦ s • (![b i, b i] : Fin 2 → Plane) j) = _
  rw [ContinuousMultilinearMap.map_smul_univ, iteratedFDeriv_comp_add_left 2 x]
  simp

/-- **Interior gradient estimate with drift at scale `s`** (blueprint E3). The constant `K`
depends only on `F` and `Λ`. Here `∂ⱼu(y) = fderiv ℝ u y (EuclideanSpace.single j 1)`. -/
theorem interior_gradient_estimate_scaled (F : Type*) [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] (Λ : ℝ) :
    ∃ K : ℝ, ∀ (u f : EuclideanSpace ℝ (Fin 2) → F)
      (B : Fin 2 → EuclideanSpace ℝ (Fin 2) → F →L[ℝ] F)
      (Q : EuclideanSpace ℝ (Fin 2) → F →L[ℝ] F) (x : EuclideanSpace ℝ (Fin 2)) (s U G : ℝ),
      0 < s → (∀ y ∈ ball x s, ContDiffAt ℝ 2 u y) →
      (∀ j, ∀ y ∈ ball x s, s * ‖B j y‖ ≤ Λ) → (∀ y ∈ ball x s, s ^ 2 * ‖Q y‖ ≤ Λ) →
      (∀ y ∈ ball x s,
        Δ u y + ∑ j, B j y (fderiv ℝ u y (EuclideanSpace.single j 1)) + Q y (u y) = f y) →
      (∀ y ∈ ball x s, ‖u y‖ ≤ U) → (∀ y ∈ ball x s, ‖f y‖ ≤ G) →
      ‖fderiv ℝ u x‖ ≤ K * (U / s + s * G) := by
  obtain ⟨K, hK⟩ := interior_gradient_estimate F Λ
  refine ⟨K, fun u f B Q x s U G hs hu hB hQ heq hU hG ↦ ?_⟩
  let p (z : Plane) := x + s • z
  let w := u ∘ p
  let g (z : Plane) := s ^ 2 • f (p z)
  let b (j : Fin 2) (z : Plane) := s • B j (p z)
  let q (z : Plane) := s ^ 2 • Q (p z)
  have hp : ContDiff ℝ 2 p := by dsimp [p]; fun_prop
  have hball (z : Plane) (hz : z ∈ ball 0 1) : p z ∈ ball x s := by
    have hh := mem_ball_zero_iff.mp hz
    rw [mem_ball, dist_eq_norm, show p z - x = s • z by dsimp [p]; abel,
      norm_smul, Real.norm_of_nonneg hs.le]
    exact mul_lt_of_lt_one_right hs hh
  have hwd (z : Plane) (hz : z ∈ ball 0 1) : ContDiffAt ℝ 2 w z :=
    (hu (p z) (hball z hz)).comp z hp.contDiffAt
  have hw' (z : Plane) (hz : z ∈ ball 0 1) :
      fderiv ℝ w z = s • fderiv ℝ u (p z) := by
    have hp' : HasFDerivAt p (s • ContinuousLinearMap.id ℝ Plane) z :=
      (((ContinuousLinearMap.id ℝ Plane).hasFDerivAt (x := z)).const_smul s).const_add x
    have hd := ((hu (p z) (hball z hz)).differentiableAt (by norm_num)).hasFDerivAt
    have h := (hd.comp z hp').fderiv
    change fderiv ℝ (u ∘ p) z = _
    rw [h]
    ext v
    simp
  have hb (j : Fin 2) (z : Plane) (hz : z ∈ ball 0 1) : ‖b j z‖ ≤ Λ := by
    simpa only [b, norm_smul, Real.norm_of_nonneg hs.le] using hB j (p z) (hball z hz)
  have hq (z : Plane) (hz : z ∈ ball 0 1) : ‖q z‖ ≤ Λ := by
    simpa only [q, norm_smul, Real.norm_of_nonneg (sq_nonneg s)] using hQ (p z) (hball z hz)
  have hg (z : Plane) (hz : z ∈ ball 0 1) : ‖g z‖ ≤ s ^ 2 * G := by
    simpa only [g, norm_smul, Real.norm_of_nonneg (sq_nonneg s)] using
      mul_le_mul_of_nonneg_left (hG (p z) (hball z hz)) (sq_nonneg s)
  have hwEq (z : Plane) (hz : z ∈ ball 0 1) :
      Δ w z + ∑ j, b j z (fderiv ℝ w z (EuclideanSpace.single j 1)) + q z (w z) = g z := by
    have hΔ : Δ w z = s ^ 2 • Δ u (p z) := laplacian_affine u x z hs.ne'
    have hh := congrArg (s ^ 2 • ·) (heq (p z) (hball z hz))
    simpa only [hΔ, hw' z hz, b, q, w, g, Function.comp_apply,
      smul_apply, map_smul, smul_smul, pow_two, smul_add, Finset.smul_sum]
      using hh
  have hest := hK w g b q U (s ^ 2 * G) hwd hb hq hwEq
    (fun z hz ↦ hU (p z) (hball z hz)) hg
  rw [hw' 0 (mem_ball_self (by norm_num)), norm_smul, Real.norm_of_nonneg hs.le,
    show p 0 = x by simp [p]] at hest
  calc
    ‖fderiv ℝ u x‖ ≤ K * (U + s ^ 2 * G) / s :=
      (le_div_iff₀ hs).mpr (by simpa only [mul_comm _ s] using hest)
    _ = _ := by field_simp [hs.ne']

end GLSolvability
