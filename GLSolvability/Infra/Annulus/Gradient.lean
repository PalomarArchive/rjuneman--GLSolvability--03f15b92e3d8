/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GLSolvability.Infra.Annulus.Operators
public import GLSolvability.Infra.Elliptic.Barrier
public import GLSolvability.Infra.Elliptic.InteriorGradientScaled

/-!
# Gradient bounds on annuli

Nodes R6 and R7 of `BLUEPRINT.md` (Section 5 of the paper). Let `v ∈ C²(A) ∩ C(Ā)` on the annulus
`A = {ρ < |x| < R}` vanish on both circles.

* **Massless** (R6): if `D₀ v = f`, `|v| ≤ M` and `|f| ≤ M/r²`, then `|∇v| ≤ CM/r`.
* **Massive** (R7): if `D₂ v = f` and `r²|v|, r²|f| ≤ M`, then `|∇v| ≤ CM/r²`.

Let `d` be the distance from `x` to the boundary and `s = r/4` (R6) or `s = 1/4` (R7). If
`d ≥ s/2`, the scaled interior gradient estimate (E3) applies on `B(x, s/2)`. If `d < s/2`, the
exterior-disc barrier (E7, disc of radius `s` tangent to the nearest circle) gives
`|v| ≤ C(M/s + s F) d` on `B(x, d/2)`, and E3 at scale `d/2` finishes. `C` depends only on `w`.

## Main results

* `GLSolvability.IsVortexProfile.exists_norm_fderiv_le_massless`
* `GLSolvability.IsVortexProfile.exists_norm_fderiv_le_massive`
-/

@[expose] public section

open Set Metric

namespace GLSolvability

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

variable {w : ℝ → ℝ}

private theorem isOpen_annulus (ρ R : ℝ) : IsOpen {x : ℝ² | ‖x‖ ∈ Ioo ρ R} :=
  isOpen_Ioo.preimage continuous_norm

private theorem closure_annulus_subset (ρ R : ℝ) :
    closure {x : ℝ² | ‖x‖ ∈ Ioo ρ R} ⊆ {x | ‖x‖ ∈ Icc ρ R} :=
  closure_minimal (fun _ hx ↦ Ioo_subset_Icc_self hx) (isClosed_Icc.preimage continuous_norm)

private theorem norm_eq_of_mem_frontier {ρ R : ℝ} {x : ℝ²}
    (hx : x ∈ frontier {x : ℝ² | ‖x‖ ∈ Ioo ρ R}) : ‖x‖ = ρ ∨ ‖x‖ = R := by
  rw [(isOpen_annulus ρ R).frontier_eq] at hx
  have h1 := closure_annulus_subset ρ R hx.1
  have h2 := hx.2
  simp only [mem_ofPred_eq, mem_Icc, mem_Ioo, not_and_or, not_lt] at h1 h2
  rcases h2 with h | h
  · exact Or.inl (le_antisymm h h1.1)
  · exact Or.inr (le_antisymm h1.2 h)

private theorem sum_drift_apply (L : ℝ² →L[ℝ] ℝ) (b : ℝ²) :
    ∑ j, (b j • ContinuousLinearMap.id ℝ ℝ) (L (EuclideanSpace.single j 1)) = L b := by
  conv_rhs => rw [← (EuclideanSpace.basisFun (Fin 2) ℝ).sum_repr b]
  simp [map_smul]

private theorem sq_profile_mem_Icc (hw : IsVortexProfile w) (y : ℝ²) :
    0 ≤ w ‖y‖ ^ 2 ∧ w ‖y‖ ^ 2 ≤ 1 := by
  have h := hw.annularPotential_mem_Icc y
  exact ⟨sq_nonneg _, by linarith [h.1]⟩

/-- E3 for the annular operator `D_m` on a disc `B(x, σ)` whose points satisfy `σ ≤ |y|`. -/
private theorem interior_gradient_annular (hw : IsVortexProfile w) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (m : ℝ) (v f : ℝ² → ℝ) (x : ℝ²) (σ U G : ℝ), 0 ≤ m → m * σ ^ 2 ≤ 1 →
      0 < σ → (∀ y ∈ ball x σ, σ ≤ ‖y‖) → (∀ y ∈ ball x σ, ContDiffAt ℝ 2 v y) →
      (∀ y ∈ ball x σ, annularScalarOp w m v y = f y) →
      (∀ y ∈ ball x σ, |v y| ≤ U) → (∀ y ∈ ball x σ, |f y| ≤ G) →
      ‖fderiv ℝ v x‖ ≤ K * (U / σ + σ * G) := by
  obtain ⟨K, hK⟩ := interior_gradient_estimate_scaled ℝ 2
  refine ⟨max K 0, le_max_right _ _, fun m v f x σ U G hm hmσ hσ hy hv heq hU hG ↦ ?_⟩
  have hUG : 0 ≤ U / σ + σ * G := by
    have h1 := (abs_nonneg _).trans (hU x (mem_ball_self hσ))
    have h2 := (abs_nonneg _).trans (hG x (mem_ball_self hσ))
    positivity
  refine (hK v f (fun j y ↦ annularDrift w y j • ContinuousLinearMap.id ℝ ℝ)
    (fun y ↦ (-(m * w ‖y‖ ^ 2)) • ContinuousLinearMap.id ℝ ℝ) x σ U G hσ hv ?_ ?_ ?_
    (fun y hy' ↦ by simpa only [Real.norm_eq_abs] using hU y hy')
    (fun y hy' ↦ by simpa only [Real.norm_eq_abs] using hG y hy')).trans
    (mul_le_mul_of_nonneg_right (le_max_left _ _) hUG)
  · intro j y hy'
    have hy0 : y ≠ 0 := norm_pos_iff.mp (hσ.trans_le (hy y hy'))
    have h1 : ‖annularDrift w y j • ContinuousLinearMap.id ℝ ℝ‖ ≤ ‖annularDrift w y‖ := by
      rw [norm_smul]
      calc ‖annularDrift w y j‖ * ‖ContinuousLinearMap.id ℝ ℝ‖ ≤ ‖annularDrift w y‖ * 1 :=
            mul_le_mul (PiLp.norm_apply_le _ j) ContinuousLinearMap.norm_id_le (norm_nonneg _)
              (norm_nonneg _)
        _ = _ := mul_one _
    calc σ * ‖annularDrift w y j • ContinuousLinearMap.id ℝ ℝ‖
        ≤ ‖y‖ * ‖annularDrift w y‖ :=
          mul_le_mul (hy y hy') h1 (norm_nonneg _) (norm_nonneg _)
      _ ≤ 2 := (hw.mul_norm_annularDrift_lt hy0).le
  · intro y _
    obtain ⟨h0, h1⟩ := sq_profile_mem_Icc hw y
    have h2 : ‖(-(m * w ‖y‖ ^ 2)) • ContinuousLinearMap.id ℝ ℝ‖ ≤ m := by
      rw [norm_smul, norm_neg, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hm h0)]
      calc m * w ‖y‖ ^ 2 * ‖ContinuousLinearMap.id ℝ ℝ‖ ≤ m * 1 * 1 := by
            gcongr
            exact ContinuousLinearMap.norm_id_le
        _ = m := by ring
    calc σ ^ 2 * ‖(-(m * w ‖y‖ ^ 2)) • ContinuousLinearMap.id ℝ ℝ‖ ≤ σ ^ 2 * m := by gcongr
      _ ≤ 2 := by linarith
  · intro y hy'
    have h := heq y hy'
    rw [annularScalarOp] at h
    rw [sum_drift_apply]
    simpa only [FunLike.coe_smul, Pi.smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul]
      using h

/-- E7 from the inner circle at scale `s ≤ ρ`: `|v x| ≤ C (U/s + sF) (|x| - ρ)` for
`ρ < |x| < ρ + s`. -/
private theorem barrier_inner (hw : IsVortexProfile w) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (ρ R m s U F : ℝ) (v f : ℝ² → ℝ), 0 < s → s ≤ ρ → 0 ≤ m →
      m * s ^ 2 ≤ 1 → ContinuousOn v {x | ‖x‖ ∈ Icc ρ R} →
      (∀ x : ℝ², ‖x‖ ∈ Ioo ρ R → ContDiffAt ℝ 2 v x) →
      (∀ x : ℝ², ‖x‖ ∈ Ioo ρ R → annularScalarOp w m v x = f x) →
      (∀ x : ℝ², ‖x‖ = ρ ∨ ‖x‖ = R → v x = 0) →
      (∀ x : ℝ², ‖x‖ ∈ Ioo ρ R → ‖x‖ < ρ + s → |v x| ≤ U) →
      (∀ x : ℝ², ‖x‖ ∈ Ioo ρ R → ‖x‖ < ρ + s → |f x| ≤ F) →
      ∀ x : ℝ², ‖x‖ ∈ Ioo ρ R → ‖x‖ < ρ + s →
        |v x| ≤ C * (U / s + s * F) * (‖x‖ - ρ) := by
  obtain ⟨C, hC⟩ := boundary_distance_barrier (Λ := 3) (c₀ := 1) (by norm_num) one_pos
  refine ⟨max C 0, le_max_right _ _, fun ρ R m s U F v f hs hsρ hm hms hcont hv heq hzero hU hF
    x hx hxs ↦ ?_⟩
  have hr : 0 < ‖x‖ := (hs.trans_le hsρ).trans hx.1
  set u : ℝ² := ‖x‖⁻¹ • x with hu
  have hun : ‖u‖ = 1 := by rw [hu, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hr.ne']
  have hxu : x = ‖x‖ • u := by rw [hu, smul_smul, mul_inv_cancel₀ hr.ne', one_smul]
  clear_value u
  set z : ℝ² := (ρ - s) • u with hz
  have hnz : ‖z‖ = ρ - s := by
    rw [hz, norm_smul, hun, mul_one, Real.norm_of_nonneg (by linarith)]
  have hdist (a : ℝ) : dist (a • u) z = |a - (ρ - s)| := by
    rw [dist_eq_norm, hz, ← sub_smul, norm_smul, hun, mul_one, Real.norm_eq_abs]
  have hsub : ∀ p ∈ {x : ℝ² | ‖x‖ ∈ Ioo ρ R} ∩ ball z (s + s), ‖p‖ < ρ + s := by
    intro p hp
    have h1 := norm_sub_norm_le p z
    rw [← dist_eq_norm] at h1
    linarith [mem_ball.mp hp.2]
  have hU0 : 0 ≤ U := (abs_nonneg _).trans (hU x hx hxs)
  have hF0 : 0 ≤ F := (abs_nonneg _).trans (hF x hx hxs)
  have hdisj : Disjoint (ball z s) {x : ℝ² | ‖x‖ ∈ Ioo ρ R} := by
    refine Set.disjoint_left.mpr fun p hp hpA ↦ ?_
    have h1 := norm_sub_norm_le p z
    rw [← dist_eq_norm] at h1
    have h2 : ρ < ‖p‖ := hpA.1
    linarith [mem_ball.mp hp]
  have hyz : dist (ρ • u) z = s := by rw [hdist, sub_sub_cancel, abs_of_pos hs]
  have hpt : ρ • u + ((‖x‖ - ρ) / s) • (ρ • u - z) = x := by
    rw [hz, ← sub_smul, smul_smul, ← add_smul]
    conv_rhs => rw [hxu]
    congr 1
    field_simp
    ring
  have hmem : x ∈ {x : ℝ² | ‖x‖ ∈ Ioo ρ R} ∩ ball z (s + s) := by
    refine ⟨hx, mem_ball.mpr ?_⟩
    rw [hxu, hdist, abs_of_nonneg (by linarith [hx.1])]
    linarith
  have hΛ : ∀ p ∈ {x : ℝ² | ‖x‖ ∈ Ioo ρ R} ∩ ball z (s + s),
      s * ‖annularDrift w p‖ + s ^ 2 * |-(m * w ‖p‖ ^ 2)| ≤ 3 := by
    intro p hp
    have hp1 : s < ‖p‖ := hsρ.trans_lt hp.1.1
    have hp0 : p ≠ 0 := norm_pos_iff.mp (hs.trans hp1)
    obtain ⟨h0, h1⟩ := sq_profile_mem_Icc hw p
    have hb := hw.mul_norm_annularDrift_lt hp0
    have hb' : s * ‖annularDrift w p‖ ≤ ‖p‖ * ‖annularDrift w p‖ :=
      mul_le_mul_of_nonneg_right hp1.le (norm_nonneg _)
    rw [abs_neg, abs_of_nonneg (mul_nonneg hm h0)]
    have hc : s ^ 2 * (m * w ‖p‖ ^ 2) ≤ s ^ 2 * m := by
      have := mul_le_mul_of_nonneg_left h1 hm
      rw [mul_one] at this
      exact mul_le_mul_of_nonneg_left this (sq_nonneg s)
    nlinarith
  have h := hC {x : ℝ² | ‖x‖ ∈ Ioo ρ R} (ρ • u) z s s U F v (fun p ↦ -(m * w ‖p‖ ^ 2)) f
    (annularDrift w) (isOpen_annulus ρ R) hs (by rw [one_mul]) hdisj hyz
    (fun p hp ↦ hv p hp.1)
    (hcont.mono ((closure_mono inter_subset_left).trans (closure_annulus_subset ρ R)))
    (fun p hp ↦ heq p hp.1)
    (fun p _ ↦ neg_nonpos.mpr (mul_nonneg hm (sq_nonneg _)))
    (fun p hp ↦ hzero p (norm_eq_of_mem_frontier hp.1))
    (fun p hp ↦ hU p hp.1 (hsub p hp)) (fun p hp ↦ hF p hp.1 (hsub p hp)) hΛ
    (‖x‖ - ρ) (by linarith [hx.1]) (by linarith) (by rw [hpt]; exact subset_closure hmem)
  rw [hpt] at h
  refine h.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)) (by linarith [hx.1]))

/-- E7 from the outer circle at scale `s` with `2s ≤ R`: `|v x| ≤ C (U/s + sF) (R - |x|)` for
`R - s < |x| < R`. -/
private theorem barrier_outer (hw : IsVortexProfile w) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (ρ R m s U F : ℝ) (v f : ℝ² → ℝ), 0 < s → 2 * s ≤ R → 0 ≤ m →
      m * s ^ 2 ≤ 1 → ContinuousOn v {x | ‖x‖ ∈ Icc ρ R} →
      (∀ x : ℝ², ‖x‖ ∈ Ioo ρ R → ContDiffAt ℝ 2 v x) →
      (∀ x : ℝ², ‖x‖ ∈ Ioo ρ R → annularScalarOp w m v x = f x) →
      (∀ x : ℝ², ‖x‖ = ρ ∨ ‖x‖ = R → v x = 0) →
      (∀ x : ℝ², ‖x‖ ∈ Ioo ρ R → R - s < ‖x‖ → |v x| ≤ U) →
      (∀ x : ℝ², ‖x‖ ∈ Ioo ρ R → R - s < ‖x‖ → |f x| ≤ F) →
      ∀ x : ℝ², ‖x‖ ∈ Ioo ρ R → R - s < ‖x‖ →
        |v x| ≤ C * (U / s + s * F) * (R - ‖x‖) := by
  obtain ⟨C, hC⟩ := boundary_distance_barrier (Λ := 3) (c₀ := 1) (by norm_num) one_pos
  refine ⟨max C 0, le_max_right _ _, fun ρ R m s U F v f hs hsR hm hms hcont hv heq hzero hU hF
    x hx hxs ↦ ?_⟩
  have hr : 0 < ‖x‖ := by linarith
  set u : ℝ² := ‖x‖⁻¹ • x with hu
  have hun : ‖u‖ = 1 := by rw [hu, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hr.ne']
  have hxu : x = ‖x‖ • u := by rw [hu, smul_smul, mul_inv_cancel₀ hr.ne', one_smul]
  clear_value u
  set z : ℝ² := (R + s) • u with hz
  have hnz : ‖z‖ = R + s := by
    rw [hz, norm_smul, hun, mul_one, Real.norm_of_nonneg (by linarith)]
  have hdist (a : ℝ) : dist (a • u) z = |a - (R + s)| := by
    rw [dist_eq_norm, hz, ← sub_smul, norm_smul, hun, mul_one, Real.norm_eq_abs]
  have hsub : ∀ p ∈ {x : ℝ² | ‖x‖ ∈ Ioo ρ R} ∩ ball z (s + s), R - s < ‖p‖ := by
    intro p hp
    have h1 := norm_sub_norm_le z p
    rw [← dist_eq_norm, dist_comm] at h1
    linarith [mem_ball.mp hp.2]
  have hU0 : 0 ≤ U := (abs_nonneg _).trans (hU x hx hxs)
  have hF0 : 0 ≤ F := (abs_nonneg _).trans (hF x hx hxs)
  have hdisj : Disjoint (ball z s) {x : ℝ² | ‖x‖ ∈ Ioo ρ R} := by
    refine Set.disjoint_left.mpr fun p hp hpA ↦ ?_
    have h1 := norm_sub_norm_le z p
    rw [← dist_eq_norm, dist_comm] at h1
    have h2 : ‖p‖ < R := hpA.2
    linarith [mem_ball.mp hp]
  have hyz : dist (R • u) z = s := by
    rw [hdist, sub_add_cancel_left, abs_neg, abs_of_pos hs]
  have hpt : R • u + ((R - ‖x‖) / s) • (R • u - z) = x := by
    rw [hz, ← sub_smul, smul_smul, ← add_smul]
    conv_rhs => rw [hxu]
    congr 1
    field_simp
    ring
  have hmem : x ∈ {x : ℝ² | ‖x‖ ∈ Ioo ρ R} ∩ ball z (s + s) := by
    refine ⟨hx, mem_ball.mpr ?_⟩
    rw [hxu, hdist, abs_of_nonpos (by linarith [hx.2])]
    linarith
  have hΛ : ∀ p ∈ {x : ℝ² | ‖x‖ ∈ Ioo ρ R} ∩ ball z (s + s),
      s * ‖annularDrift w p‖ + s ^ 2 * |-(m * w ‖p‖ ^ 2)| ≤ 3 := by
    intro p hp
    have hp1 : s < ‖p‖ := by linarith [hsub p hp]
    have hp0 : p ≠ 0 := norm_pos_iff.mp (hs.trans hp1)
    obtain ⟨h0, h1⟩ := sq_profile_mem_Icc hw p
    have hb := hw.mul_norm_annularDrift_lt hp0
    have hb' : s * ‖annularDrift w p‖ ≤ ‖p‖ * ‖annularDrift w p‖ :=
      mul_le_mul_of_nonneg_right hp1.le (norm_nonneg _)
    rw [abs_neg, abs_of_nonneg (mul_nonneg hm h0)]
    have hc : s ^ 2 * (m * w ‖p‖ ^ 2) ≤ s ^ 2 * m := by
      have := mul_le_mul_of_nonneg_left h1 hm
      rw [mul_one] at this
      exact mul_le_mul_of_nonneg_left this (sq_nonneg s)
    nlinarith
  have h := hC {x : ℝ² | ‖x‖ ∈ Ioo ρ R} (R • u) z s s U F v (fun p ↦ -(m * w ‖p‖ ^ 2)) f
    (annularDrift w) (isOpen_annulus ρ R) hs (by rw [one_mul]) hdisj hyz
    (fun p hp ↦ hv p hp.1)
    (hcont.mono ((closure_mono inter_subset_left).trans (closure_annulus_subset ρ R)))
    (fun p hp ↦ heq p hp.1)
    (fun p _ ↦ neg_nonpos.mpr (mul_nonneg hm (sq_nonneg _)))
    (fun p hp ↦ hzero p (norm_eq_of_mem_frontier hp.1))
    (fun p hp ↦ hU p hp.1 (hsub p hp)) (fun p hp ↦ hF p hp.1 (hsub p hp)) hΛ
    (R - ‖x‖) (by linarith [hx.2]) (by linarith) (by rw [hpt]; exact subset_closure hmem)
  rw [hpt] at h
  refine h.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)) (by linarith [hx.2]))

private theorem norm_mem_of_mem_ball {x y : ℝ²} {σ : ℝ} (hy : y ∈ ball x σ) :
    ‖x‖ - σ < ‖y‖ ∧ ‖y‖ < ‖x‖ + σ := by
  rw [mem_ball, dist_eq_norm] at hy
  have h1 := norm_sub_norm_le y x
  have h2 := norm_sub_norm_le x y
  rw [norm_sub_rev x y] at h2
  constructor <;> linarith

/-- The common two-case argument of R6 and R7 at a point `x` with `4s ≤ |x|`: `U` and `F` bound
`|v|` and `|f|` on the part `|y| ≥ |x|/2` of the annulus. -/
private theorem gradient_core (hw : IsVortexProfile w) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (ρ R m s U F : ℝ) (v f : ℝ² → ℝ) (x : ℝ²), 0 < s → 0 ≤ m →
      m * s ^ 2 ≤ 1 → 4 * s ≤ ‖x‖ → ‖x‖ ∈ Ioo ρ R →
      ContinuousOn v {x | ‖x‖ ∈ Icc ρ R} → (∀ x : ℝ², ‖x‖ ∈ Ioo ρ R → ContDiffAt ℝ 2 v x) →
      (∀ x : ℝ², ‖x‖ ∈ Ioo ρ R → annularScalarOp w m v x = f x) →
      (∀ x : ℝ², ‖x‖ = ρ ∨ ‖x‖ = R → v x = 0) →
      (∀ y : ℝ², ‖y‖ ∈ Ioo ρ R → ‖x‖ / 2 ≤ ‖y‖ → |v y| ≤ U) →
      (∀ y : ℝ², ‖y‖ ∈ Ioo ρ R → ‖x‖ / 2 ≤ ‖y‖ → |f y| ≤ F) →
      ‖fderiv ℝ v x‖ ≤ K * (U / s + s * F) := by
  obtain ⟨K₀, hK₀, hE3⟩ := interior_gradient_annular hw
  obtain ⟨C₁, hC₁, hin⟩ := barrier_inner hw
  obtain ⟨C₂, hC₂, hout⟩ := barrier_outer hw
  refine ⟨K₀ * (3 * (C₁ + C₂) + 2), by positivity,
    fun ρ R m s U F v f x hs hm hms hsx hx hcont hv heq hzero hU hF ↦ ?_⟩
  have hU0 : 0 ≤ U := (abs_nonneg _).trans (hU x hx (by linarith))
  have hF0 : 0 ≤ F := (abs_nonneg _).trans (hF x hx (by linarith))
  have hX : 0 ≤ U / s + s * F := by positivity
  have hsF : s * F ≤ U / s + s * F := le_add_of_nonneg_left (by positivity)
  have hρR := hx.1.trans hx.2
  -- the boundary cases: `B(x, σ)` with `σ` half the distance to the nearer circle
  have hcase : ∀ σ C₀ : ℝ, 0 < σ → σ ≤ s → C₀ ≤ C₁ + C₂ → 0 ≤ C₀ →
      (∀ y ∈ ball x σ, ‖y‖ ∈ Ioo ρ R) → (∀ y ∈ ball x σ, σ ≤ ‖y‖) →
      (∀ y ∈ ball x σ, ‖x‖ / 2 ≤ ‖y‖) →
      (∀ y ∈ ball x σ, |v y| ≤ C₀ * (U / s + s * F) * (3 * σ)) →
      ‖fderiv ℝ v x‖ ≤ K₀ * (3 * (C₁ + C₂) + 2) * (U / s + s * F) := by
    intro σ C₀ hσ hσs hC₀ hC₀' hA hσy hy2 hvb
    have hmσ : m * σ ^ 2 ≤ 1 :=
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hσ.le hσs 2) hm).trans hms
    have h := hE3 m v f x σ (C₀ * (U / s + s * F) * (3 * σ)) F hm hmσ hσ hσy
      (fun y hy ↦ hv y (hA y hy)) (fun y hy ↦ heq y (hA y hy)) hvb
      (fun y hy ↦ hF y (hA y hy) (hy2 y hy))
    have h1 : C₀ * (U / s + s * F) * (3 * σ) / σ = 3 * C₀ * (U / s + s * F) := by
      field_simp
    rw [h1] at h
    refine h.trans (le_of_le_of_eq (mul_le_mul_of_nonneg_left
      (?_ : _ ≤ (3 * (C₁ + C₂) + 2) * (U / s + s * F)) hK₀) (mul_assoc _ _ _).symm)
    have h2 : σ * F ≤ s * F := mul_le_mul_of_nonneg_right hσs hF0
    nlinarith
  by_cases hI : ‖x‖ - ρ < s / 2 ∧ ‖x‖ - ρ ≤ R - ‖x‖
  · -- inner boundary case
    have hσ : 0 < (‖x‖ - ρ) / 2 := by linarith [hx.1]
    have hsρ : s ≤ ρ := by linarith
    refine hcase ((‖x‖ - ρ) / 2) C₁ hσ (by linarith) (by linarith) hC₁ ?_ ?_ ?_ ?_
    · intro y hy
      obtain ⟨h1, h2⟩ := norm_mem_of_mem_ball hy
      constructor <;> linarith
    · intro y hy
      obtain ⟨h1, h2⟩ := norm_mem_of_mem_ball hy
      linarith
    · intro y hy
      obtain ⟨h1, h2⟩ := norm_mem_of_mem_ball hy
      linarith
    · intro y hy
      obtain ⟨h1, h2⟩ := norm_mem_of_mem_ball hy
      have hyA : ‖y‖ ∈ Ioo ρ R := ⟨by linarith, by linarith⟩
      refine (hin ρ R m s U F v f hs hsρ hm hms hcont hv heq hzero
        (fun p hp _ ↦ hU p hp (by linarith [hp.1]))
        (fun p hp _ ↦ hF p hp (by linarith [hp.1])) y hyA (by linarith)).trans ?_
      exact mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg hC₁ hX)
  by_cases hO : R - ‖x‖ < s / 2 ∧ R - ‖x‖ ≤ ‖x‖ - ρ
  · -- outer boundary case
    have hσ : 0 < (R - ‖x‖) / 2 := by linarith [hx.2]
    refine hcase ((R - ‖x‖) / 2) C₂ hσ (by linarith) (by linarith) hC₂ ?_ ?_ ?_ ?_
    · intro y hy
      obtain ⟨h1, h2⟩ := norm_mem_of_mem_ball hy
      constructor <;> linarith
    · intro y hy
      obtain ⟨h1, h2⟩ := norm_mem_of_mem_ball hy
      linarith
    · intro y hy
      obtain ⟨h1, h2⟩ := norm_mem_of_mem_ball hy
      linarith
    · intro y hy
      obtain ⟨h1, h2⟩ := norm_mem_of_mem_ball hy
      have hyA : ‖y‖ ∈ Ioo ρ R := ⟨by linarith, by linarith⟩
      refine (hout ρ R m s U F v f hs (by linarith) hm hms hcont hv heq hzero
        (fun p hp hp' ↦ hU p hp (by linarith))
        (fun p hp hp' ↦ hF p hp (by linarith)) y hyA (by linarith)).trans ?_
      exact mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg hC₂ hX)
  -- interior case: `B(x, s/2)` lies in the annulus
  have h1 : s / 2 ≤ ‖x‖ - ρ := by
    by_contra h
    push Not at h
    by_cases h' : ‖x‖ - ρ ≤ R - ‖x‖
    · exact hI ⟨h, h'⟩
    · exact hO ⟨by linarith, by linarith⟩
  have h2 : s / 2 ≤ R - ‖x‖ := by
    by_contra h
    push Not at h
    exact hO ⟨h, by linarith⟩
  have hA : ∀ y ∈ ball x (s / 2), ‖y‖ ∈ Ioo ρ R := by
    intro y hy
    obtain ⟨h3, h4⟩ := norm_mem_of_mem_ball hy
    constructor <;> linarith
  have h := hE3 m v f x (s / 2) U F hm
    ((mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith) (by linarith) 2) hm).trans hms)
    (by linarith)
    (fun y hy ↦ by linarith [(norm_mem_of_mem_ball hy).1])
    (fun y hy ↦ hv y (hA y hy)) (fun y hy ↦ heq y (hA y hy))
    (fun y hy ↦ hU y (hA y hy) (by linarith [(norm_mem_of_mem_ball hy).1]))
    (fun y hy ↦ hF y (hA y hy) (by linarith [(norm_mem_of_mem_ball hy).1]))
  refine h.trans ?_
  have h3 : U / (s / 2) + s / 2 * F ≤ 2 * (U / s + s * F) := by
    rw [div_div_eq_mul_div]
    have : U * 2 / s = 2 * (U / s) := by ring
    nlinarith
  calc K₀ * (U / (s / 2) + s / 2 * F) ≤ K₀ * (2 * (U / s + s * F)) :=
        mul_le_mul_of_nonneg_left h3 hK₀
    _ ≤ K₀ * (3 * (C₁ + C₂) + 2) * (U / s + s * F) := by
        rw [mul_assoc]
        refine mul_le_mul_of_nonneg_left ?_ hK₀
        nlinarith

/-- **Massless gradient bound** (blueprint R6): for `1 ≤ ρ < R`, if `v ∈ C²(A) ∩ C(Ā)` vanishes on
both circles, `D₀ v = f` in `A`, `|v| ≤ M` and `|f| ≤ M/|x|²`, then `|∇v(x)| ≤ C M/|x|` in `A`. -/
theorem IsVortexProfile.exists_norm_fderiv_le_massless (hw : IsVortexProfile w) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (ρ R M : ℝ) (v f : ℝ² → ℝ), 1 ≤ ρ → ρ < R →
      ContinuousOn v {x | ‖x‖ ∈ Icc ρ R} → (∀ x : ℝ², ‖x‖ ∈ Ioo ρ R → ContDiffAt ℝ 2 v x) →
      (∀ x : ℝ², ‖x‖ ∈ Ioo ρ R → annularScalarOp w 0 v x = f x) →
      (∀ x : ℝ², ‖x‖ = ρ ∨ ‖x‖ = R → v x = 0) →
      (∀ x : ℝ², ‖x‖ ∈ Icc ρ R → |v x| ≤ M) →
      (∀ x : ℝ², ‖x‖ ∈ Ioo ρ R → |f x| ≤ M / ‖x‖ ^ 2) →
      ∀ x : ℝ², ‖x‖ ∈ Ioo ρ R → ‖fderiv ℝ v x‖ ≤ C * M / ‖x‖ := by
  obtain ⟨K, hK, hcore⟩ := gradient_core hw
  refine ⟨5 * K, by positivity, fun ρ R M v f hρ hρR hcont hv heq hzero hvM hfM x hx ↦ ?_⟩
  have hr : 0 < ‖x‖ := by linarith [hx.1]
  have hM : 0 ≤ M := (abs_nonneg _).trans (hvM x (Ioo_subset_Icc_self hx))
  have hfy : ∀ y : ℝ², ‖y‖ ∈ Ioo ρ R → ‖x‖ / 2 ≤ ‖y‖ → |f y| ≤ 4 * M / ‖x‖ ^ 2 := by
    intro y hy hy2
    have hy0 : 0 < ‖y‖ := by linarith
    refine (hfM y hy).trans ?_
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have : ‖x‖ ^ 2 ≤ 4 * ‖y‖ ^ 2 := by nlinarith
    nlinarith
  have h := hcore ρ R 0 (‖x‖ / 4) M (4 * M / ‖x‖ ^ 2) v f x (by positivity) le_rfl
    (by simp) (by linarith) hx hcont hv heq hzero
    (fun y hy _ ↦ hvM y (Ioo_subset_Icc_self hy)) hfy
  calc ‖fderiv ℝ v x‖ ≤ K * (M / (‖x‖ / 4) + ‖x‖ / 4 * (4 * M / ‖x‖ ^ 2)) := h
    _ = 5 * K * M / ‖x‖ := by field_simp; ring

/-- **Massive gradient bound** (blueprint R7): for `2 ≤ ρ < R`, if `v ∈ C²(A) ∩ C(Ā)` vanishes on
both circles, `D₂ v = f` in `A`, `|x|² |v| ≤ M` and `|x|² |f| ≤ M`, then `|∇v(x)| ≤ C M/|x|²`
in `A`. -/
theorem IsVortexProfile.exists_norm_fderiv_le_massive (hw : IsVortexProfile w) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (ρ R M : ℝ) (v f : ℝ² → ℝ), 2 ≤ ρ → ρ < R →
      ContinuousOn v {x | ‖x‖ ∈ Icc ρ R} → (∀ x : ℝ², ‖x‖ ∈ Ioo ρ R → ContDiffAt ℝ 2 v x) →
      (∀ x : ℝ², ‖x‖ ∈ Ioo ρ R → annularScalarOp w 2 v x = f x) →
      (∀ x : ℝ², ‖x‖ = ρ ∨ ‖x‖ = R → v x = 0) →
      (∀ x : ℝ², ‖x‖ ∈ Icc ρ R → ‖x‖ ^ 2 * |v x| ≤ M) →
      (∀ x : ℝ², ‖x‖ ∈ Ioo ρ R → ‖x‖ ^ 2 * |f x| ≤ M) →
      ∀ x : ℝ², ‖x‖ ∈ Ioo ρ R → ‖fderiv ℝ v x‖ ≤ C * M / ‖x‖ ^ 2 := by
  obtain ⟨K, hK, hcore⟩ := gradient_core hw
  refine ⟨17 * K, by positivity, fun ρ R M v f hρ hρR hcont hv heq hzero hvM hfM x hx ↦ ?_⟩
  have hr : 0 < ‖x‖ := by linarith [hx.1]
  -- `|y|² |g y| ≤ M` and `|y| ≥ |x|/2` give `|g y| ≤ 4M/|x|²`
  have hdecay : ∀ (g : ℝ² → ℝ) (y : ℝ²), ‖x‖ / 2 ≤ ‖y‖ → ‖y‖ ^ 2 * |g y| ≤ M →
      |g y| ≤ 4 * M / ‖x‖ ^ 2 := by
    intro g y hy2 hg
    rw [le_div_iff₀ (by positivity)]
    have : ‖x‖ ^ 2 ≤ 4 * ‖y‖ ^ 2 := by nlinarith
    nlinarith [abs_nonneg (g y)]
  have h := hcore ρ R 2 (1 / 4) (4 * M / ‖x‖ ^ 2) (4 * M / ‖x‖ ^ 2) v f x (by norm_num)
    (by norm_num) (by norm_num) (by linarith [hx.1]) hx hcont hv heq hzero
    (fun y hy hy2 ↦ hdecay v y hy2 (hvM y (Ioo_subset_Icc_self hy)))
    (fun y hy hy2 ↦ hdecay f y hy2 (hfM y hy))
  calc ‖fderiv ℝ v x‖
      ≤ K * (4 * M / ‖x‖ ^ 2 / (1 / 4) + 1 / 4 * (4 * M / ‖x‖ ^ 2)) := h
    _ = 17 * K * M / ‖x‖ ^ 2 := by field_simp; ring

end GLSolvability
