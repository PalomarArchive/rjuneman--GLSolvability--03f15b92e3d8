/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GLSolvability.Infra.Fourier.LowModes

/-!
# Bounds for the low-mode projections

Node F6 of `BLUEPRINT.md`, second part: the pieces `h⁰`, `hˡₖ` and `H` of
`Infra/Fourier/LowModes.lean` are locally Hölder when `h` is, and
`‖h⁰‖_** ≤ ‖h‖_**`, `‖hˡₖ‖_** ≤ 2‖h‖_**`, `‖H‖_** ≤ 10‖h‖_**`. Each supremum in `‖·‖_**` is
bounded separately, through the convolution form of the pieces.

## Main results

* `GLSolvability.locallyHolder_lowModeProjection` and companions
* `GLSolvability.IsVortexProfile.normStarStar_lowModeProjection_le` and companions
-/

@[expose] public section

open Set Real
open EuclideanSpace (polar planeRotation planeReflection)
open scoped NNReal ENNReal

namespace GLSolvability

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

variable {w : ℝ → ℝ}

private theorem holderOnWith_of_dist_le {f : ℝ² → ℂ} {s : Set ℝ²} {C r : ℝ≥0}
    (h : ∀ x ∈ s, ∀ y ∈ s, dist (f x) (f y) ≤ C * dist x y ^ (r : ℝ)) :
    HolderOnWith C r f s := by
  intro x hx y hy
  rw [edist_dist, edist_dist, ← ENNReal.ofReal_coe_nnreal,
    ENNReal.ofReal_rpow_of_nonneg dist_nonneg r.coe_nonneg, ← ENNReal.ofReal_mul C.coe_nonneg]
  exact ENNReal.ofReal_le_ofReal (h x hx y hy)

/-- A normalized average over `[−π, π]` of a function bounded by `C` is bounded by `C` (no
integrability needed). -/
private theorem norm_smul_integral_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : ℝ → E} {C : ℝ} (hF : ∀ t, ‖F t‖ ≤ C) : ‖(2 * π)⁻¹ • ∫ t in -π..π, F t‖ ≤ C := by
  have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := -π) (b := π) (f := F)
    (fun t _ ↦ hF t)
  rw [show |π - -π| = 2 * π by rw [abs_of_pos (by linarith [pi_pos])]; ring] at h
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr two_pi_pos)]
  calc (2 * π)⁻¹ * ‖∫ t in -π..π, F t‖ ≤ (2 * π)⁻¹ * (C * (2 * π)) :=
        mul_le_mul_of_nonneg_left h (inv_nonneg.mpr two_pi_pos.le)
    _ = C := by field_simp

private theorem continuous_rotate (z : ℝ²) : Continuous fun t : ℝ ↦ planeRotation (-t) z :=
  (EuclideanSpace.continuous_planeRotation_apply z).comp continuous_neg

private theorem mem_closedBall_of_isometry (e : ℝ² ≃ₗᵢ[ℝ] ℝ²) {ρ : ℝ} {x : ℝ²}
    (hx : x ∈ Metric.closedBall (0 : ℝ²) ρ) : e x ∈ Metric.closedBall (0 : ℝ²) ρ := by
  rw [mem_closedBall_zero_iff, LinearIsometryEquiv.norm_map]
  exact mem_closedBall_zero_iff.mp hx

private theorem holderOnWith_rotationAverage {κ : ℝ → ℂ} (hκ : Continuous κ) {M : ℝ≥0}
    (hM : ∀ t, ‖κ t‖ ≤ M) {g : ℝ² → ℂ} (hg : Continuous g) {C β : ℝ≥0} {ρ : ℝ}
    (hgH : HolderOnWith C β g (Metric.closedBall 0 ρ)) :
    HolderOnWith (M * C) β (rotationAverage κ g) (Metric.closedBall 0 ρ) := by
  have hi (z : ℝ²) : IntervalIntegrable
      (fun t ↦ κ t * (Complex.exp (t * Complex.I) * g (planeRotation (-t) z)))
      MeasureTheory.volume (-π) π := by
    apply Continuous.intervalIntegrable
    exact hκ.mul ((by fun_prop : Continuous fun t : ℝ ↦ Complex.exp (t * Complex.I)).mul
      (hg.comp (continuous_rotate z)))
  apply holderOnWith_of_dist_le
  intro x hx y hy
  rw [dist_eq_norm, rotationAverage, rotationAverage, ← smul_sub,
    ← intervalIntegral.integral_sub (hi x) (hi y)]
  apply norm_smul_integral_le
  intro t
  rw [← mul_sub, ← mul_sub, norm_mul, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul,
    ← dist_eq_norm, NNReal.coe_mul, mul_assoc]
  refine mul_le_mul (hM t) ?_ dist_nonneg M.coe_nonneg
  rw [← (planeRotation (-t)).dist_map x y]
  exact hgH.dist_le (mem_closedBall_of_isometry _ hx) (mem_closedBall_of_isometry _ hy)

private theorem norm_sign (l : ModeType) : ‖((l.sign : ℝ) : ℂ)‖ = 1 := by
  cases l <;> simp [ModeType.sign]

private theorem continuous_symm_part {h : ℝ² → ℂ} (hc : Continuous h) (l : ModeType) :
    Continuous (fun x ↦ (h x + (l.sign : ℂ) * reflectionConj h x) / 2) := by
  have : Continuous fun x ↦ h (planeReflection x) := hc.comp planeReflection.continuous
  unfold reflectionConj
  fun_prop

private theorem holderOnWith_symm_part {h : ℝ² → ℂ} {C β : ℝ≥0} {ρ : ℝ}
    (hH : HolderOnWith C β h (Metric.closedBall 0 ρ)) (l : ModeType) :
    HolderOnWith C β (fun x ↦ (h x + (l.sign : ℂ) * reflectionConj h x) / 2)
      (Metric.closedBall 0 ρ) := by
  apply holderOnWith_of_dist_le
  intro x hx y hy
  have h1 := hH.dist_le hx hy
  have h2 := hH.dist_le (mem_closedBall_of_isometry planeReflection hx)
    (mem_closedBall_of_isometry planeReflection hy)
  rw [planeReflection.dist_map] at h2
  have he : (h x + (l.sign : ℂ) * reflectionConj h x) / 2 -
      (h y + (l.sign : ℂ) * reflectionConj h y) / 2 =
      ((h x - h y) - (l.sign : ℂ) *
        starRingEnd ℂ (h (planeReflection x) - h (planeReflection y))) / 2 := by
    simp only [reflectionConj, map_sub]
    ring
  have h3 : ‖(h x - h y) - (l.sign : ℂ) *
      starRingEnd ℂ (h (planeReflection x) - h (planeReflection y))‖ ≤
      dist (h x) (h y) + dist (h (planeReflection x)) (h (planeReflection y)) := by
    refine (norm_sub_le _ _).trans (le_of_eq ?_)
    rw [norm_mul, norm_sign, one_mul, Complex.norm_conj, dist_eq_norm, dist_eq_norm]
  rw [dist_eq_norm, he, norm_div, Complex.norm_two]
  linarith

private theorem holderOnWith_sub {f g : ℝ² → ℂ} {s : Set ℝ²} {C D β : ℝ≥0}
    (hf : HolderOnWith C β f s) (hg : HolderOnWith D β g s) :
    HolderOnWith (C + D) β (fun x ↦ f x - g x) s := by
  apply holderOnWith_of_dist_le
  intro x hx y hy
  calc dist (f x - g x) (f y - g y) ≤ dist (f x) (f y) + dist (g x) (g y) :=
        dist_sub_sub_le _ _ _ _
    _ ≤ C * dist x y ^ (β : ℝ) + D * dist x y ^ (β : ℝ) :=
        add_le_add (hf.dist_le hx hy) (hg.dist_le hx hy)
    _ = ((C + D : ℝ≥0) : ℝ) * dist x y ^ (β : ℝ) := by
        push_cast
        ring

private theorem holderOnWith_add {f g : ℝ² → ℂ} {s : Set ℝ²} {C D β : ℝ≥0}
    (hf : HolderOnWith C β f s) (hg : HolderOnWith D β g s) :
    HolderOnWith (C + D) β (fun x ↦ f x + g x) s := by
  apply holderOnWith_of_dist_le
  intro x hx y hy
  calc dist (f x + g x) (f y + g y) ≤ dist (f x) (f y) + dist (g x) (g y) :=
        dist_add_add_le _ _ _ _
    _ ≤ C * dist x y ^ (β : ℝ) + D * dist x y ^ (β : ℝ) :=
        add_le_add (hf.dist_le hx hy) (hg.dist_le hx hy)
    _ = ((C + D : ℝ≥0) : ℝ) * dist x y ^ (β : ℝ) := by
        push_cast
        ring

private theorem holderOnWith_modeZeroProjection {h : ℝ² → ℂ} (hc : Continuous h) {C β : ℝ≥0}
    {ρ : ℝ} (hH : HolderOnWith C β h (Metric.closedBall 0 ρ)) :
    HolderOnWith (1 * C) β (modeZeroProjection h) (Metric.closedBall 0 ρ) :=
  holderOnWith_rotationAverage continuous_const (fun _ ↦ by simp) hc hH

private theorem holderOnWith_lowModeProjection {h : ℝ² → ℂ} (hc : Continuous h) {C β : ℝ≥0}
    {ρ : ℝ} (hH : HolderOnWith C β h (Metric.closedBall 0 ρ)) (k : ℕ) (l : ModeType) :
    HolderOnWith (2 * C) β (lowModeProjection k l h) (Metric.closedBall 0 ρ) := by
  refine holderOnWith_rotationAverage (by fun_prop) (fun t ↦ ?_) (continuous_symm_part hc l)
    (holderOnWith_symm_part hH l)
  rw [Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_two]
  have := abs_cos_le_one (k * t)
  push_cast
  linarith

private theorem locallyHolder_of_closedBall {h f : ℝ² → ℂ} (hh : LocallyHolder h)
    (H : ∀ {C β : ℝ≥0} {ρ : ℝ}, HolderOnWith C β h (Metric.closedBall 0 ρ) →
      ∃ D : ℝ≥0, HolderOnWith D β f (Metric.closedBall 0 ρ)) :
    LocallyHolder f := by
  obtain ⟨β, hβ0, hβ1, hK⟩ := hh
  refine ⟨β, hβ0, hβ1, fun K hK' ↦ ?_⟩
  obtain ⟨ρ, hρ⟩ := hK'.isBounded.subset_closedBall 0
  obtain ⟨C, hC⟩ := hK (Metric.closedBall 0 ρ) (isCompact_closedBall 0 ρ)
  obtain ⟨D, hD⟩ := H hC
  exact ⟨D, hD.mono hρ⟩

/-- The mode-`0` piece of a locally Hölder field is locally Hölder (blueprint F6). -/
theorem locallyHolder_modeZeroProjection {h : ℝ² → ℂ} (hh : LocallyHolder h) :
    LocallyHolder (modeZeroProjection h) := by
  exact locallyHolder_of_closedBall hh fun hC ↦
    ⟨_, holderOnWith_modeZeroProjection hh.continuous hC⟩

/-- The mode-`k` pieces of a locally Hölder field are locally Hölder (blueprint F6). -/
theorem locallyHolder_lowModeProjection {h : ℝ² → ℂ} (hh : LocallyHolder h) (k : ℕ)
    (l : ModeType) : LocallyHolder (lowModeProjection k l h) := by
  exact locallyHolder_of_closedBall hh fun hC ↦
    ⟨_, holderOnWith_lowModeProjection hh.continuous hC k l⟩

/-- The high-mode datum of a locally Hölder field is locally Hölder (blueprint F6). -/
theorem locallyHolder_highModeRemainder {h : ℝ² → ℂ} (hh : LocallyHolder h) :
    LocallyHolder (highModeRemainder h) := by
  have hc := hh.continuous
  have hfun : highModeRemainder h = fun x ↦ h x - modeZeroProjection h x -
      (lowModeProjection 1 .one h x + lowModeProjection 1 .two h x) -
      (lowModeProjection 2 .one h x + lowModeProjection 2 .two h x) :=
    funext (highModeRemainder_eq_sub h)
  rw [hfun]
  apply locallyHolder_of_closedBall hh
  intro C β ρ hC
  have h₀ := holderOnWith_modeZeroProjection hc hC
  have h₁ := holderOnWith_add (holderOnWith_lowModeProjection hc hC 1 .one)
    (holderOnWith_lowModeProjection hc hC 1 .two)
  have h₂ := holderOnWith_add (holderOnWith_lowModeProjection hc hC 2 .one)
    (holderOnWith_lowModeProjection hc hC 2 .two)
  exact ⟨_, holderOnWith_sub (holderOnWith_sub (holderOnWith_sub hC h₀) h₁) h₂⟩

/-! ### Norm bounds -/

private theorem re_average {κ : ℝ → ℝ} {f : ℝ → ℂ} (hκ : Continuous κ) (hf : Continuous f) :
    ((2 * π)⁻¹ • ∫ t in -π..π, (κ t : ℂ) * f t).re =
      (2 * π)⁻¹ • ∫ t in -π..π, κ t * (f t).re := by
  have hi : IntervalIntegrable (fun t ↦ (κ t : ℂ) * f t) MeasureTheory.volume (-π) π :=
    ((Complex.continuous_ofReal.comp hκ).mul hf).intervalIntegrable _ _
  rw [Complex.smul_re]
  congr 1
  refine (Complex.reCLM.intervalIntegral_comp_comm hi).symm.trans ?_
  apply intervalIntegral.integral_congr
  intro t _
  simp

private theorem im_average {κ : ℝ → ℝ} {f : ℝ → ℂ} (hκ : Continuous κ) (hf : Continuous f) :
    ((2 * π)⁻¹ • ∫ t in -π..π, (κ t : ℂ) * f t).im =
      (2 * π)⁻¹ • ∫ t in -π..π, κ t * (f t).im := by
  have hi : IntervalIntegrable (fun t ↦ (κ t : ℂ) * f t) MeasureTheory.volume (-π) π :=
    ((Complex.continuous_ofReal.comp hκ).mul hf).intervalIntegrable _ _
  rw [Complex.smul_im]
  congr 1
  refine (Complex.imCLM.intervalIntegral_comp_comm hi).symm.trans ?_
  apply intervalIntegral.integral_congr
  intro t _
  simp

/-- The norm of a rotation average with a real kernel bounded by `M`, piece by piece. -/
private theorem normStarStar_rotationAverage_le (hw : IsVortexProfile w) {κ : ℝ → ℝ}
    (hκ : Continuous κ) {M : ℝ} (hM0 : 0 < M) (hM : ∀ t, |κ t| ≤ M) {g h : ℝ² → ℂ}
    (hg : Continuous g)
    (h1 : ∀ a : ℝ, (∀ y : ℝ², ‖y‖ ≤ 2 → ‖h y‖ ≤ a) → ∀ y : ℝ², ‖y‖ ≤ 2 → ‖g y‖ ≤ a)
    (h2 : ∀ b : ℝ, (∀ y : ℝ², 2 ≤ ‖y‖ → |(psi w h y).re| ≤ b / ‖y‖ ^ 2) →
      ∀ y : ℝ², 2 ≤ ‖y‖ → |(psi w g y).re| ≤ b / ‖y‖ ^ 2)
    (h3 : ∀ d : ℝ, (∀ y : ℝ², 2 ≤ ‖y‖ → |(psi w h y).im| ≤ d) →
      ∀ y : ℝ², 2 ≤ ‖y‖ → |(psi w g y).im| ≤ d) :
    normStarStar w (rotationAverage (fun t ↦ (κ t : ℂ)) g) ≤
      ENNReal.ofReal M * normStarStar w h := by
  by_cases hT : normStarStar w h = ⊤
  · rw [hT, ENNReal.mul_top (by simpa using hM0)]
    exact le_top
  set S1 := ⨆ (x : ℝ²) (_ : ‖x‖ ≤ 2), ‖h x‖ₑ with hS1
  set S2 := ⨆ (x : ℝ²) (_ : 2 ≤ ‖x‖), ENNReal.ofReal (‖x‖ ^ 2 * |(psi w h x).re|) with hS2
  set S3 := ⨆ (x : ℝ²) (_ : 2 ≤ ‖x‖), ‖(psi w h x).im‖ₑ with hS3
  have hN : normStarStar w h = S1 + S2 + S3 := rfl
  rw [hN] at hT ⊢
  have hS1t : S1 ≠ ⊤ := fun e ↦ hT (by simp [e])
  have hS2t : S2 ≠ ⊤ := fun e ↦ hT (by simp [e])
  have hS3t : S3 ≠ ⊤ := fun e ↦ hT (by simp [e])
  have b1 : ∀ y : ℝ², ‖y‖ ≤ 2 → ‖h y‖ ≤ S1.toReal := fun y hy ↦ by
    rw [← toReal_enorm]
    exact ENNReal.toReal_mono hS1t (le_iSup₂ (f := fun (y : ℝ²) (_ : ‖y‖ ≤ 2) ↦ ‖h y‖ₑ) y hy)
  have b2 : ∀ y : ℝ², 2 ≤ ‖y‖ → |(psi w h y).re| ≤ S2.toReal / ‖y‖ ^ 2 := fun y hy ↦ by
    have := ENNReal.toReal_mono hS2t (le_iSup₂ (f := fun (y : ℝ²) (_ : 2 ≤ ‖y‖) ↦
      ENNReal.ofReal (‖y‖ ^ 2 * |(psi w h y).re|)) y hy)
    rw [ENNReal.toReal_ofReal (by positivity)] at this
    rw [le_div_iff₀' (by positivity)]
    exact this
  have b3 : ∀ y : ℝ², 2 ≤ ‖y‖ → |(psi w h y).im| ≤ S3.toReal := fun y hy ↦ by
    rw [← Real.norm_eq_abs, ← toReal_enorm]
    exact ENNReal.toReal_mono hS3t
      (le_iSup₂ (f := fun (y : ℝ²) (_ : 2 ≤ ‖y‖) ↦ ‖(psi w h y).im‖ₑ) y hy)
  have g1 := h1 _ b1
  have g2 := h2 _ b2
  have g3 := h3 _ b3
  have c1 : ∀ x : ℝ², ‖x‖ ≤ 2 →
      ‖rotationAverage (fun t ↦ (κ t : ℂ)) g x‖ ≤ M * S1.toReal := by
    intro x hx
    rw [rotationAverage]
    apply norm_smul_integral_le
    intro t
    rw [norm_mul, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, Complex.norm_real,
      Real.norm_eq_abs]
    exact mul_le_mul (hM t) (g1 _ (by rwa [LinearIsometryEquiv.norm_map])) (norm_nonneg _)
      hM0.le
  have c2 : ∀ x : ℝ², 2 ≤ ‖x‖ →
      |(psi w (rotationAverage (fun t ↦ (κ t : ℂ)) g) x).re| ≤ M * S2.toReal / ‖x‖ ^ 2 := by
    intro x hx
    obtain ⟨θ, hθ⟩ := EuclideanSpace.exists_polar x
    have hr : 0 < ‖x‖ := by linarith
    conv_lhs => rw [← hθ]
    rw [psi_rotationAverage_polar w,
      re_average hκ (f := fun t ↦ psi w g (polar ‖x‖ (θ - t)))
        ((hw.continuous_psi_polar hg hr).comp (continuous_const.sub continuous_id)),
      ← Real.norm_eq_abs, mul_div_assoc]
    apply norm_smul_integral_le
    intro t
    rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
    have := g2 (polar ‖x‖ (θ - t)) (by rw [EuclideanSpace.norm_polar_of_pos hr]; exact hx)
    rw [EuclideanSpace.norm_polar_of_pos hr] at this
    exact mul_le_mul (hM t) this (abs_nonneg _) hM0.le
  have c3 : ∀ x : ℝ², 2 ≤ ‖x‖ →
      |(psi w (rotationAverage (fun t ↦ (κ t : ℂ)) g) x).im| ≤ M * S3.toReal := by
    intro x hx
    obtain ⟨θ, hθ⟩ := EuclideanSpace.exists_polar x
    have hr : 0 < ‖x‖ := by linarith
    conv_lhs => rw [← hθ]
    rw [psi_rotationAverage_polar w,
      im_average hκ (f := fun t ↦ psi w g (polar ‖x‖ (θ - t)))
        ((hw.continuous_psi_polar hg hr).comp (continuous_const.sub continuous_id)),
      ← Real.norm_eq_abs]
    apply norm_smul_integral_le
    intro t
    rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
    exact mul_le_mul (hM t) (g3 _ (by rwa [EuclideanSpace.norm_polar_of_pos hr]))
      (abs_nonneg _) hM0.le
  refine (normStarStar_le_of_bounds (w := w) c1 c2 c3).trans (le_of_eq ?_)
  rw [ENNReal.ofReal_mul hM0.le, ENNReal.ofReal_mul hM0.le, ENNReal.ofReal_mul hM0.le,
    ENNReal.ofReal_toReal hS1t, ENNReal.ofReal_toReal hS2t, ENNReal.ofReal_toReal hS3t]
  ring

/-- **Norm of the mode-`0` piece** (blueprint F6): `‖h⁰‖_** ≤ ‖h‖_**`. -/
theorem IsVortexProfile.normStarStar_modeZeroProjection_le (hw : IsVortexProfile w)
    {h : ℝ² → ℂ} (hh : Continuous h) :
    normStarStar w (modeZeroProjection h) ≤ normStarStar w h := by
  have key := normStarStar_rotationAverage_le hw (κ := fun _ ↦ 1) continuous_const one_pos
    (fun _ ↦ by simp) hh (h := h) (fun _ ha ↦ ha) (fun _ hb ↦ hb) (fun _ hd ↦ hd)
  simpa [modeZeroProjection] using key

private theorem psi_symm_part (h : ℝ² → ℂ) (s : ℂ) (y : ℝ²) :
    psi w (fun x ↦ (h x + s * reflectionConj h x) / 2) y =
      (psi w h y + s * starRingEnd ℂ (psi w h (planeReflection y))) / 2 := by
  rw [← psi_reflectionConj w]
  simp only [psi]
  ring

/-- **Norm of the mode-`k` pieces** (blueprint F6): `‖hˡₖ‖_** ≤ 2‖h‖_**`. -/
theorem IsVortexProfile.normStarStar_lowModeProjection_le (hw : IsVortexProfile w)
    {h : ℝ² → ℂ} (hh : Continuous h) (k : ℕ) (l : ModeType) :
    normStarStar w (lowModeProjection k l h) ≤ 2 * normStarStar w h := by
  have hs : (l.sign : ℝ) = 1 ∨ (l.sign : ℝ) = -1 := by cases l <;> simp [ModeType.sign]
  have hre (y : ℝ²) : (psi w (fun x ↦ (h x + (l.sign : ℂ) * reflectionConj h x) / 2) y).re =
      ((psi w h y).re + l.sign * (psi w h (planeReflection y)).re) / 2 := by
    rw [psi_symm_part]
    simp only [Complex.div_ofNat_re, Complex.add_re, Complex.re_ofReal_mul, Complex.conj_re]
  have him (y : ℝ²) : (psi w (fun x ↦ (h x + (l.sign : ℂ) * reflectionConj h x) / 2) y).im =
      ((psi w h y).im - l.sign * (psi w h (planeReflection y)).im) / 2 := by
    rw [psi_symm_part]
    simp only [Complex.div_ofNat_im, Complex.add_im, Complex.im_ofReal_mul, Complex.conj_im]
    ring
  have key := normStarStar_rotationAverage_le hw (κ := fun t ↦ 2 * cos (k * t)) (by fun_prop)
    two_pos (fun t ↦ by
      rw [abs_mul, abs_two]
      have := abs_cos_le_one (k * t)
      linarith) (continuous_symm_part hh l) (h := h) ?_ ?_ ?_
  · simpa [lowModeProjection] using key
  · intro a ha y hy
    have e1 := ha y hy
    have e2 := ha (planeReflection y) (by rwa [LinearIsometryEquiv.norm_map])
    have e3 : ‖h y + (l.sign : ℂ) * reflectionConj h y‖ ≤ ‖h y‖ + ‖h (planeReflection y)‖ := by
      refine (norm_add_le _ _).trans (le_of_eq ?_)
      rw [norm_mul, norm_sign, one_mul, reflectionConj, norm_neg, Complex.norm_conj]
    rw [norm_div, Complex.norm_two]
    linarith
  · intro b hb y hy
    have e1 := abs_le.mp (hb y hy)
    have e2 := abs_le.mp (hb (planeReflection y) (by rwa [LinearIsometryEquiv.norm_map]))
    rw [LinearIsometryEquiv.norm_map] at e2
    rw [hre, abs_le]
    rcases hs with hs | hs <;> rw [hs] <;> constructor <;> linarith
  · intro d hd y hy
    have e1 := abs_le.mp (hd y hy)
    have e2 := abs_le.mp (hd (planeReflection y) (by rwa [LinearIsometryEquiv.norm_map]))
    rw [him, abs_le]
    rcases hs with hs | hs <;> rw [hs] <;> constructor <;> linarith

/-- **Norm of the high-mode datum** (blueprint F6): `‖H‖_** ≤ 10‖h‖_**`. -/
theorem IsVortexProfile.normStarStar_highModeRemainder_le (hw : IsVortexProfile w)
    {h : ℝ² → ℂ} (hh : Continuous h) :
    normStarStar w (highModeRemainder h) ≤ 10 * normStarStar w h := by
  set P := modeZeroProjection h
  set A₁ := lowModeProjection 1 .one h
  set B₁ := lowModeProjection 1 .two h
  set A₂ := lowModeProjection 2 .one h
  set B₂ := lowModeProjection 2 .two h
  have hfun : highModeRemainder h = h - P - (A₁ + B₁) - (A₂ + B₂) :=
    funext (highModeRemainder_eq_sub h)
  have n0 : normStarStar w P ≤ normStarStar w h :=
    IsVortexProfile.normStarStar_modeZeroProjection_le hw hh
  have n1 : normStarStar w A₁ ≤ 2 * normStarStar w h :=
    IsVortexProfile.normStarStar_lowModeProjection_le hw hh 1 .one
  have n2 : normStarStar w B₁ ≤ 2 * normStarStar w h :=
    IsVortexProfile.normStarStar_lowModeProjection_le hw hh 1 .two
  have n3 : normStarStar w A₂ ≤ 2 * normStarStar w h :=
    IsVortexProfile.normStarStar_lowModeProjection_le hw hh 2 .one
  have n4 : normStarStar w B₂ ≤ 2 * normStarStar w h :=
    IsVortexProfile.normStarStar_lowModeProjection_le hw hh 2 .two
  rw [hfun]
  calc normStarStar w (h - P - (A₁ + B₁) - (A₂ + B₂))
      ≤ normStarStar w (h - P - (A₁ + B₁)) + normStarStar w (A₂ + B₂) :=
        normStarStar_sub_le w _ _
    _ ≤ (normStarStar w (h - P) + normStarStar w (A₁ + B₁)) +
          (normStarStar w A₂ + normStarStar w B₂) :=
        add_le_add (normStarStar_sub_le w _ _) (normStarStar_add_le w _ _)
    _ ≤ ((normStarStar w h + normStarStar w P) + (normStarStar w A₁ + normStarStar w B₁)) +
          (normStarStar w A₂ + normStarStar w B₂) :=
        add_le_add_left (add_le_add (normStarStar_sub_le w _ _) (normStarStar_add_le w _ _)) _
    _ ≤ ((normStarStar w h + normStarStar w h) +
          (2 * normStarStar w h + 2 * normStarStar w h)) +
          (2 * normStarStar w h + 2 * normStarStar w h) := by
        gcongr
    _ = 10 * normStarStar w h := by ring

end GLSolvability
