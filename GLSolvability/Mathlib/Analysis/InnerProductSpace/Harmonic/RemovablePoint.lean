/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
import GLSolvability.Mathlib.Analysis.InnerProductSpace.GreenIdentity
import GLSolvability.Mathlib.Analysis.InnerProductSpace.Harmonic.CircleMean
import GLSolvability.Mathlib.Analysis.InnerProductSpace.Harmonic.Weyl
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

/-!
# Removable point for bounded harmonic functions in the plane

Node M12 of `BLUEPRINT.md`: a bounded function harmonic on the punctured disc `0 < |x| < a` in `ℝ²`
agrees there with a function harmonic on the whole disc.

For test functions vanishing at the origin, the error from a shrinking cutoff tends to zero.
A radial bump accounts for the value of a general test function at the origin. Its Laplacian
pairs to zero with `u` because the circle means of `u` are constant. Weyl's lemma (M11) then
gives the harmonic extension.

## Main results

* `exists_harmonicOnNhd_eqOn_of_bounded`
-/

open Metric Set Filter MeasureTheory Function InnerProductSpace Real
open scoped Topology Laplacian ContDiff

noncomputable section

private abbrev Plane := EuclideanSpace ℝ (Fin 2)

private theorem laplacian_support (f : Plane → ℝ) : tsupport (Δ f) ⊆ tsupport f := by
  apply closure_minimal _ isClosed_closure
  intro x hx
  by_contra hn
  have he : f =ᶠ[𝓝 x] fun _ => 0 := by
    filter_upwards [(isClosed_tsupport f).isOpen_compl.mem_nhds hn] with y hy
      using image_eq_zero_of_notMem_tsupport hy
  exact hx ((laplacian_congr_nhds he).self_of_nhds.trans (by simp))

private theorem continuous_laplacian {f : Plane → ℝ} (hf : ContDiff ℝ 2 f) :
    Continuous (Δ f) := by
  rw [laplacian_eq_iteratedFDeriv_stdOrthonormalBasis]
  refine continuous_finsetSum _ fun i _ => ?_
  have h := hf.continuous_iteratedFDeriv'
  fun_prop

private theorem laplacian_scale {f : Plane → ℝ} (hf : ContDiff ℝ 2 f) (c : ℝ) (x : Plane) :
    Δ (fun y => f (c • y)) x = c ^ 2 * Δ f (c • x) := by
  let l := c • ContinuousLinearMap.id ℝ Plane
  have hl (y : Plane) : l y = c • y := rfl
  let b := EuclideanSpace.basisFun (Fin 2) ℝ
  have hd : iteratedFDeriv ℝ 2 (fun y => f (c • y)) x =
      (iteratedFDeriv ℝ 2 f (c • x)).compContinuousLinearMap (fun _ => l) :=
    l.iteratedFDeriv_comp_right hf x (by norm_num)
  rw [laplacian_eq_iteratedFDeriv_orthonormalBasis _ b,
    laplacian_eq_iteratedFDeriv_orthonormalBasis f b]
  simp only [hd, Finset.mul_sum, ContinuousMultilinearMap.compContinuousLinearMap_apply, hl]
  apply Finset.sum_congr rfl
  intro i _
  change iteratedFDeriv ℝ 2 f (c • x) (fun j => (fun _ : Fin 2 => c) j • ![b i, b i] j) = _
  rw [ContinuousMultilinearMap.map_smul_univ]
  simp [smul_eq_mul]

private abbrev D (f : Plane → ℝ) (d x : Plane) := fderiv ℝ f x d

private theorem directional_twice {f : Plane → ℝ} (hf : ContDiff ℝ 2 f) (d x : Plane) :
    D (D f d) d x = iteratedFDeriv ℝ 2 f x ![d, d] := by
  have hd : ContDiff ℝ 1 (fderiv ℝ f) := hf.fderiv_right (by norm_num)
  rw [iteratedFDeriv_two_apply]
  change fderiv ℝ (fun y => fderiv ℝ f y d) x d = _
  rw [fderiv_clm_apply (hd.differentiable (by norm_num) x) (differentiableAt_const d)]
  simp

private theorem laplacian_mul {f g : Plane → ℝ} (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g)
    (x : Plane) :
    Δ (f * g) x = f x * Δ g x + Δ f x * g x +
      2 * ∑ i : Fin 2, D f (EuclideanSpace.basisFun (Fin 2) ℝ i) x *
        D g (EuclideanSpace.basisFun (Fin 2) ℝ i) x := by
  let b := EuclideanSpace.basisFun (Fin 2) ℝ
  have hd (d : Plane) : D (f * g) d = f * D g d + D f d * g := by
    funext y
    have h := ((hf.differentiable (by norm_num) y).hasFDerivAt.mul
      (hg.differentiable (by norm_num) y).hasFDerivAt).fderiv
    change (fderiv ℝ (f * g) y) d = _
    rw [h]
    simp [D, mul_comm]
  have hf₁ (d : Plane) : Differentiable ℝ (D f d) :=
    ((show ContDiff ℝ 1 (fderiv ℝ f) from hf.fderiv_right (by norm_num)).clm_apply
      contDiff_const).differentiable (by norm_num)
  have hg₁ (d : Plane) : Differentiable ℝ (D g d) :=
    ((show ContDiff ℝ 1 (fderiv ℝ g) from hg.fderiv_right (by norm_num)).clm_apply
      contDiff_const).differentiable (by norm_num)
  have htt (d : Plane) :
      D (D (f * g) d) d x =
        f x * D (D g d) d x + D (D f d) d x * g x + 2 * (D f d x * D g d x) := by
    have h₁ := (hf.differentiable (by norm_num) x).hasFDerivAt.mul (hg₁ d x).hasFDerivAt
    have h₂ := (hf₁ d x).hasFDerivAt.mul (hg.differentiable (by norm_num) x).hasFDerivAt
    have h := (h₁.add h₂).fderiv
    simp only [D, hd]
    rw [h]
    simp only [add_apply, smul_apply, smul_eq_mul, mul_comm]
    ring
  rw [laplacian_eq_iteratedFDeriv_orthonormalBasis (f * g) b,
    laplacian_eq_iteratedFDeriv_orthonormalBasis f b,
    laplacian_eq_iteratedFDeriv_orthonormalBasis g b]
  have hfg : ContDiff ℝ 2 (f * g) := hf.mul hg
  have he (i : Fin 2) : iteratedFDeriv ℝ 2 (f * g) x ![b i, b i] =
      f x * D (D g (b i)) (b i) x + D (D f (b i)) (b i) x * g x +
        2 * (D f (b i) x * D g (b i) x) :=
    (directional_twice hfg (b i) x).symm.trans (htt (b i))
  simp only [he, ← directional_twice hf, ← directional_twice hg,
    Finset.sum_add_distrib, Finset.mul_sum, Finset.sum_mul]
  rfl

private theorem exists_deriv_laplacian_bound {f : Plane → ℝ} (hf : ContDiff ℝ 2 f)
    (hfc : HasCompactSupport f) :
    ∃ B : ℝ, 0 ≤ B ∧ (∀ x, ‖fderiv ℝ f x‖ ≤ B) ∧ (∀ x, |Δ f x| ≤ B) := by
  have hc : HasCompactSupport (Δ f) :=
    hfc.of_isClosed_subset (isClosed_tsupport _) (laplacian_support f)
  obtain ⟨A, hA⟩ := (hfc.fderiv ℝ).exists_bound_of_continuous (hf.continuous_fderiv (by norm_num))
  obtain ⟨B, hB⟩ := hc.exists_bound_of_continuous (continuous_laplacian hf)
  exact ⟨max (max A B) 0, le_max_right _ _,
    fun x => (hA x).trans (le_max_of_le_left (le_max_left _ _)),
    fun x => (hB x).trans (le_max_of_le_left (le_max_right _ _))⟩

private noncomputable def unitBump : ContDiffBump (0 : ℝ) :=
  ⟨1 / 4, 1, by norm_num, by norm_num⟩

private def β (x : Plane) : ℝ := unitBump (‖x‖ ^ 2)

private theorem β_smooth : ContDiff ℝ ∞ β := unitBump.contDiff.comp (contDiff_norm_sq ℝ)

private theorem β_one {x : Plane} (hx : ‖x‖ ≤ 1 / 2) : β x = 1 := by
  apply unitBump.one_of_mem_closedBall
  rw [mem_closedBall, dist_zero_right, Real.norm_of_nonneg (sq_nonneg _)]
  change ‖x‖ ^ 2 ≤ 1 / 4
  nlinarith only [hx, norm_nonneg x]

private theorem β_support : tsupport β ⊆ closedBall (0 : Plane) 1 := by
  apply closure_minimal _ isClosed_closedBall
  intro x hx
  have hx' : ‖x‖ ^ 2 ∈ support (unitBump : ℝ → ℝ) := hx
  rw [unitBump.support_eq, mem_ball_zero_iff, Real.norm_of_nonneg (sq_nonneg _)] at hx'
  change ‖x‖ ^ 2 < 1 at hx'
  exact mem_closedBall_zero_iff.mpr (by nlinarith only [hx', norm_nonneg x])

private def scaledBump (r : ℝ) (x : Plane) : ℝ := β (r⁻¹ • x)

private theorem scaledBump_smooth (r : ℝ) : ContDiff ℝ ∞ (scaledBump r) :=
  β_smooth.comp ((r⁻¹ • ContinuousLinearMap.id ℝ Plane).contDiff)

private theorem contDiff_two_of_smooth {f : Plane → ℝ} (hf : ContDiff ℝ ∞ f) : ContDiff ℝ 2 f :=
  hf.of_le (WithTop.coe_le_coe.mpr le_top)

private theorem scaledBump_support {r : ℝ} (hr : 0 < r) :
    tsupport (scaledBump r) ⊆ closedBall (0 : Plane) r := by
  apply closure_minimal _ isClosed_closedBall
  intro x hx
  have h := mem_closedBall_zero_iff.mp (β_support (subset_tsupport β hx))
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hr), ← div_eq_inv_mul] at h
  exact mem_closedBall_zero_iff.mpr ((div_le_iff₀ hr).mp h |>.trans_eq (one_mul _))

private theorem scaledBump_one {r : ℝ} (hr : 0 < r) {x : Plane}
    (hx : x ∈ ball (0 : Plane) (r / 2)) : scaledBump r x = 1 := by
  apply β_one
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hr), ← div_eq_inv_mul]
  exact (div_le_iff₀ hr).mpr (by linarith only [mem_ball_zero_iff.mp hx])

private theorem integrable_mul_laplacian {u f : Plane → ℝ} {M : ℝ} (hu : Measurable u)
    (hM : ∀ x, |u x| ≤ M) (hf : ContDiff ℝ 2 f) (hfc : HasCompactSupport f) :
    Integrable (fun x => u x * Δ f x) := by
  have hi : Integrable (Δ f) := (continuous_laplacian hf).integrable_of_hasCompactSupport
    (hfc.of_isClosed_subset (isClosed_tsupport _) (laplacian_support f))
  exact hi.bdd_mul hu.aestronglyMeasurable (Eventually.of_forall hM)

private theorem integral_mul_laplacian_scaledBump {u : Plane → ℝ} {M a r c : ℝ}
    (hu : Measurable u) (hM : ∀ x, |u x| ≤ M) (hr : 0 < r) (hra : r < a)
    (hmean : ∀ t ∈ Ioo (0 : ℝ) a,
      (2 * π)⁻¹ * ∫ θ in -π..π, u (EuclideanSpace.polar t θ) = c) :
    (∫ x, u x * Δ (scaledBump r) x) = 0 := by
  let k := scaledBump r
  have hk : ContDiff ℝ 2 k := contDiff_two_of_smooth (scaledBump_smooth r)
  have hkc : HasCompactSupport k :=
    (isCompact_closedBall _ _).of_isClosed_subset (isClosed_tsupport k) (scaledBump_support hr)
  have hki : Integrable (Δ k) := (continuous_laplacian hk).integrable_of_hasCompactSupport
    (hkc.of_isClosed_subset (isClosed_tsupport _) (laplacian_support k))
  have hzero : (∫ x, Δ k x) = 0 := by
    simpa using integral_mul_laplacian_eq_integral_laplacian_mul (μ := volume)
      (U := univ) isOpen_univ (u := fun _ => 1) (η := k) (fun _ _ => contDiffAt_const)
      hk hkc (subset_univ _)
  rw [EuclideanSpace.integral_eq_integral_polar_iterated (integrable_mul_laplacian hu hM hk hkc)]
  have hpolar (t θ : ℝ) : k (EuclideanSpace.polar t θ) = unitBump ((r⁻¹ * t) ^ 2) := by
    simp [k, scaledBump, β, norm_smul, EuclideanSpace.norm_polar, Real.norm_eq_abs, mul_pow, sq_abs]
  let p (t : ℝ) := unitBump ((r⁻¹ * t) ^ 2)
  let L (t : ℝ) := deriv (deriv p) t + t⁻¹ * deriv p t
  have hLap (t : ℝ) (ht : 0 < t) (θ : ℝ) : Δ k (EuclideanSpace.polar t θ) = L t := by
    have he : (fun s => k (EuclideanSpace.polar s θ)) = p := funext fun s => hpolar s θ
    have he' : (fun φ => k (EuclideanSpace.polar t φ)) = fun _ => p t :=
      funext fun φ => hpolar t φ
    rw [laplacian_eq_polar ht.ne' hk.contDiffAt, he, he']
    simp [L, smul_eq_mul]
  have hEq :
      (∫ t in Ioi (0 : ℝ), ∫ θ in Ioo (-π) π,
        t * (u (EuclideanSpace.polar t θ) * Δ k (EuclideanSpace.polar t θ))) =
      c * ∫ t in Ioi (0 : ℝ), ∫ θ in Ioo (-π) π, t * Δ k (EuclideanSpace.polar t θ) := by
    rw [← integral_const_mul]
    apply setIntegral_congr_fun measurableSet_Ioi
    intro t ht
    by_cases hta : t < a
    · have hmean' : (∫ θ in Ioo (-π) π, u (EuclideanSpace.polar t θ)) = (2 * π) * c := by
        have he := hmean t ⟨ht, hta⟩
        rw [intervalIntegral.integral_of_le (neg_lt_self pi_pos).le, integral_Ioc_eq_integral_Ioo,
          ← div_eq_inv_mul, div_eq_iff two_pi_pos.ne'] at he
        exact he.trans (mul_comm _ _)
      simp_rw [hLap t ht]
      simp_rw [← mul_assoc, mul_comm t (u _), mul_assoc]
      rw [integral_mul_const, hmean', setIntegral_const,
        volume_real_Ioo_of_le (neg_lt_self pi_pos).le, smul_eq_mul]
      ring
    · have hz (θ : ℝ) : Δ k (EuclideanSpace.polar t θ) = 0 := by
        apply image_eq_zero_of_notMem_tsupport
        intro hx
        have hnorm := mem_closedBall_zero_iff.mp (scaledBump_support hr (laplacian_support k hx))
        rw [EuclideanSpace.norm_polar, abs_of_pos ht] at hnorm
        exact hta (hnorm.trans_lt hra)
      simp [hz]
  change (∫ t in Ioi (0 : ℝ), ∫ θ in Ioo (-π) π,
    t * (u (EuclideanSpace.polar t θ) * Δ k (EuclideanSpace.polar t θ))) = 0
  have hki' := EuclideanSpace.integral_eq_integral_polar_iterated hki
  change (∫ x, Δ k x) = ∫ t in Ioi (0 : ℝ), ∫ θ in Ioo (-π) π,
    t * Δ k (EuclideanSpace.polar t θ) at hki'
  rw [hEq, ← hki', hzero, mul_zero]

private theorem norm_integral_mul_laplacian_cutoff_le {u η : Plane → ℝ} {M r A B : ℝ}
    (hM : ∀ x, |u x| ≤ M) (hM₀ : 0 ≤ M) (hr : 0 < r) (hr₁ : r ≤ 1)
    (hη : ContDiff ℝ 2 η) (hη₀ : η 0 = 0) (hA₀ : 0 ≤ A) (hB₀ : 0 ≤ B)
    (hDη : ∀ x, ‖fderiv ℝ η x‖ ≤ A) (hLη : ∀ x, |Δ η x| ≤ A)
    (hDβ : ∀ x, ‖fderiv ℝ β x‖ ≤ B) (hLβ : ∀ x, |Δ β x| ≤ B) :
    ‖∫ x, u x * Δ (η * scaledBump r) x‖ ≤
      (M * (5 * A * B + A) * volume.real (closedBall (0 : Plane) 1)) * r := by
  let k := scaledBump r
  have hk : ContDiff ℝ 2 k := contDiff_two_of_smooth (scaledBump_smooth r)
  have hks : tsupport (Δ (η * k)) ⊆ closedBall (0 : Plane) r :=
    (laplacian_support _).trans (tsupport_mul_subset_right.trans (scaledBump_support hr))
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := closedBall (0 : Plane) r)
    (fun x hx => by rw [image_eq_zero_of_notMem_tsupport (fun h => hx (hks h)), mul_zero])]
  have hbd (x : Plane) (hx : x ∈ closedBall (0 : Plane) r) :
      ‖u x * Δ (η * k) x‖ ≤ M * ((5 * A * B + A) / r) := by
    have hηx : |η x| ≤ A * r := by
      have hh := convex_univ.norm_image_sub_le_of_norm_fderiv_le
        (fun y _ => hη.differentiable (by norm_num) y) (fun y _ => hDη y)
        (mem_univ (0 : Plane)) (mem_univ x)
      rw [hη₀, sub_zero, sub_zero, Real.norm_eq_abs] at hh
      exact hh.trans (mul_le_mul_of_nonneg_left (mem_closedBall_zero_iff.mp hx) hA₀)
    have hLk : |Δ k x| ≤ r⁻¹ ^ 2 * B := by
      change |Δ (fun y => β (r⁻¹ • y)) x| ≤ _
      rw [laplacian_scale (contDiff_two_of_smooth β_smooth), abs_mul, abs_of_nonneg (sq_nonneg _)]
      exact mul_le_mul_of_nonneg_left (hLβ _) (sq_nonneg _)
    have hDk (d : Plane) (hd : ‖d‖ = 1) : |D k d x| ≤ r⁻¹ * B := by
      have h := ((contDiff_two_of_smooth β_smooth).differentiable (by norm_num)
        (r⁻¹ • x)).hasFDerivAt.comp x
        ((r⁻¹ • ContinuousLinearMap.id ℝ Plane).hasFDerivAt)
      have he : fderiv ℝ k x = _ := h.fderiv
      change |fderiv ℝ k x d| ≤ _
      rw [he]
      simp only [ContinuousLinearMap.comp_apply, smul_apply, ContinuousLinearMap.id_apply,
        map_smul, smul_eq_mul, abs_mul, abs_of_pos (inv_pos.mpr hr)]
      apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr hr.le)
      have hh := ((fderiv ℝ β (r⁻¹ • x)).le_opNorm d).trans
        (mul_le_mul_of_nonneg_right (hDβ _) (norm_nonneg d))
      simpa only [Real.norm_eq_abs, hd, mul_one] using hh
    have hprod₁ : |η x * Δ k x| ≤ A * B / r := by
      rw [abs_mul]
      refine (mul_le_mul hηx hLk (abs_nonneg _) (by positivity)).trans_eq ?_
      field_simp
    have hprod₂ : |Δ η x * k x| ≤ A := by
      have hnonneg : 0 ≤ k x := unitBump.nonneg
      rw [abs_mul, abs_of_nonneg hnonneg]
      exact (mul_le_mul (hLη x) unitBump.le_one hnonneg hA₀).trans_eq (mul_one _)
    let b := EuclideanSpace.basisFun (Fin 2) ℝ
    have hprod₃ (i : Fin 2) : |D η (b i) x * D k (b i) x| ≤ A * B / r := by
      have hηi : |D η (b i) x| ≤ A := by
        simpa only [Real.norm_eq_abs, b.norm_eq_one, mul_one] using
          ((fderiv ℝ η x).le_opNorm (b i)).trans
            (mul_le_mul_of_nonneg_right (hDη x) (norm_nonneg _))
      rw [abs_mul]
      refine (mul_le_mul hηi (hDk _ (b.norm_eq_one i)) (abs_nonneg _) hA₀).trans_eq ?_
      ring
    have hAr : A ≤ A / r := (le_div_iff₀ hr).mpr (mul_le_of_le_one_right hA₀ hr₁)
    have hsum : |Δ (η * k) x| ≤ (5 * A * B + A) / r := by
      rw [laplacian_mul hη hk, Fin.sum_univ_two]
      have h₁ := abs_le.mp hprod₁
      have h₂ := abs_le.mp hprod₂
      have h₃ := abs_le.mp (hprod₃ 0)
      have h₄ := abs_le.mp (hprod₃ 1)
      dsimp only [b] at h₃ h₄
      rw [add_div, mul_assoc 5 A B, mul_div_assoc 5]
      exact abs_le.mpr ⟨by linarith only [h₁.1, h₂.1, h₃.1, h₄.1, hAr],
        by linarith only [h₁.2, h₂.2, h₃.2, h₄.2, hAr]⟩
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul (hM x) hsum (abs_nonneg _) hM₀
  have hvol : volume.real (closedBall (0 : Plane) r) =
      r ^ 2 * volume.real (closedBall (0 : Plane) 1) := by
    rw [Measure.addHaar_real_closedBall' volume 0 hr.le]
    simp [Plane]
  refine (norm_setIntegral_le_of_norm_le_const measure_closedBall_lt_top hbd).trans_eq ?_
  rw [hvol]
  field_simp

private theorem integral_mul_laplacian_sub {u f g : Plane → ℝ} {M : ℝ} (hu : Measurable u)
    (hM : ∀ x, |u x| ≤ M) (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g)
    (hfc : HasCompactSupport f) (hgc : HasCompactSupport g) :
    (∫ x, u x * Δ (f - g) x) = (∫ x, u x * Δ f x) - ∫ x, u x * Δ g x := by
  have he (x : Plane) := hf.contDiffAt.laplacian_sub (x := x) hg.contDiffAt
  simp_rw [he, mul_sub]
  exact integral_sub (integrable_mul_laplacian hu hM hf hfc)
    (integrable_mul_laplacian hu hM hg hgc)

/-- **Removable point for bounded harmonic functions** (blueprint M12): if `u` is harmonic and
bounded on `0 < |x| < a` in `ℝ²`, it agrees there with a function harmonic on `|x| < a`. -/
theorem exists_harmonicOnNhd_eqOn_of_bounded {u : EuclideanSpace ℝ (Fin 2) → ℝ} {a M : ℝ}
    (hu : InnerProductSpace.HarmonicOnNhd u (ball 0 a \ {0}))
    (hM : ∀ x ∈ ball 0 a \ {0}, |u x| ≤ M) :
    ∃ v : EuclideanSpace ℝ (Fin 2) → ℝ, InnerProductSpace.HarmonicOnNhd v (ball 0 a) ∧
      Set.EqOn u v (ball 0 a \ {0}) := by
  by_cases ha : 0 < a
  · classical
    let U : Set Plane := sdiff (ball 0 a) {0}
    have hU : IsOpen U := isOpen_ball.sdiff isClosed_singleton
    have hsub : U ⊆ ball 0 a := sdiff_subset
    let w : Plane → ℝ := U.indicator u
    have huw : EqOn u w U := fun x hx => (indicator_of_mem hx u).symm
    have hwh : HarmonicOnNhd w U := by
      intro x hx
      apply (harmonicAt_congr_nhds (f₁ := u) (f₂ := w) ?_).mp (hu x hx)
      have he : ∀ᶠ y in 𝓝 x, y ∈ U := hU.mem_nhds hx
      exact he.mono huw
    have huc : ContinuousOn u U := hu.contDiffOn.continuousOn
    have hw : Measurable w := by
      rw [show w = U.piecewise u 0 from piecewise_eq_indicator.symm]
      exact huc.measurable_piecewise continuousOn_const hU.measurableSet
    have hM₀ : 0 ≤ M := by
      let x := EuclideanSpace.polar (a / 2) 0
      have hxnorm : ‖x‖ = a / 2 := (EuclideanSpace.norm_polar _ _).trans (abs_of_pos (half_pos ha))
      have hx : x ∈ U := ⟨mem_ball_zero_iff.mpr (hxnorm.trans_lt (half_lt_self ha)), by
        have hn : ‖x‖ ≠ 0 := hxnorm.trans_ne (half_pos ha).ne'
        exact fun h => hn (by rw [mem_singleton_iff.mp h, norm_zero])⟩
      exact (abs_nonneg _).trans (hM x hx)
    have hwM (x : Plane) : |w x| ≤ M := by
      by_cases hx : x ∈ U
      · rw [← huw hx]
        exact hM x hx
      · simpa only [w, indicator_of_notMem hx, abs_zero] using hM₀
    have hwi : IntegrableOn w (ball 0 a) :=
      volume.integrableOn_of_bounded measure_ball_lt_top.ne hw.aestronglyMeasurable
        (Eventually.of_forall fun x => by simpa only [Real.norm_eq_abs] using hwM x)
    obtain ⟨c, hmean⟩ := exists_circleMean_eq_const_of_bounded hwh (fun x _ => hwM x)
    have hβc : HasCompactSupport β :=
      (isCompact_closedBall _ _).of_isClosed_subset (isClosed_tsupport β) β_support
    obtain ⟨B, hB₀, hDβ, hLβ⟩ := exists_deriv_laplacian_bound (contDiff_two_of_smooth β_smooth) hβc
    have hvanish (η : Plane → ℝ) (hη : ContDiff ℝ 2 η) (hηc : HasCompactSupport η)
        (hηs : tsupport η ⊆ ball 0 a) (hη₀ : η 0 = 0) : (∫ x, w x * Δ η x) = 0 := by
      obtain ⟨A, hA₀, hDη, hLη⟩ := exists_deriv_laplacian_bound hη hηc
      let C := M * (5 * A * B + A) * volume.real (closedBall (0 : Plane) 1)
      have hest (r : ℝ) (hr : 0 < r) (hr₁ : r ≤ 1) :
          ‖∫ x, w x * Δ η x‖ ≤ C * r := by
        let k := scaledBump r
        let ζ := η - η * k
        have hk : ContDiff ℝ 2 k := contDiff_two_of_smooth (scaledBump_smooth r)
        have hprod : tsupport (η * k) ⊆ tsupport η := tsupport_mul_subset_left
        have hprodc : HasCompactSupport (η * k) :=
          hηc.of_isClosed_subset (isClosed_tsupport _) hprod
        have hζs : tsupport ζ ⊆ tsupport η ∩ (ball (0 : Plane) (r / 2))ᶜ := by
          apply closure_minimal _ ((isClosed_tsupport η).inter isOpen_ball.isClosed_compl)
          intro x hx
          refine ⟨?_, ?_⟩
          · by_contra hn
            exact hx (by simp [ζ, image_eq_zero_of_notMem_tsupport hn])
          · intro hball
            exact hx (by simp [ζ, k, scaledBump_one hr hball])
        have hζU : tsupport ζ ⊆ U := by
          intro x hx
          refine ⟨hηs (hζs hx).1, ?_⟩
          rintro (rfl : x = 0)
          exact (hζs hx).2 (mem_ball_self (half_pos hr))
        have hζ : ContDiff ℝ 2 ζ := hη.sub (hη.mul hk)
        have hζc : HasCompactSupport ζ :=
          hηc.of_isClosed_subset (isClosed_tsupport _) (hζs.trans inter_subset_left)
        have hz : (∫ x, w x * Δ ζ x) = 0 := by
          rw [integral_mul_laplacian_eq_integral_laplacian_mul hU
            (fun x hx => (hwh x hx).1) hζ hζc hζU]
          apply integral_eq_zero_of_ae
          filter_upwards [] with x
          change Δ w x * ζ x = 0
          by_cases hx : x ∈ U
          · have he : Δ w x = 0 := (hwh x hx).2.self_of_nhds
            rw [he, zero_mul]
          · rw [image_eq_zero_of_notMem_tsupport (fun hz => hx (hζU hz)), mul_zero]
        have he : (∫ x, w x * Δ η x) = ∫ x, w x * Δ (η * k) x :=
          sub_eq_zero.mp
            ((integral_mul_laplacian_sub hw hwM hη (hη.mul hk) hηc hprodc).symm.trans hz)
        rw [he]
        exact norm_integral_mul_laplacian_cutoff_le hwM hM₀ hr hr₁ hη hη₀ hA₀ hB₀ hDη hLη hDβ hLβ
      have ht : Tendsto (fun r : ℝ => C * r) (𝓝[>] 0) (𝓝 0) := by
        have hid : Tendsto (id : ℝ → ℝ) (𝓝[>] 0) (𝓝 0) :=
          tendsto_id.mono_left nhdsWithin_le_nhds
        simpa only [id_eq, mul_zero] using hid.const_mul C
      apply norm_le_zero_iff.mp
      apply ge_of_tendsto ht
      have hp : ∀ᶠ r in 𝓝[>] (0 : ℝ), 0 < r := self_mem_nhdsWithin
      have hlt : ∀ᶠ r in 𝓝[>] (0 : ℝ), r < 1 :=
        nhdsWithin_le_nhds (eventually_lt_nhds zero_lt_one)
      filter_upwards [hp, hlt] with r hr hwr using hest r hr hwr.le
    have hweak (η : Plane → ℝ) (hη : ContDiff ℝ ∞ η) (hηc : HasCompactSupport η)
        (hηs : tsupport η ⊆ ball 0 a) : (∫ x, w x * Δ η x) = 0 := by
      let k := scaledBump (a / 2)
      let g := η 0 • k
      have hk : ContDiff ℝ 2 k := contDiff_two_of_smooth (scaledBump_smooth _)
      have hks : tsupport k ⊆ closedBall (0 : Plane) (a / 2) := scaledBump_support (half_pos ha)
      have hkc : HasCompactSupport k :=
        (isCompact_closedBall _ _).of_isClosed_subset (isClosed_tsupport _) hks
      have hg : ContDiff ℝ 2 g := contDiff_const.smul hk
      have hgs : tsupport g ⊆ tsupport k := tsupport_smul_subset_right (fun _ => η 0) k
      have hgc : HasCompactSupport g := hkc.of_isClosed_subset (isClosed_tsupport _) hgs
      have hη₂ : ContDiff ℝ 2 η := contDiff_two_of_smooth hη
      have hηgs : tsupport (η - g) ⊆ tsupport η ∪ tsupport g := by
        apply closure_minimal _ ((isClosed_tsupport η).union (isClosed_tsupport g))
        intro x hx
        by_contra hn
        simp only [mem_union, not_or] at hn
        exact hx (by simp [image_eq_zero_of_notMem_tsupport hn.1,
          image_eq_zero_of_notMem_tsupport hn.2])
      have hηgc : HasCompactSupport (η - g) :=
        (hηc.union hgc).of_isClosed_subset (isClosed_tsupport _) hηgs
      have hηg₀ : (η - g) 0 = 0 := by
        have h := scaledBump_one (half_pos ha) (mem_ball_self (half_pos (half_pos ha)))
        simp [g, k, h]
      have hgs' := hgs.trans (hks.trans (closedBall_subset_ball (half_lt_self ha)))
      have he := hvanish (η - g) (hη₂.sub hg) hηgc (hηgs.trans (union_subset hηs hgs')) hηg₀
      have hkg : (∫ x, w x * Δ g x) = 0 := by
        have hh (x : Plane) : Δ g x = η 0 * Δ k x := laplacian_smul (η 0) hk.contDiffAt
        simp_rw [hh, mul_left_comm (w _) (η 0)]
        rw [integral_const_mul,
          integral_mul_laplacian_scaledBump hw hwM (half_pos ha) (half_lt_self ha) hmean, mul_zero]
      rw [integral_mul_laplacian_sub hw hwM hη₂ hg hηc hgc, hkg, sub_zero] at he
      exact he
    obtain ⟨v, hvc, hv, hva⟩ :=
      exists_harmonicOnNhd_ae_eq_of_integral_mul_laplacian_eq_zero isOpen_ball
        hwi.locallyIntegrableOn hweak
    refine ⟨v, hv, huw.trans (Measure.eqOn_open_of_ae_eq (μ := volume) ?_ hU
      hwh.contDiffOn.continuousOn (hvc.continuousOn.mono hsub))⟩
    exact (ae_restrict_iff' hU.measurableSet).mpr (hva.mono fun x hx hxU => hx (hsub hxU))
  · rw [ball_eq_empty.mpr (le_of_not_gt ha)]
    exact ⟨0, fun _ hx => hx.elim, fun _ hx => (sdiff_subset hx).elim⟩
