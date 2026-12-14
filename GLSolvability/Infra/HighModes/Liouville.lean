/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
import GLSolvability.Infra.Fourier.ModeODE
import GLSolvability.Infra.ModeSystem.Conjugacy
import GLSolvability.Infra.ModeSystem.Euler

/-!
# A Liouville theorem for the model operator

Node D4 of `BLUEPRINT.md` (the model (5.20) of the paper). A bounded `q`, of class `C²` on the
punctured plane, with modes `≥ 3` only, solving `Δq + (2/r)∂_r q + (2i/r²)∂_θ q = 0` (that is,
`reducedOp (fun r ↦ r⁻¹) 0 q = 0`) vanishes. Each mode coefficient solves the Euler system of K3
(F3 with `β = 1/r`, `γ = 0`; type 2 through K2's `J`), so it is a combination of
`r^{−k}`, `r^{k−2}`, `r^k`, `r^{−k−2}` times fixed vectors; for `k ≥ 3` boundedness at `0` and at
`∞` kills every term, and Fourier uniqueness (F5) gives `q = 0`.

## Main results

* `GLSolvability.eq_zero_of_bounded_euler`
* `GLSolvability.eq_zero_of_reducedOp_model_eq_zero`
-/

open Real Set
open EuclideanSpace (polar)

namespace GLSolvability

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

/-- If `|a| r^p ≤ C` for all `r ≥ 1`, with `p ≥ 1`, then `a = 0`. -/
private theorem eq_zero_of_mul_pow_le {a C : ℝ} {p : ℕ} (hp : p ≠ 0)
    (h : ∀ r : ℝ, 1 ≤ r → |a| * r ^ p ≤ C) : a = 0 := by
  by_contra ha
  have ha' : 0 < |a| := abs_pos.mpr ha
  have hr1 : 1 ≤ max 1 ((|C| + 1) / |a|) := le_max_left _ _
  have h1 : (|C| + 1) / |a| ≤ max 1 ((|C| + 1) / |a|) := le_max_right _ _
  have h2 := le_self_pow₀ hr1 hp
  rw [div_le_iff₀ ha'] at h1
  have h4 := h _ hr1
  have h5 := mul_le_mul_of_nonneg_left h2 ha'.le
  nlinarith [le_abs_self C]

/-- If `|a r^p + b r^{−s}| ≤ B` on `(0, ∞)` with `p, s ≥ 1`, then `a = b = 0`. -/
private theorem eq_zero_of_abs_le {a b B : ℝ} {p s : ℕ} (hp : p ≠ 0) (hs : s ≠ 0)
    (h : ∀ r : ℝ, 0 < r → |a * r ^ p + b * (r ^ s)⁻¹| ≤ B) : a = 0 ∧ b = 0 := by
  have ha : a = 0 := by
    refine eq_zero_of_mul_pow_le hp (C := B + |b|) fun r hr ↦ ?_
    have hr0 : 0 < r := by linarith
    have hinv : (r ^ s)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ hr)
    have hinv0 : 0 ≤ (r ^ s)⁻¹ := by positivity
    have e1 : |a| * r ^ p = |a * r ^ p| := by rw [abs_mul, abs_of_pos (pow_pos hr0 p)]
    have e2 : |b * (r ^ s)⁻¹| ≤ |b| := by
      rw [abs_mul, abs_of_nonneg hinv0]
      exact mul_le_of_le_one_right (abs_nonneg b) hinv
    rw [e1]
    obtain ⟨h1, h2⟩ := abs_le.mp (h r hr0)
    obtain ⟨h3, h4⟩ := abs_le.mp e2
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  subst ha
  refine ⟨rfl, eq_zero_of_mul_pow_le hs (C := B) fun t ht ↦ ?_⟩
  have ht0 : 0 < t := by linarith
  have h1 := h t⁻¹ (inv_pos.mpr ht0)
  rw [zero_mul, zero_add, inv_pow, inv_inv, abs_mul, abs_of_pos (pow_pos ht0 s)] at h1
  exact h1

/-- **Bounded Euler solutions vanish for `k ≥ 3`** (blueprint D4): a solution of the Euler system
`u'' + (3/r)u' − r⁻² M_k u = 0` on `(0, ∞)` that is bounded there is zero. -/
theorem eq_zero_of_bounded_euler {k : ℕ} (hk : 3 ≤ k) {u u' : ℝ → ℝ²}
    (hu : IsEulerSolution k (Ioi 0) u u') {M : ℝ} (hM : ∀ r, 0 < r → ‖u r‖ ≤ M) :
    ∀ r, 0 < r → u r = 0 := by
  obtain ⟨c, hc, -⟩ := exists_eqOn_sum_eulerBasis (by omega) isOpen_Ioi ordConnected_Ioi
    subset_rfl hu
  obtain ⟨n, rfl⟩ : ∃ n, k = n + 3 := ⟨k - 3, by omega⟩
  have e1 : ((n + 3 : ℕ) : ℤ) - 2 = ((n + 1 : ℕ) : ℤ) := by push_cast; ring
  have e2 : -((n + 3 : ℕ) : ℤ) - 2 = -((n + 5 : ℕ) : ℤ) := by push_cast; ring
  have hval (r : ℝ) (hr : 0 < r) :
      u r = (c 0 * (r ^ (n + 3))⁻¹ + c 1 * r ^ (n + 1)) • !₂[(1 : ℝ), -1] +
        (c 2 * r ^ (n + 3) + c 3 * (r ^ (n + 5))⁻¹) • !₂[(1 : ℝ), 1] := by
    rw [hc (mem_Ioi.mpr hr)]
    simp only [Finset.sum_apply, Fin.sum_univ_four, Pi.smul_apply, eulerBasis,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
      show n + 3 ≠ 1 by omega, if_false, e1, e2, zpow_neg, zpow_natCast, smul_smul,
      Matrix.vecHead, Matrix.vecTail, Function.comp_apply, Fin.succ_zero_eq_one,
      Fin.succ_one_eq_two]
    module
  have hcomp (r : ℝ) (hr : 0 < r) (i : Fin 2) : |(u r) i| ≤ M :=
    (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (u r) i).trans (hM r hr)
  have hplus : c 2 = 0 ∧ c 3 = 0 := by
    refine eq_zero_of_abs_le (B := M) (p := n + 3) (s := n + 5) (by omega) (by omega)
      fun r hr ↦ ?_
    have h0 := hcomp r hr 0
    have h1 := hcomp r hr 1
    rw [hval r hr] at h0 h1
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
      Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1
    obtain ⟨a0, a1⟩ := abs_le.mp h0
    obtain ⟨b0, b1⟩ := abs_le.mp h1
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hminus : c 1 = 0 ∧ c 0 = 0 := by
    refine eq_zero_of_abs_le (B := M) (p := n + 1) (s := n + 3) (by omega) (by omega)
      fun r hr ↦ ?_
    have h0 := hcomp r hr 0
    have h1 := hcomp r hr 1
    rw [hval r hr] at h0 h1
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
      Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1
    obtain ⟨a0, a1⟩ := abs_le.mp h0
    obtain ⟨b0, b1⟩ := abs_le.mp h1
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  intro r hr
  rw [hval r hr, hplus.1, hplus.2, hminus.1, hminus.2]
  simp

/-- `M_{k,1}(0) = M_k`. -/
private theorem modeCoupling_one_zero (k : ℕ) (v : ℝ²) :
    modeCoupling k 1 0 v = eulerCoupling k v := by
  rw [modeCoupling_apply]
  ext i
  fin_cases i <;> simp [eulerCoupling, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

/-- The mode coefficients of a solution of the model, transported by an intertwiner `T`, solve
the Euler system on `(0, ∞)`. -/
private theorem isEulerSolution_of_model {q : ℝ² → ℂ}
    (hq : ∀ x : ℝ², x ≠ 0 → ContDiffAt ℝ 2 q x)
    (heq : ∀ x : ℝ², x ≠ 0 → reducedOp (fun r ↦ r⁻¹) 0 q x = 0) (k : ℕ) (l : ModeType)
    (T : ℝ² →L[ℝ] ℝ²) (hT : ∀ v, T (modeCoupling k l.sign 0 v) = eulerCoupling k (T v)) :
    IsEulerSolution k (Ioi 0) (fun r ↦ T (modeCoeff q k l r))
      (fun r ↦ T (modeCoeff (radialDeriv q) k l r)) := by
  intro r hr
  have hr0 : (0 : ℝ) < r := hr
  obtain ⟨h1, h2⟩ := hasDerivAt_modeCoeff_of_reducedOp (β := fun r ↦ r⁻¹) (γ := 0)
    (g := 0) isOpen_Ioi subset_rfl (fun x hx ↦ hq x (norm_pos_iff.mp hx))
    (fun x hx ↦ by simpa using heq x (norm_pos_iff.mp hx)) k l hr
  refine ⟨T.hasFDerivAt.comp_hasDerivAt r h1,
    (T.hasFDerivAt.comp_hasDerivAt r h2).congr_deriv ?_⟩
  have h0 : modeCoeff (0 : ℝ² → ℂ) k l r = 0 := by
    cases l <;> ext i <;> fin_cases i <;> simp [modeCoeff]
  have e : r⁻¹ + 2 * r⁻¹ = 3 / r := by ring
  simp only [h0, Pi.zero_apply, zero_mul, map_add, map_smul, hT, zero_sub, e, neg_smul, map_neg]

private theorem abs_coeff_le {f : ℝ → ℝ} {M : ℝ} (hf : ∀ θ, |f θ| ≤ M) :
    |π⁻¹ * ∫ θ in -π..π, f θ| ≤ 2 * M := by
  have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := -π) (b := π)
    (fun θ _ ↦ (Real.norm_eq_abs (f θ)).symm ▸ hf θ)
  rw [Real.norm_eq_abs, show π - -π = 2 * π by ring, abs_of_pos two_pi_pos] at h
  rw [abs_mul, abs_of_pos (inv_pos.mpr pi_pos)]
  calc π⁻¹ * |∫ θ in -π..π, f θ| ≤ π⁻¹ * (M * (2 * π)) :=
        mul_le_mul_of_nonneg_left h (inv_pos.mpr pi_pos).le
    _ = 2 * M := by field_simp

private theorem norm_le_abs_add_abs (v : ℝ²) : ‖v‖ ≤ |v 0| + |v 1| := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_two, Real.sqrt_le_iff]
  refine ⟨by positivity, ?_⟩
  simp only [Real.norm_eq_abs]
  nlinarith [abs_nonneg (v 0), abs_nonneg (v 1)]

private theorem norm_modeCoeff_le {q : ℝ² → ℂ} {M : ℝ} (hM : ∀ x : ℝ², x ≠ 0 → ‖q x‖ ≤ M)
    (k : ℕ) (l : ModeType) {r : ℝ} (hr : 0 < r) : ‖modeCoeff q k l r‖ ≤ 4 * M := by
  have hq (θ : ℝ) : ‖q (polar r θ)‖ ≤ M := hM _ (by
    rw [← norm_pos_iff, EuclideanSpace.norm_polar, abs_of_pos hr]
    exact hr)
  have hre (c : ℝ → ℝ) (hc : ∀ θ, |c θ| ≤ 1) (θ : ℝ) : |(q (polar r θ)).re * c θ| ≤ M := by
    rw [abs_mul]
    nlinarith [Complex.abs_re_le_norm (q (polar r θ)), hq θ, hc θ, abs_nonneg (c θ),
      abs_nonneg (q (polar r θ)).re]
  have him (c : ℝ → ℝ) (hc : ∀ θ, |c θ| ≤ 1) (θ : ℝ) : |(q (polar r θ)).im * c θ| ≤ M := by
    rw [abs_mul]
    nlinarith [Complex.abs_im_le_norm (q (polar r θ)), hq θ, hc θ, abs_nonneg (c θ),
      abs_nonneg (q (polar r θ)).im]
  have hcos : ∀ θ, |cos (k * θ)| ≤ 1 := fun θ ↦ abs_cos_le_one _
  have hsin : ∀ θ, |sin (k * θ)| ≤ 1 := fun θ ↦ abs_sin_le_one _
  refine (norm_le_abs_add_abs _).trans ?_
  cases l
  · have h0 := abs_coeff_le (hre _ hcos)
    have h1 := abs_coeff_le (him _ hsin)
    simp only [modeCoeff, PiLp.toLp_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    linarith
  · have h0 := abs_coeff_le (hre _ hsin)
    have h1 := abs_coeff_le (him _ hcos)
    simp only [modeCoeff, PiLp.toLp_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    linarith

/-- **Liouville theorem for the model (5.20)** (blueprint D4): a bounded `q ∈ C²(ℝ² \ {0})` with
modes `≥ 3` only, solving `Δq + (2/r)∂_r q + (2i/r²)∂_θ q = 0` on `ℝ² \ {0}`, is zero there. -/
theorem eq_zero_of_reducedOp_model_eq_zero {q : ℝ² → ℂ}
    (hq : ∀ x : ℝ², x ≠ 0 → ContDiffAt ℝ 2 q x) {M : ℝ} (hM : ∀ x : ℝ², x ≠ 0 → ‖q x‖ ≤ M)
    (hmodes : HasModesAtLeast q 3 (Ioi 0))
    (heq : ∀ x : ℝ², x ≠ 0 → reducedOp (fun r ↦ r⁻¹) 0 q x = 0) :
    ∀ x : ℝ², x ≠ 0 → q x = 0 := by
  have hcont (r : ℝ) (hr : 0 < r) : ContinuousOn q (Metric.sphere 0 r) := fun x hx ↦
    (hq x (by
      rintro rfl
      rw [mem_sphere_zero_iff_norm, norm_zero] at hx
      exact hr.ne hx)).continuousAt.continuousWithinAt
  have hhigh (k : ℕ) (hk : 3 ≤ k) (l : ModeType) (r : ℝ) (hr : 0 < r) :
      modeCoeff q k l r = 0 := by
    have key (T : ℝ² →L[ℝ] ℝ²)
        (hT : ∀ v, T (modeCoupling k l.sign 0 v) = eulerCoupling k (T v))
        (hTn : ∀ v, ‖T v‖ = ‖v‖) : modeCoeff q k l r = 0 := by
      have h := eq_zero_of_bounded_euler hk (isEulerSolution_of_model hq heq k l T hT)
        (M := 4 * M) (fun s hs ↦ by
          rw [hTn]
          exact norm_modeCoeff_le hM k l hs) r hr
      rw [← norm_eq_zero, ← hTn]
      simpa using h
    cases l
    · exact key (ContinuousLinearMap.id ℝ ℝ²)
        (fun v ↦ by simpa [ModeType.sign] using modeCoupling_one_zero k v) (fun v ↦ rfl)
    · refine key signFlip (fun v ↦ ?_) norm_signFlip
      have h := signFlip_modeCoupling k 1 0 v
      rw [modeCoupling_one_zero] at h
      simpa [ModeType.sign] using h
  intro x hx
  have hr : 0 < ‖x‖ := norm_pos_iff.mpr hx
  refine eq_zero_of_modeCoeff_eq_zero hr (hcont _ hr) ?_ ?_ x (mem_sphere_zero_iff_norm.mpr rfl)
  · rw [modeZeroCoeff_eq_angularMode hr (hcont _ hr), hmodes _ hr 0 (by norm_num)]
    ext i
    fin_cases i <;> rfl
  · intro k hk l
    by_cases hk3 : 3 ≤ k
    · exact hhigh k hk3 l _ hr
    · obtain ⟨h1, h2⟩ := modeCoeff_eq_angularMode hr (hcont _ hr) hk
      have hp := hmodes _ hr k (abs_lt.mpr ⟨by omega, by omega⟩)
      have hn := hmodes _ hr (-k) (abs_lt.mpr ⟨by omega, by omega⟩)
      cases l
      · rw [h1, hp, hn]
        ext i
        fin_cases i <;> simp
      · rw [h2, hp, hn]
        ext i
        fin_cases i <;> simp

end GLSolvability
