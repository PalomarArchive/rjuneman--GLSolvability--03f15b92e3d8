/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GLSolvability.Proof.Elliptic.AnnulusDirichlet
public import GLSolvability.Preliminaries.Analysis.ODE.MaximumPrinciple
public import GLSolvability.Preliminaries.Analysis.InnerProductSpace.PolarRepresentation
public import Mathlib.NumberTheory.ZetaValues

/-!
# The Fourier bound for the massless annular operator

Node R2 of `BLUEPRINT.md` (Lemma 5.2 of the paper, Fourier part). Let `D₀ v = f` on the annulus
`A = {ρ < |x| < R}` with `v = 0` on both circles and `f` a finite angular sum with mean zero. Each
mode `v̂_j` solves `v̂_j'' + (1/r + 2w'/w) v̂_j' − (j²/r²) v̂_j = f̂_j` with zero boundary values;
the constant `S/j²` is a barrier when `r² |f̂_j| ≤ S` (one-dimensional maximum principle, M7), so
`|v̂_j| ≤ S/j²`, and `v̂₀ = 0`. Summing, `sup |v| ≤ 2 ζ(2) S = (π²/3) S`, independently of `ρ`,
`R` and the number of modes.

## Main results

* `GLSolvability.IsVortexProfile.norm_le_of_isAnnularModeSolution_massless`
* `GLSolvability.IsVortexProfile.abs_le_of_annularScalarOp_massless`
-/

@[expose] public section

open Set Real Filter Topology
open EuclideanSpace (polar)

namespace GLSolvability

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

variable {w : ℝ → ℝ}

/-- **Mode bound** (blueprint R2): a solution of the massless mode-`j` equation (`j ≠ 0`) with
zero boundary values and `r² |f| ≤ S` satisfies `|c| ≤ S/j²` on `[ρ, R]`. -/
theorem IsVortexProfile.norm_le_of_isAnnularModeSolution_massless (hw : IsVortexProfile w)
    {j : ℤ} (hj : j ≠ 0) {ρ R : ℝ} (hρ : 0 < ρ) (hρR : ρ < R) {f c : ℝ → ℂ}
    (hc : IsAnnularModeSolution w 0 j ρ R f c) (hcρ : c ρ = 0) (hcR : c R = 0) {S : ℝ}
    (hf : ∀ r ∈ Ioo ρ R, r ^ 2 * ‖f r‖ ≤ S) :
    ∀ r ∈ Icc ρ R, ‖c r‖ ≤ S / (j : ℝ) ^ 2 := by
  obtain ⟨hcc, c', hc'⟩ := hc
  have hIcc : Icc ρ R ⊆ Ioi 0 := fun t ht ↦ hρ.trans_le ht.1
  have hwc : ContinuousOn w (Icc ρ R) := hw.contDiffOn.continuousOn.mono hIcc
  set p : ℝ → ℝ := fun t ↦ t⁻¹ + 2 * (deriv w t / w t) with hp_def
  have hp : ContinuousOn p (Icc ρ R) :=
    (continuousOn_inv₀.mono fun t ht ↦ (hIcc ht).ne').add (continuousOn_const.mul
      ((hw.continuousOn_deriv.mono hIcc).div hwc fun t ht ↦ (hw.pos (hIcc ht)).ne'))
  set γ : ℝ → ℝ := fun t ↦ -((j : ℝ) ^ 2 / t ^ 2) with hγ_def
  have hγ : ContinuousOn γ (Icc ρ R) :=
    (continuousOn_const.div (continuousOn_pow 2) fun t ht ↦ pow_ne_zero 2 (hIcc ht).ne').neg
  have hγ₀ : ∀ t ∈ Icc ρ R, γ t ≤ 0 := fun t _ ↦ by
    have := div_nonneg (sq_nonneg (j : ℝ)) (sq_nonneg t)
    simp only [hγ_def]
    linarith
  have hj2 : 0 < (j : ℝ) ^ 2 := by
    have : (j : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hj
    positivity
  have hS : 0 ≤ S := by
    obtain ⟨r, hr⟩ := nonempty_Ioo.mpr hρR
    exact (mul_nonneg (sq_nonneg r) (norm_nonneg _)).trans (hf r hr)
  have hK : 0 ≤ S / (j : ℝ) ^ 2 := div_nonneg hS hj2.le
  intro r₀ hr₀
  set z := c r₀ with hz
  set K : ℝ := ‖z‖ * (S / (j : ℝ) ^ 2) with hK_def
  set u : ℝ → ℝ := fun t ↦ (starRingEnd ℂ z * c t).re with hu_def
  set u₁ : ℝ → ℝ := fun t ↦ (starRingEnd ℂ z * c' t).re with hu₁_def
  have hu1 (t : ℝ) (ht : t ∈ Ioo ρ R) : HasDerivAt u (u₁ t) t :=
    Complex.reCLM.hasFDerivAt.comp_hasDerivAt t ((hc' t ht).1.const_mul _)
  have hu2 (t : ℝ) (ht : t ∈ Ioo ρ R) : HasDerivAt u₁ (starRingEnd ℂ z *
      (f t - p t • c' t + ((j : ℝ) ^ 2 / t ^ 2 + 0 * w t ^ 2) • c t)).re t :=
    Complex.reCLM.hasFDerivAt.comp_hasDerivAt t ((hc' t ht).2.const_mul _)
  have hev (t : ℝ) (ht : t ∈ Ioo ρ R) : deriv u =ᶠ[𝓝 t] u₁ :=
    eventually_of_mem (isOpen_Ioo.mem_nhds ht) fun s hs ↦ (hu1 s hs).deriv
  have hcmp := le_of_secondOrder_comparison (u := u) (v := fun _ ↦ K) hp hγ hγ₀
    (Complex.continuous_re.comp_continuousOn (continuousOn_const.mul hcc))
    (fun t ht ↦ (hu1 t ht).differentiableAt)
    (fun t ht ↦ (hu2 t ht).differentiableAt.congr_of_eventuallyEq (hev t ht))
    continuousOn_const (fun t _ ↦ differentiableAt_const _)
    (fun t _ ↦ by simp only [deriv_const']; exact differentiableAt_const _)
    (fun t ht ↦ by
      rw [(hev t ht).deriv_eq, (hu2 t ht).deriv, (hu1 t ht).deriv]
      have hL0 : deriv (deriv (fun _ : ℝ ↦ K)) t + p t * deriv (fun _ : ℝ ↦ K) t +
          γ t * K = γ t * K := by simp
      have hre : (starRingEnd ℂ z * (f t - p t • c' t +
          ((j : ℝ) ^ 2 / t ^ 2 + 0 * w t ^ 2) • c t)).re + p t * u₁ t + γ t * u t =
          (starRingEnd ℂ z * f t).re := by
        simp only [hu_def, hu₁_def, hγ_def]
        rw [mul_add, mul_sub, mul_smul_comm, mul_smul_comm, Complex.add_re, Complex.sub_re,
          Complex.smul_re, Complex.smul_re, smul_eq_mul, smul_eq_mul]
        ring
      have ht0 : 0 < t := hρ.trans ht.1
      have hft : ‖f t‖ ≤ S / t ^ 2 := by
        rw [le_div_iff₀ (by positivity), mul_comm]
        exact hf t ht
      have h1 : -(‖z‖ * ‖f t‖) ≤ (starRingEnd ℂ z * f t).re := by
        have := Complex.abs_re_le_norm (starRingEnd ℂ z * f t)
        rw [norm_mul, Complex.norm_conj] at this
        linarith [neg_abs_le (starRingEnd ℂ z * f t).re]
      have h2 : ‖z‖ * ‖f t‖ ≤ ‖z‖ * (S / t ^ 2) :=
        mul_le_mul_of_nonneg_left hft (norm_nonneg _)
      have h3 : γ t * K = -(‖z‖ * (S / t ^ 2)) := by
        simp only [hγ_def, hK_def]
        field_simp
      show deriv (deriv (fun _ : ℝ ↦ K)) t + p t * deriv (fun _ : ℝ ↦ K) t + γ t * K ≤ _
      linarith)
    (by simp only [hu_def, hcρ, mul_zero, Complex.zero_re]; positivity)
    (by simp only [hu_def, hcR, mul_zero, Complex.zero_re]; positivity)
  have hz2 : u r₀ = ‖z‖ ^ 2 := by
    simp only [hu_def, ← hz, Complex.conj_mul']
    norm_cast
  have h := hcmp r₀ hr₀
  rw [hz2] at h
  simp only [hK_def] at h
  nlinarith [norm_nonneg z]

/-- The modes of `q` at `r` are bounded by any bound of `q` on the circle of radius `r`. -/
private theorem norm_angularMode_le {q : ℝ² → ℂ} {r B : ℝ} (j : ℤ)
    (hB : ∀ θ : ℝ, ‖q (polar r θ)‖ ≤ B) : ‖angularMode q j r‖ ≤ B := by
  have hT : 0 < π - -π := by linarith [pi_pos]
  rw [angularMode, AddCircle.fourierCoeffOn_eq_integral, norm_smul]
  have hI := intervalIntegral.norm_integral_le_of_norm_le_const (a := -π) (b := π) (C := B)
    (f := fun θ : ℝ ↦ (AddCircle.fourier (-j)) (θ : AddCircle (π - -π)) • q (polar r θ))
    (fun θ _ ↦ by rw [norm_smul, AddCircle.fourier_apply, Circle.norm_coe, one_mul]; exact hB θ)
  calc ‖1 / (π - -π)‖ * ‖∫ θ in -π..π, (AddCircle.fourier (-j)) (θ : AddCircle (π - -π)) •
        q (polar r θ)‖
      ≤ ‖1 / (π - -π)‖ * (B * |π - -π|) := mul_le_mul_of_nonneg_left hI (norm_nonneg _)
    _ = B := by
      rw [Real.norm_eq_abs, abs_of_pos (one_div_pos.mpr hT), abs_of_pos hT]
      field_simp

/-- `∑_{j ∈ ℤ} 1/j² = π²/3` (with Lean's `1/0 = 0`). -/
private theorem hasSum_int_inv_sq : HasSum (fun j : ℤ ↦ 1 / (j : ℝ) ^ 2) (π ^ 2 / 3) := by
  have h₁ : HasSum (fun n : ℕ ↦ 1 / (((n : ℤ) : ℝ)) ^ 2) (π ^ 2 / 6) := by
    simpa only [Int.cast_natCast] using hasSum_zeta_two
  have h₂ : HasSum (fun n : ℕ ↦ 1 / (((-((n : ℤ) + 1)) : ℤ) : ℝ) ^ 2) (π ^ 2 / 6) := by
    have h := (hasSum_nat_add_iff' 1).mpr hasSum_zeta_two
    simp only [Finset.range_one, Finset.sum_singleton, Nat.cast_zero, ne_eq,
      OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, div_zero, sub_zero] at h
    have he : (fun n : ℕ ↦ 1 / (((-((n : ℤ) + 1)) : ℤ) : ℝ) ^ 2) =
        fun n : ℕ ↦ 1 / ((n + 1 : ℕ) : ℝ) ^ 2 := by
      funext n
      push_cast
      ring
    rw [he]
    exact h
  have h := HasSum.of_nat_of_neg_add_one (f := fun j : ℤ ↦ 1 / (j : ℝ) ^ 2) h₁ h₂
  rwa [show π ^ 2 / 6 + π ^ 2 / 6 = π ^ 2 / 3 by ring] at h

/-- The zero real-valued function, cast to complex values, is a finite angular sum. -/
theorem isFiniteAngularSum_zero (N : ℕ) (s : Set ℝ) :
    IsFiniteAngularSum (fun x : ℝ² ↦ (((fun _ : ℝ² ↦ (0 : ℝ)) x : ℝ) : ℂ)) N s :=
  ⟨fun _ _ ↦ 0, fun _ ↦ continuousOn_const, fun r _ θ ↦ by simp⟩

/-- **Paper Lemma 5.2, Fourier part** (blueprint R2): if `v ∈ C²(A) ∩ C(Ā)` vanishes on both
circles and `D₀ v = f` with `f` a finite angular sum of mean zero and `|x|² |f| ≤ S`, then
`|v| ≤ (π²/3) S` on `Ā`. -/
theorem IsVortexProfile.abs_le_of_annularScalarOp_massless (hw : IsVortexProfile w) {ρ R : ℝ}
    (hρ : 0 < ρ) (hρR : ρ < R) {N : ℕ} {v f : ℝ² → ℝ}
    (hv : ContinuousOn v {x | ‖x‖ ∈ Icc ρ R})
    (hv₂ : ∀ x : ℝ², ‖x‖ ∈ Ioo ρ R → ContDiffAt ℝ 2 v x)
    (heq : ∀ x : ℝ², ‖x‖ ∈ Ioo ρ R → annularScalarOp w 0 v x = f x)
    (hbd : ∀ x : ℝ², ‖x‖ = ρ ∨ ‖x‖ = R → v x = 0)
    (hf : IsFiniteAngularSum (fun x ↦ (f x : ℂ)) N (Icc ρ R))
    (hf₀ : ∀ r ∈ Icc ρ R, angularMode (fun x ↦ (f x : ℂ)) 0 r = 0) {S : ℝ}
    (hS : ∀ x : ℝ², ‖x‖ ∈ Ioo ρ R → ‖x‖ ^ 2 * |f x| ≤ S) :
    ∀ x : ℝ², ‖x‖ ∈ Icc ρ R → |v x| ≤ π ^ 2 / 3 * S := by
  have hS₀ : 0 ≤ S := by
    obtain ⟨r, hr⟩ := nonempty_Ioo.mpr hρR
    have h := hS (polar r 0) (by rwa [EuclideanSpace.norm_polar_of_pos (hρ.trans hr.1)])
    exact (mul_nonneg (sq_nonneg _) (abs_nonneg _)).trans h
  -- The E8 solution with the same forcing and zero data.
  obtain ⟨u, hu, hu₂, hueq, huρ, huR, ⟨a, -, hrep⟩, hmode⟩ :=
    hw.exists_annulus_dirichlet (g₁ := fun _ ↦ 0) (g₂ := fun _ ↦ 0) le_rfl hρ hρR hf
      (isFiniteAngularSum_zero N _) (isFiniteAngularSum_zero N _)
  have hvu := hw.eqOn_annulus_of_annularScalarOp le_rfl hρ hv hu hv₂ hu₂
    (fun x hx ↦ (heq x hx).trans (hueq x hx).symm)
    (fun x hx ↦ (hbd x (Or.inl hx)).trans (huρ x hx).symm)
    (fun x hx ↦ (hbd x (Or.inr hx)).trans (huR x hx).symm)
  set c : ℤ → ℝ → ℂ := fun j ↦ angularMode (fun x ↦ (u x : ℂ)) j with hc_def
  -- Boundary values of the modes.
  have hbd0 {r : ℝ} (hr : 0 < r) (hu0 : ∀ x : ℝ², ‖x‖ = r → u x = 0) (j : ℤ) : c j r = 0 := by
    have h := angularMode_eq_of_finiteSum (q := fun x ↦ (u x : ℂ)) (N := N) (r := r)
      (c := fun _ ↦ 0) (fun θ ↦ by simp [hu0 _ (EuclideanSpace.norm_polar_of_pos hr θ)]) j
    simpa using h
  have hcρ (j : ℤ) : c j ρ = 0 := hbd0 hρ huρ j
  have hcR (j : ℤ) : c j R = 0 := hbd0 (hρ.trans hρR) huR j
  -- Mode bounds, with Lean's `S / 0 = 0` for `j = 0`.
  have hmodeb (j : ℤ) : ∀ r ∈ Icc ρ R, ‖c j r‖ ≤ S / (j : ℝ) ^ 2 := by
    by_cases hj : j = 0
    · subst hj
      have hzero : IsAnnularModeSolution w 0 0 ρ R (angularMode (fun x ↦ (f x : ℂ)) 0)
          (fun _ ↦ 0) := by
        refine ⟨continuousOn_const, fun _ ↦ 0, fun t ht ↦ ⟨hasDerivAt_const _ _, ?_⟩⟩
        have h0 := hf₀ t (Ioo_subset_Icc_self ht)
        simp only [smul_zero, sub_zero, add_zero, h0]
        exact hasDerivAt_const t (0 : ℂ)
      have h := hw.eqOn_of_isAnnularModeSolution le_rfl hρ (hmode 0) hzero (hcρ 0) (hcR 0)
      intro r hr
      have h0 : c 0 r = 0 := h hr
      rw [h0]
      simp
    · refine IsVortexProfile.norm_le_of_isAnnularModeSolution_massless hw hj hρ hρR (hmode j)
        (hcρ j) (hcR j) fun r hr ↦ ?_
      have hr0 : 0 < r := hρ.trans hr.1
      have hB : ‖angularMode (fun x ↦ (f x : ℂ)) j r‖ ≤ S / r ^ 2 := by
        refine norm_angularMode_le j fun θ ↦ ?_
        have h := hS (polar r θ) (by rwa [EuclideanSpace.norm_polar_of_pos hr0])
        rw [EuclideanSpace.norm_polar_of_pos hr0] at h
        rw [Complex.norm_real, Real.norm_eq_abs, le_div_iff₀ (by positivity), mul_comm]
        exact h
      calc r ^ 2 * ‖angularMode (fun x ↦ (f x : ℂ)) j r‖ ≤ r ^ 2 * (S / r ^ 2) :=
            mul_le_mul_of_nonneg_left hB (sq_nonneg r)
        _ = S := by field_simp
  -- The sum.
  have hsum : ∑ j ∈ Finset.Icc (-(N : ℤ)) N, S / (j : ℝ) ^ 2 ≤ π ^ 2 / 3 * S := by
    have h := sum_le_hasSum (Finset.Icc (-(N : ℤ)) N) (fun j _ ↦ by positivity)
      hasSum_int_inv_sq
    calc ∑ j ∈ Finset.Icc (-(N : ℤ)) N, S / (j : ℝ) ^ 2
        = S * ∑ j ∈ Finset.Icc (-(N : ℤ)) N, 1 / (j : ℝ) ^ 2 := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun j _ ↦ by ring
      _ ≤ S * (π ^ 2 / 3) := mul_le_mul_of_nonneg_left h hS₀
      _ = π ^ 2 / 3 * S := by ring
  intro x hx
  obtain ⟨θ, hθ⟩ := EuclideanSpace.exists_polar x
  set r := ‖x‖ with hr_def
  rw [hvu x hx, ← hθ]
  have hrep' : ((u (polar r θ) : ℝ) : ℂ) =
      ∑ j ∈ Finset.Icc (-(N : ℤ)) N, c j r * Complex.exp (j * θ * Complex.I) := by
    refine (hrep r hx θ).trans (Finset.sum_congr rfl fun j hj ↦ ?_)
    have hjN : |j| ≤ (N : ℤ) := abs_le.mpr (Finset.mem_Icc.mp hj)
    have h := angularMode_eq_of_finiteSum (q := fun x ↦ (u x : ℂ)) (N := N) (hrep r hx) j
    simp only [hc_def, h, ite_eq_left hjN]
  calc |u (polar r θ)| = ‖((u (polar r θ) : ℝ) : ℂ)‖ := by
        rw [Complex.norm_real, Real.norm_eq_abs]
    _ ≤ ∑ j ∈ Finset.Icc (-(N : ℤ)) N, ‖c j r * Complex.exp (j * θ * Complex.I)‖ := by
        rw [hrep']
        exact norm_sum_le _ _
    _ ≤ ∑ j ∈ Finset.Icc (-(N : ℤ)) N, S / (j : ℝ) ^ 2 := by
        refine Finset.sum_le_sum fun j _ ↦ ?_
        have he : ‖Complex.exp (j * θ * Complex.I)‖ = 1 := by
          have := Complex.norm_exp_ofReal_mul_I ((j : ℝ) * θ)
          exact_mod_cast this
        rw [norm_mul, he, mul_one]
        exact hmodeb j r hx
    _ ≤ π ^ 2 / 3 * S := hsum

end GLSolvability
