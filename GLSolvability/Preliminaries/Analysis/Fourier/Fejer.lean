/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import Mathlib.Analysis.Fourier.AddCircle

/-!
# The Fejér kernel

Node M5 of `BLUEPRINT.md`. The Fejér kernel
`F_N(t) = ∑_{|j| ≤ N} (1 - |j| / (N + 1)) e^{ijt} = (N + 1)⁻¹ |∑_{ℓ=0}^{N} e^{iℓt}|²`
is a nonnegative trigonometric polynomial with mean `1`. For a continuous `2π`-periodic `g`, the
Fejér means `σ_N g = F_N * g` converge to `g` uniformly, and
`(σ_N g)^ₙ = (1 - |n| / (N + 1)) ĝₙ` for `|n| ≤ N` and `0` otherwise. Mathlib has no Fejér
kernel.

Here `F_N` is written as the real cosine sum `∑_{|j| ≤ N} (1 - |j| / (N + 1)) cos(jt)`, and the
convolution is normalized as `(σ_N g)(θ) = (2π)⁻¹ ∫_{-π}^{π} F_N(t) g(θ - t) dt`. Coefficients are
`AddCircle.fourierCoeffOn (neg_lt_self pi_pos)`, as in
`GLSolvability/Preliminaries/Analysis/Fourier/Circle.lean`.

## Main definitions

* `fejerKernel N t`, `fejerMean N g θ`

## Main results

* `fejerKernel_nonneg`, `integral_fejerKernel`
* `fejerMean_eq_sum`, `fourierCoeffOn_fejerMean`
* `fejerKernel_le_of_abs_ge`, `fejerMean_sub`
* `tendstoUniformly_fejerMean`
-/

@[expose] public section

open Real Set Filter MeasureTheory
open scoped Topology

noncomputable section

/-- The Fejér kernel `F_N(t) = ∑_{|j| ≤ N} (1 - |j| / (N + 1)) cos(jt)`. -/
def fejerKernel (N : ℕ) (t : ℝ) : ℝ :=
  ∑ j ∈ Finset.Icc (-(N : ℤ)) N, (1 - |(j : ℝ)| / (N + 1)) * cos (j * t)

/-- The Fejér mean `σ_N g(θ) = (2π)⁻¹ ∫_{-π}^{π} F_N(t) g(θ - t) dt` of `g : ℝ → ℂ`. -/
def fejerMean (N : ℕ) (g : ℝ → ℂ) (θ : ℝ) : ℂ :=
  (2 * π)⁻¹ • ∫ t in -π..π, (fejerKernel N t : ℂ) * g (θ - t)

/-- The complex exponential at an integer frequency. -/
private def mode (j : ℤ) (t : ℝ) : ℂ := Complex.exp (Complex.I * j * t)

/-- The coefficient of an in-range frequency in the Fejér kernel. -/
private def weight (N : ℕ) (j : ℤ) : ℝ := 1 - |(j : ℝ)| / (N + 1)

private theorem mode_re (j : ℤ) (t : ℝ) : (mode j t).re = cos (j * t) := by
  rw [mode, show Complex.I * (j : ℂ) * (t : ℂ) = ((j * t : ℝ) : ℂ) * Complex.I by
    push_cast; ring, Complex.exp_ofReal_mul_I_re]

private theorem mode_mul (j k : ℤ) (t : ℝ) : mode j t * mode k t = mode (j + k) t := by
  rw [mode, mode, mode, ← Complex.exp_add]
  push_cast
  ring_nf

private theorem mode_sub (j : ℤ) (x y : ℝ) : mode j (x - y) = mode j x * mode (-j) y := by
  rw [mode, mode, mode, ← Complex.exp_add]
  push_cast
  ring_nf

private theorem conj_mode (j : ℤ) (t : ℝ) : starRingEnd ℂ (mode j t) = mode (-j) t := by
  simp [mode, ← Complex.exp_conj, mul_neg, neg_mul]

/-- Count pairs of indices in the square whose difference is `j`. -/
private theorem card_difference (N : ℕ) (j : ℤ) (hj : j ∈ Finset.Icc (-(N : ℤ)) N) :
    (((Finset.range (N + 1) ×ˢ Finset.range (N + 1)).filter
        (fun p : ℕ × ℕ ↦ (p.1 : ℤ) - p.2 = j)).card : ℤ) = (N : ℤ) + 1 - |j| := by
  have hj' := Finset.mem_Icc.mp hj
  have hcard : ((Finset.range (N + 1) ×ˢ Finset.range (N + 1)).filter
      (fun p : ℕ × ℕ ↦ (p.1 : ℤ) - p.2 = j)).card =
      (Finset.Icc (max 0 (-j)) (min (N : ℤ) (N - j))).card := by
    apply Finset.card_bij' (fun (p : ℕ × ℕ) _ ↦ (p.2 : ℤ))
      (fun (m : ℤ) _ ↦ ((m + j).toNat, m.toNat))
    · intro p hp
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hp
      simp only [Finset.mem_Icc, max_le_iff, le_min_iff]
      omega
    · intro m hm
      simp only [Finset.mem_Icc, max_le_iff, le_min_iff] at hm
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range]
      omega
    · intro p hp
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hp
      apply Prod.ext
      · change ((p.2 : ℤ) + j).toNat = p.1
        omega
      · rfl
    · intro m hm
      simp only [Finset.mem_Icc, max_le_iff, le_min_iff] at hm
      dsimp
      omega
  rw [hcard]
  calc
    _ = min (N : ℤ) (N - j) + 1 - max 0 (-j) := Int.card_Icc_of_le _ _ (by omega)
    _ = _ := by
      by_cases hj₀ : 0 ≤ j
      · rw [abs_of_nonneg hj₀]
        omega
      · rw [abs_of_nonpos (le_of_not_ge hj₀)]
        omega

/-- Group the terms of the squared exponential sum by their frequency. -/
private theorem square_sum_modes (N : ℕ) (t : ℝ) :
    (↑‖∑ k ∈ Finset.range (N + 1), mode k t‖ ^ 2 : ℂ) =
      ∑ j ∈ Finset.Icc (-(N : ℤ)) N, ((N : ℂ) + 1 - (|(j : ℝ)| : ℝ)) * mode j t := by
  let s := Finset.range (N + 1)
  let d : ℕ × ℕ → ℤ := fun p ↦ (p.1 : ℤ) - p.2
  have hd : ∀ p ∈ s ×ˢ s, d p ∈ Finset.Icc (-(N : ℤ)) N := by
    intro p hp
    simp only [s, Finset.mem_product, Finset.mem_range] at hp
    simp only [d, Finset.mem_Icc]
    omega
  rw [← Complex.mul_conj', map_sum, Finset.sum_mul]
  simp_rw [Finset.mul_sum, conj_mode, mode_mul]
  simp only [← sub_eq_add_neg]
  rw [← Finset.sum_product (f := fun p ↦ mode (d p) t),
    ← Finset.sum_fiberwise_of_maps_to' hd (fun j ↦ mode j t)]
  apply Finset.sum_congr rfl
  intro j hj
  rw [Finset.sum_const, nsmul_eq_mul]
  have h := congrArg (fun z : ℤ ↦ (z : ℂ)) (card_difference N j hj)
  push_cast at h
  rw [show (↑(|j|) : ℂ) = (↑(|(j : ℝ)|) : ℂ) by
    simpa only [Complex.ofReal_intCast] using
      congrArg Complex.ofReal (Int.cast_abs (a := j) : (↑|j| : ℝ) = |(j : ℝ)|)] at h
  rw [h]

/-- The weighted sum of modes is the normalized squared norm of an exponential sum. -/
private theorem sum_modes_eq_sq (N : ℕ) (t : ℝ) :
    ∑ j ∈ Finset.Icc (-(N : ℤ)) N, (weight N j : ℂ) * mode j t =
      ((‖∑ k ∈ Finset.range (N + 1), mode k t‖ ^ 2 / (N + 1) : ℝ) : ℂ) := by
  have hN : (N : ℂ) + 1 ≠ 0 := by exact_mod_cast N.succ_ne_zero
  rw [Complex.ofReal_div, Complex.ofReal_pow, Complex.ofReal_add, Complex.ofReal_natCast,
    Complex.ofReal_one, square_sum_modes, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro j _
  push_cast [weight]
  field_simp

/-- The real kernel is the squared norm of an exponential sum divided by `N + 1`. -/
private theorem fejerKernel_eq_sq (N : ℕ) (t : ℝ) :
    fejerKernel N t = ‖∑ k ∈ Finset.range (N + 1), mode k t‖ ^ 2 / (N + 1) := by
  simpa only [fejerKernel, weight, Complex.re_sum, Complex.re_ofReal_mul, mode_re,
    Complex.ofReal_re] using congrArg Complex.re (sum_modes_eq_sq N t)

/-- The cosine sum also equals the complex exponential sum. -/
private theorem fejerKernel_eq_modes (N : ℕ) (t : ℝ) :
    (fejerKernel N t : ℂ) = ∑ j ∈ Finset.Icc (-(N : ℤ)) N, (weight N j : ℂ) * mode j t := by
  rw [sum_modes_eq_sq, fejerKernel_eq_sq]

/-- **The Fejér kernel is nonnegative** (blueprint M5):
`F_N(t) = (N + 1)⁻¹ |∑_{ℓ=0}^{N} e^{iℓt}|²`. -/
theorem fejerKernel_nonneg (N : ℕ) (t : ℝ) : 0 ≤ fejerKernel N t := by
  rw [fejerKernel_eq_sq]
  positivity

private theorem continuous_mode (j : ℤ) : Continuous (mode j) := by
  unfold mode
  fun_prop

/-- The Fejér kernel is continuous. -/
theorem continuous_fejerKernel (N : ℕ) : Continuous (fejerKernel N) := by
  unfold fejerKernel
  exact continuous_finsetSum _ fun j _ ↦ continuous_const.mul (by fun_prop)

private theorem mode_eq_fourier (j : ℤ) (t : ℝ) :
    mode j t = @AddCircle.fourier (2 * π) j (t : AddCircle (2 * π)) := by
  rw [AddCircle.fourier_coe_apply, mode, Complex.ofReal_mul, Complex.ofReal_ofNat]
  congr 1
  field_simp [Real.pi_ne_zero]

/-- Orthogonality of modes integrated over one period. -/
private theorem integral_modes (j n : ℤ) :
    (2 * π)⁻¹ • (∫ t in -π..π, mode (-n) t * mode j t) =
      if j = n then (1 : ℂ) else 0 := by
  let : Fact (0 < 2 * π) := ⟨two_pi_pos⟩
  have h := congrFun (AddCircle.fourierCoeff_fourier (T := 2 * π) j) n
  rw [AddCircle.fourierCoeff_eq_intervalIntegral _ _ (-π),
    show -π + 2 * π = π by ring] at h
  simpa only [one_div, ← mode_eq_fourier, smul_eq_mul, Pi.single_apply, eq_comm] using h

/-- On one period, the Fourier coefficient is the normalized integral against a mode. -/
private theorem fourierCoeffOn_eq_mode_integral (g : ℝ → ℂ) (n : ℤ) :
    AddCircle.fourierCoeffOn (neg_lt_self pi_pos) g n =
      (2 * π)⁻¹ • ∫ t in -π..π, mode (-n) t * g t := by
  rw [AddCircle.fourierCoeffOn_eq_integral, show π - -π = 2 * π by ring, one_div]
  simp only [← mode_eq_fourier, smul_eq_mul]

/-- The coefficient of a finite sum of modes is obtained by selecting its matching frequency. -/
private theorem coeff_sum_modes (s : Finset ℤ) (a : ℤ → ℂ) (n : ℤ) :
    (2 * π)⁻¹ • (∫ t in -π..π, mode (-n) t * ∑ j ∈ s, a j * mode j t) =
      if n ∈ s then a n else 0 := by
  simp_rw [Finset.mul_sum, show ∀ t j, mode (-n) t * (a j * mode j t) =
    a j * (mode (-n) t * mode j t) from fun t j ↦ by ring]
  rw [intervalIntegral.integral_finsetSum, Finset.smul_sum]
  · simp_rw [intervalIntegral.integral_const_mul, ← mul_smul_comm, integral_modes,
      mul_ite, mul_one, mul_zero]
    rw [Finset.sum_ite_eq']
  · intro j _
    exact (continuous_const.mul ((continuous_mode _).mul (continuous_mode _))).intervalIntegrable ..

/-- **The Fejér kernel has mean one** (blueprint M5): `∫_{-π}^{π} F_N = 2π`. -/
theorem integral_fejerKernel (N : ℕ) : ∫ t in -π..π, fejerKernel N t = 2 * π := by
  have h := coeff_sum_modes (Finset.Icc (-(N : ℤ)) N) (fun j ↦ (weight N j : ℂ)) 0
  have hm (t : ℝ) : mode 0 t = 1 := by simp [mode]
  have hz : (0 : ℤ) ∈ Finset.Icc (-(N : ℤ)) N := by simp
  have hw : weight N 0 = 1 := by simp [weight]
  simp only [neg_zero, hm, one_mul, hz, ite_true, hw, Complex.ofReal_one] at h
  simp_rw [← fejerKernel_eq_modes] at h
  rw [intervalIntegral.integral_ofReal, Complex.real_smul, Complex.ofReal_inv] at h
  have hπ : ((2 * π : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr two_pi_pos.ne'
  exact_mod_cast (inv_mul_eq_iff_eq_mul₀ hπ).mp h |>.trans (mul_one _)

/-- The Fejér kernel is `2π`-periodic. -/
theorem periodic_fejerKernel (N : ℕ) : Function.Periodic (fejerKernel N) (2 * π) := by
  intro t
  unfold fejerKernel
  apply Finset.sum_congr rfl
  intro j _
  rw [mul_add, Real.cos_add_int_mul_two_pi]

/-- Reflection and translation of the integration interval preserve an integral over a period. -/
private theorem integral_sub_periodic {f : ℝ → ℂ} (hf : Function.Periodic f (2 * π)) (θ : ℝ) :
    (∫ t in -π..π, f (θ - t)) = ∫ t in -π..π, f t := by
  rw [intervalIntegral.integral_comp_sub_left]
  convert hf.intervalIntegral_add_eq (θ - π) (-π) using 2 <;> ring

/-- A Fejér mean is a finite sum of modes with the weighted Fourier coefficients of the input. -/
private theorem fejerMean_eq_modes {g : ℝ → ℂ} (hg : Continuous g)
    (hper : Function.Periodic g (2 * π)) (N : ℕ) (θ : ℝ) :
    fejerMean N g θ =
      ∑ j ∈ Finset.Icc (-(N : ℤ)) N,
        ((weight N j : ℂ) * AddCircle.fourierCoeffOn (neg_lt_self pi_pos) g j) * mode j θ := by
  let f (t : ℝ) := (fejerKernel N (θ - t) : ℂ) * g t
  have hf : Function.Periodic f (2 * π) := by
    intro t
    change (fejerKernel N (θ - (t + 2 * π)) : ℂ) * g (t + 2 * π) =
      (fejerKernel N (θ - t) : ℂ) * g t
    rw [hper t, show θ - (t + 2 * π) = (θ - t) - 2 * π by ring,
      (periodic_fejerKernel N).sub_eq]
  have he (t : ℝ) : f t =
      ∑ j ∈ Finset.Icc (-(N : ℤ)) N,
        ((weight N j : ℂ) * mode j θ) * (mode (-j) t * g t) := by
    dsimp [f]
    rw [fejerKernel_eq_modes, Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [mode_sub]; ring
  have hx (t : ℝ) : (fejerKernel N t : ℂ) * g (θ - t) = f (θ - t) := by
    simp [f]
  simp only [fejerMean, hx]
  rw [integral_sub_periodic hf]
  simp only [he]
  rw [intervalIntegral.integral_finsetSum, Finset.smul_sum]
  · apply Finset.sum_congr rfl
    intro j _
    rw [intervalIntegral.integral_const_mul, ← mul_smul_comm, ← fourierCoeffOn_eq_mode_integral]
    ring
  · intro j _
    exact (continuous_const.mul ((continuous_mode _).mul hg)).intervalIntegrable ..

/-- A Fejér mean of a continuous `2π`-periodic function is the trigonometric polynomial
`σ_N g(θ) = ∑_{|j| ≤ N} (1 - |j| / (N + 1)) ĝ_j e^{ijθ}`. -/
theorem fejerMean_eq_sum {g : ℝ → ℂ} (hg : Continuous g)
    (hper : Function.Periodic g (2 * π)) (N : ℕ) (θ : ℝ) :
    fejerMean N g θ =
      ∑ j ∈ Finset.Icc (-(N : ℤ)) N,
        ((1 - |(j : ℝ)| / (N + 1) : ℝ) : ℂ) * AddCircle.fourierCoeffOn (neg_lt_self pi_pos) g j *
          Complex.exp (j * θ * Complex.I) := by
  rw [fejerMean_eq_modes hg hper]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [weight, mode]
  congr 2
  ring

/-- **Fourier coefficients of a Fejér mean** (blueprint M5): for a continuous `2π`-periodic `g`,
`(σ_N g)^ₙ = (1 - |n| / (N + 1)) ĝₙ` if `|n| ≤ N`, and `0` otherwise. -/
theorem fourierCoeffOn_fejerMean {g : ℝ → ℂ} (hg : Continuous g)
    (hper : Function.Periodic g (2 * π)) (N : ℕ) (n : ℤ) :
    AddCircle.fourierCoeffOn (neg_lt_self pi_pos) (fejerMean N g) n =
      if |n| ≤ N then
        ((1 - |(n : ℝ)| / (N + 1) : ℝ) : ℂ) * AddCircle.fourierCoeffOn (neg_lt_self pi_pos) g n
      else 0 := by
  rw [fourierCoeffOn_eq_mode_integral]
  simp_rw [fejerMean_eq_modes hg hper, coeff_sum_modes]
  have hm : n ∈ Finset.Icc (-(N : ℤ)) N ↔ |n| ≤ N := by
    rw [Finset.mem_Icc, abs_le]
  simp only [hm, weight]

/-- The kernel on the complement of an angular neighbourhood of zero:
`F_N(t) ≤ ((N + 1) sin²(δ/2))⁻¹` for `δ ≤ |t| ≤ π`. -/
theorem fejerKernel_le_of_abs_ge (N : ℕ) {δ t : ℝ} (hδ : 0 < δ)
    (hδt : δ ≤ |t|) (ht : |t| ≤ π) :
    fejerKernel N t ≤ 1 / (((N : ℝ) + 1) * sin (δ / 2) ^ 2) := by
  let z := Complex.exp (Complex.I * (t : ℂ))
  have hz : ‖z‖ = 1 := Complex.norm_exp_I_mul_ofReal t
  have hm (k : ℕ) : mode k t = z ^ k := by
    rw [mode, ← Complex.exp_natCast_mul]
    push_cast
    congr 1
    ring
  have hsum : ‖∑ k ∈ Finset.range (N + 1), mode k t‖ * ‖z - 1‖ ≤ 2 := by
    rw [← norm_mul]
    simp_rw [hm, geom_sum_mul]
    exact (norm_sub_le _ _).trans (by simp [hz]; norm_num)
  have hsin : 0 < sin (δ / 2) :=
    sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [pi_pos])
  have hs : sin (δ / 2) ≤ |sin (t / 2)| := by
    have hh : sin (δ / 2) ≤ sin (|t| / 2) :=
      sin_le_sin_of_le_of_le_pi_div_two (by linarith [pi_pos]) (by linarith) (by linarith)
    have hnonneg : 0 ≤ sin (|t| / 2) := hsin.le.trans hh
    by_cases h : 0 ≤ t
    · simpa only [abs_of_nonneg h, abs_of_nonneg (by simpa only [abs_of_nonneg h] using hnonneg :
          0 ≤ sin (t / 2))] using hh
    · rw [abs_of_nonpos (le_of_not_ge h), neg_div, sin_neg] at hh
      exact hh.trans (neg_le_abs _)
  have hnorm : ‖z - 1‖ = 2 * |sin (t / 2)| := by
    rw [Complex.norm_exp_I_mul_ofReal_sub_one, Real.norm_eq_abs, abs_mul,
      abs_of_nonneg (show (0 : ℝ) ≤ 2 by norm_num)]
  have hs' := mul_le_mul_of_nonneg_left hs (show (0 : ℝ) ≤ 2 by norm_num)
  have hprod := (mul_le_mul_of_nonneg_left hs'
    (norm_nonneg (∑ k ∈ Finset.range (N + 1), mode k t))).trans (hnorm ▸ hsum)
  have hbound : ‖∑ k ∈ Finset.range (N + 1), mode k t‖ ≤ 1 / sin (δ / 2) := by
    apply (le_div_iff₀ hsin).mpr
    linarith only [hprod]
  rw [fejerKernel_eq_sq]
  have hN : 0 < (N : ℝ) + 1 := by positivity
  calc
    _ ≤ (1 / sin (δ / 2)) ^ 2 / ((N : ℝ) + 1) :=
      div_le_div_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hbound 2) hN.le
    _ = _ := by field_simp

/-- A continuous periodic function descends to a continuous function on the compact circle. -/
private theorem periodic_uniformContinuous_and_bound {g : ℝ → ℂ} (hg : Continuous g)
    (hper : Function.Periodic g (2 * π)) :
    UniformContinuous g ∧ ∃ M : ℝ, 0 ≤ M ∧ ∀ x, ‖g x‖ ≤ M := by
  let : Fact (0 < 2 * π) := ⟨two_pi_pos⟩
  let G : AddCircle (2 * π) → ℂ := hper.lift
  have hG : Continuous G := continuous_coinduced_dom.mpr hg
  have hq : UniformContinuous ((↑) : ℝ → AddCircle (2 * π)) :=
    uniformContinuous_addMonoidHom_of_continuous (AddCircle.continuous_mk' (p := 2 * π))
  obtain ⟨M, hM⟩ := isCompact_univ.exists_bound_of_continuousOn hG.continuousOn
  refine ⟨?_, max M 0, le_max_right _ _, fun x ↦ ?_⟩
  · have h := (CompactSpace.uniformContinuous_of_continuous hG).comp hq
    simpa only [Function.comp_def, G, hper.lift_coe] using h
  · exact (hM (x : AddCircle (2 * π)) (mem_univ _)).trans (le_max_left _ _)

/-- Subtracting the original function places its increment inside the Fejér integral:
`σ_N g(θ) - g(θ) = (2π)⁻¹ ∫_{-π}^{π} F_N(t) (g(θ - t) - g(θ)) dt`. -/
theorem fejerMean_sub {g : ℝ → ℂ} (hg : Continuous g) (N : ℕ) (θ : ℝ) :
    fejerMean N g θ - g θ =
      (2 * π)⁻¹ • ∫ t in -π..π, (fejerKernel N t : ℂ) * (g (θ - t) - g θ) := by
  have hF : Continuous (fun t ↦ (fejerKernel N t : ℂ)) :=
    Complex.continuous_ofReal.comp (continuous_fejerKernel N)
  have hgθ : Continuous (fun t ↦ g (θ - t)) := hg.comp (by fun_prop)
  have hmass : (2 * π)⁻¹ • (∫ t in -π..π, (fejerKernel N t : ℂ) * g θ) = g θ := by
    rw [intervalIntegral.integral_mul_const, intervalIntegral.integral_ofReal,
      integral_fejerKernel, ← smul_mul_assoc, Complex.real_smul, Complex.ofReal_inv,
      inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr two_pi_pos.ne'), one_mul]
  have h₁ : IntervalIntegrable (fun t ↦ (fejerKernel N t : ℂ) * g (θ - t)) volume (-π) π :=
    (hF.mul hgθ).intervalIntegrable ..
  have h₂ : IntervalIntegrable (fun t ↦ (fejerKernel N t : ℂ) * g θ) volume (-π) π :=
    (hF.mul continuous_const).intervalIntegrable ..
  simp_rw [mul_sub]
  rw [intervalIntegral.integral_sub h₁ h₂, smul_sub, hmass, fejerMean]

/-- **Fejér's theorem** (blueprint M5): for a continuous `2π`-periodic `g`, the Fejér means
converge to `g` uniformly on `ℝ`. -/
theorem tendstoUniformly_fejerMean {g : ℝ → ℂ} (hg : Continuous g)
    (hper : Function.Periodic g (2 * π)) :
    TendstoUniformly (fun N ↦ fejerMean N g) g atTop := by
  obtain ⟨huc, M, hM₀, hM⟩ := periodic_uniformContinuous_and_bound hg hper
  refine Metric.tendstoUniformly_iff.mpr fun ε hε ↦ ?_
  obtain ⟨d, hd, hclose⟩ := Metric.uniformContinuous_iff.mp huc (ε / 2) (by positivity)
  let δ := min d π
  have hδ : 0 < δ := lt_min hd pi_pos
  let C := 2 * M / sin (δ / 2) ^ 2
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hlim : Tendsto (fun N : ℕ ↦ C / ((N : ℝ) + 1)) atTop (𝓝 0) := by
    simpa only [mul_zero, mul_one_div] using
      tendsto_one_div_add_atTop_nhds_zero_nat.const_mul C
  filter_upwards [hlim.eventually_lt_const (show 0 < ε / 2 by positivity)] with N hN θ
  let tail := C / ((N : ℝ) + 1)
  have htail : 0 ≤ tail := by dsimp [tail]; positivity
  let f (t : ℝ) := (fejerKernel N t : ℂ) * (g (θ - t) - g θ)
  let H (t : ℝ) := (ε / 2) * fejerKernel N t + tail
  have hf : Continuous f := (Complex.continuous_ofReal.comp (continuous_fejerKernel N)).mul
    ((hg.comp (by fun_prop : Continuous (fun t : ℝ ↦ θ - t))).sub continuous_const)
  have hH : Continuous H := (continuous_const.mul (continuous_fejerKernel N)).add continuous_const
  have hest (t : ℝ) (ht : t ∈ Icc (-π) π) : ‖f t‖ ≤ H t := by
    have hF := fejerKernel_nonneg N t
    change ‖(fejerKernel N t : ℂ) * (g (θ - t) - g θ)‖ ≤ _
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hF]
    by_cases htd : |t| < δ
    · have hdist : dist (θ - t) θ < d := by
        rw [Real.dist_eq, sub_sub_cancel_left, abs_neg]
        exact htd.trans_le (min_le_left _ _)
      have hdif : ‖g (θ - t) - g θ‖ ≤ ε / 2 := by
        simpa only [dist_eq_norm] using (hclose hdist).le
      simpa only [H, mul_comm (ε / 2)] using
        (mul_le_mul_of_nonneg_left hdif hF).trans (le_add_of_nonneg_right htail)
    · have hbound := fejerKernel_le_of_abs_ge N hδ (le_of_not_gt htd) (abs_le.mpr ht)
      have hdif : ‖g (θ - t) - g θ‖ ≤ 2 * M := by
        linarith only [norm_sub_le (g (θ - t)) (g θ), hM (θ - t), hM θ]
      have h := mul_le_mul hbound hdif (norm_nonneg _) (by positivity)
      have he : 1 / (((N : ℝ) + 1) * sin (δ / 2) ^ 2) * (2 * M) = tail := by
        dsimp [tail, C]
        rw [div_div, mul_comm (sin (δ / 2) ^ 2), one_div_mul_eq_div]
      rw [he] at h
      exact h.trans (le_add_of_nonneg_left (mul_nonneg (by positivity) hF))
  rw [dist_comm, dist_eq_norm, fejerMean_sub hg, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg (inv_nonneg.mpr two_pi_pos.le)]
  change (2 * π)⁻¹ * ‖∫ t in -π..π, f t‖ < ε
  have hi : ‖∫ t in -π..π, f t‖ ≤ ∫ t in -π..π, H t :=
    (intervalIntegral.norm_integral_le_integral_norm (neg_lt_self pi_pos).le).trans
      (intervalIntegral.integral_mono_on (neg_lt_self pi_pos).le
        (hf.norm.intervalIntegrable ..) (hH.intervalIntegrable ..) hest)
  have hval : (∫ t in -π..π, H t) = (2 * π) * (ε / 2 + tail) := by
    have hk : IntervalIntegrable (fun t ↦ (ε / 2) * fejerKernel N t) volume (-π) π :=
      (continuous_const.mul (continuous_fejerKernel N)).intervalIntegrable ..
    change (∫ t in -π..π, (ε / 2) * fejerKernel N t + tail) = _
    rw [intervalIntegral.integral_add hk (continuous_const.intervalIntegrable ..),
      intervalIntegral.integral_const_mul, integral_fejerKernel, intervalIntegral.integral_const]
    rw [smul_eq_mul]
    ring
  rw [hval] at hi
  calc
    _ ≤ (2 * π)⁻¹ * ((2 * π) * (ε / 2 + tail)) :=
      mul_le_mul_of_nonneg_left hi (inv_nonneg.mpr two_pi_pos.le)
    _ = ε / 2 + tail := inv_mul_cancel_left₀ two_pi_pos.ne' _
    _ < ε := by change tail < ε / 2 at hN; linarith

end
