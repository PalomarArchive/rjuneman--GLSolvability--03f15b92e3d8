/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
import GLSolvability.Infra.HigherModes.Symplectic
import GLSolvability.Infra.HigherModes.Estimates
import GLSolvability.Infra.Fourier.Lift
import GLSolvability.Infra.Elliptic.RemovableOrigin
import GLSolvability.Infra.Setup.Norms
import GLSolvability.Infra.Setup.Holder
import GLSolvability.Infra.ModeSystem.Conjugacy
import GLSolvability.Mathlib.Analysis.InnerProductSpace.PolarRepresentation

/-!
# Solvability in mode two

Node H8 of `BLUEPRINT.md` (Proposition 4.1, Corollary 4.2 and Remark 4.9 of the paper at `k = 2`).
For locally Hölder `h` with `‖h‖_** < ∞` whose quotient `h/(iW)` is a single mode `2` of either
type, the equation `Lφ = h` has a solution `φ ∈ C²(ℝ²)` with `|φ/(iW)| ≤ C ‖h‖_**` off the origin:
the mode coefficients of `h/(iW)` are the forcing (F4, G4); the particular solution (4.16) of H6
for the symplectic basis of H5 is bounded by H7 (type 2 by K2); the lift solves `Lφ = h` off the
origin (F4), and the origin is removable (E5). As for mode one (T9), no orthogonality is needed.

The supporting results for D2 are stated for general `k`, with mode restrictions where needed.

## Main results

* `GLSolvability.mode_two_solvability`
* `IsVortexProfile.exists_modeCoeff_psi_bounds`
* `IsSingleMode.polar_eq_modeProfile_modeCoeff`
* `IsVortexProfile.exists_highMode_particular`
* `laplacian_finset_sum`
* `linearizedOp_finset_sum`
* `IsVortexProfile.exists_solution_of_isModeSolution_sum`
* `IsVortexProfile.exists_solution_of_isModeSolution`
* `IsVortexProfile.exists_highMode_solution`
-/

open Set Real MeasureTheory Filter Topology
open scoped NNReal ENNReal Laplacian InnerProductSpace

namespace GLSolvability

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

variable {w : ℝ → ℝ}

/-! ### Step 1: the forcing (every `k`) -/

/-- `(r, θ) ↦ ψ(r e^{iθ})` is jointly continuous on `(0, ∞) × ℝ` for continuous `h`. -/
private theorem continuous_psi_polar_prod (hw : IsVortexProfile w) {h : ℝ² → ℂ}
    (hh : Continuous h) :
    Continuous (fun z : Ioi (0 : ℝ) × ℝ ↦ psi w h (EuclideanSpace.polar (z.1 : ℝ) z.2)) := by
  have hp : Continuous (fun z : Ioi (0 : ℝ) × ℝ ↦ EuclideanSpace.polar (z.1 : ℝ) z.2) := by
    unfold EuclideanSpace.polar
    fun_prop
  have hne : ∀ z : Ioi (0 : ℝ) × ℝ, EuclideanSpace.polar (z.1 : ℝ) z.2 ≠ 0 := by
    intro z h0
    have := EuclideanSpace.norm_polar_of_pos z.1.2 z.2
    rw [h0, norm_zero] at this
    exact (ne_of_gt z.1.2) this.symm
  have hW : Continuous (vortex w) := hw.contDiff_vortex.continuous
  exact (hh.comp hp).div (continuous_const.mul (hW.comp hp))
    fun z ↦ mul_ne_zero Complex.I_ne_zero (hw.vortex_ne_zero (hne z))

/-- A pair of continuous functions is continuous into `ℝ²`. -/
private theorem continuous_euclidean_pair {X : Type*} [TopologicalSpace X] {a b : X → ℝ}
    (ha : Continuous a) (hb : Continuous b) : Continuous (fun x ↦ (!₂[a x, b x] : ℝ²)) := by
  have h : Continuous (fun x ↦ ![a x, b x]) := by
    refine continuous_pi fun i ↦ ?_
    fin_cases i
    · exact ha
    · exact hb
  exact (EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.comp h

/-- The mode coefficients of `h/(iW)` are continuous in the radius on `(0, ∞)`, for every `k`
and `l` and continuous `h`. -/
private theorem continuousOn_modeCoeff_psi (hw : IsVortexProfile w) {h : ℝ² → ℂ} (hh : Continuous h)
    (k : ℕ) (l : ModeType) : ContinuousOn (modeCoeff (psi w h) k l) (Ioi 0) := by
  have hc := continuous_psi_polar_prod hw hh
  have hI : ∀ (g : ℂ → ℝ) (c : ℝ → ℝ), Continuous g → Continuous c →
      Continuous (fun r : Ioi (0 : ℝ) ↦
        π⁻¹ * ∫ θ in -π..π, g (psi w h (EuclideanSpace.polar (r : ℝ) θ)) * c θ) := by
    intro g c hg hc'
    exact continuous_const.mul
      (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (μ := volume)
        (f := fun (r : Ioi (0 : ℝ)) θ ↦ g (psi w h (EuclideanSpace.polar (r : ℝ) θ)) * c θ)
        ((hg.comp hc).mul (hc'.comp continuous_snd)) (-π) π)
  have hcos : Continuous (fun θ : ℝ ↦ cos (k * θ)) := by fun_prop
  have hsin : Continuous (fun θ : ℝ ↦ sin (k * θ)) := by fun_prop
  refine continuousOn_iff_continuous_domRestrict.mpr ?_
  cases l
  · exact continuous_euclidean_pair (hI _ _ Complex.continuous_re hcos)
      (hI _ _ Complex.continuous_im hsin)
  · exact continuous_euclidean_pair (hI _ _ Complex.continuous_re hsin)
      (hI _ _ Complex.continuous_im hcos)

/-- `|π⁻¹ ∫_{−π}^{π} g c| ≤ 2M` for `|g| ≤ M` and `|c| ≤ 1`. -/
private theorem abs_inv_pi_mul_integral_le {g c : ℝ → ℝ} {M : ℝ} (hg : ∀ θ, |g θ| ≤ M)
    (hc : ∀ θ, |c θ| ≤ 1) : |π⁻¹ * ∫ θ in -π..π, g θ * c θ| ≤ 2 * M := by
  have hb : ∀ θ ∈ Set.uIoc (-π) π, ‖g θ * c θ‖ ≤ M := fun θ _ ↦ by
    rw [Real.norm_eq_abs, abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (hc θ)).trans (hg θ)
  have hI := intervalIntegral.norm_integral_le_of_norm_le_const hb
  rw [Real.norm_eq_abs, show π - -π = 2 * π by ring,
    abs_of_pos (by positivity : (0 : ℝ) < 2 * π)] at hI
  rw [abs_mul, abs_inv, abs_of_pos pi_pos]
  calc π⁻¹ * |∫ θ in -π..π, g θ * c θ| ≤ π⁻¹ * (M * (2 * π)) :=
        mul_le_mul_of_nonneg_left hI (by positivity)
    _ = 2 * M := by field_simp

/-- The mode coefficients are at most twice the bounds of the real and imaginary parts on the
circle. -/
private theorem abs_modeCoeff_le {q : ℝ² → ℂ} {r : ℝ} (k : ℕ) (l : ModeType) {M₀ M₁ : ℝ}
    (h₀ : ∀ θ, |(q (EuclideanSpace.polar r θ)).re| ≤ M₀)
    (h₁ : ∀ θ, |(q (EuclideanSpace.polar r θ)).im| ≤ M₁) :
    |modeCoeff q k l r 0| ≤ 2 * M₀ ∧ |modeCoeff q k l r 1| ≤ 2 * M₁ := by
  have hc : ∀ θ : ℝ, |cos (k * θ)| ≤ 1 := fun θ ↦ abs_cos_le_one _
  have hs : ∀ θ : ℝ, |sin (k * θ)| ≤ 1 := fun θ ↦ abs_sin_le_one _
  cases l
  · exact ⟨abs_inv_pi_mul_integral_le h₀ hc, abs_inv_pi_mul_integral_le h₁ hs⟩
  · exact ⟨abs_inv_pi_mul_integral_le h₀ hs, abs_inv_pi_mul_integral_le h₁ hc⟩

/-- `‖v‖ ≤ |v₀| + |v₁|` on `ℝ²` (as `ModeOneEstimates.norm_le_abs_add_abs`). -/
private theorem norm_le_abs_add_abs (v : ℝ²) : ‖v‖ ≤ |v 0| + |v 1| :=
  ModeOneEstimates.norm_le_abs_add_abs v

/-- **Step 1** (every `k`, both types): for continuous `h` with `‖h‖_** < ∞`, the mode
coefficients `f = modeCoeff (psi w h) k l` are continuous on `(0, ∞)`, `|f| ≤ C‖h‖_**/r` on
`(0, 2]`, and `|f₁| ≤ C‖h‖_** r⁻²`, `|f₂| ≤ C‖h‖_**` on `[2, ∞)` (G4). -/
theorem IsVortexProfile.exists_modeCoeff_psi_bounds (hw : IsVortexProfile w) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (h : ℝ² → ℂ), Continuous h → normStarStar w h ≠ ⊤ →
      ∀ (k : ℕ) (l : ModeType), ContinuousOn (modeCoeff (psi w h) k l) (Ioi 0) ∧
        (∀ r ∈ Ioc (0 : ℝ) 2,
          ‖modeCoeff (psi w h) k l r‖ ≤ C * (normStarStar w h).toReal / r) ∧
        (∀ r, 2 ≤ r →
          |modeCoeff (psi w h) k l r 0| ≤ C * (normStarStar w h).toReal / r ^ 2 ∧
          |modeCoeff (psi w h) k l r 1| ≤ C * (normStarStar w h).toReal) := by
  obtain ⟨C₀, hC₀, hpsi⟩ := hw.exists_norm_psi_le_of_normStarStar
  refine ⟨4 * C₀ + 2, by positivity, fun h hh hne k l ↦
    ⟨continuousOn_modeCoeff_psi hw hh k l, fun r hr ↦ ?_, fun r hr ↦ ?_⟩⟩
  · have hH0 : 0 ≤ (normStarStar w h).toReal := ENNReal.toReal_nonneg
    have hn : ∀ θ, ‖EuclideanSpace.polar r θ‖ = r := EuclideanSpace.norm_polar_of_pos hr.1
    have b : ∀ θ, ‖psi w h (EuclideanSpace.polar r θ)‖ ≤
        C₀ * (normStarStar w h).toReal / r := fun θ ↦ by
      have := hpsi h hne (EuclideanSpace.polar r θ) (by rw [hn]; exact hr.1)
        (by rw [hn]; exact hr.2)
      rwa [hn] at this
    obtain ⟨e0, e1⟩ := abs_modeCoeff_le (q := psi w h) k l
      (fun θ ↦ (Complex.abs_re_le_norm _).trans (b θ))
      (fun θ ↦ (Complex.abs_im_le_norm _).trans (b θ))
    have hsplit : (4 * C₀ + 2) * (normStarStar w h).toReal / r =
        4 * (C₀ * (normStarStar w h).toReal / r) + 2 * ((normStarStar w h).toReal / r) := by
      ring
    have hHr : 0 ≤ (normStarStar w h).toReal / r := div_nonneg hH0 hr.1.le
    rw [hsplit]
    exact (norm_le_abs_add_abs _).trans (by linarith)
  · have hH0 : 0 ≤ (normStarStar w h).toReal := ENNReal.toReal_nonneg
    have hr0 : 0 < r := by linarith
    have hn : ∀ θ, ‖EuclideanSpace.polar r θ‖ = r := EuclideanSpace.norm_polar_of_pos hr0
    have a0 : ∀ θ, |(psi w h (EuclideanSpace.polar r θ)).re| ≤
        (normStarStar w h).toReal / r ^ 2 := fun θ ↦ by
      have := abs_re_psi_le_of_normStarStar hne (x := EuclideanSpace.polar r θ)
        (by rw [hn]; exact hr)
      rwa [hn] at this
    have a1 : ∀ θ, |(psi w h (EuclideanSpace.polar r θ)).im| ≤ (normStarStar w h).toReal :=
      fun θ ↦ abs_im_psi_le_of_normStarStar hne (by rw [hn]; exact hr)
    obtain ⟨e0, e1⟩ := abs_modeCoeff_le (q := psi w h) k l a0 a1
    have hr2 : 0 < r ^ 2 := by positivity
    refine ⟨e0.trans ?_, e1.trans (by nlinarith)⟩
    rw [mul_div_assoc]
    exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)

/-- A single mode `k ≥ 1` of type `l` is the profile of its own mode coefficients (F2). -/
theorem IsSingleMode.polar_eq_modeProfile_modeCoeff {q : ℝ² → ℂ} {k : ℕ} (hk : 1 ≤ k) {l : ModeType}
    {s : Set ℝ} (hq : IsSingleMode q k l s) :
    ∀ r ∈ s, ∀ θ, q (EuclideanSpace.polar r θ) = modeProfile k l (modeCoeff q k l r) θ := by
  obtain ⟨v, hv⟩ := hq
  intro r hr θ
  have hm := (modeCoeff_modeProfile hk (hv r hr)).1 k hk l
  rw [if_pos ⟨rfl, rfl⟩] at hm
  rw [hm, hv r hr θ]

/-! ### Step 2: the radial solution (`k ≥ 2`) -/

/-- `r |log r| ≤ 1` on `(0, 1]` (copy of a private lemma of `Infra/ModeOne/TypeOne.lean`). -/
private theorem mul_abs_log_le_one {r : ℝ} (hr : 0 < r) (hr1 : r ≤ 1) : r * |log r| ≤ 1 := by
  have := Real.abs_log_mul_self_lt r hr hr1
  rw [abs_mul, abs_of_pos hr] at this
  linarith

/-- The radial solution of type 1 for `k ≥ 2`: H5, H6 and H7, with H7's envelope on `(0, 1/2]`
bounded by `1`. -/
private theorem exists_highMode_particular_one (hw : IsVortexProfile w) {k : ℕ} (hk : 2 ≤ k) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (f : ℝ → ℝ²) (A : ℝ), ContinuousOn f (Ioi 0) →
      (∀ r ∈ Ioc (0 : ℝ) 2, ‖f r‖ ≤ A / r) →
      (∀ r, 2 ≤ r → |f r 0| ≤ A / r ^ 2 ∧ |f r 1| ≤ A) →
      ∃ u u' : ℝ → ℝ², IsModeSolution w k 1 (Ioi 0) f u u' ∧
        ∀ r, 0 < r → ‖u r‖ ≤ C * A := by
  obtain ⟨z, z', hz, hs⟩ := hw.exists_highMode_symplecticBasis hk
  obtain ⟨C, hC, hest⟩ := hz.exists_highMode_estimates hw hk
  refine ⟨C, hC, fun f A hfc hf₀ hf₁ ↦ ?_⟩
  have hA : 0 ≤ A := by
    have := hf₀ 1 ⟨one_pos, by norm_num⟩
    rw [div_one] at this
    exact (norm_nonneg _).trans this
  have hCA : 0 ≤ C * A := mul_nonneg hC hA
  obtain ⟨e₀, e₁⟩ := hest f A hfc hf₀ hf₁
  refine ⟨_, _, hw.higher_mode_representation hk hz hs hfc hf₀ hf₁, fun r hr ↦ ?_⟩
  rcases le_or_gt r (1 / 2) with h | h
  · refine (e₀ r ⟨hr, h⟩).trans (mul_le_of_le_one_right hCA ?_)
    split_ifs
    · exact le_rfl
    · exact mul_abs_log_le_one hr (by linarith)
    · linarith
  · exact e₁ r h.le

/-- **Step 2** (every `k ≥ 2`, both types; K2 for type 2): for a forcing with G4's bounds there is
a solution `u` of the mode-`k` system of type `l` on `(0, ∞)` with `|u| ≤ C A` there. -/
theorem IsVortexProfile.exists_highMode_particular (hw : IsVortexProfile w) {k : ℕ} (hk : 2 ≤ k) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (l : ModeType) (f : ℝ → ℝ²) (A : ℝ), ContinuousOn f (Ioi 0) →
      (∀ r ∈ Ioc (0 : ℝ) 2, ‖f r‖ ≤ A / r) →
      (∀ r, 2 ≤ r → |f r 0| ≤ A / r ^ 2 ∧ |f r 1| ≤ A) →
      ∃ u u' : ℝ → ℝ², IsModeSolution w k l.sign (Ioi 0) f u u' ∧
        ∀ r, 0 < r → ‖u r‖ ≤ C * A := by
  obtain ⟨C, hC, H⟩ := exists_highMode_particular_one hw hk
  refine ⟨C, hC, fun l f A hfc hf₀ hf₁ ↦ ?_⟩
  cases l
  · exact H f A hfc hf₀ hf₁
  · set g : ℝ → ℝ² := fun r ↦ signFlip (f r) with hg
    have hgc : ContinuousOn g (Ioi 0) := signFlip.continuous.comp_continuousOn hfc
    have hg₀ : ∀ r ∈ Ioc (0 : ℝ) 2, ‖g r‖ ≤ A / r := fun r hr ↦ by
      rw [hg, norm_signFlip]; exact hf₀ r hr
    have hg₁ : ∀ r, 2 ≤ r → |g r 0| ≤ A / r ^ 2 ∧ |g r 1| ≤ A := fun r hr ↦ by
      rw [hg, abs_signFlip_apply, abs_signFlip_apply]; exact hf₁ r hr
    obtain ⟨u, u', hu, b⟩ := H g A hgc hg₀ hg₁
    refine ⟨fun r ↦ signFlip (u r), fun r ↦ signFlip (u' r), ?_, fun r hr ↦ ?_⟩
    · rw [isModeSolution_two_iff]
      simp only [signFlip_signFlip]
      exact hu
    · rw [norm_signFlip]; exact b r hr

/-! ### Step 3: the lift and the origin (every `k`, finite sums of modes) -/

/-- The Laplacian of a finite sum of functions `C²` at `x`. -/
theorem laplacian_finset_sum {ι : Type*} (s : Finset ι) {g : ι → ℝ² → ℂ} {x : ℝ²}
    (hg : ∀ i ∈ s, ContDiffAt ℝ 2 (g i) x) :
    Δ (fun y ↦ ∑ i ∈ s, g i y) x = ∑ i ∈ s, Δ (g i) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hs : ∀ i ∈ s, ContDiffAt ℝ 2 (g i) x := fun i hi ↦ hg i (Finset.mem_insert_of_mem hi)
    have he : (fun y ↦ ∑ i ∈ insert a s, g i y) = g a + fun y ↦ ∑ i ∈ s, g i y := by
      funext y
      simp [Finset.sum_insert ha]
    rw [he, (hg a (Finset.mem_insert_self a s)).laplacian_add (ContDiffAt.sum hs), ih hs,
      Finset.sum_insert ha]

/-- `L` of a finite sum of functions `C²` at `x`. -/
theorem linearizedOp_finset_sum {ι : Type*} (s : Finset ι) {g : ι → ℝ² → ℂ} {x : ℝ²}
    (hg : ∀ i ∈ s, ContDiffAt ℝ 2 (g i) x) :
    linearizedOp w (fun y ↦ ∑ i ∈ s, g i y) x = ∑ i ∈ s, linearizedOp w (g i) x := by
  simp only [linearizedOp, laplacian_finset_sum s hg, inner_sum, Complex.ofReal_sum,
    Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]

/-- **Step 3, finite sums** (every `k`, both types; for D2): if `h/(iW)` is the finite sum over
`i ∈ s` of the mode-`kᵢ` profiles of type `lᵢ` with coefficients `fᵢ`, and each `uᵢ` solves the
mode-`kᵢ` system of type `lᵢ` with forcing `fᵢ` on `(0, ∞)` and is bounded near `0`, then
`Lφ = h` on `ℝ²` for some `φ ∈ C²(ℝ²)` with `φ/(iW) = ∑ᵢ modeLift kᵢ lᵢ uᵢ` off the origin
(F4, E5). -/
theorem IsVortexProfile.exists_solution_of_isModeSolution_sum (hw : IsVortexProfile w)
    {ι : Type*}
    (s : Finset ι) (k : ι → ℕ) (l : ι → ModeType) {h : ℝ² → ℂ} (hh : LocallyHolder h)
    {f u u' : ι → ℝ → ℝ²} (hfc : ∀ i ∈ s, ContinuousOn (f i) (Ioi 0))
    (hf : ∀ r ∈ Ioi (0 : ℝ), ∀ θ, psi w h (EuclideanSpace.polar r θ) =
      ∑ i ∈ s, modeProfile (k i) (l i) (f i r) θ)
    (hu : ∀ i ∈ s, IsModeSolution w (k i) (l i).sign (Ioi 0) (f i) (u i) (u' i))
    (hb : ∀ i ∈ s, u i =O[𝓝[>] 0] fun _ ↦ (1 : ℝ)) :
    ∃ φ : ℝ² → ℂ, ContDiff ℝ 2 φ ∧ (∀ x, linearizedOp w φ x = h x) ∧
      ∀ x : ℝ², x ≠ 0 → psi w φ x = ∑ i ∈ s, modeLift (k i) (l i) (u i) x := by
  set g : ι → ℝ² → ℂ := fun i y ↦ Complex.I * vortex w y * modeLift (k i) (l i) (u i) y with hg
  set φ₀ : ℝ² → ℂ := fun y ↦ ∑ i ∈ s, g i y with hφ₀
  have hF4 : ∀ x : ℝ², x ≠ 0 → ∀ i ∈ s, ContDiffAt ℝ 2 (g i) x ∧
      linearizedOp w (g i) x = Complex.I * vortex w x * modeLift (k i) (l i) (f i) x :=
    fun x hx i hi ↦ linearizedOp_iW_modeLift hw (k i) (l i) isOpen_Ioi subset_rfl (hfc i hi)
      (hu i hi) (x := x) (norm_pos_iff.mpr hx)
  have hpsi : ∀ x : ℝ², x ≠ 0 → ∑ i ∈ s, modeLift (k i) (l i) (f i) x = psi w h x := by
    intro x hx
    obtain ⟨θ, hθ⟩ := EuclideanSpace.exists_polar x
    have hxp : 0 < ‖x‖ := norm_pos_iff.mpr hx
    rw [← hθ, hf ‖x‖ hxp θ]
    exact Finset.sum_congr rfl fun i _ ↦ modeLift_polar (k i) (l i) (f i) hxp θ
  have hL : ∀ x : ℝ², x ≠ 0 → ContDiffAt ℝ 2 φ₀ x ∧ linearizedOp w φ₀ x = h x := by
    intro x hx
    refine ⟨ContDiffAt.sum fun i hi ↦ (hF4 x hx i hi).1, ?_⟩
    rw [hφ₀, linearizedOp_finset_sum s fun i hi ↦ (hF4 x hx i hi).1,
      Finset.sum_congr rfl fun i hi ↦ (hF4 x hx i hi).2, ← Finset.mul_sum, hpsi x hx, psi,
      mul_div_cancel₀ _ (mul_ne_zero Complex.I_ne_zero (hw.vortex_ne_zero hx))]
  have hbdd : ∃ a > (0 : ℝ), ∃ M : ℝ, ∀ x ∈ Metric.ball (0 : ℝ²) a \ {0}, ‖φ₀ x‖ ≤ M := by
    obtain ⟨c, hc⟩ := (Asymptotics.IsBigO.sum (A := fun i r ↦ ‖u i r‖) (s := s)
      fun i hi ↦ (hb i hi).norm_left).bound
    obtain ⟨a, ha, hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hc
    refine ⟨a, ha, c, fun x hx ↦ ?_⟩
    have hx0 : x ≠ 0 := hx.2
    have hxp : 0 < ‖x‖ := norm_pos_iff.mpr hx0
    have hxa : ‖x‖ < a := by simpa using hx.1
    have hW : ‖vortex w x‖ ≤ 1 := by
      rw [hw.norm_vortex_eq hx0]
      exact (hw.lt_one hxp).le
    have hcx := hsub ⟨hxp, hxa⟩
    simp only [Set.mem_ofPred_eq, norm_one, mul_one, Finset.sum_apply, Real.norm_eq_abs] at hcx
    refine (norm_sum_le _ _).trans ?_
    refine (Finset.sum_le_sum fun i _ ↦ ?_).trans ((le_abs_self _).trans hcx)
    simp only [hg, norm_mul, Complex.norm_I, one_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) hW).trans (norm_modeLift_le _ _ _ x)
  obtain ⟨c, hφC2, hφeq⟩ := linearizedOp_removable_origin_of_locallyHolder hw
    (fun x hx ↦ (hL x hx).1) hbdd hh (fun x hx ↦ (hL x hx).2)
  refine ⟨Function.update φ₀ 0 c, hφC2, hφeq, fun x hx ↦ ?_⟩
  have he : psi w (Function.update φ₀ 0 c) x = psi w φ₀ x := by
    simp only [psi, Function.update_of_ne hx]
  rw [he, hφ₀, psi, ← Finset.mul_sum,
    mul_div_cancel_left₀ _ (mul_ne_zero Complex.I_ne_zero (hw.vortex_ne_zero hx))]

/-- **Step 3** (every `k`, both types): if `h/(iW)` is the mode-`k` profile of type `l` with
coefficients `f`, and `u` solves the mode-`k` system of type `l` with forcing `f` on `(0, ∞)` and
is bounded near `0`, then `Lφ = h` on `ℝ²` for some `φ ∈ C²(ℝ²)` with
`φ/(iW) = modeLift k l u` off the origin (F4, E5). -/
theorem IsVortexProfile.exists_solution_of_isModeSolution (hw : IsVortexProfile w)
    {k : ℕ} {l : ModeType}
    {h : ℝ² → ℂ} (hh : LocallyHolder h) {f u u' : ℝ → ℝ²} (hfc : ContinuousOn f (Ioi 0))
    (hf : ∀ r ∈ Ioi (0 : ℝ), ∀ θ,
      psi w h (EuclideanSpace.polar r θ) = modeProfile k l (f r) θ)
    (hu : IsModeSolution w k l.sign (Ioi 0) f u u') (hb : u =O[𝓝[>] 0] fun _ ↦ (1 : ℝ)) :
    ∃ φ : ℝ² → ℂ, ContDiff ℝ 2 φ ∧ (∀ x, linearizedOp w φ x = h x) ∧
      ∀ x : ℝ², x ≠ 0 → psi w φ x = modeLift k l u x := by
  obtain ⟨φ, hφ, hL, hψ⟩ := hw.exists_solution_of_isModeSolution_sum (Finset.univ : Finset Unit)
    (fun _ ↦ k) (fun _ ↦ l) hh (f := fun _ ↦ f) (u := fun _ ↦ u) (u' := fun _ ↦ u')
    (fun _ _ ↦ hfc) (fun r hr θ ↦ by simpa using hf r hr θ) (fun _ _ ↦ hu) (fun _ _ ↦ hb)
  exact ⟨φ, hφ, hL, fun x hx ↦ by simpa using hψ x hx⟩

/-! ### The core statement for every `k ≥ 2` -/

/-- **Proposition 4.1, Corollary 4.2 and Remark 4.9 for one `k ≥ 2`**: there is `C ≥ 0`,
depending only on `w` and `k`, such that for every locally Hölder `h` with `‖h‖_** < ∞` and
`h/(iW)` a single mode `k` of type `l`, `Lφ = h` has a solution `φ ∈ C²(ℝ²)` with `φ/(iW)` a
single mode `k` of type `l` and `|φ/(iW)| ≤ C‖h‖_**` off the origin. -/
theorem IsVortexProfile.exists_highMode_solution (hw : IsVortexProfile w) {k : ℕ} (hk : 2 ≤ k) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (l : ModeType) (h : ℝ² → ℂ), LocallyHolder h →
      normStarStar w h ≠ ⊤ → IsSingleMode (psi w h) k l (Ioi 0) →
      ∃ φ : ℝ² → ℂ, ContDiff ℝ 2 φ ∧ (∀ x, linearizedOp w φ x = h x) ∧
        IsSingleMode (psi w φ) k l (Ioi 0) ∧
        ∀ x : ℝ², x ≠ 0 → ‖psi w φ x‖ ≤ C * (normStarStar w h).toReal := by
  obtain ⟨C₁, hC₁, hF⟩ := hw.exists_modeCoeff_psi_bounds
  obtain ⟨C₂, hC₂, hO⟩ := hw.exists_highMode_particular hk
  refine ⟨C₂ * C₁, by positivity, fun l h hh hne hsm ↦ ?_⟩
  obtain ⟨hfc, hf₀, hf₁⟩ := hF h hh.continuous hne k l
  obtain ⟨u, u', hu, hb⟩ := hO l _ (C₁ * (normStarStar w h).toReal) hfc hf₀ hf₁
  obtain ⟨φ, hφ, hL, hψ⟩ := hw.exists_solution_of_isModeSolution hh hfc
    (hsm.polar_eq_modeProfile_modeCoeff (by omega)) hu
    (Asymptotics.IsBigO.of_bound (C₂ * (C₁ * (normStarStar w h).toReal))
      (eventually_nhdsWithin_of_forall fun r hr ↦ by simpa using hb r hr))
  refine ⟨φ, hφ, hL, ⟨u, fun r hr θ ↦ ?_⟩, fun x hx ↦ ?_⟩
  · have hp : EuclideanSpace.polar r θ ≠ 0 := by
      intro h0
      have := EuclideanSpace.norm_polar_of_pos (mem_Ioi.mp hr) θ
      rw [h0, norm_zero] at this
      exact (ne_of_gt (mem_Ioi.mp hr)) this.symm
    rw [hψ _ hp, modeLift_polar k l u (mem_Ioi.mp hr)]
  · rw [hψ x hx, mul_assoc]
    exact (norm_modeLift_le k l u x).trans (hb ‖x‖ (norm_pos_iff.mpr hx))

/-! ### H8 -/

/-- **Paper Proposition 4.1, Corollary 4.2 and Remark 4.9 at `k = 2`** (blueprint H8): there is
`C ≥ 0`, depending only on `w`, such that for every locally Hölder `h` with `‖h‖_** < ∞` and
`h/(iW)` a single mode `2` of either type, the equation `Lφ = h` has a solution `φ ∈ C²(ℝ²)` with
`|φ/(iW)| ≤ C ‖h‖_**` off the origin. -/
theorem mode_two_solvability {w : ℝ → ℝ} (hw : IsVortexProfile w) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (l : ModeType) (h : ℝ² → ℂ), LocallyHolder h → normStarStar w h ≠ ⊤ →
      IsSingleMode (psi w h) 2 l (Ioi 0) →
      ∃ φ : ℝ² → ℂ, ContDiff ℝ 2 φ ∧ (∀ x, linearizedOp w φ x = h x) ∧
        ∀ x : ℝ², x ≠ 0 → ‖psi w φ x‖ ≤ C * (normStarStar w h).toReal := by
  obtain ⟨C, hC, H⟩ := hw.exists_highMode_solution le_rfl
  refine ⟨C, hC, fun l h hh hne hsm ↦ ?_⟩
  obtain ⟨φ, hφ, hL, -, hb⟩ := H l h hh hne hsm
  exact ⟨φ, hφ, hL, hb⟩

end GLSolvability
