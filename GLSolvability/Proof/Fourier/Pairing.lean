/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GLSolvability.Proof.Fourier.LowModesBounds
public import GLSolvability.Proof.Setup.Pairing
public import GLSolvability.Preliminaries.MeasureTheory.Integral.EuclideanPolar

/-!
# The translation pairings by mode

Node F7 of `BLUEPRINT.md`. With `ψ = h/(iW)`, `p = w² r` and `ζ = (1/r, −w'/w)` (the translation
solution `z₁₁` of T1), the pairings of `h` with the translations `∂₁W`, `∂₂W` see only the mode `1`
of `ψ`:
* `⟨h, ∂₂W⟩ = π ∫₀^∞ p u·ζ dr`, `u` the mode-`1` coefficients of type 1;
* `⟨h, ∂₁W⟩ = −π ∫₀^∞ p (u₁, −u₂)·ζ dr`, `u` the mode-`1` coefficients of type 2.
Both follow from G3's polar forms of the integrands, integrated over each circle (M16): the
`θ`-integrals are exactly `π` times the coefficients `modeCoeff`. Hence the pieces of F6 pair as
`h` does: `h¹₁` with `∂₂W` and `h²₁` with `∂₁W`, and every other pairing of a piece vanishes.

## Main results

* `GLSolvability.IsVortexProfile.integral_inner_fderiv_vortex_one_eq`,
  `GLSolvability.IsVortexProfile.integral_inner_fderiv_vortex_zero_eq`
* `GLSolvability.IsVortexProfile.integral_inner_lowModeProjection_one`,
  `GLSolvability.IsVortexProfile.integral_inner_lowModeProjection_two`
* `GLSolvability.IsVortexProfile.integral_inner_modeZeroProjection` and the other vanishing
  pairings
-/

@[expose] public section

open Set Real MeasureTheory
open scoped InnerProductSpace

namespace GLSolvability

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

variable {w : ℝ → ℝ}

/-- The four mode-`1` coefficients written out. -/
private theorem modeCoeff_one_apply (q : ℝ² → ℂ) (r : ℝ) :
    modeCoeff q 1 .one r 0 =
        π⁻¹ * ∫ θ in -π..π, (q (EuclideanSpace.polar r θ)).re * cos θ ∧
      modeCoeff q 1 .one r 1 =
        π⁻¹ * ∫ θ in -π..π, (q (EuclideanSpace.polar r θ)).im * sin θ ∧
      modeCoeff q 1 .two r 0 =
        π⁻¹ * ∫ θ in -π..π, (q (EuclideanSpace.polar r θ)).re * sin θ ∧
      modeCoeff q 1 .two r 1 =
        π⁻¹ * ∫ θ in -π..π, (q (EuclideanSpace.polar r θ)).im * cos θ := by
  simp [modeCoeff]

/-- The pairing in iterated polar coordinates, the `θ`-integral as an interval integral. -/
private theorem integral_inner_polar (hw : IsVortexProfile w) {h : ℝ² → ℂ} (hh : Continuous h)
    (hn : normStarStar w h ≠ ⊤) (j : Fin 2) :
    ∫ x, ⟪h x, fderiv ℝ (vortex w) x (EuclideanSpace.single j 1)⟫_ℝ =
      ∫ r in Ioi 0, ∫ θ in -π..π, r * ⟪h (EuclideanSpace.polar r θ),
        fderiv ℝ (vortex w) (EuclideanSpace.polar r θ) (EuclideanSpace.single j 1)⟫_ℝ := by
  rw [EuclideanSpace.integral_eq_integral_polar_iterated
    (hw.integrable_inner_fderiv_vortex hh.aestronglyMeasurable hn j)]
  refine setIntegral_congr_fun measurableSet_Ioi fun r _ ↦ ?_
  rw [intervalIntegral.integral_of_le (by linarith [pi_pos]), integral_Ioc_eq_integral_Ioo]
  rfl

/-- `ψ_g` is continuous on every circle of radius `r > 0` when `g` is continuous. -/
private theorem continuousOn_psi_sphere (hw : IsVortexProfile w) {g : ℝ² → ℂ} (hg : Continuous g)
    {r : ℝ} (hr : 0 < r) : ContinuousOn (psi w g) (Metric.sphere 0 r) := by
  intro x hx
  have hx0 : x ≠ 0 := by
    rintro rfl
    rw [mem_sphere_zero_iff_norm, norm_zero] at hx
    exact hr.ne' hx.symm
  exact (hg.continuousAt.div (continuousAt_const.mul hw.contDiff_vortex.continuous.continuousAt)
    (mul_ne_zero Complex.I_ne_zero (hw.vortex_ne_zero hx0))).continuousWithinAt

/-- The mode-`1` coefficients vanish on a circle where `q` is constant. -/
private theorem modeCoeff_one_of_const {q : ℝ² → ℂ} {r : ℝ} {c : ℂ}
    (hq : ∀ θ, q (EuclideanSpace.polar r θ) = c) (l : ModeType) : modeCoeff q 1 l r = 0 := by
  obtain ⟨h0, h1, h2, h3⟩ := modeCoeff_one_apply q r
  simp only [hq, intervalIntegral.integral_const_mul, integral_cos, integral_sin, sin_neg,
    cos_neg, sin_pi, sub_self, neg_zero, mul_zero] at h0 h1 h2 h3
  ext i
  fin_cases i <;> cases l <;> simp [h0, h1, h2, h3]

/-- **Pairing with `∂₂W`** (blueprint F7): for continuous `h` with `‖h‖_** < ∞`,
`⟨h, ∂₂W⟩ = π ∫₀^∞ p (u₁/r − u₂ w'/w) dr`, `u` the mode-`1` coefficients of type 1 of `h/(iW)`. -/
theorem IsVortexProfile.integral_inner_fderiv_vortex_one_eq (hw : IsVortexProfile w)
    {h : ℝ² → ℂ} (hh : Continuous h) (hn : normStarStar w h ≠ ⊤) :
    ∫ x, ⟪h x, fderiv ℝ (vortex w) x (EuclideanSpace.single 1 1)⟫_ℝ =
      π * ∫ r in Ioi 0, w r ^ 2 * r * (modeCoeff (psi w h) 1 .one r 0 * r⁻¹ -
        modeCoeff (psi w h) 1 .one r 1 * (deriv w r / w r)) := by
  rw [integral_inner_polar hw hh hn 1, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi fun r (hr : 0 < r) ↦ ?_
  obtain ⟨h0, h1, -, -⟩ := modeCoeff_one_apply (psi w h) r
  have hc := hw.continuous_psi_polar hh hr
  have hw0 : w r ≠ 0 := (hw.pos hr).ne'
  have e : ∀ θ, r * ⟪h (EuclideanSpace.polar r θ),
      fderiv ℝ (vortex w) (EuclideanSpace.polar r θ) (EuclideanSpace.single 1 1)⟫_ℝ =
        w r ^ 2 * ((psi w h (EuclideanSpace.polar r θ)).re * cos θ) -
          r * w r ^ 2 * (deriv w r / w r) * ((psi w h (EuclideanSpace.polar r θ)).im * sin θ) := by
    intro θ
    rw [hw.inner_fderiv_vortex_single_one_polar h hr θ]
    field_simp
  simp_rw [e]
  rw [intervalIntegral.integral_sub, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, h0, h1]
  · field_simp
  · exact (((Complex.continuous_re.comp hc).mul continuous_cos).intervalIntegrable _ _).const_mul _
  · exact (((Complex.continuous_im.comp hc).mul continuous_sin).intervalIntegrable _ _).const_mul _

/-- **Pairing with `∂₁W`** (blueprint F7): for continuous `h` with `‖h‖_** < ∞`,
`⟨h, ∂₁W⟩ = −π ∫₀^∞ p (u₁/r + u₂ w'/w) dr`, `u` the mode-`1` coefficients of type 2 of
`h/(iW)`. -/
theorem IsVortexProfile.integral_inner_fderiv_vortex_zero_eq (hw : IsVortexProfile w)
    {h : ℝ² → ℂ} (hh : Continuous h) (hn : normStarStar w h ≠ ⊤) :
    ∫ x, ⟪h x, fderiv ℝ (vortex w) x (EuclideanSpace.single 0 1)⟫_ℝ =
      -π * ∫ r in Ioi 0, w r ^ 2 * r * (modeCoeff (psi w h) 1 .two r 0 * r⁻¹ +
        modeCoeff (psi w h) 1 .two r 1 * (deriv w r / w r)) := by
  rw [integral_inner_polar hw hh hn 0, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi fun r (hr : 0 < r) ↦ ?_
  obtain ⟨-, -, h0, h1⟩ := modeCoeff_one_apply (psi w h) r
  have hc := hw.continuous_psi_polar hh hr
  have hw0 : w r ≠ 0 := (hw.pos hr).ne'
  have e : ∀ θ, r * ⟪h (EuclideanSpace.polar r θ),
      fderiv ℝ (vortex w) (EuclideanSpace.polar r θ) (EuclideanSpace.single 0 1)⟫_ℝ =
        -w r ^ 2 * ((psi w h (EuclideanSpace.polar r θ)).re * sin θ) -
          r * w r ^ 2 * (deriv w r / w r) * ((psi w h (EuclideanSpace.polar r θ)).im * cos θ) := by
    intro θ
    rw [hw.inner_fderiv_vortex_single_zero_polar h hr θ]
    field_simp
  simp_rw [e]
  rw [intervalIntegral.integral_sub, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, h0, h1]
  · field_simp
    ring
  · exact (((Complex.continuous_re.comp hc).mul continuous_sin).intervalIntegrable _ _).const_mul _
  · exact (((Complex.continuous_im.comp hc).mul continuous_cos).intervalIntegrable _ _).const_mul _

/-- Each piece of `h` is continuous with finite norm. -/
private theorem piece_facts (hw : IsVortexProfile w) {h : ℝ² → ℂ} (hh : LocallyHolder h)
    (hn : normStarStar w h ≠ ⊤) :
    (∀ k l, Continuous (lowModeProjection k l h) ∧
      normStarStar w (lowModeProjection k l h) ≠ ⊤) ∧
    (Continuous (modeZeroProjection h) ∧ normStarStar w (modeZeroProjection h) ≠ ⊤) ∧
    (Continuous (highModeRemainder h) ∧ normStarStar w (highModeRemainder h) ≠ ⊤) := by
  have hc := hh.continuous
  refine ⟨fun k l ↦ ⟨(locallyHolder_lowModeProjection hh k l).continuous, ?_⟩,
    ⟨(locallyHolder_modeZeroProjection hh).continuous, ?_⟩,
    ⟨(locallyHolder_highModeRemainder hh).continuous, ?_⟩⟩
  · exact ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofNat_ne_top hn)
      (hw.normStarStar_lowModeProjection_le hc k l)
  · exact ne_top_of_le_ne_top hn (hw.normStarStar_modeZeroProjection_le hc)
  · exact ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofNat_ne_top hn)
      (hw.normStarStar_highModeRemainder_le hc)

/-- The mode-`1` coefficients of the pieces `hˡₖ` (`k ≥ 1`). -/
private theorem modeCoeff_lowModeProjection (hw : IsVortexProfile w) {h : ℝ² → ℂ}
    (hh : Continuous h) {k : ℕ} (hk : 1 ≤ k) (l l' : ModeType) {r : ℝ} (hr : 0 < r) :
    modeCoeff (psi w (lowModeProjection k l h)) 1 l' r =
      if 1 = k ∧ l' = l then modeCoeff (psi w h) k l r else 0 :=
  (modeCoeff_modeProfile hk (hw.psi_lowModeProjection_polar hh hk l hr)).1 1 le_rfl l'

/-- **`h¹₁` pairs with `∂₂W` as `h` does** (blueprint F7). -/
theorem IsVortexProfile.integral_inner_lowModeProjection_one (hw : IsVortexProfile w)
    {h : ℝ² → ℂ} (hh : LocallyHolder h) (hn : normStarStar w h ≠ ⊤) :
    ∫ x, ⟪lowModeProjection 1 .one h x, fderiv ℝ (vortex w) x (EuclideanSpace.single 1 1)⟫_ℝ =
      ∫ x, ⟪h x, fderiv ℝ (vortex w) x (EuclideanSpace.single 1 1)⟫_ℝ := by
  obtain ⟨hg, -, -⟩ := piece_facts hw hh hn
  rw [IsVortexProfile.integral_inner_fderiv_vortex_one_eq hw (hg 1 .one).1 (hg 1 .one).2,
    IsVortexProfile.integral_inner_fderiv_vortex_one_eq hw hh.continuous hn]
  congr 1
  refine setIntegral_congr_fun measurableSet_Ioi fun r (hr : 0 < r) ↦ ?_
  simp only [modeCoeff_lowModeProjection hw hh.continuous le_rfl .one .one hr, and_self,
    ite_true]

/-- **`h²₁` pairs with `∂₁W` as `h` does** (blueprint F7). -/
theorem IsVortexProfile.integral_inner_lowModeProjection_two (hw : IsVortexProfile w)
    {h : ℝ² → ℂ} (hh : LocallyHolder h) (hn : normStarStar w h ≠ ⊤) :
    ∫ x, ⟪lowModeProjection 1 .two h x, fderiv ℝ (vortex w) x (EuclideanSpace.single 0 1)⟫_ℝ =
      ∫ x, ⟪h x, fderiv ℝ (vortex w) x (EuclideanSpace.single 0 1)⟫_ℝ := by
  obtain ⟨hg, -, -⟩ := piece_facts hw hh hn
  rw [IsVortexProfile.integral_inner_fderiv_vortex_zero_eq hw (hg 1 .two).1 (hg 1 .two).2,
    IsVortexProfile.integral_inner_fderiv_vortex_zero_eq hw hh.continuous hn]
  congr 1
  refine setIntegral_congr_fun measurableSet_Ioi fun r (hr : 0 < r) ↦ ?_
  simp only [modeCoeff_lowModeProjection hw hh.continuous le_rfl .two .two hr, and_self,
    ite_true]

/-- **The cross pairings of mode `1` vanish** (blueprint F7): `⟨h¹₁, ∂₁W⟩ = 0` and
`⟨h²₁, ∂₂W⟩ = 0`. -/
theorem IsVortexProfile.integral_inner_lowModeProjection_cross (hw : IsVortexProfile w)
    {h : ℝ² → ℂ} (hh : LocallyHolder h) (hn : normStarStar w h ≠ ⊤) :
    ∫ x, ⟪lowModeProjection 1 .one h x,
        fderiv ℝ (vortex w) x (EuclideanSpace.single 0 1)⟫_ℝ = 0 ∧
      ∫ x, ⟪lowModeProjection 1 .two h x,
        fderiv ℝ (vortex w) x (EuclideanSpace.single 1 1)⟫_ℝ = 0 := by
  obtain ⟨hg, -, -⟩ := piece_facts hw hh hn
  constructor
  · rw [IsVortexProfile.integral_inner_fderiv_vortex_zero_eq hw (hg 1 .one).1 (hg 1 .one).2]
    refine mul_eq_zero_of_right _ (setIntegral_eq_zero_of_forall_eq_zero fun r (hr : 0 < r) ↦ ?_)
    simp [modeCoeff_lowModeProjection hw hh.continuous le_rfl .one .two hr]
  · rw [IsVortexProfile.integral_inner_fderiv_vortex_one_eq hw (hg 1 .two).1 (hg 1 .two).2]
    refine mul_eq_zero_of_right _ (setIntegral_eq_zero_of_forall_eq_zero fun r (hr : 0 < r) ↦ ?_)
    simp [modeCoeff_lowModeProjection hw hh.continuous le_rfl .two .one hr]

/-- A continuous field with finite norm whose mode-`1` coefficients vanish on every circle is
orthogonal to both translations. -/
private theorem integral_inner_eq_zero_of_modeCoeff (hw : IsVortexProfile w) {g : ℝ² → ℂ}
    (hg : Continuous g) (hn : normStarStar w g ≠ ⊤)
    (h0 : ∀ r, 0 < r → ∀ l, modeCoeff (psi w g) 1 l r = 0) (j : Fin 2) :
    ∫ x, ⟪g x, fderiv ℝ (vortex w) x (EuclideanSpace.single j 1)⟫_ℝ = 0 := by
  fin_cases j
  · change ∫ x, ⟪g x, fderiv ℝ (vortex w) x (EuclideanSpace.single 0 1)⟫_ℝ = 0
    rw [IsVortexProfile.integral_inner_fderiv_vortex_zero_eq hw hg hn]
    refine mul_eq_zero_of_right _ (setIntegral_eq_zero_of_forall_eq_zero fun r (hr : 0 < r) ↦ ?_)
    simp [h0 r hr]
  · change ∫ x, ⟪g x, fderiv ℝ (vortex w) x (EuclideanSpace.single 1 1)⟫_ℝ = 0
    rw [IsVortexProfile.integral_inner_fderiv_vortex_one_eq hw hg hn]
    refine mul_eq_zero_of_right _ (setIntegral_eq_zero_of_forall_eq_zero fun r (hr : 0 < r) ↦ ?_)
    simp [h0 r hr]

/-- **The mode-`0` piece is orthogonal to the translations** (blueprint F7). -/
theorem IsVortexProfile.integral_inner_modeZeroProjection (hw : IsVortexProfile w)
    {h : ℝ² → ℂ} (hh : LocallyHolder h) (hn : normStarStar w h ≠ ⊤) (j : Fin 2) :
    ∫ x, ⟪modeZeroProjection h x, fderiv ℝ (vortex w) x (EuclideanSpace.single j 1)⟫_ℝ = 0 := by
  obtain ⟨-, ⟨hc, hm⟩, -⟩ := piece_facts hw hh hn
  exact integral_inner_eq_zero_of_modeCoeff hw hc hm (fun r hr l ↦ modeCoeff_one_of_const
    (fun θ ↦ hw.psi_modeZeroProjection_polar hh.continuous hr θ) l) j

/-- **The mode-`2` pieces are orthogonal to the translations** (blueprint F7). -/
theorem IsVortexProfile.integral_inner_lowModeProjection_two_modes (hw : IsVortexProfile w)
    {h : ℝ² → ℂ} (hh : LocallyHolder h) (hn : normStarStar w h ≠ ⊤) (l : ModeType) (j : Fin 2) :
    ∫ x, ⟪lowModeProjection 2 l h x,
        fderiv ℝ (vortex w) x (EuclideanSpace.single j 1)⟫_ℝ = 0 := by
  obtain ⟨hg, -, -⟩ := piece_facts hw hh hn
  refine integral_inner_eq_zero_of_modeCoeff hw (hg 2 l).1 (hg 2 l).2 (fun r hr l' ↦ ?_) j
  rw [modeCoeff_lowModeProjection hw hh.continuous (by norm_num) l l' hr]
  simp

/-- **The high-mode datum is orthogonal to the translations** (blueprint F7). -/
theorem IsVortexProfile.integral_inner_highModeRemainder (hw : IsVortexProfile w)
    {h : ℝ² → ℂ} (hh : LocallyHolder h) (hn : normStarStar w h ≠ ⊤) (j : Fin 2) :
    ∫ x, ⟪highModeRemainder h x, fderiv ℝ (vortex w) x (EuclideanSpace.single j 1)⟫_ℝ = 0 := by
  obtain ⟨-, -, ⟨hc, hm⟩⟩ := piece_facts hw hh hn
  refine integral_inner_eq_zero_of_modeCoeff hw hc hm (fun r hr l ↦ ?_) j
  have hH := hw.hasModesAtLeast_highModeRemainder hh.continuous
  have hp : angularMode (psi w (highModeRemainder h)) ((1 : ℕ) : ℤ) r = 0 :=
    hH r hr _ (by norm_num)
  have hm' : angularMode (psi w (highModeRemainder h)) (-((1 : ℕ) : ℤ)) r = 0 :=
    hH r hr _ (by norm_num)
  obtain ⟨e1, e2⟩ := modeCoeff_eq_angularMode hr (continuousOn_psi_sphere hw hc hr) le_rfl
  cases l
  · rw [e1, hp, hm']
    ext i
    fin_cases i <;> simp
  · rw [e2, hp, hm']
    ext i
    fin_cases i <;> simp

end GLSolvability
