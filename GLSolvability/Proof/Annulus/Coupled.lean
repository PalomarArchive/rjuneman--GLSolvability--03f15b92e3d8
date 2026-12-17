/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GLSolvability.Proof.Annulus.Massless
public import GLSolvability.Proof.Annulus.Massive
public import GLSolvability.Proof.Annulus.Gradient
public import GLSolvability.Proof.Elliptic.AnnulusDirichlet
public import GLSolvability.Preliminaries.Analysis.InnerProductSpace.PlaneRotation
public import GLSolvability.Proof.Annulus.AngularDeriv

/-!
# The coupled annular estimate

Node R8 of `BLUEPRINT.md` (Proposition 5.5 of the paper). On the annulus `ρ ≤ |x| ≤ R`,
`ρ ≥ ρ₀`, a finite-mode solution `ψ = ψ₁ + iψ₂` without mode `0` of the coupled system (5.4)–(5.5),
written as `reducedOp (w'/w) w² ψ = h` (R1), that vanishes on `|x| = R` satisfies
`sup|ψ| ≤ C (sup_{|x|=ρ}|ψ| + sup r²|h₁| + sup|h₂|)`.

As in the paper, `ψ₁ = ψ̃₁ + ∂_θ v₁` and `ψ₂ = ψ̃₂ + ∂_θ v₂`, where `v₁`, `v₂` solve the decoupled
problems with sources `2ψ₂/r²` and `−2ψ₁/r²` and zero data (E8). The angular derivatives are
built from E8 as well (with the rotation derivative of the source) and identified with `∂_θ vᵢ`
mode by mode (E8's uniqueness), which keeps them continuous up to both circles; R2, R5, R6, R7
bound them, and R3, R4 bound `ψ̃₁`, `ψ̃₂`.

## Main results

* `GLSolvability.IsVortexProfile.annulus_coupled_estimate`
-/

@[expose] public section

open Set Real
open EuclideanSpace (polar)

namespace GLSolvability

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

variable {w : ℝ → ℝ}

/-- **Paper Proposition 5.5** (blueprint R8): there are `C ≥ 0` and `ρ₀ ≥ 2`, depending only on
`w`, such that for `ρ₀ ≤ ρ < R`, every `ψ` continuous on the closed annulus, `C²` inside, with
`reducedOp (w'/w) w² ψ = h` inside, `ψ = 0` on `|x| = R`, and `ψ`, `h` finite angular sums without
mode `0`, satisfies `|ψ| ≤ C (G + S + H)` on the closed annulus, where `|ψ| ≤ G` on `|x| = ρ`,
`r² |Re h| ≤ S` and `|Im h| ≤ H` inside. -/
theorem IsVortexProfile.annulus_coupled_estimate (hw : IsVortexProfile w) :
    ∃ C ρ₀ : ℝ, 0 ≤ C ∧ 2 ≤ ρ₀ ∧ ∀ (ρ R G S H : ℝ) (N : ℕ) (ψ h : ℝ² → ℂ), ρ₀ ≤ ρ → ρ < R →
      ContinuousOn ψ {x | ‖x‖ ∈ Icc ρ R} → (∀ x : ℝ², ‖x‖ ∈ Ioo ρ R → ContDiffAt ℝ 2 ψ x) →
      (∀ x : ℝ², ‖x‖ ∈ Ioo ρ R →
        reducedOp (fun r ↦ deriv w r / w r) (fun r ↦ w r ^ 2) ψ x = h x) →
      (∀ x : ℝ², ‖x‖ = R → ψ x = 0) →
      IsFiniteAngularSum ψ N (Icc ρ R) → (∀ r ∈ Icc ρ R, angularMode ψ 0 r = 0) →
      IsFiniteAngularSum h N (Icc ρ R) → (∀ r ∈ Icc ρ R, angularMode h 0 r = 0) →
      (∀ x : ℝ², ‖x‖ = ρ → ‖ψ x‖ ≤ G) →
      (∀ x : ℝ², ‖x‖ ∈ Ioo ρ R → ‖x‖ ^ 2 * |(h x).re| ≤ S) →
      (∀ x : ℝ², ‖x‖ ∈ Ioo ρ R → |(h x).im| ≤ H) →
      ∀ x : ℝ², ‖x‖ ∈ Icc ρ R → ‖ψ x‖ ≤ C * (G + S + H) := by
  obtain ⟨ρ₄, hρ₄, hR4⟩ := hw.exists_annulus_massive_estimate
  obtain ⟨ρ₅, hρ₅, hR5⟩ := hw.exists_annulus_massive_weighted_estimate
  obtain ⟨C₆, hC₆, hR6⟩ := hw.exists_norm_fderiv_le_massless
  obtain ⟨C₇, hC₇, hR7⟩ := hw.exists_norm_fderiv_le_massive
  obtain ⟨κ, hκdef⟩ : ∃ κ : ℝ, κ = π ^ 2 / 3 := ⟨_, rfl⟩
  have hκ1 : 1 ≤ κ := by
    rw [hκdef, le_div_iff₀ (by norm_num : (0 : ℝ) < 3)]
    nlinarith [Real.pi_gt_three]
  have hκ : 0 ≤ κ := zero_le_one.trans hκ1
  obtain ⟨K₆, hK₆def⟩ : ∃ K₆ : ℝ, K₆ = C₆ * (2 * κ) := ⟨_, rfl⟩
  have hK₆ : 0 ≤ K₆ := by rw [hK₆def]; positivity
  refine ⟨4 * (1 + K₆ + κ) + 1, max (max ρ₄ ρ₅) (4 * K₆ * C₇ + 2 * C₇ + 2), by positivity,
    (le_max_left _ _).trans' (hρ₄.trans (le_max_left _ _)), ?_⟩
  intro ρ R G S H N ψ h hρ₀ hρR hψc hψ₂ heq hψR hψfs hψ0 hhfs hh0 hG hS hH
  have hρ4 : ρ₄ ≤ ρ := (le_max_left _ _).trans ((le_max_left _ _).trans hρ₀)
  have hρ5 : ρ₅ ≤ ρ := (le_max_right _ _).trans ((le_max_left _ _).trans hρ₀)
  have hρbig : 4 * K₆ * C₇ + 2 * C₇ + 2 ≤ ρ := (le_max_right _ _).trans hρ₀
  have hρ2 : 2 ≤ ρ := hρ₄.trans hρ4
  have hρ : 0 < ρ := by linarith
  have hIcc0 : ∀ r ∈ Icc ρ R, 0 ≤ r := fun r hr ↦ hρ.le.trans hr.1
  have hIccne : ∀ r ∈ Icc ρ R, r ≠ 0 := fun r hr ↦ (hρ.trans_le hr.1).ne'
  have hIoo : ∀ x : ℝ², ‖x‖ ∈ Ioo ρ R → ‖x‖ ∈ Icc ρ R := fun x hx ↦ Ioo_subset_Icc_self hx
  have hpos : ∀ x : ℝ², ‖x‖ ∈ Icc ρ R → 0 < ‖x‖ := fun x hx ↦ hρ.trans_le hx.1
  -- The closed annulus is compact and nonempty.
  set K : Set ℝ² := {x | ‖x‖ ∈ Icc ρ R} with hK
  have hKc : IsCompact K :=
    Metric.isCompact_of_isClosed_isBounded (isClosed_Icc.preimage continuous_norm)
      ((Metric.isBounded_closedBall (x := (0 : ℝ²)) (r := R)).subset fun x hx ↦
        mem_closedBall_zero_iff.mpr hx.2)
  have hρK : ‖polar ρ 0‖ = ρ := EuclideanSpace.norm_polar_of_pos hρ 0
  have hKne : K.Nonempty := ⟨polar ρ 0, by rw [hK, mem_ofPred_eq, hρK]; exact ⟨le_rfl, hρR.le⟩⟩
  have hmid : ‖polar ((ρ + R) / 2) 0‖ ∈ Ioo ρ R := by
    rw [EuclideanSpace.norm_polar_of_pos (by linarith) 0]
    constructor <;> linarith
  -- `G, S, H ≥ 0`.
  have hG0 : 0 ≤ G := (norm_nonneg _).trans (hG _ hρK)
  have hS0 : 0 ≤ S := (mul_nonneg (sq_nonneg _) (abs_nonneg _)).trans (hS _ hmid)
  have hH0 : 0 ≤ H := (abs_nonneg _).trans (hH _ hmid)
  -- The real and imaginary parts and their maxima.
  set ψ₁ : ℝ² → ℝ := fun y ↦ (ψ y).re with hψ₁
  set ψ₂ : ℝ² → ℝ := fun y ↦ (ψ y).im with hψ₂def
  have hψ₁c : ContinuousOn ψ₁ K := Complex.continuous_re.comp_continuousOn hψc
  have hψ₂c : ContinuousOn ψ₂ K := Complex.continuous_im.comp_continuousOn hψc
  have hψ₁₂ : ∀ x : ℝ², ‖x‖ ∈ Ioo ρ R → ContDiffAt ℝ 2 ψ₁ x := fun x hx ↦
    Complex.reCLM.contDiff.contDiffAt.comp x (hψ₂ x hx)
  have hψ₂₂ : ∀ x : ℝ², ‖x‖ ∈ Ioo ρ R → ContDiffAt ℝ 2 ψ₂ x := fun x hx ↦
    Complex.imCLM.contDiff.contDiffAt.comp x (hψ₂ x hx)
  obtain ⟨x₁, hx₁K, hx₁⟩ := hKc.exists_isMaxOn hKne (continuous_abs.comp_continuousOn hψ₁c)
  obtain ⟨x₂, hx₂K, hx₂⟩ := hKc.exists_isMaxOn hKne (continuous_abs.comp_continuousOn hψ₂c)
  set M₁ := |ψ₁ x₁| with hM₁def
  set M₂ := |ψ₂ x₂| with hM₂def
  have hM₁ : ∀ x : ℝ², ‖x‖ ∈ Icc ρ R → |ψ₁ x| ≤ M₁ := fun x hx ↦ hx₁ (show x ∈ K from hx)
  have hM₂ : ∀ x : ℝ², ‖x‖ ∈ Icc ρ R → |ψ₂ x| ≤ M₂ := fun x hx ↦ hx₂ (show x ∈ K from hx)
  have hM₁0 : 0 ≤ M₁ := abs_nonneg _
  have hM₂0 : 0 ≤ M₂ := abs_nonneg _
  -- Finite sums.
  have hψ₁fs : IsFiniteAngularSum (fun x ↦ (ψ₁ x : ℂ)) N (Icc ρ R) := IsFiniteAngularSum.re hψfs
  have hψ₂fs : IsFiniteAngularSum (fun x ↦ (ψ₂ x : ℂ)) N (Icc ρ R) := IsFiniteAngularSum.im hψfs
  have hrad : ∀ a : ℝ, ContinuousOn (fun r : ℝ ↦ a * (r ^ 2)⁻¹) (Icc ρ R) := fun a ↦
    continuousOn_const.mul ((continuousOn_pow 2).inv₀ fun r hr ↦ pow_ne_zero 2 (hIccne r hr))
  have hradfs : ∀ (a : ℝ) (q : ℝ² → ℝ), IsFiniteAngularSum (fun x ↦ (q x : ℂ)) N (Icc ρ R) →
      IsFiniteAngularSum (fun x ↦ ((a * (‖x‖ ^ 2)⁻¹ * q x : ℝ) : ℂ)) N (Icc ρ R) := by
    intro a q hq
    have h1 := IsFiniteAngularSum.radial_mul hq (hrad a) hIcc0
    have he : (fun x : ℝ² ↦ (((fun r : ℝ ↦ a * (r ^ 2)⁻¹) ‖x‖ : ℝ) : ℂ) * (q x : ℂ)) =
        fun x ↦ ((a * (‖x‖ ^ 2)⁻¹ * q x : ℝ) : ℂ) := funext fun x ↦ by push_cast; ring
    rwa [he] at h1
  /- ### Step 2–3: `v₁`, `u₁ = ∂_θ v₁` and their bounds. -/
  set f₁ : ℝ² → ℝ := fun y ↦ 2 * (‖y‖ ^ 2)⁻¹ * ψ₂ y with hf₁def
  have hf₁fs : IsFiniteAngularSum (fun x ↦ (f₁ x : ℂ)) N (Icc ρ R) := hradfs 2 ψ₂ hψ₂fs
  have hf₁0 : ∀ r ∈ Icc ρ R, angularMode (fun x ↦ (f₁ x : ℂ)) 0 r = 0 := by
    intro r hr
    have he : (fun x : ℝ² ↦ (f₁ x : ℂ)) =
        fun x ↦ (((fun r : ℝ ↦ 2 * (r ^ 2)⁻¹) ‖x‖ : ℝ) : ℂ) * ((ψ x).im : ℂ) :=
      funext fun x ↦ by simp only [hf₁def, hψ₂def]; push_cast; ring
    rw [he]
    refine (angularMode_radial_mul (fun r ↦ 2 * (r ^ 2)⁻¹) (fun x ↦ ((ψ x).im : ℂ))
      (hIcc0 r hr) 0).trans ?_
    rw [angularMode_im_zero hψfs hr (hψ0 r hr), mul_zero]
  obtain ⟨v₁, u₁, hv₁, hv₁₂, hv₁eq, hv₁0, hu₁, hu₁₂, hu₁eq, hu₁0, hu₁v₁⟩ :=
    IsVortexProfile.exists_annulus_dirichlet_rotDeriv hw le_rfl hρ hρR hf₁fs
  have hf₁S : ∀ x : ℝ², ‖x‖ ∈ Ioo ρ R → ‖x‖ ^ 2 * |f₁ x| ≤ 2 * M₂ := by
    intro x hx
    have hx0 : ‖x‖ ^ 2 ≠ 0 := pow_ne_zero 2 (hpos x (hIoo x hx)).ne'
    have he : ‖x‖ ^ 2 * |f₁ x| = 2 * |ψ₂ x| := by
      rw [hf₁def, abs_mul, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < (‖x‖ ^ 2)⁻¹),
        abs_two, ← mul_assoc, ← mul_assoc, mul_comm (‖x‖ ^ 2) 2, mul_assoc 2,
        mul_inv_cancel₀ hx0, mul_one]
    rw [he]
    linarith [hM₂ x (hIoo x hx)]
  have hv₁M := hw.abs_le_of_annularScalarOp_massless hρ hρR hv₁ hv₁₂ hv₁eq hv₁0 hf₁fs hf₁0 hf₁S
  have hf₁M : ∀ x : ℝ², ‖x‖ ∈ Ioo ρ R → |f₁ x| ≤ π ^ 2 / 3 * (2 * M₂) / ‖x‖ ^ 2 := by
    intro x hx
    have hx2 : 0 < ‖x‖ ^ 2 := by positivity [hpos x (hIoo x hx)]
    rw [le_div_iff₀ hx2, mul_comm]
    have h1 := hf₁S x hx
    rw [← hκdef]
    nlinarith
  have hgrad₁ := hR6 ρ R (π ^ 2 / 3 * (2 * M₂)) v₁ f₁ (by linarith) hρR hv₁ hv₁₂ hv₁eq hv₁0 hv₁M
    hf₁M
  have hu₁M : ∀ x : ℝ², ‖x‖ ∈ Icc ρ R → |u₁ x| ≤ K₆ * M₂ := by
    intro x hx
    have hKM : 0 ≤ K₆ * M₂ := mul_nonneg hK₆ hM₂0
    rcases eq_or_lt_of_le hx.1 with h1 | h1
    · rw [hu₁0 x (Or.inl h1.symm), abs_zero]
      exact hKM
    rcases eq_or_lt_of_le hx.2 with h2 | h2
    · rw [hu₁0 x (Or.inr h2), abs_zero]
      exact hKM
    have hxi : ‖x‖ ∈ Ioo ρ R := ⟨h1, h2⟩
    have hd := (hv₁₂ x hxi).differentiableAt (by norm_num)
    rw [hu₁v₁ x hx, ← Real.norm_eq_abs]
    refine (norm_rotDeriv_le hd).trans ?_
    have hg := hgrad₁ x hxi
    have hxp := hpos x hx
    calc ‖x‖ * ‖fderiv ℝ v₁ x‖ ≤ ‖x‖ * (C₆ * (π ^ 2 / 3 * (2 * M₂)) / ‖x‖) :=
          mul_le_mul_of_nonneg_left hg (norm_nonneg _)
      _ = K₆ * M₂ := by rw [hK₆def, hκdef]; field_simp
  /- ### Step 4: `ψ̃₁ = ψ₁ − u₁`. -/
  have hψ₁eq : ∀ x : ℝ², ‖x‖ ∈ Ioo ρ R → annularScalarOp w 0 (ψ₁ - u₁) x = (h x).re := by
    intro x hx
    have hd := (hψ₂ x hx).differentiableAt (by norm_num)
    rw [annularScalarOp_sub w 0 (hψ₁₂ x hx) (hu₁₂ x hx), hu₁eq x hx]
    have h1 := reducedOp_re_eq_annularScalarOp (w := w) (hψ₂ x hx)
    rw [heq x hx] at h1
    have h2 : rotDeriv f₁ x = 2 * (‖x‖ ^ 2)⁻¹ * (angularDeriv ψ x).im := by
      have h3 := rotDeriv_radial_mul (fun r ↦ 2 * (r ^ 2)⁻¹) ψ₂ x
      rwa [rotDeriv_im hd] at h3
    rw [h2, h1]
  have hψt₁ := hw.annulus_massless_estimate hρ hρR (v := ψ₁ - u₁) (h := fun x ↦ (h x).re)
    (hψ₁c.sub hu₁) (fun x hx ↦ (hψ₁₂ x hx).sub (hu₁₂ x hx)) hψ₁eq
    (fun x hx ↦ by simp [hψ₁, hψR x hx, hu₁0 x (Or.inr hx)])
    (IsFiniteAngularSum.re hhfs) (fun r hr ↦ angularMode_re_zero hhfs hr (hh0 r hr))
    (G := G) (S := S)
    (fun x hx ↦ by
      rw [Pi.sub_apply, hu₁0 x (Or.inl hx), sub_zero]
      exact (Complex.abs_re_le_norm _).trans (hG x hx))
    hS
  have hM₁le : M₁ ≤ G + π ^ 2 / 3 * S + K₆ * M₂ := by
    have h1 := hψt₁ x₁ hx₁K
    have h2 := hu₁M x₁ hx₁K
    rw [Pi.sub_apply] at h1
    have h3 : |ψ₁ x₁| ≤ |ψ₁ x₁ - u₁ x₁| + |u₁ x₁| := by
      have := abs_add_le (ψ₁ x₁ - u₁ x₁) (u₁ x₁)
      rwa [sub_add_cancel] at this
    linarith
  /- ### Step 5: `v₂`, `u₂ = ∂_θ v₂` and `ψ̃₂ = ψ₂ − u₂`. -/
  set f₂ : ℝ² → ℝ := fun y ↦ -2 * (‖y‖ ^ 2)⁻¹ * ψ₁ y with hf₂def
  have hf₂fs : IsFiniteAngularSum (fun x ↦ (f₂ x : ℂ)) N (Icc ρ R) := hradfs (-2) ψ₁ hψ₁fs
  obtain ⟨v₂, u₂, hv₂, hv₂₂, hv₂eq, hv₂0, hu₂, hu₂₂, hu₂eq, hu₂0, hu₂v₂⟩ :=
    IsVortexProfile.exists_annulus_dirichlet_rotDeriv hw zero_le_two hρ hρR hf₂fs
  have hf₂S : ∀ x : ℝ², ‖x‖ ∈ Ioo ρ R → ‖x‖ ^ 2 * |f₂ x| ≤ 2 * M₁ := by
    intro x hx
    have hx0 : ‖x‖ ^ 2 ≠ 0 := pow_ne_zero 2 (hpos x (hIoo x hx)).ne'
    have he : ‖x‖ ^ 2 * |f₂ x| = 2 * |ψ₁ x| := by
      rw [hf₂def, abs_mul, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < (‖x‖ ^ 2)⁻¹),
        abs_neg, abs_two, ← mul_assoc, ← mul_assoc, mul_comm (‖x‖ ^ 2) 2, mul_assoc 2,
        mul_inv_cancel₀ hx0, mul_one]
    rw [he]
    linarith [hM₁ x (hIoo x hx)]
  have hv₂M := hR5 ρ R (2 * M₁) v₂ f₂ hρ5 hρR hv₂ hv₂₂ hv₂eq hv₂0 hf₂S
  have hgrad₂ := hR7 ρ R (2 * M₁) v₂ f₂ hρ2 hρR hv₂ hv₂₂ hv₂eq hv₂0 hv₂M hf₂S
  have hu₂M : ∀ x : ℝ², ‖x‖ ∈ Icc ρ R → |u₂ x| ≤ 2 * C₇ / ρ * M₁ := by
    intro x hx
    have hKM : 0 ≤ 2 * C₇ / ρ * M₁ := by positivity
    rcases eq_or_lt_of_le hx.1 with h1 | h1
    · rw [hu₂0 x (Or.inl h1.symm), abs_zero]
      exact hKM
    rcases eq_or_lt_of_le hx.2 with h2 | h2
    · rw [hu₂0 x (Or.inr h2), abs_zero]
      exact hKM
    have hxi : ‖x‖ ∈ Ioo ρ R := ⟨h1, h2⟩
    have hd := (hv₂₂ x hxi).differentiableAt (by norm_num)
    rw [hu₂v₂ x hx, ← Real.norm_eq_abs]
    refine (norm_rotDeriv_le hd).trans ?_
    have hg := hgrad₂ x hxi
    have hxp := hpos x hx
    calc ‖x‖ * ‖fderiv ℝ v₂ x‖ ≤ ‖x‖ * (C₇ * (2 * M₁) / ‖x‖ ^ 2) :=
          mul_le_mul_of_nonneg_left hg (norm_nonneg _)
      _ = 2 * C₇ / ‖x‖ * M₁ := by field_simp
      _ ≤ 2 * C₇ / ρ * M₁ := by gcongr
  have hψ₂eq : ∀ x : ℝ², ‖x‖ ∈ Ioo ρ R → annularScalarOp w 2 (ψ₂ - u₂) x = (h x).im := by
    intro x hx
    have hd := (hψ₂ x hx).differentiableAt (by norm_num)
    rw [annularScalarOp_sub w 2 (hψ₂₂ x hx) (hu₂₂ x hx), hu₂eq x hx]
    have h1 := reducedOp_im_eq_annularScalarOp (w := w) (hψ₂ x hx)
    rw [heq x hx] at h1
    have h2 : rotDeriv f₂ x = -2 * (‖x‖ ^ 2)⁻¹ * (angularDeriv ψ x).re := by
      have h3 := rotDeriv_radial_mul (fun r ↦ -2 * (r ^ 2)⁻¹) ψ₁ x
      rwa [rotDeriv_re hd] at h3
    rw [h2, h1]
    ring
  have hψt₂ := hR4 ρ R G H (ψ₂ - u₂) (fun x ↦ (h x).im) hρ4 hρR (hψ₂c.sub hu₂)
    (fun x hx ↦ (hψ₂₂ x hx).sub (hu₂₂ x hx)) hψ₂eq
    (fun x hx ↦ by simp [hψ₂def, hψR x hx, hu₂0 x (Or.inr hx)])
    (fun x hx ↦ by
      rw [Pi.sub_apply, hu₂0 x (Or.inl hx), sub_zero]
      exact (Complex.abs_im_le_norm _).trans (hG x hx))
    hH
  have hM₂le : M₂ ≤ G + H + 2 * C₇ / ρ * M₁ := by
    have h1 := hψt₂ x₂ hx₂K
    have h2 := hu₂M x₂ hx₂K
    rw [Pi.sub_apply] at h1
    have h3 : |ψ₂ x₂| ≤ |ψ₂ x₂ - u₂ x₂| + |u₂ x₂| := by
      have := abs_add_le (ψ₂ x₂ - u₂ x₂) (u₂ x₂)
      rwa [sub_add_cancel] at this
    linarith
  /- ### Step 6: closing. -/
  have hc₁ : K₆ * (2 * C₇ / ρ) ≤ 1 / 2 := by
    rw [mul_div_assoc', div_le_iff₀ hρ]
    linarith [mul_nonneg hK₆ hC₇]
  have hc₂ : 2 * C₇ / ρ ≤ 1 := by
    rw [div_le_iff₀ hρ]
    linarith [mul_nonneg hK₆ hC₇]
  have h3 : K₆ * M₂ ≤ K₆ * (G + H) + K₆ * (2 * C₇ / ρ) * M₁ := by
    have := mul_le_mul_of_nonneg_left hM₂le hK₆
    linarith
  have h4 : K₆ * (2 * C₇ / ρ) * M₁ ≤ 1 / 2 * M₁ := mul_le_mul_of_nonneg_right hc₁ hM₁0
  have h5 : 2 * C₇ / ρ * M₁ ≤ M₁ := by
    have := mul_le_mul_of_nonneg_right hc₂ hM₁0
    linarith
  have hM₁fin : M₁ ≤ 2 * (G + π ^ 2 / 3 * S + K₆ * (G + H)) := by linarith
  intro x hx
  have h6 := Complex.norm_le_abs_re_add_abs_im (ψ x)
  have h7 := hM₁ x hx
  have h8 := hM₂ x hx
  rw [← hκdef] at hM₁fin
  nlinarith [mul_nonneg hK₆ hG0, mul_nonneg hK₆ hS0, mul_nonneg hK₆ hH0, mul_nonneg hκ hG0,
    mul_nonneg hκ hS0, mul_nonneg hκ hH0]

end GLSolvability
