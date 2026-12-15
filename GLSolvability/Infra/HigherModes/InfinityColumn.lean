/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
import GLSolvability.Infra.HigherModes.InfinityWeights
import GLSolvability.Infra.ModeOne.InfinityColumn

/-!
# One column of the mode-`k` basis at infinity

Node H2 of `BLUEPRINT.md` (Lemma 4.6 of the paper). With `ψ₁ = w φ₁` and `y₂ = w √r φ₂`,
system (4.9) with forcing `f` becomes
`E_k ψ₁ = −δ ψ₁ + 2k r^{−5/2} y₂ + w f₁` and
`y₂'' − 2 y₂ = ((k² − 9/4) r⁻² − 3δ) y₂ + 2k r^{−3/2} ψ₁ + w √r f₂`,
with `E_k = ∂² + r⁻¹∂ − k² r⁻²` and `δ = 1 − w² − r⁻² = O(r⁻⁴)`. This is T3's
`exists_column` with `k` in place of `1`, with the shared fixed point `exists_fixed_pair` of
`Infra/ModeSystem/GreenLayers.lean`.

## Main results

* `isModeSolution_ansatzK`
* `exists_columnK`
-/

open Set Filter Topology Real MeasureTheory

namespace GLSolvability.HigherModeInfinity

open GLSolvability.ModeOneInfinity GLSolvability.GreenLayers

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

variable {w : ℝ → ℝ}

private theorem rpow_neg_five_halves {r : ℝ} (hr : 0 < r) : r ^ (-(5 / 2 :
    ℝ)) = 1 / (r ^ 2 * √r) := by
  rw [Real.rpow_neg hr.le, show (5 / 2 : ℝ) = 2 + 1 / 2 by norm_num, Real.rpow_add hr,
    Real.rpow_two, ← Real.sqrt_eq_rpow, one_div]

private theorem rpow_neg_three_halves {r : ℝ} (hr : 0 < r) : r ^ (-(3 / 2 : ℝ)) = 1 / (r * √r) := by
  rw [Real.rpow_neg hr.le, show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add hr,
    Real.rpow_one, ← Real.sqrt_eq_rpow, one_div]

private theorem hasDerivAt_m (hw : IsVortexProfile w) {r : ℝ} (hr : 0 < r) :
    HasDerivAt (fun s ↦ w s * √s) (deriv w r * √r + w r / (2 * √r)) r := by
  refine ((hw.hasDerivAt hr).mul (Real.hasDerivAt_sqrt hr.ne')).congr_deriv ?_
  ring

/-- `m'' = (3/(4r²) − (1 − w²)) m` for `m = w √r`. -/
private theorem hasDerivAt_m' (hw : IsVortexProfile w) {r : ℝ} (hr : 0 < r) :
    HasDerivAt (fun s ↦ deriv w s * √s + w s / (2 * √s))
      ((3 / (4 * r ^ 2) - (1 - w r ^ 2)) * (w r * √r)) r := by
  have ht : 0 < √r := Real.sqrt_pos.2 hr
  have h := ((hw.hasDerivAt_deriv hr).mul (Real.hasDerivAt_sqrt hr.ne')).add
    ((hw.hasDerivAt hr).div ((Real.hasDerivAt_sqrt hr.ne').const_mul 2) (by positivity))
  refine h.congr_deriv ?_
  rw [hw.deriv_deriv_eq hr]
  have hsq : √r ^ 2 = r := Real.sq_sqrt hr.le
  generalize √r = t at ht hsq ⊢
  subst hsq
  field_simp
  ring

/-- **The substitution `φ₁ = ψ₁/w`, `φ₂ = y₂/(w√r)`**: a solution `(ψ₁, y₂)` of the transformed
system with forcing `(F₁, F₂)` gives a solution of (3.9) with forcing `(F₁/w, F₂/(w√r))`. -/
private theorem isModeSolution_of_transformed (hw : IsVortexProfile w) {k : ℕ} {R : ℝ} (hR : 0 < R)
    {ρ₁ ρ₁' ρ₂ ρ₂' F₁ F₂ : ℝ → ℝ}
    (h₁ : ∀ r, R < r → HasDerivAt ρ₁ (ρ₁' r) r ∧ HasDerivAt ρ₁'
        ((-delta w r * ρ₁ r + 2 * k * r ^ (-(5 / 2 : ℝ)) * ρ₂ r + F₁ r) - ρ₁' r / r +
          (k : ℝ) ^ 2 * ρ₁ r / r ^ 2) r)
    (h₂ : ∀ r, R < r → HasDerivAt ρ₂ (ρ₂' r) r ∧ HasDerivAt ρ₂'
        (2 * ρ₂ r + ((((k : ℝ) ^ 2 - 9 / 4) / r ^ 2 - 3 * delta w r) * ρ₂ r +
          2 * k * r ^ (-(3 / 2 : ℝ)) * ρ₁ r + F₂ r)) r) :
    IsModeSolution w k 1 (Ioi R) (fun r ↦ !₂[F₁ r / w r, F₂ r / (w r * √r)])
      (fun r ↦ !₂[ρ₁ r / w r, ρ₂ r / (w r * √r)])
      (fun r ↦ !₂[ρ₁' r / w r - ρ₁ r * deriv w r / w r ^ 2,
        ρ₂' r / (w r * √r) - ρ₂ r * (deriv w r * √r + w r / (2 * √r)) / (w r * √r) ^ 2]) := by
  intro r hr
  have hr0 : 0 < r := hR.trans hr
  obtain ⟨a1, a2⟩ := h₁ r hr
  obtain ⟨b1, b2⟩ := h₂ r hr
  have hw0 : 0 < w r := hw.pos hr0
  have hW := hw.hasDerivAt hr0
  have hW' := hw.hasDerivAt_deriv hr0
  have hm := hasDerivAt_m hw hr0
  have hm' := hasDerivAt_m' hw hr0
  have ht : 0 < √r := Real.sqrt_pos.2 hr0
  have hmpos : 0 < w r * √r := mul_pos hw0 ht
  refine ⟨hasDerivAt_euclidean_pair ((a1.div hW hw0.ne').congr_deriv ?_)
    ((b1.div hm hmpos.ne').congr_deriv ?_), ?_⟩
  · field_simp
  · field_simp
  have d1 := (a2.div hW hw0.ne').sub ((a1.mul hW').div (hW.pow 2) (pow_ne_zero 2 hw0.ne'))
  have d2 := (b2.div hm hmpos.ne').sub ((b1.mul hm').div (hm.pow 2) (pow_ne_zero 2 hmpos.ne'))
  refine (hasDerivAt_euclidean_pair d1 d2).congr_deriv ?_
  rw [hw.deriv_deriv_eq hr0, rpow_neg_five_halves hr0, rpow_neg_three_halves hr0]
  ext i
  fin_cases i
  · simp only [modeCoupling_apply, delta, Fin.zero_eta, Fin.isValue, PiLp.sub_apply,
      PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    simp
    have hsq : √r ^ 2 = r := Real.sq_sqrt hr0.le
    generalize √r = t at ht hsq hmpos ⊢
    subst hsq
    field_simp
    ring
  · simp only [modeCoupling_apply, delta, Fin.mk_one, Fin.isValue, PiLp.sub_apply,
      PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    simp
    have hsq : √r ^ 2 = r := Real.sq_sqrt hr0.le
    generalize √r = t at ht hsq hmpos ⊢
    subst hsq
    field_simp
    ring

/-! ### One column -/

private theorem isModeSolution_congr_forcing {k : ℕ} {σ : ℝ} {I : Set ℝ} {f g u u' : ℝ → ℝ²}
    (hu : IsModeSolution w k σ I f u u') (hfg : EqOn f g I) : IsModeSolution w k σ I g u u' := by
  intro r hr
  obtain ⟨h1, h2⟩ := hu r hr
  exact ⟨h1, by rwa [hfg hr] at h2⟩

private theorem continuousOn_delta (hw : IsVortexProfile w) : ContinuousOn (delta w) (Ioi 0) := by
  intro r hr
  have hr0 : 0 < (r : ℝ) := hr
  refine ContinuousAt.continuousWithinAt ?_
  unfold delta
  exact (continuousAt_const.sub ((hw.hasDerivAt hr0).continuousAt.pow 2)).sub
    (continuousAt_const.div (continuousAt_id.pow 2) (by positivity))

/-- An Euler Green operator of mode `k` is a weighted Green operator on `(R, ∞)`. -/
private theorem EulerKGreen.isWeightedGreen {k : ℕ} {R : ℝ} {T T' : (ℝ → ℝ) → ℝ → ℝ}
    {ν ω ω' : ℝ → ℝ} (hT : EulerKGreen k R T T' ν ω ω') : IsWeightedGreen (Ioi R) T ν ω := by
  intro h M hM hh hb
  obtain ⟨h1, h2⟩ := hT h M hM hh hb
  exact ⟨fun r hr ↦ (h1 r hr).1.continuousAt.continuousWithinAt, fun r hr ↦ (h1 r hr).2.2.1, h2⟩

/-- **One column at infinity, mode `k`.** An approximate solution `a` of (4.9) on `(R, ∞)`, with
residual `e` small in the weights `ν₁`, `ν₂` (after the substitution), is corrected to an exact
homogeneous solution, with the correction bounded by the weights `ω₁`, `ω₂` of the Green
operators. -/
theorem exists_columnK (hw : IsVortexProfile w) {k : ℕ} {R : ℝ} (hR : 1 ≤ R)
    {T₁ T₁' T₂ T₂' : (ℝ → ℝ) → ℝ → ℝ} {ν₁ ν₂ ω₁ ω₁' ω₂ ω₂' : ℝ → ℝ}
    (hT₁ : EulerKGreen k R T₁ T₁' ν₁ ω₁ ω₁') (hT₂ : ExpGreen R T₂ T₂' ν₂ ω₂ ω₂')
    (hω₁ : ∀ r, R < r → 0 < ω₁ r) (hω₂ : ∀ r, R < r → 0 < ω₂ r)
    (hω₁c : ContinuousOn ω₁ (Ioi R)) (hω₂c : ContinuousOn ω₂ (Ioi R))
    {ε : ℝ} (hε0 : 0 ≤ ε) (hε : ε ≤ 1 / 2)
    (hQ₁ : ∀ s, R < s →
      |delta w s| * ω₁ s + 2 * k * s ^ (-(5 / 2 : ℝ)) * ω₂ s ≤ ε * ν₁ s)
    (hQ₂ : ∀ s, R < s →
      2 * k * s ^ (-(3 / 2 : ℝ)) * ω₁ s + |((k : ℝ) ^ 2 - 9 / 4) / s ^ 2 - 3 * delta w s| * ω₂ s ≤
        ε * ν₂ s)
    {a a' e : ℝ → ℝ²} (ha : IsModeSolution w k 1 (Ioi R) e a a')
    (he : ContinuousOn e (Ioi R)) {G : ℝ} (hG : 0 ≤ G)
    (he₁ : ∀ s, R < s → |w s * e s 0| ≤ G * ν₁ s)
    (he₂ : ∀ s, R < s → |w s * √s * e s 1| ≤ G * ν₂ s) :
    ∃ u u' : ℝ → ℝ², IsModeSolution w k 1 (Ioi R) 0 u u' ∧ ∀ r, R < r →
      |u r 0 - a r 0| ≤ 2 * G * ω₁ r / w r ∧
      |u' r 0 - a' r 0| ≤ 2 * G * (ω₁' r + ω₁ r / r) / w r ∧
      |u r 1 - a r 1| ≤ 2 * G * ω₂ r / (w r * √r) ∧
      |u' r 1 - a' r 1| ≤ 2 * G * (ω₂' r + 2 * ω₂ r / r) / (w r * √r) := by
  have hR0 : 0 < R := by linarith
  have hsub : Ioi R ⊆ Ioi 0 := Ioi_subset_Ioi hR0.le
  have hwc : ContinuousOn w (Ioi R) := fun r hr ↦
    (hw.hasDerivAt (hR0.trans hr)).continuousAt.continuousWithinAt
  have hsc : ContinuousOn (fun s : ℝ ↦ √s) (Ioi R) := Real.continuous_sqrt.continuousOn
  have hdc := (continuousOn_delta hw).mono hsub
  set a₁₁ : ℝ → ℝ := fun s ↦ -delta w s with ha₁₁
  set a₁₂ : ℝ → ℝ := fun s ↦ 2 * k * s ^ (-(5 / 2 : ℝ)) with ha₁₂
  set a₂₁ : ℝ → ℝ := fun s ↦ 2 * k * s ^ (-(3 / 2 : ℝ)) with ha₂₁
  set a₂₂ : ℝ → ℝ := fun s ↦ ((k : ℝ) ^ 2 - 9 / 4) / s ^ 2 - 3 * delta w s with ha₂₂
  set F₁ : ℝ → ℝ := fun s ↦ -(w s * e s 0) with hF₁
  set F₂ : ℝ → ℝ := fun s ↦ -(w s * √s * e s 1) with hF₂
  have he0 : ContinuousOn (fun s ↦ e s 0) (Ioi R) :=
    (EuclideanSpace.proj (0 : Fin 2) : ℝ² →L[ℝ] ℝ).continuous.comp_continuousOn he
  have he1 : ContinuousOn (fun s ↦ e s 1) (Ioi R) :=
    (EuclideanSpace.proj (1 : Fin 2) : ℝ² →L[ℝ] ℝ).continuous.comp_continuousOn he
  have c11 : ContinuousOn a₁₁ (Ioi R) := hdc.neg
  have c12 : ContinuousOn a₁₂ (Ioi R) :=
    continuousOn_const.mul ((continuousOn_rpow_const' _).mono hsub)
  have c21 : ContinuousOn a₂₁ (Ioi R) :=
    continuousOn_const.mul ((continuousOn_rpow_const' _).mono hsub)
  have c22 : ContinuousOn a₂₂ (Ioi R) := by
    refine ContinuousOn.sub ?_ (continuousOn_const.mul hdc)
    exact continuousOn_const.div (continuousOn_id.pow 2)
      fun s hs ↦ by have : 0 < s := hR0.trans hs; positivity
  have cF₁ : ContinuousOn F₁ (Ioi R) := (hwc.mul he0).neg
  have cF₂ : ContinuousOn F₂ (Ioi R) := ((hwc.mul hsc).mul he1).neg
  have hQ₁' : ∀ s, R < s → |a₁₁ s| * ω₁ s + |a₁₂ s| * ω₂ s ≤ ε * ν₁ s := by
    intro s hs
    have : 0 < s := hR0.trans hs
    simp only [ha₁₁, ha₁₂, abs_neg, abs_mul, abs_two, abs_of_pos (Real.rpow_pos_of_pos this _),
      Nat.abs_cast]
    exact hQ₁ s hs
  have hQ₂' : ∀ s, R < s → |a₂₁ s| * ω₁ s + |a₂₂ s| * ω₂ s ≤ ε * ν₂ s := by
    intro s hs
    have : 0 < s := hR0.trans hs
    simp only [ha₂₁, ha₂₂, abs_mul, abs_two, abs_of_pos (Real.rpow_pos_of_pos this _),
      Nat.abs_cast]
    exact hQ₂ s hs
  have hF₁b : ∀ s, R < s → |F₁ s| ≤ G * ν₁ s := fun s hs ↦ by
    simp only [hF₁, abs_neg]; exact he₁ s hs
  have hF₂b : ∀ s, R < s → |F₂ s| ≤ G * ν₂ s := fun s hs ↦ by
    simp only [hF₂, abs_neg]; exact he₂ s hs
  obtain ⟨ρ₁, ρ₂, cρ₁, cρ₂, hρb, hfix⟩ := exists_fixed_pair (I := Ioi R) hω₁ hω₂ hω₁c
    hω₂c hT₁.isWeightedGreen hT₂.isWeightedGreen c11 c12 c21 c22 cF₁ cF₂ hε0 hε hG hQ₁' hQ₂'
    hF₁b hF₂b
  set h₁ : ℝ → ℝ := fun s ↦ a₁₁ s * ρ₁ s + a₁₂ s * ρ₂ s + F₁ s with hh₁
  set h₂ : ℝ → ℝ := fun s ↦ a₂₁ s * ρ₁ s + a₂₂ s * ρ₂ s + F₂ s with hh₂
  -- the bounds on the right-hand sides
  have h2G : 0 ≤ 2 * G := by positivity
  have hb₁ : ∀ s, R < s → |h₁ s| ≤ 2 * G * ν₁ s := by
    intro s hs
    obtain ⟨b1, b2⟩ := hρb s hs
    have hGν : 0 ≤ G * ν₁ s := (abs_nonneg _).trans (hF₁b s hs)
    calc |h₁ s| ≤ |a₁₁ s| * |ρ₁ s| + |a₁₂ s| * |ρ₂ s| + |F₁ s| := by
          simp only [hh₁]
          refine (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans ?_) le_rfl)
          rw [abs_mul (a₁₁ s), abs_mul (a₁₂ s)]
      _ ≤ |a₁₁ s| * (2 * G * ω₁ s) + |a₁₂ s| * (2 * G * ω₂ s) + G * ν₁ s := by
          gcongr
          exact hF₁b s hs
      _ = 2 * G * (|a₁₁ s| * ω₁ s + |a₁₂ s| * ω₂ s) + G * ν₁ s := by ring
      _ ≤ 2 * G * (ε * ν₁ s) + G * ν₁ s := by gcongr; exact hQ₁' s hs
      _ ≤ 2 * G * ν₁ s := by nlinarith [mul_le_mul_of_nonneg_right hε hGν]
  have hb₂ : ∀ s, R < s → |h₂ s| ≤ 2 * G * ν₂ s := by
    intro s hs
    obtain ⟨b1, b2⟩ := hρb s hs
    have hGν : 0 ≤ G * ν₂ s := (abs_nonneg _).trans (hF₂b s hs)
    calc |h₂ s| ≤ |a₂₁ s| * |ρ₁ s| + |a₂₂ s| * |ρ₂ s| + |F₂ s| := by
          simp only [hh₂]
          refine (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans ?_) le_rfl)
          rw [abs_mul (a₂₁ s), abs_mul (a₂₂ s)]
      _ ≤ |a₂₁ s| * (2 * G * ω₁ s) + |a₂₂ s| * (2 * G * ω₂ s) + G * ν₂ s := by
          gcongr
          exact hF₂b s hs
      _ = 2 * G * (|a₂₁ s| * ω₁ s + |a₂₂ s| * ω₂ s) + G * ν₂ s := by ring
      _ ≤ 2 * G * (ε * ν₂ s) + G * ν₂ s := by gcongr; exact hQ₂' s hs
      _ ≤ 2 * G * ν₂ s := by nlinarith [mul_le_mul_of_nonneg_right hε hGν]
  have ch₁ : ContinuousOn h₁ (Ioi R) := ((c11.mul cρ₁).add (c12.mul cρ₂)).add cF₁
  have ch₂ : ContinuousOn h₂ (Ioi R) := ((c21.mul cρ₁).add (c22.mul cρ₂)).add cF₂
  obtain ⟨G₁, -⟩ := hT₁ h₁ (2 * G) h2G ch₁ hb₁
  obtain ⟨G₂, -⟩ := hT₂ h₂ (2 * G) h2G ch₂ hb₂
  have ev₁ : ∀ r, R < r → T₁ h₁ =ᶠ[𝓝 r] ρ₁ := fun r hr ↦
    eventually_of_mem (Ioi_mem_nhds hr) fun s hs ↦ (hfix s hs).1
  have ev₂ : ∀ r, R < r → T₂ h₂ =ᶠ[𝓝 r] ρ₂ := fun r hr ↦
    eventually_of_mem (Ioi_mem_nhds hr) fun s hs ↦ (hfix s hs).2
  have hρ₁ : ∀ r, R < r → HasDerivAt ρ₁ (T₁' h₁ r) r ∧ HasDerivAt (T₁' h₁)
      ((-delta w r * ρ₁ r + 2 * k * r ^ (-(5 / 2 : ℝ)) * ρ₂ r + F₁ r) - T₁' h₁ r / r +
        (k : ℝ) ^ 2 * ρ₁ r / r ^ 2) r := by
    intro r hr
    obtain ⟨d1, d2, -⟩ := G₁ r hr
    refine ⟨d1.congr_of_eventuallyEq (ev₁ r hr).symm, d2.congr_deriv ?_⟩
    rw [(hfix r hr).1]
  have hρ₂ : ∀ r, R < r → HasDerivAt ρ₂ (T₂' h₂ r) r ∧ HasDerivAt (T₂' h₂)
      (2 * ρ₂ r + ((((k : ℝ) ^ 2 - 9 / 4) / r ^ 2 - 3 * delta w r) * ρ₂ r +
        2 * k * r ^ (-(3 / 2 : ℝ)) * ρ₁ r + F₂ r)) r := by
    intro r hr
    obtain ⟨d1, d2, -⟩ := G₂ r hr
    refine ⟨d1.congr_of_eventuallyEq (ev₂ r hr).symm, d2.congr_deriv ?_⟩
    rw [(hfix r hr).2, hh₂]
    ring
  have hφ := isModeSolution_of_transformed hw hR0 hρ₁ hρ₂
  refine ⟨a + _, a' + _, isModeSolution_congr_forcing (ha.add hφ) fun r hr ↦ ?_, fun r hr ↦ ?_⟩
  · have hr0 : 0 < r := hR0.trans hr
    have hw0 := hw.pos hr0
    have ht : 0 < √r := Real.sqrt_pos.2 hr0
    ext i
    fin_cases i
    · simp [hF₁]; field_simp; ring
    · simp [hF₂]; field_simp; ring
  · have hr0 : 0 < r := hR0.trans hr
    have hw0 := hw.pos hr0
    have ht : 0 < √r := Real.sqrt_pos.2 hr0
    have hm : 0 < w r * √r := mul_pos hw0 ht
    have hβ0 := hw.logDeriv_pos hr0
    have hβ1 := hw.logDeriv_lt_inv hr0
    obtain ⟨b1, b2⟩ := hρb r hr
    obtain ⟨-, -, -, d1⟩ := G₁ r hr
    obtain ⟨-, -, -, d2⟩ := G₂ r hr
    simp only [Pi.add_apply, PiLp.add_apply, add_sub_cancel_left]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [abs_div, abs_of_pos hw0]; exact div_le_div_of_nonneg_right b1 hw0.le
    · have e : T₁' h₁ r / w r - ρ₁ r * deriv w r / w r ^ 2 =
          (T₁' h₁ r - ρ₁ r * (deriv w r / w r)) / w r := by field_simp
      rw [e, abs_div, abs_of_pos hw0]
      refine div_le_div_of_nonneg_right ?_ hw0.le
      calc |T₁' h₁ r - ρ₁ r * (deriv w r / w r)| ≤ |T₁' h₁ r| + |ρ₁ r| * (deriv w r / w r) := by
            refine (abs_sub _ _).trans ?_
            rw [abs_mul, abs_of_pos hβ0]
        _ ≤ 2 * G * ω₁' r + 2 * G * ω₁ r * (1 / r) := by
            have := mul_nonneg h2G (hω₁ r hr).le
            gcongr
        _ = 2 * G * (ω₁' r + ω₁ r / r) := by ring
    · rw [abs_div, abs_of_pos hm]; exact div_le_div_of_nonneg_right b2 hm.le
    · have e : T₂' h₂ r / (w r * √r) - ρ₂ r * (deriv w r * √r + w r / (2 * √r)) /
          (w r * √r) ^ 2 = (T₂' h₂ r - ρ₂ r * (deriv w r / w r + 1 / (2 * r))) / (w r * √r) := by
        have hsq : √r ^ 2 = r := Real.sq_sqrt hr0.le
        generalize √r = t at ht hsq hm ⊢
        subst hsq
        field_simp
      rw [e, abs_div, abs_of_pos hm]
      refine div_le_div_of_nonneg_right ?_ hm.le
      have hk : 0 < deriv w r / w r + 1 / (2 * r) := by positivity
      calc |T₂' h₂ r - ρ₂ r * (deriv w r / w r + 1 / (2 * r))| ≤
            |T₂' h₂ r| + |ρ₂ r| * (deriv w r / w r + 1 / (2 * r)) := by
            refine (abs_sub _ _).trans ?_
            rw [abs_mul, abs_of_pos hk]
        _ ≤ 2 * G * ω₂' r + 2 * G * ω₂ r * (2 / r) := by
            have : 1 / (2 * r) ≤ 1 / r := by gcongr; linarith
            have hk2 : deriv w r / w r + 1 / (2 * r) ≤ 2 / r := by
              calc _ ≤ 1 / r + 1 / r := add_le_add hβ1.le this
                _ = 2 / r := by ring
            have := mul_nonneg h2G (hω₂ r hr).le
            gcongr
        _ = 2 * G * (ω₂' r + 2 * ω₂ r / r) := by ring

/-! ### Explicit approximate solutions -/

/-- The residual of an explicit pair `(p, q)` in (4.9), first component. -/
noncomputable def residK₁ (w : ℝ → ℝ) (k : ℕ) (p p' p'' q : ℝ → ℝ) (r : ℝ) : ℝ :=
  p'' r + (r⁻¹ + 2 * (deriv w r / w r)) * p' r - (r ^ 2)⁻¹ * ((k : ℝ) ^ 2 * p r + 2 * k * q r)

/-- The residual of an explicit pair `(p, q)` in (4.9), second component. -/
noncomputable def residK₂ (w : ℝ → ℝ) (k : ℕ) (p q q' q'' : ℝ → ℝ) (r : ℝ) : ℝ :=
  q'' r + (r⁻¹ + 2 * (deriv w r / w r)) * q' r -
    (r ^ 2)⁻¹ * (2 * k * p r + ((k : ℝ) ^ 2 + 2 * (w r ^ 2 * r ^ 2)) * q r)

/-- An explicit pair solves (4.9) with its residual as forcing. -/
theorem isModeSolution_ansatzK {k : ℕ} {I : Set ℝ} {p p' p'' q q' q'' : ℝ → ℝ}
    (hp : ∀ r ∈ I, HasDerivAt p (p' r) r ∧ HasDerivAt p' (p'' r) r)
    (hq : ∀ r ∈ I, HasDerivAt q (q' r) r ∧ HasDerivAt q' (q'' r) r) :
    IsModeSolution w k 1 I (fun r ↦ !₂[residK₁ w k p p' p'' q r, residK₂ w k p q q' q'' r])
      (fun r ↦ !₂[p r, q r]) (fun r ↦ !₂[p' r, q' r]) := by
  intro r hr
  obtain ⟨p1, p2⟩ := hp r hr
  obtain ⟨q1, q2⟩ := hq r hr
  refine ⟨hasDerivAt_euclidean_pair p1 q1, (hasDerivAt_euclidean_pair p2 q2).congr_deriv ?_⟩
  ext i
  fin_cases i <;> simp [modeCoupling_apply, residK₁, residK₂] <;> ring

private theorem continuousOn_pair {f g : ℝ → ℝ} {s : Set ℝ} (hf : ContinuousOn f s)
    (hg : ContinuousOn g s) : ContinuousOn (fun r ↦ (!₂[f r, g r] : ℝ²)) s := by
  refine (PiLp.continuous_toLp 2 _).comp_continuousOn (continuousOn_pi.mpr fun i ↦ ?_)
  fin_cases i
  · simpa using hf
  · simpa using hg

/-- Continuity of the residual of an approximate solution of (3.9). -/
theorem continuousOn_residK (hw : IsVortexProfile w) (k : ℕ) {R : ℝ} (hR : 0 < R)
    {p p' p'' q q' q'' : ℝ → ℝ} (hp : ContinuousOn p (Ioi R)) (hp' : ContinuousOn p' (Ioi R))
    (hp'' : ContinuousOn p'' (Ioi R)) (hq : ContinuousOn q (Ioi R))
    (hq' : ContinuousOn q' (Ioi R)) (hq'' : ContinuousOn q'' (Ioi R)) :
    ContinuousOn (fun r ↦ !₂[residK₁ w k p p' p'' q r, residK₂ w k p q q' q'' r]) (Ioi R) := by
  have hsub : Ioi R ⊆ Ioi 0 := Ioi_subset_Ioi hR.le
  have hne : ∀ r ∈ Ioi R, r ≠ 0 := fun r hr ↦ (hR.trans hr).ne'
  have hβ := hw.contDiffOn_logDeriv.continuousOn.mono hsub
  have hwc : ContinuousOn w (Ioi R) := fun r hr ↦
    (hw.hasDerivAt (hR.trans hr)).continuousAt.continuousWithinAt
  have hinv : ContinuousOn (fun r : ℝ ↦ r⁻¹) (Ioi R) := continuousOn_inv₀.mono fun r hr ↦ hne r hr
  have hinv2 : ContinuousOn (fun r : ℝ ↦ (r ^ 2)⁻¹) (Ioi R) :=
    (continuousOn_id.pow 2).inv₀ fun r hr ↦ pow_ne_zero 2 (hne r hr)
  refine continuousOn_pair ?_ ?_
  · exact (hp''.add ((hinv.add (continuousOn_const.mul hβ)).mul hp')).sub
      (hinv2.mul ((continuousOn_const.mul hp).add (continuousOn_const.mul hq)))
  · exact (hq''.add ((hinv.add (continuousOn_const.mul hβ)).mul hq')).sub
      (hinv2.mul ((continuousOn_const.mul hp).add ((continuousOn_const.add
        (continuousOn_const.mul ((hwc.pow 2).mul (continuousOn_id.pow 2)))).mul hq)))

end GLSolvability.HigherModeInfinity
