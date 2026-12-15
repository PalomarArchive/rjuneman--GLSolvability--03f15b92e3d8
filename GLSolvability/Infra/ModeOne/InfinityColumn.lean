/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
import GLSolvability.Infra.ModeOne.InfinityWeights
import GLSolvability.Infra.ModeSystem.Basic
import GLSolvability.Mathlib.Analysis.ODE.Volterra

/-!
# One column of the basis at infinity

Node T3 of `BLUEPRINT.md` (Lemma 3.6 of the paper).

With `ψ₁ = w φ₁` and `y₂ = w √r φ₂`, system (3.9) with forcing `f` becomes
`E ψ₁ = −δ ψ₁ + 2 r^{−5/2} y₂ + w f₁` and
`y₂'' − 2 y₂ = −(5/(4r²) + 3δ) y₂ + 2 r^{−3/2} ψ₁ + w √r f₂`,
with `E = ∂² + r⁻¹∂ − r⁻²` and `δ = 1 − w² − r⁻² = O(r⁻⁴)` (no first-order terms in the
perturbation). Given an explicit approximate solution `a` of (3.9) whose residual is small in the
weights `ν₁`, `ν₂`, the remainder solves a fixed-point problem for the inverses of `E` and
`∂² − 2` (part 1), and `a` plus the remainder is an exact solution.

## Main results

* `isModeSolution_ansatz`
* `exists_column`
-/

open Set Filter Topology Real MeasureTheory

namespace GLSolvability.ModeOneInfinity

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

variable {w : ℝ → ℝ}

/-- `δ = 1 − w² − r⁻²`. -/
noncomputable def delta (w : ℝ → ℝ) (r : ℝ) : ℝ := 1 - w r ^ 2 - 1 / r ^ 2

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
private theorem isModeSolution_of_transformed (hw : IsVortexProfile w) {R : ℝ} (hR : 0 < R)
    {ρ₁ ρ₁' ρ₂ ρ₂' F₁ F₂ : ℝ → ℝ}
    (h₁ : ∀ r, R < r → HasDerivAt ρ₁ (ρ₁' r) r ∧ HasDerivAt ρ₁'
        ((-delta w r * ρ₁ r + 2 * r ^ (-(5 / 2 : ℝ)) * ρ₂ r + F₁ r) - ρ₁' r / r +
          ρ₁ r / r ^ 2) r)
    (h₂ : ∀ r, R < r → HasDerivAt ρ₂ (ρ₂' r) r ∧ HasDerivAt ρ₂'
        (2 * ρ₂ r + (-(5 / (4 * r ^ 2) + 3 * delta w r) * ρ₂ r +
          2 * r ^ (-(3 / 2 : ℝ)) * ρ₁ r + F₂ r)) r) :
    IsModeSolution w 1 1 (Ioi R) (fun r ↦ !₂[F₁ r / w r, F₂ r / (w r * √r)])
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

/-! ### The weighted fixed point for a pair -/

/-- **A weighted fixed point for a pair** (M2 with `E = ℝ × ℝ`, normalized by the weights `ω₁`,
`ω₂`): `ρᵢ = Tᵢ(aᵢ₁ ρ₁ + aᵢ₂ ρ₂ + Fᵢ)` on `(R, ∞)`, when the coupling is `ε ≤ 1/2`-small in the
weights and `|Fᵢ| ≤ G νᵢ`; then `|ρᵢ| ≤ 2G ωᵢ`. -/
private theorem exists_fixed_pair {R : ℝ} {T₁ T₂ : (ℝ → ℝ) → ℝ → ℝ} {ν₁ ν₂ ω₁ ω₂ : ℝ → ℝ}
    (hω₁ : ∀ r, R < r → 0 < ω₁ r) (hω₂ : ∀ r, R < r → 0 < ω₂ r)
    (hω₁c : ContinuousOn ω₁ (Ioi R)) (hω₂c : ContinuousOn ω₂ (Ioi R))
    (hT₁ : ∀ h M, 0 ≤ M → ContinuousOn h (Ioi R) → (∀ s, R < s → |h s| ≤ M * ν₁ s) →
      ContinuousOn (T₁ h) (Ioi R) ∧ (∀ r, R < r → |T₁ h r| ≤ M * ω₁ r) ∧
      ∀ g M', 0 ≤ M' → ContinuousOn g (Ioi R) → (∀ s, R < s → |g s| ≤ M' * ν₁ s) →
        ∀ r, R < r → T₁ (fun s ↦ h s - g s) r = T₁ h r - T₁ g r)
    (hT₂ : ∀ h M, 0 ≤ M → ContinuousOn h (Ioi R) → (∀ s, R < s → |h s| ≤ M * ν₂ s) →
      ContinuousOn (T₂ h) (Ioi R) ∧ (∀ r, R < r → |T₂ h r| ≤ M * ω₂ r) ∧
      ∀ g M', 0 ≤ M' → ContinuousOn g (Ioi R) → (∀ s, R < s → |g s| ≤ M' * ν₂ s) →
        ∀ r, R < r → T₂ (fun s ↦ h s - g s) r = T₂ h r - T₂ g r)
    {a₁₁ a₁₂ a₂₁ a₂₂ F₁ F₂ : ℝ → ℝ}
    (ha₁₁ : ContinuousOn a₁₁ (Ioi R)) (ha₁₂ : ContinuousOn a₁₂ (Ioi R))
    (ha₂₁ : ContinuousOn a₂₁ (Ioi R)) (ha₂₂ : ContinuousOn a₂₂ (Ioi R))
    (hF₁c : ContinuousOn F₁ (Ioi R)) (hF₂c : ContinuousOn F₂ (Ioi R))
    {ε G : ℝ} (hε0 : 0 ≤ ε) (hε : ε ≤ 1 / 2) (hG : 0 ≤ G)
    (hQ₁ : ∀ s, R < s → |a₁₁ s| * ω₁ s + |a₁₂ s| * ω₂ s ≤ ε * ν₁ s)
    (hQ₂ : ∀ s, R < s → |a₂₁ s| * ω₁ s + |a₂₂ s| * ω₂ s ≤ ε * ν₂ s)
    (hF₁ : ∀ s, R < s → |F₁ s| ≤ G * ν₁ s) (hF₂ : ∀ s, R < s → |F₂ s| ≤ G * ν₂ s) :
    ∃ ρ₁ ρ₂ : ℝ → ℝ, ContinuousOn ρ₁ (Ioi R) ∧ ContinuousOn ρ₂ (Ioi R) ∧
      (∀ r, R < r → |ρ₁ r| ≤ 2 * G * ω₁ r ∧ |ρ₂ r| ≤ 2 * G * ω₂ r) ∧
      ∀ r, R < r → T₁ (fun s ↦ a₁₁ s * ρ₁ s + a₁₂ s * ρ₂ s + F₁ s) r = ρ₁ r ∧
        T₂ (fun s ↦ a₂₁ s * ρ₁ s + a₂₂ s * ρ₂ s + F₂ s) r = ρ₂ r := by
  set I : Set ℝ := Ioi R with hI
  set B : ℝ := 2 * G with hB
  set H₁ : (ℝ → ℝ × ℝ) → ℝ → ℝ := fun u s ↦
    a₁₁ s * (ω₁ s * (u s).1) + a₁₂ s * (ω₂ s * (u s).2) + F₁ s with hH₁
  set H₂ : (ℝ → ℝ × ℝ) → ℝ → ℝ := fun u s ↦
    a₂₁ s * (ω₁ s * (u s).1) + a₂₂ s * (ω₂ s * (u s).2) + F₂ s with hH₂
  set Φ : (ℝ → ℝ × ℝ) → ℝ → ℝ × ℝ := fun u r ↦ (T₁ (H₁ u) r / ω₁ r, T₂ (H₂ u) r / ω₂ r)
    with hΦ
  set C : Set (ℝ → ℝ × ℝ) := {u | ContinuousOn u I} with hC
  -- the linear part of `Hᵢ`
  have hlin : ∀ (a b ω ω' : ℝ → ℝ) (u : ℝ → ℝ × ℝ) (D : ℝ), (∀ r ∈ I, ‖u r‖ ≤ D) → ∀ s ∈ I,
      0 < ω s → 0 < ω' s →
      |a s * (ω s * (u s).1) + b s * (ω' s * (u s).2)| ≤ (|a s| * ω s + |b s| * ω' s) * D := by
    intro a b ω ω' u D hu s hs h1 h2
    have e1 : |(u s).1| ≤ D := (norm_fst_le (u s)).trans (hu s hs)
    have e2 : |(u s).2| ≤ D := (norm_snd_le (u s)).trans (hu s hs)
    calc _ ≤ |a s * (ω s * (u s).1)| + |b s * (ω' s * (u s).2)| := abs_add_le _ _
      _ = |a s| * ω s * |(u s).1| + |b s| * ω' s * |(u s).2| := by
          rw [abs_mul, abs_mul, abs_of_pos h1, abs_mul, abs_mul, abs_of_pos h2]; ring
      _ ≤ |a s| * ω s * D + |b s| * ω' s * D := by gcongr
      _ = _ := by ring
  have hH₁b : ∀ u D, 0 ≤ D → (∀ r ∈ I, ‖u r‖ ≤ D) → ∀ s, R < s →
      |H₁ u s| ≤ (ε * D + G) * ν₁ s := by
    intro u D hD hu s hs
    have := hlin a₁₁ a₁₂ ω₁ ω₂ u D hu s hs (hω₁ s hs) (hω₂ s hs)
    calc |H₁ u s| ≤ |a₁₁ s * (ω₁ s * (u s).1) + a₁₂ s * (ω₂ s * (u s).2)| + |F₁ s| :=
          abs_add_le _ _
      _ ≤ (ε * ν₁ s) * D + G * ν₁ s := add_le_add (this.trans
          (mul_le_mul_of_nonneg_right (hQ₁ s hs) hD)) (hF₁ s hs)
      _ = _ := by ring
  have hH₂b : ∀ u D, 0 ≤ D → (∀ r ∈ I, ‖u r‖ ≤ D) → ∀ s, R < s →
      |H₂ u s| ≤ (ε * D + G) * ν₂ s := by
    intro u D hD hu s hs
    have := hlin a₂₁ a₂₂ ω₁ ω₂ u D hu s hs (hω₁ s hs) (hω₂ s hs)
    calc |H₂ u s| ≤ |a₂₁ s * (ω₁ s * (u s).1) + a₂₂ s * (ω₂ s * (u s).2)| + |F₂ s| :=
          abs_add_le _ _
      _ ≤ (ε * ν₂ s) * D + G * ν₂ s := add_le_add (this.trans
          (mul_le_mul_of_nonneg_right (hQ₂ s hs) hD)) (hF₂ s hs)
      _ = _ := by ring
  have hH₁c : ∀ u ∈ C, ContinuousOn (H₁ u) I := fun u hu ↦
    ((ha₁₁.mul (hω₁c.mul hu.fst)).add (ha₁₂.mul (hω₂c.mul hu.snd))).add hF₁c
  have hH₂c : ∀ u ∈ C, ContinuousOn (H₂ u) I := fun u hu ↦
    ((ha₂₁.mul (hω₁c.mul hu.fst)).add (ha₂₂.mul (hω₂c.mul hu.snd))).add hF₂c
  -- differences of `Hᵢ`
  have hH₁d : ∀ u v : ℝ → ℝ × ℝ, (fun s ↦ H₁ u s - H₁ v s) =
      fun s ↦ a₁₁ s * (ω₁ s * ((u - v) s).1) + a₁₂ s * (ω₂ s * ((u - v) s).2) + 0 := by
    intro u v; funext s; simp only [hH₁, Pi.sub_apply, Prod.fst_sub, Prod.snd_sub]; ring
  have hH₂d : ∀ u v : ℝ → ℝ × ℝ, (fun s ↦ H₂ u s - H₂ v s) =
      fun s ↦ a₂₁ s * (ω₁ s * ((u - v) s).1) + a₂₂ s * (ω₂ s * ((u - v) s).2) + 0 := by
    intro u v; funext s; simp only [hH₂, Pi.sub_apply, Prod.fst_sub, Prod.snd_sub]; ring
  -- M2
  have hCl : ∀ (u : ℕ → ℝ → ℝ × ℝ) (v : ℝ → ℝ × ℝ), (∀ n, u n ∈ C) →
      (∀ ε > 0, ∀ᶠ n in atTop, ∀ r ∈ I, ‖u n r - v r‖ ≤ ε * (fun _ ↦ (1 : ℝ)) r) → v ∈ C := by
    intro u v hu h
    refine TendstoUniformlyOn.continuousOn (F := u) (p := atTop) ?_
      (Frequently.of_forall fun n ↦ hu n)
    rw [Metric.tendstoUniformlyOn_iff]
    intro e he
    filter_upwards [h (e / 2) (by positivity)] with n hn r hr
    rw [dist_eq_norm, norm_sub_rev]
    have := hn r hr
    simp only [mul_one] at this
    linarith
  have hBG : ε * B + G ≤ B := by rw [hB]; nlinarith
  have hΦC : ∀ u ∈ C, (∀ r ∈ I, ‖u r‖ ≤ B * (fun _ ↦ (1 : ℝ)) r) →
      Φ u ∈ C ∧ ∀ r ∈ I, ‖Φ u r‖ ≤ B * (fun _ ↦ (1 : ℝ)) r := by
    intro u hu huB
    simp only [mul_one] at huB ⊢
    have hB0 : 0 ≤ B := by rw [hB]; linarith
    have hM : 0 ≤ ε * B + G := by positivity
    obtain ⟨c1, b1, -⟩ := hT₁ (H₁ u) _ hM (hH₁c u hu) (hH₁b u B hB0 huB)
    obtain ⟨c2, b2, -⟩ := hT₂ (H₂ u) _ hM (hH₂c u hu) (hH₂b u B hB0 huB)
    refine ⟨(c1.div hω₁c fun r hr ↦ (hω₁ r hr).ne').prodMk
      (c2.div hω₂c fun r hr ↦ (hω₂ r hr).ne'), fun r hr ↦ ?_⟩
    rw [norm_prod_le_iff]
    have h1 := hω₁ r hr
    have h2 := hω₂ r hr
    constructor
    · simp only [hΦ, Real.norm_eq_abs, abs_div, abs_of_pos h1]
      rw [div_le_iff₀ h1]
      exact (b1 r hr).trans (mul_le_mul_of_nonneg_right hBG h1.le)
    · simp only [hΦ, Real.norm_eq_abs, abs_div, abs_of_pos h2]
      rw [div_le_iff₀ h2]
      exact (b2 r hr).trans (mul_le_mul_of_nonneg_right hBG h2.le)
  have hΦlip : ∀ u ∈ C, ∀ v ∈ C, (∀ r ∈ I, ‖u r‖ ≤ B * (fun _ ↦ (1 : ℝ)) r) →
      (∀ r ∈ I, ‖v r‖ ≤ B * (fun _ ↦ (1 : ℝ)) r) → ∀ D : ℝ,
      (∀ r ∈ I, ‖u r - v r‖ ≤ D * (fun _ ↦ (1 : ℝ)) r) →
      ∀ r ∈ I, ‖Φ u r - Φ v r‖ ≤ 1 / 2 * D * (fun _ ↦ (1 : ℝ)) r := by
    intro u hu v hv huB hvB D hD r hr
    simp only [mul_one] at huB hvB hD ⊢
    have hB0 : 0 ≤ B := by rw [hB]; linarith
    have hD0 : 0 ≤ D := (norm_nonneg _).trans (hD r hr)
    have hM : 0 ≤ ε * B + G := by positivity
    have hεD : 0 ≤ ε * D + 0 := by positivity
    have hd : ∀ r ∈ I, ‖(u - v) r‖ ≤ D := fun r hr ↦ by simpa using hD r hr
    obtain ⟨-, -, l1⟩ := hT₁ (H₁ u) _ hM (hH₁c u hu) (hH₁b u B hB0 huB)
    obtain ⟨-, -, l2⟩ := hT₂ (H₂ u) _ hM (hH₂c u hu) (hH₂b u B hB0 huB)
    have e1 := l1 (H₁ v) _ hM (hH₁c v hv) (hH₁b v B hB0 hvB) r hr
    have e2 := l2 (H₂ v) _ hM (hH₂c v hv) (hH₂b v B hB0 hvB) r hr
    have hdc : (u - v) ∈ C := hu.sub hv
    -- bounds on the differences
    have bd1 : ∀ s, R < s → |a₁₁ s * (ω₁ s * ((u - v) s).1) + a₁₂ s * (ω₂ s * ((u - v) s).2) + 0|
        ≤ (ε * D + 0) * ν₁ s := by
      intro s hs
      have := hlin a₁₁ a₁₂ ω₁ ω₂ (u - v) D hd s hs (hω₁ s hs) (hω₂ s hs)
      rw [add_zero, add_zero]
      calc _ ≤ _ := this
        _ ≤ (ε * ν₁ s) * D := mul_le_mul_of_nonneg_right (hQ₁ s hs) hD0
        _ = _ := by ring
    have bd2 : ∀ s, R < s → |a₂₁ s * (ω₁ s * ((u - v) s).1) + a₂₂ s * (ω₂ s * ((u - v) s).2) + 0|
        ≤ (ε * D + 0) * ν₂ s := by
      intro s hs
      have := hlin a₂₁ a₂₂ ω₁ ω₂ (u - v) D hd s hs (hω₁ s hs) (hω₂ s hs)
      rw [add_zero, add_zero]
      calc _ ≤ _ := this
        _ ≤ (ε * ν₂ s) * D := mul_le_mul_of_nonneg_right (hQ₂ s hs) hD0
        _ = _ := by ring
    have cd1 : ContinuousOn (fun s ↦ a₁₁ s * (ω₁ s * ((u - v) s).1) +
        a₁₂ s * (ω₂ s * ((u - v) s).2) + 0) I :=
      ((ha₁₁.mul (hω₁c.mul hdc.fst)).add (ha₁₂.mul (hω₂c.mul hdc.snd))).add continuousOn_const
    have cd2 : ContinuousOn (fun s ↦ a₂₁ s * (ω₁ s * ((u - v) s).1) +
        a₂₂ s * (ω₂ s * ((u - v) s).2) + 0) I :=
      ((ha₂₁.mul (hω₁c.mul hdc.fst)).add (ha₂₂.mul (hω₂c.mul hdc.snd))).add continuousOn_const
    obtain ⟨-, f1, -⟩ := hT₁ _ _ hεD cd1 bd1
    obtain ⟨-, f2, -⟩ := hT₂ _ _ hεD cd2 bd2
    rw [← hH₁d] at f1
    rw [← hH₂d] at f2
    have h1 := hω₁ r hr
    have h2 := hω₂ r hr
    rw [norm_prod_le_iff]
    constructor
    · simp only [hΦ, Prod.fst_sub, Real.norm_eq_abs]
      rw [← sub_div, ← e1, abs_div, abs_of_pos h1, div_le_iff₀ h1]
      calc _ ≤ (ε * D + 0) * ω₁ r := f1 r hr
        _ ≤ 1 / 2 * D * ω₁ r := by
          rw [add_zero]
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hε hD0) h1.le
    · simp only [hΦ, Prod.snd_sub, Real.norm_eq_abs]
      rw [← sub_div, ← e2, abs_div, abs_of_pos h2, div_le_iff₀ h2]
      calc _ ≤ (ε * D + 0) * ω₂ r := f2 r hr
        _ ≤ 1 / 2 * D * ω₂ r := by
          rw [add_zero]
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hε hD0) h2.le
  have h0C : (0 : ℝ → ℝ × ℝ) ∈ C := continuousOn_const
  obtain ⟨u, huC, huB, hfix, -⟩ := exists_fixedPoint_of_weighted_contraction (I := I)
    (ω := fun _ ↦ (1 : ℝ)) (fun _ _ ↦ one_pos) (R := B) (q := 1 / 2) (by norm_num) (by norm_num)
    C hCl Φ hΦC hΦlip h0C
    (fun r _ ↦ by simp only [Pi.zero_apply, norm_zero, mul_one]; rw [hB]; linarith)
  refine ⟨fun r ↦ ω₁ r * (u r).1, fun r ↦ ω₂ r * (u r).2, hω₁c.mul huC.fst, hω₂c.mul huC.snd,
    fun r hr ↦ ?_, fun r hr ↦ ?_⟩
  · have hb := huB r hr
    simp only [mul_one] at hb
    have e1 : |(u r).1| ≤ B := (norm_fst_le (u r)).trans hb
    have e2 : |(u r).2| ≤ B := (norm_snd_le (u r)).trans hb
    rw [abs_mul, abs_mul, abs_of_pos (hω₁ r hr), abs_of_pos (hω₂ r hr)]
    constructor
    · calc ω₁ r * |(u r).1| ≤ ω₁ r * B := mul_le_mul_of_nonneg_left e1 (hω₁ r hr).le
        _ = 2 * G * ω₁ r := by rw [hB]; ring
    · calc ω₂ r * |(u r).2| ≤ ω₂ r * B := mul_le_mul_of_nonneg_left e2 (hω₂ r hr).le
        _ = 2 * G * ω₂ r := by rw [hB]; ring
  · have hf := hfix r hr
    simp only [hΦ, Prod.ext_iff] at hf
    obtain ⟨f1, f2⟩ := hf
    rw [div_eq_iff (hω₁ r hr).ne'] at f1
    rw [div_eq_iff (hω₂ r hr).ne'] at f2
    exact ⟨f1.trans (mul_comm _ _), f2.trans (mul_comm _ _)⟩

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

/-- Real powers are continuous on the positive half-line. -/
theorem continuousOn_rpow_const' (a : ℝ) : ContinuousOn (fun s : ℝ ↦ s ^ a) (Ioi 0) :=
  fun _ hs ↦ (Real.continuousAt_rpow_const _ _ (Or.inl (ne_of_gt hs))).continuousWithinAt

/-- The Green property in the form used by the fixed point. -/
private theorem EulerGreen.fixedForm {R : ℝ} {T T' : (ℝ → ℝ) → ℝ → ℝ} {ν ω ω' : ℝ → ℝ}
    (hT : EulerGreen R T T' ν ω ω') : ∀ h M, 0 ≤ M → ContinuousOn h (Ioi R) →
      (∀ s, R < s → |h s| ≤ M * ν s) →
      ContinuousOn (T h) (Ioi R) ∧ (∀ r, R < r → |T h r| ≤ M * ω r) ∧
      ∀ g M', 0 ≤ M' → ContinuousOn g (Ioi R) → (∀ s, R < s → |g s| ≤ M' * ν s) →
        ∀ r, R < r → T (fun s ↦ h s - g s) r = T h r - T g r := by
  intro h M hM hh hb
  obtain ⟨h1, h2⟩ := hT h M hM hh hb
  exact ⟨fun r hr ↦ (h1 r hr).1.continuousAt.continuousWithinAt, fun r hr ↦ (h1 r hr).2.2.1, h2⟩

private theorem ExpGreen.fixedForm {R : ℝ} {T T' : (ℝ → ℝ) → ℝ → ℝ} {ν ω ω' : ℝ → ℝ}
    (hT : ExpGreen R T T' ν ω ω') : ∀ h M, 0 ≤ M → ContinuousOn h (Ioi R) →
      (∀ s, R < s → |h s| ≤ M * ν s) →
      ContinuousOn (T h) (Ioi R) ∧ (∀ r, R < r → |T h r| ≤ M * ω r) ∧
      ∀ g M', 0 ≤ M' → ContinuousOn g (Ioi R) → (∀ s, R < s → |g s| ≤ M' * ν s) →
        ∀ r, R < r → T (fun s ↦ h s - g s) r = T h r - T g r := by
  intro h M hM hh hb
  obtain ⟨h1, h2⟩ := hT h M hM hh hb
  exact ⟨fun r hr ↦ (h1 r hr).1.continuousAt.continuousWithinAt, fun r hr ↦ (h1 r hr).2.2.1, h2⟩

/-- **One column at infinity.** An approximate solution `a` of (3.9) on `(R, ∞)`, with residual
`e` small in the weights `ν₁`, `ν₂` (after the substitution), is corrected to an exact homogeneous
solution, with the correction bounded by the weights `ω₁`, `ω₂` of the Green operators. -/
theorem exists_column (hw : IsVortexProfile w) {R : ℝ} (hR : 1 ≤ R)
    {T₁ T₁' T₂ T₂' : (ℝ → ℝ) → ℝ → ℝ} {ν₁ ν₂ ω₁ ω₁' ω₂ ω₂' : ℝ → ℝ}
    (hT₁ : EulerGreen R T₁ T₁' ν₁ ω₁ ω₁') (hT₂ : ExpGreen R T₂ T₂' ν₂ ω₂ ω₂')
    (hω₁ : ∀ r, R < r → 0 < ω₁ r) (hω₂ : ∀ r, R < r → 0 < ω₂ r)
    (hω₁c : ContinuousOn ω₁ (Ioi R)) (hω₂c : ContinuousOn ω₂ (Ioi R))
    {ε : ℝ} (hε0 : 0 ≤ ε) (hε : ε ≤ 1 / 2)
    (hQ₁ : ∀ s, R < s →
      |delta w s| * ω₁ s + 2 * s ^ (-(5 / 2 : ℝ)) * ω₂ s ≤ ε * ν₁ s)
    (hQ₂ : ∀ s, R < s →
      2 * s ^ (-(3 / 2 : ℝ)) * ω₁ s + |5 / (4 * s ^ 2) + 3 * delta w s| * ω₂ s ≤ ε * ν₂ s)
    {a a' e : ℝ → ℝ²} (ha : IsModeSolution w 1 1 (Ioi R) e a a')
    (he : ContinuousOn e (Ioi R)) {G : ℝ} (hG : 0 ≤ G)
    (he₁ : ∀ s, R < s → |w s * e s 0| ≤ G * ν₁ s)
    (he₂ : ∀ s, R < s → |w s * √s * e s 1| ≤ G * ν₂ s) :
    ∃ u u' : ℝ → ℝ², IsModeSolution w 1 1 (Ioi R) 0 u u' ∧ ∀ r, R < r →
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
  set a₁₂ : ℝ → ℝ := fun s ↦ 2 * s ^ (-(5 / 2 : ℝ)) with ha₁₂
  set a₂₁ : ℝ → ℝ := fun s ↦ 2 * s ^ (-(3 / 2 : ℝ)) with ha₂₁
  set a₂₂ : ℝ → ℝ := fun s ↦ -(5 / (4 * s ^ 2) + 3 * delta w s) with ha₂₂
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
    refine (ContinuousOn.add ?_ (continuousOn_const.mul hdc)).neg
    exact continuousOn_const.div (continuousOn_const.mul (continuousOn_id.pow 2))
      fun s hs ↦ by have : 0 < s := hR0.trans hs; positivity
  have cF₁ : ContinuousOn F₁ (Ioi R) := (hwc.mul he0).neg
  have cF₂ : ContinuousOn F₂ (Ioi R) := ((hwc.mul hsc).mul he1).neg
  have hQ₁' : ∀ s, R < s → |a₁₁ s| * ω₁ s + |a₁₂ s| * ω₂ s ≤ ε * ν₁ s := by
    intro s hs
    have : 0 < s := hR0.trans hs
    simp only [ha₁₁, ha₁₂, abs_neg, abs_mul, abs_two, abs_of_pos (Real.rpow_pos_of_pos this _)]
    exact hQ₁ s hs
  have hQ₂' : ∀ s, R < s → |a₂₁ s| * ω₁ s + |a₂₂ s| * ω₂ s ≤ ε * ν₂ s := by
    intro s hs
    have : 0 < s := hR0.trans hs
    simp only [ha₂₁, ha₂₂, abs_neg, abs_mul, abs_two, abs_of_pos (Real.rpow_pos_of_pos this _)]
    exact hQ₂ s hs
  have hF₁b : ∀ s, R < s → |F₁ s| ≤ G * ν₁ s := fun s hs ↦ by
    simp only [hF₁, abs_neg]; exact he₁ s hs
  have hF₂b : ∀ s, R < s → |F₂ s| ≤ G * ν₂ s := fun s hs ↦ by
    simp only [hF₂, abs_neg]; exact he₂ s hs
  obtain ⟨ρ₁, ρ₂, cρ₁, cρ₂, hρb, hfix⟩ := exists_fixed_pair hω₁ hω₂ hω₁c hω₂c hT₁.fixedForm
    hT₂.fixedForm c11 c12 c21 c22 cF₁ cF₂ hε0 hε hG hQ₁' hQ₂' hF₁b hF₂b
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
      ((-delta w r * ρ₁ r + 2 * r ^ (-(5 / 2 : ℝ)) * ρ₂ r + F₁ r) - T₁' h₁ r / r +
        ρ₁ r / r ^ 2) r := by
    intro r hr
    obtain ⟨d1, d2, -⟩ := G₁ r hr
    refine ⟨d1.congr_of_eventuallyEq (ev₁ r hr).symm, d2.congr_deriv ?_⟩
    rw [(hfix r hr).1]
  have hρ₂ : ∀ r, R < r → HasDerivAt ρ₂ (T₂' h₂ r) r ∧ HasDerivAt (T₂' h₂)
      (2 * ρ₂ r + (-(5 / (4 * r ^ 2) + 3 * delta w r) * ρ₂ r +
        2 * r ^ (-(3 / 2 : ℝ)) * ρ₁ r + F₂ r)) r := by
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

/-- The residual of an explicit pair `(p, q)` in (3.9), first component. -/
noncomputable def resid₁ (w : ℝ → ℝ) (p p' p'' q : ℝ → ℝ) (r : ℝ) : ℝ :=
  p'' r + (r⁻¹ + 2 * (deriv w r / w r)) * p' r - (r ^ 2)⁻¹ * (p r + 2 * q r)

/-- The residual of an explicit pair `(p, q)` in (3.9), second component. -/
noncomputable def resid₂ (w : ℝ → ℝ) (p q q' q'' : ℝ → ℝ) (r : ℝ) : ℝ :=
  q'' r + (r⁻¹ + 2 * (deriv w r / w r)) * q' r -
    (r ^ 2)⁻¹ * (2 * p r + (1 + 2 * (w r ^ 2 * r ^ 2)) * q r)

/-- An explicit pair solves (3.9) with its residual as forcing. -/
theorem isModeSolution_ansatz {I : Set ℝ} {p p' p'' q q' q'' : ℝ → ℝ}
    (hp : ∀ r ∈ I, HasDerivAt p (p' r) r ∧ HasDerivAt p' (p'' r) r)
    (hq : ∀ r ∈ I, HasDerivAt q (q' r) r ∧ HasDerivAt q' (q'' r) r) :
    IsModeSolution w 1 1 I (fun r ↦ !₂[resid₁ w p p' p'' q r, resid₂ w p q q' q'' r])
      (fun r ↦ !₂[p r, q r]) (fun r ↦ !₂[p' r, q' r]) := by
  intro r hr
  obtain ⟨p1, p2⟩ := hp r hr
  obtain ⟨q1, q2⟩ := hq r hr
  refine ⟨hasDerivAt_euclidean_pair p1 q1, (hasDerivAt_euclidean_pair p2 q2).congr_deriv ?_⟩
  ext i
  fin_cases i <;> simp [modeCoupling_apply, resid₁, resid₂] <;> ring

private theorem continuousOn_pair {f g : ℝ → ℝ} {s : Set ℝ} (hf : ContinuousOn f s)
    (hg : ContinuousOn g s) : ContinuousOn (fun r ↦ (!₂[f r, g r] : ℝ²)) s := by
  refine (PiLp.continuous_toLp 2 _).comp_continuousOn (continuousOn_pi.mpr fun i ↦ ?_)
  fin_cases i
  · simpa using hf
  · simpa using hg

/-- Continuity of the residual of an approximate solution of (3.9). -/
theorem continuousOn_resid (hw : IsVortexProfile w) {R : ℝ} (hR : 0 < R)
    {p p' p'' q q' q'' : ℝ → ℝ} (hp : ContinuousOn p (Ioi R)) (hp' : ContinuousOn p' (Ioi R))
    (hp'' : ContinuousOn p'' (Ioi R)) (hq : ContinuousOn q (Ioi R))
    (hq' : ContinuousOn q' (Ioi R)) (hq'' : ContinuousOn q'' (Ioi R)) :
    ContinuousOn (fun r ↦ !₂[resid₁ w p p' p'' q r, resid₂ w p q q' q'' r]) (Ioi R) := by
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
      (hinv2.mul (hp.add (continuousOn_const.mul hq)))
  · exact (hq''.add ((hinv.add (continuousOn_const.mul hβ)).mul hq')).sub
      (hinv2.mul ((continuousOn_const.mul hp).add ((continuousOn_const.add
        (continuousOn_const.mul ((hwc.pow 2).mul (continuousOn_id.pow 2)))).mul hq)))

end GLSolvability.ModeOneInfinity
