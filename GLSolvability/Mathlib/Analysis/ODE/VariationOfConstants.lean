/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.MeasureTheory.Integral.Prod

/-!
# Variation of constants with a projection

Let `Φ(r) : E' →L E` be a fundamental solution of a linear system, `Φ' = A Φ`, with two-sided
inverse `Ψ(r)`, and let `P` be a projection of the coefficient space `E'` (any continuous linear map
works). For a forcing `h`, the variation-of-constants integral takes the `P`-part of `Ψ(s) h(s)`
from the left end of a set `I` and the `(1 − P)`-part from the right end:

`VoC(h)(r) = Φ(r) (∫_{I ∩ (−∞, r)} P Ψ(s) h(s) ds − ∫_{I ∩ (r, ∞)} (1 − P) Ψ(s) h(s) ds)`,

and `VoC(h)' = A VoC(h) + h` at interior points (`hasDerivAt_variationOfConstants`). The split
kernel `splitKernel Φ Ψ P B` writes `VoC(B u)` as `∫_I K(r, s) u(s) ds`, the form of the weighted
integral equations of blueprint M2. `hasDerivAt_of_eq_add_integral_splitKernel` turns a solution of
`u = g + ∫_I K(·, s) u(s) ds` (from M2 (b), (c)) into a solution of `u' = (A + B) u + g₀` when
`g' = A g + g₀`; `aestronglyMeasurable_splitKernel`, `ae_continuousWithinAt_splitKernel` and
`splitKernel_eq_comp` supply the measurability, continuity and domination hypotheses of M2.
`columnsCLM` builds `Φ` from a basis of solutions, and `continuousOn_inverse` gives `Ψ = Φ⁻¹`.

Per-component envelopes need no extra theory: conjugating by a diagonal `D(r)` is a change of
system (`Φ̃ = D⁻¹ Φ`, `Ψ̃ = Ψ D`, `B̃ = D⁻¹ B D`).

Node M18 of `BLUEPRINT.md`, shared by T2, T3, H1, H2, V9, Z2 and Z3.
-/

@[expose] public section

open MeasureTheory Set Filter Topology

variable {E E' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [CompleteSpace E']

/-- The variation-of-constants integral with projection `P` on the set `I`:
`Φ(r) (∫_{I ∩ (−∞, r)} P Ψ(s) h(s) ds − ∫_{I ∩ (r, ∞)} (1 − P) Ψ(s) h(s) ds)`. -/
noncomputable def variationOfConstants (I : Set ℝ) (Φ : ℝ → E' →L[ℝ] E) (Ψ : ℝ → E →L[ℝ] E')
    (P : E' →L[ℝ] E') (h : ℝ → E) (r : ℝ) : E :=
  Φ r ((∫ s in I ∩ Iio r, P (Ψ s (h s))) - ∫ s in I ∩ Ioi r, (1 - P) (Ψ s (h s)))

-- Retain the section instances in the original theorem signatures.
set_option linter.unusedSectionVars false in
/-- **Variation of constants.** If `Φ' = A Φ` at `r`, `Φ(r) Ψ(r) = 1`, `s ↦ Ψ(s) h(s)` is continuous
on `I`, a neighbourhood of `r`, and its `P`-part is integrable on `I` left of `r` and its
`(1 − P)`-part right of `r`, then `Y = variationOfConstants I Φ Ψ P h` has
`Y'(r) = A(r) Y(r) + h(r)`. -/
theorem hasDerivAt_variationOfConstants {I : Set ℝ} {Φ : ℝ → E' →L[ℝ] E} {Ψ : ℝ → E →L[ℝ] E'}
    {A : ℝ → E →L[ℝ] E} {P : E' →L[ℝ] E'} {h : ℝ → E} {r : ℝ} (hr : I ∈ 𝓝 r)
    (hΦ : HasDerivAt Φ ((A r).comp (Φ r)) r)
    (hΦΨ : (Φ r).comp (Ψ r) = ContinuousLinearMap.id ℝ E)
    (hΨh : ContinuousOn (fun s ↦ Ψ s (h s)) I)
    (hlo : IntegrableOn (fun s ↦ P (Ψ s (h s))) (I ∩ Iio r))
    (hhi : IntegrableOn (fun s ↦ (1 - P) (Ψ s (h s))) (I ∩ Ioi r)) :
    HasDerivAt (variationOfConstants I Φ Ψ P h)
      (A r (variationOfConstants I Φ Ψ P h r) + h r) r := by
  set f₁ : ℝ → E' := fun s ↦ P (Ψ s (h s))
  set f₂ : ℝ → E' := fun s ↦ (1 - P) (Ψ s (h s))
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp hr
  set ε := δ / 2 with hε
  have hε0 : 0 < ε := by positivity
  have hIcc : Icc (r - ε) (r + ε) ⊆ I := fun x hx ↦ hball (by
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith [hx.1, hx.2])
  have hc₁ : ContinuousOn f₁ (Icc (r - ε) (r + ε)) := (P.continuous.comp_continuousOn hΨh).mono hIcc
  have hc₂ : ContinuousOn f₂ (Icc (r - ε) (r + ε)) :=
    ((1 - P).continuous.comp_continuousOn hΨh).mono hIcc
  have hIoo : Ioo (r - ε) (r + ε) ∈ 𝓝 r := Ioo_mem_nhds (by linarith) (by linarith)
  have hcont₁ : ContinuousOn f₁ (Ioo (r - ε) (r + ε)) := hc₁.mono Ioo_subset_Icc_self
  have hcont₂ : ContinuousOn f₂ (Ioo (r - ε) (r + ε)) := hc₂.mono Ioo_subset_Icc_self
  have hG₁ : (fun ρ ↦ ∫ s in I ∩ Iio ρ, f₁ s) =ᶠ[𝓝 r]
      fun ρ ↦ (∫ s in I ∩ Iio (r - ε), f₁ s) + ∫ s in (r - ε)..ρ, f₁ s := by
    filter_upwards [hIoo] with ρ hρ
    have hU : I ∩ Iio ρ = (I ∩ Iio (r - ε)) ∪ Ico (r - ε) ρ := by
      ext x; simp only [mem_inter_iff, mem_Iio, mem_union, mem_Ico]
      constructor
      · rintro ⟨hx, hxρ⟩
        by_cases h' : x < r - ε
        · exact Or.inl ⟨hx, h'⟩
        · exact Or.inr ⟨not_lt.mp h', hxρ⟩
      · rintro (⟨hx, h'⟩ | ⟨h1, h2⟩)
        · exact ⟨hx, h'.trans hρ.1⟩
        · exact ⟨hIcc ⟨h1, by linarith [hρ.2]⟩, h2⟩
    rw [hU, setIntegral_union, intervalIntegral.integral_of_le (by linarith [hρ.1]),
      integral_Ico_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
    · exact disjoint_left.mpr fun x hx1 hx2 ↦ (not_lt.mpr hx2.1) hx1.2
    · exact measurableSet_Ico
    · exact hlo.mono_set (inter_subset_inter_right _ (Iio_subset_Iio (by linarith)))
    · exact (hc₁.integrableOn_Icc).mono_set (Ico_subset_Icc_self.trans
        (Icc_subset_Icc le_rfl (by linarith [hρ.2])))
  have hG₂ : (fun ρ ↦ ∫ s in I ∩ Ioi ρ, f₂ s) =ᶠ[𝓝 r]
      fun ρ ↦ (∫ s in I ∩ Ioi (r + ε), f₂ s) + ∫ s in ρ..(r + ε), f₂ s := by
    filter_upwards [hIoo] with ρ hρ
    have hU : I ∩ Ioi ρ = (I ∩ Ioi (r + ε)) ∪ Ioc ρ (r + ε) := by
      ext x; simp only [mem_inter_iff, mem_Ioi, mem_union, mem_Ioc]
      constructor
      · rintro ⟨hx, hxρ⟩
        by_cases h' : r + ε < x
        · exact Or.inl ⟨hx, h'⟩
        · exact Or.inr ⟨hxρ, not_lt.mp h'⟩
      · rintro (⟨hx, h'⟩ | ⟨h1, h2⟩)
        · exact ⟨hx, hρ.2.trans h'⟩
        · exact ⟨hIcc ⟨by linarith [hρ.1], h2⟩, h1⟩
    rw [hU, setIntegral_union, intervalIntegral.integral_of_le (by linarith [hρ.2])]
    · exact disjoint_left.mpr fun x hx1 hx2 ↦ (not_lt.mpr hx2.2) hx1.2
    · exact measurableSet_Ioc
    · exact hhi.mono_set (inter_subset_inter_right _ (Ioi_subset_Ioi (by linarith)))
    · exact (hc₂.integrableOn_Icc).mono_set (Ioc_subset_Icc_self.trans
        (Icc_subset_Icc (by linarith [hρ.1]) le_rfl))
  have hD₁ : HasDerivAt (fun ρ ↦ ∫ s in I ∩ Iio ρ, f₁ s) (f₁ r) r := by
    refine HasDerivAt.congr_of_eventuallyEq ?_ hG₁
    refine (intervalIntegral.integral_hasDerivAt_right ?_ ?_ ?_).const_add _
    · exact (hc₁.mono (Icc_subset_Icc le_rfl (by linarith))).intervalIntegrable_of_Icc
        (by linarith)
    · exact hcont₁.stronglyMeasurableAtFilter isOpen_Ioo r (mem_of_mem_nhds hIoo)
    · exact hcont₁.continuousAt hIoo
  have hD₂ : HasDerivAt (fun ρ ↦ ∫ s in I ∩ Ioi ρ, f₂ s) (-f₂ r) r := by
    refine HasDerivAt.congr_of_eventuallyEq ?_ hG₂
    refine (intervalIntegral.integral_hasDerivAt_left ?_ ?_ ?_).const_add _
    · exact (hc₂.mono (Icc_subset_Icc (by linarith) le_rfl)).intervalIntegrable_of_Icc
        (by linarith)
    · exact hcont₂.stronglyMeasurableAtFilter isOpen_Ioo r (mem_of_mem_nhds hIoo)
    · exact hcont₂.continuousAt hIoo
  have hG := hD₁.sub hD₂
  have hY := HasDerivAt.clm_apply hΦ hG
  have hsum : f₁ r - -f₂ r = Ψ r (h r) := by
    simp [f₁, f₂]
  have hh : Φ r (Ψ r (h r)) = h r := by
    simpa using congrArg (fun L ↦ L (h r)) hΦΨ
  rwa [hsum, hh] at hY

/-- The split kernel of variation of constants with projection `P` and perturbation `B`:
`Φ(r) P Ψ(s) B(s)` for `s < r` and `−Φ(r) (1 − P) Ψ(s) B(s)` for `s ≥ r`. -/
noncomputable def splitKernel (Φ : ℝ → E' →L[ℝ] E) (Ψ : ℝ → E →L[ℝ] E') (P : E' →L[ℝ] E')
    (B : ℝ → E →L[ℝ] E) (r s : ℝ) : E →L[ℝ] E :=
  if s < r then (Φ r).comp (P.comp ((Ψ s).comp (B s)))
  else -(Φ r).comp ((1 - P).comp ((Ψ s).comp (B s)))

/-- The integral of the split kernel against `u` is the variation-of-constants integral of the
forcing `B u`. -/
theorem integral_splitKernel_apply {I : Set ℝ} (hI : MeasurableSet I) {Φ : ℝ → E' →L[ℝ] E}
    {Ψ : ℝ → E →L[ℝ] E'} {P : E' →L[ℝ] E'} {B : ℝ → E →L[ℝ] E} {u : ℝ → E} {r : ℝ}
    (hlo : IntegrableOn (fun s ↦ P (Ψ s (B s (u s)))) (I ∩ Iio r))
    (hhi : IntegrableOn (fun s ↦ (1 - P) (Ψ s (B s (u s)))) (I ∩ Ioi r)) :
    ∫ s in I, splitKernel Φ Ψ P B r s (u s) =
      variationOfConstants I Φ Ψ P (fun s ↦ B s (u s)) r := by
  have hIci : (I ∩ Ici r : Set ℝ) =ᵐ[volume] (I ∩ Ioi r : Set ℝ) := by
    refine (ae_eq_refl I).inter ?_
    exact Ioi_ae_eq_Ici.symm
  have hhi' : IntegrableOn (fun s ↦ (1 - P) (Ψ s (B s (u s)))) (I ∩ Ici r) :=
    hhi.congr_set_ae hIci
  have h1 : ∫ s in I ∩ Iio r, splitKernel Φ Ψ P B r s (u s) =
      Φ r (∫ s in I ∩ Iio r, P (Ψ s (B s (u s)))) := by
    rw [← (Φ r).integral_comp_comm hlo]
    refine setIntegral_congr_fun (hI.inter measurableSet_Iio) fun s hs ↦ ?_
    simp [splitKernel, mem_Iio.mp hs.2]
  have h2 : ∫ s in I ∩ Ici r, splitKernel Φ Ψ P B r s (u s) =
      -Φ r (∫ s in I ∩ Ioi r, (1 - P) (Ψ s (B s (u s)))) := by
    rw [← (Φ r).integral_comp_comm hhi, ← integral_neg, setIntegral_congr_set hIci.symm]
    refine setIntegral_congr_fun (hI.inter measurableSet_Ici) fun s hs ↦ ?_
    simp only [splitKernel, not_lt.mpr (mem_Ici.mp hs.2), if_false]
    rfl
  have hi1 : IntegrableOn (fun s ↦ splitKernel Φ Ψ P B r s (u s)) (I ∩ Iio r) := by
    refine ((Φ r).integrable_comp hlo).congr ?_
    refine (ae_restrict_iff' (hI.inter measurableSet_Iio)).mpr (Eventually.of_forall fun s hs ↦ ?_)
    simp [splitKernel, mem_Iio.mp hs.2]
  have hi2 : IntegrableOn (fun s ↦ splitKernel Φ Ψ P B r s (u s)) (I ∩ Ici r) := by
    refine ((Φ r).integrable_comp hhi').neg.congr ?_
    refine (ae_restrict_iff' (hI.inter measurableSet_Ici)).mpr (Eventually.of_forall fun s hs ↦ ?_)
    simp only [splitKernel, not_lt.mpr (mem_Ici.mp hs.2), if_false]
    rfl
  have hU : I = (I ∩ Iio r) ∪ (I ∩ Ici r) := by
    rw [← inter_union_distrib_left, Iio_union_Ici, inter_univ]
  rw [hU, setIntegral_union _ (hI.inter measurableSet_Ici) hi1 hi2, ← hU, h1, h2,
    variationOfConstants, map_sub]
  · abel
  · exact disjoint_left.mpr fun s hs1 hs2 ↦ (not_lt.mpr (mem_Ici.mp hs2.2)) (mem_Iio.mp hs1.2)

/-- **From the integral equation to the ODE.** Let `u = g + ∫_I K(·, s) u(s) ds` on `I` with the
split kernel `K` (for instance from blueprint M2 (b), (c)), the integrals converging absolutely.
If `I` is a neighbourhood of `r`, `Ψ` is a left inverse of `Φ` on `I` and a right inverse at `r`,
`Φ' = A Φ` and `g' = A g + g₀` at `r`, and `Ψ, B, u` are continuous on `I`, then
`u'(r) = A(r) u(r) + B(r) u(r) + g₀`. -/
theorem hasDerivAt_of_eq_add_integral_splitKernel {I : Set ℝ} (hI : MeasurableSet I)
    {Φ : ℝ → E' →L[ℝ] E} {Ψ : ℝ → E →L[ℝ] E'} {A B : ℝ → E →L[ℝ] E} {P : E' →L[ℝ] E'}
    {g u : ℝ → E} {g₀ : E} {r : ℝ} (hr : I ∈ 𝓝 r)
    (heq : ∀ ρ ∈ I, u ρ = g ρ + ∫ s in I, splitKernel Φ Ψ P B ρ s (u s))
    (hint : ∀ ρ ∈ I, IntegrableOn (fun s ↦ splitKernel Φ Ψ P B ρ s (u s)) I)
    (hΨΦ : ∀ ρ ∈ I, (Ψ ρ).comp (Φ ρ) = ContinuousLinearMap.id ℝ E')
    (hg : HasDerivAt g (A r (g r) + g₀) r)
    (hΦ : HasDerivAt Φ ((A r).comp (Φ r)) r)
    (hΦΨ : (Φ r).comp (Ψ r) = ContinuousLinearMap.id ℝ E)
    (hΨ : ContinuousOn Ψ I) (hB : ContinuousOn B I) (hu : ContinuousOn u I) :
    HasDerivAt u (A r (u r) + B r (u r) + g₀) r := by
  have hmeas : ∀ ρ ∈ I, IntegrableOn (fun s ↦ P (Ψ s (B s (u s)))) (I ∩ Iio ρ) ∧
      IntegrableOn (fun s ↦ (1 - P) (Ψ s (B s (u s)))) (I ∩ Ioi ρ) := by
    intro ρ hρ
    have hΨK : IntegrableOn (fun s ↦ Ψ ρ (splitKernel Φ Ψ P B ρ s (u s))) I :=
      (Ψ ρ).integrable_comp (hint ρ hρ)
    constructor
    · refine (hΨK.mono_set inter_subset_left).congr ?_
      refine (ae_restrict_iff' (hI.inter measurableSet_Iio)).mpr (.of_forall fun s hs ↦ ?_)
      have := congrArg (fun L ↦ L (P (Ψ s (B s (u s))))) (hΨΦ ρ hρ)
      simpa [splitKernel, mem_Iio.mp hs.2] using this
    · refine (hΨK.mono_set inter_subset_left).neg.congr ?_
      refine (ae_restrict_iff' (hI.inter measurableSet_Ioi)).mpr (.of_forall fun s hs ↦ ?_)
      have := congrArg (fun L ↦ L ((1 - P) (Ψ s (B s (u s))))) (hΨΦ ρ hρ)
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at this
      show -(Ψ ρ (splitKernel Φ Ψ P B ρ s (u s))) = _
      rw [splitKernel, if_neg (not_lt.mpr (mem_Ioi.mp hs.2).le)]
      simp only [neg_apply, ContinuousLinearMap.comp_apply, map_neg, neg_neg, this]
  have hev : u =ᶠ[𝓝 r] fun ρ ↦ g ρ + variationOfConstants I Φ Ψ P (fun s ↦ B s (u s)) ρ := by
    filter_upwards [hr] with ρ hρ
    rw [heq ρ hρ, integral_splitKernel_apply hI (hmeas ρ hρ).1 (hmeas ρ hρ).2]
  have hc : ContinuousOn (fun s ↦ Ψ s (B s (u s))) I :=
    hΨ.clm_apply (hB.clm_apply hu)
  obtain ⟨hlo, hhi⟩ := hmeas r (mem_of_mem_nhds hr)
  have hV := hasDerivAt_variationOfConstants hr hΦ hΦΨ hc hlo hhi
  refine (hg.add hV).congr_of_eventuallyEq hev |>.congr_deriv ?_
  rw [hev.eq_of_nhds]
  simp only [map_add]
  abel

set_option linter.unusedSectionVars false in
/-- Measurability of the split kernel, as required by blueprint M2 (b). -/
theorem aestronglyMeasurable_splitKernel {I : Set ℝ} (hI : MeasurableSet I)
    {Φ : ℝ → E' →L[ℝ] E} {Ψ : ℝ → E →L[ℝ] E'} {P : E' →L[ℝ] E'} {B : ℝ → E →L[ℝ] E}
    (hΦ : ContinuousOn Φ I) (hΨ : ContinuousOn Ψ I) (hB : ContinuousOn B I) :
    AEStronglyMeasurable (Function.uncurry (splitKernel Φ Ψ P B))
        ((volume.restrict I).prod (volume.restrict I)) ∧
      ∀ r, AEStronglyMeasurable (splitKernel Φ Ψ P B r) (volume.restrict I) := by
  classical
  have hΨB : ContinuousOn (fun s ↦ (Ψ s).comp (B s)) I := hΨ.clm_comp hB
  refine ⟨?_, fun r ↦ ?_⟩
  · rw [Measure.prod_restrict]
    set S : Set (ℝ × ℝ) := {p | p.2 < p.1}
    have hS : MeasurableSet S := measurableSet_lt measurable_snd measurable_fst
    have heq : Function.uncurry (splitKernel Φ Ψ P B) = S.piecewise
        (fun p ↦ (Φ p.1).comp (P.comp ((Ψ p.2).comp (B p.2))))
        (fun p ↦ -(Φ p.1).comp ((1 - P).comp ((Ψ p.2).comp (B p.2)))) := by
      ext1 p; simp only [Function.uncurry, splitKernel, Set.piecewise, S, Set.mem_ofPred_eq]
    have hII : MeasurableSet (I ×ˢ I) := hI.prod hI
    have hc1 : ContinuousOn (fun p : ℝ × ℝ ↦ (Φ p.1).comp (P.comp ((Ψ p.2).comp (B p.2))))
        (I ×ˢ I) :=
      (hΦ.comp continuousOn_fst (fun p hp ↦ hp.1)).clm_comp
        (continuousOn_const.clm_comp (hΨB.comp continuousOn_snd (fun p hp ↦ hp.2)))
    have hc2 : ContinuousOn (fun p : ℝ × ℝ ↦ -(Φ p.1).comp ((1 - P).comp ((Ψ p.2).comp (B p.2))))
        (I ×ˢ I) :=
      ((hΦ.comp continuousOn_fst (fun p hp ↦ hp.1)).clm_comp
        (continuousOn_const.clm_comp (hΨB.comp continuousOn_snd (fun p hp ↦ hp.2)))).neg
    rw [heq]
    refine AEStronglyMeasurable.piecewise hS ?_ ?_
    · rw [Measure.restrict_restrict hS]
      exact (hc1.mono inter_subset_right).aestronglyMeasurable (hS.inter hII)
    · rw [Measure.restrict_restrict hS.compl]
      exact (hc2.mono inter_subset_right).aestronglyMeasurable (hS.compl.inter hII)
  · have h1 : ContinuousOn (fun s ↦ (Φ r).comp (P.comp ((Ψ s).comp (B s)))) I :=
      continuousOn_const.clm_comp (continuousOn_const.clm_comp hΨB)
    have h2 : ContinuousOn (fun s ↦ -(Φ r).comp ((1 - P).comp ((Ψ s).comp (B s)))) I :=
      (continuousOn_const.clm_comp (continuousOn_const.clm_comp hΨB)).neg
    have hm := AEStronglyMeasurable.piecewise (s := Iio r) measurableSet_Iio
      (μ := volume.restrict I) (h1.aestronglyMeasurable hI).restrict
      (h2.aestronglyMeasurable hI).restrict
    have heq : splitKernel Φ Ψ P B r = (Iio r).piecewise
        (fun s ↦ (Φ r).comp (P.comp ((Ψ s).comp (B s))))
        (fun s ↦ -(Φ r).comp ((1 - P).comp ((Ψ s).comp (B s)))) := by
      funext s
      simp only [splitKernel, Set.piecewise, mem_Iio]
    rw [heq]; exact hm

set_option linter.unusedSectionVars false in
/-- Continuity of the split kernel in `r`, off the diagonal, in the form of hypothesis `hKc` of
blueprint M2 (c). -/
theorem ae_continuousWithinAt_splitKernel {I : Set ℝ} {Φ : ℝ → E' →L[ℝ] E}
    {Ψ : ℝ → E →L[ℝ] E'} {P : E' →L[ℝ] E'} {B : ℝ → E →L[ℝ] E} (hΦ : ContinuousOn Φ I) :
    ∀ r₀ ∈ I, ∀ᵐ s ∂(volume.restrict I),
      ContinuousWithinAt (fun r ↦ splitKernel Φ Ψ P B r s) I r₀ := by
  intro r₀ hr₀
  filter_upwards [ae_restrict_of_ae (volume.ae_ne r₀)] with s hs
  rcases hs.lt_or_gt with h | h
  · have : (fun r ↦ splitKernel Φ Ψ P B r s) =ᶠ[𝓝 r₀]
        fun r ↦ (Φ r).comp (P.comp ((Ψ s).comp (B s))) := by
      filter_upwards [Ioi_mem_nhds h] with r hr
      simp [splitKernel, mem_Ioi.mp hr]
    exact ((hΦ r₀ hr₀).clm_comp continuousWithinAt_const).congr_of_eventuallyEq
      (nhdsWithin_le_nhds this) (by simp [splitKernel, h])
  · have : (fun r ↦ splitKernel Φ Ψ P B r s) =ᶠ[𝓝 r₀]
        fun r ↦ -(Φ r).comp ((1 - P).comp ((Ψ s).comp (B s))) := by
      filter_upwards [Iio_mem_nhds h] with r hr
      simp [splitKernel, not_lt.mpr (mem_Iio.mp hr).le]
    exact ((hΦ r₀ hr₀).clm_comp continuousWithinAt_const).neg.congr_of_eventuallyEq
      (nhdsWithin_le_nhds this) (by simp [splitKernel, not_lt.mpr h.le])

set_option linter.unusedSectionVars false in
/-- **Transport of the split kernel.** If `r` and `ρ` lie on the same side of `s` and
`Ψ(ρ) Φ(ρ) = 1`, then `K(r, s) = Φ(r) Ψ(ρ) K(ρ, s)`. With a bound on `K(ρ, ·)` at a fixed `ρ` and
continuity of `Φ`, this gives the domination hypothesis `hKd` of blueprint M2 (c). -/
theorem splitKernel_eq_comp {Φ : ℝ → E' →L[ℝ] E} {Ψ : ℝ → E →L[ℝ] E'} {P : E' →L[ℝ] E'}
    {B : ℝ → E →L[ℝ] E} {r ρ s : ℝ} (hrs : s < r ↔ s < ρ)
    (hΨΦ : (Ψ ρ).comp (Φ ρ) = ContinuousLinearMap.id ℝ E') :
    splitKernel Φ Ψ P B r s = ((Φ r).comp (Ψ ρ)).comp (splitKernel Φ Ψ P B ρ s) := by
  have he (v : E') : Ψ ρ (Φ ρ v) = v := by
    simpa only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] using
      DFunLike.congr_fun hΨΦ v
  ext x
  by_cases h : s < r
  · simp [splitKernel, h, hrs.mp h, he]
  · have h' : ¬ s < ρ := fun hρ ↦ h (hrs.mpr hρ)
    simp [splitKernel, h, h', he]

/-- The operator `(ι → ℝ) →L E`, `c ↦ ∑ i, c i • y i r`, whose columns are the vectors `y i r`. -/
noncomputable def columnsCLM {ι : Type*} [Fintype ι] [DecidableEq ι] (y : ι → ℝ → E) (r : ℝ) :
    (ι → ℝ) →L[ℝ] E :=
  (ContinuousLinearEquiv.piRing (𝕜 := ℝ) (E := E) ι).symm fun i ↦ y i r

set_option linter.unusedSectionVars false in
/-- The operator `columnsCLM y r` maps `c` to `∑ i, c i • y i r`. -/
theorem columnsCLM_apply {ι : Type*} [Fintype ι] [DecidableEq ι] (y : ι → ℝ → E) (r : ℝ)
    (c : ι → ℝ) : columnsCLM y r c = ∑ i, c i • y i r :=
  LinearEquiv.piRing_symm_apply (S := ℝ) (fun i ↦ y i r) c

/-- If every column solves `y' = A y` at `r`, then `Φ = columnsCLM y` solves `Φ' = A Φ` at `r`. -/
theorem hasDerivAt_columnsCLM {ι : Type*} [Fintype ι] [DecidableEq ι] {y : ι → ℝ → E}
    {A : ℝ → E →L[ℝ] E} {r : ℝ} (hy : ∀ i, HasDerivAt (y i) (A r (y i r)) r) :
    HasDerivAt (columnsCLM y) ((A r).comp (columnsCLM y r)) r := by
  let e := (ContinuousLinearEquiv.piRing (𝕜 := ℝ) (E := E) ι).symm
  have hd : HasDerivAt (fun t i ↦ y i t) (fun i ↦ A r (y i r)) r := hasDerivAt_pi.mpr hy
  have h := e.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt r hd
  refine h.congr_deriv ?_
  change columnsCLM (fun i t ↦ A r (y i t)) r = (A r).comp (columnsCLM y r)
  ext c
  simp only [columnsCLM_apply, ContinuousLinearMap.comp_apply, map_sum, map_smul]

set_option linter.unusedSectionVars false in
/-- Continuous columns give a continuous operator family. -/
theorem continuousOn_columnsCLM {ι : Type*} [Fintype ι] [DecidableEq ι] {y : ι → ℝ → E}
    {I : Set ℝ} (hy : ∀ i, ContinuousOn (y i) I) : ContinuousOn (columnsCLM y) I := by
  exact (ContinuousLinearEquiv.piRing (𝕜 := ℝ) (E := E) ι).symm.continuous.comp_continuousOn
    (continuousOn_pi.2 hy)

/-- Linearly independent columns, as many as the dimension of `E`, give an invertible operator. -/
theorem isInvertible_columnsCLM [FiniteDimensional ℝ E] {ι : Type*} [Fintype ι] [DecidableEq ι]
    {y : ι → ℝ → E} {r : ℝ} (hli : LinearIndependent ℝ fun i ↦ y i r)
    (hcard : Fintype.card ι = Module.finrank ℝ E) : (columnsCLM y r).IsInvertible := by
  let L := columnsCLM y r
  have hi : Function.Injective L := by
    intro c d h
    apply (linearIndependent_iff_injective_fintypeLinearCombination.mp hli)
    simpa only [Fintype.linearCombination_apply, ← columnsCLM_apply] using h
  have he : Module.finrank ℝ (ι → ℝ) = Module.finrank ℝ E :=
    (Module.finrank_fintype_fun_eq_card ℝ).trans hcard
  let e := (L.toLinearMap.linearEquivOfInjective hi he).toContinuousLinearEquiv
  exact ⟨e, by ext c; rfl⟩

set_option linter.unusedSectionVars false in
/-- The pointwise inverse of a continuous family of invertible operators is continuous. Its
values are two-sided inverses (`ContinuousLinearMap.IsInvertible.self_comp_inverse`,
`ContinuousLinearMap.IsInvertible.inverse_comp_self`). -/
theorem continuousOn_inverse {I : Set ℝ} {Φ : ℝ → E' →L[ℝ] E} (hΦ : ContinuousOn Φ I)
    (hinv : ∀ r ∈ I, (Φ r).IsInvertible) : ContinuousOn (fun r ↦ (Φ r).inverse) I := by
  intro r hr
  have hi := ((hinv r hr).contDiffAt_map_inverse (n := 0)).continuousAt
  exact hi.comp_continuousWithinAt (hΦ r hr)
