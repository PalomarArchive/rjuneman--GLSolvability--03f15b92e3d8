/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GLSolvability.Preliminaries.Analysis.ODE.Linear
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.Normed.Operator.Prod

/-!
# Second-order linear ODEs on an open interval

Node M1 of `BLUEPRINT.md` (second part): the reduction of second-order linear systems
`u'' + B(t) u' + C(t) u = f(t)` to first-order systems on `E × E`. Let `I` be an open interval,
`E` a Banach space, and `B, C : ℝ → E →L[ℝ] E`, `f : ℝ → E` continuous on `I`. Then for every
`t₀ ∈ I` and `u₀, u₁ : E` there is a solution on all of `I` with `u(t₀) = u₀`, `u'(t₀) = u₁`, and
two solutions with the same data at one point agree on `I`.

A solution is a pair `(u, u')` with `u` having derivative `u'` and `u'` having derivative
`f - B u' - C u` at every point of `I`.

## Main results

* `exists_secondOrder_linearODE`
* `eqOn_of_secondOrder_linearODE`
-/

@[expose] public section

open Set

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

open ContinuousLinearMap in
private def secondOrderSystem (B C : ℝ → E →L[ℝ] E) (t : ℝ) :
    (E × E) →L[ℝ] E × E :=
  (snd ℝ E E).prod (-((B t).comp (snd ℝ E E)) - (C t).comp (fst ℝ E E))

open ContinuousLinearMap in
private theorem continuousOn_secondOrderSystem {I : Set ℝ} {B C : ℝ → E →L[ℝ] E}
    (hB : ContinuousOn B I) (hC : ContinuousOn C I) :
    ContinuousOn (secondOrderSystem B C) I :=
  (prodₗᵢ ℝ).continuous.comp_continuousOn
    (continuousOn_const.prodMk
      ((hB.clm_comp (f := fun _ => snd ℝ E E) continuousOn_const).neg.sub
        (hC.clm_comp (f := fun _ => fst ℝ E E) continuousOn_const)))

private theorem secondOrderSystem_add (B C : ℝ → E →L[ℝ] E) (t : ℝ)
    (p : E × E) (z : E) :
    secondOrderSystem B C t p + (0, z) = (p.2, z - B t p.2 - C t p.1) := by
  apply Prod.ext
  · simp [secondOrderSystem]
  · simp [secondOrderSystem]
    abel

/-- **Global existence for second-order linear ODEs** (blueprint M1). If `B`, `C` and `f` are
continuous on the open interval `I`, then for every `t₀ ∈ I` and `u₀, u₁ : E` there are `u`, `u'`
with `u(t₀) = u₀`, `u'(t₀) = u₁`, `u' = (u)'` and `(u')' = f - B u' - C u` on `I`. -/
theorem exists_secondOrder_linearODE [CompleteSpace E] {I : Set ℝ} (hI : IsOpen I)
    (hIc : I.OrdConnected) {B C : ℝ → E →L[ℝ] E} {f : ℝ → E} (hB : ContinuousOn B I)
    (hC : ContinuousOn C I) (hf : ContinuousOn f I) {t₀ : ℝ} (ht₀ : t₀ ∈ I) (u₀ u₁ : E) :
    ∃ u u' : ℝ → E, u t₀ = u₀ ∧ u' t₀ = u₁ ∧
      ∀ t ∈ I, HasDerivAt u (u' t) t ∧ HasDerivAt u' (f t - B t (u' t) - C t (u t)) t := by
  have hf' : ContinuousOn (fun t => ((0 : E), f t)) I := continuousOn_const.prodMk hf
  obtain ⟨U, hU₀, hU⟩ :=
    exists_hasDerivAt_linearODE hI hIc (continuousOn_secondOrderSystem hB hC)
      hf' ht₀ (u₀, u₁)
  refine ⟨fun t => (U t).1, fun t => (U t).2, congrArg Prod.fst hU₀, congrArg Prod.snd hU₀, ?_⟩
  intro t ht
  have hd := hU t ht
  rw [secondOrderSystem_add] at hd
  exact ⟨(ContinuousLinearMap.fst ℝ E E).hasFDerivAt.comp_hasDerivAt t hd,
    (ContinuousLinearMap.snd ℝ E E).hasFDerivAt.comp_hasDerivAt t hd⟩

/-- **Uniqueness for second-order linear ODEs** (blueprint M1). Two solutions of
`u'' + B u' + C u = f` on the open interval `I`, with `B` and `C` continuous on `I`, that have the
same value and derivative at one point of `I` agree on `I`. -/
theorem eqOn_of_secondOrder_linearODE {I : Set ℝ} (hI : IsOpen I) (hIc : I.OrdConnected)
    {B C : ℝ → E →L[ℝ] E} {f : ℝ → E} (hB : ContinuousOn B I) (hC : ContinuousOn C I)
    {u u' v v' : ℝ → E} {t₀ : ℝ} (ht₀ : t₀ ∈ I)
    (hu : ∀ t ∈ I, HasDerivAt u (u' t) t ∧ HasDerivAt u' (f t - B t (u' t) - C t (u t)) t)
    (hv : ∀ t ∈ I, HasDerivAt v (v' t) t ∧ HasDerivAt v' (f t - B t (v' t) - C t (v t)) t)
    (h₀ : u t₀ = v t₀) (h₁ : u' t₀ = v' t₀) :
    EqOn u v I := by
  have hstate {w w' : ℝ → E}
      (hw : ∀ t ∈ I, HasDerivAt w (w' t) t ∧ HasDerivAt w' (f t - B t (w' t) - C t (w t)) t)
      (t : ℝ) (ht : t ∈ I) :
      HasDerivAt (fun s => (w s, w' s)) (secondOrderSystem B C t (w t, w' t) + (0, f t)) t := by
    rw [secondOrderSystem_add]
    exact HasDerivAt.prodMk (hw t ht).1 (hw t ht).2
  have h := eqOn_of_hasDerivAt_linearODE hI hIc (continuousOn_secondOrderSystem hB hC)
    ht₀ (hstate hu) (hstate hv) (Prod.ext h₀ h₁)
  exact fun _ ht => congrArg Prod.fst (h ht)
