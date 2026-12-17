/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GLSolvability.Infra.Fourier.Lift
public import GLSolvability.Infra.Profile.Estimates
public import GLSolvability.Preliminaries.Analysis.ODE.LinearSolutionSpace

/-!
# Global theory of the mode systems

Node K1 of `BLUEPRINT.md`. The mode-`k` system with sign `σ` ((1.23) of the paper, blueprint
convention 4) is `Q_{k,σ} u = u'' + (1/r + 2w'/w) u' − r⁻² M_{k,σ} u = f` with
`M_{k,σ} = modeCoupling k σ (w² r²) = [[k², 2σk], [2σk, k² + 2w²r²]]`. `IsModeSolution` states it
in the first-order form of M1 and F4 (so it unfolds to the hypothesis of
`linearizedOp_iW_modeLift`). Mode `0` is `k = 0` (then `σ` plays no role and the system splits
into the two scalar mode-`0` equations (1.25)–(1.26)).

On an open interval `I ⊆ (0, ∞)` with `f` continuous on `I`, solutions exist on all of `I` for any
data at `r₀ ∈ I`, are unique given the data, are `C²`, and the homogeneous solutions form a
4-dimensional space (M1; the coefficients are continuous by V12).

## Main definitions

* `GLSolvability.IsModeSolution w k σ I f u u'`

## Main results

* `GLSolvability.IsVortexProfile.exists_isModeSolution`
* `GLSolvability.IsVortexProfile.isModeSolution_unique`
* `GLSolvability.IsModeSolution.contDiffOn`
* `GLSolvability.IsVortexProfile.exists_eqOn_sum_of_isModeSolution`
* `GLSolvability.IsModeSolution.hasDerivAt_weight_smul`
* `GLSolvability.IsVortexProfile.exists_isModeSolution_extend`
* `GLSolvability.IsVortexProfile.exists_modeBasis`
* `GLSolvability.IsModeSolution.add`, `GLSolvability.IsModeSolution.smul`,
  `GLSolvability.IsModeSolution.sub`, `GLSolvability.IsModeSolution.mono`
-/

@[expose] public section

open Set Filter Topology

namespace GLSolvability

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

/-- `u`, with derivative `u'`, solves the mode-`k` system with sign `σ`
`u'' + (1/r + 2w'/w) u' − r⁻² M_{k,σ} u = f` on `I` ((1.23) of the paper), where
`M_{k,σ} = modeCoupling k σ (w² r²)`. Type 1 is `σ = 1`, type 2 is `σ = −1`, mode `0` is `k = 0`. -/
def IsModeSolution (w : ℝ → ℝ) (k : ℕ) (σ : ℝ) (I : Set ℝ) (f u u' : ℝ → ℝ²) : Prop :=
  ∀ r ∈ I, HasDerivAt u (u' r) r ∧ HasDerivAt u' (f r - (r⁻¹ + 2 * (deriv w r / w r)) • u' r +
    (r ^ 2)⁻¹ • modeCoupling k σ (w r ^ 2 * r ^ 2) (u r)) r

variable {w : ℝ → ℝ} {k : ℕ} {σ : ℝ} {I J : Set ℝ} {f g u u' v v' : ℝ → ℝ²}

/-- The zero function solves the homogeneous system. -/
theorem IsModeSolution.zero : IsModeSolution w k σ I 0 0 0 := by
  intro r _
  refine ⟨hasDerivAt_const r (0 : ℝ²), ?_⟩
  simp

/-- Solutions restrict to subsets. -/
theorem IsModeSolution.mono (hu : IsModeSolution w k σ I f u u') (hJ : J ⊆ I) :
    IsModeSolution w k σ J f u u' :=
  fun r hr ↦ hu r (hJ hr)

/-- The sum of solutions solves the system with the sum of the right-hand sides. -/
theorem IsModeSolution.add (hu : IsModeSolution w k σ I f u u')
    (hv : IsModeSolution w k σ I g v v') : IsModeSolution w k σ I (f + g) (u + v) (u' + v') := by
  intro r hr
  obtain ⟨hu₁, hu₂⟩ := hu r hr
  obtain ⟨hv₁, hv₂⟩ := hv r hr
  refine ⟨hu₁.add hv₁, (hu₂.add hv₂).congr_deriv ?_⟩
  simp only [Pi.add_apply, map_add, smul_add]
  abel

/-- The difference of solutions solves the system with the difference of the right-hand
sides. -/
theorem IsModeSolution.sub (hu : IsModeSolution w k σ I f u u')
    (hv : IsModeSolution w k σ I g v v') : IsModeSolution w k σ I (f - g) (u - v) (u' - v') := by
  intro r hr
  obtain ⟨hu₁, hu₂⟩ := hu r hr
  obtain ⟨hv₁, hv₂⟩ := hv r hr
  refine ⟨hu₁.sub hv₁, (hu₂.sub hv₂).congr_deriv ?_⟩
  simp only [Pi.sub_apply, map_sub, smul_sub]
  abel

/-- A real multiple of a solution solves the system with the multiple of the right-hand side. -/
theorem IsModeSolution.smul (c : ℝ) (hu : IsModeSolution w k σ I f u u') :
    IsModeSolution w k σ I (c • f) (c • u) (c • u') := by
  intro r hr
  obtain ⟨hu₁, hu₂⟩ := hu r hr
  refine ⟨hu₁.const_smul c, (hu₂.const_smul c).congr_deriv ?_⟩
  simp only [Pi.smul_apply, map_smul, smul_add, smul_sub, smul_comm c]

/-- A solution for the right-hand side `f` is one for any `g` equal to `f` on `I`. -/
theorem IsModeSolution.congr_forcing (hu : IsModeSolution w k σ I f u u') (hfg : EqOn f g I) :
    IsModeSolution w k σ I g u u' := by
  intro r hr
  obtain ⟨h1, h2⟩ := hu r hr
  exact ⟨h1, by rwa [hfg hr] at h2⟩

private theorem modeCoupling_eq_add_smul' (k : ℕ) (σ m : ℝ) :
    modeCoupling k σ m = modeCoupling k σ 0 + m • modeCoupling 0 0 1 := by
  refine ContinuousLinearMap.ext fun v ↦ ?_
  ext i
  fin_cases i
  · simp [modeCoupling_apply]
  · simp [modeCoupling_apply]; ring

/-- The first-order coefficient `B r = (1/r + 2w'/w) id` of M1's form. -/
private noncomputable def coefB (w : ℝ → ℝ) (r : ℝ) : ℝ² →L[ℝ] ℝ² :=
  (r⁻¹ + 2 * (deriv w r / w r)) • ContinuousLinearMap.id ℝ ℝ²

/-- The zero-order coefficient `C r = −r⁻² M_{k,σ}(r)` of M1's form. -/
private noncomputable def coefC (w : ℝ → ℝ) (k : ℕ) (σ r : ℝ) : ℝ² →L[ℝ] ℝ² :=
  -(r ^ 2)⁻¹ • modeCoupling k σ (w r ^ 2 * r ^ 2)

private theorem continuousOn_coefB (hw : IsVortexProfile w) (hI₀ : I ⊆ Ioi 0) :
    ContinuousOn (coefB w) I := by
  have hne : ∀ r ∈ I, r ≠ 0 := fun r hr ↦ (hI₀ hr).ne'
  exact ((continuousOn_inv₀.mono hne).add
    (continuousOn_const.mul (hw.contDiffOn_logDeriv.continuousOn.mono hI₀))).smul
    continuousOn_const

private theorem continuousOn_coefC (hw : IsVortexProfile w) (k : ℕ) (σ : ℝ) (hI₀ : I ⊆ Ioi 0) :
    ContinuousOn (coefC w k σ) I := by
  have hne : ∀ r ∈ I, r ≠ 0 := fun r hr ↦ (hI₀ hr).ne'
  have hwI : ContinuousOn w I := hw.contDiffOn.continuousOn.mono hI₀
  have hM : ContinuousOn (fun r ↦ modeCoupling k σ (w r ^ 2 * r ^ 2)) I := by
    have he : (fun r ↦ modeCoupling k σ (w r ^ 2 * r ^ 2)) =
        fun r ↦ modeCoupling k σ 0 + (w r ^ 2 * r ^ 2) • modeCoupling 0 0 1 :=
      funext fun r ↦ modeCoupling_eq_add_smul' k σ _
    rw [he]
    exact continuousOn_const.add (((hwI.pow 2).mul (continuousOn_pow 2)).smul continuousOn_const)
  exact (((continuousOn_pow 2).inv₀ fun r hr ↦ pow_ne_zero 2 (hne r hr)).neg).smul hM

private theorem isModeSolution_iff :
    IsModeSolution w k σ I f u u' ↔ ∀ r ∈ I, HasDerivAt u (u' r) r ∧
      HasDerivAt u' (f r - coefB w r (u' r) - coefC w k σ r (u r)) r := by
  have h (r : ℝ) : f r - coefB w r (u' r) - coefC w k σ r (u r) =
      f r - (r⁻¹ + 2 * (deriv w r / w r)) • u' r +
        (r ^ 2)⁻¹ • modeCoupling k σ (w r ^ 2 * r ^ 2) (u r) := by
    simp only [coefB, coefC, _root_.smul_apply, ContinuousLinearMap.id_apply,
      neg_smul, sub_neg_eq_add]
  simp only [IsModeSolution, h]

private theorem homogeneous (hu : IsModeSolution w k σ I 0 u u') :
    ∀ r ∈ I, HasDerivAt u (u' r) r ∧
      HasDerivAt u' (-coefB w r (u' r) - coefC w k σ r (u r)) r := by
  simpa only [Pi.zero_apply, zero_sub] using isModeSolution_iff.mp hu

/-- On an open set, functions with derivatives `u'`, `v'` that agree have `u' = v'`. -/
private theorem eqOn_deriv_of_eqOn (hI : IsOpen I) {u v u' v' : ℝ → ℝ²}
    (hu : ∀ r ∈ I, HasDerivAt u (u' r) r) (hv : ∀ r ∈ I, HasDerivAt v (v' r) r)
    (h : EqOn u v I) : EqOn u' v' I := by
  intro r hr
  have hev : u =ᶠ[𝓝 r] v := Filter.eventually_of_mem (hI.mem_nhds hr) h
  exact ((hu r hr).congr_of_eventuallyEq hev.symm).unique (hv r hr)

/-- **Global existence** (blueprint K1): on an open interval `I ⊆ (0, ∞)` with `f` continuous on
`I`, the mode system has a solution on all of `I` with any data `(u, u')(r₀) = (a, b)`. -/
theorem IsVortexProfile.exists_isModeSolution (hw : IsVortexProfile w) (k : ℕ) (σ : ℝ)
    (hI : IsOpen I) (hIc : I.OrdConnected) (hI₀ : I ⊆ Ioi 0) (hf : ContinuousOn f I) {r₀ : ℝ}
    (hr₀ : r₀ ∈ I) (a b : ℝ²) :
    ∃ u u' : ℝ → ℝ², u r₀ = a ∧ u' r₀ = b ∧ IsModeSolution w k σ I f u u' := by
  obtain ⟨u, u', h₀, h₁, hu⟩ := exists_secondOrder_linearODE hI hIc
    (continuousOn_coefB hw hI₀) (continuousOn_coefC hw k σ hI₀) hf hr₀ a b
  exact ⟨u, u', h₀, h₁, isModeSolution_iff.mpr hu⟩

/-- **Uniqueness** (blueprint K1): two solutions on an open interval `I ⊆ (0, ∞)` with the same
data at `r₀ ∈ I` agree on `I`, with their derivatives. -/
theorem IsVortexProfile.isModeSolution_unique (hw : IsVortexProfile w) (hI : IsOpen I)
    (hIc : I.OrdConnected) (hI₀ : I ⊆ Ioi 0) (hu : IsModeSolution w k σ I f u u')
    (hv : IsModeSolution w k σ I f v v') {r₀ : ℝ} (hr₀ : r₀ ∈ I) (h₀ : u r₀ = v r₀)
    (h₁ : u' r₀ = v' r₀) : EqOn u v I ∧ EqOn u' v' I := by
  have he := eqOn_of_secondOrder_linearODE hI hIc (continuousOn_coefB hw hI₀)
    (continuousOn_coefC hw k σ hI₀) hr₀ (isModeSolution_iff.mp hu) (isModeSolution_iff.mp hv)
    h₀ h₁
  exact ⟨he, eqOn_deriv_of_eqOn hI (fun r hr ↦ (hu r hr).1) (fun r hr ↦ (hv r hr).1) he⟩

/-- **Regularity** (blueprint K1): a solution with `f` continuous on the open set `I ⊆ (0, ∞)` is
`C²` on `I`. -/
theorem IsModeSolution.contDiffOn (hw : IsVortexProfile w) (hI : IsOpen I)
    (hI₀ : I ⊆ Ioi 0) (hf : ContinuousOn f I) (hu : IsModeSolution w k σ I f u u') :
    ContDiffOn ℝ 2 u I := by
  have hu' := isModeSolution_iff.mp hu
  refine contDiffOn_two_of_hasDerivAt
    (u'' := fun r ↦ f r - coefB w r (u' r) - coefC w k σ r (u r)) hI
    (fun r hr ↦ (hu' r hr).1) (fun r hr ↦ (hu' r hr).2) ?_
  exact (hf.sub ((continuousOn_coefB hw hI₀).clm_apply
    fun r hr ↦ (hu' r hr).2.continuousAt.continuousWithinAt)).sub
    ((continuousOn_coefC hw k σ hI₀).clm_apply
      fun r hr ↦ (hu' r hr).1.continuousAt.continuousWithinAt)

/-- A finite combination of solutions of the homogeneous system solves it. -/
theorem IsModeSolution.sum {ι : Type*} (s : Finset ι) (c : ι → ℝ) {z z' : ι → ℝ → ℝ²}
    (hz : ∀ i, IsModeSolution w k σ I 0 (z i) (z' i)) :
    IsModeSolution w k σ I 0 (∑ i ∈ s, c i • z i) (∑ i ∈ s, c i • z' i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact (IsModeSolution.zero : IsModeSolution w k σ I 0 0 0)
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    simpa using ((hz i).smul (c i)).add ih

/-- The Cauchy data at `r₀` of `∑ cᵢ zᵢ`. -/
private theorem sum_data {ι : Type*} [Fintype ι] (c : ι → ℝ) (z z' : ι → ℝ → ℝ²) (r₀ : ℝ) :
    ∑ i, c i • (z i r₀, z' i r₀) = ((∑ i, c i • z i) r₀, (∑ i, c i • z' i) r₀) := by
  ext <;> simp [Prod.fst_sum, Prod.snd_sum, Finset.sum_apply]

/-- A homogeneous solution vanishing on `I` has vanishing derivative on `I`. -/
private theorem eqOn_zero_deriv (hI : IsOpen I) (hu : IsModeSolution w k σ I 0 u u')
    (h : EqOn u 0 I) : EqOn u' 0 I :=
  eqOn_deriv_of_eqOn hI (fun r hr ↦ (hu r hr).1)
    (fun r hr ↦ ((IsModeSolution.zero : IsModeSolution w k σ I 0 0 0) r hr).1) h

/-- Every homogeneous solution is the combination with coefficients `b.repr` of its data, for
solutions `z` whose data at `r₀` form the basis `b`. -/
private theorem eqOn_sum_of_basis (hw : IsVortexProfile w) (hI : IsOpen I) (hIc : I.OrdConnected)
    (hI₀ : I ⊆ Ioi 0) {r₀ : ℝ} (hr₀ : r₀ ∈ I) {z z' : Fin 4 → ℝ → ℝ²}
    (hz : ∀ i, IsModeSolution w k σ I 0 (z i) (z' i)) (b : Module.Basis (Fin 4) ℝ (ℝ² × ℝ²))
    (hb : ∀ i, (z i r₀, z' i r₀) = b i) (hu : IsModeSolution w k σ I 0 u u') :
    EqOn u (∑ i, b.repr (u r₀, u' r₀) i • z i) I ∧
      EqOn u' (∑ i, b.repr (u r₀, u' r₀) i • z' i) I := by
  have he : EqOn u (∑ i, b.repr (u r₀, u' r₀) i • z i) I :=
    eqOn_sum_of_secondOrder_linearODE hI hIc (continuousOn_coefB hw hI₀)
      (continuousOn_coefC hw k σ hI₀) hr₀ (fun i ↦ homogeneous (hz i)) b hb (homogeneous hu)
  exact ⟨he, eqOn_deriv_of_eqOn hI (fun r hr ↦ (hu r hr).1)
    (fun r hr ↦ (IsModeSolution.sum _ _ hz r hr).1) he⟩

/-- **The homogeneous solutions form a 4-dimensional space** (blueprint K1): on an open interval
`I ⊆ (0, ∞)` there are four homogeneous solutions `z i` such that every homogeneous solution is a
unique combination of them, derivatives included. -/
theorem IsVortexProfile.exists_modeBasis (hw : IsVortexProfile w) (k : ℕ) (σ : ℝ)
    (hI : IsOpen I) (hIc : I.OrdConnected) (hI₀ : I ⊆ Ioi 0) (hne : I.Nonempty) :
    ∃ z z' : Fin 4 → ℝ → ℝ², (∀ i, IsModeSolution w k σ I 0 (z i) (z' i)) ∧
      (∀ u u', IsModeSolution w k σ I 0 u u' →
        ∃ c : Fin 4 → ℝ, EqOn u (∑ i, c i • z i) I ∧ EqOn u' (∑ i, c i • z' i) I) ∧
      ∀ c : Fin 4 → ℝ, EqOn (∑ i, c i • z i) 0 I → c = 0 := by
  obtain ⟨r₀, hr₀⟩ := hne
  have hdim : Module.finrank ℝ (ℝ² × ℝ²) = 4 := by simp [Module.finrank_prod]
  let b : Module.Basis (Fin 4) ℝ (ℝ² × ℝ²) := Module.finBasisOfFinrankEq ℝ _ hdim
  have hex (i : Fin 4) := IsVortexProfile.exists_isModeSolution hw k σ hI hIc hI₀ (f := 0)
    continuousOn_const hr₀ (b i).1 (b i).2
  choose z z' hz₀ hz₁ hz using hex
  have hb (i : Fin 4) : (z i r₀, z' i r₀) = b i := by rw [hz₀, hz₁]
  refine ⟨z, z', hz, fun u u' hu ↦ ⟨_, eqOn_sum_of_basis hw hI hIc hI₀ hr₀ hz b hb hu⟩, ?_⟩
  intro c hc
  have hc' := eqOn_zero_deriv hI (IsModeSolution.sum Finset.univ c hz) hc
  have hsum : ∑ i, c i • b i = 0 := by
    simp only [← hb, sum_data, hc hr₀, hc' hr₀, Pi.zero_apply, Prod.mk_zero_zero]
  funext i
  exact Fintype.linearIndependent_iff.mp b.linearIndependent c hsum i

/-- **Any four independent homogeneous solutions span** (blueprint K1): if `z i` are homogeneous
solutions on an open interval `I ⊆ (0, ∞)` with no nontrivial combination vanishing on `I`, every
homogeneous solution is a combination of them, derivatives included. -/
theorem IsVortexProfile.exists_eqOn_sum_of_isModeSolution (hw : IsVortexProfile w)
    (hI : IsOpen I) (hIc : I.OrdConnected) (hI₀ : I ⊆ Ioi 0) {z z' : Fin 4 → ℝ → ℝ²}
    (hz : ∀ i, IsModeSolution w k σ I 0 (z i) (z' i))
    (hind : ∀ c : Fin 4 → ℝ, EqOn (∑ i, c i • z i) 0 I → c = 0)
    (hu : IsModeSolution w k σ I 0 u u') :
    ∃ c : Fin 4 → ℝ, EqOn u (∑ i, c i • z i) I ∧ EqOn u' (∑ i, c i • z' i) I := by
  rcases eq_empty_or_nonempty I with rfl | ⟨r₀, hr₀⟩
  · exact ⟨0, eqOn_empty _ _, eqOn_empty _ _⟩
  have hli : LinearIndependent ℝ (fun i ↦ (z i r₀, z' i r₀)) := by
    refine Fintype.linearIndependent_iff.mpr fun c hc ↦ ?_
    rw [sum_data] at hc
    have h0 := (IsVortexProfile.isModeSolution_unique hw hI hIc hI₀
      (IsModeSolution.sum Finset.univ c hz) IsModeSolution.zero hr₀
      (congrArg Prod.fst hc) (congrArg Prod.snd hc)).1
    exact congrFun (hind c h0)
  let b : Module.Basis (Fin 4) ℝ (ℝ² × ℝ²) :=
    basisOfLinearIndependentOfCardEqFinrank hli (by simp [Module.finrank_prod])
  have hb (i : Fin 4) : (z i r₀, z' i r₀) = b i := by
    simp only [b, coe_basisOfLinearIndependentOfCardEqFinrank]
  exact ⟨_, eqOn_sum_of_basis hw hI hIc hI₀ hr₀ hz b hb hu⟩

/-- **Divergence form** (blueprint K1): with the weight `p = w² r`, a solution satisfies
`(p u')' = p f + (w²/r) M u` on `I ⊆ (0, ∞)`. -/
theorem IsModeSolution.hasDerivAt_weight_smul (hw : IsVortexProfile w) (hI₀ : I ⊆ Ioi 0)
    (hu : IsModeSolution w k σ I f u u') {r : ℝ} (hr : r ∈ I) :
    HasDerivAt (fun s ↦ (w s ^ 2 * s) • u' s)
      ((w r ^ 2 * r) • f r + (w r ^ 2 / r) • modeCoupling k σ (w r ^ 2 * r ^ 2) (u r)) r := by
  have hr0 : 0 < r := hI₀ hr
  have hw0 : w r ≠ 0 := (hw.pos hr0).ne'
  have hp : HasDerivAt (fun s ↦ w s ^ 2 * s) (2 * w r * deriv w r * r + w r ^ 2) r := by
    refine (((hw.hasDerivAt hr0).pow 2).mul (hasDerivAt_id r)).congr_deriv ?_
    norm_num
  have e1 : w r ^ 2 * r * (r⁻¹ + 2 * (deriv w r / w r)) = 2 * w r * deriv w r * r + w r ^ 2 := by
    field_simp
    ring
  have e2 : w r ^ 2 * r * (r ^ 2)⁻¹ = w r ^ 2 / r := by
    field_simp
  refine (hp.smul (hu r hr).2).congr_deriv ?_
  rw [smul_add, smul_sub, smul_smul, smul_smul, e1, e2]
  abel

/-- **Extension** (blueprint K1): a solution on a nonempty open subinterval `J ⊆ I` extends to a
solution on `I`. -/
theorem IsVortexProfile.exists_isModeSolution_extend (hw : IsVortexProfile w) (hI : IsOpen I)
    (hIc : I.OrdConnected) (hI₀ : I ⊆ Ioi 0) (hf : ContinuousOn f I) (hJ : IsOpen J)
    (hJc : J.OrdConnected) (hJI : J ⊆ I) (hJne : J.Nonempty)
    (hu : IsModeSolution w k σ J f u u') :
    ∃ v v' : ℝ → ℝ², IsModeSolution w k σ I f v v' ∧ EqOn u v J ∧ EqOn u' v' J := by
  obtain ⟨r₀, hr₀⟩ := hJne
  obtain ⟨v, v', h₀, h₁, hv⟩ := IsVortexProfile.exists_isModeSolution hw k σ hI hIc hI₀ hf
    (hJI hr₀) (u r₀) (u' r₀)
  exact ⟨v, v', hv, IsVortexProfile.isModeSolution_unique hw hJ hJc (hJI.trans hI₀) hu
    (hv.mono hJI) hr₀ h₀.symm h₁.symm⟩

end GLSolvability
