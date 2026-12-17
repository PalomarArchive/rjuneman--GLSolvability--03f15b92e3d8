/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GLSolvability.Preliminaries.Analysis.ODE.LinearSecondOrder

/-!
# The solution space of a homogeneous linear ODE

Node M1 of `BLUEPRINT.md` (third part). Let `I` be an open interval and `A : ℝ → E →L[ℝ] E`
continuous on `I`. The solutions of `u' = A u` on `I`, up to equality on `I`, form a vector space
isomorphic to `E` through `u ↦ u(t₀)`. We state this in the two forms used downstream:

* a linear map `S : E →ₗ[ℝ] ℝ → E` sending `u₀` to the solution with `u(t₀) = u₀`, such that
  every solution agrees on `I` with `S (u t₀)` (so `S` and evaluation at `t₀` are inverse);
* the basis form: if solutions `v i` have initial values forming a basis `b` of `E`, every
  solution is, on `I`, the combination `∑ i, b.repr (u t₀) i • v i`; likewise for second-order
  systems `u'' + B u' + C u = 0` with initial data `(u, u')(t₀)` in `E × E` (blueprint K1 and K3:
  for `E = ℝ²` the homogeneous solution space is four-dimensional).

## Main results

* `exists_linearMap_linearODE`
* `eqOn_sum_of_linearODE`
* `eqOn_sum_of_secondOrder_linearODE`
-/

@[expose] public section

open Set Filter Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private theorem eqOn_of_homogeneous_linearODE {I : Set ℝ} (hI : IsOpen I)
    (hIc : I.OrdConnected) {A : ℝ → E →L[ℝ] E} (hA : ContinuousOn A I) {t₀ : ℝ}
    (ht₀ : t₀ ∈ I) {u v : ℝ → E}
    (hu : ∀ t ∈ I, HasDerivAt u (A t (u t)) t)
    (hv : ∀ t ∈ I, HasDerivAt v (A t (v t)) t) (h₀ : u t₀ = v t₀) : EqOn u v I :=
  eqOn_of_hasDerivAt_linearODE (f := 0) hI hIc hA ht₀
    (by simpa only [Pi.zero_apply, add_zero] using hu)
    (by simpa only [Pi.zero_apply, add_zero] using hv) h₀

private theorem hasDerivAt_sum_smul {ι : Type*} [Fintype ι] (c : ι → ℝ)
    {v : ι → ℝ → E} {v' : ι → E} {t : ℝ} (hv : ∀ i, HasDerivAt (v i) (v' i) t) :
    HasDerivAt (∑ i, c i • v i) (∑ i, c i • v' i) t :=
  HasDerivAt.sum fun i _ => (hv i).const_smul (c i)

/-- **The solution map of a homogeneous linear ODE** (blueprint M1). If `A` is continuous on the
open interval `I` and `t₀ ∈ I`, there is a linear map `S` sending `u₀` to a solution of `u' = A u`
on `I` with value `u₀` at `t₀`, and every solution `u` on `I` agrees on `I` with `S (u t₀)`. -/
theorem exists_linearMap_linearODE [CompleteSpace E] {I : Set ℝ} (hI : IsOpen I)
    (hIc : I.OrdConnected) {A : ℝ → E →L[ℝ] E} (hA : ContinuousOn A I) {t₀ : ℝ} (ht₀ : t₀ ∈ I) :
    ∃ S : E →ₗ[ℝ] ℝ → E,
      (∀ u₀ : E, S u₀ t₀ = u₀ ∧ ∀ t ∈ I, HasDerivAt (S u₀) (A t (S u₀ t)) t) ∧
      ∀ u : ℝ → E, (∀ t ∈ I, HasDerivAt u (A t (u t)) t) → EqOn u (S (u t₀)) I := by
  classical
  have hex (x : E) : ∃ w : ℝ → E, w t₀ = x ∧ ∀ t ∈ I, HasDerivAt w (A t (w t)) t := by
    simpa only [Pi.zero_apply, add_zero] using
      exists_hasDerivAt_linearODE (f := 0) hI hIc hA continuousOn_const ht₀ x
  choose sol hinit hsol using hex
  have hadd (x y : E) : EqOn (sol (x + y)) (sol x + sol y) I := by
    apply eqOn_of_homogeneous_linearODE hI hIc hA ht₀ (hsol (x + y))
    · intro t ht
      simpa only [Pi.add_apply, map_add] using (hsol x t ht).add (hsol y t ht)
    · simp only [Pi.add_apply, hinit]
  have hsmul (c : ℝ) (x : E) : EqOn (sol (c • x)) (c • sol x) I := by
    apply eqOn_of_homogeneous_linearODE hI hIc hA ht₀ (hsol (c • x))
    · intro t ht
      simpa only [Pi.smul_apply, map_smul] using (hsol x t ht).const_smul c
    · simp only [Pi.smul_apply, hinit]
  let S : E →ₗ[ℝ] ℝ → E :=
    { toFun := fun x => I.indicator (sol x)
      map_add' := by
        intro x y
        funext t
        by_cases ht : t ∈ I
        · simpa only [Pi.add_apply, indicator_of_mem ht] using hadd x y ht
        · simp only [Pi.add_apply, indicator_of_notMem ht, add_zero]
      map_smul' := by
        intro c x
        funext t
        by_cases ht : t ∈ I
        · simpa only [RingHom.id_apply, Pi.smul_apply, indicator_of_mem ht] using hsmul c x ht
        · simp only [Pi.smul_apply, indicator_of_notMem ht, smul_zero] }
  have hS (x : E) (t : ℝ) (ht : t ∈ I) : S x t = sol x t := indicator_of_mem ht _
  have hS₀ (x : E) : S x t₀ = x := (hS x t₀ ht₀).trans (hinit x)
  have hSd (x : E) (t : ℝ) (ht : t ∈ I) : HasDerivAt (S x) (A t (S x t)) t := by
    rw [hS x t ht]
    apply (hsol x t ht).congr_of_eventuallyEq
    filter_upwards [hI.mem_nhds ht] with s hs using hS x s hs
  exact ⟨S, fun x => ⟨hS₀ x, hSd x⟩, fun u hu =>
    eqOn_of_homogeneous_linearODE hI hIc hA ht₀ hu (hSd (u t₀)) (hS₀ (u t₀)).symm⟩

/-- **Solutions in a basis** (blueprint M1). If the solutions `v i` of `u' = A u` on `I` have
initial values `v i t₀ = b i` forming a basis `b` of `E`, then every solution `u` on `I` is, on
`I`, the combination `∑ i, b.repr (u t₀) i • v i`. -/
theorem eqOn_sum_of_linearODE {ι : Type*} [Fintype ι] {I : Set ℝ} (hI : IsOpen I)
    (hIc : I.OrdConnected) {A : ℝ → E →L[ℝ] E} (hA : ContinuousOn A I) {t₀ : ℝ} (ht₀ : t₀ ∈ I)
    {v : ι → ℝ → E} (hv : ∀ i, ∀ t ∈ I, HasDerivAt (v i) (A t (v i t)) t)
    (b : Module.Basis ι ℝ E) (hb : ∀ i, v i t₀ = b i)
    {u : ℝ → E} (hu : ∀ t ∈ I, HasDerivAt u (A t (u t)) t) :
    EqOn u (∑ i, b.repr (u t₀) i • v i) I := by
  let c : ι → ℝ := fun i => b.repr (u t₀) i
  have hw (t : ℝ) (ht : t ∈ I) :
      HasDerivAt (∑ i, c i • v i) (A t ((∑ i, c i • v i) t)) t := by
    simpa only [Finset.sum_apply, Pi.smul_apply, map_sum, map_smul] using
      hasDerivAt_sum_smul c (fun i => hv i t ht)
  have hinit : (∑ i, c i • v i) t₀ = u t₀ := by
    simpa only [Finset.sum_apply, Pi.smul_apply, hb] using
      (b.sum_repr (u t₀) : ∑ i, c i • b i = u t₀)
  exact eqOn_of_homogeneous_linearODE hI hIc hA ht₀ hu hw hinit.symm

/-- **Second-order solutions in a basis** (blueprint M1, used by K1 and K3). If the solutions
`(v i, v' i)` of `u'' + B u' + C u = 0` on `I` have initial data `(v i t₀, v' i t₀) = b i` forming
a basis `b` of `E × E`, then every solution `(u, u')` on `I` has
`u = ∑ i, b.repr (u t₀, u' t₀) i • v i` on `I`. -/
theorem eqOn_sum_of_secondOrder_linearODE {ι : Type*} [Fintype ι] {I : Set ℝ} (hI : IsOpen I)
    (hIc : I.OrdConnected) {B C : ℝ → E →L[ℝ] E} (hB : ContinuousOn B I) (hC : ContinuousOn C I)
    {t₀ : ℝ} (ht₀ : t₀ ∈ I) {v v' : ι → ℝ → E}
    (hv : ∀ i, ∀ t ∈ I, HasDerivAt (v i) (v' i t) t ∧
      HasDerivAt (v' i) (-B t (v' i t) - C t (v i t)) t)
    (b : Module.Basis ι ℝ (E × E)) (hb : ∀ i, (v i t₀, v' i t₀) = b i)
    {u u' : ℝ → E}
    (hu : ∀ t ∈ I, HasDerivAt u (u' t) t ∧ HasDerivAt u' (-B t (u' t) - C t (u t)) t) :
    EqOn u (∑ i, b.repr (u t₀, u' t₀) i • v i) I := by
  let c : ι → ℝ := fun i => b.repr (u t₀, u' t₀) i
  let w : ℝ → E := ∑ i, c i • v i
  let w' : ℝ → E := ∑ i, c i • v' i
  have hw (t : ℝ) (ht : t ∈ I) :
      HasDerivAt w (w' t) t ∧ HasDerivAt w' ((0 : ℝ → E) t - B t (w' t) - C t (w t)) t := by
    constructor
    · simpa only [w, w', Finset.sum_apply, Pi.smul_apply] using
        hasDerivAt_sum_smul c (fun i => (hv i t ht).1)
    · simpa only [w, w', Pi.zero_apply, zero_sub, Finset.sum_apply, Pi.smul_apply, map_sum,
        map_smul, smul_sub, smul_neg, Finset.sum_sub_distrib, Finset.sum_neg_distrib] using
        hasDerivAt_sum_smul c (fun i => (hv i t ht).2)
  have hinit : (w t₀, w' t₀) = (u t₀, u' t₀) := by
    have hsum : ∑ i, c i • (v i t₀, v' i t₀) = (u t₀, u' t₀) := by
      simpa only [hb] using (b.sum_repr (u t₀, u' t₀) : ∑ i, c i • b i = (u t₀, u' t₀))
    apply Prod.ext
    · simpa only [w, Finset.sum_apply, Pi.smul_apply, Prod.fst_sum, Prod.smul_fst] using
        congrArg Prod.fst hsum
    · simpa only [w', Finset.sum_apply, Pi.smul_apply, Prod.snd_sum, Prod.smul_snd] using
        congrArg Prod.snd hsum
  exact eqOn_of_secondOrder_linearODE (f := 0) hI hIc hB hC ht₀
    (by simpa only [Pi.zero_apply, zero_sub] using hu) hw
    (congrArg Prod.fst hinit.symm) (congrArg Prod.snd hinit.symm)
