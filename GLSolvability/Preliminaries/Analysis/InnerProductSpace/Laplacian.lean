/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import Mathlib.Analysis.InnerProductSpace.Laplacian

/-!
# Basic facts about the Laplacian

Support, continuity, and behaviour under translations, reflections and dilations of the
Laplacian `Δ` on a finite-dimensional real inner product space. These complement
`Mathlib/Analysis/InnerProductSpace/Laplacian.lean`.

## Main results

* `support_laplacian_subset_tsupport`, `tsupport_laplacian_subset`,
  `laplacian_eq_zero_of_notMem_tsupport`: `Δ f` vanishes off the topological support of `f`.
* `continuousOn_laplacian_of_contDiffAt`, `ContDiff.continuous_laplacian`: `Δ f` is continuous
  where `f` is `C²`.
* `laplacian_comp_add_left`, `laplacian_comp_sub_left`, `laplacian_comp_add_smul`: the Laplacian
  of `z ↦ f (y + z)`, `z ↦ f (y - z)` and `z ↦ f (y + ρ • z)`.
-/

@[expose] public section

open Set Filter Function InnerProductSpace
open scoped Laplacian Topology

/-- The second directional derivative of a function that is `C²` at `x` equals its second
iterated Fréchet derivative evaluated on the diagonal. -/
theorem fderiv_fderiv_apply_eq_iteratedFDeriv {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {f : E → ℝ} {x : E} (hf : ContDiffAt ℝ 2 f x) (d : E) :
    fderiv ℝ (fun y ↦ fderiv ℝ f y d) x d = iteratedFDeriv ℝ 2 f x ![d, d] := by
  have hd : ContDiffAt ℝ 1 (fderiv ℝ f) x := hf.fderiv_right (by norm_num)
  rw [iteratedFDeriv_two_apply]
  rw [fderiv_clm_apply (hd.differentiableAt (by norm_num)) (differentiableAt_const d)]
  simp

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The Laplacian vanishes off the topological support of the function. -/
theorem support_laplacian_subset_tsupport (f : E → F) : support (Δ f) ⊆ tsupport f := by
  intro x hx
  by_contra hn
  have he : f =ᶠ[𝓝 x] fun _ => 0 := by
    filter_upwards [(isClosed_tsupport f).isOpen_compl.mem_nhds hn] with y hy
      using image_eq_zero_of_notMem_tsupport hy
  exact hx ((laplacian_congr_nhds he).self_of_nhds.trans (by simp))

/-- The topological support of the Laplacian lies in that of the function. -/
theorem tsupport_laplacian_subset (f : E → F) : tsupport (Δ f) ⊆ tsupport f :=
  closure_minimal (support_laplacian_subset_tsupport f) isClosed_closure

/-- The Laplacian vanishes at points outside the topological support of the function. -/
theorem laplacian_eq_zero_of_notMem_tsupport {f : E → F} {x : E} (hx : x ∉ tsupport f) :
    Δ f x = 0 :=
  notMem_support.mp fun h => hx (support_laplacian_subset_tsupport f h)

/-- The Laplacian of a function that is `C²` at every point of `s` is continuous on `s`. -/
theorem continuousOn_laplacian_of_contDiffAt {f : E → F} {s : Set E}
    (hf : ∀ x ∈ s, ContDiffAt ℝ 2 f x) : ContinuousOn (Δ f) s := by
  rw [laplacian_eq_iteratedFDeriv_stdOrthonormalBasis]
  refine continuousOn_finsetSum _ fun i _ x hx => ContinuousAt.continuousWithinAt ?_
  exact (continuous_eval_const _).continuousAt.comp
    ((hf x hx).continuousAt_iteratedFDeriv (k := 2) le_rfl)

/-- The Laplacian of a `C²` function is continuous. -/
theorem ContDiff.continuous_laplacian {f : E → F} (hf : ContDiff ℝ 2 f) : Continuous (Δ f) :=
  continuousOn_univ.mp (continuousOn_laplacian_of_contDiffAt fun _ _ => hf.contDiffAt)

/-- The Laplacian commutes with translations. -/
theorem laplacian_comp_add_left (f : E → F) (y x : E) :
    Δ (fun z ↦ f (y + z)) x = Δ f (y + x) := by
  simp only [laplacian_eq_iteratedFDeriv_stdOrthonormalBasis, iteratedFDeriv_comp_add_left]

/-- The Laplacian of `z ↦ f (y + ρ • z)` is `ρ²` times the Laplacian of `f` at `y + ρ • x`. -/
theorem laplacian_comp_add_smul (f : E → F) (y : E) (ρ : ℝ) (x : E) :
    Δ (fun z ↦ f (y + ρ • z)) x = ρ ^ 2 • Δ f (y + ρ • x) := by
  by_cases hρ : ρ = 0
  · simp [hρ]
  let e : E ≃L[ℝ] E := ContinuousLinearEquiv.smulLeft (Units.mk0 ρ hρ)
  let b := stdOrthonormalBasis ℝ E
  let g (z : E) := f (y + z)
  have h := e.iteratedFDerivWithin_comp_right g uniqueDiffOn_univ (Set.mem_univ (e x)) 2
  simp only [preimage_univ, iteratedFDerivWithin_univ] at h
  change Δ (g ∘ e) x = _
  rw [laplacian_eq_iteratedFDeriv_orthonormalBasis _ b,
    laplacian_eq_iteratedFDeriv_orthonormalBasis f b]
  simp only [h, Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [ContinuousMultilinearMap.compContinuousLinearMap_apply]
  change iteratedFDeriv ℝ 2 g (ρ • x) (fun j => ρ • (![b i, b i] : Fin 2 → E) j) = _
  rw [ContinuousMultilinearMap.map_smul_univ, iteratedFDeriv_comp_add_left 2 y]
  simp

/-- The Laplacian commutes with the reflections `z ↦ y - z`. -/
theorem laplacian_comp_sub_left (f : E → F) (y x : E) :
    Δ (fun z ↦ f (y - z)) x = Δ f (y - x) := by
  simpa only [neg_one_smul, ← sub_eq_add_neg, neg_sq, one_pow, one_smul] using
    laplacian_comp_add_smul f y (-1) x
