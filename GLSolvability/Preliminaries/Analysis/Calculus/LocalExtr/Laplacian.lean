/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GLSolvability.Preliminaries.Analysis.Calculus.LocalExtr.SecondDeriv
public import Mathlib.Analysis.InnerProductSpace.Laplacian

/-!
# Second-derivative conditions at local extrema in several variables

Node M3 of `BLUEPRINT.md`, second part. If `u` has a local maximum at `x` and is `C²` near `x`,
then `D²u(x)(v, v) ≤ 0` for every vector `v`: restrict `u` to the line `t ↦ x + t v` and apply
`IsLocalMax.deriv_deriv_nonpos`. On a finite-dimensional inner product space this gives
`Δu(x) ≤ 0` (`laplacian_eq_iteratedFDeriv_stdOrthonormalBasis`). Similarly at a local minimum.

## Main results

* `IsLocalMax.iteratedFDeriv_two_nonpos`, `IsLocalMin.iteratedFDeriv_two_nonneg`
* `IsLocalMax.laplacian_nonpos`, `IsLocalMin.laplacian_nonneg`
-/

@[expose] public section

open scoped Laplacian Topology

section Multivariable

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {u : E → ℝ} {x : E}

/-- The second derivative along a line is the Hessian evaluated twice on its direction. -/
private theorem deriv_deriv_line (hu : ContDiffAt ℝ 2 u x) (v : E) :
    deriv (deriv fun t : ℝ ↦ u (x + t • v)) 0 = iteratedFDeriv ℝ 2 u x ![v, v] := by
  let l (t : ℝ) := x + t • v
  have hline (t : ℝ) : HasDerivAt l v t := by
    have hh := (hasDerivAt_const t x).add ((hasDerivAt_id t).smul_const v)
    change HasDerivAt l (0 + 1 • v) t at hh
    simpa only [zero_add, one_smul] using hh
  have hl₀ : l 0 = x := by simp [l]
  have hu' : ContDiffAt ℝ 2 u (l 0) := hl₀ ▸ hu
  have he : (deriv fun t ↦ u (l t)) =ᶠ[𝓝 0] (fun t ↦ fderiv ℝ u (l t) v) := by
    filter_upwards [(hline 0).continuousAt.eventually (hu'.eventually (by norm_num))]
      with t ht
    exact ((ht.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt t (hline t)).deriv
  have hd := (hu'.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hh := (hd.hasFDerivAt.comp_hasDerivAt 0 (hline 0)).clm_apply (hasDerivAt_const 0 v)
  change deriv (deriv fun t ↦ u (l t)) 0 = _
  rw [he.deriv_eq]
  rw [iteratedFDeriv_two_apply]
  simpa [Function.comp_def, hl₀] using hh.deriv

/-- **Second-derivative condition at a local maximum, several variables** (blueprint M3): if `u`
has a local maximum at `x` and is `C²` near `x`, then `D²u(x)(v, v) ≤ 0` for every `v`. -/
theorem IsLocalMax.iteratedFDeriv_two_nonpos (h : IsLocalMax u x) (hu : ContDiffAt ℝ 2 u x)
    (v : E) : iteratedFDeriv ℝ 2 u x ![v, v] ≤ 0 := by
  let l (t : ℝ) := x + t • v
  have hl : ContinuousAt l 0 := by
    dsimp [l]
    fun_prop
  have hm' : IsLocalMax u (l 0) := by simpa [l] using h
  have hc' : ContinuousAt u (l 0) := by simpa [l] using hu.continuousAt
  have hm := hm'.comp_continuous hl
  have hc := hc'.comp hl
  rw [← deriv_deriv_line hu v]
  exact hm.deriv_deriv_nonpos hc

/-- **Second-derivative condition at a local minimum, several variables** (blueprint M3): if `u`
has a local minimum at `x` and is `C²` near `x`, then `0 ≤ D²u(x)(v, v)` for every `v`. -/
theorem IsLocalMin.iteratedFDeriv_two_nonneg (h : IsLocalMin u x) (hu : ContDiffAt ℝ 2 u x)
    (v : E) : 0 ≤ iteratedFDeriv ℝ 2 u x ![v, v] := by
  have hm := h.neg.iteratedFDeriv_two_nonpos hu.neg v
  change iteratedFDeriv ℝ 2 (-u) x ![v, v] ≤ 0 at hm
  simpa [iteratedFDeriv_neg_apply] using hm

end Multivariable

section Laplacian

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {u : E → ℝ} {x : E}

/-- **The Laplacian at a local maximum** (blueprint M3): if `u` has a local maximum at `x` and is
`C²` near `x`, then `Δu(x) ≤ 0`. -/
theorem IsLocalMax.laplacian_nonpos (h : IsLocalMax u x) (hu : ContDiffAt ℝ 2 u x) :
    Δ u x ≤ 0 := by
  rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_stdOrthonormalBasis]
  exact Finset.sum_nonpos fun i _ ↦ h.iteratedFDeriv_two_nonpos hu (stdOrthonormalBasis ℝ E i)

/-- **The Laplacian at a local minimum** (blueprint M3): if `u` has a local minimum at `x` and is
`C²` near `x`, then `0 ≤ Δu(x)`. -/
theorem IsLocalMin.laplacian_nonneg (h : IsLocalMin u x) (hu : ContDiffAt ℝ 2 u x) :
    0 ≤ Δ u x := by
  rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_stdOrthonormalBasis]
  exact Finset.sum_nonneg fun i _ ↦ h.iteratedFDeriv_two_nonneg hu (stdOrthonormalBasis ℝ E i)

end Laplacian
