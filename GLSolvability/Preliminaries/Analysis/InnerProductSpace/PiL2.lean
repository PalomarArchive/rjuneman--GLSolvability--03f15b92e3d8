/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Coordinates in real Euclidean space

Coordinate bounds for `EuclideanSpace ℝ ι`, and the inner product and norm of the plane
`EuclideanSpace ℝ (Fin 2)` in coordinates.

## Main results

* `EuclideanSpace.abs_apply_le_norm`
* `EuclideanSpace.norm_le_abs_add_abs`
* `EuclideanSpace.inner_fin_two`
* `EuclideanSpace.abs_inner_fin_two_le`
* `EuclideanSpace.tendsto_apply_of_tendsto_zero`
-/

@[expose] public section

open Filter Topology

namespace EuclideanSpace

/-- A coordinate is bounded by the norm. -/
theorem abs_apply_le_norm {ι : Type*} [Fintype ι] (x : EuclideanSpace ℝ ι) (i : ι) :
    |x i| ≤ ‖x‖ :=
  Real.norm_eq_abs (x i) ▸ PiLp.norm_apply_le x i

/-- The norm of a vector of the plane is at most the sum of the absolute values of its
coordinates. -/
theorem norm_le_abs_add_abs (x : EuclideanSpace ℝ (Fin 2)) : ‖x‖ ≤ |x 0| + |x 1| := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_two, Real.norm_eq_abs, Real.norm_eq_abs,
    Real.sqrt_le_left (by positivity)]
  nlinarith [abs_nonneg (x 0), abs_nonneg (x 1)]

/-- The inner product of the plane in coordinates. -/
theorem inner_fin_two (x y : EuclideanSpace ℝ (Fin 2)) :
    inner ℝ x y = x 0 * y 0 + x 1 * y 1 := by
  simp only [PiLp.inner_apply, Fin.sum_univ_two, RCLike.inner_apply, conj_trivial]
  ring

/-- The inner product of the plane is bounded by products of the absolute values of the
coordinates. -/
theorem abs_inner_fin_two_le (x y : EuclideanSpace ℝ (Fin 2)) :
    |inner ℝ x y| ≤ |x 0| * |y 0| + |x 1| * |y 1| := by
  rw [inner_fin_two, ← abs_mul, ← abs_mul]
  exact abs_add_le _ _

/-- The coordinates of a function tending to `0` tend to `0`. -/
theorem tendsto_apply_of_tendsto_zero {α ι : Type*} [Fintype ι] {l : Filter α}
    {u : α → EuclideanSpace ℝ ι} (h : Tendsto u l (𝓝 0)) (i : ι) :
    Tendsto (fun s ↦ u s i) l (𝓝 0) := by
  have h' := ((EuclideanSpace.proj i : EuclideanSpace ℝ ι →L[ℝ] ℝ).continuous.tendsto 0).comp h
  rwa [map_zero] at h'

end EuclideanSpace
