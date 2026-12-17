/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import Mathlib.Analysis.Normed.Operator.NormedSpace
public import Mathlib.Topology.MetricSpace.Holder

/-!
# Hölder maps on a set

Distance bounds, algebraic operations, and applying a bounded Hölder operator to a bounded
Hölder vector.
-/

@[expose] public section

open Set
open scoped ENNReal NNReal

variable {X Y : Type*} [PseudoMetricSpace X]

/-- A bound in terms of real-valued distances proves Hölder continuity on a set. -/
theorem holderOnWith_of_dist_le [PseudoMetricSpace Y] {f : X → Y} {s : Set X}
    {C r : ℝ≥0} (h : ∀ x ∈ s, ∀ y ∈ s, dist (f x) (f y) ≤ C * dist x y ^ (r : ℝ)) :
    HolderOnWith C r f s := by
  intro x hx y hy
  rw [edist_dist, edist_dist, ← ENNReal.ofReal_coe_nnreal,
    ENNReal.ofReal_rpow_of_nonneg dist_nonneg r.coe_nonneg, ← ENNReal.ofReal_mul C.coe_nonneg]
  exact ENNReal.ofReal_le_ofReal (h x hx y hy)

/-- Hölder continuity on a set transfers along pointwise equality on that set. -/
theorem HolderOnWith.congr [PseudoMetricSpace Y] {f g : X → Y} {s : Set X} {C r : ℝ≥0}
    (hf : HolderOnWith C r f s) (h : EqOn f g s) : HolderOnWith C r g s := by
  intro x hx y hy
  rw [← h hx, ← h hy]
  exact hf x hx y hy

/-- A Lipschitz map is Hölder with exponent at most one on a set of bounded diameter. -/
theorem LipschitzOnWith.holderOnWith_of_edist_le [PseudoMetricSpace Y] {f : X → Y} {s : Set X}
    {C D r : ℝ≥0} (hf : LipschitzOnWith C f s) (hD : ∀ x ∈ s, ∀ y ∈ s, edist x y ≤ D)
    (hr : r ≤ 1) : ∃ C', HolderOnWith C' r f s :=
  ⟨_, (holderOnWith_one.mpr hf).of_le hD hr⟩

variable {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]

/-- The sum of two Hölder maps on a set is Hölder with the sum of their constants. -/
theorem HolderOnWith.add {f g : X → E} {s : Set X} {C D r : ℝ≥0}
    (hf : HolderOnWith C r f s) (hg : HolderOnWith D r g s) :
    HolderOnWith (C + D) r (f + g) s := by
  rw [← HolderWith.restrict_iff] at hf hg ⊢
  exact hf.add hg

/-- The difference of two Hölder maps on a set is Hölder with the sum of their constants. -/
theorem HolderOnWith.sub {f g : X → E} {s : Set X} {C D r : ℝ≥0}
    (hf : HolderOnWith C r f s) (hg : HolderOnWith D r g s) :
    HolderOnWith (C + D) r (f - g) s := by
  apply holderOnWith_of_dist_le
  intro x hx y hy
  simp only [Pi.sub_apply, dist_eq_norm, NNReal.coe_add, add_mul]
  rw [sub_sub_sub_comm]
  exact (norm_sub_le _ _).trans (add_le_add
    (by simpa only [dist_eq_norm] using hf.dist_le hx hy)
    (by simpa only [dist_eq_norm] using hg.dist_le hx hy))

variable [NormedSpace ℝ E] [NormedSpace ℝ F]

/-- Applying a bounded Hölder operator to a bounded Hölder vector preserves Hölder continuity. -/
theorem HolderOnWith.clm_apply {T : X → E →L[ℝ] F} {v : X → E} {s : Set X}
    {CT Cv MT Mv r : ℝ≥0} (hT : HolderOnWith CT r T s) (hv : HolderOnWith Cv r v s)
    (hTb : ∀ x ∈ s, ‖T x‖ ≤ MT) (hvb : ∀ x ∈ s, ‖v x‖ ≤ Mv) :
    HolderOnWith (CT * Mv + MT * Cv) r (fun x ↦ T x (v x)) s := by
  apply holderOnWith_of_dist_le
  intro x hx y hy
  have h1 := hT.dist_le hx hy
  have h2 := hv.dist_le hx hy
  rw [dist_eq_norm] at h1 h2 ⊢
  calc
    ‖T x (v x) - T y (v y)‖ = ‖(T x - T y) (v x) + T y (v x - v y)‖ := by
      simp [map_sub]
    _ ≤ ‖T x - T y‖ * ‖v x‖ + ‖T y‖ * ‖v x - v y‖ :=
      (norm_add_le _ _).trans (add_le_add ((T x - T y).le_opNorm _) ((T y).le_opNorm _))
    _ ≤ (CT * dist x y ^ (r : ℝ)) * Mv + MT * (Cv * dist x y ^ (r : ℝ)) := by
      gcongr
      · exact hvb x hx
      · exact hTb y hy
    _ = ((CT * Mv + MT * Cv : ℝ≥0) : ℝ) * dist x y ^ (r : ℝ) := by push_cast; ring

/-- Postcomposition by a continuous linear map multiplies the Hölder constant by its norm. -/
theorem HolderOnWith.continuousLinearMap_comp {f : X → E} {s : Set X} {C r : ℝ≥0}
    (hf : HolderOnWith C r f s) (T : E →L[ℝ] F) :
    HolderOnWith (‖T‖₊ * C) r (T ∘ f) s := by
  apply holderOnWith_of_dist_le
  intro x hx y hy
  rw [Function.comp_apply, Function.comp_apply, dist_eq_norm, ← map_sub, NNReal.coe_mul,
    coe_nnnorm, mul_assoc]
  exact (T.le_opNorm _).trans (mul_le_mul_of_nonneg_left
    (by simpa only [dist_eq_norm] using hf.dist_le hx hy) (norm_nonneg T))
