/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import Mathlib.Analysis.ODE.ExistUnique

/-!
# Uniqueness for second-order linear ODEs

Node M17 of `BLUEPRINT.md`. If `y'' + p y' + q y = 0` on `[a, b]`, with `p` and `q` continuous on
`[a, b]`, and `y(a) = y'(a) = 0`, then `y = 0` on `[a, b]`.

The proof applies `ODE_solution_unique_of_mem_Icc_right` to the first-order system
`(y, y')' = (y', -(p y' + q y))` on `ℝ × ℝ`, whose right-hand side is Lipschitz in the state with
constant `1 + sup |p| + sup |q|`, and to the zero solution.

The derivatives are one-sided (`HasDerivWithinAt … (Ici t) t` for `t ∈ [a, b)`), as in
`ODE_solution_unique_of_mem_Icc_right`, so the lemma applies to functions defined only near
`[a, b]`.

## Main result

* `eqOn_zero_of_secondOrderLinear`
-/

@[expose] public section

open Set
open scoped NNReal

/-- **Uniqueness for second-order linear ODEs** (blueprint M17). Let `p` and `q` be continuous
on `[a, b]`, and let `y` and `y'` be continuous on `[a, b]` with `y' = (y)'` and
`(y')' = -(p y' + q y)` (right derivatives on `[a, b)`). If `y(a) = 0` and `y'(a) = 0`, then
`y = 0` on `[a, b]`. -/
theorem eqOn_zero_of_secondOrderLinear {p q y y' : ℝ → ℝ} {a b : ℝ}
    (hp : ContinuousOn p (Icc a b)) (hq : ContinuousOn q (Icc a b))
    (hy : ContinuousOn y (Icc a b)) (hy' : ContinuousOn y' (Icc a b))
    (hdy : ∀ t ∈ Ico a b, HasDerivWithinAt y (y' t) (Ici t) t)
    (hdy' : ∀ t ∈ Ico a b, HasDerivWithinAt y' (-(p t * y' t + q t * y t)) (Ici t) t)
    (ha : y a = 0) (ha' : y' a = 0) :
    EqOn y 0 (Icc a b) := by
  obtain ⟨P, hP⟩ := isCompact_Icc.exists_bound_of_continuousOn hp
  obtain ⟨Q, hQ⟩ := isCompact_Icc.exists_bound_of_continuousOn hq
  let K : ℝ≥0 := 1 + P.toNNReal + Q.toNNReal
  let v (t : ℝ) (z : ℝ × ℝ) : ℝ × ℝ := (z.2, -(p t * z.2 + q t * z.1))
  have hlip : ∀ t ∈ Ico a b, LipschitzWith K (v t) := by
    intro t ht
    have hp' : ‖p t‖ ≤ (P.toNNReal : ℝ) :=
      (hP t (Ico_subset_Icc_self ht)).trans (le_max_left _ _)
    have hq' : ‖q t‖ ≤ (Q.toNNReal : ℝ) :=
      (hQ t (Ico_subset_Icc_self ht)).trans (le_max_left _ _)
    refine lipschitzWith_iff_norm_sub_le.mpr fun z u ↦ ?_
    have hK : 1 ≤ (K : ℝ) := by
      change 1 ≤ 1 + (P.toNNReal : ℝ) + (Q.toNNReal : ℝ)
      exact le_add_of_nonneg_right (by positivity) |>.trans
        (le_add_of_nonneg_right (by positivity))
    rw [Prod.norm_def, max_le_iff]
    refine ⟨(norm_snd_le (z - u)).trans ?_, ?_⟩
    · simpa only [one_mul] using mul_le_mul_of_nonneg_right hK (norm_nonneg (z - u))
    · change ‖-(p t * z.2 + q t * z.1) - -(p t * u.2 + q t * u.1)‖ ≤
        (K : ℝ) * ‖z - u‖
      rw [show -(p t * z.2 + q t * z.1) - -(p t * u.2 + q t * u.1) =
        -(p t * (z.2 - u.2) + q t * (z.1 - u.1)) by ring, norm_neg]
      calc
        _ ≤ ‖p t * (z.2 - u.2)‖ + ‖q t * (z.1 - u.1)‖ := norm_add_le _ _
        _ ≤ (P.toNNReal : ℝ) * ‖z - u‖ + (Q.toNNReal : ℝ) * ‖z - u‖ := by
          rw [norm_mul, norm_mul]
          exact add_le_add (mul_le_mul hp' (norm_snd_le (z - u)) (norm_nonneg _) (by positivity))
            (mul_le_mul hq' (norm_fst_le (z - u)) (norm_nonneg _) (by positivity))
        _ ≤ (K : ℝ) * ‖z - u‖ := by
          rw [← add_mul]
          apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
          change (P.toNNReal : ℝ) + (Q.toNNReal : ℝ) ≤
            1 + (P.toNNReal : ℝ) + (Q.toNNReal : ℝ)
          linarith
  have heq : EqOn (fun t ↦ (y t, y' t)) (fun _ ↦ (0, 0)) (Icc a b) := by
    apply ODE_solution_unique_of_mem_Icc_right
      (v := v) (s := fun _ ↦ univ) (K := K)
    · exact fun t ht ↦ (hlip t ht).lipschitzOnWith
    · exact hy.prodMk hy'
    · exact fun t ht ↦ (hdy t ht).prodMk (hdy' t ht)
    · simp
    · exact continuousOn_const
    · intro t _
      have hv₀ : v t (0, 0) = 0 := by
        change ((0 : ℝ), -(p t * 0 + q t * 0)) = ((0 : ℝ), (0 : ℝ))
        simp
      rw [hv₀]
      exact hasDerivWithinAt_const t (Ici t) ((0, 0) : ℝ × ℝ)
    · simp
    · simp [ha, ha']
  intro t ht
  exact congrArg Prod.fst (heq ht)
