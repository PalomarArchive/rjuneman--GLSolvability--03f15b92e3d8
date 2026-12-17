/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GLSolvability.Proof.HigherModes.OriginIndependence

/-!
# The origin basis of the modes `k ≥ 2`

Node H1 of `BLUEPRINT.md` (Lemma 4.5 of the paper, corrected at `k = 2` by erratum E-2). Near `0`
the mode-`k` system (4.9) of type 1 is a perturbation of the Euler system (4.12) (K3): by V8,
`1/r + 2w'/w = 3/r − r/2 + O(r³)` and `2w² = O(r²)`. Each Euler column `r^{−k}(1, −1)`,
`r^{k−2}(1, −1)`, `r^k(1, 1)`, `r^{−k−2}(1, 1)` is the leading term of a solution of (4.9), with
the remainders of (4.11): `O(r^{2−k})` (`O(|log r|)` when `k = 2`: the forcing `−(r/2) φ'` of
order `r^{−k}` in the direction `(1, −1)` meets the indicial root `2 − k = k − 2`), `O(r^k)`,
`O(r^{k+2})`, `O(r^{−k})`, with the corresponding derivative bounds.

## Main results

* `GLSolvability.IsVortexProfile.exists_highMode_origin_basis`
-/

@[expose] public section

open Set Real

namespace GLSolvability

open HigherModeOrigin

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

variable {w : ℝ → ℝ}

/-- **Paper Lemma 4.5, corrected at `k = 2`** (blueprint H1): for `k ≥ 2`, four solutions `u i`
of (4.9) on `(0, ∞)` with `u i = eulerBasis k i + O(envelope)` near `0`, as in (4.11) with
erratum E-2, with derivative bounds; they are linearly independent and span the solutions of
(4.9) on `(0, ∞)`. -/
theorem IsVortexProfile.exists_highMode_origin_basis (hw : IsVortexProfile w) {k : ℕ}
    (hk : 2 ≤ k) :
    ∃ u u' : Fin 4 → ℝ → ℝ², (∀ i, IsModeSolution w k 1 (Ioi 0) 0 (u i) (u' i)) ∧
      (∃ δ ∈ Ioc (0 : ℝ) (1 / 2), ∃ C : ℝ, ∀ r ∈ Ioc 0 δ,
        (‖u 0 r - eulerBasis k 0 r‖ ≤ C * (r ^ (2 - (k : ℤ)) * (if k = 2 then |log r| else 1)) ∧
          ‖u' 0 r - eulerBasisDeriv k 0 r‖ ≤ C * r ^ (1 - (k : ℤ))) ∧
        (‖u 1 r - eulerBasis k 1 r‖ ≤ C * r ^ (k : ℤ) ∧
          ‖u' 1 r - eulerBasisDeriv k 1 r‖ ≤ C * r ^ ((k : ℤ) - 1)) ∧
        (‖u 2 r - eulerBasis k 2 r‖ ≤ C * r ^ ((k : ℤ) + 2) ∧
          ‖u' 2 r - eulerBasisDeriv k 2 r‖ ≤ C * r ^ ((k : ℤ) + 1)) ∧
        (‖u 3 r - eulerBasis k 3 r‖ ≤ C * r ^ (-(k : ℤ)) ∧
          ‖u' 3 r - eulerBasisDeriv k 3 r‖ ≤ C * r ^ (-(k : ℤ) - 1))) ∧
      (∀ c : Fin 4 → ℝ, EqOn (∑ i, c i • u i) 0 (Ioi 0) → c = 0) ∧
      ∀ v v' : ℝ → ℝ², IsModeSolution w k 1 (Ioi 0) 0 v v' →
        ∃ c : Fin 4 → ℝ, EqOn v (∑ i, c i • u i) (Ioi 0) ∧ EqOn v' (∑ i, c i • u' i) (Ioi 0) := by
  obtain ⟨α, K, δ, hS⟩ := exists_hSetup hw
  obtain ⟨C₀, hC₀, v₀, v₀', hv₀, hb₀⟩ := column_zero hw hS hk
  obtain ⟨C₁, hC₁, v₁, v₁', hv₁, hb₁⟩ := column_one hw hS hk
  obtain ⟨C₂, hC₂, v₂, v₂', hv₂, hb₂⟩ := column_two hw hS hk
  obtain ⟨C₃, hC₃, v₃, v₃', hv₃, hb₃⟩ := column_three hw hS hk
  set C := C₀ + C₁ + C₂ + C₃ with hCdef
  have hC0 : 0 ≤ C := by positivity
  have hu : ∀ i, IsModeSolution w k 1 (Ioi 0) 0 (![v₀, v₁, v₂, v₃] i)
      (![v₀', v₁', v₂', v₃'] i) := by
    intro i
    fin_cases i
    exacts [hv₀, hv₁, hv₂, hv₃]
  have hδ0 : 0 < δ / 2 := half_pos hS.pos
  have hδ2 : δ / 2 ≤ 1 / 2 := by linarith [hS.le, hS.pos]
  have mono : ∀ {Ci X : ℝ}, 0 ≤ X → Ci ≤ C → Ci * X ≤ C * X := fun hX h ↦
    mul_le_mul_of_nonneg_right h hX
  have hbounds : ∀ r ∈ Ioc 0 (δ / 2),
      (‖v₀ r - eulerBasis k 0 r‖ ≤ C * (r ^ (2 - (k : ℤ)) * (if k = 2 then |log r| else 1)) ∧
        ‖v₀' r - eulerBasisDeriv k 0 r‖ ≤ C * r ^ (1 - (k : ℤ))) ∧
      (‖v₁ r - eulerBasis k 1 r‖ ≤ C * r ^ (k : ℤ) ∧
        ‖v₁' r - eulerBasisDeriv k 1 r‖ ≤ C * r ^ ((k : ℤ) - 1)) ∧
      (‖v₂ r - eulerBasis k 2 r‖ ≤ C * r ^ ((k : ℤ) + 2) ∧
        ‖v₂' r - eulerBasisDeriv k 2 r‖ ≤ C * r ^ ((k : ℤ) + 1)) ∧
      (‖v₃ r - eulerBasis k 3 r‖ ≤ C * r ^ (-(k : ℤ)) ∧
        ‖v₃' r - eulerBasisDeriv k 3 r‖ ≤ C * r ^ (-(k : ℤ) - 1)) := by
    intro r hr
    have hr' : r ∈ Ioo 0 δ := ⟨hr.1, by linarith [hr.2, hS.pos]⟩
    have hr0 := hr.1
    have hL := (logFactor_facts (k := k) hr0 (hr.2.trans hδ2)).1
    obtain ⟨a0, a0'⟩ := hb₀ r hr'
    obtain ⟨a1, a1'⟩ := hb₁ r hr'
    obtain ⟨a2, a2'⟩ := hb₂ r hr'
    obtain ⟨a3, a3'⟩ := hb₃ r hr'
    have z : ∀ j : ℤ, 0 ≤ r ^ j := fun j ↦ (zpow_pos hr0 j).le
    refine ⟨⟨a0.trans (mono (mul_nonneg (z _) hL) ?_), a0'.trans (mono (z _) ?_)⟩,
      ⟨a1.trans (mono (z _) ?_), a1'.trans (mono (z _) ?_)⟩,
      ⟨a2.trans (mono (z _) ?_), a2'.trans (mono (z _) ?_)⟩,
      ⟨a3.trans (mono (z _) ?_), a3'.trans (mono (z _) ?_)⟩⟩ <;> linarith
  have hind := independence_of_bounds hk (u := ![v₀, v₁, v₂, v₃]) hδ0 hδ2 hC0 fun r hr ↦
    ⟨(hbounds r hr).1.1, (hbounds r hr).2.1.1, (hbounds r hr).2.2.1.1, (hbounds r hr).2.2.2.1⟩
  exact ⟨_, _, hu, ⟨δ / 2, ⟨hδ0, hδ2⟩, _, hbounds⟩, hind, fun v v' hv ↦
    hw.exists_eqOn_sum_of_isModeSolution isOpen_Ioi ordConnected_Ioi subset_rfl hu hind hv⟩

end GLSolvability
