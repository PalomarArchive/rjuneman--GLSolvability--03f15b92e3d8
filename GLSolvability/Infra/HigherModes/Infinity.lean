/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
import GLSolvability.Infra.HigherModes.InfinityExponential
import GLSolvability.Infra.HigherModes.InfinityIndependence

/-!
# The basis of the modes `k ≥ 2` at infinity

Node H2 of `BLUEPRINT.md` (Lemma 4.6 of the paper). Near `∞` the mode-`k` system (4.9) of type 1
is asymptotic to (4.14)–(4.15): the first component sees the Euler operator
`E_k = ∂² + r⁻¹∂ − k² r⁻²` (kernel `r^{±k}`), the second the modified Bessel operator
`∂² + r⁻¹∂ − 2` (`r^{−1/2} e^{±√2 r}`). The four columns of (4.13) are
* `(r^{−k} + O(r^{−k−2}), −k r^{−k−2} + O(r^{−k−4}))`,
* `(r^k + O(r^{k−2}), −k r^{k−2} + O(r^{k−4}))`,
* `(k r^{−5/2} e^{√2 r}(1 + O(r⁻¹)), r^{−1/2} e^{√2 r}(1 + O(r⁻¹)))` and the same with `e^{−√2 r}`,
each with derivative bounds. There is no resonance at the first correction, since
`E_k[r^{k−2}] = (4 − 4k) r^{k−4} ≠ 0` and `E_k[r^{−k−2}] = (4k + 4) r^{−k−4} ≠ 0`.

## Main results

* `GLSolvability.IsVortexProfile.exists_highMode_infinity_basis`
-/

open Set Real

namespace GLSolvability

open HigherModeInfinity ModeOneInfinity

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

variable {w : ℝ → ℝ}

/-- **Paper Lemma 4.6** (blueprint H2): for `k ≥ 2`, four solutions `u i` of (4.9) on `(0, ∞)`
with, for `r ≥ R₀`, the componentwise asymptotics (4.13) and the corresponding derivative bounds;
they are linearly independent and span the solutions of (4.9) on `(0, ∞)`. -/
theorem IsVortexProfile.exists_highMode_infinity_basis (hw : IsVortexProfile w) {k : ℕ}
    (hk : 2 ≤ k) :
    ∃ u u' : Fin 4 → ℝ → ℝ², (∀ i, IsModeSolution w k 1 (Ioi 0) 0 (u i) (u' i)) ∧
      (∃ R₀ ≥ (1 : ℝ), ∃ C : ℝ, ∀ r, R₀ ≤ r →
        (|u 0 r 0 - r ^ (-(k : ℤ))| ≤ C * r ^ (-(k : ℤ) - 2) ∧
          |u 0 r 1 + k * r ^ (-(k : ℤ) - 2)| ≤ C * r ^ (-(k : ℤ) - 4) ∧
          |u' 0 r 0 + k * r ^ (-(k : ℤ) - 1)| ≤ C * r ^ (-(k : ℤ) - 3) ∧
          |u' 0 r 1 - k * (k + 2) * r ^ (-(k : ℤ) - 3)| ≤ C * r ^ (-(k : ℤ) - 5)) ∧
        (|u 1 r 0 - r ^ (k : ℤ)| ≤ C * r ^ ((k : ℤ) - 2) ∧
          |u 1 r 1 + k * r ^ ((k : ℤ) - 2)| ≤ C * r ^ ((k : ℤ) - 4) ∧
          |u' 1 r 0 - k * r ^ ((k : ℤ) - 1)| ≤ C * r ^ ((k : ℤ) - 3) ∧
          |u' 1 r 1 + k * (k - 2) * r ^ ((k : ℤ) - 3)| ≤ C * r ^ ((k : ℤ) - 5)) ∧
        (|u 2 r 0 - k * (r ^ (-(5 / 2 : ℝ)) * exp (√2 * r))| ≤
            C * (r ^ (-(7 / 2 : ℝ)) * exp (√2 * r)) ∧
          |u 2 r 1 - r ^ (-(1 / 2 : ℝ)) * exp (√2 * r)| ≤
            C * (r ^ (-(3 / 2 : ℝ)) * exp (√2 * r)) ∧
          |u' 2 r 0 - √2 * k * (r ^ (-(5 / 2 : ℝ)) * exp (√2 * r))| ≤
            C * (r ^ (-(7 / 2 : ℝ)) * exp (√2 * r)) ∧
          |u' 2 r 1 - √2 * (r ^ (-(1 / 2 : ℝ)) * exp (√2 * r))| ≤
            C * (r ^ (-(3 / 2 : ℝ)) * exp (√2 * r))) ∧
        (|u 3 r 0 - k * (r ^ (-(5 / 2 : ℝ)) * exp (-(√2 * r)))| ≤
            C * (r ^ (-(7 / 2 : ℝ)) * exp (-(√2 * r))) ∧
          |u 3 r 1 - r ^ (-(1 / 2 : ℝ)) * exp (-(√2 * r))| ≤
            C * (r ^ (-(3 / 2 : ℝ)) * exp (-(√2 * r))) ∧
          |u' 3 r 0 + √2 * k * (r ^ (-(5 / 2 : ℝ)) * exp (-(√2 * r)))| ≤
            C * (r ^ (-(7 / 2 : ℝ)) * exp (-(√2 * r))) ∧
          |u' 3 r 1 + √2 * (r ^ (-(1 / 2 : ℝ)) * exp (-(√2 * r)))| ≤
            C * (r ^ (-(3 / 2 : ℝ)) * exp (-(√2 * r))))) ∧
      (∀ c : Fin 4 → ℝ, EqOn (∑ i, c i • u i) 0 (Ioi 0) → c = 0) ∧
      ∀ v v' : ℝ → ℝ², IsModeSolution w k 1 (Ioi 0) 0 v v' →
        ∃ c : Fin 4 → ℝ, EqOn v (∑ i, c i • u i) (Ioi 0) ∧ EqOn v' (∑ i, c i • u' i) (Ioi 0) := by
  obtain ⟨Cs₀, hCs₀⟩ := hw.exists_sharp_infinity
  set Cs := max Cs₀ 0 with hCsdef
  have hCs : 0 ≤ Cs := le_max_right _ _
  have hsharp : ∀ s, 1 ≤ s →
      |delta w s| ≤ Cs / s ^ 4 ∧ |deriv w s / w s - 1 / s ^ 3| ≤ Cs / s ^ 5 := by
    intro s hs
    obtain ⟨h1, h2, -⟩ := hCs₀ s hs
    have hs0 : 0 < s := by linarith
    exact ⟨h1.trans (by gcongr; exact le_max_left _ _),
      h2.trans (by gcongr; exact le_max_left _ _)⟩
  have hk1 : 1 ≤ k := by omega
  have hk2 : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hksq := sq_nonneg (k : ℝ)
  set R : ℝ := 20 * ((k : ℝ) ^ 2 + Cs + 1) with hRdef
  have hR10 : 10 * ((k : ℝ) ^ 2 + Cs + 1) ≤ R := by rw [hRdef]; linarith
  have hR1 : 1 ≤ R := by rw [hRdef]; linarith
  have hR0 : 0 < R := by linarith
  obtain ⟨C₀, v₀, v₀', hv₀, hb₀⟩ := exists_column_algK hw hk (m := -(k : ℝ)) (by ring)
    (by intro h; linarith) hCs hsharp hR10 (eulerKGreen_poly_decay k hR1)
  obtain ⟨C₁, v₁, v₁', hv₁, hb₁⟩ := exists_column_algK hw hk (m := (k : ℝ)) rfl
    (by intro h; linarith) hCs hsharp hR10 (eulerKGreen_poly_grow hk hR1)
  obtain ⟨C₂, v₂, v₂', hv₂, hb₂⟩ := exists_column_growK hw hk1 hCs hsharp le_rfl
  obtain ⟨C₃, v₃, v₃', hv₃, hb₃⟩ := exists_column_decayK hw hk1 hCs hsharp le_rfl
  have ext : ∀ {v v' : ℝ → ℝ²}, IsModeSolution w k 1 (Ioi R) 0 v v' →
      ∃ z z' : ℝ → ℝ², IsModeSolution w k 1 (Ioi 0) 0 z z' ∧ EqOn v z (Ioi R) ∧
        EqOn v' z' (Ioi R) :=
    fun hv ↦ hw.exists_isModeSolution_extend isOpen_Ioi ordConnected_Ioi subset_rfl
      continuousOn_const isOpen_Ioi ordConnected_Ioi (Ioi_subset_Ioi hR0.le) nonempty_Ioi hv
  obtain ⟨z₀, z₀', hz₀, e₀, e₀'⟩ := ext hv₀
  obtain ⟨z₁, z₁', hz₁, e₁, e₁'⟩ := ext hv₁
  obtain ⟨z₂, z₂', hz₂, e₂, e₂'⟩ := ext hv₂
  obtain ⟨z₃, z₃', hz₃, e₃, e₃'⟩ := ext hv₃
  have hb₀' := fun r (hr : R < r) ↦ by
    have := hb₀ r hr
    rw [e₀ (show r ∈ Ioi R from hr), e₀' (show r ∈ Ioi R from hr)] at this
    exact this
  have hb₁' := fun r (hr : R < r) ↦ by
    have := hb₁ r hr
    rw [e₁ (show r ∈ Ioi R from hr), e₁' (show r ∈ Ioi R from hr)] at this
    exact this
  have hb₂' := fun r (hr : R < r) ↦ by
    have := hb₂ r hr
    rw [e₂ (show r ∈ Ioi R from hr), e₂' (show r ∈ Ioi R from hr)] at this
    exact this
  have hb₃' := fun r (hr : R < r) ↦ by
    have := hb₃ r hr
    rw [e₃ (show r ∈ Ioi R from hr), e₃' (show r ∈ Ioi R from hr)] at this
    exact this
  have hsol : ∀ i, IsModeSolution w k 1 (Ioi 0) 0
      ((![z₀, z₁, z₂, z₃] : Fin 4 → ℝ → ℝ²) i) ((![z₀', z₁', z₂', z₃'] : Fin 4 → ℝ → ℝ²) i) := by
    intro i
    fin_cases i
    · exact hz₀
    · exact hz₁
    · exact hz₂
    · exact hz₃
  have hind : ∀ c : Fin 4 → ℝ,
      EqOn (∑ i, c i • (![z₀, z₁, z₂, z₃] : Fin 4 → ℝ → ℝ²) i) 0 (Ioi 0) → c = 0 :=
    highMode_independent hk1 hR1 (fun r hr ↦ ⟨(hb₀' r hr).1, (hb₀' r hr).2.1⟩)
      (fun r hr ↦ ⟨(hb₁' r hr).1, (hb₁' r hr).2.1⟩) (fun r hr ↦ (hb₂' r hr).2.1)
      (fun r hr ↦ ⟨(hb₃' r hr).1, (hb₃' r hr).2.1⟩)
  refine ⟨![z₀, z₁, z₂, z₃], ![z₀', z₁', z₂', z₃'], hsol,
    ⟨R + 1, by linarith, max C₀ (max C₁ (max C₂ C₃)), fun r hr ↦ ?_⟩, hind,
    fun v v' hv ↦ hw.exists_eqOn_sum_of_isModeSolution isOpen_Ioi ordConnected_Ioi subset_rfl
      hsol hind hv⟩
  have hrR : R < r := by linarith
  have hr0 : 0 < r := hR0.trans hrR
  have hC₀ : C₀ ≤ max C₀ (max C₁ (max C₂ C₃)) := le_max_left _ _
  have hC₁ : C₁ ≤ max C₀ (max C₁ (max C₂ C₃)) := (le_max_left _ _).trans (le_max_right _ _)
  have hC₂ : C₂ ≤ max C₀ (max C₁ (max C₂ C₃)) :=
    ((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
  have hC₃ : C₃ ≤ max C₀ (max C₁ (max C₂ C₃)) :=
    ((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
  have L : ∀ {a C C' X : ℝ}, a ≤ C * X → C ≤ C' → 0 ≤ X → a ≤ C' * X :=
    fun h hC hX ↦ h.trans (mul_le_mul_of_nonneg_right hC hX)
  obtain ⟨a1, a2, a3, a4⟩ := hb₀' r hrR
  obtain ⟨b1, b2, b3, b4⟩ := hb₁' r hrR
  obtain ⟨d1, d2, d3, d4⟩ := hb₂' r hrR
  obtain ⟨f1, f2, f3, f4⟩ := hb₃' r hrR
  have p1 : 0 ≤ r ^ (-(7 / 2 : ℝ)) * exp (√2 * r) := by positivity
  have p2 : 0 ≤ r ^ (-(3 / 2 : ℝ)) * exp (√2 * r) := by positivity
  have p3 : 0 ≤ r ^ (-(7 / 2 : ℝ)) * exp (-(√2 * r)) := by positivity
  have p4 : 0 ≤ r ^ (-(3 / 2 : ℝ)) * exp (-(√2 * r)) := by positivity
  have P : ∀ a : ℝ, 0 ≤ r ^ a := fun a ↦ (Real.rpow_pos_of_pos hr0 a).le
  rw [show z₀' r 0 - -(k : ℝ) * r ^ (-(k : ℝ) - 1) = z₀' r 0 + k * r ^ (-(k : ℝ) - 1) by ring]
    at a3
  rw [show z₀' r 1 + k * (-(k : ℝ) - 2) * r ^ (-(k : ℝ) - 3) =
    z₀' r 1 - k * (k + 2) * r ^ (-(k : ℝ) - 3) by ring] at a4
  have Z : ∀ (n : ℤ) (x : ℝ), (n : ℝ) = x → r ^ n = r ^ x := fun n x h ↦ by
    rw [← h, Real.rpow_intCast]
  rw [Z (-(k : ℤ)) (-(k : ℝ)) (by rw [Int.cast_neg, Int.cast_natCast]),
    Z (-(k : ℤ) - 1) (-(k : ℝ) - 1) (by rw [Int.cast_sub, Int.cast_neg, Int.cast_natCast,
      Int.cast_one]),
    Z (-(k : ℤ) - 2) (-(k : ℝ) - 2) (by rw [Int.cast_sub, Int.cast_neg, Int.cast_natCast,
      Int.cast_ofNat]),
    Z (-(k : ℤ) - 3) (-(k : ℝ) - 3) (by rw [Int.cast_sub, Int.cast_neg, Int.cast_natCast,
      Int.cast_ofNat]),
    Z (-(k : ℤ) - 4) (-(k : ℝ) - 4) (by rw [Int.cast_sub, Int.cast_neg, Int.cast_natCast,
      Int.cast_ofNat]),
    Z (-(k : ℤ) - 5) (-(k : ℝ) - 5) (by rw [Int.cast_sub, Int.cast_neg, Int.cast_natCast,
      Int.cast_ofNat]),
    Z (k : ℤ) (k : ℝ) (by rw [Int.cast_natCast]),
    Z ((k : ℤ) - 1) ((k : ℝ) - 1) (by rw [Int.cast_sub, Int.cast_natCast, Int.cast_one]),
    Z ((k : ℤ) - 2) ((k : ℝ) - 2) (by rw [Int.cast_sub, Int.cast_natCast, Int.cast_ofNat]),
    Z ((k : ℤ) - 3) ((k : ℝ) - 3) (by rw [Int.cast_sub, Int.cast_natCast, Int.cast_ofNat]),
    Z ((k : ℤ) - 4) ((k : ℝ) - 4) (by rw [Int.cast_sub, Int.cast_natCast, Int.cast_ofNat]),
    Z ((k : ℤ) - 5) ((k : ℝ) - 5) (by rw [Int.cast_sub, Int.cast_natCast, Int.cast_ofNat])]
  exact ⟨⟨L a1 hC₀ (P _), L a2 hC₀ (P _), L a3 hC₀ (P _), L a4 hC₀ (P _)⟩,
    ⟨L b1 hC₁ (P _), L b2 hC₁ (P _), L b3 hC₁ (P _), L b4 hC₁ (P _)⟩,
    ⟨L d1 hC₂ p1, L d2 hC₂ p2, L d3 hC₂ p1, L d4 hC₂ p2⟩,
    ⟨L f1 hC₃ p3, L f2 hC₃ p4, L f3 hC₃ p3, L f4 hC₃ p4⟩⟩

end GLSolvability
