/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
import GLSolvability.Infra.ModeOne.OriginColumn

/-!
# The origin basis of mode one

Node T2 of `BLUEPRINT.md` (Lemma 3.5 of the paper). Near `0` the mode-`1` system (3.9) of type 1,
`φ'' + (1/r + 2w'/w) φ' − r⁻² [[1, 2], [2, 1 + 2w²r²]] φ = 0`, is a perturbation of the Euler system
(3.13), `φ'' + (3/r) φ' − r⁻² [[1, 2], [2, 1]] φ = 0` (K3): by V8, `1/r + 2w'/w = 3/r − r/2 + O(r³)`
and `2w² = O(r²)`. Each Euler column `r⁻¹(1, −1)`, `r⁻¹ log r (1, −1)`, `r(1, 1)`, `r⁻³(1, 1)` is
the leading term of a solution of (3.9), with the remainders printed in (3.12): `O(r)`,
`O(r log r)`, `O(r³)`, `O(r⁻¹)`, and the corresponding derivative bounds. The construction is a
Volterra perturbation (M2) using the Euler Green operators after a gauge transformation
removes the first-order perturbation.

## Main results

* `GLSolvability.IsVortexProfile.exists_modeOne_origin_basis`
-/

open Set Filter Topology Real

namespace GLSolvability

open OriginEuler ModeOneOrigin

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

variable {w : ℝ → ℝ}

/-- A number bounded by `M r` for all small `r > 0` vanishes. -/
private theorem eq_zero_of_abs_le_mul {x M δ : ℝ} (hδ : 0 < δ) (h : ∀ r ∈ Ioc 0 δ, |x| ≤ M * r) :
    x = 0 := by
  by_contra hx
  have hx0 : 0 < |x| := abs_pos.mpr hx
  have hM : 0 < M := by
    rcases lt_or_ge 0 M with hM | hM
    · exact hM
    · have := h δ ⟨hδ, le_rfl⟩
      nlinarith
  have hr0 : 0 < min δ (|x| / (2 * M)) := lt_min hδ (by positivity)
  have h1 := h _ ⟨hr0, min_le_left _ _⟩
  have h2 : M * min δ (|x| / (2 * M)) ≤ |x| / 2 := by
    calc M * min δ (|x| / (2 * M)) ≤ M * (|x| / (2 * M)) :=
          mul_le_mul_of_nonneg_left (min_le_right _ _) hM.le
      _ = |x| / 2 := by field_simp
  linarith

/-- Pointwise facts on `(0, δ]`, `δ ≤ 1/2`. -/
private theorem log_facts {r δ : ℝ} (hδ2 : δ ≤ 1 / 2) (hr : r ∈ Ioc 0 δ) :
    0 < r ∧ r ≤ 1 / 2 ∧ |log r| = -log r ∧ 1 / 2 ≤ -log r ∧ r * -log r ≤ 1 := by
  have hr0 := hr.1
  have hr2 : r ≤ 1 / 2 := hr.2.trans hδ2
  have hneg : log r < 0 := Real.log_neg hr0 (by linarith)
  refine ⟨hr0, hr2, abs_of_neg hneg, ?_, ?_⟩
  · have h1 : log r ≤ log (1 / 2) := Real.log_le_log hr0 hr2
    rw [one_div, Real.log_inv] at h1
    have := Real.log_two_gt_d9
    norm_num at this
    linarith
  · have h1 := Real.log_le_sub_one_of_pos (inv_pos.mpr hr0)
    rw [Real.log_inv] at h1
    have : r * (r⁻¹ - 1) = 1 - r := by field_simp
    nlinarith

/-- **Scalar independence**: the projections of `∑ cᵢ uᵢ = 0` on `(1, 1)` and `(1, −1)` force
`c = 0`. -/
private theorem scalar_independence {c₀ c₁ c₂ c₃ C δ : ℝ} (hδ : 0 < δ) (hδ2 : δ ≤ 1 / 2) (hC :
    0 ≤ C)
    (hS : ∀ r ∈ Ioc 0 δ, |c₂ * r + c₃ * (r ^ 3)⁻¹| ≤
      |c₀| * (C * r) + |c₁| * (C * r * |log r|) + |c₂| * (C * r ^ 3) + |c₃| * (C / r))
    (hD : ∀ r ∈ Ioc 0 δ, |c₀ * r⁻¹ + c₁ * (r⁻¹ * log r)| ≤
      |c₀| * (C * r) + |c₁| * (C * r * |log r|) + |c₂| * (C * r ^ 3) + |c₃| * (C / r)) :
    c₀ = 0 ∧ c₁ = 0 ∧ c₂ = 0 ∧ c₃ = 0 := by
  have ha := abs_nonneg c₀
  have hb := abs_nonneg c₁
  have hc := abs_nonneg c₂
  have hd := abs_nonneg c₃
  -- `c₃ = 0`
  have h3 : c₃ = 0 := by
    refine eq_zero_of_abs_le_mul hδ (M := C * (|c₀| + |c₁| + |c₂| + |c₃|) + |c₂|) fun r hr ↦ ?_
    obtain ⟨hr0, hr2, hL, -, hrL⟩ := log_facts hδ2 hr
    have h := hS r hr
    rw [hL] at h
    have hA : |c₃| ≤ r ^ 3 * |c₂ * r + c₃ * (r ^ 3)⁻¹| + |c₂| * r ^ 4 := by
      calc |c₃| = |r ^ 3 * (c₂ * r + c₃ * (r ^ 3)⁻¹) - c₂ * r ^ 4| := by
            congr 1; field_simp; ring
        _ ≤ |r ^ 3 * (c₂ * r + c₃ * (r ^ 3)⁻¹)| + |c₂ * r ^ 4| := abs_sub _ _
        _ = r ^ 3 * |c₂ * r + c₃ * (r ^ 3)⁻¹| + |c₂| * r ^ 4 := by
            rw [abs_mul, abs_mul, abs_of_pos (pow_pos hr0 3), abs_of_pos (pow_pos hr0 4)]
    have e : r ^ 3 * (|c₀| * (C * r) + |c₁| * (C * r * -log r) + |c₂| * (C * r ^ 3) +
        |c₃| * (C / r)) = C * (|c₀| * r ^ 4 + |c₁| * (r ^ 3 * (r * -log r)) + |c₂| * r ^ 6 +
          |c₃| * r ^ 2) := by
      field_simp
    have h4 : r ^ 4 ≤ r := by nlinarith [pow_pos hr0 2, pow_pos hr0 3]
    have h6 : r ^ 6 ≤ r := by nlinarith [pow_pos hr0 2, pow_pos hr0 5]
    have h2 : r ^ 2 ≤ r := by nlinarith
    have h3' : r ^ 3 * (r * -log r) ≤ r := by
      have : r ^ 3 ≤ r := by nlinarith [pow_pos hr0 2]
      nlinarith [mul_le_mul_of_nonneg_left hrL (pow_pos hr0 3).le]
    have hin : |c₀| * r ^ 4 + |c₁| * (r ^ 3 * (r * -log r)) + |c₂| * r ^ 6 + |c₃| * r ^ 2 ≤
        (|c₀| + |c₁| + |c₂| + |c₃|) * r := by
      nlinarith [mul_le_mul_of_nonneg_left h4 ha, mul_le_mul_of_nonneg_left h3' hb,
        mul_le_mul_of_nonneg_left h6 hc, mul_le_mul_of_nonneg_left h2 hd]
    have hB := mul_le_mul_of_nonneg_left h (pow_pos hr0 3).le
    rw [e] at hB
    nlinarith [mul_le_mul_of_nonneg_left hin hC, mul_le_mul_of_nonneg_left h4 hc]
  subst h3
  -- `|c₀ + c₁ log t| ≤ M₁ t`
  have hlin : ∀ t ∈ Ioc 0 δ, |c₀ + c₁ * log t| ≤ C * (|c₀| + |c₁| + |c₂|) * t := by
    intro t ht
    obtain ⟨ht0, ht2, hL, -, htL⟩ := log_facts hδ2 ht
    have h := hD t ht
    rw [hL, abs_zero, zero_mul, add_zero] at h
    have e1 : c₀ + c₁ * log t = t * (c₀ * t⁻¹ + c₁ * (t⁻¹ * log t)) := by field_simp
    have e2 : t * (|c₀| * (C * t) + |c₁| * (C * t * -log t) + |c₂| * (C * t ^ 3)) =
        C * (|c₀| * t ^ 2 + |c₁| * (t * (t * -log t)) + |c₂| * t ^ 4) := by ring
    have h4 : t ^ 4 ≤ t := by nlinarith [pow_pos ht0 2, pow_pos ht0 3]
    have h2 : t ^ 2 ≤ t := by nlinarith
    have h1 : t * (t * -log t) ≤ t := by nlinarith
    have hin : |c₀| * t ^ 2 + |c₁| * (t * (t * -log t)) + |c₂| * t ^ 4 ≤
        (|c₀| + |c₁| + |c₂|) * t := by
      nlinarith [mul_le_mul_of_nonneg_left h2 ha, mul_le_mul_of_nonneg_left h1 hb,
        mul_le_mul_of_nonneg_left h4 hc]
    rw [e1, abs_mul, abs_of_pos ht0]
    have hB := mul_le_mul_of_nonneg_left h ht0.le
    rw [e2] at hB
    nlinarith [mul_le_mul_of_nonneg_left hin hC]
  set M₁ := C * (|c₀| + |c₁| + |c₂|) with hM₁
  have hM₁ : 0 ≤ M₁ := by positivity
  -- `c₁ = 0`
  have h1 : c₁ = 0 := by
    refine eq_zero_of_abs_le_mul hδ (M := 4 * M₁) fun r hr ↦ ?_
    obtain ⟨hr0, hr2, hL, hL2, -⟩ := log_facts hδ2 hr
    have hr2' : r ^ 2 ∈ Ioc 0 δ := ⟨pow_pos hr0 2, by nlinarith [hr.2]⟩
    have ha1 := hlin r hr
    have ha2 := hlin _ hr2'
    rw [Real.log_pow] at ha2
    have hsub : |c₁ * log r| ≤ 2 * M₁ * r := by
      have e : c₁ * log r = (c₀ + c₁ * ((2 : ℕ) * log r)) - (c₀ + c₁ * log r) := by
        push_cast; ring
      rw [e]
      have : M₁ * r ^ 2 ≤ M₁ * r := mul_le_mul_of_nonneg_left (by nlinarith) hM₁
      exact (abs_sub _ _).trans (by linarith)
    rw [abs_mul, hL] at hsub
    nlinarith [mul_le_mul_of_nonneg_left hL2 hb]
  subst h1
  -- `c₀ = 0`
  have h0 : c₀ = 0 := by
    refine eq_zero_of_abs_le_mul hδ (M := M₁) fun r hr ↦ ?_
    simpa using hlin r hr
  subst h0
  -- `c₂ = 0`
  have h2 : c₂ = 0 := by
    refine eq_zero_of_abs_le_mul hδ (M := C * |c₂|) fun r hr ↦ ?_
    obtain ⟨hr0, hr2, -, -, -⟩ := log_facts hδ2 hr
    have h := hS r hr
    simp only [zero_mul, add_zero, abs_zero, zero_add] at h
    rw [abs_mul, abs_of_pos hr0] at h
    have h3 : r ^ 3 ≤ r ^ 2 := by nlinarith [pow_pos hr0 2]
    have h2 : r ^ 2 ≤ r := by nlinarith
    have : |c₂| * r ≤ C * |c₂| * r ^ 2 * r := by nlinarith
    have hr' : |c₂| ≤ C * |c₂| * r ^ 2 := le_of_mul_le_mul_right (by linarith) hr0
    nlinarith [mul_le_mul_of_nonneg_left h2 (mul_nonneg hC hc)]
  exact ⟨rfl, rfl, h2, rfl⟩

/-- `|x ± y| ≤ 2e` from `|x|, |y| ≤ e`, multiplied by `c`. -/
private theorem abs_mul_add_le {c x y e : ℝ} (hx : |x| ≤ e) (hy : |y| ≤ e) :
    |c * (x + y)| ≤ 2 * (|c| * e) ∧ |c * (x - y)| ≤ 2 * (|c| * e) := by
  rw [abs_mul, abs_mul]
  constructor
  · nlinarith [abs_add_le x y, abs_nonneg c, mul_le_mul_of_nonneg_left
      ((abs_add_le x y).trans (add_le_add hx hy)) (abs_nonneg c)]
  · nlinarith [abs_sub x y, abs_nonneg c, mul_le_mul_of_nonneg_left
      ((abs_sub x y).trans (add_le_add hx hy)) (abs_nonneg c)]

/-- **Independence from the envelopes near `0`** (Lemma 3.5). -/
private theorem independence_of_bounds {u : Fin 4 → ℝ → ℝ²} {δ C : ℝ} (hδ : 0 < δ) (hδ2 : δ ≤ 1 / 2)
    (hC : 0 ≤ C)
    (hb : ∀ r ∈ Ioc 0 δ, ‖u 0 r - eulerBasis 1 0 r‖ ≤ C * r ∧
      ‖u 1 r - eulerBasis 1 1 r‖ ≤ C * r * |log r| ∧ ‖u 2 r - eulerBasis 1 2 r‖ ≤ C * r ^ 3 ∧
      ‖u 3 r - eulerBasis 1 3 r‖ ≤ C / r) :
    ∀ c : Fin 4 → ℝ, EqOn (∑ i, c i • u i) 0 (Ioi 0) → c = 0 := by
  intro c hc
  have comp : ∀ (v e : ℝ²) (j : Fin 2), |v j - e j| ≤ ‖v - e‖ := fun v e j ↦ by
    have := PiLp.norm_apply_le (v - e) j
    rwa [PiLp.sub_apply, Real.norm_eq_abs] at this
  have key : ∀ r ∈ Ioc 0 δ,
      |c 2 * r + c 3 * (r ^ 3)⁻¹| ≤ |c 0| * (C * r) + |c 1| * (C * r * |log r|) +
        |c 2| * (C * r ^ 3) + |c 3| * (C / r) ∧
      |c 0 * r⁻¹ + c 1 * (r⁻¹ * log r)| ≤ |c 0| * (C * r) + |c 1| * (C * r * |log r|) +
        |c 2| * (C * r ^ 3) + |c 3| * (C / r) := by
    intro r hr
    have h0 : ∑ i, c i • u i r = 0 := by
      have := hc hr.1
      simpa [Finset.sum_apply] using this
    have hx := congrArg (fun v : ℝ² ↦ v 0) h0
    have hy := congrArg (fun v : ℝ² ↦ v 1) h0
    simp only [Fin.sum_univ_four, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
      PiLp.zero_apply] at hx hy
    obtain ⟨b0, b1, b2, b3⟩ := hb r hr
    have E00 : (eulerBasis 1 0 r) 0 = r⁻¹ := by simp [eulerBasis]
    have E01 : (eulerBasis 1 0 r) 1 = -r⁻¹ := by simp [eulerBasis]
    have E10 : (eulerBasis 1 1 r) 0 = r⁻¹ * log r := by simp [eulerBasis]
    have E11 : (eulerBasis 1 1 r) 1 = -(r⁻¹ * log r) := by simp [eulerBasis]
    have E20 : (eulerBasis 1 2 r) 0 = r := by simp [eulerBasis]
    have E21 : (eulerBasis 1 2 r) 1 = r := by simp [eulerBasis]
    have E30 : (eulerBasis 1 3 r) 0 = (r ^ 3)⁻¹ := by simp [eulerBasis]
    have E31 : (eulerBasis 1 3 r) 1 = (r ^ 3)⁻¹ := by simp [eulerBasis]
    have a00 := (comp _ _ 0).trans b0
    have a01 := (comp _ _ 1).trans b0
    have a10 := (comp _ _ 0).trans b1
    have a11 := (comp _ _ 1).trans b1
    have a20 := (comp _ _ 0).trans b2
    have a21 := (comp _ _ 1).trans b2
    have a30 := (comp _ _ 0).trans b3
    have a31 := (comp _ _ 1).trans b3
    rw [E00] at a00
    rw [E01] at a01
    rw [E10] at a10
    rw [E11] at a11
    rw [E20] at a20
    rw [E21] at a21
    rw [E30] at a30
    rw [E31] at a31
    obtain ⟨p0, m0⟩ := abs_mul_add_le (c := c 0) a00 a01
    obtain ⟨p1, m1⟩ := abs_mul_add_le (c := c 1) a10 a11
    obtain ⟨p2, m2⟩ := abs_mul_add_le (c := c 2) a20 a21
    obtain ⟨p3, m3⟩ := abs_mul_add_le (c := c 3) a30 a31
    rw [abs_le] at p0 m0 p1 m1 p2 m2 p3 m3
    refine ⟨abs_le.mpr ⟨?_, ?_⟩, abs_le.mpr ⟨?_, ?_⟩⟩
    · linarith [p0.1, p1.1, p2.1, p3.1]
    · linarith [p0.2, p1.2, p2.2, p3.2]
    · linarith [m0.1, m1.1, m2.1, m3.1]
    · linarith [m0.2, m1.2, m2.2, m3.2]
  obtain ⟨h0, h1, h2, h3⟩ := scalar_independence hδ hδ2 hC (fun r hr ↦ (key r hr).1)
    fun r hr ↦ (key r hr).2
  funext i
  fin_cases i
  exacts [h0, h1, h2, h3]

/-- **Paper Lemma 3.5** (blueprint T2): four solutions `u i` of (3.9) on `(0, ∞)` with
`u i = eulerBasis 1 i + O(envelope)` near `0`, as in (3.12), with derivative bounds; they are
linearly independent and span the solutions of (3.9) on `(0, ∞)`. -/
theorem IsVortexProfile.exists_modeOne_origin_basis (hw : IsVortexProfile w) :
    ∃ u u' : Fin 4 → ℝ → ℝ², (∀ i, IsModeSolution w 1 1 (Ioi 0) 0 (u i) (u' i)) ∧
      (∃ δ ∈ Ioc (0 : ℝ) (1 / 2), ∃ C : ℝ, ∀ r ∈ Ioc 0 δ,
        (‖u 0 r - eulerBasis 1 0 r‖ ≤ C * r ∧ ‖u' 0 r - eulerBasisDeriv 1 0 r‖ ≤ C) ∧
        (‖u 1 r - eulerBasis 1 1 r‖ ≤ C * r * |log r| ∧
          ‖u' 1 r - eulerBasisDeriv 1 1 r‖ ≤ C * |log r|) ∧
        (‖u 2 r - eulerBasis 1 2 r‖ ≤ C * r ^ 3 ∧ ‖u' 2 r - eulerBasisDeriv 1 2 r‖ ≤ C * r ^ 2) ∧
        (‖u 3 r - eulerBasis 1 3 r‖ ≤ C / r ∧ ‖u' 3 r - eulerBasisDeriv 1 3 r‖ ≤ C / r ^ 2)) ∧
      (∀ c : Fin 4 → ℝ, EqOn (∑ i, c i • u i) 0 (Ioi 0) → c = 0) ∧
      ∀ v v' : ℝ → ℝ², IsModeSolution w 1 1 (Ioi 0) 0 v v' →
        ∃ c : Fin 4 → ℝ, EqOn v (∑ i, c i • u i) (Ioi 0) ∧ EqOn v' (∑ i, c i • u' i) (Ioi 0) := by
  obtain ⟨α, K, δ, hS⟩ := exists_columnSetup hw
  obtain ⟨C₀, hC₀, v₀, v₀', hv₀, hb₀⟩ := column_zero hw hS
  obtain ⟨C₁, hC₁, v₁, v₁', hv₁, hb₁⟩ := column_one hw hS
  obtain ⟨C₂, hC₂, v₂, v₂', hv₂, hb₂⟩ := column_two hw hS
  obtain ⟨C₃, hC₃, v₃, v₃', hv₃, hb₃⟩ := column_three hw hS
  have hC0 : 0 ≤ C₀ + C₁ + C₂ + C₃ := by linarith
  have hu : ∀ i, IsModeSolution w 1 1 (Ioi 0) 0 (![v₀, v₁, v₂, v₃] i)
      (![v₀', v₁', v₂', v₃'] i) := by
    intro i
    fin_cases i
    exacts [hv₀, hv₁, hv₂, hv₃]
  have hδ0 : 0 < δ / 2 := half_pos hS.pos
  have hδ2 : δ / 2 ≤ 1 / 2 := by linarith [hS.le_half, hS.pos]
  have hbounds : ∀ r ∈ Ioc 0 (δ / 2),
      (‖v₀ r - eulerBasis 1 0 r‖ ≤ (C₀ + C₁ + C₂ + C₃) * r ∧
        ‖v₀' r - eulerBasisDeriv 1 0 r‖ ≤ C₀ + C₁ + C₂ + C₃) ∧
      (‖v₁ r - eulerBasis 1 1 r‖ ≤ (C₀ + C₁ + C₂ + C₃) * r * |log r| ∧
        ‖v₁' r - eulerBasisDeriv 1 1 r‖ ≤ (C₀ + C₁ + C₂ + C₃) * |log r|) ∧
      (‖v₂ r - eulerBasis 1 2 r‖ ≤ (C₀ + C₁ + C₂ + C₃) * r ^ 3 ∧
        ‖v₂' r - eulerBasisDeriv 1 2 r‖ ≤ (C₀ + C₁ + C₂ + C₃) * r ^ 2) ∧
      (‖v₃ r - eulerBasis 1 3 r‖ ≤ (C₀ + C₁ + C₂ + C₃) / r ∧
        ‖v₃' r - eulerBasisDeriv 1 3 r‖ ≤ (C₀ + C₁ + C₂ + C₃) / r ^ 2) := by
    intro r hr
    have hr' : r ∈ Ioo 0 δ := ⟨hr.1, by linarith [hr.2, hS.pos]⟩
    have hr0 := hr.1
    have hlog : 0 ≤ |log r| := abs_nonneg _
    obtain ⟨a0, a0'⟩ := hb₀ r hr'
    obtain ⟨a1, a1'⟩ := hb₁ r hr'
    obtain ⟨a2, a2'⟩ := hb₂ r hr'
    obtain ⟨a3, a3'⟩ := hb₃ r hr'
    refine ⟨⟨a0.trans ?_, a0'.trans ?_⟩, ⟨a1.trans ?_, a1'.trans ?_⟩, ⟨a2.trans ?_, a2'.trans ?_⟩,
      ⟨a3.trans ?_, a3'.trans ?_⟩⟩
    · exact mul_le_mul_of_nonneg_right (by linarith) hr0.le
    · linarith
    · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) hr0.le) hlog
    · exact mul_le_mul_of_nonneg_right (by linarith) hlog
    · exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    · exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    · exact div_le_div_of_nonneg_right (by linarith) hr0.le
    · exact div_le_div_of_nonneg_right (by linarith) (by positivity)
  have hind := independence_of_bounds (u := ![v₀, v₁, v₂, v₃]) hδ0 hδ2 hC0 fun r hr ↦
    ⟨(hbounds r hr).1.1, (hbounds r hr).2.1.1, (hbounds r hr).2.2.1.1, (hbounds r hr).2.2.2.1⟩
  exact ⟨_, _, hu, ⟨δ / 2, ⟨hδ0, hδ2⟩, _, hbounds⟩, hind, fun v v' hv ↦
    hw.exists_eqOn_sum_of_isModeSolution isOpen_Ioi ordConnected_Ioi subset_rfl hu hind hv⟩

end GLSolvability
