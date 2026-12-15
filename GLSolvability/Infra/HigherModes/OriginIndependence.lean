/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
import GLSolvability.Infra.HigherModes.OriginColumns

/-!
# Independence of the origin columns for the modes `k ≥ 2`

Node H1 of `BLUEPRINT.md` (Lemma 4.5 of the paper with erratum E-2).

If `∑ cᵢ uᵢ = 0` and the `uᵢ` have the envelopes of H1 near `0`, then the projections on `(1, 1)`
and `(1, −1)` give, with `x = r^k ≤ r²`, `|c₂ x + c₃ x⁻¹ r⁻²|, |c₀ x⁻¹ + c₁ x r⁻²| ≤ B(r)`, and the
four coefficients vanish in the order `c₃, c₀, c₁, c₂`.

## Main results

* `OriginEnvelopes`
* `singular_coeffs_eq_zero`
* `independence_of_bounds`
-/

open Set Filter Topology Real

namespace GLSolvability.HigherModeOrigin

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

/-- A number bounded by `M r` for all small `r > 0` vanishes. (Copied from the private
`eq_zero_of_abs_le_mul` of `Infra/ModeOne/Origin.lean`.) -/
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

/-- The envelope sum `B(r)` of the independence argument. -/
private noncomputable def envSum (c₀ c₁ c₂ c₃ C x L r : ℝ) : ℝ :=
  |c₀| * (C * (r ^ 2 * x⁻¹ * L)) + |c₁| * (C * x) + |c₂| * (C * (x * r ^ 2)) + |c₃| * (C * x⁻¹)

/-- Elementary facts for the scalar arguments. -/
private theorem scalar_facts {r x L : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1) (hx0 : 0 < x) (hx : x ≤ r ^ 2)
    (hL0 : 0 ≤ L) (hL : r ^ 2 * L ≤ r) :
    r ^ 2 ≤ r ∧ r ^ 2 * (r ^ 2 * L) ≤ r ∧ x ^ 2 * r ^ 2 ≤ r ∧ x ^ 2 * r ^ 4 ≤ r ∧ x ^ 2 ≤ r ∧
      x * r ≤ r ∧ x * r⁻¹ ≤ r := by
  have h2 : r ^ 2 ≤ r := by nlinarith
  have hr2 : r ^ 2 ≤ 1 := by nlinarith
  have hx2 : x ^ 2 ≤ r ^ 2 * r ^ 2 := by
    rw [sq x]; exact mul_le_mul hx hx hx0.le (by positivity)
  have hx1 : x ^ 2 ≤ 1 := hx2.trans (by nlinarith)
  refine ⟨h2, ?_, ?_, ?_, by nlinarith, ?_, ?_⟩
  · calc r ^ 2 * (r ^ 2 * L) ≤ 1 * r := mul_le_mul hr2 hL (by positivity) zero_le_one
      _ = r := one_mul r
  · calc x ^ 2 * r ^ 2 ≤ 1 * r := mul_le_mul hx1 h2 (by positivity) zero_le_one
      _ = r := one_mul r
  · calc x ^ 2 * r ^ 4 ≤ 1 * r := mul_le_mul hx1 (by nlinarith) (by positivity) zero_le_one
      _ = r := one_mul r
  · calc x * r ≤ 1 * r := mul_le_mul_of_nonneg_right (hx.trans hr2) hr0.le
      _ = r := one_mul r
  · rw [mul_inv_le_iff₀ hr0]; nlinarith

/-- **The singular coefficients vanish** (scalar form): if the projections on `(1, 1)` and
`(1, −1)` are `O(B(r) + M r⁻¹)`, then `c₃ = c₀ = 0`. -/
private theorem scalar_singular {c₀ c₁ c₂ c₃ C M δ : ℝ} {X L : ℝ → ℝ} (hδ : 0 < δ) (hC : 0 ≤ C)
    (hM : 0 ≤ M)
    (hf : ∀ r ∈ Ioc 0 δ, 0 < r ∧ r ≤ 1 ∧ 0 < X r ∧ X r ≤ r ^ 2 ∧ 0 ≤ L r ∧ r ^ 2 * L r ≤ r)
    (hQ : ∀ r ∈ Ioc 0 δ, |c₂ * X r + c₃ * ((X r)⁻¹ * (r ^ 2)⁻¹)| ≤
      envSum c₀ c₁ c₂ c₃ C (X r) (L r) r + M * r⁻¹)
    (hP : ∀ r ∈ Ioc 0 δ, |c₀ * (X r)⁻¹ + c₁ * (X r * (r ^ 2)⁻¹)| ≤
      envSum c₀ c₁ c₂ c₃ C (X r) (L r) r + M * r⁻¹) :
    c₃ = 0 ∧ c₀ = 0 := by
  have ha := abs_nonneg c₀
  have hb := abs_nonneg c₁
  have hc := abs_nonneg c₂
  have hd := abs_nonneg c₃
  set S := |c₀| + |c₁| + |c₂| + |c₃| with hS
  -- `c₃ = 0`
  have h3 : c₃ = 0 := by
    refine eq_zero_of_abs_le_mul hδ (M := C * S + M + |c₂|) fun r hr ↦ ?_
    obtain ⟨hr0, hr1, hx0, hx, hL0, hL⟩ := hf r hr
    have h := hQ r hr
    set x := X r with hx_def
    obtain ⟨f1, f2, f3, f4, -, f6, -⟩ := scalar_facts hr0 hr1 hx0 hx hL0 hL
    have e1 : c₃ = x * r ^ 2 * (c₂ * x + c₃ * (x⁻¹ * (r ^ 2)⁻¹)) - c₂ * (x ^ 2 * r ^ 2) := by
      field_simp; ring
    have e2 : x * r ^ 2 * (envSum c₀ c₁ c₂ c₃ C x (L r) r + M * r⁻¹) =
        C * (|c₀| * (r ^ 2 * (r ^ 2 * L r)) + |c₁| * (x ^ 2 * r ^ 2) + |c₂| * (x ^ 2 * r ^ 4) +
          |c₃| * r ^ 2) + M * (x * r) := by
      simp only [envSum]; field_simp
    have hxr : 0 < x * r ^ 2 := by positivity
    have hB := mul_le_mul_of_nonneg_left h hxr.le
    rw [e2] at hB
    have hin : |c₀| * (r ^ 2 * (r ^ 2 * L r)) + |c₁| * (x ^ 2 * r ^ 2) + |c₂| * (x ^ 2 * r ^ 4) +
        |c₃| * r ^ 2 ≤ S * r := by
      have := mul_le_mul_of_nonneg_left f2 ha
      have := mul_le_mul_of_nonneg_left f3 hb
      have := mul_le_mul_of_nonneg_left f4 hc
      have := mul_le_mul_of_nonneg_left f1 hd
      rw [hS]; linarith
    calc |c₃| = |x * r ^ 2 * (c₂ * x + c₃ * (x⁻¹ * (r ^ 2)⁻¹)) - c₂ * (x ^ 2 * r ^ 2)| :=
          congrArg _ e1
      _ ≤ |x * r ^ 2 * (c₂ * x + c₃ * (x⁻¹ * (r ^ 2)⁻¹))| + |c₂ * (x ^ 2 * r ^ 2)| := abs_sub _ _
      _ ≤ C * (S * r) + M * r + |c₂| * r := by
          rw [abs_mul, abs_of_pos hxr, abs_mul, abs_of_pos (by positivity : 0 < x ^ 2 * r ^ 2)]
          have := mul_le_mul_of_nonneg_left hin hC
          have := mul_le_mul_of_nonneg_left f3 hc
          have := mul_le_mul_of_nonneg_left f6 hM
          linarith
      _ = (C * S + M + |c₂|) * r := by ring
  subst h3
  -- `c₀ = 0`
  refine ⟨rfl, eq_zero_of_abs_le_mul hδ (M := C * S + M + |c₁|) fun r hr ↦ ?_⟩
  obtain ⟨hr0, hr1, hx0, hx, hL0, hL⟩ := hf r hr
  have h := hP r hr
  set x := X r with hx_def
  obtain ⟨f1, f2, f3, f4, f5, -, f7⟩ := scalar_facts hr0 hr1 hx0 hx hL0 hL
  have e1 : c₀ = x * (c₀ * x⁻¹ + c₁ * (x * (r ^ 2)⁻¹)) - c₁ * (x ^ 2 * (r ^ 2)⁻¹) := by
    field_simp; ring
  have e2 : x * (envSum c₀ c₁ c₂ 0 C x (L r) r + M * r⁻¹) = C * (|c₀| * (r ^ 2 * L r) +
      |c₁| * x ^ 2 + |c₂| * (x ^ 2 * r ^ 2)) + M * (x * r⁻¹) := by
    simp only [envSum, abs_zero, zero_mul, add_zero]; field_simp
  have hB := mul_le_mul_of_nonneg_left h hx0.le
  rw [e2] at hB
  have g2 : x ^ 2 * (r ^ 2)⁻¹ ≤ r := by
    rw [mul_inv_le_iff₀ (by positivity)]; nlinarith
  have hin : |c₀| * (r ^ 2 * L r) + |c₁| * x ^ 2 + |c₂| * (x ^ 2 * r ^ 2) ≤ S * r := by
    have := mul_le_mul_of_nonneg_left hL ha
    have := mul_le_mul_of_nonneg_left f5 hb
    have := mul_le_mul_of_nonneg_left f3 hc
    rw [hS]; simp only [abs_zero]; linarith
  calc |c₀| = |x * (c₀ * x⁻¹ + c₁ * (x * (r ^ 2)⁻¹)) - c₁ * (x ^ 2 * (r ^ 2)⁻¹)| :=
        congrArg _ e1
    _ ≤ |x * (c₀ * x⁻¹ + c₁ * (x * (r ^ 2)⁻¹))| + |c₁ * (x ^ 2 * (r ^ 2)⁻¹)| := abs_sub _ _
    _ ≤ C * (S * r) + M * r + |c₁| * r := by
        rw [abs_mul, abs_of_pos hx0, abs_mul, abs_of_pos (by positivity : 0 < x ^ 2 * (r ^ 2)⁻¹)]
        have := mul_le_mul_of_nonneg_left hin hC
        have := mul_le_mul_of_nonneg_left g2 hb
        have := mul_le_mul_of_nonneg_left f7 hM
        linarith
    _ = (C * S + M + |c₁|) * r := by ring

/-- **Scalar independence** for `k ≥ 2`. -/
private theorem scalar_independence {c₀ c₁ c₂ c₃ C δ : ℝ} {X L : ℝ → ℝ} (hδ : 0 < δ) (hC : 0 ≤ C)
    (hf : ∀ r ∈ Ioc 0 δ, 0 < r ∧ r ≤ 1 ∧ 0 < X r ∧ X r ≤ r ^ 2 ∧ 0 ≤ L r ∧ r ^ 2 * L r ≤ r)
    (hQ : ∀ r ∈ Ioc 0 δ,
      |c₂ * X r + c₃ * ((X r)⁻¹ * (r ^ 2)⁻¹)| ≤ envSum c₀ c₁ c₂ c₃ C (X r) (L r) r)
    (hP : ∀ r ∈ Ioc 0 δ,
      |c₀ * (X r)⁻¹ + c₁ * (X r * (r ^ 2)⁻¹)| ≤ envSum c₀ c₁ c₂ c₃ C (X r) (L r) r) :
    c₀ = 0 ∧ c₁ = 0 ∧ c₂ = 0 ∧ c₃ = 0 := by
  obtain ⟨h3, h0⟩ := scalar_singular (c₀ := c₀) (c₁ := c₁) (c₂ := c₂) (c₃ := c₃) (M := 0) hδ hC
    le_rfl hf
    (fun r hr ↦ by rw [zero_mul, add_zero]; exact hQ r hr)
    (fun r hr ↦ by rw [zero_mul, add_zero]; exact hP r hr)
  subst h3 h0
  have hb := abs_nonneg c₁
  have hc := abs_nonneg c₂
  set S := |(0 : ℝ)| + |c₁| + |c₂| + |(0 : ℝ)| with hS
  -- `c₁ = 0`
  have h1 : c₁ = 0 := by
    refine eq_zero_of_abs_le_mul hδ (M := C * S) fun r hr ↦ ?_
    obtain ⟨hr0, hr1, hx0, hx, hL0, hL⟩ := hf r hr
    have h := hP r hr
    set x := X r with hx_def
    obtain ⟨f1, -⟩ := scalar_facts hr0 hr1 hx0 hx hL0 hL
    simp only [zero_mul, zero_add] at h
    have e1 : |c₁| = r ^ 2 * x⁻¹ * |c₁ * (x * (r ^ 2)⁻¹)| := by
      rw [abs_mul, abs_of_pos (by positivity : 0 < x * (r ^ 2)⁻¹)]; field_simp
    have e2 : r ^ 2 * x⁻¹ * envSum 0 c₁ c₂ 0 C x (L r) r = C * (|c₁| * r ^ 2 +
        |c₂| * (r ^ 2 * r ^ 2)) := by
      simp only [envSum, abs_zero, zero_mul, add_zero, zero_add]; field_simp
    have hB := mul_le_mul_of_nonneg_left h (by positivity : (0 : ℝ) ≤ r ^ 2 * x⁻¹)
    rw [e2, ← e1] at hB
    have g1 : r ^ 2 * r ^ 2 ≤ r := by nlinarith
    have hin : |c₁| * r ^ 2 + |c₂| * (r ^ 2 * r ^ 2) ≤ S * r := by
      have := mul_le_mul_of_nonneg_left f1 hb
      have := mul_le_mul_of_nonneg_left g1 hc
      rw [hS]; simp only [abs_zero]; linarith
    calc |c₁| ≤ C * (|c₁| * r ^ 2 + |c₂| * (r ^ 2 * r ^ 2)) := hB
      _ ≤ C * (S * r) := mul_le_mul_of_nonneg_left hin hC
      _ = C * S * r := by ring
  subst h1
  -- `c₂ = 0`
  have h2 : c₂ = 0 := by
    refine eq_zero_of_abs_le_mul hδ (M := C * S) fun r hr ↦ ?_
    obtain ⟨hr0, hr1, hx0, hx, hL0, hL⟩ := hf r hr
    have h := hQ r hr
    set x := X r with hx_def
    obtain ⟨f1, -⟩ := scalar_facts hr0 hr1 hx0 hx hL0 hL
    simp only [zero_mul, add_zero] at h
    have e2 : x⁻¹ * envSum 0 0 c₂ 0 C x (L r) r = C * (|c₂| * r ^ 2) := by
      simp only [envSum, abs_zero, zero_mul, add_zero, zero_add]; field_simp
    have hB := mul_le_mul_of_nonneg_left h (inv_nonneg.mpr hx0.le)
    rw [e2, abs_mul, abs_of_pos hx0, mul_comm |c₂| x, ← mul_assoc, inv_mul_cancel₀ hx0.ne',
      one_mul] at hB
    have hin : |c₂| * r ^ 2 ≤ S * r := by
      have := mul_le_mul_of_nonneg_left f1 hc
      rw [hS]; simp only [abs_zero]; linarith
    calc |c₂| ≤ C * (|c₂| * r ^ 2) := by linarith
      _ ≤ C * (S * r) := mul_le_mul_of_nonneg_left hin hC
      _ = C * S * r := by ring
  exact ⟨rfl, rfl, h2, rfl⟩

/-- `|x ± y| ≤ 2e` from `|x|, |y| ≤ e`, multiplied by `c`. (Copied from the private
`abs_mul_add_le` of `Infra/ModeOne/Origin.lean`.) -/
private theorem abs_mul_add_le {c x y e : ℝ} (hx : |x| ≤ e) (hy : |y| ≤ e) :
    |c * (x + y)| ≤ 2 * (|c| * e) ∧ |c * (x - y)| ≤ 2 * (|c| * e) := by
  rw [abs_mul, abs_mul]
  constructor
  · nlinarith [abs_add_le x y, abs_nonneg c, mul_le_mul_of_nonneg_left
      ((abs_add_le x y).trans (add_le_add hx hy)) (abs_nonneg c)]
  · nlinarith [abs_sub x y, abs_nonneg c, mul_le_mul_of_nonneg_left
      ((abs_sub x y).trans (add_le_add hx hy)) (abs_nonneg c)]

/-- The envelope factor of column 0: `|log r|` at `k = 2`, `1` otherwise. -/
theorem logFactor_facts {k : ℕ} {r : ℝ} (hr0 : 0 < r) (hr2 : r ≤ 1 / 2) :
    0 ≤ (if k = 2 then |log r| else 1) ∧ r ^ 2 * (if k = 2 then |log r| else 1) ≤ r := by
  split_ifs
  · refine ⟨abs_nonneg _, ?_⟩
    have hneg : log r < 0 := Real.log_neg hr0 (by linarith)
    rw [abs_of_neg hneg]
    have h1 := Real.log_le_sub_one_of_pos (inv_pos.mpr hr0)
    rw [Real.log_inv] at h1
    have : r * (r⁻¹ - 1) = 1 - r := by field_simp
    nlinarith
  · exact ⟨zero_le_one, by nlinarith⟩

/-- The envelope bounds of H1 near `0` (the hypothesis of the independence lemmas). -/
def OriginEnvelopes (k : ℕ) (u : Fin 4 → ℝ → ℝ²) (δ C : ℝ) : Prop :=
  ∀ r ∈ Ioc 0 δ,
    ‖u 0 r - eulerBasis k 0 r‖ ≤ C * (r ^ (2 - (k : ℤ)) * (if k = 2 then |log r| else 1)) ∧
    ‖u 1 r - eulerBasis k 1 r‖ ≤ C * r ^ (k : ℤ) ∧
    ‖u 2 r - eulerBasis k 2 r‖ ≤ C * r ^ ((k : ℤ) + 2) ∧
    ‖u 3 r - eulerBasis k 3 r‖ ≤ C * r ^ (-(k : ℤ))

/-- **The projections of a combination** on `(1, 1)` and `(1, −1)`, in the variable `x = r^k`:
`|c₂ x + c₃ x⁻¹ r⁻²|, |c₀ x⁻¹ + c₁ x r⁻²| ≤ B(r) + ‖∑ cᵢ uᵢ(r)‖`. -/
private theorem projections_le {k : ℕ} (hk : 2 ≤ k) {u : Fin 4 → ℝ → ℝ²} {δ C : ℝ}
    (hb : OriginEnvelopes k u δ C) (c : Fin 4 → ℝ) :
    ∀ r ∈ Ioc 0 δ,
      |c 2 * r ^ (k : ℤ) + c 3 * ((r ^ (k : ℤ))⁻¹ * (r ^ 2)⁻¹)| ≤
        envSum (c 0) (c 1) (c 2) (c 3) C (r ^ (k : ℤ)) (if k = 2 then |log r| else 1) r +
          ‖∑ i, c i • u i r‖ ∧
      |c 0 * (r ^ (k : ℤ))⁻¹ + c 1 * (r ^ (k : ℤ) * (r ^ 2)⁻¹)| ≤
        envSum (c 0) (c 1) (c 2) (c 3) C (r ^ (k : ℤ)) (if k = 2 then |log r| else 1) r +
          ‖∑ i, c i • u i r‖ := by
  intro r hr
  have hk1 : k ≠ 1 := by omega
  have hr0 := hr.1.ne'
  have comp : ∀ (v e : ℝ²) (j : Fin 2), |v j - e j| ≤ ‖v - e‖ := fun v e j ↦ by
    have := PiLp.norm_apply_le (v - e) j
    rwa [PiLp.sub_apply, Real.norm_eq_abs] at this
  have hs0 : |(∑ i, c i • u i r) 0| ≤ ‖∑ i, c i • u i r‖ := by
    simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (∑ i, c i • u i r) 0
  have hs1 : |(∑ i, c i • u i r) 1| ≤ ‖∑ i, c i • u i r‖ := by
    simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (∑ i, c i • u i r) 1
  simp only [Fin.sum_univ_four, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hs0 hs1
  obtain ⟨b0, b1, b2, b3⟩ := hb r hr
  have e0 : r ^ (2 - (k : ℤ)) = r ^ 2 * (r ^ (k : ℤ))⁻¹ := by
    rw [zpow_sub₀ hr0, zpow_ofNat, div_eq_mul_inv]
  have e2 : r ^ ((k : ℤ) + 2) = r ^ (k : ℤ) * r ^ 2 := zpow_add_two hr0 _
  have e3 : r ^ (-(k : ℤ)) = (r ^ (k : ℤ))⁻¹ := zpow_neg r _
  have e4 : r ^ ((k : ℤ) - 2) = r ^ (k : ℤ) * (r ^ 2)⁻¹ := by
    rw [zpow_sub₀ hr0, zpow_ofNat, div_eq_mul_inv]
  have e5 : r ^ (-(k : ℤ) - 2) = (r ^ (k : ℤ))⁻¹ * (r ^ 2)⁻¹ := by
    rw [zpow_sub₀ hr0, zpow_ofNat, zpow_neg, div_eq_mul_inv]
  have E00 : (eulerBasis k 0 r) 0 = (r ^ (k : ℤ))⁻¹ := by simp [eulerBasis]
  have E01 : (eulerBasis k 0 r) 1 = -(r ^ (k : ℤ))⁻¹ := by simp [eulerBasis]
  have E10 : (eulerBasis k 1 r) 0 = r ^ (k : ℤ) * (r ^ 2)⁻¹ := by simp [eulerBasis, hk1, e4]
  have E11 : (eulerBasis k 1 r) 1 = -(r ^ (k : ℤ) * (r ^ 2)⁻¹) := by
    simp [eulerBasis, hk1, e4]
  have E20 : (eulerBasis k 2 r) 0 = r ^ (k : ℤ) := by simp [eulerBasis]
  have E21 : (eulerBasis k 2 r) 1 = r ^ (k : ℤ) := by simp [eulerBasis]
  have E30 : (eulerBasis k 3 r) 0 = (r ^ (k : ℤ))⁻¹ * (r ^ 2)⁻¹ := by simp [eulerBasis, e5]
  have E31 : (eulerBasis k 3 r) 1 = (r ^ (k : ℤ))⁻¹ * (r ^ 2)⁻¹ := by simp [eulerBasis, e5]
  rw [e0] at b0
  rw [e2] at b2
  rw [e3] at b3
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
  rw [abs_le] at p0 m0 p1 m1 p2 m2 p3 m3 hs0 hs1
  simp only [envSum, Fin.sum_univ_four]
  refine ⟨abs_le.mpr ⟨?_, ?_⟩, abs_le.mpr ⟨?_, ?_⟩⟩
  · linarith [p0.1, p1.1, p2.1, p3.1]
  · linarith [p0.2, p1.2, p2.2, p3.2]
  · linarith [m0.1, m1.1, m2.1, m3.1]
  · linarith [m0.2, m1.2, m2.2, m3.2]

/-- Facts on `(0, δ]`, `δ ≤ 1/2`, for the scalar arguments with `x = r^k`. -/
private theorem origin_scalar_facts {k : ℕ} (hk : 2 ≤ k) {δ : ℝ} (hδ2 : δ ≤ 1 / 2) :
    ∀ r ∈ Ioc 0 δ, 0 < r ∧ r ≤ 1 ∧ 0 < r ^ (k : ℤ) ∧ r ^ (k : ℤ) ≤ r ^ 2 ∧
      0 ≤ (if k = 2 then |log r| else 1) ∧ r ^ 2 * (if k = 2 then |log r| else 1) ≤ r := by
  intro r hr
  have hr0 := hr.1
  have hr2 : r ≤ 1 / 2 := hr.2.trans hδ2
  obtain ⟨l1, l2⟩ := logFactor_facts (k := k) hr0 hr2
  refine ⟨hr0, by linarith, zpow_pos hr0 _, ?_, l1, l2⟩
  have := zpow_le_of_le hr0 (by linarith) (show (2 : ℤ) ≤ k by omega)
  rwa [zpow_ofNat] at this

/-- **Independence from the envelopes near `0`** (Lemma 4.5, `k ≥ 2`). -/
theorem independence_of_bounds {k : ℕ} (hk : 2 ≤ k) {u : Fin 4 → ℝ → ℝ²} {δ C : ℝ}
    (hδ : 0 < δ) (hδ2 : δ ≤ 1 / 2) (hC : 0 ≤ C) (hb : OriginEnvelopes k u δ C) :
    ∀ c : Fin 4 → ℝ, EqOn (∑ i, c i • u i) 0 (Ioi 0) → c = 0 := by
  intro c hc
  have h0 : ∀ r ∈ Ioc 0 δ, ‖∑ i, c i • u i r‖ = 0 := fun r hr ↦ by
    have := hc hr.1
    simp only [Finset.sum_apply, Pi.smul_apply, Pi.zero_apply] at this
    rw [this, norm_zero]
  obtain ⟨a0, a1, a2, a3⟩ := scalar_independence (X := fun r ↦ r ^ (k : ℤ))
    (L := fun r ↦ if k = 2 then |log r| else 1) (c₀ := c 0) (c₁ := c 1) (c₂ := c 2)
    (c₃ := c 3) hδ hC (origin_scalar_facts hk hδ2)
    (fun r hr ↦ by simpa [h0 r hr] using (projections_le hk hb c r hr).1)
    (fun r hr ↦ by simpa [h0 r hr] using (projections_le hk hb c r hr).2)
  funext i
  fin_cases i
  exacts [a0, a1, a2, a3]

/-- **Solutions that are `O(r⁻¹)` at `0` are regular** (for H3, D1, D3): if `∑ cᵢ uᵢ` is
bounded by `M r⁻¹` on `(0, δ]`, the singular coefficients `c 0` (`r^{−k}(1, −1)`) and `c 3`
(`r^{−k−2}(1, 1)`) vanish. -/
theorem singular_coeffs_eq_zero {k : ℕ} (hk : 2 ≤ k) {u : Fin 4 → ℝ → ℝ²} {δ C M : ℝ}
    (hδ : 0 < δ) (hδ2 : δ ≤ 1 / 2) (hC : 0 ≤ C) (hb : OriginEnvelopes k u δ C)
    (c : Fin 4 → ℝ) (hM : ∀ r ∈ Ioc 0 δ, ‖∑ i, c i • u i r‖ ≤ M * r⁻¹) :
    c 0 = 0 ∧ c 3 = 0 := by
  have hM0 : 0 ≤ M := by
    have h := (norm_nonneg _).trans (hM δ ⟨hδ, le_rfl⟩)
    exact nonneg_of_mul_nonneg_left h (inv_pos.mpr hδ)
  obtain ⟨a3, a0⟩ := scalar_singular (X := fun r ↦ r ^ (k : ℤ))
    (L := fun r ↦ if k = 2 then |log r| else 1) (c₀ := c 0) (c₁ := c 1) (c₂ := c 2)
    (c₃ := c 3) (M := M) hδ hC hM0 (origin_scalar_facts hk hδ2)
    (fun r hr ↦ ((projections_le hk hb c r hr).1).trans (by gcongr; exact hM r hr))
    (fun r hr ↦ ((projections_le hk hb c r hr).2).trans (by gcongr; exact hM r hr))
  exact ⟨a0, a3⟩

end GLSolvability.HigherModeOrigin
