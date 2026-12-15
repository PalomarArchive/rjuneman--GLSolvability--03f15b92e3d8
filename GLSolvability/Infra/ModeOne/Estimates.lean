/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
import GLSolvability.Infra.ModeOne.EstimateBounds

/-!
# Estimates for the particular solution in mode one

Node T8 of `BLUEPRINT.md` (estimates (3.18), (3.19) and Remark 3.9 of the paper). For a matched
mode-one basis (T5) and a forcing `f` with `‖f‖ ≤ A/r` on `(0, 2]` and `|f₁| ≤ A/r²`, `|f₂| ≤ A`
on `[2, ∞)` (the bounds G4 gives for `‖h‖_** ≤ A`), the particular solution
`u = variationOfParameters z (modeOneCoeff w z f)` of (3.17) satisfies `|u| ≤ C A r |log r|` on
`(0, 1/2]` and `|u₁| ≤ C A r`, `|u₂| ≤ C A` on `[1/2, ∞)`; under the orthogonality condition
`∫₀^∞ w² s f·z₁₁ ds = 0`, `|u| ≤ C A` on `[1/2, ∞)`. Of T5's predicate only the envelopes on `z`
and the continuity of `z 0`, `z 3` (from the `IsModeSolution` clause) are used.

## Main results

* `GLSolvability.IsModeOneBasis.exists_modeOne_estimates`
-/

open Set Filter Topology Real MeasureTheory

namespace GLSolvability

open ModeOneEstimates

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

variable {w : ℝ → ℝ}

/-- `s^{−1/2} = (√s)⁻¹` (copy of a private lemma of `Infra/ModeZero/Decay.lean`). -/
private theorem rpow_neg_half {s : ℝ} (hs : 0 < s) : s ^ (-(1 / 2 : ℝ)) = (√s)⁻¹ := by
  rw [Real.rpow_neg hs.le, ← Real.sqrt_eq_rpow]

/-- `s |log s| ≤ r |log r| + r` for `0 < s ≤ r ≤ 1/2`. -/
private theorem mul_abs_log_le {s r : ℝ} (hs : 0 < s) (hsr : s ≤ r) (hr : r ≤ 1 / 2) :
    s * |log s| ≤ r * |log r| + r := by
  have hr0 : 0 < r := hs.trans_le hsr
  rw [abs_of_neg (Real.log_neg hs (by linarith)), abs_of_neg (Real.log_neg hr0 (by linarith))]
  have h1 := Real.log_le_sub_one_of_pos (div_pos hr0 hs)
  rw [Real.log_div hr0.ne' hs.ne'] at h1
  have h2 : s * (r / s - 1) = r - s := by field_simp
  have h3 : 0 ≤ -log r := by linarith [Real.log_neg hr0 (by linarith : r < 1)]
  have h4 : s * -log s ≤ s * -log r + s * (r / s - 1) := by
    rw [← mul_add]
    exact mul_le_mul_of_nonneg_left (by linarith) hs.le
  nlinarith [mul_le_mul_of_nonneg_right hsr h3]

/-- `|log r| ≥ 1/2` on `(0, 1/2]`. -/
private theorem half_le_abs_log {r : ℝ} (hr : 0 < r) (hr2 : r ≤ 1 / 2) :
    1 / 2 ≤ |log r| := by
  rw [abs_of_neg (Real.log_neg hr (by linarith)), ← Real.log_inv]
  have h : log 2 ≤ log r⁻¹ :=
    Real.log_le_log (by norm_num) (by rw [le_inv_comm₀ (by norm_num) hr]; linarith)
  linarith [Real.log_two_gt_d9]

/-- The coefficients `0, 1, 2` of (3.17). -/
private theorem modeOneCoeff_of_ne {z : Fin 4 → ℝ → ℝ²} {f : ℝ → ℝ²} {i : Fin 4}
    (hi : i ≠ 3) (r : ℝ) :
    modeOneCoeff w z f i r = ∫ s in Ioc 0 r, w s ^ 2 * s * inner ℝ (f s) (z i s) := by
  rw [modeOneCoeff, if_neg hi]

/-- The coefficient `3` of (3.17). -/
private theorem modeOneCoeff_three {z : Fin 4 → ℝ → ℝ²} {f : ℝ → ℝ²} (r : ℝ) :
    modeOneCoeff w z f 3 r = -∫ s in Ioi r, w s ^ 2 * s * inner ℝ (f s) (z 3 s) := by
  rw [modeOneCoeff, if_pos rfl]

/-- Product of an exponential coefficient bound and an exponential envelope. -/
private theorem prod_le {a Z B C q ρ E E' c : ℝ} (hB : 0 ≤ B) (hC : 0 ≤ C) (hq : 0 ≤ q)
    (hE : 0 ≤ E) (ha : |a| ≤ B * (q * E)) (hZ : |Z| ≤ C * (ρ * E'))
    (hEE : E * E' = 1) (hqρ : q * ρ ≤ c) : |a| * |Z| ≤ B * C * c := by
  calc |a| * |Z| ≤ B * (q * E) * (C * (ρ * E')) :=
        mul_le_mul ha hZ (abs_nonneg _) (by positivity)
    _ = B * C * (q * ρ) * (E * E') := by ring
    _ = B * C * (q * ρ) := by rw [hEE, mul_one]
    _ ≤ B * C * c := mul_le_mul_of_nonneg_left hqρ (by positivity)

/-- The hypotheses of T8 that the proof uses. -/
private structure Setting (w : ℝ → ℝ) (z : Fin 4 → ℝ → ℝ²) (f : ℝ → ℝ²) (K C₀ A : ℝ) : Prop where
  hK : 0 ≤ K
  hC : 0 ≤ C₀
  hA : 0 ≤ A
  wsq : ∀ s ∈ Ioc (0 : ℝ) (1 / 2), w s ^ 2 ≤ K * s ^ 2
  wone : ∀ s, 0 < s → w s ^ 2 ≤ 1
  gc : ∀ i, ContinuousOn (fun s ↦ w s ^ 2 * s * inner ℝ (f s) (z i s)) (Ioi 0)
  f0 : ∀ s ∈ Ioc (0 : ℝ) 2, ‖f s‖ ≤ A / s
  finf : ∀ s, 1 / 2 ≤ s → |f s 0| ≤ 8 * A / s ^ 2 ∧ |f s 1| ≤ 2 * A
  z0 : ∀ r ∈ Ioc (0 : ℝ) (1 / 2), ‖z 0 r‖ ≤ C₀ / r ∧ ‖z 1 r‖ ≤ C₀ * |log r| / r ∧
    ‖z 2 r‖ ≤ C₀ * r ∧ ‖z 3 r‖ ≤ C₀ / r ^ 3
  zinf : ∀ r, 1 / 2 ≤ r →
    (|z 0 r 0| ≤ C₀ / r ∧ |z 0 r 1| ≤ C₀ / r ^ 3) ∧ (|z 1 r 0| ≤ C₀ * r ∧ |z 1 r 1| ≤ C₀ / r) ∧
    (|z 2 r 0| ≤ C₀ * (r ^ (-(5 / 2 : ℝ)) * exp (√2 * r)) ∧
      |z 2 r 1| ≤ C₀ * (r ^ (-(1 / 2 : ℝ)) * exp (√2 * r))) ∧
    (|z 3 r 0| ≤ C₀ * (r ^ (-(5 / 2 : ℝ)) * exp (-(√2 * r))) ∧
      |z 3 r 1| ≤ C₀ * (r ^ (-(1 / 2 : ℝ)) * exp (-(√2 * r))))

namespace Setting

variable {z : Fin 4 → ℝ → ℝ²} {f : ℝ → ℝ²} {K C₀ A : ℝ} (H : Setting w z f K C₀ A)
include H

/-! ### Pointwise bounds -/

private theorem origin (i : Fin 4) {s Z : ℝ} (hs : s ∈ Ioc (0 : ℝ) (1 / 2)) (hz : ‖z i s‖ ≤ Z) :
    |w s ^ 2 * s * inner ℝ (f s) (z i s)| ≤ K * A * s ^ 2 * Z :=
  abs_integrand_le_origin hs.1 H.hK (H.wsq s hs) (H.f0 s ⟨hs.1, by linarith [hs.2]⟩) hz

private theorem g0_origin {s : ℝ} (hs : s ∈ Ioc (0 : ℝ) (1 / 2)) :
    |w s ^ 2 * s * inner ℝ (f s) (z 0 s)| ≤ K * A * C₀ * s := by
  refine (H.origin 0 hs (H.z0 s hs).1).trans (le_of_eq ?_)
  have := hs.1.ne'
  field_simp

private theorem g1_origin {s : ℝ} (hs : s ∈ Ioc (0 : ℝ) (1 / 2)) :
    |w s ^ 2 * s * inner ℝ (f s) (z 1 s)| ≤ K * A * C₀ * (s * |log s|) := by
  refine (H.origin 1 hs (H.z0 s hs).2.1).trans (le_of_eq ?_)
  have := hs.1.ne'
  field_simp

private theorem g2_origin {s : ℝ} (hs : s ∈ Ioc (0 : ℝ) (1 / 2)) :
    |w s ^ 2 * s * inner ℝ (f s) (z 2 s)| ≤ K * A * C₀ * s ^ 3 := by
  refine (H.origin 2 hs (H.z0 s hs).2.2.1).trans (le_of_eq ?_)
  ring

private theorem g3_origin {s : ℝ} (hs : s ∈ Ioc (0 : ℝ) (1 / 2)) :
    |w s ^ 2 * s * inner ℝ (f s) (z 3 s)| ≤ K * A * C₀ / s := by
  refine (H.origin 3 hs (H.z0 s hs).2.2.2).trans (le_of_eq ?_)
  have := hs.1.ne'
  field_simp

private theorem infty (i : Fin 4) {s Z₀ Z₁ : ℝ} (hs : 1 / 2 ≤ s) (h0 : |z i s 0| ≤ Z₀)
    (h1 : |z i s 1| ≤ Z₁) :
    |w s ^ 2 * s * inner ℝ (f s) (z i s)| ≤ s * (8 * A / s ^ 2 * Z₀ + 2 * A * Z₁) :=
  abs_integrand_le_infty (by linarith) (H.wone s (by linarith)) (H.finf s hs).1 (H.finf s hs).2
    h0 h1

private theorem g0_infty {s : ℝ} (hs : 1 / 2 ≤ s) :
    |w s ^ 2 * s * inner ℝ (f s) (z 0 s)| ≤ 10 * A * C₀ / s ^ 2 := by
  refine (H.infty 0 hs (H.zinf s hs).1.1 (H.zinf s hs).1.2).trans (le_of_eq ?_)
  have : s ≠ 0 := by positivity
  field_simp
  ring

private theorem g1_infty {s : ℝ} (hs : 1 / 2 ≤ s) :
    |w s ^ 2 * s * inner ℝ (f s) (z 1 s)| ≤ 10 * A * C₀ := by
  refine (H.infty 1 hs (H.zinf s hs).2.1.1 (H.zinf s hs).2.1.2).trans (le_of_eq ?_)
  have : s ≠ 0 := by positivity
  field_simp
  ring

private theorem g2_infty {s : ℝ} (hs : 1 / 2 ≤ s) :
    |w s ^ 2 * s * inner ℝ (f s) (z 2 s)| ≤ 130 * A * C₀ * (√s * exp (√2 * s)) :=
  (H.infty 2 hs (H.zinf s hs).2.2.1.1 (H.zinf s hs).2.2.1.2).trans
    (exp_envelope_le hs H.hA H.hC (exp_pos _).le)

private theorem g3_infty {s : ℝ} (hs : 1 / 2 ≤ s) :
    |w s ^ 2 * s * inner ℝ (f s) (z 3 s)| ≤ 130 * A * C₀ * (√s * exp (-(√2 * s))) :=
  (H.infty 3 hs (H.zinf s hs).2.2.2.1 (H.zinf s hs).2.2.2.2).trans
    (exp_envelope_le hs H.hA H.hC (exp_pos _).le)

/-! ### The coefficients on `(0, 1/2]` -/

private theorem a0_small {r : ℝ} (hr : r ∈ Ioc (0 : ℝ) (1 / 2)) :
    |modeOneCoeff w z f 0 r| ≤ K * A * C₀ * r * r := by
  rw [modeOneCoeff_of_ne (by decide)]
  have := abs_integral_Ioc_le (g := fun s ↦ w s ^ 2 * s * inner ℝ (f s) (z 0 s)) hr.1.le
    (M := K * A * C₀ * r) fun s hs ↦ (H.g0_origin ⟨hs.1, hs.2.trans hr.2⟩).trans
      (mul_le_mul_of_nonneg_left hs.2 (by have := H.hK; have := H.hA; have := H.hC; positivity))
  rwa [sub_zero] at this

private theorem a1_small {r : ℝ} (hr : r ∈ Ioc (0 : ℝ) (1 / 2)) :
    |modeOneCoeff w z f 1 r| ≤ K * A * C₀ * (r * |log r| + r) * r := by
  rw [modeOneCoeff_of_ne (by decide)]
  have := abs_integral_Ioc_le (g := fun s ↦ w s ^ 2 * s * inner ℝ (f s) (z 1 s)) hr.1.le
    (M := K * A * C₀ * (r * |log r| + r)) fun s hs ↦
      (H.g1_origin ⟨hs.1, hs.2.trans hr.2⟩).trans (mul_le_mul_of_nonneg_left
        (mul_abs_log_le hs.1 hs.2 hr.2) (by have := H.hK; have := H.hA; have := H.hC; positivity))
  rwa [sub_zero] at this

private theorem a2_small {r : ℝ} (hr : r ∈ Ioc (0 : ℝ) (1 / 2)) :
    |modeOneCoeff w z f 2 r| ≤ K * A * C₀ * r ^ 3 * r := by
  rw [modeOneCoeff_of_ne (by decide)]
  have := abs_integral_Ioc_le (g := fun s ↦ w s ^ 2 * s * inner ℝ (f s) (z 2 s)) hr.1.le
    (M := K * A * C₀ * r ^ 3) fun s hs ↦ (H.g2_origin ⟨hs.1, hs.2.trans hr.2⟩).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hs.1.le hs.2 3)
        (by have := H.hK; have := H.hA; have := H.hC; positivity))
  rwa [sub_zero] at this

/-- The tail from `1/2`: `∫_{1/2}^∞ w² s f·z₃` converges and is at most `520 A C₀`. -/
private theorem tail3_half :
    IntegrableOn (fun s ↦ w s ^ 2 * s * inner ℝ (f s) (z 3 s)) (Ioi (1 / 2)) ∧
      |∫ s in Ioi (1 / 2), w s ^ 2 * s * inner ℝ (f s) (z 3 s)| ≤ 520 * A * C₀ := by
  obtain ⟨hI, hb⟩ := tail_decay (M := 130 * A * C₀) (r := 1 / 2)
    (by have := H.hA; have := H.hC; positivity) le_rfl (H.gc 3) fun s hs ↦ H.g3_infty hs
  refine ⟨hI, hb.trans ?_⟩
  have h1 : √(1 / 2 : ℝ) ≤ 1 := Real.sqrt_le_one.mpr (by norm_num)
  have h2 : exp (-(√2 * (1 / 2))) ≤ 1 := Real.exp_le_one_iff.mpr (by
    have : 0 ≤ √2 := Real.sqrt_nonneg 2
    linarith)
  have h3 : √(1 / 2 : ℝ) * exp (-(√2 * (1 / 2))) ≤ 1 := by
    have := Real.sqrt_nonneg (1 / 2 : ℝ)
    nlinarith [exp_pos (-(√2 * (1 / 2)))]
  have : 0 ≤ 4 * (130 * A * C₀) := by have := H.hA; have := H.hC; positivity
  nlinarith

private theorem a3_small {r : ℝ} (hr : r ∈ Ioc (0 : ℝ) (1 / 2)) :
    |modeOneCoeff w z f 3 r| ≤ K * A * C₀ * |log r| + 520 * A * C₀ := by
  rw [modeOneCoeff_three, abs_neg]
  obtain ⟨hI, hb⟩ := H.tail3_half
  have hc : IntegrableOn (fun s ↦ w s ^ 2 * s * inner ℝ (f s) (z 3 s)) (Ioc r (1 / 2)) := by
    refine (ContinuousOn.integrableOn_Icc ?_).mono_set Ioc_subset_Icc_self
    exact (H.gc 3).mono fun s hs ↦ hr.1.trans_le hs.1
  rw [← Ioc_union_Ioi_eq_Ioi hr.2, setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi hc hI]
  refine (abs_add_le _ _).trans (add_le_add ?_ hb)
  exact abs_integral_Ioc_inv_le hr.1 hr.2 (by have := H.hK; have := H.hA; have := H.hC; positivity)
    fun s hs ↦ H.g3_origin ⟨hr.1.trans hs.1, hs.2⟩

/-! ### The coefficients on `[1/2, ∞)` -/

/-- The integrand of `a₀` is integrable on `(0, ∞)`. -/
private theorem integrableOn_g0 :
    IntegrableOn (fun s ↦ w s ^ 2 * s * inner ℝ (f s) (z 0 s)) (Ioi 0) := by
  have h1 : IntegrableOn (fun s ↦ w s ^ 2 * s * inner ℝ (f s) (z 0 s)) (Ioc 0 (1 / 2)) := by
    refine integrableOn_of_le measurableSet_Ioc ((H.gc 0).mono Ioc_subset_Ioi_self)
      (integrableOn_const (C := K * A * C₀) measure_Ioc_lt_top.ne) fun s hs ↦ ?_
    refine (H.g0_origin hs).trans ?_
    have : s ≤ 1 := by linarith [hs.2]
    exact mul_le_of_le_one_right (by have := H.hK; have := H.hA; have := H.hC; positivity) this
  have h2 := (tail_inv_sq (r := 1 / 2) (M := 10 * A * C₀) (by norm_num)
    ((H.gc 0).mono (Ioi_subset_Ioi (by norm_num))) fun s hs ↦ H.g0_infty hs.le).1
  rw [← Ioc_union_Ioi_eq_Ioi (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  exact h1.union h2

/-- `a₀ = I₀ − ∫_r^∞` with `|I₀| ≤ (K + 20) A C₀` and the tail at most `10 A C₀ / r`. -/
private theorem a0_large :
    |∫ s in Ioi 0, w s ^ 2 * s * inner ℝ (f s) (z 0 s)| ≤ (K + 20) * A * C₀ ∧
      ∀ r, 1 / 2 ≤ r → |modeOneCoeff w z f 0 r -
        ∫ s in Ioi 0, w s ^ 2 * s * inner ℝ (f s) (z 0 s)| ≤ 10 * A * C₀ / r := by
  have hI := H.integrableOn_g0
  have hsplit : ∀ r, 0 < r → modeOneCoeff w z f 0 r -
      ∫ s in Ioi 0, w s ^ 2 * s * inner ℝ (f s) (z 0 s) =
        -∫ s in Ioi r, w s ^ 2 * s * inner ℝ (f s) (z 0 s) := fun r hr ↦ by
    rw [modeOneCoeff_of_ne (by decide), ← Ioc_union_Ioi_eq_Ioi hr.le,
      setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi (hI.mono_set Ioc_subset_Ioi_self)
        (hI.mono_set (Ioi_subset_Ioi hr.le))]
    ring
  have htail : ∀ r, 1 / 2 ≤ r →
      |∫ s in Ioi r, w s ^ 2 * s * inner ℝ (f s) (z 0 s)| ≤ 10 * A * C₀ / r := fun r hr ↦
    (tail_inv_sq (M := 10 * A * C₀) (by linarith) ((H.gc 0).mono (Ioi_subset_Ioi (by linarith)))
      fun s hs ↦ H.g0_infty (hr.trans hs.le)).2
  refine ⟨?_, fun r hr ↦ by rw [hsplit r (by linarith), abs_neg]; exact htail r hr⟩
  have e := hsplit (1 / 2) (by norm_num)
  have h0 := H.a0_small ⟨by norm_num, le_rfl⟩
  have ht := htail (1 / 2) le_rfl
  have hKAC : 0 ≤ K * A * C₀ := by have := H.hK; have := H.hA; have := H.hC; positivity
  have hAC : 0 ≤ A * C₀ := by have := H.hA; have := H.hC; positivity
  have : |∫ s in Ioi 0, w s ^ 2 * s * inner ℝ (f s) (z 0 s)| ≤
      |modeOneCoeff w z f 0 (1 / 2)| +
        |∫ s in Ioi (1 / 2), w s ^ 2 * s * inner ℝ (f s) (z 0 s)| := by
    have : ∫ s in Ioi 0, w s ^ 2 * s * inner ℝ (f s) (z 0 s) = modeOneCoeff w z f 0 (1 / 2) +
        ∫ s in Ioi (1 / 2), w s ^ 2 * s * inner ℝ (f s) (z 0 s) := by linarith
    rw [this]
    exact abs_add_le _ _
  have e2 : 10 * A * C₀ / (1 / 2) = 20 * (A * C₀) := by ring
  rw [e2] at ht
  nlinarith

private theorem a1_large {r : ℝ} (hr : 1 / 2 ≤ r) :
    |modeOneCoeff w z f 1 r| ≤ (K + 10) * A * C₀ * r := by
  rw [modeOneCoeff_of_ne (by decide)]
  have hKAC : 0 ≤ K * A * C₀ := by have := H.hK; have := H.hA; have := H.hC; positivity
  have hAC : 0 ≤ A * C₀ := by have := H.hA; have := H.hC; positivity
  have := abs_integral_Ioc_le (g := fun s ↦ w s ^ 2 * s * inner ℝ (f s) (z 1 s))
    (by linarith : (0 : ℝ) ≤ r) (M := (K + 10) * A * C₀) fun s hs ↦ by
      rcases le_or_gt s (1 / 2) with h | h
      · refine (H.g1_origin ⟨hs.1, h⟩).trans ?_
        have hl : s * |log s| ≤ 1 := by
          have := Real.abs_log_mul_self_lt s hs.1 (by linarith)
          rw [abs_mul, abs_of_pos hs.1, mul_comm] at this
          exact this.le
        nlinarith [mul_le_mul_of_nonneg_left hl hKAC]
      · refine (H.g1_infty h.le).trans ?_
        nlinarith
  rw [sub_zero] at this
  calc _ ≤ _ := this
    _ = _ := by ring

private theorem a2_large {r : ℝ} (hr : 1 / 2 ≤ r) :
    |modeOneCoeff w z f 2 r| ≤ 2 * (K + 130) * A * C₀ * (√r * exp (√2 * r)) := by
  rw [modeOneCoeff_of_ne (by decide)]
  have hA := H.hA
  have hC := H.hC
  have hK := H.hK
  have hr0 : 0 < r := by linarith
  have hKAC : 0 ≤ K * A * C₀ := by have := H.hK; have := H.hA; have := H.hC; positivity
  have hAC : 0 ≤ A * C₀ := by have := H.hA; have := H.hC; positivity
  have hq : 1 / 2 ≤ √r := by
    rw [Real.le_sqrt (by norm_num) hr0.le]
    linarith
  have := abs_integral_Ioc_grow (g := fun s ↦ w s ^ 2 * s * inner ℝ (f s) (z 2 s))
    (M := 2 * (K + 130) * A * C₀ * √r) hr0 (by positivity) fun s hs ↦ by
      have he : 1 ≤ exp (√2 * s) := Real.one_le_exp (mul_nonneg (Real.sqrt_nonneg 2) hs.1.le)
      rcases le_or_gt s (1 / 2) with h | h
      · refine (H.g2_origin ⟨hs.1, h⟩).trans ?_
        have h3 : s ^ 3 ≤ 1 := pow_le_one₀ hs.1.le (by linarith)
        have h4 : K * A * C₀ * s ^ 3 ≤ K * A * C₀ := mul_le_of_le_one_right hKAC h3
        have h5 : K * A * C₀ ≤ 2 * (K + 130) * A * C₀ * √r := by nlinarith
        have h6 : 0 ≤ 2 * (K + 130) * A * C₀ * √r := by positivity
        nlinarith [mul_le_mul_of_nonneg_left he h6]
      · refine (H.g2_infty h.le).trans ?_
        have hsr : √s ≤ √r := Real.sqrt_le_sqrt hs.2
        have hE := exp_pos (√2 * s)
        have h7 : 130 * A * C₀ * (√s * exp (√2 * s)) ≤ 130 * A * C₀ * (√r * exp (√2 * s)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hsr hE.le) (by positivity)
        have h8 : 0 ≤ A * C₀ * (√r * exp (√2 * s)) := by positivity
        have h9 : 0 ≤ K * A * C₀ * (√r * exp (√2 * s)) := by positivity
        nlinarith
  calc _ ≤ 2 * (K + 130) * A * C₀ * √r * exp (√2 * r) := this
    _ = _ := by ring

private theorem a3_large {r : ℝ} (hr : 1 / 2 ≤ r) :
    |modeOneCoeff w z f 3 r| ≤ 520 * A * C₀ * (√r * exp (-(√2 * r))) := by
  rw [modeOneCoeff_three, abs_neg]
  have := (tail_decay (M := 130 * A * C₀) (by have := H.hA; have := H.hC; positivity) hr (H.gc 3)
    fun s hs ↦ H.g3_infty hs).2
  calc _ ≤ _ := this
    _ = _ := by ring

/-! ### Assembly -/

/-- Estimate (3.18): `‖u‖ ≤ C A r |log r|` on `(0, 1/2]`. -/
private theorem small {r : ℝ} (hr : r ∈ Ioc (0 : ℝ) (1 / 2)) :
    ‖variationOfParameters z (modeOneCoeff w z f) r‖ ≤
      C₀ ^ 2 * (20 * K + 7000) * A * (r * |log r|) := by
  have hA := H.hA
  have hC := H.hC
  have hK := H.hK
  have hr0 := hr.1
  have hL2 : 1 / 2 ≤ |log r| := half_le_abs_log hr.1 hr.2
  obtain ⟨n0, n1, n2, n3⟩ := H.z0 r hr
  have b1 := H.a1_small hr
  have b0 := H.a0_small hr
  have b3 := H.a3_small hr
  have b2 := H.a2_small hr
  refine (norm_combo_le _ _ _ _ _ _ _ _).trans ?_
  have p1 : |modeOneCoeff w z f 1 r| * ‖z 0 r‖ ≤ K * A * C₀ ^ 2 * (r * |log r| + r) := by
    calc _ ≤ K * A * C₀ * (r * |log r| + r) * r * (C₀ / r) :=
          mul_le_mul b1 n0 (norm_nonneg _) (by positivity)
      _ = _ := by field_simp
  have p0 : |modeOneCoeff w z f 0 r| * ‖z 1 r‖ ≤ K * A * C₀ ^ 2 * (r * |log r|) := by
    calc _ ≤ K * A * C₀ * r * r * (C₀ * |log r| / r) :=
          mul_le_mul b0 n1 (norm_nonneg _) (by positivity)
      _ = _ := by field_simp
  have p3 : |modeOneCoeff w z f 3 r| * ‖z 2 r‖ ≤
      K * A * C₀ ^ 2 * (r * |log r|) + 520 * A * C₀ ^ 2 * r := by
    calc _ ≤ (K * A * C₀ * |log r| + 520 * A * C₀) * (C₀ * r) :=
          mul_le_mul b3 n2 (norm_nonneg _) (by positivity)
      _ = _ := by ring
  have p2 : |modeOneCoeff w z f 2 r| * ‖z 3 r‖ ≤ K * A * C₀ ^ 2 * r := by
    calc _ ≤ K * A * C₀ * r ^ 3 * r * (C₀ / r ^ 3) :=
          mul_le_mul b2 n3 (norm_nonneg _) (by positivity)
      _ = _ := by field_simp
  have key : r ≤ 2 * (r * |log r|) := by nlinarith
  have hX : 0 ≤ A * C₀ ^ 2 * (2 * K + 520) := by positivity
  have h1 := mul_le_mul_of_nonneg_left key hX
  have hY : 0 ≤ A * C₀ ^ 2 * (r * |log r|) * K := by positivity
  have hZ : 0 ≤ A * C₀ ^ 2 * (r * |log r|) := by positivity
  nlinarith

/-- The components on `[1/2, ∞)`, given `|a₀(r)| ≤ I + 10 A C₀ / r`. -/
private theorem large {r I : ℝ} (hr : 1 / 2 ≤ r) (hI : 0 ≤ I)
    (h0 : |modeOneCoeff w z f 0 r| ≤ I + 10 * A * C₀ / r) :
    |variationOfParameters z (modeOneCoeff w z f) r 0| ≤
        I * C₀ * r + (9 * K + 3140) * A * C₀ ^ 2 ∧
      |variationOfParameters z (modeOneCoeff w z f) r 1| ≤
        2 * I * C₀ + (6 * K + 860) * A * C₀ ^ 2 := by
  have hA := H.hA
  have hC := H.hC
  have hK := H.hK
  have hr0 : 0 < r := by linarith
  obtain ⟨⟨z00, z01⟩, ⟨z10, z11⟩, ⟨z20, z21⟩, ⟨z30, z31⟩⟩ := H.zinf r hr
  have b1 := H.a1_large hr
  have b2 := H.a2_large hr
  have b3 := H.a3_large hr
  have hq := Real.sqrt_nonneg r
  have hqpos : 0 < √r := Real.sqrt_pos.2 hr0
  have hr1 : 1 / r ≤ 2 := by
    rw [div_le_iff₀ hr0]
    linarith
  have hr2 : 1 / r ^ 2 ≤ 4 := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  have e5 : √r * r ^ (-(5 / 2 : ℝ)) ≤ 4 := by
    rw [rpow_neg_five_half hr0]
    have : √r * (r ^ 2 * √r)⁻¹ = 1 / r ^ 2 := by field_simp
    rw [this]
    exact hr2
  have e1 : √r * r ^ (-(1 / 2 : ℝ)) ≤ 1 := by
    rw [rpow_neg_half hr0, mul_inv_cancel₀ hqpos.ne']
  have eP : exp (-(√2 * r)) * exp (√2 * r) = 1 := by
    rw [← exp_add, neg_add_cancel, exp_zero]
  have eM : exp (√2 * r) * exp (-(√2 * r)) = 1 := by
    rw [← exp_add, add_neg_cancel, exp_zero]
  have hAC : 0 ≤ A * C₀ := by positivity
  constructor
  · refine (abs_combo_apply_le _ _ _ _ _ _ _ _ 0).trans ?_
    have p1 : |modeOneCoeff w z f 1 r| * |z 0 r 0| ≤ (K + 10) * A * C₀ ^ 2 := by
      calc _ ≤ (K + 10) * A * C₀ * r * (C₀ / r) :=
            mul_le_mul b1 z00 (abs_nonneg _) (by positivity)
        _ = _ := by field_simp
    have p0 : |modeOneCoeff w z f 0 r| * |z 1 r 0| ≤ I * C₀ * r + 10 * A * C₀ ^ 2 := by
      calc _ ≤ (I + 10 * A * C₀ / r) * (C₀ * r) :=
            mul_le_mul h0 z10 (abs_nonneg _) (by positivity)
        _ = _ := by field_simp
    have p3 : |modeOneCoeff w z f 3 r| * |z 2 r 0| ≤ 520 * A * C₀ * C₀ * 4 :=
      prod_le (by positivity) hC hq (exp_pos _).le b3 z20 eP e5
    have p2 : |modeOneCoeff w z f 2 r| * |z 3 r 0| ≤ 2 * (K + 130) * A * C₀ * C₀ * 4 :=
      prod_le (by positivity) hC hq (exp_pos _).le b2 z30 eM e5
    nlinarith
  · refine (abs_combo_apply_le _ _ _ _ _ _ _ _ 1).trans ?_
    have p1 : |modeOneCoeff w z f 1 r| * |z 0 r 1| ≤ 4 * (K + 10) * A * C₀ ^ 2 := by
      calc _ ≤ (K + 10) * A * C₀ * r * (C₀ / r ^ 3) :=
            mul_le_mul b1 z01 (abs_nonneg _) (by positivity)
        _ = (K + 10) * A * C₀ ^ 2 * (1 / r ^ 2) := by field_simp
        _ ≤ (K + 10) * A * C₀ ^ 2 * 4 := mul_le_mul_of_nonneg_left hr2 (by positivity)
        _ = _ := by ring
    have p0 : |modeOneCoeff w z f 0 r| * |z 1 r 1| ≤ 2 * I * C₀ + 40 * A * C₀ ^ 2 := by
      calc _ ≤ (I + 10 * A * C₀ / r) * (C₀ / r) :=
            mul_le_mul h0 z11 (abs_nonneg _) (by positivity)
        _ = I * C₀ * (1 / r) + 10 * A * C₀ ^ 2 * (1 / r ^ 2) := by field_simp
        _ ≤ I * C₀ * 2 + 10 * A * C₀ ^ 2 * 4 := by
            gcongr
        _ = _ := by ring
    have p3 : |modeOneCoeff w z f 3 r| * |z 2 r 1| ≤ 520 * A * C₀ * C₀ * 1 :=
      prod_le (by positivity) hC hq (exp_pos _).le b3 z21 eP e1
    have p2 : |modeOneCoeff w z f 2 r| * |z 3 r 1| ≤ 2 * (K + 130) * A * C₀ * C₀ * 1 :=
      prod_le (by positivity) hC hq (exp_pos _).le b2 z31 eM e1
    nlinarith

/-- The three estimates of T8 under `Setting`, with `C = C₀² (20 K + 7000)`. -/
private theorem main :
    (∀ r ∈ Ioc (0 : ℝ) (1 / 2), ‖variationOfParameters z (modeOneCoeff w z f) r‖ ≤
      C₀ ^ 2 * (20 * K + 7000) * A * (r * |log r|)) ∧
    (∀ r, 1 / 2 ≤ r → |variationOfParameters z (modeOneCoeff w z f) r 0| ≤
        C₀ ^ 2 * (20 * K + 7000) * A * r ∧
      |variationOfParameters z (modeOneCoeff w z f) r 1| ≤ C₀ ^ 2 * (20 * K + 7000) * A) ∧
    ((∫ s in Ioi 0, w s ^ 2 * s * inner ℝ (f s) (z 0 s)) = 0 →
      ∀ r, 1 / 2 ≤ r → ‖variationOfParameters z (modeOneCoeff w z f) r‖ ≤
        C₀ ^ 2 * (20 * K + 7000) * A) := by
  have hA := H.hA
  have hC := H.hC
  have hK := H.hK
  obtain ⟨hI₀, ha0⟩ := H.a0_large
  have hAC2 : 0 ≤ A * C₀ ^ 2 := by positivity
  have hKAC2 : 0 ≤ K * A * C₀ ^ 2 := by positivity
  refine ⟨fun r hr ↦ H.small hr, fun r hr ↦ ?_, fun horth r hr ↦ ?_⟩
  · have h0 : |modeOneCoeff w z f 0 r| ≤ (K + 20) * A * C₀ + 10 * A * C₀ / r := by
      have := ha0 r hr
      have := abs_sub_abs_le_abs_sub (modeOneCoeff w z f 0 r)
        (∫ s in Ioi 0, w s ^ 2 * s * inner ℝ (f s) (z 0 s))
      linarith
    obtain ⟨c0, c1⟩ := H.large hr (by positivity) h0
    have hr' : 1 ≤ 2 * r := by linarith
    constructor
    · refine c0.trans ?_
      have := mul_le_mul_of_nonneg_left hr' (show 0 ≤ (9 * K + 3140) * A * C₀ ^ 2 by positivity)
      have hr0 : 0 ≤ r := by linarith
      have : 0 ≤ K * A * C₀ ^ 2 * r := by positivity
      have : 0 ≤ A * C₀ ^ 2 * r := by positivity
      nlinarith
    · refine c1.trans ?_
      nlinarith
  · have h0 : |modeOneCoeff w z f 0 r| ≤ 0 + 10 * A * C₀ / r := by
      have := ha0 r hr
      rw [horth, sub_zero] at this
      linarith
    obtain ⟨c0, c1⟩ := H.large hr le_rfl h0
    refine (norm_le_abs_add_abs _).trans ?_
    nlinarith

end Setting

/-- **Estimates (3.18), (3.19) and Remark 3.9 of the paper** (blueprint T8): for a matched
mode-one basis there is `C ≥ 0` such that, for every continuous forcing `f` with `‖f‖ ≤ A/r` on
`(0, 2]` and `|f₁| ≤ A/r²`, `|f₂| ≤ A` on `[2, ∞)`, the particular solution (3.17) is at most
`C A r |log r|` on `(0, 1/2]`, has components at most `C A r` and `C A` on `[1/2, ∞)`, and is at
most `C A` on `[1/2, ∞)` when `∫₀^∞ w² s f·z₀ ds = 0`. -/
theorem IsModeOneBasis.exists_modeOne_estimates (hw : IsVortexProfile w)
    {z z' : Fin 4 → ℝ → ℝ²} (hz : IsModeOneBasis w z z') :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (f : ℝ → ℝ²) (A : ℝ), ContinuousOn f (Ioi 0) →
      (∀ r ∈ Ioc (0 : ℝ) 2, ‖f r‖ ≤ A / r) →
      (∀ r, 2 ≤ r → |f r 0| ≤ A / r ^ 2 ∧ |f r 1| ≤ A) →
      (∀ r ∈ Ioc (0 : ℝ) (1 / 2),
        ‖variationOfParameters z (modeOneCoeff w z f) r‖ ≤ C * A * (r * |log r|)) ∧
      (∀ r, 1 / 2 ≤ r → |variationOfParameters z (modeOneCoeff w z f) r 0| ≤ C * A * r ∧
        |variationOfParameters z (modeOneCoeff w z f) r 1| ≤ C * A) ∧
      ((∫ s in Ioi 0, w s ^ 2 * s * inner ℝ (f s) (z 0 s)) = 0 →
        ∀ r, 1 / 2 ≤ r → ‖variationOfParameters z (modeOneCoeff w z f) r‖ ≤ C * A) := by
  obtain ⟨hsol, -, -, -, C₀, h0, hinf⟩ := hz
  obtain ⟨K, hK, hwK⟩ := exists_sq_le hw
  have hC₀ : 0 ≤ C₀ := by
    have h := (norm_nonneg _).trans (h0 (1 / 2) ⟨by norm_num, le_rfl⟩).1.1
    have e : C₀ / (1 / 2 : ℝ) = 2 * C₀ := by ring
    linarith
  refine ⟨C₀ ^ 2 * (20 * K + 7000), by positivity, fun f A hfc hf₀ hf₁ ↦ ?_⟩
  have hA : 0 ≤ A := by
    have := hf₀ 1 ⟨one_pos, by norm_num⟩
    rw [div_one] at this
    exact (norm_nonneg _).trans this
  have hcw : ContinuousOn w (Ioi 0) := fun x hx ↦ (hw.continuousAt hx).continuousWithinAt
  have hzc : ∀ i, ContinuousOn (z i) (Ioi 0) := fun i r hr ↦
    (hsol i r hr).1.continuousAt.continuousWithinAt
  exact Setting.main
    { hK := hK, hC := hC₀, hA := hA, wsq := hwK, wone := fun s hs ↦ sq_le_one hw hs
      gc := fun i ↦ ((hcw.pow 2).mul continuousOn_id).mul (hfc.inner (hzc i))
      f0 := hf₀, finf := fun s hs ↦ forcing_bounds hf₀ hf₁ hs
      z0 := fun r hr ↦ ⟨(h0 r hr).1.1, (h0 r hr).2.1.1, (h0 r hr).2.2.1.1, (h0 r hr).2.2.2.1⟩
      zinf := fun r hr ↦ ⟨⟨(hinf r hr).1.1, (hinf r hr).1.2.1⟩,
        ⟨(hinf r hr).2.1.1, (hinf r hr).2.1.2.1⟩, ⟨(hinf r hr).2.2.1.1, (hinf r hr).2.2.1.2.1⟩,
        ⟨(hinf r hr).2.2.2.1, (hinf r hr).2.2.2.2.1⟩⟩ }

end GLSolvability
