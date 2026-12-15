/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
import GLSolvability.Infra.HigherModes.Representation
import GLSolvability.Infra.ModeOne.EstimateBounds

/-!
# Estimates for the particular solution in the higher modes

Node H7 of `BLUEPRINT.md` (estimates (4.17), (4.18) of the paper), as T8 for mode one. For
`k ≥ 2`, a matched basis (H4) and a forcing `f` with `‖f‖ ≤ A/r` on `(0, 2]` and `|f₁| ≤ A/r²`,
`|f₂| ≤ A` on `[2, ∞)`, the particular solution `u = variationOfParameters z (highModeCoeff w z f)`
of (4.16) satisfies, on `(0, 1/2]`, `|u| ≤ C A` (`k = 2`), `C A r |log r|` (`k = 3`) and `C A r`
(`k ≥ 4`), and `|u| ≤ C A` on `[1/2, ∞)`; `C` depends on `k` (through the basis). No
orthogonality condition is needed. Type 2 follows by K2 where the estimates are used.

## Main results

* `GLSolvability.IsHighModeBasis.exists_highMode_estimates`
-/

open Set Filter Topology Real MeasureTheory

namespace GLSolvability

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

variable {w : ℝ → ℝ} {k : ℕ}

namespace HighModeEstimates

open ModeOneEstimates

/-! ### Elementary lemmas -/

/-- `s^{−1/2} = (√s)⁻¹` (copy of a private lemma of `Infra/ModeZero/Decay.lean`). -/
private theorem rpow_neg_half {s : ℝ} (hs : 0 < s) : s ^ (-(1 / 2 : ℝ)) = (√s)⁻¹ := by
  rw [Real.rpow_neg hs.le, ← Real.sqrt_eq_rpow]

/-- `|log r| ≥ 1/2` on `(0, 1/2]` (copy of a private lemma of `Infra/ModeOne/Estimates.lean`). -/
private theorem half_le_abs_log {r : ℝ} (hr : 0 < r) (hr2 : r ≤ 1 / 2) :
    1 / 2 ≤ |log r| := by
  rw [abs_of_neg (Real.log_neg hr (by linarith)), ← Real.log_inv]
  have h : log 2 ≤ log r⁻¹ :=
    Real.log_le_log (by norm_num) (by rw [le_inv_comm₀ (by norm_num) hr]; linarith)
  linarith [Real.log_two_gt_d9]

/-- Product of an exponential coefficient bound and an exponential envelope (copy of a private
lemma of `Infra/ModeOne/Estimates.lean`). -/
private theorem prod_le {a Z B C q ρ E E' c : ℝ} (hB : 0 ≤ B) (hC : 0 ≤ C) (hq : 0 ≤ q)
    (hE : 0 ≤ E) (ha : |a| ≤ B * (q * E)) (hZ : |Z| ≤ C * (ρ * E'))
    (hEE : E * E' = 1) (hqρ : q * ρ ≤ c) : |a| * |Z| ≤ B * C * c := by
  calc |a| * |Z| ≤ B * (q * E) * (C * (ρ * E')) :=
        mul_le_mul ha hZ (abs_nonneg _) (by positivity)
    _ = B * C * (q * ρ) * (E * E') := by ring
    _ = B * C * (q * ρ) := by rw [hEE, mul_one]
    _ ≤ B * C * c := mul_le_mul_of_nonneg_left hqρ (by positivity)

/-- Integral bound by an integrable majorant (copy of a private lemma of
`Infra/ModeOne/EstimateBounds.lean`). -/
private theorem abs_integral_le_of_le {g G : ℝ → ℝ} {S : Set ℝ} (hS : MeasurableSet S)
    (hG : IntegrableOn G S) (h : ∀ s ∈ S, |g s| ≤ G s) :
    |∫ s in S, g s| ≤ ∫ s in S, G s := by
  rw [← Real.norm_eq_abs]
  refine norm_integral_le_of_norm_le hG ((ae_restrict_iff' hS).2 (Eventually.of_forall ?_))
  intro s hs
  rw [Real.norm_eq_abs]
  exact h s hs

/-- `|∫_r^b g| ≤ M / r` when `|g s| ≤ M / s²` on `(r, b]`, `0 < r ≤ b`. -/
private theorem abs_integral_Ioc_inv_sq_le {g : ℝ → ℝ} {r b M : ℝ} (hr : 0 < r) (hrb : r ≤ b)
    (hM : 0 ≤ M) (hg : ∀ s ∈ Ioc r b, |g s| ≤ M / s ^ 2) :
    |∫ s in Ioc r b, g s| ≤ M / r := by
  have hint : IntegrableOn (fun s ↦ M / s ^ 2) (Ioc r b) := by
    refine (ContinuousOn.integrableOn_Icc ?_).mono_set Ioc_subset_Icc_self
    exact continuousOn_const.div (continuousOn_pow 2)
      (fun s hs ↦ pow_ne_zero 2 (hr.trans_le hs.1).ne')
  have hd : ∀ x ∈ uIcc r b, HasDerivAt (fun s ↦ -M * s⁻¹) (M / x ^ 2) x := by
    intro x hx
    rw [uIcc_of_le hrb] at hx
    have hx0 : x ≠ 0 := (hr.trans_le hx.1).ne'
    refine ((hasDerivAt_inv hx0).const_mul (-M)).congr_deriv ?_
    field_simp
  have h2 : ∫ s in Ioc r b, M / s ^ 2 = M / r - M / b := by
    rw [← intervalIntegral.integral_of_le hrb, intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le hrb).2 hint)]
    ring
  have hb : 0 ≤ M / b := div_nonneg hM (hr.trans_le hrb).le
  calc |∫ s in Ioc r b, g s| ≤ ∫ s in Ioc r b, M / s ^ 2 :=
        abs_integral_le_of_le measurableSet_Ioc hint hg
    _ = M / r - M / b := h2
    _ ≤ M / r := by linarith

/-! ### The coefficients of (4.16) -/

private theorem highModeCoeff_zero {z : Fin 4 → ℝ → ℝ²} {f : ℝ → ℝ²} (r : ℝ) :
    highModeCoeff w z f 0 r = -∫ s in Ioi r, w s ^ 2 * s * inner ℝ (f s) (z 0 s) := by
  rw [highModeCoeff, if_pos (Or.inl rfl)]

private theorem highModeCoeff_three {z : Fin 4 → ℝ → ℝ²} {f : ℝ → ℝ²} (r : ℝ) :
    highModeCoeff w z f 3 r = -∫ s in Ioi r, w s ^ 2 * s * inner ℝ (f s) (z 3 s) := by
  rw [highModeCoeff, if_pos (Or.inr rfl)]

private theorem highModeCoeff_one {z : Fin 4 → ℝ → ℝ²} {f : ℝ → ℝ²} (r : ℝ) :
    highModeCoeff w z f 1 r = ∫ s in Ioc 0 r, w s ^ 2 * s * inner ℝ (f s) (z 1 s) := by
  rw [highModeCoeff, if_neg (by decide)]

private theorem highModeCoeff_two {z : Fin 4 → ℝ → ℝ²} {f : ℝ → ℝ²} (r : ℝ) :
    highModeCoeff w z f 2 r = ∫ s in Ioc 0 r, w s ^ 2 * s * inner ℝ (f s) (z 2 s) := by
  rw [highModeCoeff, if_neg (by decide)]

/-- The hypotheses of H7 that the proof uses, for `k = m + 2`. -/
private structure Setting (w : ℝ → ℝ) (m : ℕ) (z : Fin 4 → ℝ → ℝ²) (f : ℝ → ℝ²) (K C₀ A : ℝ) :
    Prop where
  hK : 0 ≤ K
  hC : 0 ≤ C₀
  hA : 0 ≤ A
  wsq : ∀ s ∈ Ioc (0 : ℝ) (1 / 2), w s ^ 2 ≤ K * s ^ 2
  wone : ∀ s, 0 < s → w s ^ 2 ≤ 1
  gc : ∀ i, ContinuousOn (fun s ↦ w s ^ 2 * s * inner ℝ (f s) (z i s)) (Ioi 0)
  f0 : ∀ s ∈ Ioc (0 : ℝ) 2, ‖f s‖ ≤ A / s
  finf : ∀ s, 1 / 2 ≤ s → |f s 0| ≤ 8 * A / s ^ 2 ∧ |f s 1| ≤ 2 * A
  z0 : ∀ r ∈ Ioc (0 : ℝ) (1 / 2), ‖z 0 r‖ ≤ C₀ / r ^ (m + 2) ∧ ‖z 1 r‖ ≤ C₀ * r ^ m ∧
    ‖z 2 r‖ ≤ C₀ * r ^ (m + 2) ∧ ‖z 3 r‖ ≤ C₀ / r ^ (m + 4)
  zinf : ∀ r, 1 / 2 ≤ r →
    (|z 0 r 0| ≤ C₀ / r ^ (m + 2) ∧ |z 0 r 1| ≤ C₀ / r ^ (m + 4)) ∧
    (|z 1 r 0| ≤ C₀ * r ^ (m + 2) ∧ |z 1 r 1| ≤ C₀ * r ^ m) ∧
    (|z 2 r 0| ≤ C₀ * (r ^ (-(5 / 2 : ℝ)) * exp (√2 * r)) ∧
      |z 2 r 1| ≤ C₀ * (r ^ (-(1 / 2 : ℝ)) * exp (√2 * r))) ∧
    (|z 3 r 0| ≤ C₀ * (r ^ (-(5 / 2 : ℝ)) * exp (-(√2 * r))) ∧
      |z 3 r 1| ≤ C₀ * (r ^ (-(1 / 2 : ℝ)) * exp (-(√2 * r))))

namespace Setting

section General

variable {m : ℕ} {z : Fin 4 → ℝ → ℝ²} {f : ℝ → ℝ²} {K C₀ A : ℝ}
  (H : Setting w m z f K C₀ A)
include H

private theorem hKAC : 0 ≤ K * A * C₀ := by
  have := H.hK; have := H.hA; have := H.hC; positivity

private theorem nonneg : 0 ≤ K ∧ 0 ≤ C₀ ∧ 0 ≤ A ∧ 0 ≤ K * A * C₀ ∧ 0 ≤ A * C₀ :=
  ⟨H.hK, H.hC, H.hA, H.hKAC, mul_nonneg H.hA H.hC⟩

/-! ### Pointwise bounds -/

private theorem origin (i : Fin 4) {s Z : ℝ} (hs : s ∈ Ioc (0 : ℝ) (1 / 2)) (hz : ‖z i s‖ ≤ Z) :
    |w s ^ 2 * s * inner ℝ (f s) (z i s)| ≤ K * A * s ^ 2 * Z :=
  abs_integrand_le_origin hs.1 H.hK (H.wsq s hs) (H.f0 s ⟨hs.1, by linarith [hs.2]⟩) hz

private theorem g0_origin {s : ℝ} (hs : s ∈ Ioc (0 : ℝ) (1 / 2)) :
    |w s ^ 2 * s * inner ℝ (f s) (z 0 s)| ≤ K * A * C₀ / s ^ m := by
  refine (H.origin 0 hs (H.z0 s hs).1).trans (le_of_eq ?_)
  have := hs.1.ne'
  field_simp
  ring

private theorem g1_origin {s : ℝ} (hs : s ∈ Ioc (0 : ℝ) (1 / 2)) :
    |w s ^ 2 * s * inner ℝ (f s) (z 1 s)| ≤ K * A * C₀ * s ^ (m + 2) := by
  refine (H.origin 1 hs (H.z0 s hs).2.1).trans (le_of_eq ?_)
  ring

private theorem g2_origin {s : ℝ} (hs : s ∈ Ioc (0 : ℝ) (1 / 2)) :
    |w s ^ 2 * s * inner ℝ (f s) (z 2 s)| ≤ K * A * C₀ * s ^ (m + 4) := by
  refine (H.origin 2 hs (H.z0 s hs).2.2.1).trans (le_of_eq ?_)
  ring

private theorem g3_origin {s : ℝ} (hs : s ∈ Ioc (0 : ℝ) (1 / 2)) :
    |w s ^ 2 * s * inner ℝ (f s) (z 3 s)| ≤ K * A * C₀ / s ^ (m + 2) := by
  refine (H.origin 3 hs (H.z0 s hs).2.2.2).trans (le_of_eq ?_)
  have := hs.1.ne'
  field_simp
  ring

private theorem infty (i : Fin 4) {s Z₀ Z₁ : ℝ} (hs : 1 / 2 ≤ s) (h0 : |z i s 0| ≤ Z₀)
    (h1 : |z i s 1| ≤ Z₁) :
    |w s ^ 2 * s * inner ℝ (f s) (z i s)| ≤ s * (8 * A / s ^ 2 * Z₀ + 2 * A * Z₁) :=
  abs_integrand_le_infty (by linarith) (H.wone s (by linarith)) (H.finf s hs).1 (H.finf s hs).2
    h0 h1

private theorem g0_infty {s : ℝ} (hs : 1 / 2 ≤ s) :
    |w s ^ 2 * s * inner ℝ (f s) (z 0 s)| ≤ 10 * A * C₀ / s ^ (m + 3) := by
  refine (H.infty 0 hs (H.zinf s hs).1.1 (H.zinf s hs).1.2).trans (le_of_eq ?_)
  have : s ≠ 0 := by positivity
  field_simp
  ring

private theorem g1_infty {s : ℝ} (hs : 1 / 2 ≤ s) :
    |w s ^ 2 * s * inner ℝ (f s) (z 1 s)| ≤ 10 * A * C₀ * s ^ (m + 1) := by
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

/-! ### The tails -/

/-- `∫_r^∞ w² s f·z₀` converges for `r ≥ 1/2` and is at most `10 A C₀ / r^{m+2}`. -/
private theorem tail0 {r : ℝ} (hr : 1 / 2 ≤ r) :
    IntegrableOn (fun s ↦ w s ^ 2 * s * inner ℝ (f s) (z 0 s)) (Ioi r) ∧
      |∫ s in Ioi r, w s ^ 2 * s * inner ℝ (f s) (z 0 s)| ≤ 10 * A * C₀ / r ^ (m + 2) := by
  have hr0 : 0 < r := by linarith
  obtain ⟨hK, hC, hA, hKAC, hAC⟩ := H.nonneg
  obtain ⟨hI, hb⟩ := tail_inv_sq (g := fun s ↦ w s ^ 2 * s * inner ℝ (f s) (z 0 s))
    (M := 10 * A * C₀ / r ^ (m + 1)) hr0 ((H.gc 0).mono (Ioi_subset_Ioi hr0.le)) fun s hs ↦ by
      have hs0 : 0 < s := hr0.trans hs
      refine (H.g0_infty (hr.trans hs.le)).trans ?_
      rw [div_div, show m + 3 = (m + 1) + 2 by ring, pow_add]
      gcongr
  refine ⟨hI, hb.trans (le_of_eq ?_)⟩
  field_simp
  ring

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

/-! ### The coefficients on `(0, 1/2]` -/

private theorem a1_small {r : ℝ} (hr : r ∈ Ioc (0 : ℝ) (1 / 2)) :
    |highModeCoeff w z f 1 r| ≤ K * A * C₀ * r ^ (m + 2) * r := by
  rw [highModeCoeff_one]
  have := abs_integral_Ioc_le (g := fun s ↦ w s ^ 2 * s * inner ℝ (f s) (z 1 s)) hr.1.le
    (M := K * A * C₀ * r ^ (m + 2)) fun s hs ↦ (H.g1_origin ⟨hs.1, hs.2.trans hr.2⟩).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hs.1.le hs.2 _) H.hKAC)
  rwa [sub_zero] at this

private theorem a2_small {r : ℝ} (hr : r ∈ Ioc (0 : ℝ) (1 / 2)) :
    |highModeCoeff w z f 2 r| ≤ K * A * C₀ * r ^ (m + 4) * r := by
  rw [highModeCoeff_two]
  have := abs_integral_Ioc_le (g := fun s ↦ w s ^ 2 * s * inner ℝ (f s) (z 2 s)) hr.1.le
    (M := K * A * C₀ * r ^ (m + 4)) fun s hs ↦ (H.g2_origin ⟨hs.1, hs.2.trans hr.2⟩).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hs.1.le hs.2 _) H.hKAC)
  rwa [sub_zero] at this

private theorem a3_small {r : ℝ} (hr : r ∈ Ioc (0 : ℝ) (1 / 2)) :
    |highModeCoeff w z f 3 r| ≤ K * A * C₀ / r ^ (m + 1) + 520 * A * C₀ := by
  rw [highModeCoeff_three, abs_neg]
  obtain ⟨hI, hb⟩ := H.tail3_half
  have hc : IntegrableOn (fun s ↦ w s ^ 2 * s * inner ℝ (f s) (z 3 s)) (Ioc r (1 / 2)) := by
    refine (ContinuousOn.integrableOn_Icc ?_).mono_set Ioc_subset_Icc_self
    exact (H.gc 3).mono fun s hs ↦ hr.1.trans_le hs.1
  rw [← Ioc_union_Ioi_eq_Ioi hr.2, setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi hc hI]
  refine (abs_add_le _ _).trans (add_le_add ?_ hb)
  have hr0 := hr.1
  have hK := H.hKAC
  have := abs_integral_Ioc_inv_sq_le (g := fun s ↦ w s ^ 2 * s * inner ℝ (f s) (z 3 s)) hr.1
    hr.2 (M := K * A * C₀ / r ^ m) (by positivity) fun s hs ↦ by
      have hs0 : 0 < s := hr0.trans hs.1
      refine (H.g3_origin ⟨hs0, hs.2⟩).trans ?_
      rw [div_div, pow_add]
      gcongr
      exact hs.1.le
  refine this.trans (le_of_eq ?_)
  field_simp
  ring

/-- `a₀ = −∫_r^{1/2} − ∫_{1/2}^∞` on `(0, 1/2]`, with the tail at most `10 A C₀ 2^{m+2}`. -/
private theorem a0_small {r : ℝ} (hr : r ∈ Ioc (0 : ℝ) (1 / 2)) :
    |highModeCoeff w z f 0 r| ≤
      |∫ s in Ioc r (1 / 2), w s ^ 2 * s * inner ℝ (f s) (z 0 s)| +
        10 * 2 ^ (m + 2) * (A * C₀) := by
  rw [highModeCoeff_zero, abs_neg]
  obtain ⟨hI, hb⟩ := H.tail0 (r := 1 / 2) le_rfl
  have hc : IntegrableOn (fun s ↦ w s ^ 2 * s * inner ℝ (f s) (z 0 s)) (Ioc r (1 / 2)) := by
    refine (ContinuousOn.integrableOn_Icc ?_).mono_set Ioc_subset_Icc_self
    exact (H.gc 0).mono fun s hs ↦ hr.1.trans_le hs.1
  rw [← Ioc_union_Ioi_eq_Ioi hr.2, setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi hc hI]
  refine (abs_add_le _ _).trans (add_le_add le_rfl (hb.trans (le_of_eq ?_)))
  rw [one_div, inv_pow, div_inv_eq_mul]
  ring

/-! ### The coefficients on `[1/2, ∞)` -/

private theorem a0_large {r : ℝ} (hr : 1 / 2 ≤ r) :
    |highModeCoeff w z f 0 r| ≤ 10 * A * C₀ / r ^ (m + 2) := by
  rw [highModeCoeff_zero, abs_neg]
  exact (H.tail0 hr).2

private theorem a1_large {r : ℝ} (hr : 1 / 2 ≤ r) :
    |highModeCoeff w z f 1 r| ≤ (K + 10) * A * C₀ * r ^ (m + 1) * r := by
  rw [highModeCoeff_one]
  obtain ⟨hK, hC, hA, hKAC, hAC⟩ := H.nonneg
  have := abs_integral_Ioc_le (g := fun s ↦ w s ^ 2 * s * inner ℝ (f s) (z 1 s))
    (by linarith : (0 : ℝ) ≤ r) (M := (K + 10) * A * C₀ * r ^ (m + 1)) fun s hs ↦ by
      have hsr : s ^ (m + 1) ≤ r ^ (m + 1) := pow_le_pow_left₀ hs.1.le hs.2 _
      have hp : 0 ≤ r ^ (m + 1) := by have : 0 < r := by linarith
                                      positivity
      have e : (K + 10) * A * C₀ * r ^ (m + 1) =
          K * A * C₀ * r ^ (m + 1) + 10 * (A * C₀) * r ^ (m + 1) := by ring
      rw [e]
      rcases le_or_gt s (1 / 2) with h | h
      · refine (H.g1_origin ⟨hs.1, h⟩).trans ?_
        have h1 : s ^ (m + 2) ≤ s ^ (m + 1) :=
          pow_le_pow_of_le_one hs.1.le (by linarith) (by omega)
        have h2 := mul_le_mul_of_nonneg_left (h1.trans hsr) hKAC
        have h3 : 0 ≤ 10 * (A * C₀) * r ^ (m + 1) := by positivity
        linarith
      · refine (H.g1_infty h.le).trans ?_
        have h2 := mul_le_mul_of_nonneg_left hsr hAC
        have h3 : 0 ≤ K * A * C₀ * r ^ (m + 1) := by positivity
        linarith
  rw [sub_zero] at this
  calc _ ≤ _ := this
    _ = _ := by ring

private theorem a2_large {r : ℝ} (hr : 1 / 2 ≤ r) :
    |highModeCoeff w z f 2 r| ≤ 2 * (K + 130) * A * C₀ * (√r * exp (√2 * r)) := by
  rw [highModeCoeff_two]
  obtain ⟨hK, hC, hA, hKAC, hAC⟩ := H.nonneg
  have hr0 : 0 < r := by linarith
  have hq : 1 / 2 ≤ √r := by
    rw [Real.le_sqrt (by norm_num) hr0.le]
    linarith
  have := abs_integral_Ioc_grow (g := fun s ↦ w s ^ 2 * s * inner ℝ (f s) (z 2 s))
    (M := 2 * (K + 130) * A * C₀ * √r) hr0 (by positivity) fun s hs ↦ by
      have he : 1 ≤ exp (√2 * s) := Real.one_le_exp (mul_nonneg (Real.sqrt_nonneg 2) hs.1.le)
      rcases le_or_gt s (1 / 2) with h | h
      · refine (H.g2_origin ⟨hs.1, h⟩).trans ?_
        have h3 : s ^ (m + 4) ≤ 1 := pow_le_one₀ hs.1.le (by linarith)
        have h4 : K * A * C₀ * s ^ (m + 4) ≤ K * A * C₀ := mul_le_of_le_one_right hKAC h3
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
    |highModeCoeff w z f 3 r| ≤ 520 * A * C₀ * (√r * exp (-(√2 * r))) := by
  rw [highModeCoeff_three, abs_neg]
  have := (tail_decay (M := 130 * A * C₀) (by have := H.hA; have := H.hC; positivity) hr (H.gc 3)
    fun s hs ↦ H.g3_infty hs).2
  calc _ ≤ _ := this
    _ = _ := by ring

/-! ### Assembly -/

/-- On `(0, 1/2]`, the terms `a₁ z₀`, `a₃ z₂`, `a₂ z₃` are `O(r)`. -/
private theorem small_common {r : ℝ} (hr : r ∈ Ioc (0 : ℝ) (1 / 2)) :
    ‖variationOfParameters z (highModeCoeff w z f) r‖ ≤
      (3 * K + 520) * A * C₀ ^ 2 * r + |highModeCoeff w z f 0 r| * ‖z 1 r‖ := by
  obtain ⟨hK, hC, hA, hKAC, hAC⟩ := H.nonneg
  have hr0 := hr.1
  obtain ⟨n0, -, n2, n3⟩ := H.z0 r hr
  have b1 := H.a1_small hr
  have b3 := H.a3_small hr
  have b2 := H.a2_small hr
  refine (norm_combo_le _ _ _ _ _ _ _ _).trans ?_
  have p1 : |highModeCoeff w z f 1 r| * ‖z 0 r‖ ≤ K * A * C₀ ^ 2 * r := by
    calc _ ≤ K * A * C₀ * r ^ (m + 2) * r * (C₀ / r ^ (m + 2)) :=
          mul_le_mul b1 n0 (norm_nonneg _) (by positivity)
      _ = _ := by field_simp
  have p3 : |highModeCoeff w z f 3 r| * ‖z 2 r‖ ≤ K * A * C₀ ^ 2 * r + 520 * A * C₀ ^ 2 * r := by
    have hrm : r ^ (m + 2) ≤ r := pow_le_of_le_one hr0.le (by linarith [hr.2]) (by omega)
    calc _ ≤ (K * A * C₀ / r ^ (m + 1) + 520 * A * C₀) * (C₀ * r ^ (m + 2)) :=
          mul_le_mul b3 n2 (norm_nonneg _) (by positivity)
      _ = K * A * C₀ ^ 2 * r + 520 * A * C₀ ^ 2 * r ^ (m + 2) := by
          field_simp
          ring
      _ ≤ _ := by gcongr
  have p2 : |highModeCoeff w z f 2 r| * ‖z 3 r‖ ≤ K * A * C₀ ^ 2 * r := by
    calc _ ≤ K * A * C₀ * r ^ (m + 4) * r * (C₀ / r ^ (m + 4)) :=
          mul_le_mul b2 n3 (norm_nonneg _) (by positivity)
      _ = _ := by field_simp
  have e : (3 * K + 520) * A * C₀ ^ 2 * r =
      K * A * C₀ ^ 2 * r + K * A * C₀ ^ 2 * r + (K * A * C₀ ^ 2 * r + 520 * A * C₀ ^ 2 * r) := by
    ring
  rw [e]
  linarith

/-- The components on `[1/2, ∞)`. -/
private theorem large {r : ℝ} (hr : 1 / 2 ≤ r) :
    |variationOfParameters z (highModeCoeff w z f) r 0| ≤ (9 * K + 3140) * A * C₀ ^ 2 ∧
      |variationOfParameters z (highModeCoeff w z f) r 1| ≤ (6 * K + 860) * A * C₀ ^ 2 := by
  obtain ⟨hK, hC, hA, hKAC, hAC⟩ := H.nonneg
  have hr0 : 0 < r := by linarith
  obtain ⟨⟨z00, z01⟩, ⟨z10, z11⟩, ⟨z20, z21⟩, ⟨z30, z31⟩⟩ := H.zinf r hr
  have b0 := H.a0_large hr
  have b1 := H.a1_large hr
  have b2 := H.a2_large hr
  have b3 := H.a3_large hr
  have hq := Real.sqrt_nonneg r
  have hqpos : 0 < √r := Real.sqrt_pos.2 hr0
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
  constructor
  · refine (abs_combo_apply_le _ _ _ _ _ _ _ _ 0).trans ?_
    have p1 : |highModeCoeff w z f 1 r| * |z 0 r 0| ≤ (K + 10) * A * C₀ ^ 2 := by
      calc _ ≤ (K + 10) * A * C₀ * r ^ (m + 1) * r * (C₀ / r ^ (m + 2)) :=
            mul_le_mul b1 z00 (abs_nonneg _) (by positivity)
        _ = _ := by field_simp; ring
    have p0 : |highModeCoeff w z f 0 r| * |z 1 r 0| ≤ 10 * A * C₀ ^ 2 := by
      calc _ ≤ 10 * A * C₀ / r ^ (m + 2) * (C₀ * r ^ (m + 2)) :=
            mul_le_mul b0 z10 (abs_nonneg _) (by positivity)
        _ = _ := by field_simp
    have p3 : |highModeCoeff w z f 3 r| * |z 2 r 0| ≤ 520 * A * C₀ * C₀ * 4 :=
      prod_le (by positivity) hC hq (exp_pos _).le b3 z20 eP e5
    have p2 : |highModeCoeff w z f 2 r| * |z 3 r 0| ≤ 2 * (K + 130) * A * C₀ * C₀ * 4 :=
      prod_le (by positivity) hC hq (exp_pos _).le b2 z30 eM e5
    nlinarith
  · refine (abs_combo_apply_le _ _ _ _ _ _ _ _ 1).trans ?_
    have p1 : |highModeCoeff w z f 1 r| * |z 0 r 1| ≤ 4 * (K + 10) * A * C₀ ^ 2 := by
      calc _ ≤ (K + 10) * A * C₀ * r ^ (m + 1) * r * (C₀ / r ^ (m + 4)) :=
            mul_le_mul b1 z01 (abs_nonneg _) (by positivity)
        _ = (K + 10) * A * C₀ ^ 2 * (1 / r ^ 2) := by field_simp; ring
        _ ≤ (K + 10) * A * C₀ ^ 2 * 4 := mul_le_mul_of_nonneg_left hr2 (by positivity)
        _ = _ := by ring
    have p0 : |highModeCoeff w z f 0 r| * |z 1 r 1| ≤ 40 * A * C₀ ^ 2 := by
      calc _ ≤ 10 * A * C₀ / r ^ (m + 2) * (C₀ * r ^ m) :=
            mul_le_mul b0 z11 (abs_nonneg _) (by positivity)
        _ = 10 * A * C₀ ^ 2 * (1 / r ^ 2) := by field_simp; ring
        _ ≤ 10 * A * C₀ ^ 2 * 4 := mul_le_mul_of_nonneg_left hr2 (by positivity)
        _ = _ := by ring
    have p3 : |highModeCoeff w z f 3 r| * |z 2 r 1| ≤ 520 * A * C₀ * C₀ * 1 :=
      prod_le (by positivity) hC hq (exp_pos _).le b3 z21 eP e1
    have p2 : |highModeCoeff w z f 2 r| * |z 3 r 1| ≤ 2 * (K + 130) * A * C₀ * C₀ * 1 :=
      prod_le (by positivity) hC hq (exp_pos _).le b2 z31 eM e1
    nlinarith

/-- The norm on `[1/2, ∞)`. -/
private theorem large_norm {r : ℝ} (hr : 1 / 2 ≤ r) :
    ‖variationOfParameters z (highModeCoeff w z f) r‖ ≤ (15 * K + 4000) * A * C₀ ^ 2 := by
  obtain ⟨c0, c1⟩ := H.large hr
  refine (norm_le_abs_add_abs _).trans ?_
  have : 0 ≤ A * C₀ ^ 2 := by have := H.hA; positivity
  nlinarith

end General

/-! ### The three regimes near the origin -/

variable {n : ℕ} {z : Fin 4 → ℝ → ℝ²} {f : ℝ → ℝ²} {K C₀ A : ℝ}

/-- `k = 2`: `‖u‖ ≤ (4K + 560) A C₀²` on `(0, 1/2]`. -/
private theorem small_zero (H : Setting w 0 z f K C₀ A) {r : ℝ} (hr : r ∈ Ioc (0 : ℝ) (1 / 2)) :
    ‖variationOfParameters z (highModeCoeff w z f) r‖ ≤ (4 * K + 560) * A * C₀ ^ 2 := by
  obtain ⟨hK, hC, hA, hKAC, hAC⟩ := H.nonneg
  have hc := H.small_common hr
  have hI := abs_integral_Ioc_le (g := fun s ↦ w s ^ 2 * s * inner ℝ (f s) (z 0 s)) hr.2
    (M := K * A * C₀) fun s hs ↦ by
      have := H.g0_origin ⟨hr.1.trans hs.1, hs.2⟩
      rwa [pow_zero, div_one] at this
  have hI' : K * A * C₀ * (1 / 2 - r) ≤ K * A * C₀ :=
    mul_le_of_le_one_right hKAC (by linarith [hr.1])
  have b0 : |highModeCoeff w z f 0 r| ≤ K * A * C₀ + 40 * (A * C₀) := by
    have := H.a0_small hr
    norm_num at this ⊢
    linarith
  have n1 := (H.z0 r hr).2.1
  rw [pow_zero, mul_one] at n1
  have p0 : |highModeCoeff w z f 0 r| * ‖z 1 r‖ ≤ (K * A * C₀ + 40 * (A * C₀)) * C₀ :=
    mul_le_mul b0 n1 (norm_nonneg _) (by positivity)
  have hr1 : r ≤ 1 := by linarith [hr.2]
  have : (3 * K + 520) * A * C₀ ^ 2 * r ≤ (3 * K + 520) * A * C₀ ^ 2 :=
    mul_le_of_le_one_right (by positivity) hr1
  nlinarith

/-- `k = 3`: `‖u‖ ≤ (7K + 1200) A C₀² r |log r|` on `(0, 1/2]`. -/
private theorem small_one (H : Setting w 1 z f K C₀ A) {r : ℝ} (hr : r ∈ Ioc (0 : ℝ) (1 / 2)) :
    ‖variationOfParameters z (highModeCoeff w z f) r‖ ≤
      (7 * K + 1200) * A * C₀ ^ 2 * (r * |log r|) := by
  obtain ⟨hK, hC, hA, hKAC, hAC⟩ := H.nonneg
  have hr0 := hr.1
  have hc := H.small_common hr
  have hI := abs_integral_Ioc_inv_le (g := fun s ↦ w s ^ 2 * s * inner ℝ (f s) (z 0 s)) hr.1
    hr.2 hKAC fun s hs ↦ by
      have := H.g0_origin ⟨hr.1.trans hs.1, hs.2⟩
      rwa [pow_one] at this
  have b0 : |highModeCoeff w z f 0 r| ≤ K * A * C₀ * |log r| + 80 * (A * C₀) := by
    have := H.a0_small hr
    norm_num at this ⊢
    linarith
  have n1 := (H.z0 r hr).2.1
  rw [pow_one] at n1
  have p0 : |highModeCoeff w z f 0 r| * ‖z 1 r‖ ≤
      (K * A * C₀ * |log r| + 80 * (A * C₀)) * (C₀ * r) :=
    mul_le_mul b0 n1 (norm_nonneg _) (by positivity)
  have hL2 := half_le_abs_log hr.1 hr.2
  have key : r ≤ 2 * (r * |log r|) := by nlinarith
  have hX : 0 ≤ (3 * K + 600) * A * C₀ ^ 2 := by positivity
  have h1 := mul_le_mul_of_nonneg_left key hX
  have e : (K * A * C₀ * |log r| + 80 * (A * C₀)) * (C₀ * r) =
      K * A * C₀ ^ 2 * (r * |log r|) + 80 * A * C₀ ^ 2 * r := by ring
  rw [e] at p0
  have e2 : (7 * K + 1200) * A * C₀ ^ 2 * (r * |log r|) =
      (3 * K + 600) * A * C₀ ^ 2 * (2 * (r * |log r|)) + K * A * C₀ ^ 2 * (r * |log r|) := by
    ring
  rw [e2]
  have e3 : (3 * K + 520) * A * C₀ ^ 2 * r + 80 * A * C₀ ^ 2 * r =
      (3 * K + 600) * A * C₀ ^ 2 * r := by ring
  linarith

/-- `k = n + 4 ≥ 4`: `‖u‖ ≤ (4K + 520 + 10·2^{n+4}) A C₀² r` on `(0, 1/2]`. -/
private theorem small_ge (H : Setting w (n + 2) z f K C₀ A) {r : ℝ} (hr : r ∈ Ioc (0 : ℝ) (1 / 2)) :
    ‖variationOfParameters z (highModeCoeff w z f) r‖ ≤
      (4 * K + 520 + 10 * 2 ^ (n + 4)) * A * C₀ ^ 2 * r := by
  obtain ⟨hK, hC, hA, hKAC, hAC⟩ := H.nonneg
  have hr0 := hr.1
  have hc := H.small_common hr
  have hI := abs_integral_Ioc_inv_sq_le (g := fun s ↦ w s ^ 2 * s * inner ℝ (f s) (z 0 s)) hr.1
    hr.2 (M := K * A * C₀ / r ^ n) (by positivity) fun s hs ↦ by
      have hs0 : 0 < s := hr0.trans hs.1
      refine (H.g0_origin ⟨hs0, hs.2⟩).trans ?_
      rw [div_div, pow_add]
      gcongr
      exact hs.1.le
  have b0 : |highModeCoeff w z f 0 r| ≤ K * A * C₀ / r ^ n / r + 10 * 2 ^ (n + 4) * (A * C₀) := by
    have := H.a0_small hr
    linarith
  have n1 := (H.z0 r hr).2.1
  have p0 : |highModeCoeff w z f 0 r| * ‖z 1 r‖ ≤
      (K * A * C₀ / r ^ n / r + 10 * 2 ^ (n + 4) * (A * C₀)) * (C₀ * r ^ (n + 2)) :=
    mul_le_mul b0 n1 (norm_nonneg _) (by positivity)
  have hrn : r ^ (n + 2) ≤ r := pow_le_of_le_one hr0.le (by linarith [hr.2]) (by omega)
  have e : (K * A * C₀ / r ^ n / r + 10 * 2 ^ (n + 4) * (A * C₀)) * (C₀ * r ^ (n + 2)) =
      K * A * C₀ ^ 2 * r + 10 * 2 ^ (n + 4) * (A * C₀ ^ 2) * r ^ (n + 2) := by
    field_simp
    ring
  rw [e] at p0
  have h2 : 10 * 2 ^ (n + 4) * (A * C₀ ^ 2) * r ^ (n + 2) ≤ 10 * 2 ^ (n + 4) * (A * C₀ ^ 2) * r :=
    mul_le_mul_of_nonneg_left hrn (by positivity)
  have e2 : (4 * K + 520 + 10 * 2 ^ (n + 4)) * A * C₀ ^ 2 * r =
      (3 * K + 520) * A * C₀ ^ 2 * r + K * A * C₀ ^ 2 * r +
        10 * 2 ^ (n + 4) * (A * C₀ ^ 2) * r := by
    ring
  rw [e2]
  linarith

end Setting

/-- The envelopes of `IsHighModeBasis` with `k = m + 2`, as powers. -/
private theorem envelope_eq (m : ℕ) (C r : ℝ) :
    C * r ^ (-((m + 2 : ℕ) : ℤ)) = C / r ^ (m + 2) ∧
      C * r ^ (((m + 2 : ℕ) : ℤ) - 2) = C * r ^ m ∧
      C * r ^ ((m + 2 : ℕ) : ℤ) = C * r ^ (m + 2) ∧
      C * r ^ (-((m + 2 : ℕ) : ℤ) - 2) = C / r ^ (m + 4) := by
  have e2 : ((m + 2 : ℕ) : ℤ) - 2 = ((m : ℕ) : ℤ) := by push_cast; ring
  have e4 : -((m + 2 : ℕ) : ℤ) - 2 = -((m + 4 : ℕ) : ℤ) := by push_cast; ring
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [zpow_neg, zpow_natCast, div_eq_mul_inv]
  · rw [e2, zpow_natCast]
  · rw [zpow_natCast]
  · rw [e4, zpow_neg, zpow_natCast, div_eq_mul_inv]

end HighModeEstimates

open HighModeEstimates ModeOneEstimates

/-- **Estimates (4.17), (4.18) of the paper** (blueprint H7): for `k ≥ 2` and a matched
higher-mode basis there is `C ≥ 0` such that, for every continuous forcing `f` with `‖f‖ ≤ A/r` on
`(0, 2]` and `|f₁| ≤ A/r²`, `|f₂| ≤ A` on `[2, ∞)`, the particular solution (4.16) is at most
`C A`, `C A r |log r|` or `C A r` on `(0, 1/2]` for `k = 2`, `k = 3` or `k ≥ 4`, and at most `C A`
on `[1/2, ∞)`. -/
theorem IsHighModeBasis.exists_highMode_estimates (hw : IsVortexProfile w) (hk : 2 ≤ k)
    {z z' : Fin 4 → ℝ → ℝ²} (hz : IsHighModeBasis w k z z') :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (f : ℝ → ℝ²) (A : ℝ), ContinuousOn f (Ioi 0) →
      (∀ r ∈ Ioc (0 : ℝ) 2, ‖f r‖ ≤ A / r) →
      (∀ r, 2 ≤ r → |f r 0| ≤ A / r ^ 2 ∧ |f r 1| ≤ A) →
      (∀ r ∈ Ioc (0 : ℝ) (1 / 2), ‖variationOfParameters z (highModeCoeff w z f) r‖ ≤
        C * A * (if k = 2 then 1 else if k = 3 then r * |log r| else r)) ∧
      ∀ r, 1 / 2 ≤ r → ‖variationOfParameters z (highModeCoeff w z f) r‖ ≤ C * A := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 2 := ⟨k - 2, by omega⟩
  obtain ⟨hsol, -, C₀, h0, hinf⟩ := hz
  obtain ⟨K, hK, hwK⟩ := exists_sq_le hw
  have hC₀ : 0 ≤ C₀ := by
    have h := (norm_nonneg _).trans (h0 (1 / 2) ⟨by norm_num, le_rfl⟩).1.1
    rw [(envelope_eq m C₀ (1 / 2)).1] at h
    have hp : (0 : ℝ) < (1 / 2) ^ (m + 2) := by positivity
    exact (div_nonneg_iff.mp h).elim (fun h ↦ h.1) fun h ↦ absurd h.2 (not_le.mpr hp)
  refine ⟨C₀ ^ 2 * (20 * K + 20 * 2 ^ (m + 2) + 7000), by positivity,
    fun f A hfc hf₀ hf₁ ↦ ?_⟩
  have hA : 0 ≤ A := by
    have := hf₀ 1 ⟨one_pos, by norm_num⟩
    rw [div_one] at this
    exact (norm_nonneg _).trans this
  have hcw : ContinuousOn w (Ioi 0) := fun x hx ↦ (hw.continuousAt hx).continuousWithinAt
  have hzc : ∀ i, ContinuousOn (z i) (Ioi 0) := fun i r hr ↦
    (hsol i r hr).1.continuousAt.continuousWithinAt
  have H : Setting w m z f K C₀ A :=
    { hK := hK, hC := hC₀, hA := hA, wsq := hwK, wone := fun s hs ↦ sq_le_one hw hs
      gc := fun i ↦ ((hcw.pow 2).mul continuousOn_id).mul (hfc.inner (hzc i))
      f0 := hf₀, finf := fun s hs ↦ forcing_bounds hf₀ hf₁ hs
      z0 := fun r hr ↦ by
        obtain ⟨e1, e2, e3, e4⟩ := envelope_eq m C₀ r
        have := h0 r hr
        rw [e1, e2, e3, e4] at this
        exact ⟨this.1.1, this.2.1.1, this.2.2.1.1, this.2.2.2.1⟩
      zinf := fun r hr ↦ by
        obtain ⟨e1, e2, e3, e4⟩ := envelope_eq m C₀ r
        have := hinf r hr
        rw [e1, e2, e3, e4] at this
        exact ⟨⟨this.1.1, this.1.2.1⟩, ⟨this.2.1.1, this.2.1.2.1⟩,
          ⟨this.2.2.1.1, this.2.2.1.2.1⟩, ⟨this.2.2.2.1, this.2.2.2.2.1⟩⟩ }
  have hAC2 : 0 ≤ A * C₀ ^ 2 := by positivity
  have hKAC2 : 0 ≤ K * A * C₀ ^ 2 := by positivity
  have hP : 0 ≤ 2 ^ (m + 2) * A * C₀ ^ 2 := by positivity
  refine ⟨fun r hr ↦ ?_, fun r hr ↦ ?_⟩
  · have hr0 := hr.1
    rcases m with _ | _ | n
    · rw [if_pos (by norm_num)]
      refine (H.small_zero hr).trans ?_
      norm_num at hP ⊢
      nlinarith
    · rw [if_neg (by norm_num), if_pos (by norm_num)]
      refine (H.small_one hr).trans ?_
      have hL : 0 ≤ r * |log r| := by positivity
      nlinarith [mul_nonneg hKAC2 hL, mul_nonneg hAC2 hL]
    · rw [if_neg (by omega), if_neg (by omega)]
      refine (H.small_ge hr).trans ?_
      rw [show n + 1 + 1 + 2 = n + 4 by ring]
      have hP' : 0 ≤ 2 ^ (n + 4) * A * C₀ ^ 2 := by positivity
      nlinarith [mul_nonneg hKAC2 hr0.le, mul_nonneg hAC2 hr0.le, mul_nonneg hP' hr0.le]
  · refine (H.large_norm hr).trans ?_
    nlinarith

end GLSolvability
