/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GLSolvability.Preliminaries.Analysis.InnerProductSpace.LogPotential
public import Mathlib.Topology.MetricSpace.Holder

/-!
# Hölder continuity of the gradient of the logarithmic potential

Node M9 of `BLUEPRINT.md` (third part). For a bounded measurable `f` supported in the closed disc
`B̄_a`, the gradient `∇N f` of the logarithmic potential is `α`-Hölder on `ℝ²` for every `α < 1`,
with constant `C_{a,α} sup |f|`.

The proof uses the inversion identity `|z/|z|² - z'/|z'|²| = |z - z'| / (|z| |z'|)`, which gives
`|z/|z|² - z'/|z'|²| ≤ 2 |z - z'|^α (|z|^(-1-α) + |z'|^(-1-α))`, and the local integrability of
`|z|^(-1-α)` in the plane.

## Main results

* `exists_holderWith_logPotentialGrad`
-/

@[expose] public section

open MeasureTheory Metric Set Filter Real
open scoped NNReal

private abbrev Plane := EuclideanSpace ℝ (Fin 2)

private noncomputable def inversionKernel (z : Plane) : Plane := (‖z‖ ^ 2)⁻¹ • z

private theorem norm_inversionKernel (z : Plane) : ‖inversionKernel z‖ = ‖z‖⁻¹ := by
  by_cases hz : z = 0
  · simp [hz, inversionKernel]
  simp only [inversionKernel, norm_smul, Real.norm_eq_abs]
  rw [abs_of_nonneg (by positivity), ← div_eq_inv_mul, pow_two,
    div_mul_cancel_left₀ (norm_ne_zero_iff.mpr hz)]

private theorem norm_sub_inversionKernel {z z' : Plane} (hz : z ≠ 0) (hz' : z' ≠ 0) :
    ‖inversionKernel z - inversionKernel z'‖ = ‖z - z'‖ / (‖z‖ * ‖z'‖) := by
  simpa only [inversionKernel, one_div, inv_pow, one_pow, dist_eq_norm, div_eq_mul_inv,
    one_mul, mul_comm]
    using dist_div_norm_sq_smul hz hz' 1

private theorem inversionKernel_holder_bound {α : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1)
    {z z' : Plane} (hz : z ≠ 0) (hz' : z' ≠ 0) :
    ‖inversionKernel z - inversionKernel z'‖ ≤
      2 * ‖z - z'‖ ^ α * (‖z‖ ^ (-1 - α) + ‖z'‖ ^ (-1 - α)) := by
  wlog hle : ‖z‖ ≤ ‖z'‖ generalizing z z'
  · simpa only [norm_sub_rev (inversionKernel z') _, norm_sub_rev z' z,
      add_comm (‖z'‖ ^ (-1 - α))] using this hz' hz (le_of_not_ge hle)
  let d := ‖z - z'‖
  let r := ‖z‖
  have hr : 0 < r := norm_pos_iff.mpr hz
  have hd : 0 ≤ d := norm_nonneg _
  have hrpow : r ^ (-1 - α) = r⁻¹ / r ^ α := by
    rw [Real.rpow_sub hr, Real.rpow_neg_one]
  suffices h : ‖inversionKernel z - inversionKernel z'‖ ≤ 2 * d ^ α * r ^ (-1 - α) by
    exact h.trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by positivity))
      (by positivity))
  by_cases hs : d ≤ r
  · have hsplit : d = d ^ α * d ^ (1 - α) := by
      rw [← Real.rpow_add_of_nonneg hd hα₀ (sub_nonneg.mpr hα₁),
        show α + (1 - α) = 1 by ring, Real.rpow_one]
    calc
      _ = d / (r * ‖z'‖) := norm_sub_inversionKernel hz hz'
      _ ≤ d / (r * r) := div_le_div_of_nonneg_left hd (mul_pos hr hr)
        (mul_le_mul_of_nonneg_left hle hr.le)
      _ ≤ d ^ α * r ^ (1 - α) / (r * r) := by
        conv_lhs => rw [hsplit]
        exact div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hd hs (sub_nonneg.mpr hα₁))
            (by positivity)) (by positivity)
      _ = d ^ α * r ^ (-1 - α) := by
        rw [Real.rpow_sub hr, Real.rpow_one, hrpow]
        field_simp
      _ ≤ _ := by
        rw [mul_assoc]
        exact le_mul_of_one_le_left (by positivity) (by norm_num)
  · have hpow : r ^ α ≤ d ^ α := Real.rpow_le_rpow hr.le (le_of_not_ge hs) hα₀
    have hmul : r⁻¹ ≤ d ^ α * (r⁻¹ / r ^ α) := by
      calc
        _ = r ^ α * (r⁻¹ / r ^ α) := by field_simp
        _ ≤ _ := mul_le_mul_of_nonneg_right hpow (by positivity)
    calc
      _ ≤ ‖inversionKernel z‖ + ‖inversionKernel z'‖ := norm_sub_le _ _
      _ ≤ 2 * r⁻¹ := by
        rw [norm_inversionKernel, norm_inversionKernel, two_mul]
        exact add_le_add le_rfl (inv_anti₀ hr hle)
      _ ≤ _ := by
        rw [hrpow, mul_assoc]
        exact mul_le_mul_of_nonneg_left hmul (by norm_num)

private theorem exists_uniform_rpow_integral_bound (a p : ℝ) (hp : p < 2) (hp₀ : 0 ≤ p) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ x : Plane,
      IntegrableOn (fun y : Plane => ‖x - y‖ ^ (-p)) (closedBall 0 a) ∧
      (∫ y in closedBall 0 a, ‖x - y‖ ^ (-p)) ≤ B := by
  let k (z : Plane) := ‖z‖ ^ (-p)
  have hk : Measurable k := continuous_norm.measurable.pow_const _
  have hi : IntegrableOn k (ball 0 1) := by
    apply integrableOn_ball_of_norm_le_rpow (by simp [Plane]) (α := p) (C := 1)
      (by simpa [Plane] using hp) _ hk.aestronglyMeasurable
    exact Eventually.of_forall fun z => by
      simp [k, abs_of_nonneg (Real.rpow_nonneg (norm_nonneg z) _)]
  let j := (ball (0 : Plane) 1).indicator k
  have hj : Integrable j := (integrable_indicator_iff measurableSet_ball).mpr hi
  have hj₀ (z : Plane) : 0 ≤ j z :=
    indicator_nonneg (fun y _ => Real.rpow_nonneg (norm_nonneg y) _) z
  let s := closedBall (0 : Plane) a
  refine ⟨(∫ z, j z) + volume.real s, add_nonneg (integral_nonneg hj₀) (by positivity), ?_⟩
  intro x
  let J (y : Plane) := j (x - y)
  have hm := volume.measurePreserving_sub_left x
  have he : MeasurableEmbedding (fun y : Plane => x - y) := by
    have hiso : Isometry (fun y : Plane => x - y) := Isometry.of_dist_eq fun y z => by
      simp only [dist_eq_norm]
      rw [show (x - y) - (x - z) = -(y - z) by abel, norm_neg]
    exact hiso.isClosedEmbedding.measurableEmbedding
  have hJ : Integrable J := (hm.integrable_comp_emb he).mpr hj
  have hJ₀ (y : Plane) : 0 ≤ J y := hj₀ _
  have hle (y : Plane) : k (x - y) ≤ J y + 1 := by
    by_cases h : x - y ∈ ball (0 : Plane) 1
    · simpa only [J, j, indicator_of_mem h] using le_add_of_nonneg_right zero_le_one
    · have hge : 1 ≤ ‖x - y‖ := le_of_not_gt (fun hl => h (mem_ball_zero_iff.mpr hl))
      simpa only [J, j, indicator_of_notMem h, zero_add, Real.one_rpow] using
        Real.rpow_le_rpow_of_nonpos zero_lt_one hge (neg_nonpos.mpr hp₀)
  have hconst : IntegrableOn (fun _ : Plane => (1 : ℝ)) s :=
    integrableOn_const (measure_closedBall_lt_top.ne)
  have hdom := hJ.integrableOn.add hconst
  have hint : IntegrableOn (fun y => k (x - y)) s :=
    hdom.mono' (hk.comp (measurable_const.sub measurable_id)).aestronglyMeasurable
      (Eventually.of_forall fun y => by
        rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
        exact hle y)
  refine ⟨hint, ?_⟩
  calc
    _ ≤ ∫ y in s, J y + 1 := integral_mono hint hdom hle
    _ = (∫ y in s, J y) + volume.real s := by
      rw [integral_add hJ.integrableOn hconst, setIntegral_const, smul_eq_mul, mul_one]
    _ ≤ _ := add_le_add
      ((setIntegral_le_integral hJ (Eventually.of_forall hJ₀)).trans_eq (hm.integral_comp he j))
      le_rfl

/-- **The gradient of the logarithmic potential is Hölder** (blueprint M9): for `α < 1` there is
`C` depending only on `a` and `α` such that, for every measurable `f` with `|f| ≤ F` supported in
`B̄_a`, `∇N f` is `α`-Hölder on `ℝ²` with constant `C F`. -/
theorem exists_holderWith_logPotentialGrad (a : ℝ) {α : ℝ≥0} (hα : α < 1) :
    ∃ C : ℝ≥0, ∀ (f : EuclideanSpace ℝ (Fin 2) → ℝ) (F : ℝ≥0), AEStronglyMeasurable f volume →
      (∀ y, |f y| ≤ F) → Function.support f ⊆ closedBall 0 a →
      HolderWith (C * F) α (logPotentialGrad f) := by
  have hα₁ : (α : ℝ) < 1 := by exact_mod_cast hα
  obtain ⟨B, hB, hpow⟩ :=
    exists_uniform_rpow_integral_bound a (1 + α) (by linarith) (by positivity)
  obtain ⟨_, _, hinv⟩ := exists_uniform_rpow_integral_bound a 1 (by norm_num) (by norm_num)
  let c : ℝ := (2 * π)⁻¹
  have hc : 0 ≤ c := by dsimp [c]; positivity
  let C : ℝ≥0 := ⟨c * (4 * B), by positivity⟩
  refine ⟨C, fun f F hf hF hs x x' => ?_⟩
  let s := closedBall (0 : Plane) a
  let G (x y : Plane) := f y • inversionKernel (x - y)
  have hG (x : Plane) : IntegrableOn (G x) s := by
    have hi : IntegrableOn (fun y : Plane => ‖x - y‖⁻¹) s := by
      simpa only [Real.rpow_neg_one] using (hinv x).1
    apply (hi.const_mul (F : ℝ)).mono'
    · exact (hf.mono_measure Measure.restrict_le_self).smul
        (by unfold inversionKernel; fun_prop)
    · exact Eventually.of_forall fun y => by
        rw [show G x y = _ from rfl, norm_smul, norm_inversionKernel, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_right (hF y) (by positivity)
  have hgrad (x : Plane) : logPotentialGrad f x = c • ∫ y in s, G x y := by
    simp only [logPotentialGrad, c, G, inversionKernel, smul_smul, ← div_eq_mul_inv]
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero]
    intro y hy
    have hfy : f y = 0 := Function.notMem_support.mp (fun h => hy (hs h))
    simp [hfy]
  have hdist : ‖logPotentialGrad f x - logPotentialGrad f x'‖ ≤
      (C : ℝ) * F * ‖x - x'‖ ^ (α : ℝ) := by
    let d := ‖x - x'‖ ^ (α : ℝ)
    let q (x y : Plane) := ‖x - y‖ ^ (-(1 + (α : ℝ)))
    let Q (y : Plane) := (F : ℝ) * (2 * d) * (q x y + q x' y)
    have hq (x : Plane) : IntegrableOn (q x) s := (hpow x).1
    have hQ : IntegrableOn Q s := ((hq x).add (hq x')).const_mul _
    have hbound : ∀ᵐ y ∂volume.restrict s, ‖G x y - G x' y‖ ≤ Q y := by
      filter_upwards [ae_mono Measure.restrict_le_self (volume.ae_ne x),
        ae_mono Measure.restrict_le_self (volume.ae_ne x')] with y hy hy'
      rw [show G x y - G x' y = f y • (inversionKernel (x - y) - inversionKernel (x' - y))
        from (smul_sub _ _ _).symm, norm_smul, Real.norm_eq_abs]
      have hk := inversionKernel_holder_bound α.coe_nonneg hα₁.le
        (sub_ne_zero.mpr hy.symm) (sub_ne_zero.mpr hy'.symm)
      rw [show (x - y) - (x' - y) = x - x' by abel,
        show -1 - (α : ℝ) = -(1 + (α : ℝ)) by ring] at hk
      exact (mul_le_mul (hF y) hk (norm_nonneg _) F.coe_nonneg).trans_eq
        (by simp [Q, d, q, mul_assoc])
    rw [hgrad, hgrad, ← smul_sub, ← integral_sub (hG x) (hG x'), norm_smul, Real.norm_eq_abs,
      abs_of_nonneg hc]
    calc
      _ ≤ c * ∫ y in s, Q y := mul_le_mul_of_nonneg_left (norm_integral_le_of_norm_le hQ hbound) hc
      _ = c * ((F : ℝ) * (2 * d) * ((∫ y in s, q x y) + ∫ y in s, q x' y)) := by
        rw [show Q = fun y => ((F : ℝ) * (2 * d)) * (q x y + q x' y) from rfl,
          integral_const_mul, integral_add (hq x) (hq x')]
      _ ≤ c * ((F : ℝ) * (2 * d) * (B + B)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
          (add_le_add (hpow x).2 (hpow x').2) (by positivity)) hc
      _ = _ := by
        change c * ((F : ℝ) * (2 * d) * (B + B)) = (c * (4 * B)) * F * d
        ring
  rw [edist_nndist, edist_nndist, ← ENNReal.coe_rpow_of_nonneg _ α.coe_nonneg, ← ENNReal.coe_mul,
    ENNReal.coe_le_coe]
  have h : dist (logPotentialGrad f x) (logPotentialGrad f x') ≤
      ((C * F : ℝ≥0) : ℝ) * dist x x' ^ (α : ℝ) := by
    simpa only [dist_eq_norm, NNReal.coe_mul] using hdist
  exact_mod_cast h
