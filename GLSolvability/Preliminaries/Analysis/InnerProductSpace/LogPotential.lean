/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.Calculus.UniformLimitsDeriv
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Integral
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Measure.Haar.Unique

/-!
# The logarithmic potential of a bounded density in the plane

Node M9 of `BLUEPRINT.md` (first part). For a bounded measurable `f : ℝ² → ℝ` supported in the
closed disc `B̄_a`, the logarithmic potential
`N f(x) = (2π)⁻¹ ∫ log|x - y| f(y) dy`
is `C¹` on `ℝ²`, with gradient `∇N f(x) = (2π)⁻¹ ∫ (x - y)/|x - y|² f(y) dy`, and on `B_{2a}`
both are bounded by `C_a sup |f|` with `C_a` depending only on `a`.

The Hölder continuity of `∇N f` and the identity `∫ N f Δη = ∫ f η` (the rest of M9) are proved
in later files.

## Main definitions

* `logPotential f x`, `logPotentialGrad f x`

## Main results

* `hasGradientAt_logPotential`, `continuous_logPotentialGrad`, `contDiff_logPotential`
* `exists_bound_logPotential`
-/

@[expose] public section

open MeasureTheory Metric Real Set Filter InnerProductSpace
open scoped Topology

noncomputable section

/-- The logarithmic potential `N f(x) = (2π)⁻¹ ∫ log|x - y| f(y) dy` of `f : ℝ² → ℝ`. -/
def logPotential (f : EuclideanSpace ℝ (Fin 2) → ℝ) (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (2 * π)⁻¹ * ∫ y, log ‖x - y‖ * f y

/-- The gradient of the logarithmic potential, `(2π)⁻¹ ∫ (x - y)/|x - y|² f(y) dy`. -/
def logPotentialGrad (f : EuclideanSpace ℝ (Fin 2) → ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) :=
  (2 * π)⁻¹ • ∫ y, (f y / ‖x - y‖ ^ 2) • (x - y)

local notation "Plane" => EuclideanSpace ℝ (Fin 2)

/-- Convolution with a scalar density, before multiplication by the normalizing constant. -/
private def potential {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    (k : Plane → G) (f : Plane → ℝ) (x : Plane) : G :=
  ∫ y, f y • k (x - y)

/-- A translated reflection is a measurable embedding. -/
private theorem reflection_embedding (x : Plane) : MeasurableEmbedding (fun y ↦ x - y) := by
  have h : Isometry (fun y ↦ x - y) := Isometry.of_dist_eq fun y z ↦ by
    simp only [dist_eq_norm]
    rw [show (x - y) - (x - z) = -(y - z) by abel, norm_neg]
  exact h.isClosedEmbedding.measurableEmbedding

/-- A ball containing all translated points of the support. -/
private theorem support_preimage_ball {x : Plane} {a R : ℝ} (hx : x ∈ ball 0 R) :
    closedBall (0 : Plane) a ⊆ (fun y ↦ x - y) ⁻¹' ball 0 (R + a) := by
  intro y hy
  rw [mem_ball_zero_iff] at hx
  rw [mem_closedBall_zero_iff] at hy
  exact mem_ball_zero_iff.mpr ((norm_sub_le x y).trans_lt (add_lt_add_of_lt_of_le hx hy))

/-- The inverse radial distance is locally integrable in two dimensions. -/
private theorem integrableOn_inv_norm (R : ℝ) :
    IntegrableOn (fun z : Plane ↦ ‖z‖⁻¹) (ball 0 R) := by
  refine integrableOn_ball_of_norm_le_rpow (by simp) (α := 1) (C := 1)
    (by simp) ?_ ((continuous_norm.measurable.inv).aestronglyMeasurable)
  exact Eventually.of_forall fun z ↦ by
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), one_mul, Real.rpow_neg_one]

/-- On a bounded ball, the absolute logarithm is bounded by the radius and the inverse distance. -/
private theorem abs_log_norm_le {z : Plane} {R : ℝ} (hz : z ∈ ball 0 R) :
    |log ‖z‖| ≤ R + ‖z‖⁻¹ := by
  have hr := mem_ball_zero_iff.mp hz
  by_cases h : z = 0
  · subst z
    simpa using hr.le
  · have hn := norm_pos_iff.mpr h
    apply abs_le.mpr
    constructor
    · have hlog := Real.log_le_sub_one_of_pos (inv_pos.mpr hn)
      rw [Real.log_inv] at hlog
      linarith
    · linarith [Real.log_le_sub_one_of_pos hn, inv_nonneg.mpr (norm_nonneg z)]

/-- The logarithm of the radial distance is integrable on every ball centered at the origin
in the Euclidean plane. -/
theorem integrableOn_log_norm_ball (R : ℝ) :
    IntegrableOn (fun z : EuclideanSpace ℝ (Fin 2) ↦ log ‖z‖) (ball 0 R) := by
  have hb : IntegrableOn (fun z : Plane ↦ R + ‖z‖⁻¹) (ball 0 R) :=
    (integrableOn_const measure_ball_lt_top.ne).add (integrableOn_inv_norm R)
  apply hb.mono' (Real.measurable_log.comp continuous_norm.measurable).aestronglyMeasurable
  filter_upwards [self_mem_ae_restrict (measurableSet_ball : MeasurableSet (ball (0 : Plane) R))]
    with z hz
  exact abs_log_norm_le hz

section Convolution

variable {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
variable {f : Plane → ℝ} {a F : ℝ} {k : Plane → G}

/-- A density supported in the disc vanishes outside it. -/
private theorem density_zero (hsupp : Function.support f ⊆ closedBall 0 a)
    {y : Plane} (hy : y ∉ closedBall 0 a) : f y = 0 := by
  by_contra h
  exact hy (hsupp h)

/-- The integral defining a potential can be restricted to the support disc. -/
private theorem potential_eq_setIntegral (hsupp : Function.support f ⊆ closedBall 0 a)
    (k : Plane → G) (x : Plane) :
    potential k f x = ∫ y in closedBall 0 a, f y • k (x - y) :=
  (setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy ↦ by
    simp [density_zero hsupp hy]).symm

omit [NormedSpace ℝ G] in
/-- Integrability of the kernel on a ball gives integrability on the translated support disc. -/
private theorem integrableOn_translated {R : ℝ} {x : Plane} (hx : x ∈ ball 0 R)
    (hk : IntegrableOn k (ball 0 (R + a))) :
    IntegrableOn (fun y ↦ k (x - y)) (closedBall 0 a) :=
  ((volume.measurePreserving_sub_left x).integrableOn_comp_preimage
    (reflection_embedding x) |>.mpr hk).mono_set (support_preimage_ball hx)

/-- A bounded density times a locally integrable translated kernel is integrable on its disc. -/
theorem integrableOn_closedBall_smul_comp_sub {R : ℝ} {x : Plane} (hx : x ∈ ball 0 R)
    (hk : IntegrableOn k (ball 0 (R + a)))
    (hf : AEStronglyMeasurable f volume) (hF : ∀ y, |f y| ≤ F) :
    IntegrableOn (fun y ↦ f y • k (x - y)) (closedBall 0 a) := by
  have hi := integrableOn_translated hx hk
  apply (hi.norm.const_mul F).mono' (hf.mono_measure Measure.restrict_le_self |>.smul
    hi.aestronglyMeasurable)
  exact Eventually.of_forall fun y ↦ by
    change ‖f y • k (x - y)‖ ≤ _
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (hF y) (norm_nonneg _)

/-- The potential is controlled by the local integral of the norm of its kernel. -/
private theorem norm_potential_le {R : ℝ} {x : Plane} (hx : x ∈ ball 0 R)
    (hk : IntegrableOn k (ball 0 (R + a))) (hf : AEStronglyMeasurable f volume)
    (hF : ∀ y, |f y| ≤ F) (hsupp : Function.support f ⊆ closedBall 0 a) :
    ‖potential k f x‖ ≤ F * ∫ z in ball 0 (R + a), ‖k z‖ := by
  have hi := integrableOn_translated hx hk
  have hF₀ := (abs_nonneg (f 0)).trans (hF 0)
  rw [potential_eq_setIntegral hsupp]
  calc
    _ ≤ ∫ y in closedBall 0 a, ‖f y • k (x - y)‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ y in closedBall 0 a, F * ‖k (x - y)‖ := by
      apply integral_mono (integrableOn_closedBall_smul_comp_sub hx hk hf hF).norm
        (hi.norm.const_mul F)
      intro y
      change ‖f y • k (x - y)‖ ≤ _
      rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right (hF y) (norm_nonneg _)
    _ = F * ∫ y in closedBall 0 a, ‖k (x - y)‖ := integral_const_mul _ _
    _ ≤ F * ∫ y in (fun y ↦ x - y) ⁻¹' ball 0 (R + a), ‖k (x - y)‖ := by
      apply mul_le_mul_of_nonneg_left _ hF₀
      have hsub : closedBall (0 : Plane) a ⊆ (fun y ↦ x - y) ⁻¹' ball 0 (R + a) :=
        support_preimage_ball hx
      exact integral_mono_measure (Measure.restrict_mono hsub le_rfl)
        (Eventually.of_forall fun _ ↦ norm_nonneg _)
        (((volume.measurePreserving_sub_left x).integrableOn_comp_preimage
          (reflection_embedding x)).mpr hk.norm)
    _ = _ := congrArg (F * ·) ((volume.measurePreserving_sub_left x).setIntegral_preimage_emb
      (reflection_embedding x) (fun z ↦ ‖k z‖) (ball 0 (R + a)))

/-- Dominated convergence for the kernels gives uniform convergence on each observation ball. -/
private theorem tendstoUniformlyOn_potential [CompleteSpace G] {R : ℝ}
    {ks : ℕ → Plane → G} {k₀ : Plane → G} {b : Plane → ℝ}
    (hb : IntegrableOn b (ball 0 (R + a)))
    (hm : ∀ n, AEStronglyMeasurable (ks n) (volume.restrict (ball 0 (R + a))))
    (hm₀ : AEStronglyMeasurable k₀ (volume.restrict (ball 0 (R + a))))
    (hbound : ∀ n, ∀ᵐ z ∂volume.restrict (ball 0 (R + a)), ‖ks n z‖ ≤ b z)
    (hbound₀ : ∀ᵐ z ∂volume.restrict (ball 0 (R + a)), ‖k₀ z‖ ≤ b z)
    (hlim : ∀ᵐ z ∂volume.restrict (ball 0 (R + a)),
      Tendsto (fun n ↦ ks n z) atTop (𝓝 (k₀ z)))
    (hf : AEStronglyMeasurable f volume) (hF : ∀ y, |f y| ≤ F)
    (hsupp : Function.support f ⊆ closedBall 0 a) :
    TendstoUniformlyOn (fun n ↦ potential (ks n) f) (potential k₀ f) atTop (ball 0 R) := by
  have hk (n : ℕ) : IntegrableOn (ks n) (ball 0 (R + a)) := hb.mono' (hm n) (hbound n)
  have hk₀ : IntegrableOn k₀ (ball 0 (R + a)) := hb.mono' hm₀ hbound₀
  have hdiff : Tendsto (fun n ↦ ∫ z in ball 0 (R + a), ‖ks n z - k₀ z‖) atTop (𝓝 0) := by
    have hh := tendsto_integral_of_dominated_convergence (fun z ↦ b z + b z)
      (F := fun n z ↦ ‖ks n z - k₀ z‖) (f := fun _ ↦ (0 : ℝ))
      (fun n ↦ ((hm n).sub hm₀).norm) (hb.add hb)
      (fun n ↦ by
        filter_upwards [hbound n, hbound₀] with z h₁ h₂
        rw [norm_norm]
        exact (norm_sub_le _ _).trans (add_le_add h₁ h₂))
      (by
        filter_upwards [hlim] with z hz
        simpa only [sub_self, norm_zero] using (hz.sub (tendsto_const_nhds (x := k₀ z))).norm)
    simpa only [integral_zero] using hh
  refine Metric.tendstoUniformlyOn_iff.mpr fun ε hε ↦ ?_
  have hsmall := (hdiff.const_mul F).eventually_lt_const (show F * 0 < ε by simpa using hε)
  filter_upwards [hsmall] with n hn x hx
  have he : potential (ks n) f x - potential k₀ f x =
      potential (fun z ↦ ks n z - k₀ z) f x := by
    simp only [potential_eq_setIntegral hsupp, smul_sub]
    rw [integral_sub (integrableOn_closedBall_smul_comp_sub hx (hk n) hf hF)
      (integrableOn_closedBall_smul_comp_sub hx hk₀ hf hF)]
  rw [dist_comm, dist_eq_norm, he]
  exact (norm_potential_le hx ((hk n).sub hk₀) hf hF hsupp).trans_lt hn

end Convolution

/-- The regularized logarithm, with the regularizing parameter added to the squared norm. -/
private def logKernel (ε : ℝ) (z : Plane) : ℝ := log (‖z‖ ^ 2 + ε) / 2

/-- The vector kernel of the regularized gradient. -/
private def gradKernel (ε : ℝ) (z : Plane) : Plane := (‖z‖ ^ 2 + ε)⁻¹ • z

private theorem logKernel_zero (z : Plane) : logKernel 0 z = log ‖z‖ := by
  simp only [logKernel, add_zero, Real.log_pow, Nat.cast_ofNat]
  ring

private theorem measurable_logKernel (ε : ℝ) : Measurable (logKernel ε) :=
  (Real.measurable_log.comp ((continuous_norm.pow 2).add continuous_const).measurable).div_const _

private theorem measurable_gradKernel (ε : ℝ) : Measurable (gradKernel ε) :=
  (((continuous_norm.pow 2).add continuous_const).measurable.inv).smul measurable_id

/-- The regularized gradient is bounded in norm by the inverse radial distance. -/
private theorem norm_gradKernel_le (ε : ℝ) (hε : 0 ≤ ε) (z : Plane) :
    ‖gradKernel ε z‖ ≤ ‖z‖⁻¹ := by
  by_cases hz : z = 0
  · simp [hz, gradKernel]
  have hr := norm_pos_iff.mpr hz
  rw [gradKernel, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity), ← div_eq_inv_mul]
  apply (div_le_iff₀ (show 0 < ‖z‖ ^ 2 + ε by positivity)).mpr
  rw [mul_add, ← div_eq_inv_mul, pow_two, mul_div_cancel_left₀ _ hr.ne']
  exact le_add_of_nonneg_right (by positivity)

/-- At zero regularization the inverse-distance bound is an equality. -/
private theorem norm_gradKernel_zero (z : Plane) : ‖gradKernel 0 z‖ = ‖z‖⁻¹ := by
  by_cases hz : z = 0
  · simp [hz, gradKernel]
  have hr := norm_pos_iff.mpr hz
  simp only [gradKernel, add_zero, norm_smul, Real.norm_eq_abs]
  rw [abs_of_nonneg (by positivity), ← div_eq_inv_mul, pow_two, div_mul_cancel_left₀ hr.ne']

/-- The regularized log is bounded between the log and an upper bound on a fixed ball. -/
private theorem norm_logKernel_le {R ε : ℝ} (hε : 0 ≤ ε) (hε₁ : ε ≤ 1) {z : Plane}
    (hz : z ∈ ball 0 R) (hz₀ : z ≠ 0) :
    ‖logKernel ε z‖ ≤ |log ‖z‖| + R ^ 2 := by
  have hr := norm_pos_iff.mpr hz₀
  have hzb := mem_ball_zero_iff.mp hz
  have hl : log ‖z‖ ≤ logKernel ε z := by
    rw [← logKernel_zero z]
    simp only [logKernel, add_zero]
    exact div_le_div_of_nonneg_right
      (Real.log_le_log (by positivity) (le_add_of_nonneg_right hε)) (by norm_num)
  have hu : logKernel ε z ≤ R ^ 2 := by
    have hh := Real.log_le_sub_one_of_pos (show 0 < ‖z‖ ^ 2 + ε by positivity)
    dsimp [logKernel]
    nlinarith [mul_nonneg (sub_nonneg.mpr hzb.le) (add_nonneg hr.le (hr.trans hzb).le)]
  rw [Real.norm_eq_abs, abs_le]
  constructor <;> linarith [neg_abs_le (log ‖z‖), le_abs_self (log ‖z‖), sq_nonneg R]

/-- Positive regularizations used to approach the singular kernels. -/
private def regularizer (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)

private theorem regularizer_pos (n : ℕ) : 0 < regularizer n := by unfold regularizer; positivity

private theorem regularizer_le_one (n : ℕ) : regularizer n ≤ 1 := by
  unfold regularizer
  exact div_le_one_of_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n]) (by positivity)

private theorem logKernel_tendsto {z : Plane} (hz : z ≠ 0) :
    Tendsto (fun n ↦ logKernel (regularizer n) z) atTop (𝓝 (logKernel 0 z)) := by
  have h : ContinuousAt (fun ε ↦ logKernel ε z) 0 :=
    (Real.continuousAt_log (by simpa using (pow_ne_zero 2 (norm_ne_zero_iff.mpr hz)))).comp
      (show ContinuousAt (fun ε : ℝ ↦ ‖z‖ ^ 2 + ε) 0 by fun_prop) |>.div_const 2
  exact h.tendsto.comp tendsto_one_div_add_atTop_nhds_zero_nat

private theorem gradKernel_tendsto {z : Plane} (hz : z ≠ 0) :
    Tendsto (fun n ↦ gradKernel (regularizer n) z) atTop (𝓝 (gradKernel 0 z)) := by
  have h : ContinuousAt (fun ε ↦ gradKernel ε z) 0 := by
    unfold gradKernel
    exact ((show ContinuousAt (fun ε : ℝ ↦ ‖z‖ ^ 2 + ε) 0 by fun_prop).inv₀
      (by simpa using (pow_ne_zero 2 (norm_ne_zero_iff.mpr hz)))).smul continuousAt_const
  exact h.tendsto.comp tendsto_one_div_add_atTop_nhds_zero_nat

/-- The regularized scalar kernel is continuous for positive regularization. -/
private theorem continuous_logKernel {ε : ℝ} (hε : 0 < ε) : Continuous (logKernel ε) := by
  have hc : Continuous (fun z : Plane ↦ ‖z‖ ^ 2 + ε) := by fun_prop
  exact (hc.log (fun z ↦ (show 0 < ‖z‖ ^ 2 + ε by positivity).ne')).div_const 2

/-- The regularized vector kernel is continuous for positive regularization. -/
private theorem continuous_gradKernel {ε : ℝ} (hε : 0 < ε) : Continuous (gradKernel ε) := by
  have hc : Continuous (fun z : Plane ↦ ‖z‖ ^ 2 + ε) := by fun_prop
  exact (hc.inv₀ (fun z ↦ (show 0 < ‖z‖ ^ 2 + ε by positivity).ne')).smul continuous_id

/-- For fixed positive regularization the vector kernel is globally bounded. -/
private theorem norm_gradKernel_le_const {ε : ℝ} (hε : 0 < ε) (z : Plane) :
    ‖gradKernel ε z‖ ≤ ε⁻¹ + 1 := by
  by_cases hz : ‖z‖ ≤ 1
  · have hpos : 0 < ‖z‖ ^ 2 + ε := by positivity
    rw [gradKernel, norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr hpos.le)]
    exact (mul_le_mul (inv_anti₀ hε (le_add_of_nonneg_left (sq_nonneg _))) hz
      (norm_nonneg _) (inv_nonneg.mpr hε.le)).trans
        (by simp only [mul_one]; exact le_add_of_nonneg_right zero_le_one)
  · exact (norm_gradKernel_le ε hε.le z).trans
      ((inv_le_one_of_one_le₀ (le_of_not_ge hz)).trans (le_add_of_nonneg_left (by positivity)))

/-- The derivative of the translated regularized logarithm is given by the vector kernel. -/
private theorem hasFDerivAt_logKernel_sub {ε : ℝ} (hε : 0 < ε) (x y : Plane) :
    HasFDerivAt (fun z ↦ logKernel ε (z - y)) (toDual ℝ Plane (gradKernel ε (x - y))) x := by
  have h := (((hasFDerivAt_id x).sub_const y).norm_sq.add_const ε).log
    (show ‖x - y‖ ^ 2 + ε ≠ 0 by positivity)
  have he := h.const_mul (1 / 2 : ℝ)
  have hfun : (fun z ↦ logKernel ε (z - y)) =
      (fun z : Plane ↦ (1 / 2 : ℝ) * log (‖id z - y‖ ^ 2 + ε)) := by
    funext z
    dsimp [logKernel]
    ring
  have hmap : toDual ℝ Plane (gradKernel ε (x - y)) =
      (1 / 2 : ℝ) • (‖id x - y‖ ^ 2 + ε)⁻¹ • (2 : ℕ) •
        (innerSL ℝ (id x - y)).comp (ContinuousLinearMap.id ℝ Plane) := by
    ext v
    simp [gradKernel, toDual_apply_apply, smul_eq_mul, two_nsmul]
    ring
  rw [hfun, hmap]
  exact he

/-- Differentiation under the integral for the regularized kernels. -/
private theorem regularized_potential {f : Plane → ℝ} {a F ε : ℝ} (hε : 0 < ε)
    (hf : AEStronglyMeasurable f volume) (hF : ∀ y, |f y| ≤ F)
    (hsupp : Function.support f ⊆ closedBall 0 a) :
    Continuous (potential (gradKernel ε) f) ∧
      ∀ x, HasFDerivAt (potential (logKernel ε) f)
        (toDual ℝ Plane (potential (gradKernel ε) f x)) x := by
  let μ : Measure Plane := volume.restrict (closedBall 0 a)
  let g (x y : Plane) := f y • gradKernel ε (x - y)
  let q (x y : Plane) := f y * logKernel ε (x - y)
  let D (x y : Plane) := toDual ℝ Plane (g x y)
  have hμ : AEStronglyMeasurable f μ := hf.mono_measure Measure.restrict_le_self
  have hc (x : Plane) : Continuous (fun y : Plane ↦ x - y) := by fun_prop
  have hg (x : Plane) : AEStronglyMeasurable (g x) μ :=
    hμ.smul ((continuous_gradKernel hε).comp (hc x)).aestronglyMeasurable
  have hq (x : Plane) : AEStronglyMeasurable (q x) μ :=
    hμ.mul ((continuous_logKernel hε).comp (hc x)).aestronglyMeasurable
  have hD (x : Plane) : AEStronglyMeasurable (D x) μ :=
    (toDual ℝ Plane).continuous.comp_aestronglyMeasurable (hg x)
  have hb (x y : Plane) : ‖g x y‖ ≤ F * (ε⁻¹ + 1) := by
    change ‖f y • gradKernel ε (x - y)‖ ≤ _
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_mul (hF y) (norm_gradKernel_le_const hε _) (norm_nonneg _)
      ((abs_nonneg (f y)).trans (hF y))
  have hbint : Integrable (fun _ : Plane ↦ F * (ε⁻¹ + 1)) μ :=
    integrableOn_const measure_closedBall_lt_top.ne
  have hpot (x : Plane) : potential (logKernel ε) f x = ∫ y, q x y ∂μ :=
    potential_eq_setIntegral hsupp _ _
  have hgrad (x : Plane) : potential (gradKernel ε) f x = ∫ y, g x y ∂μ :=
    potential_eq_setIntegral hsupp _ _
  constructor
  · rw [funext hgrad]
    apply continuous_of_dominated hg (fun x ↦ Eventually.of_forall (hb x)) hbint
    exact Eventually.of_forall fun y ↦
      ((continuous_gradKernel hε).comp (continuous_id.sub continuous_const)).const_smul (f y)
  · intro x
    have hlog : IntegrableOn (logKernel ε) (ball 0 (‖x‖ + 1 + a)) :=
      ((continuous_logKernel hε).continuousOn.integrableOn_compact
        (isCompact_closedBall (0 : Plane) (‖x‖ + 1 + a))).mono_set ball_subset_closedBall
    have hx : x ∈ ball (0 : Plane) (‖x‖ + 1) := mem_ball_zero_iff.mpr (by linarith)
    have hqint : Integrable (q x) μ := by
      simpa only [q, μ, IntegrableOn, smul_eq_mul] using
        integrableOn_closedBall_smul_comp_sub hx hlog hf hF
    have hderiv (y z : Plane) : HasFDerivAt (q · y) (D z y) z := by
      simpa only [q, D, g, map_smul] using (hasFDerivAt_logKernel_sub hε z y).const_mul (f y)
    have hd := hasFDerivAt_integral_of_dominated_of_fderiv_le (s := univ) (x₀ := x)
      (F := q) (F' := D) univ_mem (Eventually.of_forall hq) hqint (hD x)
      (Eventually.of_forall fun y z _ ↦ by
        simpa only [D, LinearIsometryEquiv.norm_map] using hb z y)
      hbint (Eventually.of_forall fun y z _ ↦ hderiv y z)
    have hcomm : (∫ y, D x y ∂μ) = toDual ℝ Plane (∫ y, g x y ∂μ) :=
      (toDual ℝ Plane).toLinearIsometry.integral_comp_comm (g x)
    rw [funext hpot, hgrad, ← hcomm]
    exact hd

section Limit

variable {f : Plane → ℝ} {a F : ℝ}

/-- The regularized potentials converge on every bounded observation ball. -/
private theorem tendsto_log_potential (R : ℝ) (hf : AEStronglyMeasurable f volume)
    (hF : ∀ y, |f y| ≤ F) (hsupp : Function.support f ⊆ closedBall 0 a) :
    TendstoUniformlyOn (fun n ↦ potential (logKernel (regularizer n)) f)
      (potential (logKernel 0) f) atTop (ball 0 R) := by
  let S := ball (0 : Plane) (R + a)
  have hnz : ∀ᵐ z ∂volume.restrict S, z ≠ 0 := ae_restrict_of_ae (volume.ae_ne 0)
  have hlog : IntegrableOn (fun z : Plane ↦ |log ‖z‖|) S := by
    simpa only [S, IntegrableOn, Real.norm_eq_abs] using (integrableOn_log_norm_ball (R + a)).norm
  have hb : IntegrableOn (fun z : Plane ↦ |log ‖z‖| + (R + a) ^ 2) S := by
    change IntegrableOn ((fun z : Plane ↦ |log ‖z‖|) + fun _ ↦ (R + a) ^ 2) S
    exact hlog.add (integrableOn_const measure_ball_lt_top.ne)
  refine tendstoUniformlyOn_potential hb
    (fun n ↦ (measurable_logKernel _).aestronglyMeasurable)
    (measurable_logKernel _).aestronglyMeasurable ?_ ?_ ?_ hf hF hsupp
  · intro n
    filter_upwards [self_mem_ae_restrict (measurableSet_ball : MeasurableSet S), hnz]
      with z hz hz₀
    exact norm_logKernel_le (regularizer_pos n).le (regularizer_le_one n) hz hz₀
  · exact Eventually.of_forall fun z ↦ by
      rw [logKernel_zero, Real.norm_eq_abs]
      exact le_add_of_nonneg_right (sq_nonneg _)
  · exact hnz.mono fun _ hz ↦ logKernel_tendsto hz

/-- The regularized gradients converge on every bounded observation ball. -/
private theorem tendsto_grad_potential (R : ℝ) (hf : AEStronglyMeasurable f volume)
    (hF : ∀ y, |f y| ≤ F) (hsupp : Function.support f ⊆ closedBall 0 a) :
    TendstoUniformlyOn (fun n ↦ potential (gradKernel (regularizer n)) f)
      (potential (gradKernel 0) f) atTop (ball 0 R) :=
  tendstoUniformlyOn_potential (integrableOn_inv_norm (R + a))
    (fun n ↦ (measurable_gradKernel (regularizer n)).aestronglyMeasurable)
    (measurable_gradKernel _).aestronglyMeasurable
    (fun n ↦ Eventually.of_forall (norm_gradKernel_le _ (regularizer_pos n).le))
    (Eventually.of_forall (norm_gradKernel_le _ le_rfl))
    ((ae_restrict_of_ae (volume.ae_ne (0 : Plane))).mono fun _ hz ↦ gradKernel_tendsto hz)
    hf hF hsupp

/-- Passing to the limit gives a continuous derivative for the singular potential. -/
private theorem singular_potential (hf : AEStronglyMeasurable f volume)
    (hF : ∀ y, |f y| ≤ F) (hsupp : Function.support f ⊆ closedBall 0 a) :
    Continuous (potential (gradKernel 0) f) ∧
      ∀ x, HasFDerivAt (potential (logKernel 0) f)
        (toDual ℝ Plane (potential (gradKernel 0) f x)) x := by
  have hreg (n : ℕ) := regularized_potential (regularizer_pos n) hf hF hsupp
  constructor
  · refine continuous_iff_continuousAt.mpr fun x ↦ ?_
    have hx : x ∈ ball (0 : Plane) (‖x‖ + 1) := mem_ball_zero_iff.mpr (by linarith)
    exact ((tendsto_grad_potential (‖x‖ + 1) hf hF hsupp).continuousOn
      (Eventually.of_forall fun n ↦ (hreg n).1.continuousOn).frequently).continuousAt
      (isOpen_ball.mem_nhds hx)
  · intro x
    have hx : x ∈ ball (0 : Plane) (‖x‖ + 1) := mem_ball_zero_iff.mpr (by linarith)
    apply hasFDerivAt_of_tendstoUniformlyOn isOpen_ball
      ((toDual ℝ Plane).isometry.uniformContinuous.comp_tendstoUniformlyOn
        (tendsto_grad_potential (‖x‖ + 1) hf hF hsupp))
      (fun n y _ ↦ (hreg n).2 y) (fun y hy ↦
        (tendsto_log_potential (‖x‖ + 1) hf hF hsupp).tendsto_at hy) hx

end Limit

private theorem logPotential_eq (f : Plane → ℝ) (x : Plane) :
    logPotential f x = (2 * π)⁻¹ * potential (logKernel 0) f x := by
  simp only [logPotential, potential, logKernel_zero, smul_eq_mul, mul_comm (f _)]

private theorem logPotentialGrad_eq (f : Plane → ℝ) (x : Plane) :
    logPotentialGrad f x = (2 * π)⁻¹ • potential (gradKernel 0) f x := by
  simp only [logPotentialGrad, potential, gradKernel, add_zero, smul_smul, div_eq_mul_inv]

variable {f : EuclideanSpace ℝ (Fin 2) → ℝ} {a F : ℝ}

/-- **The gradient of the logarithmic potential** (blueprint M9): for bounded measurable `f`
supported in a closed disc, `∇N f(x) = (2π)⁻¹ ∫ (x - y)/|x - y|² f(y) dy` at every point. -/
theorem hasGradientAt_logPotential (hf : AEStronglyMeasurable f volume) (hF : ∀ y, |f y| ≤ F)
    (hsupp : Function.support f ⊆ closedBall 0 a) (x : EuclideanSpace ℝ (Fin 2)) :
    HasGradientAt (logPotential f) (logPotentialGrad f x) x := by
  rw [hasGradientAt_iff_hasFDerivAt, logPotentialGrad_eq]
  rw [funext (logPotential_eq f)]
  simpa only [map_smul] using ((singular_potential hf hF hsupp).2 x).const_mul ((2 * π)⁻¹)

/-- **Continuity of the gradient** (blueprint M9). -/
theorem continuous_logPotentialGrad (hf : AEStronglyMeasurable f volume) (hF : ∀ y, |f y| ≤ F)
    (hsupp : Function.support f ⊆ closedBall 0 a) : Continuous (logPotentialGrad f) := by
  rw [funext (logPotentialGrad_eq f)]
  exact (singular_potential hf hF hsupp).1.const_smul ((2 * π)⁻¹ : ℝ)

/-- **The logarithmic potential is `C¹`** (blueprint M9). -/
theorem contDiff_logPotential (hf : AEStronglyMeasurable f volume) (hF : ∀ y, |f y| ≤ F)
    (hsupp : Function.support f ⊆ closedBall 0 a) : ContDiff ℝ 1 (logPotential f) := by
  rw [contDiff_one_iff_hasFDerivAt]
  exact ⟨fun x ↦ toDual ℝ Plane (logPotentialGrad f x),
    (toDual ℝ Plane).continuous.comp (continuous_logPotentialGrad hf hF hsupp),
    fun x ↦ (hasGradientAt_logPotential hf hF hsupp x).hasFDerivAt⟩

/-- **Bounds for the logarithmic potential** (blueprint M9): there is `C` depending only on `a`
such that, for every measurable `f` with `|f| ≤ F` supported in `B̄_a`, `|N f| ≤ C F` and
`|∇N f| ≤ C F` on `B_{2a}`. -/
theorem exists_bound_logPotential (a : ℝ) :
    ∃ C : ℝ, ∀ (f : EuclideanSpace ℝ (Fin 2) → ℝ) (F : ℝ), AEStronglyMeasurable f volume →
      (∀ y, |f y| ≤ F) → Function.support f ⊆ closedBall 0 a →
      ∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin 2)) (2 * a),
        |logPotential f x| ≤ C * F ∧ ‖logPotentialGrad f x‖ ≤ C * F := by
  let L := ∫ z in ball (0 : Plane) (2 * a + a), |log ‖z‖|
  let G := ∫ z in ball (0 : Plane) (2 * a + a), ‖z‖⁻¹
  let c := (2 * π)⁻¹
  have hc : 0 ≤ c := by unfold c; positivity
  refine ⟨c * max L G, fun f F hf hF hsupp x hx ↦ ?_⟩
  have hF₀ := (abs_nonneg (f 0)).trans (hF 0)
  have hL : IntegrableOn (logKernel 0) (ball 0 (2 * a + a)) := by
    rw [show logKernel 0 = fun z ↦ log ‖z‖ from funext logKernel_zero]
    exact integrableOn_log_norm_ball (2 * a + a)
  have hG : IntegrableOn (gradKernel 0) (ball 0 (2 * a + a)) :=
    (integrableOn_inv_norm (2 * a + a)).mono' (measurable_gradKernel _).aestronglyMeasurable
      (Eventually.of_forall (norm_gradKernel_le _ le_rfl))
  have hl := norm_potential_le hx hL hf hF hsupp
  have hg := norm_potential_le hx hG hf hF hsupp
  simp only [Real.norm_eq_abs, logKernel_zero] at hl
  simp only [norm_gradKernel_zero] at hg
  rw [logPotential_eq, logPotentialGrad_eq, abs_mul, norm_smul]
  change |c| * _ ≤ _ ∧ ‖c‖ * _ ≤ _
  rw [Real.norm_eq_abs, abs_of_nonneg hc]
  constructor
  · calc
      _ ≤ c * (F * L) := mul_le_mul_of_nonneg_left hl hc
      _ ≤ (c * max L G) * F := by
        rw [mul_comm F L, mul_assoc]
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (le_max_left _ _) hF₀) hc
  · calc
      _ ≤ c * (F * G) := mul_le_mul_of_nonneg_left hg hc
      _ ≤ (c * max L G) * F := by
        rw [mul_comm F G, mul_assoc]
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (le_max_right _ _) hF₀) hc

end
