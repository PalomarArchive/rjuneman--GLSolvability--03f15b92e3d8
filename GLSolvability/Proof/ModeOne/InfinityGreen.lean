/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GLSolvability.Proof.ModeSystem.GreenLayers
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
# Green operators at infinity

Node T3 of `BLUEPRINT.md` (Lemma 3.6 of the paper).

Inverses of the two model operators of (3.15)–(3.16) on `(R, ∞)`, written as two nested
integrals ("layers"), each taken either from `∞` (tail) or from `R` (head):
* the Euler operator `E = ∂² + r⁻¹∂ − r⁻² = r⁻²∂ r³ ∂ r⁻¹`, inverted by
  `r ∫ t⁻³ ∫ s² h` (both layers from `∞`, or both from `R`);
* the operator `∂² − 2 = (∂ + √2)(∂ − √2)`, inverted by `e^{√2 r} ∫_r^∞ e^{−2√2 t} ∫_t^∞ e^{√2 s} h`
  (decaying) or `−e^{−√2 r} ∫_R^r e^{2√2 t} ∫_t^∞ e^{−√2 s} h` (growing / polynomial).
Each layer only needs the first-order weight integrals `∫_t^∞ s^{−a} e^{−cs} ≤ t^{−a}e^{−ct}/c`,
`∫_t^∞ s^{−a} = t^{1−a}/(a − 1)` and `∫_R^t s^{−a} e^{cs} ≤ (2/c) t^{−a} e^{ct}`. The layers and
nested layers (`green`) are those of `Proof/ModeSystem/GreenLayers.lean`, shared with H2.

## Main results

* `EulerGreen`
* `ExpGreen`
* `eulerGreen_of`
* `expGreen_tail`
* `expGreen_mixed`
* `EulerGreen.isWeightedGreen`, `ExpGreen.isWeightedGreen`
-/

@[expose] public section

open Set Filter Topology Real MeasureTheory

namespace GLSolvability.ModeOneInfinity

open GLSolvability.GreenLayers

/-! ### Weight integrals -/

/-- `∫_t^∞ s^{−a} e^{−cs} ds ≤ t^{−a} e^{−ct} / c` for `a ≥ 0`, `c > 0`. -/
theorem integral_Ioi_rpow_mul_exp_le {a c t : ℝ} (ht : 0 < t) (ha : 0 ≤ a) (hc : 0 < c) :
    IntegrableOn (fun s ↦ s ^ (-a) * exp (-(c * s))) (Ioi t) ∧
      ∫ s in Ioi t, s ^ (-a) * exp (-(c * s)) ≤ t ^ (-a) * exp (-(c * t)) / c := by
  have hE : IntegrableOn (fun s ↦ exp ((-c) * s)) (Ioi t) :=
    integrableOn_exp_mul_Ioi (by linarith) t
  have hb : ∀ s ∈ Ioi t, s ^ (-a) * exp (-(c * s)) ≤ t ^ (-a) * exp ((-c) * s) := by
    intro s hs
    rw [neg_mul]
    exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_nonpos ht (le_of_lt hs)
      (by linarith)) (exp_pos _).le
  have hcont : ContinuousOn (fun s ↦ s ^ (-a) * exp (-(c * s))) (Ioi t) :=
    (continuousOn_id.rpow_const fun s hs ↦ Or.inl (ht.trans hs).ne').mul
      (by fun_prop : Continuous fun s : ℝ ↦ exp (-(c * s))).continuousOn
  have hint : IntegrableOn (fun s ↦ s ^ (-a) * exp (-(c * s))) (Ioi t) := by
    refine Integrable.mono' (hE.const_mul (t ^ (-a))) (hcont.aestronglyMeasurable
      measurableSet_Ioi) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Real.rpow_nonneg (ht.trans hs).le _)
      (exp_pos _).le)]
    exact hb s hs
  refine ⟨hint, ?_⟩
  calc ∫ s in Ioi t, s ^ (-a) * exp (-(c * s)) ≤ ∫ s in Ioi t, t ^ (-a) * exp ((-c) * s) :=
        setIntegral_mono_on hint (hE.const_mul _) measurableSet_Ioi hb
    _ = t ^ (-a) * exp (-(c * t)) / c := by
        rw [integral_const_mul, integral_exp_mul_Ioi (by linarith)]
        rw [neg_mul]
        field_simp

/-- `∫_t^∞ s^{−a} ds = t^{1−a}/(a − 1)` for `a > 1`, in the form `≤`. -/
theorem integral_Ioi_rpow_le {a t : ℝ} (ht : 0 < t) (ha : 1 < a) :
    IntegrableOn (fun s ↦ s ^ (-a)) (Ioi t) ∧
      ∫ s in Ioi t, s ^ (-a) ≤ t ^ (-(a - 1)) / (a - 1) := by
  refine ⟨integrableOn_Ioi_rpow_of_lt (by linarith) ht, le_of_eq ?_⟩
  rw [integral_Ioi_rpow_of_lt (by linarith) ht]
  have : -a + 1 = -(a - 1) := by ring
  rw [this, neg_div, div_neg, neg_neg]

/-- `∫_R^t s^{−a} e^{cs} ds ≤ (2/c) t^{−a} e^{ct}` for `c > 0`, `a ≤ cR/2`. -/
theorem integral_Ioc_rpow_mul_exp_le {a c R t : ℝ} (hR : 0 < R) (hRt : R ≤ t) (hc : 0 < c)
    (haR : a ≤ c * R / 2) :
    IntegrableOn (fun s ↦ s ^ (-a) * exp (c * s)) (Ioc R t) ∧
      ∫ s in Ioc R t, s ^ (-a) * exp (c * s) ≤ 2 / c * (t ^ (-a) * exp (c * t)) := by
  set F : ℝ → ℝ := fun s ↦ s ^ (-a) * exp (c * s) with hF
  set F' : ℝ → ℝ := fun s ↦ s ^ (-a) * exp (c * s) * (c - a / s) with hF'
  have hpos : ∀ s ∈ Icc R t, 0 < s := fun s hs ↦ hR.trans_le hs.1
  have hcontF : ContinuousOn F (Icc R t) :=
    (continuousOn_id.rpow_const fun s hs ↦ Or.inl (hpos s hs).ne').mul
      (by fun_prop : Continuous fun s : ℝ ↦ exp (c * s)).continuousOn
  have hcontF' : ContinuousOn F' (Icc R t) :=
    hcontF.mul (continuousOn_const.sub (continuousOn_const.div continuousOn_id
      fun s hs ↦ (hpos s hs).ne'))
  have hderiv : ∀ s ∈ uIcc R t, HasDerivAt F (F' s) s := by
    intro s hs
    rw [uIcc_of_le hRt] at hs
    have hs0 := hpos s hs
    have h1 := Real.hasDerivAt_rpow_const (x := s) (p := -a) (Or.inl hs0.ne')
    have h2 := ((hasDerivAt_id s).const_mul c).exp
    refine (h1.mul h2).congr_deriv ?_
    simp only [hF', id, mul_one]
    rw [Real.rpow_sub_one hs0.ne']
    field_simp
    ring
  have hint : IntegrableOn F (Ioc R t) :=
    (hcontF.integrableOn_Icc).mono_set Ioc_subset_Icc_self
  refine ⟨hint, ?_⟩
  have hle : ∀ s ∈ Icc R t, F s ≤ 2 / c * F' s := by
    intro s hs
    have hs0 := hpos s hs
    have hFs : 0 ≤ F s := mul_nonneg (Real.rpow_nonneg hs0.le _) (exp_pos _).le
    have has : a / s ≤ c / 2 := by
      rw [div_le_iff₀ hs0]
      nlinarith [hs.1]
    simp only [hF']
    rw [show 2 / c * (s ^ (-a) * exp (c * s) * (c - a / s)) =
      F s * (2 / c * (c - a / s)) by simp only [hF]; ring]
    have : 1 ≤ 2 / c * (c - a / s) := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hc]
      linarith
    nlinarith
  rw [← intervalIntegral.integral_of_le hRt]
  calc ∫ s in R..t, F s ≤ ∫ s in R..t, 2 / c * F' s :=
        intervalIntegral.integral_mono_on hRt (hcontF.intervalIntegrable_of_Icc hRt)
          ((hcontF'.const_smul (2 / c)).intervalIntegrable_of_Icc hRt) hle
    _ = 2 / c * (F t - F R) := by
        rw [intervalIntegral.integral_const_mul,
          intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
            (hcontF'.intervalIntegrable_of_Icc hRt)]
    _ ≤ 2 / c * (t ^ (-a) * exp (c * t)) := by
        have : 0 ≤ F R := mul_nonneg (Real.rpow_nonneg hR.le _) (exp_pos _).le
        have hc2 : 0 < 2 / c := by positivity
        simp only [hF] at this ⊢
        nlinarith

/-! ### Inverses of the model operators -/

/-- `T` inverts the Euler operator `E = ∂² + r⁻¹∂ − r⁻²` on `(R, ∞)` with weights: for `h`
continuous on `(R, ∞)` with `|h| ≤ M ν`, `T h` has derivative `T' h`, `E (T h) = h`,
`|T h| ≤ M ω`, `|(T h)'| ≤ M ω'`, and `T` is additive on such `h`. -/
def EulerGreen (R : ℝ) (T T' : (ℝ → ℝ) → ℝ → ℝ) (ν ω ω' : ℝ → ℝ) : Prop :=
  ∀ h M, 0 ≤ M → ContinuousOn h (Ioi R) → (∀ s, R < s → |h s| ≤ M * ν s) →
    (∀ r, R < r → HasDerivAt (T h) (T' h r) r ∧
      HasDerivAt (T' h) (h r - T' h r / r + T h r / r ^ 2) r ∧
      |T h r| ≤ M * ω r ∧ |T' h r| ≤ M * ω' r) ∧
    ∀ g M', 0 ≤ M' → ContinuousOn g (Ioi R) → (∀ s, R < s → |g s| ≤ M' * ν s) →
      ∀ r, R < r → T (fun s ↦ h s - g s) r = T h r - T g r

/-- `T` inverts `∂² − 2` on `(R, ∞)` with weights, as in `EulerGreen`. -/
def ExpGreen (R : ℝ) (T T' : (ℝ → ℝ) → ℝ → ℝ) (ν ω ω' : ℝ → ℝ) : Prop :=
  ∀ h M, 0 ≤ M → ContinuousOn h (Ioi R) → (∀ s, R < s → |h s| ≤ M * ν s) →
    (∀ r, R < r → HasDerivAt (T h) (T' h r) r ∧
      HasDerivAt (T' h) (2 * T h r + h r) r ∧
      |T h r| ≤ M * ω r ∧ |T' h r| ≤ M * ω' r) ∧
    ∀ g M', 0 ≤ M' → ContinuousOn g (Ioi R) → (∀ s, R < s → |g s| ≤ M' * ν s) →
      ∀ r, R < r → T (fun s ↦ h s - g s) r = T h r - T g r

/-- Enlarging the output weights preserves the Euler Green operator bounds. -/
theorem EulerGreen.mono {R : ℝ} {T T' : (ℝ → ℝ) → ℝ → ℝ} {ν ω ω' ω₂ ω₂' : ℝ → ℝ}
    (hT : EulerGreen R T T' ν ω ω') (hω : ∀ r, R < r → ω r ≤ ω₂ r)
    (hω' : ∀ r, R < r → ω' r ≤ ω₂' r) : EulerGreen R T T' ν ω₂ ω₂' := by
  intro h M hM hh hhν
  obtain ⟨h1, h2⟩ := hT h M hM hh hhν
  refine ⟨fun r hr ↦ ?_, h2⟩
  obtain ⟨a, b, c, d⟩ := h1 r hr
  exact ⟨a, b, c.trans (mul_le_mul_of_nonneg_left (hω r hr) hM),
    d.trans (mul_le_mul_of_nonneg_left (hω' r hr) hM)⟩

/-- Enlarging the output weights preserves the exponential Green operator bounds. -/
theorem ExpGreen.mono {R : ℝ} {T T' : (ℝ → ℝ) → ℝ → ℝ} {ν ω ω' ω₂ ω₂' : ℝ → ℝ}
    (hT : ExpGreen R T T' ν ω ω') (hω : ∀ r, R < r → ω r ≤ ω₂ r)
    (hω' : ∀ r, R < r → ω' r ≤ ω₂' r) : ExpGreen R T T' ν ω₂ ω₂' := by
  intro h M hM hh hhν
  obtain ⟨h1, h2⟩ := hT h M hM hh hhν
  refine ⟨fun r hr ↦ ?_, h2⟩
  obtain ⟨a, b, c, d⟩ := h1 r hr
  exact ⟨a, b, c.trans (mul_le_mul_of_nonneg_left (hω r hr) hM),
    d.trans (mul_le_mul_of_nonneg_left (hω' r hr) hM)⟩

/-- Rescaling all weights of an `EulerGreen` operator by `c > 0`. -/
private theorem EulerGreen.scale {R c : ℝ} (hc : 0 < c) {T T' : (ℝ → ℝ) → ℝ → ℝ} {ν ω ω' : ℝ → ℝ}
    (hT : EulerGreen R T T' ν ω ω') :
    EulerGreen R T T' (fun s ↦ c * ν s) (fun r ↦ c * ω r) (fun r ↦ c * ω' r) := by
  intro h M hM hh hhν
  have hν : ∀ s, R < s → |h s| ≤ (M * c) * ν s := fun s hs ↦ (hhν s hs).trans_eq (by ring)
  obtain ⟨h1, h2⟩ := hT h (M * c) (by positivity) hh hν
  refine ⟨fun r hr ↦ ?_, fun g M' hM' hg hgν ↦ h2 g (M' * c) (by positivity) hg
    fun s hs ↦ (hgν s hs).trans_eq (by ring)⟩
  obtain ⟨a, b, e, d⟩ := h1 r hr
  exact ⟨a, b, e.trans_eq (by ring), d.trans_eq (by ring)⟩

/-- Rescaling all weights of an exponential Green operator by a positive constant. -/
theorem ExpGreen.scale {R c : ℝ} (hc : 0 < c) {T T' : (ℝ → ℝ) → ℝ → ℝ} {ν ω ω' : ℝ → ℝ}
    (hT : ExpGreen R T T' ν ω ω') :
    ExpGreen R T T' (fun s ↦ c * ν s) (fun r ↦ c * ω r) (fun r ↦ c * ω' r) := by
  intro h M hM hh hhν
  have hν : ∀ s, R < s → |h s| ≤ (M * c) * ν s := fun s hs ↦ (hhν s hs).trans_eq (by ring)
  obtain ⟨h1, h2⟩ := hT h (M * c) (by positivity) hh hν
  refine ⟨fun r hr ↦ ?_, fun g M' hM' hg hgν ↦ h2 g (M' * c) (by positivity) hg
    fun s hs ↦ (hgν s hs).trans_eq (by ring)⟩
  obtain ⟨a, b, e, d⟩ := h1 r hr
  exact ⟨a, b, e.trans_eq (by ring), d.trans_eq (by ring)⟩

/-- An Euler Green operator is a weighted Green operator on `(R, ∞)`, as `exists_fixed_pair` needs.
-/
theorem EulerGreen.isWeightedGreen {R : ℝ} {T T' : (ℝ → ℝ) → ℝ → ℝ} {ν ω ω' : ℝ → ℝ}
    (hT : EulerGreen R T T' ν ω ω') : IsWeightedGreen (Ioi R) T ν ω := by
  intro h M hM hh hb
  obtain ⟨h1, h2⟩ := hT h M hM hh hb
  exact ⟨fun r hr ↦ (h1 r hr).1.continuousAt.continuousWithinAt, fun r hr ↦ (h1 r hr).2.2.1, h2⟩

/-- An exponential Green operator is a weighted Green operator on `(R, ∞)`, as `exists_fixed_pair`
needs. -/
theorem ExpGreen.isWeightedGreen {R : ℝ} {T T' : (ℝ → ℝ) → ℝ → ℝ} {ν ω ω' : ℝ → ℝ}
    (hT : ExpGreen R T T' ν ω ω') : IsWeightedGreen (Ioi R) T ν ω := by
  intro h M hM hh hb
  obtain ⟨h1, h2⟩ := hT h M hM hh hb
  exact ⟨fun r hr ↦ (h1 r hr).1.continuousAt.continuousWithinAt, fun r hr ↦ (h1 r hr).2.2.1, h2⟩

/-- The Euler inverse `r ∫ t⁻³ ∫ s² h` (both layers tails if `b`, heads otherwise). -/
noncomputable def eulerOp (b : Bool) (R : ℝ) : (ℝ → ℝ) → ℝ → ℝ :=
  green b b R id (fun t ↦ (t ^ 3)⁻¹) (fun s ↦ s ^ 2)

/-- The derivative of `eulerOp`. -/
noncomputable def eulerOp' (b : Bool) (R : ℝ) : (ℝ → ℝ) → ℝ → ℝ :=
  greenDeriv b b R id (fun _ ↦ 1) (fun t ↦ (t ^ 3)⁻¹) (fun s ↦ s ^ 2)

/-- The decaying inverse `e^{√2 r} ∫_r^∞ e^{−2√2 t} ∫_t^∞ e^{√2 s} h` of `∂² − 2`. -/
noncomputable def expTail (R : ℝ) : (ℝ → ℝ) → ℝ → ℝ :=
  green true true R (fun r ↦ exp (√2 * r)) (fun t ↦ exp (-(2 * √2 * t))) (fun s ↦ exp (√2 * s))

/-- The derivative of `expTail`. -/
noncomputable def expTail' (R : ℝ) : (ℝ → ℝ) → ℝ → ℝ :=
  greenDeriv true true R (fun r ↦ exp (√2 * r)) (fun r ↦ √2 * exp (√2 * r))
    (fun t ↦ exp (-(2 * √2 * t))) (fun s ↦ exp (√2 * s))

/-- The inverse `−e^{−√2 r} ∫_R^r e^{2√2 t} ∫_t^∞ e^{−√2 s} h` of `∂² − 2`. -/
noncomputable def expMixed (R : ℝ) : (ℝ → ℝ) → ℝ → ℝ :=
  green true false R (fun r ↦ -exp (-(√2 * r))) (fun t ↦ exp (2 * √2 * t))
    (fun s ↦ exp (-(√2 * s)))

/-- The derivative of `expMixed`. -/
noncomputable def expMixed' (R : ℝ) : (ℝ → ℝ) → ℝ → ℝ :=
  greenDeriv true false R (fun r ↦ -exp (-(√2 * r))) (fun r ↦ √2 * exp (-(√2 * r)))
    (fun t ↦ exp (2 * √2 * t)) (fun s ↦ exp (-(√2 * s)))

/-- **The Euler inverse** with weight hypotheses on its two layers. -/
theorem eulerGreen_of {b : Bool} {R : ℝ} (hR : 0 < R) {ν p₁ σ₁ p₂ σ₂ : ℝ → ℝ}
    (h₁ : ∀ s, R < s → |s ^ 2| * ν s ≤ p₁ s)
    (hp₁ : ∀ t, R < t → IntegrableOn p₁ (layerSet b R t) ∧ ∫ s in layerSet b R t, p₁ s ≤ σ₁ t)
    (h₂ : ∀ s, R < s → |(s ^ 3)⁻¹| * σ₁ s ≤ p₂ s)
    (hp₂ : ∀ t, R < t → IntegrableOn p₂ (layerSet b R t) ∧ ∫ s in layerSet b R t, p₂ s ≤ σ₂ t) :
    EulerGreen R (eulerOp b R) (eulerOp' b R) ν (fun r ↦ r * σ₂ r)
      (fun r ↦ σ₂ r + σ₁ r / r ^ 2) := by
  have hB : ∀ r, R < r → HasDerivAt (fun t : ℝ ↦ (t ^ 3)⁻¹) (-3 / r ^ 4) r := by
    intro r hr
    have hr0 : r ≠ 0 := (hR.trans hr).ne'
    refine ((hasDerivAt_pow 3 r).inv (pow_ne_zero 3 hr0)).congr_deriv ?_
    field_simp
    ring
  have hC : ContinuousOn (fun s : ℝ ↦ s ^ 2) (Ioi R) := (continuous_pow 2).continuousOn
  have hA : ∀ r, R < r → HasDerivAt (id : ℝ → ℝ) ((fun _ ↦ (1 : ℝ)) r) r ∧
      HasDerivAt (fun _ : ℝ ↦ (1 : ℝ)) ((fun _ ↦ (0 : ℝ)) r) r :=
    fun r _ ↦ ⟨hasDerivAt_id r, hasDerivAt_const r 1⟩
  intro h M hM hh hhν
  refine ⟨fun r hr ↦ ?_, fun g M' hM' hg hgν r hr ↦
    green_sub hM hM' hB hC hh hhν hg hgν h₁ hp₁ h₂ hp₂ r hr⟩
  obtain ⟨d1, d2, bY, bP⟩ := green_spec hM hA hB hC hh hhν h₁ hp₁ h₂ hp₂ r hr
  have hr0 : 0 < r := hR.trans hr
  refine ⟨d1, d2.congr_deriv ?_, ?_, ?_⟩
  · have hs := layerSign_mul_self b
    simp only [eulerOp, eulerOp', green, greenDeriv, id, hs]
    field_simp
    ring
  · simp only [eulerOp, green, id]
    rw [abs_mul, abs_of_pos hr0]
    calc r * |_| ≤ r * (M * σ₂ r) := mul_le_mul_of_nonneg_left bY hr0.le
      _ = M * (r * σ₂ r) := by ring
  · simp only [eulerOp', greenDeriv, id, one_mul]
    have hrr : r * (r ^ 3)⁻¹ = (r ^ 2)⁻¹ := by field_simp
    rw [hrr]
    calc |_ + layerSign b * (r ^ 2)⁻¹ * _| ≤ |layer b R (fun t ↦ (t ^ 3)⁻¹ *
          layer b R (fun s ↦ s ^ 2 * h s) t) r| +
          |layerSign b * (r ^ 2)⁻¹ * layer b R (fun s ↦ s ^ 2 * h s) r| := abs_add_le _ _
      _ ≤ M * σ₂ r + (r ^ 2)⁻¹ * (M * σ₁ r) := by
          gcongr
          rw [abs_mul, abs_mul, abs_layerSign, one_mul, abs_of_pos (by positivity)]
          exact mul_le_mul_of_nonneg_left bP (by positivity)
      _ = M * (σ₂ r + σ₁ r / r ^ 2) := by ring

/-- The product of the growing exponential and the squared decaying one. -/
theorem exp_sqrt_two_cancel (r : ℝ) : exp (√2 * r) * exp (-(2 * √2 * r)) = exp (-(√2 * r)) := by
  rw [← exp_add]; ring_nf

/-- The product of the decaying exponential and the squared growing one. -/
theorem exp_sqrt_two_cancel' (r : ℝ) : exp (-(√2 * r)) * exp (2 * √2 * r) = exp (√2 * r) := by
  rw [← exp_add]; ring_nf

/-- **The decaying inverse of `∂² − 2`** with weight hypotheses on its two layers. -/
theorem expGreen_tail {R : ℝ} {ν p₁ σ₁ p₂ σ₂ : ℝ → ℝ}
    (h₁ : ∀ s, R < s → |exp (√2 * s)| * ν s ≤ p₁ s)
    (hp₁ : ∀ t, R < t → IntegrableOn p₁ (layerSet true R t) ∧
      ∫ s in layerSet true R t, p₁ s ≤ σ₁ t)
    (h₂ : ∀ s, R < s → |exp (-(2 * √2 * s))| * σ₁ s ≤ p₂ s)
    (hp₂ : ∀ t, R < t → IntegrableOn p₂ (layerSet true R t) ∧
      ∫ s in layerSet true R t, p₂ s ≤ σ₂ t) :
    ExpGreen R (expTail R) (expTail' R) ν (fun r ↦ exp (√2 * r) * σ₂ r)
      (fun r ↦ √2 * exp (√2 * r) * σ₂ r + exp (-(√2 * r)) * σ₁ r) := by
  have hB : ∀ r, R < r → HasDerivAt (fun t : ℝ ↦ exp (-(2 * √2 * t)))
      (-(2 * √2) * exp (-(2 * √2 * r))) r := by
    intro r _
    have hl : HasDerivAt (fun t : ℝ ↦ -(2 * √2 * t)) (-(2 * √2)) r :=
      ((hasDerivAt_id r).const_mul (-(2 * √2))).congr_of_eventuallyEq
        (Eventually.of_forall fun t ↦ by simp only [id]; ring) |>.congr_deriv (by ring)
    exact hl.exp.congr_deriv (by ring)
  have hC : ContinuousOn (fun s : ℝ ↦ exp (√2 * s)) (Ioi R) := by fun_prop
  have hA : ∀ r, R < r → HasDerivAt (fun r : ℝ ↦ exp (√2 * r)) ((fun r ↦ √2 * exp (√2 * r)) r) r ∧
      HasDerivAt (fun r ↦ √2 * exp (√2 * r)) ((fun r ↦ 2 * exp (√2 * r)) r) r := by
    intro r _
    have h1 : HasDerivAt (fun r : ℝ ↦ exp (√2 * r)) (√2 * exp (√2 * r)) r := by
      refine (((hasDerivAt_id r).const_mul √2).exp).congr_deriv ?_
      simp only [id]; ring
    refine ⟨h1, (h1.const_mul √2).congr_deriv ?_⟩
    rw [← mul_assoc, Real.mul_self_sqrt (by norm_num)]
  intro h M hM hh hhν
  refine ⟨fun r hr ↦ ?_, fun g M' hM' hg hgν r hr ↦
    green_sub hM hM' hB hC hh hhν hg hgν h₁ hp₁ h₂ hp₂ r hr⟩
  obtain ⟨d1, d2, bY, bP⟩ := green_spec hM hA hB hC hh hhν h₁ hp₁ h₂ hp₂ r hr
  have e1 : exp (√2 * r) * exp (-(2 * √2 * r)) * exp (√2 * r) = 1 := by
    rw [← exp_add, ← exp_add]; ring_nf; exact exp_zero
  refine ⟨d1, d2.congr_deriv ?_, ?_, ?_⟩
  · simp only [expTail, green, layerSign, Bool.cond_true]
    linear_combination (h r) * e1
  · simp only [expTail, green]
    rw [abs_mul, abs_of_pos (exp_pos _)]
    calc exp (√2 * r) * |_| ≤ exp (√2 * r) * (M * σ₂ r) :=
          mul_le_mul_of_nonneg_left bY (exp_pos _).le
      _ = M * (exp (√2 * r) * σ₂ r) := by ring
  · simp only [expTail', greenDeriv, layerSign, Bool.cond_true, exp_sqrt_two_cancel]
    calc |_ + -1 * exp (-(√2 * r)) * _| ≤ |√2 * exp (√2 * r) * layer true R (fun t ↦
          exp (-(2 * √2 * t)) * layer true R (fun s ↦ exp (√2 * s) * h s) t) r| +
          |-1 * exp (-(√2 * r)) * layer true R (fun s ↦ exp (√2 * s) * h s) r| := abs_add_le _ _
      _ ≤ √2 * exp (√2 * r) * (M * σ₂ r) + exp (-(√2 * r)) * (M * σ₁ r) := by
          gcongr ?_ + ?_
          · rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < √2 * exp (√2 * r))]
            gcongr
          · rw [abs_mul, abs_mul, abs_neg, abs_one, one_mul, abs_of_pos (exp_pos _)]
            gcongr
      _ = M * (√2 * exp (√2 * r) * σ₂ r + exp (-(√2 * r)) * σ₁ r) := by ring

/-- **The mixed inverse of `∂² − 2`** with weight hypotheses on its two layers. -/
theorem expGreen_mixed {R : ℝ} {ν p₁ σ₁ p₂ σ₂ : ℝ → ℝ}
    (h₁ : ∀ s, R < s → |exp (-(√2 * s))| * ν s ≤ p₁ s)
    (hp₁ : ∀ t, R < t → IntegrableOn p₁ (layerSet true R t) ∧
      ∫ s in layerSet true R t, p₁ s ≤ σ₁ t)
    (h₂ : ∀ s, R < s → |exp (2 * √2 * s)| * σ₁ s ≤ p₂ s)
    (hp₂ : ∀ t, R < t → IntegrableOn p₂ (layerSet false R t) ∧
      ∫ s in layerSet false R t, p₂ s ≤ σ₂ t) :
    ExpGreen R (expMixed R) (expMixed' R) ν (fun r ↦ exp (-(√2 * r)) * σ₂ r)
      (fun r ↦ √2 * exp (-(√2 * r)) * σ₂ r + exp (√2 * r) * σ₁ r) := by
  have hB : ∀ r, R < r → HasDerivAt (fun t : ℝ ↦ exp (2 * √2 * t))
      (2 * √2 * exp (2 * √2 * r)) r := by
    intro r _
    refine (((hasDerivAt_id r).const_mul (2 * √2)).exp).congr_deriv ?_
    simp only [id]; ring
  have hC : ContinuousOn (fun s : ℝ ↦ exp (-(√2 * s))) (Ioi R) := by fun_prop
  have hA : ∀ r, R < r →
      HasDerivAt (fun r : ℝ ↦ -exp (-(√2 * r))) ((fun r ↦ √2 * exp (-(√2 * r))) r) r ∧
      HasDerivAt (fun r ↦ √2 * exp (-(√2 * r))) ((fun r ↦ -(2 * exp (-(√2 * r)))) r) r := by
    intro r _
    have h1 : HasDerivAt (fun r : ℝ ↦ exp (-(√2 * r))) (-(√2 * exp (-(√2 * r)))) r := by
      have hl : HasDerivAt (fun t : ℝ ↦ -(√2 * t)) (-√2) r :=
        ((hasDerivAt_id r).const_mul (-√2)).congr_of_eventuallyEq
          (Eventually.of_forall fun t ↦ by simp only [id]; ring) |>.congr_deriv (by ring)
      exact hl.exp.congr_deriv (by ring)
    refine ⟨h1.neg.congr_deriv (by ring), (h1.const_mul √2).congr_deriv ?_⟩
    rw [mul_neg, ← mul_assoc, Real.mul_self_sqrt (by norm_num)]
  intro h M hM hh hhν
  refine ⟨fun r hr ↦ ?_, fun g M' hM' hg hgν r hr ↦
    green_sub hM hM' hB hC hh hhν hg hgν h₁ hp₁ h₂ hp₂ r hr⟩
  obtain ⟨d1, d2, bY, bP⟩ := green_spec hM hA hB hC hh hhν h₁ hp₁ h₂ hp₂ r hr
  have e1 : exp (-(√2 * r)) * exp (2 * √2 * r) * exp (-(√2 * r)) = 1 := by
    rw [← exp_add, ← exp_add]; ring_nf; exact exp_zero
  refine ⟨d1, d2.congr_deriv ?_, ?_, ?_⟩
  · simp only [expMixed, green, layerSign, Bool.cond_true, Bool.cond_false]
    linear_combination (h r) * e1
  · simp only [expMixed, green]
    rw [abs_mul, abs_neg, abs_of_pos (exp_pos _)]
    calc exp (-(√2 * r)) * |_| ≤ exp (-(√2 * r)) * (M * σ₂ r) :=
          mul_le_mul_of_nonneg_left bY (exp_pos _).le
      _ = M * (exp (-(√2 * r)) * σ₂ r) := by ring
  · simp only [expMixed', greenDeriv, layerSign, Bool.cond_false, neg_mul, exp_sqrt_two_cancel',
      one_mul]
    refine (abs_add_le _ _).trans ?_
    rw [show M * (√2 * exp (-(√2 * r)) * σ₂ r + exp (√2 * r) * σ₁ r) =
      √2 * exp (-(√2 * r)) * (M * σ₂ r) + exp (√2 * r) * (M * σ₁ r) by ring]
    gcongr ?_ + ?_
    · rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < √2 * exp (-(√2 * r)))]
      gcongr
    · rw [abs_neg, abs_mul, abs_of_pos (exp_pos _)]
      gcongr

end GLSolvability.ModeOneInfinity
