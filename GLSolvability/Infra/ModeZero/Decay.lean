/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
import GLSolvability.Infra.ModeZero.Origin
import GLSolvability.Infra.Profile.Infinity

/-!
# The decaying solution of mode zero at infinity

Node Z3 of `BLUEPRINT.md` (Section 2 of the paper). The equation (2.6),
`z'' + (1/r + 2w'/w) z' − 2w² z = 0`, is a perturbation at infinity of the modified Bessel equation
`z'' + z'/r − 2z = 0` (`w² = 1 − r⁻² + O(r⁻⁴)`, `w'/w = O(r⁻³)`, V9/V12). It has a solution
`z₂,₀ ≍ r^{−1/2} e^{−√2 r}` as `r → ∞`, positive there, with
`z₂,₀' = −√2 z₂,₀ + O(r^{−3/2}e^{−√2 r})`.

## Main results

* `GLSolvability.IsVortexProfile.exists_modeZero_decaying`
-/

open Set Filter Topology Real MeasureTheory

namespace GLSolvability

variable {w : ℝ → ℝ}

/-! ### Elementary integrals on `(r, ∞)` -/

private theorem rpow_neg_two {s : ℝ} (hs : 0 < s) : s ^ (-2 : ℝ) = 1 / s ^ 2 := by
  rw [Real.rpow_neg hs.le, one_div]
  norm_cast

private theorem integral_Ioi_rpow_neg_two {r : ℝ} (hr : 0 < r) :
    ∫ s in Ioi r, s ^ (-2 : ℝ) = 1 / r := by
  rw [integral_Ioi_rpow_of_lt (by norm_num) hr]
  norm_num [Real.rpow_neg_one]

/-- `|∫_r^∞ g| ≤ M / r` when `|g s| ≤ M / s²`. -/
private theorem abs_integral_Ioi_le {g : ℝ → ℝ} {r M : ℝ} (hr : 0 < r)
    (hg : ∀ s, r < s → |g s| ≤ M / s ^ 2) : |∫ s in Ioi r, g s| ≤ M / r := by
  have hi : IntegrableOn (fun s ↦ M * s ^ (-2 : ℝ)) (Ioi r) :=
    (integrableOn_Ioi_rpow_of_lt (by norm_num) hr).const_mul M
  calc |∫ s in Ioi r, g s| ≤ ∫ s in Ioi r, M * s ^ (-2 : ℝ) := by
        rw [← Real.norm_eq_abs]
        refine norm_integral_le_of_norm_le hi ?_
        refine (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun s hs ↦ ?_)
        rw [Real.norm_eq_abs, rpow_neg_two (hr.trans hs), mul_one_div]
        exact hg s hs
    _ = M / r := by rw [integral_const_mul, integral_Ioi_rpow_neg_two hr, mul_one_div]

private theorem integrableOn_Ioi_of_le {g : ℝ → ℝ} {a M : ℝ} (ha : 0 < a)
    (hc : ContinuousOn g (Ioi a)) (hg : ∀ s, a < s → |g s| ≤ M / s ^ 2) :
    IntegrableOn g (Ioi a) := by
  refine Integrable.mono' ((integrableOn_Ioi_rpow_of_lt (a := -2) (by norm_num) ha).const_mul M)
    (hc.aestronglyMeasurable measurableSet_Ioi) ?_
  refine (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun s hs ↦ ?_)
  rw [Real.norm_eq_abs, rpow_neg_two (ha.trans hs), mul_one_div]
  exact hg s hs

private theorem integral_Ioi_eq_sub {f : ℝ → ℝ} {a ρ : ℝ} (hf : IntegrableOn f (Ioi a))
    (h : a ≤ ρ) : ∫ s in Ioi ρ, f s = (∫ s in Ioi a, f s) - ∫ s in a..ρ, f s := by
  rw [intervalIntegral.integral_of_le h, ← Ioc_union_Ioi_eq_Ioi h,
    setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi
      (hf.mono_set Ioc_subset_Ioi_self) (hf.mono_set (Ioi_subset_Ioi h))]
  ring

/-- The tail integral `ρ ↦ ∫_ρ^∞ f` has derivative `−f(r)` at a point of continuity. -/
private theorem hasDerivAt_integral_Ioi {f : ℝ → ℝ} {a r : ℝ} (hf : IntegrableOn f (Ioi a))
    (hc : ContinuousOn f (Ioi a)) (har : a < r) :
    HasDerivAt (fun ρ ↦ ∫ s in Ioi ρ, f s) (-f r) r := by
  have hii : IntervalIntegrable f volume a r :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le har.le).2 (hf.mono_set Ioc_subset_Ioi_self)
  have hd := (intervalIntegral.integral_hasDerivAt_right hii
    (hc.stronglyMeasurableAtFilter isOpen_Ioi r har)
    (hc.continuousAt (Ioi_mem_nhds har))).const_sub (∫ s in Ioi a, f s)
  refine hd.congr_of_eventuallyEq ?_
  filter_upwards [Ioi_mem_nhds har] with ρ hρ
  exact integral_Ioi_eq_sub hf (le_of_lt hρ)

/-! ### The Volterra equation at infinity -/

/-- **Core.** If `|q| ≤ K/s²` on `(R, ∞)` with `2K ≤ R`, then `v'' = 2√2 v' + q v` has a solution
on `(R, ∞)` with `|v − 1| ≤ 2K/r` and `|v'| ≤ 2K/r`. -/
private theorem exists_decay_core {q : ℝ → ℝ} {R K : ℝ} (hR : 0 < R) (hRK : 2 * K ≤ R)
    (hq : ContinuousOn q (Ioi R)) (hqb : ∀ s, R < s → |q s| ≤ K / s ^ 2) :
    ∃ v v' : ℝ → ℝ, ∀ r, R < r → HasDerivAt v (v' r) r ∧
      HasDerivAt v' (2 * √2 * v' r + q r * v r) r ∧
      |v r - 1| ≤ 2 * K / r ∧ |v' r| ≤ 2 * K / r := by
  set I : Set ℝ := Ioi R with hI
  set c : ℝ := 2 * √2 with hc_def
  have hc1 : 1 ≤ c := by
    have : (1 : ℝ) ≤ √2 := by rw [show (1 : ℝ) = √1 by simp]; exact Real.sqrt_le_sqrt (by norm_num)
    linarith
  have hc0 : 0 < c := by linarith
  set κ₀ : ℝ → ℝ → ℝ := fun r s ↦ (1 - exp (-(c * max (s - r) 0))) / c with hκ₀
  set κ : ℝ → ℝ → ℝ := fun r s ↦ κ₀ r s * q s with hκ
  set Kr : ℝ → ℝ → ℝ →L[ℝ] ℝ := fun r s ↦ κ r s • ContinuousLinearMap.id ℝ ℝ with hKr
  have hKapply : ∀ r s x, Kr r s x = κ r s * x := fun r s x ↦ by simp [hKr]
  have hKnorm : ∀ r s, ‖Kr r s‖ = |κ r s| := fun r s ↦ by
    simp [hKr, norm_smul, ContinuousLinearMap.norm_id]
  have hκ₀cont : Continuous fun p : ℝ × ℝ ↦ κ₀ p.1 p.2 := by
    simp only [hκ₀]; fun_prop
  have hκq : ∀ r s, |κ r s| ≤ |q s| := by
    intro r s
    have hm : 0 ≤ c * max (s - r) 0 := mul_nonneg hc0.le (le_max_right _ _)
    have he1 : exp (-(c * max (s - r) 0)) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
    have he0 := exp_pos (-(c * max (s - r) 0))
    have h1 : |κ₀ r s| ≤ 1 := by
      simp only [hκ₀]
      rw [abs_div, abs_of_pos hc0, div_le_one hc0, abs_le]
      constructor <;> linarith
    simp only [hκ, abs_mul]
    exact mul_le_of_le_one_left (abs_nonneg _) h1
  have hκ0 : ∀ r s, s ≤ r → κ r s = 0 := by
    intro r s hs
    simp [hκ, hκ₀, max_eq_right (sub_nonpos.2 hs)]
  have hqabs : IntegrableOn (fun s ↦ |q s|) I :=
    integrableOn_Ioi_of_le hR hq.abs fun s hs ↦ by rw [abs_abs]; exact hqb s hs
  -- the hypotheses of M2 with weight `ω = 1` and `g = 1`
  have hKmeas : AEStronglyMeasurable (Function.uncurry Kr)
      ((volume.restrict I).prod (volume.restrict I)) := by
    rw [Measure.prod_restrict]
    refine ContinuousOn.aestronglyMeasurable ?_ (measurableSet_Ioi.prod measurableSet_Ioi)
    have h : ContinuousOn (fun p : ℝ × ℝ ↦ κ p.1 p.2) (I ×ˢ I) :=
      hκ₀cont.continuousOn.mul (hq.comp continuousOn_snd fun p hp ↦ hp.2)
    exact h.smul continuousOn_const
  have hKr_cont : ∀ r, ContinuousOn (Kr r) I := fun r ↦
    (((hκ₀cont.comp (continuous_const.prodMk continuous_id)).continuousOn).mul hq).smul
      continuousOn_const
  have hKrmeas : ∀ r ∈ I, AEStronglyMeasurable (Kr r) (volume.restrict I) :=
    fun r _ ↦ (hKr_cont r).aestronglyMeasurable measurableSet_Ioi
  have hKi : ∀ r ∈ I, IntegrableOn (fun s ↦ ‖Kr r s‖ * (fun _ ↦ (1 : ℝ)) s) I := by
    intro r _
    simp only [mul_one, hKnorm]
    refine integrableOn_Ioi_of_le (M := K) hR (ContinuousOn.abs ?_) fun s hs ↦ ?_
    · exact ((hκ₀cont.comp (continuous_const.prodMk continuous_id)).continuousOn).mul hq
    · rw [abs_abs]; exact (hκq r s).trans (hqb s hs)
  -- `∫_I |κ(r, ·)| = ∫_r^∞ |κ(r, ·)|`
  have hIr : ∀ r ∈ I, ∀ F : ℝ → ℝ, (∀ s, κ r s = 0 → F s = 0) →
      ∫ s in I, F s = ∫ s in Ioi r, F s := by
    intro r hr F hF
    exact setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi
      (Ioi_subset_Ioi (le_of_lt hr)) fun s hs ↦ hF s (hκ0 r s (not_lt.1 hs.2))
  have hKω : ∀ r ∈ I, ∫ s in I, ‖Kr r s‖ * (fun _ ↦ (1 : ℝ)) s ≤ (fun _ ↦ (1 : ℝ)) r / 2 := by
    intro r hr
    have hr0 : 0 < r := hR.trans hr
    simp only [mul_one, hKnorm]
    rw [hIr r hr _ fun s h ↦ by rw [h, abs_zero]]
    calc ∫ s in Ioi r, |κ r s| ≤ |∫ s in Ioi r, abs (κ r s)| := le_abs_self _
      _ ≤ K / r := abs_integral_Ioi_le hr0 fun s hs ↦ by
          rw [abs_abs]; exact (hκq r s).trans (hqb s (lt_trans hr hs))
      _ ≤ 1 / 2 := by
          rw [div_le_iff₀ hr0]
          have : R < r := hr
          linarith
  obtain ⟨u, humeas, hub, hueq, -⟩ := exists_eq_add_integral (E := ℝ) (I := I)
    measurableSet_Ioi (ω := fun _ ↦ (1 : ℝ)) (fun _ _ ↦ one_pos) (g := fun _ ↦ (1 : ℝ)) (K := Kr)
    (G := 1) aestronglyMeasurable_const (fun r _ ↦ by simp) hKmeas hKrmeas hKi hKω
  have hub' : ∀ r ∈ I, |u r| ≤ 2 := fun r hr ↦ by
    have := hub r hr
    simp only [Real.norm_eq_abs, mul_one] at this
    exact this
  -- continuity of `u` on `I` (M2)
  have hucont : ContinuousOn u I := by
    refine continuousOn_of_eq_add_integral (ω := fun _ ↦ (1 : ℝ)) (D := 2) measurableSet_Ioi
      (by norm_num) humeas (fun r hr ↦ by simpa using hub' r hr) (fun r hr ↦ (hueq r hr).2)
      continuousOn_const hKrmeas ?_ ?_
    · intro r₀ _
      refine Eventually.of_forall fun s ↦ ?_
      have : Continuous fun r ↦ Kr r s :=
        ((hκ₀cont.comp (continuous_id.prodMk continuous_const)).mul continuous_const).smul
          continuous_const
      exact this.continuousWithinAt
    · intro r₀ _
      refine ⟨fun s ↦ |q s|, hqabs, Eventually.of_forall fun r ↦ Eventually.of_forall fun s ↦ ?_⟩
      simp only [mul_one, hKnorm]
      exact hκq r s
  -- the forcing `f = q u` and the two tail integrals
  set f : ℝ → ℝ := fun s ↦ q s * u s with hf_def
  have hfc : ContinuousOn f I := hq.mul hucont
  have hfb : ∀ s, R < s → |f s| ≤ 2 * K / s ^ 2 := by
    intro s hs
    have h1 := hqb s hs
    have h2 := hub' s hs
    have hK : 0 ≤ K / s ^ 2 := (abs_nonneg _).trans h1
    rw [abs_mul, mul_div_assoc, mul_comm 2]
    exact mul_le_mul h1 h2 (abs_nonneg _) hK
  have hfi : IntegrableOn f I := integrableOn_Ioi_of_le hR hfc hfb
  set e : ℝ → ℝ := fun s ↦ exp (-(c * s)) * f s with he_def
  have hec : ContinuousOn e I :=
    (by fun_prop : Continuous fun s ↦ exp (-(c * s))).continuousOn.mul hfc
  have heb : ∀ s, R < s → |e s| ≤ 2 * K / s ^ 2 := by
    intro s hs
    have hs0 : 0 < s := hR.trans hs
    have : exp (-(c * s)) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith)
    simp only [he_def, abs_mul, abs_exp]
    exact (mul_le_of_le_one_left (abs_nonneg _) this).trans (hfb s hs)
  have hei : IntegrableOn e I := integrableOn_Ioi_of_le hR hec heb
  set T₁ : ℝ → ℝ := fun ρ ↦ ∫ s in Ioi ρ, f s with hT₁
  set T₂ : ℝ → ℝ := fun ρ ↦ ∫ s in Ioi ρ, e s with hT₂
  -- the integral equation in tail form
  have hu1 : ∀ r ∈ I, u r - 1 = ∫ s in Ioi r, κ r s * u s := by
    intro r hr
    have h := (hueq r hr).2
    simp only [hKapply] at h
    rw [hIr r hr _ fun s hs ↦ by rw [hs, zero_mul]] at h
    linarith
  have hform : ∀ r ∈ I, u r = 1 + T₁ r / c - exp (c * r) / c * T₂ r := by
    intro r hr
    have hsub : Ioi r ⊆ I := Ioi_subset_Ioi (le_of_lt hr)
    have hpt : EqOn (fun s ↦ κ r s * u s)
        (fun s ↦ f s / c - exp (c * r) / c * e s) (Ioi r) := by
      intro s hs
      have hs' : r < s := hs
      have hexp : exp (-(c * (s - r))) = exp (c * r) * exp (-(c * s)) := by
        rw [← exp_add]; ring_nf
      simp only [hκ, hκ₀, hf_def, he_def, max_eq_left (sub_nonneg.2 hs'.le), hexp]
      field_simp
    have h := hu1 r hr
    rw [setIntegral_congr_fun measurableSet_Ioi hpt,
      integral_sub ((hfi.mono_set hsub).div_const c) ((hei.mono_set hsub).const_mul _),
      integral_div, integral_const_mul] at h
    simp only [hT₁, hT₂]
    linarith
  refine ⟨u, fun ρ ↦ -(exp (c * ρ) * T₂ ρ), fun r hr ↦ ?_⟩
  have hr0 : 0 < r := hR.trans hr
  have hrI : r ∈ I := hr
  have hd₁ : HasDerivAt T₁ (-f r) r := hasDerivAt_integral_Ioi hfi hfc hr
  have hd₂ : HasDerivAt T₂ (-e r) r := hasDerivAt_integral_Ioi hei hec hr
  have hdexp : HasDerivAt (fun ρ ↦ exp (c * ρ)) (exp (c * r) * c) r := by
    simpa using ((hasDerivAt_id r).const_mul c).exp
  have hEE : exp (c * r) * exp (-(c * r)) = 1 := by rw [← exp_add]; simp
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- `u' = −e^{c r} T₂`
    have hF := ((hd₁.div_const c).const_add 1).sub ((hdexp.div_const c).mul hd₂)
    have hev : u =ᶠ[𝓝 r] fun ρ ↦ 1 + T₁ ρ / c - exp (c * ρ) / c * T₂ ρ := by
      filter_upwards [Ioi_mem_nhds hr] with ρ hρ using hform ρ hρ
    refine (hF.congr_of_eventuallyEq hev).congr_deriv ?_
    simp only [he_def]
    field_simp
    linear_combination (q r * u r) * hEE
  · -- `u'' = c u' + q u`
    refine ((hdexp.mul hd₂).neg).congr_deriv ?_
    simp only [he_def, hf_def]
    linear_combination (q r * u r) * hEE
  · -- `|u − 1| ≤ 2K/r`
    rw [hu1 r hrI]
    refine abs_integral_Ioi_le hr0 fun s hs ↦ ?_
    have hs' : R < s := lt_trans hr hs
    rw [abs_mul]
    calc |κ r s| * |u s| ≤ (K / s ^ 2) * 2 :=
          mul_le_mul ((hκq r s).trans (hqb s hs')) (hub' s hs') (abs_nonneg _)
            ((abs_nonneg _).trans (hqb s hs'))
      _ = 2 * K / s ^ 2 := by ring
  · -- `|u'| ≤ 2K/r`
    have h : exp (c * r) * T₂ r = ∫ s in Ioi r, exp (c * r) * e s := by
      simp only [hT₂]; rw [integral_const_mul]
    rw [abs_neg, h]
    refine abs_integral_Ioi_le hr0 fun s hs ↦ ?_
    have hs' : R < s := lt_trans hr hs
    have hle : exp (c * r) * exp (-(c * s)) ≤ 1 := by
      rw [← exp_add]; exact Real.exp_le_one_iff.2 (by nlinarith [show r < s from hs])
    calc |exp (c * r) * e s| = exp (c * r) * exp (-(c * s)) * |f s| := by
          simp only [he_def, abs_mul, abs_exp]; ring
      _ ≤ 1 * |f s| := mul_le_mul_of_nonneg_right hle (abs_nonneg _)
      _ ≤ 2 * K / s ^ 2 := by rw [one_mul]; exact hfb s hs'

/-! ### The Liouville substitution `z = y / m`, `m = w √r` -/

private theorem hasDerivAt_m (hw : IsVortexProfile w) {r : ℝ} (hr : 0 < r) :
    HasDerivAt (fun s ↦ w s * √s) (deriv w r * √r + w r / (2 * √r)) r := by
  refine ((hw.hasDerivAt hr).mul (Real.hasDerivAt_sqrt hr.ne')).congr_deriv ?_
  ring

/-- `m'' = (3/(4r²) − (1 − w²)) m` for `m = w √r`. -/
private theorem hasDerivAt_m' (hw : IsVortexProfile w) {r : ℝ} (hr : 0 < r) :
    HasDerivAt (fun s ↦ deriv w s * √s + w s / (2 * √s))
      ((3 / (4 * r ^ 2) - (1 - w r ^ 2)) * (w r * √r)) r := by
  have ht : 0 < √r := Real.sqrt_pos.2 hr
  have h := ((hw.hasDerivAt_deriv hr).mul (Real.hasDerivAt_sqrt hr.ne')).add
    ((hw.hasDerivAt hr).div ((Real.hasDerivAt_sqrt hr.ne').const_mul 2) (by positivity))
  refine h.congr_deriv ?_
  rw [hw.deriv_deriv_eq hr]
  have hsq : √r ^ 2 = r := Real.sq_sqrt hr.le
  generalize √r = t at ht hsq ⊢
  subst hsq
  field_simp
  ring

private theorem rpow_neg_half {r : ℝ} (hr : 0 < r) : r ^ (-(1 / 2 : ℝ)) = (√r)⁻¹ := by
  rw [Real.rpow_neg hr.le, ← Real.sqrt_eq_rpow]

private theorem rpow_neg_three_half {r : ℝ} (hr : 0 < r) :
    r ^ (-(3 / 2 : ℝ)) = (√r ^ 2 * √r)⁻¹ := by
  rw [Real.rpow_neg hr.le, show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add hr,
    Real.rpow_one, ← Real.sqrt_eq_rpow, Real.sq_sqrt hr.le]

/-- The algebra of the final bounds, with `t = √r`. -/
private theorem alg_bounds {t W W' V V' K cw E : ℝ} (ht : 0 < t) (hE : 0 < E) (hcw : 0 < cw)
    (hcwW : cw ≤ W) (hW1 : W ≤ 1) (hW'0 : 0 ≤ W') (hW't : t ^ 2 * W' ≤ W)
    (hV : |V - 1| ≤ 1 / 2) (hV' : |V'| ≤ 2 * K / t ^ 2) (hK : 0 ≤ K) :
    1 / 2 * (t⁻¹ * E) ≤ E * V / (W * t) ∧ E * V / (W * t) ≤ (2 * K + 3) / cw * (t⁻¹ * E) ∧
    |(E * (V' - √2 * V) * (W * t) - E * V * (W' * t + W / (2 * t))) / (W * t) ^ 2 +
        √2 * (E * V / (W * t))| ≤ (2 * K + 3) / cw * ((t ^ 2 * t)⁻¹ * E) := by
  have hW : 0 < W := hcw.trans_le hcwW
  have hV1 : 1 / 2 ≤ V := by linarith [(abs_le.1 hV).1]
  have hV2 : V ≤ 3 / 2 := by linarith [(abs_le.1 hV).2]
  have ht2 : 0 < t ^ 2 := by positivity
  refine ⟨?_, ?_, ?_⟩
  · rw [le_div_iff₀ (by positivity)]
    have : 1 / 2 * (t⁻¹ * E) * (W * t) = E * W / 2 := by field_simp
    rw [this]
    nlinarith
  · rw [div_le_iff₀ (by positivity)]
    have : (2 * K + 3) / cw * (t⁻¹ * E) * (W * t) = (2 * K + 3) * E * (W / cw) := by
      field_simp
    rw [this]
    have hWc : 1 ≤ W / cw := (one_le_div hcw).2 hcwW
    have h1 : E * V ≤ E * (3 / 2) := mul_le_mul_of_nonneg_left hV2 hE.le
    have h2 : E * (3 / 2) ≤ (2 * K + 3) * E * 1 := by nlinarith
    calc E * V ≤ (2 * K + 3) * E * 1 := h1.trans h2
      _ ≤ (2 * K + 3) * E * (W / cw) := mul_le_mul_of_nonneg_left hWc (by positivity)
  · set X := 2 * V' * W * t ^ 2 - 2 * V * W' * t ^ 2 - V * W with hX
    have heq : (E * (V' - √2 * V) * (W * t) - E * V * (W' * t + W / (2 * t))) / (W * t) ^ 2 +
        √2 * (E * V / (W * t)) = E * X / (2 * t ^ 3 * W ^ 2) := by
      rw [hX]; field_simp; ring
    have hXb : |X| ≤ (4 * K + 9 / 2) * W := by
      have hV'b : |V'| * t ^ 2 ≤ 2 * K := by rwa [le_div_iff₀ ht2] at hV'
      have h1 : |2 * V' * W * t ^ 2| ≤ 4 * K * W := by
        rw [show 2 * V' * W * t ^ 2 = 2 * W * (V' * t ^ 2) by ring, abs_mul (2 * W),
          abs_mul V',
          abs_of_pos (by positivity : (0 : ℝ) < 2 * W), abs_of_pos ht2]
        nlinarith
      have h2 : |2 * V * W' * t ^ 2| ≤ 3 * W := by
        rw [show 2 * V * W' * t ^ 2 = 2 * V * (t ^ 2 * W') by ring, abs_mul,
          abs_of_nonneg (by positivity : (0 : ℝ) ≤ t ^ 2 * W'),
          abs_of_pos (by linarith : (0 : ℝ) < 2 * V)]
        nlinarith
      have h3 : |V * W| ≤ 3 / 2 * W := by
        rw [abs_of_pos (by positivity : (0 : ℝ) < V * W)]
        nlinarith
      calc |X| ≤ |2 * V' * W * t ^ 2 - 2 * V * W' * t ^ 2| + |V * W| := abs_sub _ _
        _ ≤ |2 * V' * W * t ^ 2| + |2 * V * W' * t ^ 2| + |V * W| := by
            gcongr; exact abs_sub _ _
        _ ≤ 4 * K * W + 3 * W + 3 / 2 * W := by linarith
        _ = (4 * K + 9 / 2) * W := by ring
    rw [heq, abs_div, abs_mul, abs_of_pos hE,
      abs_of_pos (by positivity : (0 : ℝ) < 2 * t ^ 3 * W ^ 2), div_le_iff₀ (by positivity)]
    have : (2 * K + 3) / cw * ((t ^ 2 * t)⁻¹ * E) * (2 * t ^ 3 * W ^ 2) =
        2 * (2 * K + 3) * E * W * (W / cw) := by field_simp
    rw [this]
    have hWc : 1 ≤ W / cw := (one_le_div hcw).2 hcwW
    calc E * |X| ≤ E * ((4 * K + 9 / 2) * W) := mul_le_mul_of_nonneg_left hXb hE.le
      _ ≤ 2 * (2 * K + 3) * E * W * 1 := by nlinarith
      _ ≤ 2 * (2 * K + 3) * E * W * (W / cw) := mul_le_mul_of_nonneg_left hWc (by positivity)

/-- **The decaying solution at infinity** (blueprint Z3): a solution of (2.6) on `(0, ∞)` with
`c r^{−1/2} e^{−√2 r} ≤ z ≤ C r^{−1/2} e^{−√2 r}` and `|z' + √2 z| ≤ C r^{−3/2} e^{−√2 r}` for
`r ≥ R₀`. -/
theorem IsVortexProfile.exists_modeZero_decaying (hw : IsVortexProfile w) :
    ∃ z z' : ℝ → ℝ, IsModeZeroSolution w (Ioi 0) z z' ∧ ∃ R₀ > 0, ∃ c C : ℝ, 0 < c ∧
      ∀ r, R₀ ≤ r →
        c * (r ^ (-(1 / 2 : ℝ)) * exp (-(√2 * r))) ≤ z r ∧
        z r ≤ C * (r ^ (-(1 / 2 : ℝ)) * exp (-(√2 * r))) ∧
        |z' r + √2 * z r| ≤ C * (r ^ (-(3 / 2 : ℝ)) * exp (-(√2 * r))) := by
  -- the potential `q = 3/(4r²) − 3(1 − w²) = O(r⁻²)`
  obtain ⟨C₀, hC₀⟩ := hw.exists_sharp_infinity
  set K : ℝ := 4 + 3 * |C₀| with hK_def
  have hK4 : 4 ≤ K := by have := abs_nonneg C₀; linarith
  set R : ℝ := 2 * K with hR_def
  have hR : 0 < R := by linarith
  have hR1 : 1 ≤ R := by linarith
  have hwc : ContinuousOn w (Ioi 0) := hw.contDiffOn.continuousOn
  set q : ℝ → ℝ := fun s ↦ 3 / (4 * s ^ 2) - 3 * (1 - w s ^ 2) with hq_def
  have hq : ContinuousOn q (Ioi R) := by
    refine ContinuousOn.sub ?_ (continuousOn_const.mul (continuousOn_const.sub
      ((hwc.mono (Ioi_subset_Ioi hR.le)).pow 2)))
    exact continuousOn_const.div (continuousOn_const.mul (continuousOn_pow 2))
      fun s hs ↦ by have : 0 < s := hR.trans hs; positivity
  have hqb : ∀ s, R < s → |q s| ≤ K / s ^ 2 := by
    intro s hs
    have hs1 : 1 ≤ s := hR1.trans hs.le
    have hs0 : 0 < s := by linarith
    have h := (hC₀ s hs1).1
    set a : ℝ := 1 / s ^ 2 with ha
    have ha0 : 0 < a := by positivity
    have ha1 : a ≤ 1 := by rw [ha, div_le_one (by positivity)]; nlinarith
    have h4 : C₀ / s ^ 4 = C₀ * a ^ 2 := by rw [ha]; field_simp
    have hK' : K / s ^ 2 = K * a := by rw [ha]; field_simp
    have hq' : q s = 3 / 4 * a - 3 * (1 - w s ^ 2) := by simp only [hq_def, ha]; field_simp
    rw [h4] at h
    rw [hK', hq']
    have hca : |C₀ * a ^ 2| ≤ |C₀| * a := by
      rw [abs_mul, abs_of_pos (by positivity : 0 < a ^ 2)]
      exact mul_le_mul_of_nonneg_left (by nlinarith) (abs_nonneg _)
    rw [abs_le] at h hca ⊢
    constructor <;> nlinarith
  obtain ⟨v, v', hv⟩ := exists_decay_core hR le_rfl hq hqb
  -- the local solution `z = e^{−√2 r} v / (w √r)` on `(R, ∞)`
  set E : ℝ → ℝ := fun s ↦ exp (-(√2 * s)) with hE_def
  set y : ℝ → ℝ := fun s ↦ E s * v s with hy_def
  set y' : ℝ → ℝ := fun s ↦ E s * (v' s - √2 * v s) with hy'_def
  set m : ℝ → ℝ := fun s ↦ w s * √s with hm_def
  set m' : ℝ → ℝ := fun s ↦ deriv w s * √s + w s / (2 * √s) with hm'_def
  set N : ℝ → ℝ := fun s ↦ y' s * m s - y s * m' s with hN_def
  set z : ℝ → ℝ := fun s ↦ y s / m s with hz_def
  set z' : ℝ → ℝ := fun s ↦ N s / m s ^ 2 with hz'_def
  have hs2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hloc : ∀ r, R < r → HasDerivAt z (z' r) r ∧
      HasDerivAt z' (2 * w r ^ 2 * z r - (r⁻¹ + 2 * (deriv w r / w r)) * z' r) r := by
    intro r hr
    have hr0 : 0 < r := hR.trans hr
    obtain ⟨hv1, hv2, -, -⟩ := hv r hr
    have hE : HasDerivAt E (-√2 * E r) r := by
      simpa [hE_def, mul_comm] using ((hasDerivAt_id r).const_mul (-√2)).exp
    have hy : HasDerivAt y (y' r) r := by
      refine (hE.mul hv1).congr_deriv ?_
      simp only [hy'_def]; ring
    have hy' : HasDerivAt y' ((2 + q r) * y r) r := by
      refine (hE.mul (hv2.sub (hv1.const_mul √2))).congr_deriv ?_
      simp only [hy_def, Pi.sub_apply]
      linear_combination (E r * v r) * hs2
    have hm := hasDerivAt_m hw hr0
    have hm' := hasDerivAt_m' hw hr0
    have hmpos : 0 < m r := mul_pos (hw.pos hr0) (Real.sqrt_pos.2 hr0)
    have hN : HasDerivAt N (2 * w r ^ 2 * (y r * m r)) r := by
      refine ((hy'.mul hm).sub (hy.mul hm')).congr_deriv ?_
      simp only [hq_def, hm_def]
      ring
    refine ⟨hy.div hm hmpos.ne', ?_⟩
    refine (hN.div (hm.pow 2) (pow_ne_zero _ hmpos.ne')).congr_deriv ?_
    have hw0 : w r ≠ 0 := (hw.pos hr0).ne'
    simp only [hz_def, hz'_def, hm_def, Pi.pow_apply]
    have ht : 0 < √r := Real.sqrt_pos.2 hr0
    have hsq : √r ^ 2 = r := Real.sq_sqrt hr0.le
    generalize √r = t at ht hsq ⊢
    subst hsq
    field_simp
    ring
  -- extension to `(0, ∞)` (M1, scalar form)
  set B : ℝ → ℝ →L[ℝ] ℝ := fun t ↦ (t⁻¹ + 2 * (deriv w t / w t)) • ContinuousLinearMap.id ℝ ℝ
    with hB_def
  set Cc : ℝ → ℝ →L[ℝ] ℝ := fun t ↦ (-(2 * w t ^ 2)) • ContinuousLinearMap.id ℝ ℝ with hCc_def
  have hBc : ContinuousOn B (Ioi 0) :=
    ((continuousOn_inv₀.mono fun t (ht : 0 < t) ↦ ht.ne').add
      (continuousOn_const.mul hw.contDiffOn_logDeriv.continuousOn)).smul continuousOn_const
  have hCc : ContinuousOn Cc (Ioi 0) :=
    (continuousOn_const.mul (hwc.pow 2)).neg.smul continuousOn_const
  have hform : ∀ {Z Z' : ℝ → ℝ} {t : ℝ}, HasDerivAt Z' ((fun _ ↦ (0 : ℝ)) t - B t (Z' t) -
      Cc t (Z t)) t ↔
      HasDerivAt Z' (2 * w t ^ 2 * Z t - (t⁻¹ + 2 * (deriv w t / w t)) * Z' t) t := by
    intro Z Z' t
    have : (fun _ ↦ (0 : ℝ)) t - B t (Z' t) - Cc t (Z t) =
        2 * w t ^ 2 * Z t - (t⁻¹ + 2 * (deriv w t / w t)) * Z' t := by
      simp only [hB_def, hCc_def, FunLike.coe_smul, Pi.smul_apply,
        ContinuousLinearMap.coe_id', id_eq, smul_eq_mul]
      ring
    rw [this]
  set R₀ : ℝ := 2 * R with hR₀_def
  have hR₀ : R < R₀ := by linarith
  have hR₀pos : 0 < R₀ := by linarith
  obtain ⟨Z, Z', hZ0, hZ1, hZ⟩ := exists_secondOrder_linearODE (E := ℝ) isOpen_Ioi
    ordConnected_Ioi hBc hCc (f := fun _ ↦ (0 : ℝ)) continuousOn_const (mem_Ioi.2 hR₀pos)
    (z R₀) (z' R₀)
  have heq : EqOn z Z (Ioi R) :=
    eqOn_of_secondOrder_linearODE isOpen_Ioi ordConnected_Ioi
      (hBc.mono (Ioi_subset_Ioi hR.le)) (hCc.mono (Ioi_subset_Ioi hR.le)) (mem_Ioi.2 hR₀)
      (fun t ht ↦ ⟨(hloc t ht).1, hform.2 (hloc t ht).2⟩)
      (fun t ht ↦ hZ t (mem_Ioi.2 (hR.trans ht))) hZ0.symm hZ1.symm
  have heq' : ∀ t, R < t → Z' t = z' t := by
    intro t ht
    have hev : Z =ᶠ[𝓝 t] z := by
      filter_upwards [Ioi_mem_nhds ht] with s hs using (heq hs).symm
    exact (hZ t (mem_Ioi.2 (hR.trans ht))).1.unique ((hloc t ht).1.congr_of_eventuallyEq hev)
  -- the bounds
  obtain ⟨cw, _Cw, hcw, hbm⟩ := hw.exists_bound_min
  refine ⟨Z, Z', fun t ht ↦ ⟨(hZ t ht).1, hform.1 (hZ t ht).2⟩, R₀, hR₀pos, 1 / 2,
    (2 * K + 3) / cw, by norm_num, fun r hr ↦ ?_⟩
  have hrR : R < r := hR₀.trans_le hr
  have hr0 : 0 < r := hR.trans hrR
  have hr1 : 1 ≤ r := hR1.trans hrR.le
  rw [← heq hrR, heq' r hrR, rpow_neg_half hr0, rpow_neg_three_half hr0]
  obtain ⟨-, -, hv3, hv4⟩ := hv r hrR
  have hcwW : cw ≤ w r := by simpa [min_eq_right hr1] using (hbm r hr0).1
  have hW1 : w r ≤ 1 := (hw.lt_one hr0).le
  have hW'0 : 0 ≤ deriv w r := (hw.deriv_pos hr0).le
  have hW't : √r ^ 2 * deriv w r ≤ w r := by
    rw [Real.sq_sqrt hr0.le]; exact (hw.mul_deriv_lt hr0).le
  have hV : |v r - 1| ≤ 1 / 2 := by
    refine hv3.trans ?_
    rw [div_le_iff₀ hr0]
    linarith
  have hV' : |v' r| ≤ 2 * K / √r ^ 2 := by rwa [Real.sq_sqrt hr0.le]
  exact alg_bounds (Real.sqrt_pos.2 hr0) (exp_pos _) hcw hcwW hW1 hW'0 hW't hV hV'
    (by linarith)

end GLSolvability
