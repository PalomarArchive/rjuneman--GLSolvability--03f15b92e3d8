/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
import GLSolvability.Infra.ModeZero.Nondegeneracy

/-!
# The fundamental pair of mode zero

Node Z5 of `BLUEPRINT.md` (Lemma 2.2 of the paper). With `z₂,₀` the positive decaying solution of
(2.6) (Z3, Z4; `≍ r⁻²` at `0`, `≍ r^{−1/2} e^{−√2 r}` at `∞`) and `p = w² r`, reduction of order
gives `z₁,₀ = z₂,₀ ∫₀^r (p z₂,₀²)⁻¹`: the integrand is `O(r)` at `0`, so `z₁,₀` is bounded at `0`
(hence a multiple of the regular solution, Z2), and `≍ r^{−1/2} e^{√2 r}` at `∞`. The Wronskian is
`p (z₁,₀' z₂,₀ − z₁,₀ z₂,₀') = 1`.

## Main results

* `GLSolvability.IsVortexProfile.exists_modeZero_fundamental_pair`
-/

open Set Filter Topology Real MeasureTheory intervalIntegral

namespace GLSolvability

variable {w : ℝ → ℝ}

/-- A function with a limit at `0⁺` is bounded near `0⁺`. -/
private theorem exists_abs_le_of_tendsto {F : ℝ → ℝ} {L : ℝ}
    (h : Tendsto F (𝓝[>] 0) (𝓝 L)) : ∃ δ > 0, ∀ r ∈ Ioc (0 : ℝ) δ, |F r| ≤ |L| + 1 := by
  obtain ⟨u, hu, hu'⟩ :=
    mem_nhdsGT_iff_exists_Ioo_subset.1 (h.eventually (Metric.ball_mem_nhds L one_pos))
  have hu0 : (0 : ℝ) < u := hu
  refine ⟨u / 2, by linarith, fun r hr ↦ ?_⟩
  have h1 : F r ∈ Metric.ball L 1 := hu' ⟨hr.1, by linarith [hr.2]⟩
  rw [Metric.mem_ball, Real.dist_eq] at h1
  linarith [abs_sub_abs_le_abs_sub (F r) L]

/-- A bound `|f| ≤ M e` on `(0, δ]` extends to `(0, 1]` by compactness. -/
private theorem exists_bound_Ioc {f e : ℝ → ℝ} (hf : ContinuousOn f (Ioi 0))
    (he : ContinuousOn e (Ioi 0)) (hpos : ∀ r ∈ Ioi (0 : ℝ), 0 < e r) {δ M : ℝ} (hδ : 0 < δ)
    (h : ∀ r ∈ Ioc (0 : ℝ) δ, |f r| ≤ M * e r) :
    ∃ M', ∀ r ∈ Ioc (0 : ℝ) 1, |f r| ≤ M' * e r := by
  have ha : 0 < min δ 1 := lt_min hδ one_pos
  have hsub : Icc (min δ 1) 1 ⊆ Ioi 0 := fun r hr ↦ ha.trans_le hr.1
  obtain ⟨M₁, hM₁⟩ := isCompact_Icc.exists_bound_of_continuousOn
    ((hf.div he fun r hr ↦ (hpos r hr).ne').mono hsub)
  refine ⟨max M M₁, fun r hr ↦ ?_⟩
  have her := hpos r hr.1
  rcases le_or_gt r δ with hrδ | hrδ
  · exact (h r ⟨hr.1, hrδ⟩).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) her.le)
  · have h1 := hM₁ r ⟨(min_le_left _ _).trans hrδ.le, hr.2⟩
    rw [Real.norm_eq_abs, Pi.div_apply, abs_div, abs_of_pos her, div_le_iff₀ her] at h1
    exact h1.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) her.le)

/-- A bound `|f| ≤ M e` on `[R, ∞)` extends to `[1, ∞)` by compactness. -/
private theorem exists_bound_Ici {f e : ℝ → ℝ} (hf : ContinuousOn f (Ioi 0))
    (he : ContinuousOn e (Ioi 0)) (hpos : ∀ r ∈ Ioi (0 : ℝ), 0 < e r) {R M : ℝ}
    (h : ∀ r, R ≤ r → |f r| ≤ M * e r) :
    ∃ M', ∀ r, 1 ≤ r → |f r| ≤ M' * e r := by
  have hsub : Icc 1 R ⊆ Ioi 0 := fun r hr ↦ one_pos.trans_le hr.1
  obtain ⟨M₁, hM₁⟩ := isCompact_Icc.exists_bound_of_continuousOn
    ((hf.div he fun r hr ↦ (hpos r hr).ne').mono hsub)
  refine ⟨max M M₁, fun r hr ↦ ?_⟩
  have her := hpos r (one_pos.trans_le hr)
  rcases le_or_gt R r with hRr | hRr
  · exact (h r hRr).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) her.le)
  · have h1 := hM₁ r ⟨hr, hRr.le⟩
    rw [Real.norm_eq_abs, Pi.div_apply, abs_div, abs_of_pos her, div_le_iff₀ her] at h1
    exact h1.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) her.le)

/-- A function continuous on `(0, ∞)` and bounded on `(0, 1]` is interval integrable on `[0, s]`
for every `s > 0`. -/
private theorem intervalIntegrable_zero_of_bounded {h : ℝ → ℝ} (hc : ContinuousOn h (Ioi 0))
    {M : ℝ} (hM : ∀ t ∈ Ioc (0 : ℝ) 1, |h t| ≤ M) {s : ℝ} (hs : 0 < s) :
    IntervalIntegrable h volume 0 s := by
  have h01 : IntervalIntegrable h volume 0 1 := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
    refine ⟨(hc.mono Ioc_subset_Ioi_self).aestronglyMeasurable measurableSet_Ioc, ?_⟩
    refine HasFiniteIntegral.restrict_of_bounded M measure_Ioc_lt_top ?_
    exact ae_restrict_of_forall_mem measurableSet_Ioc fun t ht ↦ by
      simpa [Real.norm_eq_abs] using hM t ht
  have h1s : IntervalIntegrable h volume 1 s := by
    refine ContinuousOn.intervalIntegrable (hc.mono fun t ht ↦ ?_)
    exact lt_of_lt_of_le (lt_min one_pos hs) ht.1
  exact h01.trans h1s

/-- `r (r^{−1/2})² = 1` for `r > 0`. -/
private theorem mul_rpow_sq {r : ℝ} (hr : 0 < r) : r * (r ^ (-(1 / 2 : ℝ))) ^ 2 = 1 := by
  rw [Real.rpow_neg hr.le, ← Real.sqrt_eq_rpow, inv_pow, Real.sq_sqrt hr.le]
  field_simp

/-- **Paper Lemma 2.2** (blueprint Z5): positive solutions `z₁ = z₁,₀`, `z₂ = z₂,₀` of (2.6) on
`(0, ∞)` with Wronskian `p (z₁' z₂ − z₁ z₂') = 1`, `z₁ = O(1)`, `z₁' = O(r)`, `z₂ = O(r⁻²)`,
`z₂' = O(r⁻³)` on `(0, 1]`, and `z₁, z₁' = O(r^{−1/2} e^{√2 r})`, `z₂, z₂' = O(r^{−1/2} e^{−√2 r})`
on `[1, ∞)`. -/
theorem IsVortexProfile.exists_modeZero_fundamental_pair (hw : IsVortexProfile w) :
    ∃ z₁ z₁' z₂ z₂' : ℝ → ℝ,
      IsModeZeroSolution w (Ioi 0) z₁ z₁' ∧ IsModeZeroSolution w (Ioi 0) z₂ z₂' ∧
      (∀ r ∈ Ioi 0, 0 < z₁ r ∧ 0 < z₂ r) ∧
      (∀ r ∈ Ioi 0, w r ^ 2 * r * (z₁' r * z₂ r - z₁ r * z₂' r) = 1) ∧
      ∃ C : ℝ,
        (∀ r ∈ Ioc (0 : ℝ) 1,
          z₁ r ≤ C ∧ |z₁' r| ≤ C * r ∧ z₂ r ≤ C / r ^ 2 ∧ |z₂' r| ≤ C / r ^ 3) ∧
        ∀ r, 1 ≤ r →
          z₁ r ≤ C * (r ^ (-(1 / 2 : ℝ)) * exp (√2 * r)) ∧
          |z₁' r| ≤ C * (r ^ (-(1 / 2 : ℝ)) * exp (√2 * r)) ∧
          z₂ r ≤ C * (r ^ (-(1 / 2 : ℝ)) * exp (-(√2 * r))) ∧
          |z₂' r| ≤ C * (r ^ (-(1 / 2 : ℝ)) * exp (-(√2 * r))) := by
  obtain ⟨z₂, z₂', hz₂, hpos₂, ⟨R₀, hR₀, c, C, hc, hb⟩, b, hb0, hl2, hl2'⟩ :=
    hw.exists_modeZero_decaying_pos
  obtain ⟨cw, Cw, hcw, hwb⟩ := hw.exists_bound_min
  have hc₂ : ContinuousOn z₂ (Ioi 0) := fun r hr ↦ (hz₂ r hr).1.continuousAt.continuousWithinAt
  have hc₂' : ContinuousOn z₂' (Ioi 0) := fun r hr ↦
    (hz₂ r hr).2.continuousAt.continuousWithinAt
  have hcw' : ContinuousOn w (Ioi 0) := fun r hr ↦ (hw.continuousAt hr).continuousWithinAt
  -- the integrand `g = (p z₂²)⁻¹`
  set g : ℝ → ℝ := fun s ↦ (w s ^ 2 * s * z₂ s ^ 2)⁻¹ with hg
  have hgc : ContinuousOn g (Ioi 0) := by
    refine (((hcw'.pow 2).mul continuousOn_id).mul (hc₂.pow 2)).inv₀ fun r hr ↦ ?_
    have := hw.pos hr
    have := hpos₂ r hr
    have : (0 : ℝ) < r := hr
    show w r ^ 2 * r * z₂ r ^ 2 ≠ 0
    positivity
  have hgpos : ∀ r ∈ Ioi (0 : ℝ), 0 < g r := fun r hr ↦ by
    have := hw.pos hr
    have := hpos₂ r hr
    have : (0 : ℝ) < r := hr
    simp only [hg]
    positivity
  -- near `0`: `g s ≤ K s`
  obtain ⟨u, hu, hu'⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1
    (hl2.eventually (lt_mem_nhds (half_lt_self hb0)))
  have hu0 : (0 : ℝ) < u := hu
  set δ := min (u / 2) 1 with hδ
  have hδ0 : 0 < δ := lt_min (by linarith) one_pos
  set K : ℝ := 4 / (cw ^ 2 * b ^ 2) with hK
  have hgK : ∀ r ∈ Ioc 0 δ, g r ≤ K * r := by
    intro r hr
    have hr0 := hr.1
    have hwr := hw.pos hr0
    have hz := hpos₂ r hr0
    have hX : b / 2 < r ^ 2 * z₂ r := hu' ⟨hr0, by linarith [hr.2.trans (min_le_left _ _)]⟩
    have hY : cw * r ≤ w r := by
      have := (hwb r hr0).1
      rwa [min_eq_left (hr.2.trans (min_le_right _ _))] at this
    have e : g r = r ^ 3 / (w r * (r ^ 2 * z₂ r)) ^ 2 := by
      have := hwr.ne'
      have := hz.ne'
      have := hr0.ne'
      simp only [hg]
      field_simp
    have h1 : cw * r * (b / 2) ≤ w r * (r ^ 2 * z₂ r) :=
      mul_le_mul hY hX.le (by positivity) hwr.le
    rw [e]
    calc r ^ 3 / (w r * (r ^ 2 * z₂ r)) ^ 2 ≤ r ^ 3 / (cw * r * (b / 2)) ^ 2 := by
          gcongr
      _ = K * r := by
          have := hcw.ne'
          have := hb0.ne'
          have := hr0.ne'
          simp only [hK]
          field_simp
          ring
  -- `G = ∫₀^r g`
  have hint : ∀ s, 0 < s → IntervalIntegrable g volume 0 s := by
    obtain ⟨M, hM⟩ := exists_bound_Ioc (e := fun _ ↦ 1) hgc continuousOn_const
      (fun _ _ ↦ one_pos) hδ0 (M := K * δ) fun r hr ↦ by
        rw [abs_of_pos (hgpos r hr.1), mul_one]
        exact (hgK r hr).trans (by have := hr.1; gcongr; exact hr.2)
    exact fun s hs ↦ intervalIntegrable_zero_of_bounded hgc (M := M)
      (fun t ht ↦ by simpa using hM t ht) hs
  set G : ℝ → ℝ := fun r ↦ ∫ s in (0 : ℝ)..r, g s with hGdef
  have hG : ∀ r ∈ Ioi (0 : ℝ), HasDerivAt G (w r ^ 2 * r * z₂ r ^ 2)⁻¹ r := fun r hr ↦
    integral_hasDerivAt_right (hint r hr) (hgc.stronglyMeasurableAtFilter isOpen_Ioi r hr)
      (hgc.continuousAt (Ioi_mem_nhds hr))
  have hGpos : ∀ r ∈ Ioi (0 : ℝ), 0 < G r := fun r hr ↦
    intervalIntegral_pos_of_pos_on (hint r hr) (fun x hx ↦ hgpos x hx.1) hr
  have hGle : ∀ r ∈ Ioc 0 δ, G r ≤ K * (r ^ 2 / 2) := by
    intro r hr
    have e : ∫ s in (0 : ℝ)..r, K * s = K * (r ^ 2 / 2) := by
      rw [intervalIntegral.integral_const_mul, integral_id]
      ring
    show (∫ s in (0 : ℝ)..r, g s) ≤ _
    rw [← e]
    refine integral_mono_on hr.1.le (hint r hr.1)
      ((continuous_const.mul continuous_id).intervalIntegrable 0 r) fun s hs ↦ ?_
    rcases eq_or_lt_of_le hs.1 with h | h
    · subst h
      simp [hg]
    · exact hgK s ⟨h, hs.2.trans hr.2⟩
  -- `z₁ = z₂ G`
  set z₁ : ℝ → ℝ := fun r ↦ z₂ r * G r with hz₁def
  set z₁' : ℝ → ℝ := fun r ↦ z₂' r * G r + (w r ^ 2 * r * z₂ r)⁻¹ with hz₁'def
  have hz₁ : IsModeZeroSolution w (Ioi 0) z₁ z₁' :=
    hw.isModeZeroSolution_mul subset_rfl hz₂ (fun r hr ↦ (hpos₂ r hr).ne') hG
  have hc₁ : ContinuousOn z₁ (Ioi 0) := fun r hr ↦ (hz₁ r hr).1.continuousAt.continuousWithinAt
  have hc₁' : ContinuousOn z₁' (Ioi 0) := fun r hr ↦
    (hz₁ r hr).2.continuousAt.continuousWithinAt
  have hpos₁ : ∀ r ∈ Ioi (0 : ℝ), 0 < z₁ r := fun r hr ↦ mul_pos (hpos₂ r hr) (hGpos r hr)
  -- the Wronskian
  have hW : ∀ r ∈ Ioi (0 : ℝ), w r ^ 2 * r * (z₁' r * z₂ r - z₁ r * z₂' r) = 1 := by
    intro r hr
    have := (hw.pos hr).ne'
    have := (hpos₂ r hr).ne'
    have : r ≠ 0 := ne_of_gt hr
    simp only [hz₁def, hz₁'def]
    field_simp
    ring
  /- Near `0`. -/
  obtain ⟨δ₂, hδ₂, hb₂⟩ := exists_abs_le_of_tendsto hl2
  obtain ⟨δ₃, hδ₃, hb₃⟩ := exists_abs_le_of_tendsto hl2'
  have hz₁0 : ∀ r ∈ Ioc 0 (min δ δ₂), |z₁ r| ≤ (|b| + 1) * (K / 2) := by
    intro r hr
    have hr0 := hr.1
    have hGr := hGpos r hr0
    have hz := hpos₂ r hr0
    have h1 := hGle r ⟨hr0, hr.2.trans (min_le_left _ _)⟩
    have h2 := hb₂ r ⟨hr0, hr.2.trans (min_le_right _ _)⟩
    rw [abs_of_pos (by positivity : 0 < r ^ 2 * z₂ r)] at h2
    rw [abs_of_pos (hpos₁ r hr0)]
    calc z₂ r * G r = (r ^ 2 * z₂ r) * (G r / r ^ 2) := by field_simp
      _ ≤ (|b| + 1) * (K / 2) := by
        refine mul_le_mul h2 ?_ (by positivity) (by positivity)
        rw [div_le_iff₀ (by positivity)]
        linarith
  obtain ⟨zr, zr', hzr, δr, hδr, Cr, hbr⟩ := hw.exists_modeZero_regular
  have hlr : Tendsto zr (𝓝[>] 0) (𝓝 1) := by
    have hid : Tendsto (fun r : ℝ ↦ r) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
    have hlim : Tendsto (fun r : ℝ ↦ Cr * r ^ 2) (𝓝[>] 0) (𝓝 0) := by
      simpa using (hid.pow 2).const_mul Cr
    refine tendsto_iff_norm_sub_tendsto_zero.mpr
      (squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hlim)
    filter_upwards [Ioo_mem_nhdsGT hδr] with r hr
    rw [Real.norm_eq_abs]
    exact (hbr r ⟨hr.1, hr.2.le⟩).1
  have hM₁ : ∀ᶠ r in 𝓝[>] 0, |z₁ r| ≤ (|b| + 1) * (K / 2) := by
    filter_upwards [Ioo_mem_nhdsGT (lt_min hδ0 hδ₂)] with r hr
    exact hz₁0 r ⟨hr.1, hr.2.le⟩
  obtain ⟨κ, -, hκ'⟩ := hw.exists_eqOn_smul_of_bounded hzr hlr hz₁ hM₁
  have hz₁'0 : ∀ r ∈ Ioc 0 δr, |z₁' r| ≤ (|κ| * Cr) * r := by
    intro r hr
    rw [hκ' hr.1, Pi.smul_apply, smul_eq_mul, abs_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hbr r hr).2 (abs_nonneg κ)
  have hz₂0 : ∀ r ∈ Ioc 0 δ₂, |z₂ r| ≤ (|b| + 1) * (r ^ 2)⁻¹ := by
    intro r hr
    have h := hb₂ r hr
    have hr0 := hr.1
    rw [abs_mul, abs_of_pos (pow_pos hr0 2)] at h
    rw [← div_eq_mul_inv, le_div_iff₀ (by positivity)]
    linarith
  have hz₂'0 : ∀ r ∈ Ioc 0 δ₃, |z₂' r| ≤ (|-2 * b| + 1) * (r ^ 3)⁻¹ := by
    intro r hr
    have h := hb₃ r hr
    have hr0 := hr.1
    rw [abs_mul, abs_of_pos (pow_pos hr0 3)] at h
    rw [← div_eq_mul_inv, le_div_iff₀ (by positivity)]
    linarith
  have hsq : ContinuousOn (fun r : ℝ ↦ (r ^ 2)⁻¹) (Ioi 0) :=
    (continuousOn_pow 2).inv₀ fun r hr ↦ pow_ne_zero _ (ne_of_gt hr)
  have hcb : ContinuousOn (fun r : ℝ ↦ (r ^ 3)⁻¹) (Ioi 0) :=
    (continuousOn_pow 3).inv₀ fun r hr ↦ pow_ne_zero _ (ne_of_gt hr)
  obtain ⟨N₁, hN₁⟩ := exists_bound_Ioc (e := fun _ ↦ 1) hc₁ continuousOn_const
    (fun _ _ ↦ one_pos) (lt_min hδ0 hδ₂) fun r hr ↦ by rw [mul_one]; exact hz₁0 r hr
  obtain ⟨N₂, hN₂⟩ := exists_bound_Ioc (e := fun r ↦ r) hc₁' continuousOn_id
    (fun _ hr ↦ hr) hδr hz₁'0
  obtain ⟨N₃, hN₃⟩ := exists_bound_Ioc hc₂ hsq (fun r hr ↦ by have : (0 : ℝ) < r := hr; positivity)
    hδ₂ hz₂0
  obtain ⟨N₄, hN₄⟩ := exists_bound_Ioc hc₂' hcb (fun r hr ↦ by have : (0 : ℝ) < r := hr; positivity)
    hδ₃ hz₂'0
  /- At `∞`. -/
  set R := max R₀ 1 with hR
  have hR1 : 1 ≤ R := le_max_right _ _
  have hR0 : 0 < R := one_pos.trans_le hR1
  have hC0 : 0 ≤ C := by
    obtain ⟨h1, h2, -⟩ := hb R₀ le_rfl
    have hE : 0 < R₀ ^ (-(1 / 2 : ℝ)) * exp (-(√2 * R₀)) := by
      have := Real.rpow_pos_of_pos hR₀ (-(1 / 2 : ℝ))
      positivity
    nlinarith
  have hwR : ∀ r, R ≤ r → cw ≤ w r := fun r hr ↦ by
    have := (hwb r (hR0.trans_le hr)).1
    rwa [min_eq_right (hR1.trans hr), mul_one] at this
  set K₁ : ℝ := (cw ^ 2 * c ^ 2)⁻¹ with hK₁
  have hgfar : ∀ s, R ≤ s → g s ≤ K₁ * exp (√2 * s) ^ 2 := by
    intro s hs
    have hs0 : 0 < s := hR0.trans_le hs
    obtain ⟨hlo, -, -⟩ := hb s ((le_max_left _ _).trans hs)
    have hws := hwR s hs
    have hq := mul_rpow_sq hs0
    rw [Real.exp_neg] at hlo
    set q := s ^ (-(1 / 2 : ℝ))
    set E := exp (√2 * s)
    have hE : 0 < E := exp_pos _
    have hqpos : 0 < q := Real.rpow_pos_of_pos hs0 _
    have hz := hpos₂ s hs0
    have h1 : cw * (c * (q * E⁻¹)) ≤ w s * z₂ s :=
      mul_le_mul hws hlo (by positivity) (hw.pos hs0).le
    have h2 : (cw * (c * (q * E⁻¹))) ^ 2 ≤ (w s * z₂ s) ^ 2 :=
      pow_le_pow_left₀ (by positivity) h1 2
    have e1 : g s = (s * (w s * z₂ s) ^ 2)⁻¹ := by simp only [hg]; ring
    have e2 : s * (cw * (c * (q * E⁻¹))) ^ 2 = (K₁ * E ^ 2)⁻¹ := by
      rw [show s * (cw * (c * (q * E⁻¹))) ^ 2 = cw ^ 2 * c ^ 2 * (s * q ^ 2) * (E ^ 2)⁻¹ by ring,
        hq, hK₁]
      have := hcw.ne'
      have := hc.ne'
      field_simp
    rw [e1, ← inv_inv (K₁ * E ^ 2), ← e2]
    exact inv_anti₀ (by positivity) (mul_le_mul_of_nonneg_left h2 hs0.le)
  set K₂ : ℝ := K₁ / (2 * √2) with hK₂
  have hGfar : ∀ r, R ≤ r → G r ≤ G R + K₂ * exp (√2 * r) ^ 2 := by
    have hderiv : ∀ x, 0 < x → HasDerivAt (fun x ↦ K₂ * exp (√2 * x) ^ 2 - G x)
        (K₁ * exp (√2 * x) ^ 2 - g x) x := by
      intro x hx
      have hE : HasDerivAt (fun x ↦ exp (√2 * x)) (exp (√2 * x) * √2) x := by
        simpa using ((hasDerivAt_id x).const_mul √2).exp
      refine (((hE.pow 2).const_mul K₂).sub (hG x hx)).congr_deriv ?_
      have : √2 ≠ 0 := by positivity
      simp only [hK₂, hg]
      field_simp
      ring
    have hmono : MonotoneOn (fun x ↦ K₂ * exp (√2 * x) ^ 2 - G x) (Ici R) := by
      refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici R)
        (f' := fun x ↦ K₁ * exp (√2 * x) ^ 2 - g x)
        (fun x hx ↦ (hderiv x (hR0.trans_le hx)).continuousAt.continuousWithinAt)
        (fun x hx ↦ ?_) (fun x hx ↦ ?_)
      · rw [interior_Ici] at hx
        exact (hderiv x (hR0.trans hx)).hasDerivWithinAt
      · rw [interior_Ici] at hx
        have := hgfar x hx.le
        linarith
    intro r hr
    have h := hmono (mem_Ici.2 le_rfl) (mem_Ici.2 hr) hr
    have : 0 ≤ K₂ * exp (√2 * R) ^ 2 := by positivity
    simp only at h
    linarith
  have hGR := hGpos R hR0
  have hK₂0 : 0 ≤ K₂ := by positivity
  set C₃ := C + √2 * C with hC₃
  have hz₂'far : ∀ r, R ≤ r → |z₂' r| ≤ C₃ * (r ^ (-(1 / 2 : ℝ)) * exp (-(√2 * r))) := by
    intro r hr
    have hr1 : 1 ≤ r := hR1.trans hr
    have hr0 : 0 < r := one_pos.trans_le hr1
    obtain ⟨-, hup, hd⟩ := hb r ((le_max_left _ _).trans hr)
    have h32 : r ^ (-(3 / 2 : ℝ)) ≤ r ^ (-(1 / 2 : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le hr1 (by norm_num)
    have hz := hpos₂ r hr0
    have hd' : C * (r ^ (-(3 / 2 : ℝ)) * exp (-(√2 * r))) ≤
        C * (r ^ (-(1 / 2 : ℝ)) * exp (-(√2 * r))) := by gcongr
    have habs : |z₂' r| ≤ |z₂' r + √2 * z₂ r| + √2 * z₂ r := by
      have := abs_sub (z₂' r + √2 * z₂ r) (√2 * z₂ r)
      rw [add_sub_cancel_right, abs_of_pos (by positivity : 0 < √2 * z₂ r)] at this
      exact this
    have : √2 * z₂ r ≤ √2 * (C * (r ^ (-(1 / 2 : ℝ)) * exp (-(√2 * r)))) := by gcongr
    calc |z₂' r| ≤ C * (r ^ (-(1 / 2 : ℝ)) * exp (-(√2 * r))) +
          √2 * (C * (r ^ (-(1 / 2 : ℝ)) * exp (-(√2 * r)))) := by linarith
      _ = C₃ * (r ^ (-(1 / 2 : ℝ)) * exp (-(√2 * r))) := by rw [hC₃]; ring
  have hC₃0 : 0 ≤ C₃ := by positivity
  have hz₁far : ∀ r, R ≤ r → |z₁ r| ≤ (C * (G R + K₂)) * (r ^ (-(1 / 2 : ℝ)) * exp (√2 * r)) := by
    intro r hr
    have hr0 : 0 < r := hR0.trans_le hr
    obtain ⟨-, hup, -⟩ := hb r ((le_max_left _ _).trans hr)
    have hGr := hGfar r hr
    rw [Real.exp_neg] at hup
    have hqpos : 0 < r ^ (-(1 / 2 : ℝ)) := Real.rpow_pos_of_pos hr0 _
    set q := r ^ (-(1 / 2 : ℝ))
    set E := exp (√2 * r)
    have hE1 : 1 ≤ E := Real.one_le_exp (by positivity)
    have hE : 0 < E := exp_pos _
    have hEinv : E⁻¹ ≤ E := (inv_le_one_of_one_le₀ hE1).trans hE1
    rw [abs_of_pos (hpos₁ r hr0)]
    calc z₂ r * G r ≤ (C * (q * E⁻¹)) * (G R + K₂ * E ^ 2) :=
          mul_le_mul hup hGr (hGpos r hr0).le (by positivity)
      _ = C * q * (G R * E⁻¹ + K₂ * E) := by field_simp
      _ ≤ C * q * (G R * E + K₂ * E) := by gcongr
      _ = (C * (G R + K₂)) * (q * E) := by ring
  have hz₁'far : ∀ r, R ≤ r →
      |z₁' r| ≤ (C₃ * (G R + K₂) + (cw ^ 2 * c)⁻¹) * (r ^ (-(1 / 2 : ℝ)) * exp (√2 * r)) := by
    intro r hr
    have hr0 : 0 < r := hR0.trans_le hr
    obtain ⟨hlo, -, -⟩ := hb r ((le_max_left _ _).trans hr)
    have hd := hz₂'far r hr
    have hGr := hGfar r hr
    have hws := hwR r hr
    have hq := mul_rpow_sq hr0
    rw [Real.exp_neg] at hlo hd
    have hqpos : 0 < r ^ (-(1 / 2 : ℝ)) := Real.rpow_pos_of_pos hr0 _
    set q := r ^ (-(1 / 2 : ℝ))
    set E := exp (√2 * r)
    have hE1 : 1 ≤ E := Real.one_le_exp (by positivity)
    have hE : 0 < E := exp_pos _
    have hEinv : E⁻¹ ≤ E := (inv_le_one_of_one_le₀ hE1).trans hE1
    have hz := hpos₂ r hr0
    have hwr := hw.pos hr0
    have hGr0 := (hGpos r hr0).le
    -- the first term
    have t1 : |z₂' r * G r| ≤ C₃ * (G R + K₂) * (q * E) := by
      rw [abs_mul, abs_of_nonneg hGr0]
      calc |z₂' r| * G r ≤ (C₃ * (q * E⁻¹)) * (G R + K₂ * E ^ 2) :=
            mul_le_mul hd hGr hGr0 (by positivity)
        _ = C₃ * q * (G R * E⁻¹ + K₂ * E) := by field_simp
        _ ≤ C₃ * q * (G R * E + K₂ * E) := by gcongr
        _ = C₃ * (G R + K₂) * (q * E) := by ring
    -- the second term
    have h1 : cw ^ 2 * (r * (c * (q * E⁻¹))) ≤ w r ^ 2 * (r * z₂ r) :=
      mul_le_mul (pow_le_pow_left₀ hcw.le hws 2) (mul_le_mul_of_nonneg_left hlo hr0.le)
        (by positivity) (by positivity)
    have e : cw ^ 2 * (r * (c * (q * E⁻¹))) = ((cw ^ 2 * c)⁻¹ * (q * E))⁻¹ := by
      refine eq_inv_of_mul_eq_one_left ?_
      calc cw ^ 2 * (r * (c * (q * E⁻¹))) * ((cw ^ 2 * c)⁻¹ * (q * E))
          = (cw ^ 2 * c) * (cw ^ 2 * c)⁻¹ * (r * q ^ 2) * (E⁻¹ * E) := by ring
        _ = 1 := by
          rw [hq, inv_mul_cancel₀ hE.ne', mul_inv_cancel₀ (by positivity)]
          ring
    have t2 : |(w r ^ 2 * r * z₂ r)⁻¹| ≤ (cw ^ 2 * c)⁻¹ * (q * E) := by
      rw [abs_of_pos (by positivity), ← inv_inv ((cw ^ 2 * c)⁻¹ * (q * E)), ← e,
        show w r ^ 2 * r * z₂ r = w r ^ 2 * (r * z₂ r) by ring]
      exact inv_anti₀ (by positivity) h1
    calc |z₁' r| ≤ |z₂' r * G r| + |(w r ^ 2 * r * z₂ r)⁻¹| := abs_add_le _ _
      _ ≤ C₃ * (G R + K₂) * (q * E) + (cw ^ 2 * c)⁻¹ * (q * E) := add_le_add t1 t2
      _ = _ := by ring
  have hz₂far : ∀ r, R ≤ r → |z₂ r| ≤ C * (r ^ (-(1 / 2 : ℝ)) * exp (-(√2 * r))) := by
    intro r hr
    have hr0 : 0 < r := hR0.trans_le hr
    rw [abs_of_pos (hpos₂ r hr0)]
    exact (hb r ((le_max_left _ _).trans hr)).2.1
  have hEp : ContinuousOn (fun r : ℝ ↦ r ^ (-(1 / 2 : ℝ)) * exp (√2 * r)) (Ioi 0) :=
    (continuousOn_id.rpow_const fun x hx ↦ Or.inl (ne_of_gt hx)).mul (by fun_prop)
  have hEm : ContinuousOn (fun r : ℝ ↦ r ^ (-(1 / 2 : ℝ)) * exp (-(√2 * r))) (Ioi 0) :=
    (continuousOn_id.rpow_const fun x hx ↦ Or.inl (ne_of_gt hx)).mul (by fun_prop)
  have hEp0 : ∀ r ∈ Ioi (0 : ℝ), 0 < r ^ (-(1 / 2 : ℝ)) * exp (√2 * r) := fun r hr ↦
    mul_pos (Real.rpow_pos_of_pos hr _) (exp_pos _)
  have hEm0 : ∀ r ∈ Ioi (0 : ℝ), 0 < r ^ (-(1 / 2 : ℝ)) * exp (-(√2 * r)) := fun r hr ↦
    mul_pos (Real.rpow_pos_of_pos hr _) (exp_pos _)
  obtain ⟨N₅, hN₅⟩ := exists_bound_Ici hc₁ hEp hEp0 hz₁far
  obtain ⟨N₆, hN₆⟩ := exists_bound_Ici hc₁' hEp hEp0 hz₁'far
  obtain ⟨N₇, hN₇⟩ := exists_bound_Ici hc₂ hEm hEm0 hz₂far
  obtain ⟨N₈, hN₈⟩ := exists_bound_Ici hc₂' hEm hEm0 hz₂'far
  /- Assembly. -/
  set D := max (max (max N₁ N₂) (max N₃ N₄)) (max (max N₅ N₆) (max N₇ N₈)) with hD
  have up : ∀ {x M e : ℝ}, x ≤ M * e → M ≤ D → 0 ≤ e → x ≤ D * e := fun h hM he ↦
    h.trans (mul_le_mul_of_nonneg_right hM he)
  refine ⟨z₁, z₁', z₂, z₂', hz₁, hz₂, fun r hr ↦ ⟨hpos₁ r hr, hpos₂ r hr⟩, hW, D,
    fun r hr ↦ ?_, fun r hr ↦ ?_⟩
  · have hr0 := hr.1
    refine ⟨?_, ?_, ?_, ?_⟩
    · have := up ((le_abs_self _).trans (hN₁ r hr)) (by simp [hD]) zero_le_one
      simpa using this
    · exact up (hN₂ r hr) (by simp [hD]) hr0.le
    · rw [div_eq_mul_inv]
      exact up ((le_abs_self _).trans (hN₃ r hr)) (by simp [hD]) (by positivity)
    · rw [div_eq_mul_inv]
      exact up (hN₄ r hr) (by simp [hD]) (by positivity)
  · have hr0 : 0 < r := one_pos.trans_le hr
    refine ⟨?_, ?_, ?_, ?_⟩
    · exact up ((le_abs_self _).trans (hN₅ r hr)) (by simp [hD]) (hEp0 r hr0).le
    · exact up (hN₆ r hr) (by simp [hD]) (hEp0 r hr0).le
    · exact up ((le_abs_self _).trans (hN₇ r hr)) (by simp [hD]) (hEm0 r hr0).le
    · exact up (hN₈ r hr) (by simp [hD]) (hEm0 r hr0).le

end GLSolvability
