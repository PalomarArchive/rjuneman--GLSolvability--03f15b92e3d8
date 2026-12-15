/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
import GLSolvability.Infra.ModeZero.Pair

/-!
# The Green formula for the imaginary part of mode zero

Node Z6 of `BLUEPRINT.md` (proof of Proposition 2.1 of the paper, with the sign corrected by
erratum E-3). With the fundamental pair `z₁, z₂` of Z5 (Wronskian `p (z₁' z₂ − z₁ z₂') = 1`,
`p = w² r`), the function
`ψ(r) = −z₁(r) ∫_r^∞ p f z₂ − z₂(r) ∫₀^r p f z₁`
solves `ψ'' + (1/r + 2w'/w) ψ' − 2w² ψ = f` ((2.5)), and `ψ` and `ψ'` are bounded by `C A` when
`|f| ≤ A/r` on `(0, 2]` and `|f| ≤ A` on `[2, ∞)` (the bounds G4 gives for `h₂⁰`, `A = C ‖h‖_**`).

## Main results

* `GLSolvability.IsVortexProfile.exists_modeZero_imag_solution`
-/

open Set Filter Topology Real MeasureTheory intervalIntegral

namespace GLSolvability

variable {w : ℝ → ℝ}

/-! ### Elementary weights -/

/-- `(√s e^{−√2 s})' = e^{−√2 s} ((2√s)⁻¹ − √2 √s)`. -/
private theorem hasDerivAt_decayWeight {s : ℝ} (hs : 0 < s) :
    HasDerivAt (fun s ↦ √s * exp (-(√2 * s))) (exp (-(√2 * s)) * ((2 * √s)⁻¹ - √2 * √s)) s := by
  have h1 := Real.hasDerivAt_sqrt hs.ne'
  have h2 : HasDerivAt (fun s ↦ -(√2 * s)) (-√2) s := by
    simpa using ((hasDerivAt_id s).const_mul √2).fun_neg
  refine (h1.mul h2.exp).congr_deriv ?_
  ring

/-- `(√s e^{√2 s})' = e^{√2 s} ((2√s)⁻¹ + √2 √s)`. -/
private theorem hasDerivAt_growWeight {s : ℝ} (hs : 0 < s) :
    HasDerivAt (fun s ↦ √s * exp (√2 * s)) (exp (√2 * s) * ((2 * √s)⁻¹ + √2 * √s)) s := by
  have h1 := Real.hasDerivAt_sqrt hs.ne'
  have h2 := ((hasDerivAt_id s).const_mul √2).exp
  refine (h1.mul h2).congr_deriv ?_
  simp only [id, mul_one]
  ring

/-- For `s ≥ 1`: `√s e^{−√2 s} ≤ −2 (√s e^{−√2 s})'`. -/
private theorem decayWeight_le_neg_deriv {s : ℝ} (hs : 1 ≤ s) :
    √s * exp (-(√2 * s)) ≤ 2 * -(exp (-(√2 * s)) * ((2 * √s)⁻¹ - √2 * √s)) := by
  have hq : 1 ≤ √s := Real.one_le_sqrt.mpr hs
  have h2 : (1.4 : ℝ) ≤ √2 := by
    rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
  have hinv : (2 * √s)⁻¹ ≤ 1 / 2 := by
    rw [inv_le_comm₀ (by positivity) (by norm_num)]; linarith
  have he := exp_pos (-(√2 * s))
  have : √s ≤ 2 * (√2 * √s - (2 * √s)⁻¹) := by nlinarith
  nlinarith

/-- `√s e^{−√2 s} → 0` at infinity. -/
private theorem tendsto_decayWeight :
    Tendsto (fun s ↦ √s * exp (-(√2 * s))) atTop (𝓝 0) := by
  refine (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (1 / 2) √2 (by positivity)).congr' ?_
  filter_upwards with s
  rw [← Real.sqrt_eq_rpow, neg_mul]

/-- **Tail bound.** If `|g s| ≤ M √s e^{−√2 s}` on `[1, ∞)` and `g` is continuous there, then `g`
is integrable on `(r, ∞)` for `r ≥ 1` and `|∫_r^∞ g| ≤ 2 M √r e^{−√2 r}`. -/
private theorem integral_Ioi_decay {g : ℝ → ℝ} {M r : ℝ} (hM : 0 ≤ M) (hr : 1 ≤ r)
    (hc : ContinuousOn g (Ioi 0)) (hg : ∀ s, 1 ≤ s → |g s| ≤ M * (√s * exp (-(√2 * s)))) :
    IntegrableOn g (Ioi r) ∧ |∫ s in Ioi r, g s| ≤ 2 * M * (√r * exp (-(√2 * r))) := by
  have hr0 : 0 < r := one_pos.trans_le hr
  set G' : ℝ → ℝ := fun s ↦ exp (-(√2 * s)) * ((2 * √s)⁻¹ - √2 * √s) with hG'
  have hderiv : ∀ x ∈ Ioi r, HasDerivAt (fun s ↦ √s * exp (-(√2 * s))) (G' x) x :=
    fun x hx ↦ hasDerivAt_decayWeight (hr0.trans hx)
  have hcont : ContinuousWithinAt (fun s ↦ √s * exp (-(√2 * s))) (Ici r) r :=
    (hasDerivAt_decayWeight hr0).continuousAt.continuousWithinAt
  have hneg : ∀ x ∈ Ioi r, G' x ≤ 0 := fun x hx ↦ by
    have := decayWeight_le_neg_deriv (hr.trans (le_of_lt hx))
    have : 0 ≤ √x * exp (-(√2 * x)) := by positivity
    simp only [hG']
    linarith
  have hI : IntegrableOn G' (Ioi r) :=
    integrableOn_Ioi_deriv_of_nonpos hcont hderiv hneg tendsto_decayWeight
  have hval : ∫ s in Ioi r, G' s = 0 - √r * exp (-(√2 * r)) :=
    integral_Ioi_of_hasDerivAt_of_nonpos hcont hderiv hneg tendsto_decayWeight
  have hb : ∀ s ∈ Ioi r, ‖g s‖ ≤ 2 * M * -G' s := fun s hs ↦ by
    have h1 := hg s (hr.trans (le_of_lt hs))
    have h2 := decayWeight_le_neg_deriv (hr.trans (le_of_lt hs))
    rw [Real.norm_eq_abs]
    calc |g s| ≤ M * (√s * exp (-(√2 * s))) := h1
      _ ≤ M * (2 * -G' s) := by gcongr
      _ = 2 * M * -G' s := by ring
  have hbI : IntegrableOn (fun s ↦ 2 * M * -G' s) (Ioi r) := hI.neg.const_mul (2 * M)
  have hgI : IntegrableOn g (Ioi r) :=
    Integrable.mono' hbI ((hc.mono (Ioi_subset_Ioi hr0.le)).aestronglyMeasurable measurableSet_Ioi)
      ((ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall hb))
  refine ⟨hgI, ?_⟩
  rw [← Real.norm_eq_abs]
  calc ‖∫ s in Ioi r, g s‖ ≤ ∫ s in Ioi r, 2 * M * -G' s :=
        norm_integral_le_of_norm_le hbI ((ae_restrict_iff' measurableSet_Ioi).2
          (Eventually.of_forall hb))
    _ = 2 * M * (√r * exp (-(√2 * r))) := by
        rw [MeasureTheory.integral_const_mul, MeasureTheory.integral_neg, hval]; ring

/-! ### Integrals -/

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

/-! ### Algebra -/

/-- `r^{−1/2} e^x · √r e^{−x} = 1`. -/
private theorem envelope_mul {r : ℝ} (hr : 0 < r) (x : ℝ) :
    r ^ (-(1 / 2 : ℝ)) * exp x * (√r * exp (-x)) = 1 := by
  rw [Real.rpow_neg hr.le, ← Real.sqrt_eq_rpow]
  have := Real.sqrt_pos.2 hr
  rw [show (√r)⁻¹ * exp x * (√r * exp (-x)) = ((√r)⁻¹ * √r) * (exp x * exp (-x)) by ring,
    inv_mul_cancel₀ this.ne', ← exp_add, add_neg_cancel, exp_zero, one_mul]

/-- `s · s^{−1/2} = √s`. -/
private theorem mul_rpow_neg_half {s : ℝ} (hs : 0 < s) : s * s ^ (-(1 / 2 : ℝ)) = √s := by
  rw [Real.rpow_neg hs.le, ← Real.sqrt_eq_rpow, ← div_eq_mul_inv, Real.div_sqrt]

/-- `|−(z a) − y b| ≤ |z| |a| + |y| |b|`. -/
private theorem abs_combo_le (z a y b : ℝ) : |-(z * a) - y * b| ≤ |z| * |a| + |y| * |b| := by
  rw [show -(z * a) - y * b = -(z * a + y * b) by ring, abs_neg, ← abs_mul, ← abs_mul]
  exact abs_add_le _ _

/-- The integrand at infinity: `|W² s F Z| ≤ A C √s E` when `W² ≤ 1`, `|F| ≤ A`,
`0 < Z ≤ C s^{−1/2} E`. -/
private theorem abs_integrand_le {W F Z s A C E : ℝ} (hs : 0 < s) (hW : W ^ 2 ≤ 1)
    (hF : |F| ≤ A) (hZ0 : 0 < Z) (hZ : Z ≤ C * (s ^ (-(1 / 2 : ℝ)) * E)) :
    |W ^ 2 * s * F * Z| ≤ A * C * (√s * E) := by
  rw [abs_mul, abs_mul, abs_mul, abs_of_pos hZ0, abs_of_pos hs, abs_of_nonneg (sq_nonneg _)]
  have hA : 0 ≤ A := (abs_nonneg F).trans hF
  calc W ^ 2 * s * |F| * Z ≤ 1 * s * A * (C * (s ^ (-(1 / 2 : ℝ)) * E)) :=
        mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_right hW hs.le) hF (abs_nonneg F)
          (by positivity)) hZ hZ0.le (by positivity)
    _ = A * C * ((s * s ^ (-(1 / 2 : ℝ))) * E) := by ring
    _ = A * C * (√s * E) := by rw [mul_rpow_neg_half hs]

/-- **Paper (2.5), solved** (blueprint Z6; erratum E-3): there is `C`, depending only on `w`, such
that every `f` continuous on `(0, ∞)` with `|f| ≤ A/r` on `(0, 2]` and `|f| ≤ A` on `[2, ∞)` has a
solution `ψ` of `ψ'' + (1/r + 2w'/w) ψ' − 2w² ψ = f` on `(0, ∞)` with `|ψ|, |ψ'| ≤ C A`. -/
theorem IsVortexProfile.exists_modeZero_imag_solution (hw : IsVortexProfile w) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (f : ℝ → ℝ) (A : ℝ), ContinuousOn f (Ioi 0) →
      (∀ r ∈ Ioc (0 : ℝ) 2, |f r| ≤ A / r) → (∀ r, 2 ≤ r → |f r| ≤ A) →
      ∃ ψ ψ' : ℝ → ℝ, (∀ r ∈ Ioi (0 : ℝ), HasDerivAt ψ (ψ' r) r ∧
          HasDerivAt ψ' (f r + 2 * w r ^ 2 * ψ r - (r⁻¹ + 2 * (deriv w r / w r)) * ψ' r) r) ∧
        ∀ r ∈ Ioi (0 : ℝ), |ψ r| ≤ C * A ∧ |ψ' r| ≤ C * A := by
  obtain ⟨z₁, z₁', z₂, z₂', hz₁, hz₂, hpos, hW, C₀, hsm, hlg⟩ :=
    hw.exists_modeZero_fundamental_pair
  obtain ⟨_, Cw, -, hwb⟩ := hw.exists_bound_min
  have hC₀ : 0 ≤ C₀ := ((hpos 1 (mem_Ioi.mpr one_pos)).1.le).trans (hsm 1 ⟨one_pos, le_rfl⟩).1
  refine ⟨C₀ ^ 2 * (3 + 2 * Cw ^ 2), by positivity, fun f A hf h2 hinf ↦ ?_⟩
  have hA : 0 ≤ A := by simpa using (abs_nonneg (f 1)).trans (h2 1 ⟨one_pos, one_le_two⟩)
  have hAC : 0 ≤ A * C₀ := mul_nonneg hA hC₀
  -- `s |f| ≤ A` on `(0, 1]`, `|f| ≤ A` on `[1, ∞)`
  have hf0 : ∀ s ∈ Ioc (0 : ℝ) 1, s * |f s| ≤ A := fun s hs ↦ by
    have h := h2 s ⟨hs.1, hs.2.trans one_le_two⟩
    rw [le_div_iff₀ hs.1] at h
    linarith
  have hf1 : ∀ s, 1 ≤ s → |f s| ≤ A := by
    intro s hs
    rcases le_total s 2 with h | h
    · exact (h2 s ⟨one_pos.trans_le hs, h⟩).trans (div_le_self hA hs)
    · exact hinf s h
  have hw1 : ∀ s, 0 < s → w s ^ 2 ≤ 1 := fun s hs ↦ by
    have := hw.pos hs; have := hw.lt_one hs; nlinarith
  have hw0 : ∀ s ∈ Ioc (0 : ℝ) 1, w s ^ 2 ≤ Cw ^ 2 * s ^ 2 := fun s hs ↦ by
    have h := (hwb s hs.1).2
    rw [min_eq_left hs.2] at h
    rw [← mul_pow]
    exact pow_le_pow_left₀ (hw.pos hs.1).le h 2
  -- the integrands `g₁ = p f z₁`, `g₂ = p f z₂`
  obtain ⟨g₁, hg₁⟩ : ∃ g : ℝ → ℝ, g = fun s ↦ w s ^ 2 * s * f s * z₁ s := ⟨_, rfl⟩
  obtain ⟨g₂, hg₂⟩ : ∃ g : ℝ → ℝ, g = fun s ↦ w s ^ 2 * s * f s * z₂ s := ⟨_, rfl⟩
  have hcw : ContinuousOn w (Ioi 0) := fun x hx ↦ (hw.continuousAt hx).continuousWithinAt
  have hcz₁ : ContinuousOn z₁ (Ioi 0) := fun x hx ↦
    (hz₁ x hx).1.continuousAt.continuousWithinAt
  have hcz₂ : ContinuousOn z₂ (Ioi 0) := fun x hx ↦
    (hz₂ x hx).1.continuousAt.continuousWithinAt
  have hcg₁ : ContinuousOn g₁ (Ioi 0) := by
    rw [hg₁]; exact (((hcw.pow 2).mul continuousOn_id).mul hf).mul hcz₁
  have hcg₂ : ContinuousOn g₂ (Ioi 0) := by
    rw [hg₂]; exact (((hcw.pow 2).mul continuousOn_id).mul hf).mul hcz₂
  -- pointwise bounds near `0`
  have hg₁0 : ∀ s ∈ Ioc (0 : ℝ) 1, |g₁ s| ≤ A * C₀ * Cw ^ 2 * s ^ 2 := by
    intro s hs
    have hz := (hsm s hs).1
    have hz0 := (hpos s hs.1).1
    rw [hg₁, abs_mul, abs_mul, abs_mul, abs_of_pos hz0, abs_of_pos hs.1,
      abs_of_nonneg (sq_nonneg _)]
    calc w s ^ 2 * s * |f s| * z₁ s = w s ^ 2 * (s * |f s|) * z₁ s := by ring
      _ ≤ w s ^ 2 * A * C₀ :=
          mul_le_mul (mul_le_mul_of_nonneg_left (hf0 s hs) (sq_nonneg _)) hz hz0.le
            (mul_nonneg (sq_nonneg _) hA)
      _ ≤ Cw ^ 2 * s ^ 2 * A * C₀ :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hw0 s hs) hA) hC₀
      _ = A * C₀ * Cw ^ 2 * s ^ 2 := by ring
  have hg₂0 : ∀ s ∈ Ioc (0 : ℝ) 1, |g₂ s| ≤ A * C₀ * Cw ^ 2 := by
    intro s hs
    have hz := (hsm s hs).2.2.1
    have hz0 := (hpos s hs.1).2
    have hs0 := hs.1
    rw [hg₂, abs_mul, abs_mul, abs_mul, abs_of_pos hz0, abs_of_pos hs.1,
      abs_of_nonneg (sq_nonneg _)]
    calc w s ^ 2 * s * |f s| * z₂ s = w s ^ 2 * (s * |f s|) * z₂ s := by ring
      _ ≤ w s ^ 2 * A * (C₀ / s ^ 2) :=
          mul_le_mul (mul_le_mul_of_nonneg_left (hf0 s hs) (sq_nonneg _)) hz hz0.le
            (mul_nonneg (sq_nonneg _) hA)
      _ ≤ Cw ^ 2 * s ^ 2 * A * (C₀ / s ^ 2) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hw0 s hs) hA)
            (div_nonneg hC₀ (sq_nonneg _))
      _ = A * C₀ * Cw ^ 2 := by field_simp
  -- pointwise bounds at infinity
  have hg₁1 : ∀ s, 1 ≤ s → |g₁ s| ≤ A * C₀ * (√s * exp (√2 * s)) := fun s hs ↦ by
    have hs0 : 0 < s := one_pos.trans_le hs
    rw [hg₁]
    exact abs_integrand_le hs0 (hw1 s hs0) (hf1 s hs) (hpos s hs0).1 (hlg s hs).1
  have hg₂1 : ∀ s, 1 ≤ s → |g₂ s| ≤ A * C₀ * (√s * exp (-(√2 * s))) := fun s hs ↦ by
    have hs0 : 0 < s := one_pos.trans_le hs
    rw [hg₂]
    exact abs_integrand_le hs0 (hw1 s hs0) (hf1 s hs) (hpos s hs0).2 (hlg s hs).2.2.1
  -- integrability of `g₂` on `(r, ∞)`
  have hint1 : IntegrableOn g₂ (Ioi 1) := (integral_Ioi_decay hAC le_rfl hcg₂ hg₂1).1
  have hint : ∀ r, 0 < r → IntegrableOn g₂ (Ioi r) := by
    intro r hr
    rcases le_total r 1 with h | h
    · rw [← Ioc_union_Ioi_eq_Ioi h]
      exact ((hcg₂.mono fun x hx ↦ hr.trans_le hx.1).integrableOn_Icc.mono_set
        Ioc_subset_Icc_self).union hint1
    · exact hint1.mono_set (Ioi_subset_Ioi h)
  -- `a(r) = ∫_r^∞ g₂`, `b(r) = ∫₀^r g₁`
  obtain ⟨a, ha⟩ : ∃ a : ℝ → ℝ, a = fun r ↦ ∫ s in Ioi r, g₂ s := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b : ℝ → ℝ, b = fun r ↦ ∫ s in (0 : ℝ)..r, g₁ s := ⟨_, rfl⟩
  have hda : ∀ r, 0 < r → HasDerivAt a (-g₂ r) r := fun r hr ↦ by
    rw [ha]
    exact hasDerivAt_integral_Ioi (hint (r / 2) (half_pos hr))
      (hcg₂.mono (Ioi_subset_Ioi (half_pos hr).le)) (half_lt_self hr)
  have hg₁b : ∀ t ∈ Ioc (0 : ℝ) 1, |g₁ t| ≤ A * C₀ * Cw ^ 2 := fun t ht ↦ by
    have h := hg₁0 t ht
    have : t ^ 2 ≤ 1 := pow_le_one₀ ht.1.le ht.2
    have : 0 ≤ A * C₀ * Cw ^ 2 := by positivity
    nlinarith
  have hdb : ∀ r, 0 < r → HasDerivAt b (g₁ r) r := fun r hr ↦ by
    rw [hb]
    exact integral_hasDerivAt_right (intervalIntegrable_zero_of_bounded hcg₁ hg₁b hr)
      (hcg₁.stronglyMeasurableAtFilter isOpen_Ioi r hr) (hcg₁.continuousAt (Ioi_mem_nhds hr))
  -- bounds on `a`
  have haI : ∀ r, 1 ≤ r → |a r| ≤ 2 * (A * C₀) * (√r * exp (-(√2 * r))) := fun r hr ↦ by
    rw [ha]
    exact (integral_Ioi_decay hAC hr hcg₂ hg₂1).2
  have ha0 : ∀ r ∈ Ioc (0 : ℝ) 1, |a r| ≤ A * C₀ * (2 + Cw ^ 2) := by
    intro r hr
    have he : a r = a 1 + ∫ s in r..1, g₂ s := by
      rw [ha]
      simp only
      rw [integral_Ioi_eq_sub (hint r hr.1) hr.2]
      ring
    have h1 : |a 1| ≤ 2 * (A * C₀) := by
      have h := haI 1 le_rfl
      rw [Real.sqrt_one, one_mul, mul_one] at h
      have : exp (-√2) ≤ 1 := Real.exp_le_one_iff.mpr (by simp)
      nlinarith
    have h2 : |∫ s in r..1, g₂ s| ≤ A * C₀ * Cw ^ 2 := by
      have h := norm_integral_le_of_norm_le_const (a := r) (b := 1) (C := A * C₀ * Cw ^ 2)
        (f := g₂) fun x hx ↦ by
          rw [uIoc_of_le hr.2] at hx
          rw [Real.norm_eq_abs]
          exact hg₂0 x ⟨hr.1.trans hx.1, hx.2⟩
      rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hr.2)] at h
      have : 0 ≤ A * C₀ * Cw ^ 2 := by positivity
      nlinarith [hr.1]
    rw [he]
    calc |a 1 + ∫ s in r..1, g₂ s| ≤ |a 1| + |∫ s in r..1, g₂ s| := abs_add_le _ _
      _ ≤ 2 * (A * C₀) + A * C₀ * Cw ^ 2 := add_le_add h1 h2
      _ = A * C₀ * (2 + Cw ^ 2) := by ring
  -- bounds on `b`
  have hb0 : ∀ r ∈ Ioc (0 : ℝ) 1, |b r| ≤ A * C₀ * Cw ^ 2 * r ^ 3 := by
    intro r hr
    have h := norm_integral_le_of_norm_le_const (a := 0) (b := r)
      (C := A * C₀ * Cw ^ 2 * r ^ 2) (f := g₁) fun x hx ↦ by
        rw [uIoc_of_le hr.1.le] at hx
        rw [Real.norm_eq_abs]
        refine (hg₁0 x ⟨hx.1, hx.2.trans hr.2⟩).trans ?_
        have : x ^ 2 ≤ r ^ 2 := pow_le_pow_left₀ hx.1.le hx.2 2
        have : 0 ≤ A * C₀ * Cw ^ 2 := by positivity
        nlinarith
    rw [Real.norm_eq_abs, sub_zero, abs_of_pos hr.1] at h
    rw [hb]
    calc _ ≤ A * C₀ * Cw ^ 2 * r ^ 2 * r := h
      _ = A * C₀ * Cw ^ 2 * r ^ 3 := by ring
  have hbI : ∀ r, 1 ≤ r → |b r| ≤ A * C₀ * (Cw ^ 2 + 1) * (√r * exp (√2 * r)) := by
    intro r hr
    have hpos1 : ∀ x ∈ Icc (1 : ℝ) r, 0 < x := fun x hx ↦ one_pos.trans_le hx.1
    have h := image_norm_le_of_norm_deriv_right_le_deriv_boundary' (a := 1) (b := r)
      (f := b) (f' := g₁) (B := fun x ↦ A * C₀ * Cw ^ 2 + A * C₀ * (√x * exp (√2 * x)))
      (B' := fun x ↦ A * C₀ * (exp (√2 * x) * ((2 * √x)⁻¹ + √2 * √x)))
      (fun x hx ↦ (hdb x (hpos1 x hx)).continuousAt.continuousWithinAt)
      (fun x hx ↦ (hdb x (hpos1 x (Ico_subset_Icc_self hx))).hasDerivWithinAt) ?_
      (fun x hx ↦ ((hasDerivAt_growWeight (hpos1 x hx)).continuousAt.const_mul _
        |>.const_add _).continuousWithinAt)
      (fun x hx ↦ (((hasDerivAt_growWeight (hpos1 x (Ico_subset_Icc_self hx))).const_mul
        (A * C₀)).const_add _).hasDerivWithinAt) ?_ ⟨hr, le_rfl⟩
    · rw [Real.norm_eq_abs] at h
      refine h.trans ?_
      have h1 : 1 ≤ √r * exp (√2 * r) := by
        have := Real.one_le_sqrt.mpr hr
        have : 1 ≤ exp (√2 * r) := Real.one_le_exp (by positivity)
        nlinarith
      have : 0 ≤ A * C₀ * Cw ^ 2 := by positivity
      nlinarith
    · rw [Real.norm_eq_abs]
      have h := hb0 1 ⟨one_pos, le_rfl⟩
      rw [one_pow, mul_one] at h
      have : 0 ≤ A * C₀ * (√1 * exp (√2 * 1)) := by positivity
      linarith
    · intro x hx
      have hx0 := hpos1 x (Ico_subset_Icc_self hx)
      rw [Real.norm_eq_abs]
      refine (hg₁1 x hx.1).trans (mul_le_mul_of_nonneg_left ?_ hAC)
      have h2 : (1 : ℝ) ≤ √2 := Real.one_le_sqrt.mpr one_le_two
      have hi : 0 ≤ (2 * √x)⁻¹ := by positivity
      calc √x * exp (√2 * x) = exp (√2 * x) * (0 + 1 * √x) := by ring
        _ ≤ exp (√2 * x) * ((2 * √x)⁻¹ + √2 * √x) :=
            mul_le_mul_of_nonneg_left
              (add_le_add hi (mul_le_mul_of_nonneg_right h2 (Real.sqrt_nonneg x)))
              (exp_pos _).le
  -- the solution
  refine ⟨fun r ↦ -(z₁ r * a r) - z₂ r * b r, fun r ↦ -(z₁' r * a r) - z₂' r * b r,
    fun r hr ↦ ⟨?_, ?_⟩, fun r hr ↦ ?_⟩
  · refine (((hz₁ r hr).1.mul (hda r hr)).neg.sub ((hz₂ r hr).1.mul (hdb r hr))).congr_deriv ?_
    rw [hg₁, hg₂]
    ring
  · refine (((hz₁ r hr).2.mul (hda r hr)).neg.sub ((hz₂ r hr).2.mul (hdb r hr))).congr_deriv ?_
    rw [hg₁, hg₂]
    linear_combination f r * hW r hr
  · have hr0 : 0 < r := hr
    have hz₁0 := (hpos r hr).1
    have hz₂0 := (hpos r hr).2
    rcases le_total r 1 with h1 | h1
    · obtain ⟨b₁, b₁', b₂, b₂'⟩ := hsm r ⟨hr0, h1⟩
      have hA1 := ha0 r ⟨hr0, h1⟩
      have hB1 := hb0 r ⟨hr0, h1⟩
      have k₂ : (C₀ / r ^ 2) * (A * C₀ * Cw ^ 2 * r ^ 3) ≤ C₀ ^ 2 * Cw ^ 2 * A := by
        rw [show (C₀ / r ^ 2) * (A * C₀ * Cw ^ 2 * r ^ 3) = C₀ ^ 2 * Cw ^ 2 * A * r by
          field_simp]
        have : 0 ≤ C₀ ^ 2 * Cw ^ 2 * A := by positivity
        nlinarith
      have k₂' : (C₀ / r ^ 3) * (A * C₀ * Cw ^ 2 * r ^ 3) = C₀ ^ 2 * Cw ^ 2 * A := by
        field_simp
      have k₁ : C₀ * (A * C₀ * (2 + Cw ^ 2)) = C₀ ^ 2 * (2 + Cw ^ 2) * A := by ring
      have hCA : C₀ ^ 2 * (2 + Cw ^ 2) * A + C₀ ^ 2 * Cw ^ 2 * A ≤
          C₀ ^ 2 * (3 + 2 * Cw ^ 2) * A := by
        have : 0 ≤ C₀ ^ 2 * A := by positivity
        nlinarith
      constructor
      · refine (abs_combo_le _ _ _ _).trans (le_trans (add_le_add ?_ ?_) hCA)
        · rw [abs_of_pos hz₁0, ← k₁]
          exact mul_le_mul b₁ hA1 (abs_nonneg _) hC₀
        · rw [abs_of_pos hz₂0]
          exact (mul_le_mul b₂ hB1 (abs_nonneg _) (div_nonneg hC₀ (sq_nonneg _))).trans k₂
      · refine (abs_combo_le _ _ _ _).trans (le_trans (add_le_add ?_ ?_) hCA)
        · rw [← k₁]
          refine (mul_le_mul b₁' hA1 (abs_nonneg _) (mul_nonneg hC₀ hr0.le)).trans ?_
          have : 0 ≤ C₀ * (A * C₀ * (2 + Cw ^ 2)) := by positivity
          calc C₀ * r * (A * C₀ * (2 + Cw ^ 2)) = r * (C₀ * (A * C₀ * (2 + Cw ^ 2))) := by
                ring
            _ ≤ 1 * (C₀ * (A * C₀ * (2 + Cw ^ 2))) := by gcongr
            _ = _ := one_mul _
        · rw [← k₂']
          exact mul_le_mul b₂' hB1 (abs_nonneg _) (div_nonneg hC₀ (by positivity))
    · obtain ⟨b₁, b₁', b₂, b₂'⟩ := hlg r h1
      have hA1 := haI r h1
      have hB1 := hbI r h1
      have e₁ := envelope_mul hr0 (√2 * r)
      have e₂ := envelope_mul hr0 (-(√2 * r))
      rw [neg_neg] at e₂
      have k₁ : C₀ * (r ^ (-(1 / 2 : ℝ)) * exp (√2 * r)) *
          (2 * (A * C₀) * (√r * exp (-(√2 * r)))) = 2 * C₀ ^ 2 * A := by
        linear_combination (2 * C₀ ^ 2 * A) * e₁
      have k₂ : C₀ * (r ^ (-(1 / 2 : ℝ)) * exp (-(√2 * r))) *
          (A * C₀ * (Cw ^ 2 + 1) * (√r * exp (√2 * r))) = C₀ ^ 2 * (Cw ^ 2 + 1) * A := by
        linear_combination (C₀ ^ 2 * (Cw ^ 2 + 1) * A) * e₂
      have hCA : 2 * C₀ ^ 2 * A + C₀ ^ 2 * (Cw ^ 2 + 1) * A ≤
          C₀ ^ 2 * (3 + 2 * Cw ^ 2) * A := by
        have : 0 ≤ C₀ ^ 2 * A := by positivity
        nlinarith
      have hE₁ : 0 ≤ C₀ * (r ^ (-(1 / 2 : ℝ)) * exp (√2 * r)) := mul_nonneg hC₀ (by positivity)
      have hE₂ : 0 ≤ C₀ * (r ^ (-(1 / 2 : ℝ)) * exp (-(√2 * r))) :=
        mul_nonneg hC₀ (by positivity)
      constructor
      · refine (abs_combo_le _ _ _ _).trans (le_trans (add_le_add ?_ ?_) hCA)
        · rw [abs_of_pos hz₁0, ← k₁]
          exact mul_le_mul b₁ hA1 (abs_nonneg _) hE₁
        · rw [abs_of_pos hz₂0, ← k₂]
          exact mul_le_mul b₂ hB1 (abs_nonneg _) hE₂
      · refine (abs_combo_le _ _ _ _).trans (le_trans (add_le_add ?_ ?_) hCA)
        · rw [← k₁]
          exact mul_le_mul b₁' hA1 (abs_nonneg _) hE₁
        · rw [← k₂]
          exact mul_le_mul b₂' hB1 (abs_nonneg _) hE₂

end GLSolvability
