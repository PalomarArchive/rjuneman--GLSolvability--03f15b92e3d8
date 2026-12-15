/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
import GLSolvability.Infra.ModeOne.Basis
import GLSolvability.Infra.ModeSystem.Lagrange

/-!
# The representation formula in mode one

Node T7 of `BLUEPRINT.md` (Proposition 3.8 of the paper, and the particular solution (3.17)).
K4 gives the general solution of the inhomogeneous system by variation of parameters for any
antiderivatives `aᵢ' = w² r f·zᵢ`; here the antiderivatives of (3.17) are fixed,
`a₀ = ∫₀ʳ`, `a₁ = ∫₀ʳ`, `a₂ = ∫₀ʳ`, `a₃ = −∫ᵣ^∞`, and shown to be antiderivatives for every
forcing `f` with `‖f‖ ≤ A/r` on `(0, 2]` and `‖f‖ ≤ A` on `[2, ∞)` (the bounds of G4).

## Main results

* `GLSolvability.modeOneCoeff`: the coefficients of (3.17).
* `GLSolvability.IsModeOneBasis.integrableOn_Ioc_modeOne`,
  `GLSolvability.IsModeOneBasis.integrableOn_Ioi_modeOne_three`: integrability of the
  integrands.
* `GLSolvability.IsModeOneBasis.hasDerivAt_modeOneCoeff`
* `GLSolvability.IsVortexProfile.mode_one_representation`
-/

open Set Real MeasureTheory Filter Topology

namespace GLSolvability

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

variable {w : ℝ → ℝ}

/-- The coefficients of the particular solution (3.17) of the paper for the basis `z` and the
forcing `f`: `∫₀ʳ w² s f·zᵢ ds` for `i = 0, 1, 2` and `−∫ᵣ^∞ w² s f·z₃ ds`. -/
noncomputable def modeOneCoeff (w : ℝ → ℝ) (z : Fin 4 → ℝ → ℝ²) (f : ℝ → ℝ²) (i : Fin 4)
    (r : ℝ) : ℝ :=
  if i = 3 then -∫ s in Ioi r, w s ^ 2 * s * inner ℝ (f s) (z i s)
  else ∫ s in Ioc 0 r, w s ^ 2 * s * inner ℝ (f s) (z i s)

/-- Copy of the private `integral_Ioi_eq_sub` of `Infra/ModeZero/Green.lean`. -/
private theorem integral_Ioi_eq_sub {f : ℝ → ℝ} {a ρ : ℝ} (hf : IntegrableOn f (Ioi a))
    (h : a ≤ ρ) : ∫ s in Ioi ρ, f s = (∫ s in Ioi a, f s) - ∫ s in a..ρ, f s := by
  rw [intervalIntegral.integral_of_le h, ← Ioc_union_Ioi_eq_Ioi h,
    setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi
      (hf.mono_set Ioc_subset_Ioi_self) (hf.mono_set (Ioi_subset_Ioi h))]
  ring

/-- Copy of the private `hasDerivAt_integral_Ioi` of `Infra/ModeZero/Green.lean`. -/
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

/-! ### The integrands -/

/-- The integrands `w² s f·zᵢ` are continuous on `(0, ∞)`. -/
private theorem continuousOn_integrand (hw : IsVortexProfile w) {z z' : Fin 4 → ℝ → ℝ²}
    (hz : IsModeOneBasis w z z') {f : ℝ → ℝ²} (hf : ContinuousOn f (Ioi 0)) (i : Fin 4) :
    ContinuousOn (fun s ↦ w s ^ 2 * s * inner ℝ (f s) (z i s)) (Ioi 0) := by
  have hcw : ContinuousOn w (Ioi 0) := fun x hx ↦ (hw.continuousAt hx).continuousWithinAt
  have hcz : ContinuousOn (z i) (Ioi 0) := fun x hx ↦
    (hz.1 i x hx).1.continuousAt.continuousWithinAt
  exact ((hcw.pow 2).mul continuousOn_id).mul (hf.inner hcz)

/-- Near the origin the integrands `w² s f·zᵢ`, `i = 0, 1, 2`, are bounded (`w ≤ K r`, the
envelopes at `0`, `‖f‖ ≤ A/r`). -/
private theorem exists_bound_integrand_origin (hw : IsVortexProfile w) {z z' : Fin 4 → ℝ → ℝ²}
    (hz : IsModeOneBasis w z z') {f : ℝ → ℝ²} {A : ℝ}
    (hf₀ : ∀ r ∈ Ioc (0 : ℝ) 2, ‖f r‖ ≤ A / r) :
    ∃ M : ℝ, ∀ i : Fin 4, i ≠ 3 → ∀ s ∈ Ioc (0 : ℝ) (1 / 2),
      |w s ^ 2 * s * inner ℝ (f s) (z i s)| ≤ M := by
  obtain ⟨-, -, -, -, C, hC0, hCi⟩ := hz
  have hC : 0 ≤ C := by
    have := (hCi 1 (by norm_num)).1.1
    simpa using (abs_nonneg _).trans this
  obtain ⟨_, K, -, hwK⟩ := hw.exists_bound_min
  have hA : 0 ≤ A := by
    simpa using (norm_nonneg (f 1)).trans (hf₀ 1 ⟨one_pos, one_le_two⟩)
  refine ⟨K ^ 2 * A * C, fun i hi s hs ↦ ?_⟩
  have hs0 := hs.1
  have hs1 : s ≤ 1 := by linarith [hs.2]
  have hwK2 : w s ^ 2 ≤ K ^ 2 * s ^ 2 := by
    have := (hwK s hs0).2
    rw [min_eq_left hs1] at this
    rw [← mul_pow]; exact pow_le_pow_left₀ (hw.pos hs0).le this 2
  have hsf : s * ‖f s‖ ≤ A := by
    have := hf₀ s ⟨hs0, by linarith [hs.2]⟩
    rw [le_div_iff₀ hs0] at this
    linarith
  have hsz : s ^ 2 * ‖z i s‖ ≤ C := by
    obtain ⟨⟨a1, -⟩, ⟨b1, -⟩, ⟨c1, -⟩, -⟩ := hC0 s hs
    fin_cases i
    · calc s ^ 2 * ‖z 0 s‖ ≤ s ^ 2 * (C / s) := by gcongr
        _ = C * s := by field_simp
        _ ≤ C := mul_le_of_le_one_right hC hs1
    · have hlog : |log s| * s ≤ 1 := by
        have := Real.abs_log_mul_self_lt s hs0 hs1
        rw [abs_mul, abs_of_pos hs0] at this
        exact this.le
      calc s ^ 2 * ‖z 1 s‖ ≤ s ^ 2 * (C * |log s| / s) := by gcongr
        _ = C * (|log s| * s) := by field_simp
        _ ≤ C := mul_le_of_le_one_right hC hlog
    · calc s ^ 2 * ‖z 2 s‖ ≤ s ^ 2 * (C * s) := by gcongr
        _ = C * s ^ 3 := by ring
        _ ≤ C := mul_le_of_le_one_right hC (pow_le_one₀ hs0.le hs1)
    · exact absurd rfl hi
  rw [abs_mul, abs_mul, abs_of_nonneg (sq_nonneg _), abs_of_pos hs0]
  calc w s ^ 2 * s * |inner ℝ (f s) (z i s)| ≤ K ^ 2 * s ^ 2 * s * (‖f s‖ * ‖z i s‖) :=
        mul_le_mul (mul_le_mul_of_nonneg_right hwK2 hs0.le) (abs_real_inner_le_norm _ _)
          (abs_nonneg _) (by positivity)
    _ = K ^ 2 * (s * ‖f s‖) * (s ^ 2 * ‖z i s‖) := by ring
    _ ≤ K ^ 2 * A * C :=
        mul_le_mul (mul_le_mul_of_nonneg_left hsf (sq_nonneg _)) hsz (by positivity)
          (mul_nonneg (sq_nonneg _) hA)

/-- Blueprint T7: for a matched mode-one basis and a continuous forcing `f` with `‖f‖ ≤ A/r` on
`(0, 2]`, the integrands `w² s f·zᵢ` of the coefficients `i = 0, 1, 2` are integrable on
`(0, r]`. -/
theorem IsModeOneBasis.integrableOn_Ioc_modeOne (hw : IsVortexProfile w)
    {z z' : Fin 4 → ℝ → ℝ²} (hz : IsModeOneBasis w z z') {f : ℝ → ℝ²} {A : ℝ}
    (hf : ContinuousOn f (Ioi 0)) (hf₀ : ∀ r ∈ Ioc (0 : ℝ) 2, ‖f r‖ ≤ A / r) {i : Fin 4}
    (hi : i ≠ 3) (r : ℝ) :
    IntegrableOn (fun s ↦ w s ^ 2 * s * inner ℝ (f s) (z i s)) (Ioc 0 r) := by
  obtain ⟨M, hM⟩ := exists_bound_integrand_origin hw hz hf₀
  have hc := continuousOn_integrand hw hz hf i
  have h1 : IntegrableOn (fun s ↦ w s ^ 2 * s * inner ℝ (f s) (z i s)) (Ioc 0 (1 / 2)) := by
    refine ⟨(hc.mono Ioc_subset_Ioi_self).aestronglyMeasurable measurableSet_Ioc, ?_⟩
    refine HasFiniteIntegral.restrict_of_bounded M measure_Ioc_lt_top ?_
    exact ae_restrict_of_forall_mem measurableSet_Ioc fun t ht ↦ by
      simpa [Real.norm_eq_abs] using hM i hi t ht
  have h2 : IntegrableOn (fun s ↦ w s ^ 2 * s * inner ℝ (f s) (z i s))
      (Icc (1 / 2) (max r (1 / 2))) :=
    (hc.mono fun t ht ↦ (by norm_num : (0 : ℝ) < 1 / 2).trans_le ht.1).integrableOn_Icc
  refine (h1.union h2).mono_set fun t ht ↦ ?_
  rcases le_or_gt t (1 / 2) with h | h
  · exact Or.inl ⟨ht.1, h⟩
  · exact Or.inr ⟨h.le, ht.2.trans (le_max_left _ _)⟩

/-- Blueprint T7: for a matched mode-one basis and a continuous forcing `f` with `‖f‖ ≤ A` on
`[2, ∞)`, the integrand `w² s f·z₃` of the coefficient `3` is integrable on `(r, ∞)`, `r > 0`. -/
theorem IsModeOneBasis.integrableOn_Ioi_modeOne_three (hw : IsVortexProfile w)
    {z z' : Fin 4 → ℝ → ℝ²} (hz : IsModeOneBasis w z z') {f : ℝ → ℝ²} {A : ℝ}
    (hf : ContinuousOn f (Ioi 0)) (hf₁ : ∀ r, 2 ≤ r → ‖f r‖ ≤ A) {r : ℝ} (hr : 0 < r) :
    IntegrableOn (fun s ↦ w s ^ 2 * s * inner ℝ (f s) (z 3 s)) (Ioi r) := by
  have hc := continuousOn_integrand hw hz hf 3
  obtain ⟨-, -, -, -, C, -, hCi⟩ := hz
  have hC : 0 ≤ C := by
    have := (hCi 1 (by norm_num)).1.1
    simpa using (abs_nonneg _).trans this
  have hb : ∀ s ∈ Ioi (2 : ℝ),
      ‖w s ^ 2 * s * inner ℝ (f s) (z 3 s)‖ ≤ 2 * A * C * exp (-(√2 - 1) * s) := by
    intro s hs
    have hs2 : (2 : ℝ) ≤ s := le_of_lt hs
    have hs0 : 0 < s := by linarith
    have hs1 : (1 : ℝ) ≤ s := by linarith
    obtain ⟨-, -, -, d1, d2, -, -⟩ := hCi s (by linarith)
    have hF := hf₁ s hs2
    have hA : 0 ≤ A := (norm_nonneg _).trans hF
    have hw1 : w s ^ 2 ≤ 1 := by
      have := hw.pos hs0; have := hw.lt_one hs0; nlinarith
    set E := exp (-(√2 * s)) with hE
    have hE0 : 0 ≤ E := (exp_pos _).le
    have hrp : ∀ a : ℝ, 0 ≤ a → C * (s ^ (-a) * E) ≤ C * E := fun a ha ↦ by
      have : s ^ (-a) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hs1 (by linarith)
      gcongr
      exact mul_le_of_le_one_left hE0 this
    have e0 : |z 3 s 0| ≤ C * E := d1.trans (hrp _ (by norm_num))
    have e1 : |z 3 s 1| ≤ C * E := d2.trans (hrp _ (by norm_num))
    have f0 : |f s 0| ≤ A := by
      have := PiLp.norm_apply_le (f s) 0
      rw [Real.norm_eq_abs] at this
      exact this.trans hF
    have f1 : |f s 1| ≤ A := by
      have := PiLp.norm_apply_le (f s) 1
      rw [Real.norm_eq_abs] at this
      exact this.trans hF
    have hin : |inner ℝ (f s) (z 3 s)| ≤ 2 * A * (C * E) := by
      have h : inner ℝ (f s) (z 3 s) = f s 0 * z 3 s 0 + f s 1 * z 3 s 1 := by
        simp only [PiLp.inner_apply, Fin.sum_univ_two, RCLike.inner_apply, conj_trivial]
        ring
      rw [h]
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_mul]
      have := mul_le_mul f0 e0 (abs_nonneg _) hA
      have := mul_le_mul f1 e1 (abs_nonneg _) hA
      linarith
    have hsE : s * E ≤ exp (-(√2 - 1) * s) := by
      have h1 : s ≤ exp s := by linarith [Real.add_one_le_exp s]
      calc s * E ≤ exp s * E := mul_le_mul_of_nonneg_right h1 hE0
        _ = exp (-(√2 - 1) * s) := by rw [hE, ← Real.exp_add]; ring_nf
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (sq_nonneg _), abs_of_pos hs0]
    calc w s ^ 2 * s * |inner ℝ (f s) (z 3 s)| ≤ 1 * s * (2 * A * (C * E)) :=
          mul_le_mul (mul_le_mul_of_nonneg_right hw1 hs0.le) hin (abs_nonneg _) (by positivity)
      _ = 2 * A * C * (s * E) := by ring
      _ ≤ 2 * A * C * exp (-(√2 - 1) * s) :=
          mul_le_mul_of_nonneg_left hsE (by positivity)
  have h2 : IntegrableOn (fun s ↦ w s ^ 2 * s * inner ℝ (f s) (z 3 s)) (Ioi 2) := by
    have hI : IntegrableOn (fun s ↦ 2 * A * C * exp (-(√2 - 1) * s)) (Ioi 2) :=
      (exp_neg_integrableOn_Ioi 2 (by
        have : (1 : ℝ) < √2 := by
          rw [Real.lt_sqrt (by norm_num)]; norm_num
        linarith)).const_mul _
    exact Integrable.mono' hI
      ((hc.mono (Ioi_subset_Ioi (by norm_num))).aestronglyMeasurable measurableSet_Ioi)
      ((ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall hb))
  have h1 : IntegrableOn (fun s ↦ w s ^ 2 * s * inner ℝ (f s) (z 3 s)) (Icc r 2) :=
    (hc.mono fun t ht ↦ hr.trans_le ht.1).integrableOn_Icc
  refine (h1.union h2).mono_set fun t ht ↦ ?_
  rcases le_or_gt t 2 with h | h
  · exact Or.inl ⟨le_of_lt ht, h⟩
  · exact Or.inr h

/-- Blueprint T7: for a matched mode-one basis and a continuous forcing `f` with `‖f‖ ≤ A/r` on
`(0, 2]` and `‖f‖ ≤ A` on `[2, ∞)`, the coefficients `modeOneCoeff` are antiderivatives of
`w² r f·zᵢ` on `(0, ∞)` (the integrals converge). -/
theorem IsModeOneBasis.hasDerivAt_modeOneCoeff (hw : IsVortexProfile w)
    {z z' : Fin 4 → ℝ → ℝ²} (hz : IsModeOneBasis w z z') {f : ℝ → ℝ²} {A : ℝ}
    (hf : ContinuousOn f (Ioi 0)) (hf₀ : ∀ r ∈ Ioc (0 : ℝ) 2, ‖f r‖ ≤ A / r)
    (hf₁ : ∀ r, 2 ≤ r → ‖f r‖ ≤ A) (i : Fin 4) {r : ℝ} (hr : 0 < r) :
    HasDerivAt (modeOneCoeff w z f i) (w r ^ 2 * r * inner ℝ (f r) (z i r)) r := by
  have hc := continuousOn_integrand hw hz hf i
  by_cases hi : i = 3
  · subst hi
    have hI := IsModeOneBasis.integrableOn_Ioi_modeOne_three hw hz hf hf₁ (half_pos hr)
    have hd := (hasDerivAt_integral_Ioi hI (hc.mono (Ioi_subset_Ioi (half_pos hr).le))
      (half_lt_self hr)).neg
    rw [neg_neg] at hd
    refine hd.congr_of_eventuallyEq (Eventually.of_forall fun ρ ↦ ?_)
    simp [modeOneCoeff]
  · have hii : IntervalIntegrable (fun s ↦ w s ^ 2 * s * inner ℝ (f s) (z i s)) volume 0 r :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le hr.le).2
        (IsModeOneBasis.integrableOn_Ioc_modeOne hw hz hf hf₀ hi r)
    have hd := intervalIntegral.integral_hasDerivAt_right hii
      (hc.stronglyMeasurableAtFilter isOpen_Ioi r hr) (hc.continuousAt (Ioi_mem_nhds hr))
    refine hd.congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds hr] with ρ hρ
    simp only [modeOneCoeff, hi, if_false]
    rw [intervalIntegral.integral_of_le (le_of_lt hρ)]

/-- **Paper Proposition 3.8** (blueprint T7), with the particular solution (3.17): for a matched
mode-one basis symplectic at `1` and a forcing as in `hasDerivAt_modeOneCoeff`, the combination
`variationOfParameters z (modeOneCoeff w z f)` solves the inhomogeneous mode-one system on
`(0, ∞)`. -/
theorem IsVortexProfile.mode_one_representation (hw : IsVortexProfile w)
    {z z' : Fin 4 → ℝ → ℝ²} (hz : IsModeOneBasis w z z') (hs : IsSymplecticBasis w z z' 1)
    {f : ℝ → ℝ²} {A : ℝ} (hf : ContinuousOn f (Ioi 0))
    (hf₀ : ∀ r ∈ Ioc (0 : ℝ) 2, ‖f r‖ ≤ A / r) (hf₁ : ∀ r, 2 ≤ r → ‖f r‖ ≤ A) :
    IsModeSolution w 1 1 (Ioi 0) f (variationOfParameters z (modeOneCoeff w z f))
      (variationOfParameters z' (modeOneCoeff w z f)) := by
  exact hw.isModeSolution_variationOfParameters isOpen_Ioi ordConnected_Ioi subset_rfl hz.1
    (by norm_num : (1 : ℝ) ∈ Ioi 0) hs
    fun i r hr ↦ IsModeOneBasis.hasDerivAt_modeOneCoeff hw hz hf hf₀ hf₁ i hr

end GLSolvability
