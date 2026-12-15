/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
import GLSolvability.Infra.HigherModes.Basis
import GLSolvability.Infra.ModeSystem.Lagrange

/-!
# The representation formula in the higher modes

Node H6 of `BLUEPRINT.md` (Proposition 4.8 of the paper, and the particular solution (4.16)), as
T7 for mode one. K4 gives the general solution by variation of parameters for any antiderivatives
`aᵢ' = w² r f·zᵢ`; here the antiderivatives of (4.16) are fixed, `a₀ = −∫ᵣ^∞`, `a₁ = ∫₀ʳ`,
`a₂ = ∫₀ʳ`, `a₃ = −∫ᵣ^∞`, and shown to be antiderivatives for every forcing `f` with `‖f‖ ≤ A/r`
on `(0, 2]` and `|f₁| ≤ A/r²`, `|f₂| ≤ A` on `[2, ∞)` (the bounds of G4; at `k = 2` the
componentwise bound is needed for `a₀` to converge).

## Main results

* `GLSolvability.highModeCoeff`: the coefficients of (4.16).
* `GLSolvability.IsHighModeBasis.integrableOn_Ioc_highMode`,
  `GLSolvability.IsHighModeBasis.integrableOn_Ioi_highMode`: integrability of the integrands.
* `GLSolvability.IsHighModeBasis.hasDerivAt_highModeCoeff`
* `GLSolvability.IsVortexProfile.higher_mode_representation`
-/

open Set Real MeasureTheory Filter Topology

namespace GLSolvability

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

variable {w : ℝ → ℝ} {k : ℕ}

/-- The coefficients of the particular solution (4.16) of the paper for the basis `z` and the
forcing `f`: `−∫ᵣ^∞ w² s f·zᵢ ds` for `i = 0, 3` and `∫₀ʳ w² s f·zᵢ ds` for `i = 1, 2`. -/
noncomputable def highModeCoeff (w : ℝ → ℝ) (z : Fin 4 → ℝ → ℝ²) (f : ℝ → ℝ²) (i : Fin 4)
    (r : ℝ) : ℝ :=
  if i = 0 ∨ i = 3 then -∫ s in Ioi r, w s ^ 2 * s * inner ℝ (f s) (z i s)
  else ∫ s in Ioc 0 r, w s ^ 2 * s * inner ℝ (f s) (z i s)

/-! ### Copies of private helpers -/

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

/-- Copy (T6 `Infra/ModeOne/Symplectic.lean`): `|u·v| ≤ |u₀| |v₀| + |u₁| |v₁|`. -/
private theorem abs_inner_le_comp (u v : ℝ²) :
    |inner ℝ u v| ≤ |u 0| * |v 0| + |u 1| * |v 1| := by
  have h : inner ℝ u v = u 0 * v 0 + u 1 * v 1 := by
    simp only [PiLp.inner_apply, Fin.sum_univ_two, RCLike.inner_apply, conj_trivial]
    ring
  rw [h, ← abs_mul, ← abs_mul]
  exact abs_add_le _ _

/-! ### The integrands -/

/-- The integrands `w² s f·zᵢ` are continuous on `(0, ∞)`. -/
private theorem continuousOn_integrand (hw : IsVortexProfile w) {z z' : Fin 4 → ℝ → ℝ²}
    (hz : IsHighModeBasis w k z z') {f : ℝ → ℝ²} (hf : ContinuousOn f (Ioi 0)) (i : Fin 4) :
    ContinuousOn (fun s ↦ w s ^ 2 * s * inner ℝ (f s) (z i s)) (Ioi 0) := by
  have hcw : ContinuousOn w (Ioi 0) := fun x hx ↦ (hw.continuousAt hx).continuousWithinAt
  have hcz : ContinuousOn (z i) (Ioi 0) := fun x hx ↦
    (hz.1 i x hx).1.continuousAt.continuousWithinAt
  exact ((hcw.pow 2).mul continuousOn_id).mul (hf.inner hcz)

/-- A continuous function on `(0, ∞)` dominated on `(2, ∞)` by an integrable function is
integrable on `(r, ∞)`, `r > 0`. -/
private theorem integrableOn_Ioi_of_bound {g G : ℝ → ℝ} {r : ℝ} (hr : 0 < r)
    (hc : ContinuousOn g (Ioi 0)) (hG : IntegrableOn G (Ioi 2))
    (hb : ∀ s ∈ Ioi (2 : ℝ), ‖g s‖ ≤ G s) : IntegrableOn g (Ioi r) := by
  have h2 : IntegrableOn g (Ioi 2) :=
    Integrable.mono' hG
      ((hc.mono (Ioi_subset_Ioi (by norm_num))).aestronglyMeasurable measurableSet_Ioi)
      ((ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall hb))
  have h1 : IntegrableOn g (Icc r 2) := (hc.mono fun t ht ↦ hr.trans_le ht.1).integrableOn_Icc
  refine (h1.union h2).mono_set fun t ht ↦ ?_
  rcases le_or_gt t 2 with h | h
  · exact Or.inl ⟨le_of_lt ht, h⟩
  · exact Or.inr h

/-- Blueprint H6: for `k ≥ 2`, a matched higher-mode basis and a continuous forcing `f` with
`‖f‖ ≤ A/r` on `(0, 2]`, the integrands `w² s f·zᵢ` of the coefficients `i = 1, 2` are
integrable on `(0, r]`. -/
theorem IsHighModeBasis.integrableOn_Ioc_highMode (hw : IsVortexProfile w) (hk : 2 ≤ k)
    {z z' : Fin 4 → ℝ → ℝ²} (hz : IsHighModeBasis w k z z') {f : ℝ → ℝ²} {A : ℝ}
    (hf : ContinuousOn f (Ioi 0)) (hf₀ : ∀ r ∈ Ioc (0 : ℝ) 2, ‖f r‖ ≤ A / r) {i : Fin 4}
    (hi : i = 1 ∨ i = 2) (r : ℝ) :
    IntegrableOn (fun s ↦ w s ^ 2 * s * inner ℝ (f s) (z i s)) (Ioc 0 r) := by
  have hc := continuousOn_integrand hw hz hf i
  obtain ⟨-, -, C, hC0, hCi⟩ := hz
  have hC : 0 ≤ C := by
    have := (hCi 1 (by norm_num)).1.1
    simpa using (abs_nonneg _).trans this
  obtain ⟨_, K, -, hwK⟩ := hw.exists_bound_min
  have hA : 0 ≤ A := by
    simpa using (norm_nonneg (f 1)).trans (hf₀ 1 ⟨one_pos, one_le_two⟩)
  -- `|w² s f·zᵢ| ≤ K² (s ‖f‖) (s² ‖zᵢ‖) ≤ K² A C` on `(0, 1/2]`
  have hM : ∀ s ∈ Ioc (0 : ℝ) (1 / 2), ‖w s ^ 2 * s * inner ℝ (f s) (z i s)‖ ≤ K ^ 2 * A * C := by
    intro s hs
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
    have hz' : ‖z i s‖ ≤ C := by
      obtain ⟨-, ⟨b1, -⟩, ⟨c1, -⟩, -⟩ := hC0 s hs
      rcases hi with rfl | rfl
      · exact b1.trans (mul_le_of_le_one_right hC (zpow_le_one₀ hs0 hs1 (by omega)))
      · exact c1.trans (mul_le_of_le_one_right hC (zpow_le_one₀ hs0 hs1 (by omega)))
    have hsz : s ^ 2 * ‖z i s‖ ≤ C :=
      (mul_le_mul (pow_le_one₀ hs0.le hs1) hz' (norm_nonneg _) zero_le_one).trans_eq (one_mul C)
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (sq_nonneg _), abs_of_pos hs0]
    calc w s ^ 2 * s * |inner ℝ (f s) (z i s)| ≤ K ^ 2 * s ^ 2 * s * (‖f s‖ * ‖z i s‖) :=
          mul_le_mul (mul_le_mul_of_nonneg_right hwK2 hs0.le) (abs_real_inner_le_norm _ _)
            (abs_nonneg _) (by positivity)
      _ = K ^ 2 * (s * ‖f s‖) * (s ^ 2 * ‖z i s‖) := by ring
      _ ≤ K ^ 2 * A * C :=
          mul_le_mul (mul_le_mul_of_nonneg_left hsf (sq_nonneg _)) hsz (by positivity)
            (mul_nonneg (sq_nonneg _) hA)
  have h1 : IntegrableOn (fun s ↦ w s ^ 2 * s * inner ℝ (f s) (z i s)) (Ioc 0 (1 / 2)) := by
    refine ⟨(hc.mono Ioc_subset_Ioi_self).aestronglyMeasurable measurableSet_Ioc, ?_⟩
    refine HasFiniteIntegral.restrict_of_bounded (K ^ 2 * A * C) measure_Ioc_lt_top ?_
    exact ae_restrict_of_forall_mem measurableSet_Ioc hM
  have h2 : IntegrableOn (fun s ↦ w s ^ 2 * s * inner ℝ (f s) (z i s))
      (Icc (1 / 2) (max r (1 / 2))) :=
    (hc.mono fun t ht ↦ (by norm_num : (0 : ℝ) < 1 / 2).trans_le ht.1).integrableOn_Icc
  refine (h1.union h2).mono_set fun t ht ↦ ?_
  rcases le_or_gt t (1 / 2) with h | h
  · exact Or.inl ⟨ht.1, h⟩
  · exact Or.inr ⟨h.le, ht.2.trans (le_max_left _ _)⟩

/-- Blueprint H6: for `k ≥ 2`, a matched higher-mode basis and a continuous forcing `f` with
`|f₁| ≤ A/r²`, `|f₂| ≤ A` on `[2, ∞)`, the integrands `w² s f·zᵢ` of the coefficients `i = 0, 3`
are integrable on `(r, ∞)`, `r > 0`. -/
theorem IsHighModeBasis.integrableOn_Ioi_highMode (hw : IsVortexProfile w) (hk : 2 ≤ k)
    {z z' : Fin 4 → ℝ → ℝ²} (hz : IsHighModeBasis w k z z') {f : ℝ → ℝ²} {A : ℝ}
    (hf : ContinuousOn f (Ioi 0))
    (hf₁ : ∀ r, 2 ≤ r → |f r 0| ≤ A / r ^ 2 ∧ |f r 1| ≤ A) {i : Fin 4} (hi : i = 0 ∨ i = 3)
    {r : ℝ} (hr : 0 < r) :
    IntegrableOn (fun s ↦ w s ^ 2 * s * inner ℝ (f s) (z i s)) (Ioi r) := by
  have hc := continuousOn_integrand hw hz hf i
  obtain ⟨-, -, C, -, hCi⟩ := hz
  have hC : 0 ≤ C := by
    have := (hCi 1 (by norm_num)).1.1
    simpa using (abs_nonneg _).trans this
  -- common facts on `(2, ∞)`: `w² ≤ 1`, `A ≥ 0`, `|f₁| ≤ A/s²`, `|f₂| ≤ A`
  have hbase : ∀ s ∈ Ioi (2 : ℝ), 0 < s ∧ 1 ≤ s ∧ w s ^ 2 ≤ 1 ∧ 0 ≤ A ∧
      |f s 0| ≤ A / s ^ 2 ∧ |f s 1| ≤ A := by
    intro s hs
    have hs0 : 0 < s := by linarith [mem_Ioi.1 hs]
    obtain ⟨f0, f1⟩ := hf₁ s (le_of_lt hs)
    have hw1 : w s ^ 2 ≤ 1 := by
      have := hw.pos hs0; have := hw.lt_one hs0; nlinarith
    exact ⟨hs0, by linarith [mem_Ioi.1 hs], hw1, (abs_nonneg _).trans f1, f0, f1⟩
  rcases hi with rfl | rfl
  · -- `|w² s f·z₀| ≤ s (A/s² · C s⁻² + A · C s⁻⁴) = 2 A C s⁻³` (here `k ≥ 2` is used)
    refine integrableOn_Ioi_of_bound hr hc
      ((integrableOn_Ioi_rpow_of_lt (by norm_num : (-3 : ℝ) < -1) (by norm_num : (0 : ℝ) < 2)
        ).const_mul (2 * A * C)) fun s hs ↦ ?_
    obtain ⟨hs0, hs1, hw1, hA, f0, f1⟩ := hbase s hs
    obtain ⟨⟨a1, a2, -, -⟩, -⟩ := hCi s (by linarith)
    have a1' : |z 0 s 0| ≤ C * s ^ (-2 : ℤ) :=
      a1.trans (mul_le_mul_of_nonneg_left (zpow_le_zpow_right₀ hs1 (by omega)) hC)
    have a2' : |z 0 s 1| ≤ C * s ^ (-4 : ℤ) :=
      a2.trans (mul_le_mul_of_nonneg_left (zpow_le_zpow_right₀ hs1 (by omega)) hC)
    have hin : |inner ℝ (f s) (z 0 s)| ≤ A / s ^ 2 * (C * s ^ (-2 : ℤ)) + A * (C * s ^ (-4 : ℤ)) :=
      (abs_inner_le_comp _ _).trans (add_le_add
        (mul_le_mul f0 a1' (abs_nonneg _) (by positivity))
        (mul_le_mul f1 a2' (abs_nonneg _) hA))
    have e : s * (A / s ^ 2 * (C * s ^ (-2 : ℤ)) + A * (C * s ^ (-4 : ℤ))) =
        2 * A * C * s ^ (-3 : ℝ) := by
      rw [show (-3 : ℝ) = ((-3 : ℤ) : ℝ) by norm_num, Real.rpow_intCast]
      simp only [zpow_neg, zpow_ofNat]
      field_simp
      ring
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (sq_nonneg _), abs_of_pos hs0, ← e]
    calc w s ^ 2 * s * |inner ℝ (f s) (z 0 s)|
        ≤ 1 * s * (A / s ^ 2 * (C * s ^ (-2 : ℤ)) + A * (C * s ^ (-4 : ℤ))) :=
          mul_le_mul (mul_le_mul_of_nonneg_right hw1 hs0.le) hin (abs_nonneg _) (by positivity)
      _ = _ := by ring
  · -- `|w² s f·z₃| ≤ 2 A C s e^{−√2 s} ≤ 2 A C e^{−(√2−1) s}`
    refine integrableOn_Ioi_of_bound hr hc
      ((exp_neg_integrableOn_Ioi 2 (b := √2 - 1) (by
        have : (1 : ℝ) < √2 := by
          rw [Real.lt_sqrt (by norm_num)]; norm_num
        linarith)).const_mul (2 * A * C)) fun s hs ↦ ?_
    obtain ⟨hs0, hs1, hw1, hA, f0, f1⟩ := hbase s hs
    obtain ⟨-, -, -, d1, d2, -, -⟩ := hCi s (by linarith)
    set E := exp (-(√2 * s)) with hE
    have hE0 : 0 ≤ E := (exp_pos _).le
    have hrp : ∀ a : ℝ, 0 ≤ a → C * (s ^ (-a) * E) ≤ C * E := fun a ha ↦ by
      have : s ^ (-a) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hs1 (by linarith)
      gcongr
      exact mul_le_of_le_one_left hE0 this
    have e0 : |z 3 s 0| ≤ C * E := d1.trans (hrp _ (by norm_num))
    have e1 : |z 3 s 1| ≤ C * E := d2.trans (hrp _ (by norm_num))
    have f0' : |f s 0| ≤ A := f0.trans (div_le_self hA (one_le_pow₀ hs1))
    have hin : |inner ℝ (f s) (z 3 s)| ≤ 2 * A * (C * E) := by
      refine (abs_inner_le_comp _ _).trans ?_
      have := mul_le_mul f0' e0 (abs_nonneg _) hA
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

/-- Blueprint H6: for `k ≥ 2`, a matched higher-mode basis and a continuous forcing `f` with
`‖f‖ ≤ A/r` on `(0, 2]` and `|f₁| ≤ A/r²`, `|f₂| ≤ A` on `[2, ∞)`, the coefficients
`highModeCoeff` are antiderivatives of `w² r f·zᵢ` on `(0, ∞)`. -/
theorem IsHighModeBasis.hasDerivAt_highModeCoeff (hw : IsVortexProfile w) (hk : 2 ≤ k)
    {z z' : Fin 4 → ℝ → ℝ²} (hz : IsHighModeBasis w k z z') {f : ℝ → ℝ²} {A : ℝ}
    (hf : ContinuousOn f (Ioi 0)) (hf₀ : ∀ r ∈ Ioc (0 : ℝ) 2, ‖f r‖ ≤ A / r)
    (hf₁ : ∀ r, 2 ≤ r → |f r 0| ≤ A / r ^ 2 ∧ |f r 1| ≤ A) (i : Fin 4) {r : ℝ} (hr : 0 < r) :
    HasDerivAt (highModeCoeff w z f i) (w r ^ 2 * r * inner ℝ (f r) (z i r)) r := by
  have hc := continuousOn_integrand hw hz hf i
  by_cases hi : i = 0 ∨ i = 3
  · have hI := IsHighModeBasis.integrableOn_Ioi_highMode hw hk hz hf hf₁ hi (half_pos hr)
    have hd := (hasDerivAt_integral_Ioi hI (hc.mono (Ioi_subset_Ioi (half_pos hr).le))
      (half_lt_self hr)).neg
    rw [neg_neg] at hd
    refine hd.congr_of_eventuallyEq (Eventually.of_forall fun ρ ↦ ?_)
    simp only [highModeCoeff, if_pos hi, Pi.neg_apply]
  · have hi' : i = 1 ∨ i = 2 := by
      revert hi; fin_cases i <;> decide
    have hii : IntervalIntegrable (fun s ↦ w s ^ 2 * s * inner ℝ (f s) (z i s)) volume 0 r :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le hr.le).2
        (IsHighModeBasis.integrableOn_Ioc_highMode hw hk hz hf hf₀ hi' r)
    have hd := intervalIntegral.integral_hasDerivAt_right hii
      (hc.stronglyMeasurableAtFilter isOpen_Ioi r hr) (hc.continuousAt (Ioi_mem_nhds hr))
    refine hd.congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds hr] with ρ hρ
    simp only [highModeCoeff, if_neg hi]
    rw [intervalIntegral.integral_of_le (le_of_lt hρ)]

/-- **Paper Proposition 4.8** (blueprint H6), with the particular solution (4.16): for `k ≥ 2`, a
matched higher-mode basis symplectic at `1` and a forcing as in `hasDerivAt_highModeCoeff`, the
combination `variationOfParameters z (highModeCoeff w z f)` solves the inhomogeneous mode-`k`
system of type 1 on `(0, ∞)`. -/
theorem IsVortexProfile.higher_mode_representation (hw : IsVortexProfile w) (hk : 2 ≤ k)
    {z z' : Fin 4 → ℝ → ℝ²} (hz : IsHighModeBasis w k z z') (hs : IsSymplecticBasis w z z' 1)
    {f : ℝ → ℝ²} {A : ℝ} (hf : ContinuousOn f (Ioi 0))
    (hf₀ : ∀ r ∈ Ioc (0 : ℝ) 2, ‖f r‖ ≤ A / r)
    (hf₁ : ∀ r, 2 ≤ r → |f r 0| ≤ A / r ^ 2 ∧ |f r 1| ≤ A) :
    IsModeSolution w k 1 (Ioi 0) f (variationOfParameters z (highModeCoeff w z f))
      (variationOfParameters z' (highModeCoeff w z f)) := by
  exact hw.isModeSolution_variationOfParameters isOpen_Ioi ordConnected_Ioi subset_rfl hz.1
    (by norm_num : (1 : ℝ) ∈ Ioi 0) hs
    fun i r hr ↦ IsHighModeBasis.hasDerivAt_highModeCoeff hw hk hz hf hf₀ hf₁ i hr

end GLSolvability
