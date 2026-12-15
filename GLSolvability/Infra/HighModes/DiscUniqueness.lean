/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
import GLSolvability.Infra.HighModes.BoundaryMap
import GLSolvability.Infra.Fourier.ModeODE
import GLSolvability.Infra.Fourier.Reduction
import GLSolvability.Infra.ModeSystem.Conjugacy

/-!
# Uniqueness on discs for the high modes

Node D3 of `BLUEPRINT.md`. If `φ` is continuous on the closed disc `B̄_R`, `C²` in `B_R` with
`Lφ = 0` there, zero on `∂B_R`, and `ψ = φ/(iW)` is bounded with modes `≥ 3` only (finitely many
or not), then `φ = 0` on `B̄_R`. Each mode coefficient of `ψ` solves the homogeneous mode system
on `(0, R)` (F1, F3), is bounded near `0` and tends to `0` at `R`; extended to `(0, ∞)` (K1) it
vanishes by D1, and F5 recovers `ψ = 0` on each circle. Both types are covered (K2).

## Main results

* `GLSolvability.IsVortexProfile.eqOn_zero_of_disc`
* `GLSolvability.IsVortexProfile.eqOn_zero_of_disc_of_le`: the same with the boundary condition
  in barrier form `‖φ‖ ≤ C (R − |x|)` on the open disc (the form D7 obtains for limits).
-/

open Set Metric Filter Topology Asymptotics Real
open EuclideanSpace (polar)

namespace GLSolvability

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

variable {w : ℝ → ℝ}

/-! ### Helpers (copies of private lemmas of `ModeODE.lean` and `Liouville.lean`) -/

/-- Polar coordinates are continuous (copied from `ModeODE.lean`, where it is private). -/
private theorem continuous_polar₂ : Continuous (fun p : ℝ × ℝ ↦ polar p.1 p.2) := by
  change Continuous (fun p : ℝ × ℝ ↦ (!₂[p.1 * cos p.2, p.1 * sin p.2] : ℝ²))
  fun_prop

/-- Copied from `ModeODE.lean`, where it is private. -/
private theorem norm_polar_of_pos {r : ℝ} (hr : 0 < r) (θ : ℝ) : ‖polar r θ‖ = r :=
  (EuclideanSpace.norm_polar r θ).trans (abs_of_pos hr)

/-- Copied from `Liouville.lean`, where it is private. -/
private theorem abs_coeff_le {f : ℝ → ℝ} {M : ℝ} (hf : ∀ θ, |f θ| ≤ M) :
    |π⁻¹ * ∫ θ in -π..π, f θ| ≤ 2 * M := by
  have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := -π) (b := π)
    (fun θ _ ↦ (Real.norm_eq_abs (f θ)).symm ▸ hf θ)
  rw [Real.norm_eq_abs, show π - -π = 2 * π by ring, abs_of_pos two_pi_pos] at h
  rw [abs_mul, abs_of_pos (inv_pos.mpr pi_pos)]
  calc π⁻¹ * |∫ θ in -π..π, f θ| ≤ π⁻¹ * (M * (2 * π)) :=
        mul_le_mul_of_nonneg_left h (inv_pos.mpr pi_pos).le
    _ = 2 * M := by field_simp

/-- Copied from `Liouville.lean`, where it is private. -/
private theorem norm_le_abs_add_abs (v : ℝ²) : ‖v‖ ≤ |v 0| + |v 1| := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_two, Real.sqrt_le_iff]
  refine ⟨by positivity, ?_⟩
  simp only [Real.norm_eq_abs]
  nlinarith [abs_nonneg (v 0), abs_nonneg (v 1)]

/-- The mode coefficients at `r` of a function bounded by `M` on the circle of radius `r` are
bounded by `4M` (adapted from `Liouville.lean`, where it is private). -/
private theorem norm_modeCoeff_le {q : ℝ² → ℂ} {M r : ℝ} (hq : ∀ θ, ‖q (polar r θ)‖ ≤ M)
    (k : ℕ) (l : ModeType) : ‖modeCoeff q k l r‖ ≤ 4 * M := by
  have hre (c : ℝ → ℝ) (hc : ∀ θ, |c θ| ≤ 1) (θ : ℝ) : |(q (polar r θ)).re * c θ| ≤ M := by
    rw [abs_mul]
    nlinarith [Complex.abs_re_le_norm (q (polar r θ)), hq θ, hc θ, abs_nonneg (c θ),
      abs_nonneg (q (polar r θ)).re]
  have him (c : ℝ → ℝ) (hc : ∀ θ, |c θ| ≤ 1) (θ : ℝ) : |(q (polar r θ)).im * c θ| ≤ M := by
    rw [abs_mul]
    nlinarith [Complex.abs_im_le_norm (q (polar r θ)), hq θ, hc θ, abs_nonneg (c θ),
      abs_nonneg (q (polar r θ)).im]
  have hcos : ∀ θ, |cos (k * θ)| ≤ 1 := fun θ ↦ abs_cos_le_one _
  have hsin : ∀ θ, |sin (k * θ)| ≤ 1 := fun θ ↦ abs_sin_le_one _
  refine (norm_le_abs_add_abs _).trans ?_
  cases l
  · have h0 := abs_coeff_le (hre _ hcos)
    have h1 := abs_coeff_le (him _ hsin)
    simp only [modeCoeff, PiLp.toLp_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    linarith
  · have h0 := abs_coeff_le (hre _ hsin)
    have h1 := abs_coeff_le (him _ hcos)
    simp only [modeCoeff, PiLp.toLp_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    linarith

/-! ### Continuity of the coefficients up to the boundary circle -/

/-- Integrals over circles of a function continuous on a closed annulus `a ≤ |x| ≤ b` (`a > 0`)
are continuous in the radius on `[a, b]`. -/
private theorem continuousOn_polar_integral {F : ℝ² → ℝ} {a b : ℝ} (ha : 0 < a)
    (hF : ContinuousOn F {x | a ≤ ‖x‖ ∧ ‖x‖ ≤ b}) {c : ℝ → ℝ} (hc : Continuous c) :
    ContinuousOn (fun r ↦ ∫ θ in -π..π, F (polar r θ) * c θ) (Icc a b) := by
  let S := Icc a b
  have hp : Continuous fun z : S × ℝ ↦ polar (z.1 : ℝ) z.2 :=
    continuous_polar₂.comp ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)
  have hmem (z : S × ℝ) : polar (z.1 : ℝ) z.2 ∈ {x : ℝ² | a ≤ ‖x‖ ∧ ‖x‖ ≤ b} := by
    have hz : 0 < (z.1 : ℝ) := ha.trans_le z.1.2.1
    change a ≤ ‖polar (z.1 : ℝ) z.2‖ ∧ ‖polar (z.1 : ℝ) z.2‖ ≤ b
    rw [norm_polar_of_pos hz]
    exact z.1.2
  have hcont : Continuous (Function.uncurry fun (r : S) (θ : ℝ) ↦ F (polar r θ) * c θ) :=
    (hF.comp_continuous hp hmem).mul (hc.comp continuous_snd)
  exact continuousOn_iff_continuous_domRestrict.mpr
    (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (μ := MeasureTheory.volume) hcont (-π) π)

/-- The weighted circle integral of a function continuous on `R/2 ≤ |x| ≤ R` and zero on
`|x| = R` tends to `0` as `r → R⁻`. -/
private theorem tendsto_polar_integral {F : ℝ² → ℝ} {R : ℝ} (hR : 0 < R)
    (hF : ContinuousOn F {x | R / 2 ≤ ‖x‖ ∧ ‖x‖ ≤ R}) (hb : ∀ x : ℝ², ‖x‖ = R → F x = 0)
    {c : ℝ → ℝ} (hc : Continuous c) :
    Tendsto (fun r ↦ π⁻¹ * ∫ θ in -π..π, F (polar r θ) * c θ) (𝓝[<] R) (𝓝 0) := by
  have h := (continuousOn_polar_integral (by positivity) hF hc) R ⟨by linarith, le_rfl⟩
  have hR0 : (∫ θ in -π..π, F (polar R θ) * c θ) = 0 := by
    have : (fun θ ↦ F (polar R θ) * c θ) = fun _ ↦ 0 := by
      funext θ; rw [hb _ (norm_polar_of_pos hR θ), zero_mul]
    rw [this, intervalIntegral.integral_zero]
  have h2 := (h.mono_of_mem_nhdsWithin (Icc_mem_nhdsLT (by linarith))).tendsto.const_mul π⁻¹
  rw [hR0, mul_zero] at h2
  exact h2

/-- The mode coefficients of a function continuous on `R/2 ≤ |x| ≤ R` and zero on `|x| = R`
tend to `0` as `r → R⁻`. -/
private theorem tendsto_modeCoeff_nhdsLT {ψ : ℝ² → ℂ} {R : ℝ} (hR : 0 < R)
    (hc : ContinuousOn ψ {x | R / 2 ≤ ‖x‖ ∧ ‖x‖ ≤ R}) (hb : ∀ x : ℝ², ‖x‖ = R → ψ x = 0)
    (k : ℕ) (l : ModeType) : Tendsto (modeCoeff ψ k l) (𝓝[<] R) (𝓝 0) := by
  have hre : ContinuousOn (fun x ↦ (ψ x).re) {x : ℝ² | R / 2 ≤ ‖x‖ ∧ ‖x‖ ≤ R} :=
    Complex.continuous_re.comp_continuousOn hc
  have him : ContinuousOn (fun x ↦ (ψ x).im) {x : ℝ² | R / 2 ≤ ‖x‖ ∧ ‖x‖ ≤ R} :=
    Complex.continuous_im.comp_continuousOn hc
  have hbre : ∀ x : ℝ², ‖x‖ = R → (ψ x).re = 0 := fun x hx ↦ by simp [hb x hx]
  have hbim : ∀ x : ℝ², ‖x‖ = R → (ψ x).im = 0 := fun x hx ↦ by simp [hb x hx]
  have hcos : Continuous fun θ : ℝ ↦ cos (k * θ) := by fun_prop
  have hsin : Continuous fun θ : ℝ ↦ sin (k * θ) := by fun_prop
  refine squeeze_zero_norm (fun r ↦ norm_le_abs_add_abs _) ?_
  cases l
  · have t0 := tendsto_polar_integral hR hre hbre hcos
    have t1 := tendsto_polar_integral hR him hbim hsin
    simpa [modeCoeff] using t0.abs.add t1.abs
  · have t0 := tendsto_polar_integral hR hre hbre hsin
    have t1 := tendsto_polar_integral hR him hbim hcos
    simpa [modeCoeff] using t0.abs.add t1.abs

/-! ### The theorem -/

/-- Blueprint D3: if `φ` is continuous on `B̄_R`, `C²` with `Lφ = 0` in `B_R`, zero on `∂B_R`, and
`φ/(iW)` is bounded in `B_R` with modes `≥ 3` only, then `φ = 0` on `B̄_R`. -/
theorem IsVortexProfile.eqOn_zero_of_disc (hw : IsVortexProfile w) {R : ℝ} (hR : 0 < R)
    {φ : ℝ² → ℂ} (hc : ContinuousOn φ (closedBall 0 R))
    (hd : ∀ x ∈ ball (0 : ℝ²) R, ContDiffAt ℝ 2 φ x)
    (hL : ∀ x ∈ ball (0 : ℝ²) R, linearizedOp w φ x = 0) (hb : ∀ x : ℝ², ‖x‖ = R → φ x = 0)
    (hψ : ∃ M : ℝ, ∀ x ∈ ball (0 : ℝ²) R, ‖psi w φ x‖ ≤ M)
    (hm : HasModesAtLeast (psi w φ) 3 (Ioo 0 R)) :
    EqOn φ 0 (closedBall 0 R) := by
  obtain ⟨M, hM⟩ := hψ
  set ψ := psi w φ with hψdef
  have hne : ∀ x : ℝ², x ≠ 0 → Complex.I * vortex w x ≠ 0 := fun x hx ↦
    mul_ne_zero Complex.I_ne_zero (hw.vortex_ne_zero hx)
  have hball : ∀ x : ℝ², ‖x‖ ∈ Ioo 0 R → x ∈ ball (0 : ℝ²) R ∧ x ≠ 0 := fun x hx ↦
    ⟨mem_ball_zero_iff.2 hx.2, norm_pos_iff.1 hx.1⟩
  have hψd : ∀ x : ℝ², ‖x‖ ∈ Ioo 0 R → ContDiffAt ℝ 2 ψ x := fun x hx ↦
    hw.contDiffAt_psi (hball x hx).2 (hd x (hball x hx).1)
  have hψeq : ∀ x : ℝ², ‖x‖ ∈ Ioo 0 R →
      reducedOp (fun r ↦ deriv w r / w r) (fun r ↦ w r ^ 2) ψ x = (0 : ℝ² → ℂ) x := by
    intro x hx
    have h := (linearizedOp_eq_iff (h := 0) hw (hball x hx).2 (hd x (hball x hx).1)).1
      (hL x (hball x hx).1)
    simpa [psi] using h
  -- `ψ` is continuous on the closed annulus `R/2 ≤ |x| ≤ R` and zero on `|x| = R`
  have hψc : ContinuousOn ψ {x : ℝ² | R / 2 ≤ ‖x‖ ∧ ‖x‖ ≤ R} := by
    refine (hc.mono fun x hx ↦ mem_closedBall_zero_iff.2 hx.2).div
      (continuous_const.mul hw.contDiff_vortex.continuous).continuousOn fun x hx ↦ hne x ?_
    rintro rfl
    simp only [mem_ofPred_eq, norm_zero] at hx
    linarith [hx.1]
  have hψb : ∀ x : ℝ², ‖x‖ = R → ψ x = 0 := fun x hx ↦ by simp [hψdef, psi, hb x hx]
  -- the modes `k ≥ 3` vanish on `(0, R)`
  have hhigh : ∀ k, 3 ≤ k → ∀ l : ModeType, ∀ r ∈ Ioo 0 R, modeCoeff ψ k l r = 0 := by
    intro k hk l
    have hu : IsModeSolution w k l.sign (Ioo 0 R) 0 (modeCoeff ψ k l)
        (modeCoeff (radialDeriv ψ) k l) := by
      intro r hr
      obtain ⟨h1, h2⟩ := hasDerivAt_modeCoeff_of_reducedOp (β := fun r ↦ deriv w r / w r)
        (γ := fun r ↦ w r ^ 2) (g := 0) isOpen_Ioo Ioo_subset_Ioi_self hψd hψeq k l hr
      refine ⟨h1, h2.congr_deriv ?_⟩
      have h0 : modeCoeff (0 : ℝ² → ℂ) k l r = 0 := by
        cases l <;> ext i <;> fin_cases i <;> simp [modeCoeff]
      simp only [h0, Pi.zero_apply]
    obtain ⟨v, v', hv, huv, -⟩ := hw.exists_isModeSolution_extend isOpen_Ioi ordConnected_Ioi
      subset_rfl continuousOn_const isOpen_Ioo ordConnected_Ioo Ioo_subset_Ioi_self
      (nonempty_Ioo.mpr hR) hu
    have hvR : v R = 0 := by
      have h1 : Tendsto v (𝓝[<] R) (𝓝 (v R)) :=
        (hv R hR).1.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
      have h2 : Tendsto v (𝓝[<] R) (𝓝 0) := by
        refine (tendsto_modeCoeff_nhdsLT hR hψc hψb k l).congr' ?_
        filter_upwards [Ioo_mem_nhdsLT hR] with r hr
        exact huv hr
      exact tendsto_nhds_unique h1 h2
    have hO : v =O[𝓝[>] 0] fun r ↦ r⁻¹ := by
      refine IsBigO.of_bound (4 * |M|) ?_
      filter_upwards [Ioo_mem_nhdsGT (lt_min hR one_pos)] with r hr
      have hr0 := hr.1
      have hrR : r < R := hr.2.trans_le (min_le_left _ _)
      have hr1 : r ≤ 1 := hr.2.le.trans (min_le_right _ _)
      rw [← huv ⟨hr0, hrR⟩, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hr0)]
      have h1 := norm_modeCoeff_le (q := ψ) (r := r) (M := M) (fun θ ↦ hM _ (by
        rw [mem_ball_zero_iff, norm_polar_of_pos hr0]; exact hrR)) k l
      have h2 : 1 ≤ r⁻¹ := (one_le_inv₀ hr0).2 hr1
      nlinarith [le_abs_self M, abs_nonneg M]
    obtain ⟨hz, -⟩ := hw.eqOn_zero_of_regular_of_eq_zero (by omega)
      (ModeType.sign_sq l) hv hO hR hvR
    intro r hr
    rw [huv hr]
    exact hz hr.1
  -- `ψ = 0` on the punctured open disc (F5)
  have hψ0 : ∀ x : ℝ², ‖x‖ ∈ Ioo 0 R → ψ x = 0 := by
    intro x hx
    have hr : 0 < ‖x‖ := hx.1
    have hcont : ContinuousOn ψ (sphere 0 ‖x‖) := fun y hy ↦ by
      have hy' : ‖y‖ = ‖x‖ := mem_sphere_zero_iff_norm.1 hy
      exact (hψd y (by rw [hy']; exact hx)).continuousAt.continuousWithinAt
    refine eq_zero_of_modeCoeff_eq_zero hr hcont ?_ ?_ x (mem_sphere_zero_iff_norm.mpr rfl)
    · rw [modeZeroCoeff_eq_angularMode hr hcont, hm _ hx 0 (by norm_num)]
      ext i
      fin_cases i <;> rfl
    · intro k hk l
      by_cases hk3 : 3 ≤ k
      · exact hhigh k hk3 l _ hx
      · obtain ⟨h1, h2⟩ := modeCoeff_eq_angularMode hr hcont hk
        have hp := hm _ hx k (abs_lt.mpr ⟨by omega, by omega⟩)
        have hn := hm _ hx (-k) (abs_lt.mpr ⟨by omega, by omega⟩)
        cases l
        · rw [h1, hp, hn]
          ext i
          fin_cases i <;> simp
        · rw [h2, hp, hn]
          ext i
          fin_cases i <;> simp
  have hφ0 : ∀ x : ℝ², ‖x‖ ∈ Ioo 0 R → φ x = 0 := fun x hx ↦ by
    have := hψ0 x hx
    rw [hψdef, psi, div_eq_zero_iff] at this
    exact this.resolve_right (hne x (hball x hx).2)
  intro x hx
  have hxR : ‖x‖ ≤ R := mem_closedBall_zero_iff.1 hx
  simp only [Pi.zero_apply]
  rcases hxR.lt_or_eq with hlt | heq
  · by_cases hx0 : x = 0
    · subst hx0
      -- `φ 0 = 0` by continuity along the ray `t ↦ (t, 0)`
      let g : ℝ → ℝ² := fun t ↦ polar t 0
      have hg : Tendsto g (𝓝[>] 0) (𝓝 0) := by
        have hgc : Continuous g := continuous_polar₂.comp (continuous_id.prodMk continuous_const)
        have h0 : g 0 = 0 := by
          ext i
          fin_cases i <;> simp [g, EuclideanSpace.polar]
        simpa [h0] using (hgc.tendsto 0).mono_left nhdsWithin_le_nhds
      have hgB : ∀ᶠ t in 𝓝[>] 0, g t ∈ closedBall (0 : ℝ²) R ∧ φ (g t) = 0 := by
        filter_upwards [Ioo_mem_nhdsGT hR] with t ht
        have hn : ‖g t‖ = t := norm_polar_of_pos ht.1 0
        refine ⟨mem_closedBall_zero_iff.2 (by rw [hn]; exact ht.2.le), hφ0 _ ?_⟩
        rw [hn]
        exact ht
      have h1 : Tendsto (fun t ↦ φ (g t)) (𝓝[>] 0) (𝓝 (φ 0)) :=
        (hc 0 (mem_closedBall_self hR.le)).tendsto.comp
          (tendsto_nhdsWithin_iff.2 ⟨hg, hgB.mono fun t ht ↦ ht.1⟩)
      have h2 : Tendsto (fun t ↦ φ (g t)) (𝓝[>] 0) (𝓝 0) :=
        tendsto_const_nhds.congr' (hgB.mono fun t ht ↦ ht.2.symm)
      exact tendsto_nhds_unique h1 h2
    · exact hφ0 x ⟨norm_pos_iff.2 hx0, hlt⟩
  · exact hb x heq

/-! ### Uniqueness with a boundary barrier -/

/-- Blueprint D3 in barrier form: if `φ` is `C²` with `Lφ = 0` in `B_R`, `‖φ‖ ≤ C (R − |x|)` there,
and `φ/(iW)` is bounded in `B_R` with modes `≥ 3` only, then `φ = 0` in `B_R`. -/
theorem IsVortexProfile.eqOn_zero_of_disc_of_le (hw : IsVortexProfile w) {R : ℝ} (hR : 0 < R)
    {φ : ℝ² → ℂ} (hd : ∀ x ∈ ball (0 : ℝ²) R, ContDiffAt ℝ 2 φ x)
    (hL : ∀ x ∈ ball (0 : ℝ²) R, linearizedOp w φ x = 0) {C : ℝ}
    (hbar : ∀ x ∈ ball (0 : ℝ²) R, ‖φ x‖ ≤ C * (R - ‖x‖))
    (hψ : ∃ M : ℝ, ∀ x ∈ ball (0 : ℝ²) R, ‖psi w φ x‖ ≤ M)
    (hm : HasModesAtLeast (psi w φ) 3 (Ioo 0 R)) :
    EqOn φ 0 (ball 0 R) := by
  classical
  set φ' : ℝ² → ℂ := fun x ↦ if ‖x‖ < R then φ x else 0 with hφ'
  have hev : ∀ x ∈ ball (0 : ℝ²) R, φ' =ᶠ[𝓝 x] φ := fun x hx ↦ by
    filter_upwards [isOpen_ball.mem_nhds hx] with y hy
    simp [hφ', mem_ball_zero_iff.1 hy]
  have heq : ∀ x ∈ ball (0 : ℝ²) R, φ' x = φ x := fun x hx ↦ (hev x hx).self_of_nhds
  have hpsi : ∀ x ∈ ball (0 : ℝ²) R, psi w φ' x = psi w φ x := fun x hx ↦ by
    simp only [psi, heq x hx]
  have hbd : ∀ y : ℝ², ‖y‖ ≤ R → ‖φ' y‖ ≤ |C| * (R - ‖y‖) := fun y hy ↦ by
    rcases hy.lt_or_eq with hlt | heq'
    · rw [heq y (mem_ball_zero_iff.2 hlt)]
      exact (hbar y (mem_ball_zero_iff.2 hlt)).trans
        (mul_le_mul_of_nonneg_right (le_abs_self C) (by linarith))
    · simp [hφ', heq']
  have hc : ContinuousOn φ' (closedBall 0 R) := by
    intro x hx
    rcases (mem_closedBall_zero_iff.1 hx).lt_or_eq with hlt | heq'
    · have hxb : x ∈ ball (0 : ℝ²) R := mem_ball_zero_iff.2 hlt
      exact ((hd x hxb).continuousAt.congr (hev x hxb).symm).continuousWithinAt
    · have h0 : φ' x = 0 := by simp [hφ', heq']
      rw [ContinuousWithinAt, h0]
      have hlim : Tendsto (fun y : ℝ² ↦ |C| * (R - ‖y‖)) (𝓝[closedBall 0 R] x) (𝓝 0) := by
        have : Continuous fun y : ℝ² ↦ |C| * (R - ‖y‖) := by fun_prop
        simpa [heq'] using (this.tendsto x).mono_left nhdsWithin_le_nhds
      refine squeeze_zero_norm' ?_ hlim
      filter_upwards [self_mem_nhdsWithin] with y hy
      exact hbd y (mem_closedBall_zero_iff.1 hy)
  have hd' : ∀ x ∈ ball (0 : ℝ²) R, ContDiffAt ℝ 2 φ' x := fun x hx ↦
    (hd x hx).congr_of_eventuallyEq (hev x hx)
  have hL' : ∀ x ∈ ball (0 : ℝ²) R, linearizedOp w φ' x = 0 := fun x hx ↦ by
    rw [← hL x hx, linearizedOp, linearizedOp,
      (InnerProductSpace.laplacian_congr_nhds (hev x hx)).self_of_nhds, heq x hx]
  have hb' : ∀ x : ℝ², ‖x‖ = R → φ' x = 0 := fun x hx ↦ by simp [hφ', hx]
  have hψ' : ∃ M : ℝ, ∀ x ∈ ball (0 : ℝ²) R, ‖psi w φ' x‖ ≤ M := by
    obtain ⟨M, hM⟩ := hψ
    exact ⟨M, fun x hx ↦ (hpsi x hx).symm ▸ hM x hx⟩
  have hm' : HasModesAtLeast (psi w φ') 3 (Ioo 0 R) := by
    intro r hr j hj
    have hfun : (fun θ ↦ psi w φ' (polar r θ)) = fun θ ↦ psi w φ (polar r θ) := by
      funext θ
      exact hpsi _ (by rw [mem_ball_zero_iff, norm_polar_of_pos hr.1]; exact hr.2)
    have h := hm r hr j hj
    simp only [angularMode] at h ⊢
    rw [hfun]
    exact h
  have hz := IsVortexProfile.eqOn_zero_of_disc hw hR hc hd' hL' hb' hψ' hm'
  intro x hx
  rw [← heq x hx]
  exact hz (ball_subset_closedBall hx)

end GLSolvability
