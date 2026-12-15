/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
import GLSolvability.Infra.HighModes.Blowup
import GLSolvability.Infra.HighModes.Limits
import GLSolvability.Infra.HigherModes.Nondegeneracy
import GLSolvability.Infra.Annulus.Coupled
import GLSolvability.Infra.Fourier.ModeODE
import GLSolvability.Infra.Fourier.Reduction
import GLSolvability.Infra.Setup.Norms

/-!
# Blow-up sequences with radii tending to infinity

Nodes D5 and D6 of `BLUEPRINT.md` (proof of Proposition 5.6 of the paper). For a blow-up sequence
(`IsBlowupSeq`) with `Rₙ → ∞`: `φₙ/(iW) → 0` uniformly on each compact subset of `ℝ² \ {0}` (D5:
the D11 limit solves `Lφ = 0`, is bounded with modes `≥ 3`, so each mode vanishes by H3, and F5
finishes; this is the only place the paper uses (A1) in Proposition 5.6), and `φₙ/(iW) → 0`
uniformly on `ρ₀ ≤ |x| < Rₙ` (D6: R8 with the inner trace from D5 and the data from G4).

## Main results

* `GLSolvability.IsVortexProfile.blowup_tendstoUniformlyOn_of_tendsto_atTop` (D5)
* `GLSolvability.IsVortexProfile.exists_blowup_outer` (D6)
* `GLSolvability.IsVortexProfile.blowup_tendsto_zero_of_tendsto_atTop`: D5 and D6 combined, in the
  form of D7 (for D9)
-/

open Set Filter Topology Metric Real Asymptotics
open EuclideanSpace (polar)
open scoped NNReal

namespace GLSolvability

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

variable {w : ℝ → ℝ} {R : ℕ → ℝ} {N : ℕ → ℕ} {G φ : ℕ → ℝ² → ℂ}

/-! ### Helpers (copies of private lemmas of `Liouville.lean`) -/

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

/-- The mode coefficients of a function bounded by `M` off the origin are bounded by `4M`
(copied from `Liouville.lean`, where it is private). -/
private theorem norm_modeCoeff_le {q : ℝ² → ℂ} {M : ℝ} (hM : ∀ x : ℝ², x ≠ 0 → ‖q x‖ ≤ M)
    (k : ℕ) (l : ModeType) {r : ℝ} (hr : 0 < r) : ‖modeCoeff q k l r‖ ≤ 4 * M := by
  have hq (θ : ℝ) : ‖q (polar r θ)‖ ≤ M := hM _ (by
    rw [← norm_pos_iff, EuclideanSpace.norm_polar, abs_of_pos hr]
    exact hr)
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

/-! ### Step 3 of D5: bounded entire solutions with modes `≥ 3` vanish -/

/-- D5, step 3: if `φ` is `C²` with `Lφ = 0` off the origin and `ψ = φ/(iW)` is bounded with
modes `≥ 3` only, then `ψ = 0` off the origin (each mode `k ≥ 3` solves the homogeneous mode
system and is bounded, so H3 kills it; F5 finishes). -/
private theorem psi_eq_zero_of_bounded (hw : IsVortexProfile w) {φ : ℝ² → ℂ}
    (hd : ∀ x : ℝ², x ≠ 0 → ContDiffAt ℝ 2 φ x)
    (hL : ∀ x : ℝ², x ≠ 0 → linearizedOp w φ x = 0) {M : ℝ}
    (hM : ∀ x : ℝ², x ≠ 0 → ‖psi w φ x‖ ≤ M) (hm : HasModesAtLeast (psi w φ) 3 (Ioi 0)) :
    ∀ x : ℝ², x ≠ 0 → psi w φ x = 0 := by
  set ψ := psi w φ with hψdef
  have hψd : ∀ x : ℝ², ‖x‖ ∈ Ioi (0 : ℝ) → ContDiffAt ℝ 2 ψ x := fun x hx ↦
    hw.contDiffAt_psi (norm_pos_iff.1 hx) (hd x (norm_pos_iff.1 hx))
  have hψeq : ∀ x : ℝ², ‖x‖ ∈ Ioi (0 : ℝ) →
      reducedOp (fun r ↦ deriv w r / w r) (fun r ↦ w r ^ 2) ψ x = (0 : ℝ² → ℂ) x := by
    intro x hx
    have hx0 : x ≠ 0 := norm_pos_iff.1 hx
    have h := (linearizedOp_eq_iff (h := 0) hw hx0 (hd x hx0)).1 (hL x hx0)
    simpa [psi] using h
  have hcont (r : ℝ) (hr : 0 < r) : ContinuousOn ψ (sphere 0 r) := fun x hx ↦
    (hψd x (by rw [mem_sphere_zero_iff_norm.1 hx]; exact hr)).continuousAt.continuousWithinAt
  have hhigh (k : ℕ) (hk : 3 ≤ k) (l : ModeType) (r : ℝ) (hr : 0 < r) :
      modeCoeff ψ k l r = 0 := by
    have hu : IsModeSolution w k l.sign (Ioi 0) 0 (modeCoeff ψ k l)
        (modeCoeff (radialDeriv ψ) k l) := by
      intro r hr
      obtain ⟨h1, h2⟩ := hasDerivAt_modeCoeff_of_reducedOp (β := fun r ↦ deriv w r / w r)
        (γ := fun r ↦ w r ^ 2) (g := 0) isOpen_Ioi subset_rfl hψd hψeq k l hr
      refine ⟨h1, h2.congr_deriv ?_⟩
      have h0 : modeCoeff (0 : ℝ² → ℂ) k l r = 0 := by
        cases l <;> ext i <;> fin_cases i <;> simp [modeCoeff]
      simp only [h0, Pi.zero_apply]
    have hb : ∀ s : ℝ, 0 < s → ‖modeCoeff ψ k l s‖ ≤ 4 * M := fun s hs ↦
      norm_modeCoeff_le hM k l hs
    have h0 : modeCoeff ψ k l =O[𝓝[>] 0] fun r ↦ r⁻¹ := by
      refine IsBigO.of_bound (4 * |M|) ?_
      filter_upwards [Ioo_mem_nhdsGT one_pos] with s hs
      rw [Real.norm_eq_abs, abs_of_pos (inv_pos.2 hs.1)]
      have h1 := hb s hs.1
      have h2 : 1 ≤ s⁻¹ := (one_le_inv₀ hs.1).2 hs.2.le
      nlinarith [le_abs_self M, abs_nonneg M]
    have hinf : modeCoeff ψ k l =O[atTop] fun _ ↦ (1 : ℝ) := by
      refine IsBigO.of_bound (4 * |M|) ?_
      filter_upwards [eventually_gt_atTop 0] with s hs
      rw [norm_one, mul_one]
      exact (hb s hs).trans (by nlinarith [le_abs_self M])
    exact (hw.higher_mode_kernel_trivial_of_sq_eq_one (by omega) (ModeType.sign_sq l) hu h0
      hinf).1 hr
  intro x hx
  have hr : 0 < ‖x‖ := norm_pos_iff.mpr hx
  refine eq_zero_of_modeCoeff_eq_zero hr (hcont _ hr) ?_ ?_ x (mem_sphere_zero_iff_norm.mpr rfl)
  · rw [modeZeroCoeff_eq_angularMode hr (hcont _ hr), hm _ hr 0 (by norm_num)]
    ext i
    fin_cases i <;> rfl
  · intro k hk l
    by_cases hk3 : 3 ≤ k
    · exact hhigh k hk3 l _ hr
    · obtain ⟨h1, h2⟩ := modeCoeff_eq_angularMode hr (hcont _ hr) hk
      have hp := hm _ hr k (abs_lt.mpr ⟨by omega, by omega⟩)
      have hn := hm _ hr (-k) (abs_lt.mpr ⟨by omega, by omega⟩)
      cases l
      · rw [h1, hp, hn]
        ext i
        fin_cases i <;> simp
      · rw [h2, hp, hn]
        ext i
        fin_cases i <;> simp

/-! ### Steps 2–3 of D5: a subsequence tends to `0` locally uniformly off the origin -/

/-- D5, steps 2–3: for a blow-up sequence with `Rₙ → ∞`, a subsequence of `φₙ/(iW)` tends to `0`
locally uniformly on `ℝ² \ {0}`. -/
private theorem exists_subseq_tendstoLocallyUniformlyOn (hw : IsVortexProfile w)
    (h : IsBlowupSeq w R N G φ) (hR : Tendsto R atTop atTop) :
    ∃ σ : ℕ → ℕ, StrictMono σ ∧
      TendstoLocallyUniformlyOn (fun n ↦ psi w (φ (σ n))) 0 atTop ((univ : Set ℝ²) \ {0}) := by
  have hexh : ∀ K ⊆ (univ : Set ℝ²), IsCompact K → ∀ᶠ n in atTop, K ⊆ ball (0 : ℝ²) (R n) := by
    intro K _ hK
    obtain ⟨r, hr⟩ := hK.isBounded.subset_closedBall 0
    filter_upwards [hR.eventually_gt_atTop r] with n hn
    exact hr.trans (closedBall_subset_ball hn)
  have hbdd : ∀ K ⊆ (univ : Set ℝ²), IsCompact K →
      ∃ C : ℝ, ∀ᶠ n in atTop, ∀ x ∈ K, ‖φ n x‖ ≤ C := fun K hKs hK ↦
    ⟨1, (hexh K hKs hK).mono fun n hn x hx ↦ IsBlowupSeq.norm_le_one hw h n x (hn hx)⟩
  have hGlim : TendstoLocallyUniformlyOn G 0 atTop (univ : Set ℝ²) := by
    refine TendstoUniformlyOn.tendstoLocallyUniformlyOn ?_
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    filter_upwards [h.tendsto.eventually (gt_mem_nhds hε)] with n hn x _
    simp only [Pi.zero_apply, dist_zero_left]
    exact (hw.norm_le_of_normStarStar (h.ne_top n) x).trans_lt hn
  have hg : ∀ x ∈ (univ : Set ℝ²), ∃ U ∈ 𝓝 x, ∃ C β : ℝ≥0, 0 < β ∧
      HolderOnWith C β (0 : ℝ² → ℂ) U :=
    fun x _ ↦ ⟨univ, univ_mem, 0, 1, one_pos, holderOnWith_univ.2 HolderWith.zero⟩
  obtain ⟨σ, φ', hσ, hconv, hφ'd, hφ'L⟩ := hw.linearizedOp_compactness isOpen_univ
    (Ωₙ := fun n ↦ ball (0 : ℝ²) (R n)) (fun n ↦ isOpen_ball) hexh
    (fun n x hx ↦ (h.disc n).2.1 x hx) (fun n ↦ (h.continuous n).continuousOn)
    (fun n x hx ↦ (h.disc n).2.2.1 x hx) hbdd hGlim hg
  have hψconv := hw.tendstoLocallyUniformlyOn_psi isOpen_univ hconv
  have hRσ : Tendsto (fun n ↦ R (σ n)) atTop atTop := hR.comp hσ.tendsto_atTop
  have hψ'le : ∀ x : ℝ², x ≠ 0 → ‖psi w φ' x‖ ≤ 1 := by
    intro x hx
    have ht := hψconv.tendsto_at (show x ∈ (univ : Set ℝ²) \ {0} from ⟨trivial, hx⟩)
    refine le_of_tendsto ht.norm ?_
    filter_upwards [hRσ.eventually_gt_atTop ‖x‖] with n hn
    exact h.le_one (σ n) x (mem_ball_zero_iff.2 hn)
  have hΩ : IsOpen ((univ : Set ℝ²) \ {0}) := isOpen_univ.sdiff isClosed_singleton
  have hmodes : HasModesAtLeast (psi w φ') 3 (Ioi 0) := by
    refine hasModesAtLeast_of_tendstoLocallyUniformlyOn hΩ ?_ hψconv ?_ ?_
    · intro r hr
      refine ⟨hr, fun x hx ↦ ⟨trivial, ?_⟩⟩
      rintro rfl
      rw [mem_sphere_zero_iff_norm, norm_zero] at hx
      exact (ne_of_lt (show (0 : ℝ) < r from hr)) hx
    · intro r hr
      filter_upwards [hRσ.eventually_gt_atTop r] with n hn
      intro x hx
      have hxr : ‖x‖ = r := mem_sphere_zero_iff_norm.1 hx
      have hx0 : x ≠ 0 := by
        rintro rfl
        rw [norm_zero] at hxr
        exact (ne_of_lt (show (0 : ℝ) < r from hr)) hxr
      exact (hw.contDiffAt_psi hx0 ((h.disc (σ n)).2.1 x
        (mem_ball_zero_iff.2 (hxr ▸ hn)))).continuousAt.continuousWithinAt
    · intro r hr
      filter_upwards [hRσ.eventually_gt_atTop r] with n hn
      intro s hs j hj
      rw [mem_singleton_iff.1 hs]
      obtain ⟨-, -, -, -, -, -, h7, -⟩ := h.disc (σ n)
      exact h7 r ⟨hr, hn.le⟩ j hj
  have hzero := psi_eq_zero_of_bounded hw (φ := φ')
    (fun x _ ↦ hφ'd.contDiffAt univ_mem) (fun x _ ↦ hφ'L x trivial) hψ'le hmodes
  refine ⟨σ, hσ, hψconv.congr_right fun x hx ↦ ?_⟩
  exact hzero x hx.2

/-! ### D5 -/

/-- Blueprint D5: for a blow-up sequence with radii `Rₙ → ∞`, `φₙ/(iW) → 0` uniformly on each
compact subset of `ℝ² \ {0}`. -/
theorem IsVortexProfile.blowup_tendstoUniformlyOn_of_tendsto_atTop (hw : IsVortexProfile w)
    (h : IsBlowupSeq w R N G φ) (hR : Tendsto R atTop atTop) {K : Set ℝ²} (hK : IsCompact K)
    (hK0 : (0 : ℝ²) ∉ K) :
    TendstoUniformlyOn (fun n ↦ psi w (φ n)) 0 atTop K := by
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  by_contra hne
  rw [not_eventually] at hne
  obtain ⟨σ, hσ, hbad⟩ := extraction_of_frequently_atTop hne
  obtain ⟨τ, -, hconv⟩ := exists_subseq_tendstoLocallyUniformlyOn hw (h.comp_strictMono hσ)
    (hR.comp hσ.tendsto_atTop)
  have hΩ : IsOpen ((univ : Set ℝ²) \ {0}) := isOpen_univ.sdiff isClosed_singleton
  have hKs : K ⊆ (univ : Set ℝ²) \ {0} := fun x hx ↦ ⟨trivial, fun h0 ↦ hK0 (h0 ▸ hx)⟩
  have hu := (tendstoLocallyUniformlyOn_iff_forall_isCompact hΩ).1 hconv K hKs hK
  rw [Metric.tendstoUniformlyOn_iff] at hu
  obtain ⟨n, hn⟩ := (hu ε hε).exists
  exact hbad (τ n) hn

/-! ### D6 -/

/-- Blueprint D6: there is `ρ₀ ≥ 2` such that for every blow-up sequence with radii `Rₙ → ∞`,
`φₙ/(iW) → 0` uniformly on the annuli `ρ₀ ≤ |x| < Rₙ`. -/
theorem IsVortexProfile.exists_blowup_outer (hw : IsVortexProfile w) :
    ∃ ρ₀ : ℝ, 2 ≤ ρ₀ ∧ ∀ (R : ℕ → ℝ) (N : ℕ → ℕ) (G φ : ℕ → ℝ² → ℂ),
      IsBlowupSeq w R N G φ → Tendsto R atTop atTop → ∀ ε > 0, ∀ᶠ n in atTop,
        ∀ x : ℝ², ρ₀ ≤ ‖x‖ → ‖x‖ < R n → ‖psi w (φ n) x‖ ≤ ε := by
  obtain ⟨C, ρ₀, hC, hρ₀, hest⟩ := hw.annulus_coupled_estimate
  refine ⟨ρ₀, hρ₀, fun R N G φ h hR ε hε ↦ ?_⟩
  set δ := ε / (3 * C + 1) with hδ
  have hδpos : 0 < δ := by positivity
  have hK0 : (0 : ℝ²) ∉ sphere (0 : ℝ²) ρ₀ := by
    rw [mem_sphere_zero_iff_norm, norm_zero]
    linarith
  have h5 := Metric.tendstoUniformlyOn_iff.1
    (IsVortexProfile.blowup_tendstoUniformlyOn_of_tendsto_atTop hw h hR (isCompact_sphere 0 ρ₀)
      hK0) δ hδpos
  filter_upwards [h5, h.tendsto.eventually (gt_mem_nhds hδpos), hR.eventually_gt_atTop ρ₀]
    with n hn hGn hRn
  obtain ⟨h1, h2, h3, h4, -, h6, h7, h8, h9⟩ := h.disc n
  set H := (normStarStar w (G n)).toReal with hH
  have hρpos : 0 < ρ₀ := by linarith
  have hx0 : ∀ x : ℝ², ρ₀ ≤ ‖x‖ → x ≠ 0 := fun x hx ↦ by
    rintro rfl
    rw [norm_zero] at hx
    linarith
  have hψc : ContinuousOn (psi w (φ n)) {x : ℝ² | ‖x‖ ∈ Icc ρ₀ (R n)} := by
    refine (h1.mono fun x hx ↦ mem_closedBall_zero_iff.2 hx.2).div
      (continuous_const.mul hw.contDiff_vortex.continuous).continuousOn fun x hx ↦ ?_
    exact mul_ne_zero Complex.I_ne_zero (hw.vortex_ne_zero (hx0 x hx.1))
  have hψ₂ : ∀ x : ℝ², ‖x‖ ∈ Ioo ρ₀ (R n) → ContDiffAt ℝ 2 (psi w (φ n)) x := fun x hx ↦
    hw.contDiffAt_psi (hx0 x hx.1.le) (h2 x (mem_ball_zero_iff.2 hx.2))
  have heq : ∀ x : ℝ², ‖x‖ ∈ Ioo ρ₀ (R n) →
      reducedOp (fun r ↦ deriv w r / w r) (fun r ↦ w r ^ 2) (psi w (φ n)) x =
        psi w (G n) x := fun x hx ↦
    (linearizedOp_eq_iff hw (hx0 x hx.1.le) (h2 x (mem_ball_zero_iff.2 hx.2))).1
      (h3 x (mem_ball_zero_iff.2 hx.2))
  have hψR : ∀ x : ℝ², ‖x‖ = R n → psi w (φ n) x = 0 := fun x hx ↦ by
    simp [psi, h4 x hx]
  have hsub : Icc ρ₀ (R n) ⊆ Ioc 0 (R n) := fun r hr ↦ ⟨hρpos.trans_le hr.1, hr.2⟩
  have hsub' : Icc ρ₀ (R n) ⊆ Ioi 0 := fun r hr ↦ hρpos.trans_le hr.1
  have hG : ∀ x : ℝ², ‖x‖ = ρ₀ → ‖psi w (φ n) x‖ ≤ δ := fun x hx ↦ by
    have := hn x (mem_sphere_zero_iff_norm.2 hx)
    rw [Pi.zero_apply, dist_zero_left] at this
    exact this.le
  have hS : ∀ x : ℝ², ‖x‖ ∈ Ioo ρ₀ (R n) → ‖x‖ ^ 2 * |(psi w (G n) x).re| ≤ H := by
    intro x hx
    have h2x : 2 ≤ ‖x‖ := hρ₀.trans hx.1.le
    have := abs_re_psi_le_of_normStarStar (h.ne_top n) h2x
    exact (le_div_iff₀' (by positivity)).1 this
  have hHb : ∀ x : ℝ², ‖x‖ ∈ Ioo ρ₀ (R n) → |(psi w (G n) x).im| ≤ H := fun x hx ↦
    abs_im_psi_le_of_normStarStar (h.ne_top n) (hρ₀.trans hx.1.le)
  have key := hest ρ₀ (R n) δ H H (N n) (psi w (φ n)) (psi w (G n)) le_rfl hRn hψc hψ₂ heq hψR
    (h6.mono hsub) (fun r hr ↦ h7 r (hsub hr) 0 (by norm_num)) (h8.mono hsub')
    (fun r hr ↦ h9 r (hsub' hr) 0 (by norm_num)) hG hS hHb
  intro x hx1 hx2
  have hH0 : 0 ≤ H := ENNReal.toReal_nonneg
  calc ‖psi w (φ n) x‖ ≤ C * (δ + H + H) := key x ⟨hx1, hx2.le⟩
    _ ≤ C * (3 * δ) := by gcongr; linarith
    _ = 3 * C * ε / (3 * C + 1) := by rw [hδ]; ring
    _ ≤ ε := by
        rw [div_le_iff₀ (by positivity)]
        nlinarith

/-! ### Vanishing on annuli away from the origin -/

/-- Blueprint D5 and D6 combined (the form of D7, for D9): for a blow-up sequence with radii
`Rₙ → ∞`, `φₙ/(iW) → 0` uniformly on the annuli `ε ≤ |x| < Rₙ`, for each `ε > 0`. -/
theorem IsVortexProfile.blowup_tendsto_zero_of_tendsto_atTop (hw : IsVortexProfile w)
    (h : IsBlowupSeq w R N G φ) (hR : Tendsto R atTop atTop) {ε : ℝ} (hε : 0 < ε) :
    ∀ δ > 0, ∀ᶠ n in atTop, ∀ x : ℝ², ε ≤ ‖x‖ → ‖x‖ < R n → ‖psi w (φ n) x‖ ≤ δ := by
  obtain ⟨ρ₀, -, hout⟩ := IsVortexProfile.exists_blowup_outer hw
  intro δ hδ
  have hK : IsCompact {x : ℝ² | ε ≤ ‖x‖ ∧ ‖x‖ ≤ ρ₀} :=
    (isCompact_closedBall (0 : ℝ²) ρ₀).of_isClosed_subset
      ((isClosed_le continuous_const continuous_norm).inter
        (isClosed_le continuous_norm continuous_const))
      (fun x hx ↦ mem_closedBall_zero_iff.2 hx.2)
  have hK0 : (0 : ℝ²) ∉ {x : ℝ² | ε ≤ ‖x‖ ∧ ‖x‖ ≤ ρ₀} := fun h0 ↦ by
    simp only [mem_ofPred_eq, norm_zero] at h0
    linarith [h0.1]
  have h5 := Metric.tendstoUniformlyOn_iff.1
    (IsVortexProfile.blowup_tendstoUniformlyOn_of_tendsto_atTop hw h hR hK hK0) δ hδ
  filter_upwards [h5, hout R N G φ h hR δ hδ] with n hn hn'
  intro x hx hxR
  rcases le_total ‖x‖ ρ₀ with hle | hle
  · have := hn x ⟨hx, hle⟩
    rw [Pi.zero_apply, dist_zero_left] at this
    exact this.le
  · exact hn' x hle hxR

end GLSolvability
