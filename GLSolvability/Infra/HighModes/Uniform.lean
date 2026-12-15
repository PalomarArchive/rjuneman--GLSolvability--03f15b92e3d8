/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
import GLSolvability.Infra.HighModes.Contradiction
import GLSolvability.Infra.HighModes.BoundedRadius
import GLSolvability.Infra.HighModes.Origin

/-!
# The estimate uniform in the radius and the number of modes

Node D9 of `BLUEPRINT.md` (Proposition 5.6 of the paper): there is `C` such that every solution
of the finite-mode Dirichlet problem (D2) on `B_R`, `R > 1`, with modes `3..N` satisfies
`|φ/(iW)| ≤ C ‖G‖_**` in `B_R`. By contradiction: a failing sequence, normalized, is a blow-up
sequence (`IsBlowupSeq`) with points where `|φₙ/(iW)| ≥ 1/2`; along a subsequence these points
tend to `0` (excluded by D8), stay in a compact annulus while `Rₙ → ∞` (D5), go beyond `ρ₀` while
`Rₙ → ∞` (D6), or the radii converge (D7).

## Main results

* `GLSolvability.IsVortexProfile.finite_mode_uniform_estimate`
-/

open Set Filter Topology Metric

namespace GLSolvability

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

variable {w : ℝ → ℝ}

/-- `ψ` vanishes at the origin (`W(0) = 0` and `x / 0 = 0`). -/
private theorem psi_apply_zero (w : ℝ → ℝ) (φ : ℝ² → ℂ) : psi w φ 0 = 0 := by
  simp [psi, vortex]

/-- `ψ` of a real multiple. -/
private theorem psi_real_smul (w : ℝ → ℝ) (c : ℝ) (φ : ℝ² → ℂ) (x : ℝ²) :
    psi w (c • φ) x = (c : ℂ) * psi w φ x := by
  simp only [psi, Pi.smul_apply, Complex.real_smul, mul_div_assoc]

/-- The heart of D9 (D5–D8): a blow-up sequence has no points `yₙ ∈ B_{Rₙ}` with
`|ψₙ(yₙ)| ≥ 1/2` for every `n`. -/
private theorem blowup_false (hw : IsVortexProfile w) {R : ℕ → ℝ} {N : ℕ → ℕ}
    {G φ : ℕ → ℝ² → ℂ}
    (h : IsBlowupSeq w R N G φ) {y : ℕ → ℝ²} (hyR : ∀ n, ‖y n‖ < R n)
    (hy : ∀ n, 1 / 2 ≤ ‖psi w (φ n) (y n)‖) : False := by
  have hy0 : ∀ n, y n ≠ 0 := by
    intro n h0
    have h1 := hy n
    rw [h0, psi_apply_zero, norm_zero] at h1
    norm_num at h1
  -- Along a subsequence `yₙ → 0` (D8), or `|yₙ| ≥ ε` eventually.
  obtain ⟨ε, hε, hyε⟩ : ∃ ε > 0, ∀ᶠ n in atTop, ε ≤ ‖y n‖ := by
    by_contra hne
    push Not at hne
    have hcl : MapClusterPt (0 : ℝ²) atTop y := by
      rw [mapClusterPt_iff_frequently]
      intro s hs
      obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp hs
      exact (hne δ hδ).mono fun n hn ↦ hball (mem_ball_zero_iff.mpr hn)
    obtain ⟨σ, hσ, hlim⟩ := hcl.tendsto_subseq
    exact hw.blowup_no_concentration (h.comp_strictMono hσ) (fun n ↦ hy0 (σ n))
      (fun n ↦ hyR (σ n)) hlim (fun n ↦ hy (σ n))
  by_cases hRt : Tendsto R atTop atTop
  · obtain ⟨ρ₀, -, hD6⟩ := hw.exists_blowup_outer
    by_cases hfr : ∃ᶠ n in atTop, ‖y n‖ ≤ ρ₀
    · -- `ε ≤ |yₙ| ≤ ρ₀` frequently: D5 on the compact annulus.
      set K : Set ℝ² := {x | ε ≤ ‖x‖} ∩ closedBall 0 ρ₀ with hKdef
      have hK : IsCompact K :=
        (isCompact_closedBall 0 ρ₀).inter_left (isClosed_le continuous_const continuous_norm)
      have hK0 : (0 : ℝ²) ∉ K := fun h0 ↦ by
        have h1 : ε ≤ ‖(0 : ℝ²)‖ := h0.1
        rw [norm_zero] at h1
        linarith
      have hu := hw.blowup_tendstoUniformlyOn_of_tendsto_atTop h hRt hK hK0
      rw [Metric.tendstoUniformlyOn_iff] at hu
      obtain ⟨n, hn1, hn2, hn3⟩ :=
        (hfr.and_eventually ((hu (1 / 4) (by norm_num)).and hyε)).exists
      have h1 := hn2 (y n) ⟨hn3, mem_closedBall_zero_iff.mpr hn1⟩
      rw [Pi.zero_apply, dist_zero_left] at h1
      linarith [hy n]
    · -- `|yₙ| > ρ₀` eventually: D6.
      rw [not_frequently] at hfr
      obtain ⟨n, hn1, hn2⟩ := ((hD6 R N G φ h hRt (1 / 4) (by norm_num)).and hfr).exists
      have h1 := hn1 (y n) (not_le.mp hn2).le (hyR n)
      linarith [hy n]
  · -- `Rₙ` bounded along a subsequence: Bolzano–Weierstrass and D7.
    rw [Filter.tendsto_atTop] at hRt
    push Not at hRt
    obtain ⟨b, hb⟩ := hRt
    have hfr : ∃ᶠ n in atTop, R n ∈ Icc 0 b :=
      hb.mono fun n hn ↦ ⟨(zero_lt_one.trans (h.one_lt n)).le, hn.le⟩
    obtain ⟨R', -, σ, hσ, hlim⟩ := isCompact_Icc.tendsto_subseq' hfr
    have hD7 := hw.blowup_tendsto_zero_of_tendsto (h.comp_strictMono hσ) hlim hε (1 / 4)
      (by norm_num)
    obtain ⟨n, hn1, hn2⟩ := (hD7.and (hσ.tendsto_atTop.eventually hyε)).exists
    have h1 := hn1 (y (σ n)) hn2 (hyR (σ n))
    linarith [hy (σ n)]

/-- **Paper Proposition 5.6** (blueprint D9): there is `C ≥ 0` such that for all `R > 1`,
`N ≥ 3` and continuous `G` with `‖G‖_** < ∞`, every solution `φ` of the finite-mode Dirichlet
problem on `B_R` (`IsDiscSolution w R N G φ`) satisfies `|φ/(iW)| ≤ C ‖G‖_**` in `B_R`. -/
theorem IsVortexProfile.finite_mode_uniform_estimate (hw : IsVortexProfile w) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (R : ℝ) (N : ℕ) (G φ : ℝ² → ℂ), 1 < R → 3 ≤ N → Continuous G →
      normStarStar w G ≠ ⊤ → IsDiscSolution w R N G φ →
      ∀ x ∈ ball (0 : ℝ²) R, ‖psi w φ x‖ ≤ C * (normStarStar w G).toReal := by
  by_contra hcon
  have H : ∀ n : ℕ, ∃ (R : ℝ) (N : ℕ) (G φ : ℝ² → ℂ), 1 < R ∧ 3 ≤ N ∧ Continuous G ∧
      normStarStar w G ≠ ⊤ ∧ IsDiscSolution w R N G φ ∧
      ∃ x ∈ ball (0 : ℝ²) R, (n : ℝ) * (normStarStar w G).toReal < ‖psi w φ x‖ := by
    intro n
    by_contra hn
    refine hcon ⟨n, n.cast_nonneg, fun R N G φ hR hN hG hGn hD x hx ↦ ?_⟩
    by_contra hlt
    exact hn ⟨R, N, G, φ, hR, hN, hG, hGn, hD, x, hx, not_le.mp hlt⟩
  choose R N G φ hR hN hG hGn hD x hx hlt using H
  -- The normalization `Mₙ = sup_{B_{Rₙ}} |ψₙ|`.
  set M : ℕ → ℝ := fun n ↦ sSup ((fun z ↦ ‖psi w (φ n) z‖) '' ball 0 (R n)) with hMdef
  have hbdd : ∀ n, BddAbove ((fun z ↦ ‖psi w (φ n) z‖) '' ball 0 (R n)) := by
    intro n
    obtain ⟨B, hB⟩ := (hD n).2.2.2.2.1
    exact ⟨B, by rintro _ ⟨z, hz, rfl⟩; exact hB z hz⟩
  have hxM : ∀ n, ‖psi w (φ n) (x n)‖ ≤ M n := fun n ↦
    le_csSup (hbdd n) (mem_image_of_mem _ (hx n))
  have hMpos : ∀ n, 0 < M n := fun n ↦
    (mul_nonneg n.cast_nonneg ENNReal.toReal_nonneg).trans_lt ((hlt n).trans_le (hxM n))
  have hy : ∀ n, ∃ y ∈ ball (0 : ℝ²) (R n), M n / 2 < ‖psi w (φ n) y‖ := by
    intro n
    obtain ⟨_, ⟨z, hz, rfl⟩, hlt'⟩ :=
      exists_lt_of_lt_csSup ((nonempty_of_mem (hx n)).image _) (half_lt_self (hMpos n))
    exact ⟨z, hz, hlt'⟩
  choose y hyR hyM using hy
  -- The normalized sequence is a blow-up sequence.
  have hblow : IsBlowupSeq w R N (fun n ↦ (M n)⁻¹ • G n) (fun n ↦ (M n)⁻¹ • φ n) := by
    refine ⟨hR, hN, fun n ↦ (hG n).const_smul _, fun n ↦ ?_, fun n ↦ (hD n).smul _,
      fun n z hz ↦ ?_, ?_⟩
    · rw [normStarStar_smul]
      exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hGn n)
    · rw [psi_real_smul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (inv_pos.mpr (hMpos n)), inv_mul_le_one₀ (hMpos n)]
      exact le_csSup (hbdd n) (mem_image_of_mem _ hz)
    · have heq : ∀ n, (normStarStar w ((M n)⁻¹ • G n)).toReal =
          (M n)⁻¹ * (normStarStar w (G n)).toReal := fun n ↦ by
        rw [normStarStar_smul, ENNReal.toReal_mul, ENNReal.toReal_ofReal (abs_nonneg _),
          abs_of_pos (inv_pos.mpr (hMpos n))]
      simp_rw [heq]
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
        tendsto_one_div_atTop_nhds_zero_nat
        (Eventually.of_forall fun n ↦ mul_nonneg (inv_pos.mpr (hMpos n)).le
          ENNReal.toReal_nonneg) ?_
      filter_upwards [eventually_ge_atTop 1] with n hn
      have hn' : (0 : ℝ) < n := by exact_mod_cast hn
      rw [inv_mul_eq_div, div_le_div_iff₀ (hMpos n) hn']
      linarith [hlt n, hxM n]
  refine blowup_false hw hblow (fun n ↦ mem_ball_zero_iff.mp (hyR n)) fun n ↦ ?_
  rw [psi_real_smul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (inv_pos.mpr (hMpos n)), inv_mul_eq_div, le_div_iff₀ (hMpos n)]
  linarith [hyM n]

end GLSolvability
