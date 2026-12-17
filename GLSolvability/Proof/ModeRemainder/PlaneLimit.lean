/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GLSolvability.Proof.ModeRemainder.Uniform
public import GLSolvability.Proof.Fourier.Fejer

/-!
# Solvability in the high modes

Node D10 of `BLUEPRINT.md` (Proposition 5.1 of the paper, existence part; Section 6(f) of the
note): for locally Hölder `H` with `‖H‖_** < ∞` and `H/(iW)` of modes `≥ 3`, `Lφ = H` has a
solution `φ ∈ C²(ℝ²)` with `|φ/(iW)| ≤ C ‖H‖_**` off the origin. Solutions of the finite-mode
Dirichlet problem (D2) for the Fejér truncations `H_{Nⱼ}` (F8) on discs `B_{Rⱼ}`, `Rⱼ, Nⱼ → ∞`,
are bounded uniformly by D9 and F8; a subsequence converges (D11) to the solution.

## Main results

* `GLSolvability.IsVortexProfile.high_mode_solvability`
-/

@[expose] public section

open Set Filter Topology Metric

namespace GLSolvability

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

variable {w : ℝ → ℝ}

/-- `|φ| ≤ |φ/(iW)|` off the origin (`|W| < 1`). -/
private theorem norm_le_norm_psi (hw : IsVortexProfile w) (φ : ℝ² → ℂ) {x : ℝ²} (hx : x ≠ 0) :
    ‖φ x‖ ≤ ‖psi w φ x‖ := by
  have hW : Complex.I * vortex w x ≠ 0 := mul_ne_zero Complex.I_ne_zero (hw.vortex_ne_zero hx)
  have hWn : ‖Complex.I * vortex w x‖ ≤ 1 := by
    rw [norm_mul, Complex.norm_I, one_mul, hw.norm_vortex_eq hx]
    exact (hw.lt_one (norm_pos_iff.mpr hx)).le
  calc ‖φ x‖ = ‖psi w φ x‖ * ‖Complex.I * vortex w x‖ := by
        rw [← norm_mul, psi, div_mul_cancel₀ _ hW]
    _ ≤ ‖psi w φ x‖ * 1 := by gcongr
    _ = ‖psi w φ x‖ := mul_one _

/-- D10 from the D9 estimate. -/
private theorem high_mode_solvability_of_uniform (hw : IsVortexProfile w) {C : ℝ}
    (hC : 0 ≤ C)
    (hD9 : ∀ (R : ℝ) (N : ℕ) (G φ : ℝ² → ℂ), 1 < R → 3 ≤ N → Continuous G →
      normStarStar w G ≠ ⊤ → IsDiscSolution w R N G φ →
      ∀ x ∈ ball (0 : ℝ²) R, ‖psi w φ x‖ ≤ C * (normStarStar w G).toReal)
    {H : ℝ² → ℂ} (hH : LocallyHolder H) (hHn : normStarStar w H ≠ ⊤)
    (hHm : HasModesAtLeast (psi w H) 3 (Ioi 0)) :
    ∃ φ : ℝ² → ℂ, ContDiff ℝ 2 φ ∧ (∀ x, linearizedOp w φ x = H x) ∧
      ∀ x : ℝ², x ≠ 0 → ‖psi w φ x‖ ≤ C * (normStarStar w H).toReal := by
  have hHc := hH.continuous
  -- The data: Fejér truncations `Gⱼ = H_{j+3}` (F8), and D2 solutions on `B_{j+2}`.
  set G : ℕ → ℝ² → ℂ := fun j ↦ fejerTruncation (j + 3) H with hGdef
  have hGh : ∀ j, LocallyHolder (G j) := fun j ↦ locallyHolder_fejerTruncation hH _
  have hGle : ∀ j, normStarStar w (G j) ≤ normStarStar w H := fun j ↦
    hw.normStarStar_fejerTruncation_le hHc _
  have hGn : ∀ j, normStarStar w (G j) ≠ ⊤ := fun j ↦ ne_top_of_le_ne_top hHn (hGle j)
  have hex : ∀ j : ℕ, ∃ φ, IsDiscSolution w ((j : ℝ) + 2) (j + 3) (G j) φ := fun j ↦
    hw.finite_mode_dirichlet (by positivity) (hGh j) (hGn j)
      (hw.isFiniteAngularSum_psi_fejerTruncation hHc _)
      (hw.hasModesAtLeast_psi_fejerTruncation hHc _ hHm)
  choose φ hφ using hex
  set B := C * (normStarStar w H).toReal with hBdef
  -- D9 and F8: `|ψⱼ| ≤ C ‖H‖_**` on `B_{j+2}`, hence `|φⱼ| ≤ C ‖H‖_**` there.
  have hψ : ∀ j : ℕ, ∀ x ∈ ball (0 : ℝ²) ((j : ℝ) + 2), ‖psi w (φ j) x‖ ≤ B := fun j x hx ↦
    (hD9 _ _ _ _ (by linarith [(j.cast_nonneg : (0 : ℝ) ≤ j)]) (by omega) (hGh j).continuous
      (hGn j) (hφ j) x hx).trans
      (mul_le_mul_of_nonneg_left (ENNReal.toReal_mono hHn (hGle j)) hC)
  have hφb : ∀ j : ℕ, ∀ x ∈ ball (0 : ℝ²) ((j : ℝ) + 2), ‖φ j x‖ ≤ B := by
    intro j x hx
    by_cases hx0 : x = 0
    · subst hx0
      have hc : ContinuousAt (φ j) 0 := ((hφ j).2.1 0 hx).continuousAt
      have hev : ∀ᶠ y in 𝓝[≠] (0 : ℝ²), ‖φ j y‖ ≤ B := by
        filter_upwards [nhdsWithin_le_nhds (ball_mem_nhds _ (by positivity : (0 : ℝ) < j + 2)),
          self_mem_nhdsWithin] with y hy hy0
        exact (norm_le_norm_psi hw _ hy0).trans (hψ j y hy)
      exact le_of_tendsto (hc.norm.mono_left nhdsWithin_le_nhds) hev
    · exact (norm_le_norm_psi hw _ hx0).trans (hψ j x hx)
  -- D11 on `Ω = ℝ²`, `Ωⱼ = B_{j+2}`.
  have hexh : ∀ K ⊆ (univ : Set ℝ²), IsCompact K →
      ∀ᶠ j : ℕ in atTop, K ⊆ ball (0 : ℝ²) ((j : ℝ) + 2) := by
    intro K _ hK
    obtain ⟨r, hr⟩ := hK.isBounded.subset_closedBall 0
    filter_upwards [tendsto_natCast_atTop_atTop.eventually_gt_atTop r] with j hj
    exact hr.trans (closedBall_subset_ball (by linarith))
  have hlim : TendstoLocallyUniformlyOn G H atTop univ := by
    rw [tendstoLocallyUniformlyOn_univ]
    intro u hu x
    obtain ⟨t, ht, hev⟩ := tendstoLocallyUniformly_fejerTruncation hHc u hu x
    exact ⟨t, ht, (tendsto_add_atTop_nat 3).eventually hev⟩
  obtain ⟨σ, φ', hσ, hconv, hφ', hL⟩ := hw.linearizedOp_compactness isOpen_univ
    (Ωₙ := fun j ↦ ball (0 : ℝ²) ((j : ℝ) + 2)) (fun _ ↦ isOpen_ball) hexh
    (fun j x hx ↦ (hφ j).2.1 x hx) (fun j ↦ (hGh j).continuous.continuousOn)
    (fun j x hx ↦ (hφ j).2.2.1 x hx)
    (fun K _ hK ↦ ⟨B, (hexh K (subset_univ K) hK).mono fun j hj x hx ↦ hφb j x (hj hx)⟩)
    hlim (fun x _ ↦ hH.holder_nhds x)
  refine ⟨φ', contDiffOn_univ.mp hφ', fun x ↦ hL x (mem_univ x), fun x hx ↦ ?_⟩
  -- The bound passes to the pointwise limit.
  have ht : Tendsto (fun j ↦ psi w (φ (σ j)) x) atTop (𝓝 (psi w φ' x)) :=
    (hconv.tendsto_at (mem_univ x)).div_const _
  refine le_of_tendsto ht.norm ?_
  filter_upwards [hσ.tendsto_atTop.eventually (hexh {x} (subset_univ _) isCompact_singleton)]
    with j hj
  exact hψ (σ j) x (hj (mem_singleton x))

/-- **Paper Proposition 5.1, existence part** (blueprint D10): there is `C ≥ 0` such that for
every locally Hölder `H` with `‖H‖_** < ∞` and `H/(iW)` of modes `≥ 3`, the equation `Lφ = H` has
a solution `φ ∈ C²(ℝ²)` with `|φ/(iW)| ≤ C ‖H‖_**` off the origin. -/
theorem IsVortexProfile.high_mode_solvability (hw : IsVortexProfile w) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ H : ℝ² → ℂ, LocallyHolder H → normStarStar w H ≠ ⊤ →
      HasModesAtLeast (psi w H) 3 (Ioi 0) →
      ∃ φ : ℝ² → ℂ, ContDiff ℝ 2 φ ∧ (∀ x, linearizedOp w φ x = H x) ∧
        ∀ x : ℝ², x ≠ 0 → ‖psi w φ x‖ ≤ C * (normStarStar w H).toReal := by
  obtain ⟨C, hC, hD9⟩ := hw.finite_mode_uniform_estimate
  exact ⟨C, hC, fun H hH hHn hHm ↦ high_mode_solvability_of_uniform hw hC hD9 hH hHn hHm⟩

end GLSolvability
