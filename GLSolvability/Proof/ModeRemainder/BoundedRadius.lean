/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GLSolvability.Proof.ModeRemainder.Blowup
public import GLSolvability.Proof.ModeRemainder.Limits
public import GLSolvability.Proof.ModeRemainder.DiscUniqueness
public import GLSolvability.Proof.Elliptic.Barrier
public import GLSolvability.Proof.Setup.Norms

/-!
# Blow-up sequences with bounded radii

Node D7 of `BLUEPRINT.md` (proof of Proposition 5.6 of the paper). For a blow-up sequence
(`IsBlowupSeq`) with `Rₙ → R' < ∞`, `φₙ/(iW) → 0` uniformly on `ε ≤ |x| < Rₙ` for each `ε > 0`:
E7 applied to the real components of `Δφₙ = Gₙ − (1 − |W|²)φₙ + 2⟪W, φₙ⟫W`, with the exterior
disc outside `B_{Rₙ}` at unit scale, gives `|φₙ| ≤ C (Rₙ − |x|)` uniformly; the D11 limit then
satisfies the barrier form of D3 on `B_{R'}` and vanishes. The case `R' = 1` is included.

## Main results

* `GLSolvability.IsVortexProfile.blowup_tendsto_zero_of_tendsto`
-/

@[expose] public section

open Set Filter Topology Metric
open scoped Laplacian InnerProductSpace

namespace GLSolvability

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

variable {w : ℝ → ℝ} {R : ℕ → ℝ} {N : ℕ → ℕ} {G φ : ℕ → ℝ² → ℂ}

/-! ### Pointwise bounds -/

/-- `|W| ≤ 1` everywhere. -/
private theorem norm_vortex_le_one (hw : IsVortexProfile w) (x : ℝ²) : ‖vortex w x‖ ≤ 1 := by
  by_cases hx : x = 0
  · simp [vortex, hx]
  · rw [hw.norm_vortex_eq hx]
    exact (hw.lt_one (norm_pos_iff.2 hx)).le

/-- `|Δφ| ≤ g + 3` where `Lφ = G`, `|G| ≤ g` and `|φ| ≤ 1`. -/
private theorem norm_laplacian_le (hw : IsVortexProfile w) {f F : ℝ² → ℂ} {x : ℝ²} {g : ℝ}
    (hL : linearizedOp w f x = F x) (hF : ‖F x‖ ≤ g) (hf : ‖f x‖ ≤ 1) : ‖Δ f x‖ ≤ g + 3 := by
  have hΔ : Δ f x = F x - ((1 - ‖vortex w x‖ ^ 2 : ℝ) : ℂ) * f x
      + 2 * (⟪vortex w x, f x⟫_ℝ : ℂ) * vortex w x := by
    rw [← hL, linearizedOp]; ring
  have hW := norm_vortex_le_one hw x
  have hW0 := norm_nonneg (vortex w x)
  have hf0 := norm_nonneg (f x)
  have h1 : ‖((1 - ‖vortex w x‖ ^ 2 : ℝ) : ℂ) * f x‖ ≤ 1 := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by nlinarith)]
    nlinarith
  have h2 : ‖2 * (⟪vortex w x, f x⟫_ℝ : ℂ) * vortex w x‖ ≤ 2 := by
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_two]
    have hi := abs_real_inner_le_norm (vortex w x) (f x)
    have hi' : |⟪vortex w x, f x⟫_ℝ| ≤ 1 := hi.trans (by nlinarith)
    nlinarith [abs_nonneg ⟪vortex w x, f x⟫_ℝ]
  rw [hΔ]
  calc ‖F x - ((1 - ‖vortex w x‖ ^ 2 : ℝ) : ℂ) * f x
        + 2 * (⟪vortex w x, f x⟫_ℝ : ℂ) * vortex w x‖
      ≤ ‖F x‖ + ‖((1 - ‖vortex w x‖ ^ 2 : ℝ) : ℂ) * f x‖
        + ‖2 * (⟪vortex w x, f x⟫_ℝ : ℂ) * vortex w x‖ :=
        (norm_add_le _ _).trans (add_le_add_left (norm_sub_le _ _) _)
    _ ≤ g + 3 := by linarith

/-! ### The barrier -/

/-- E7 from the boundary circle of `B_ρ` at unit scale: `|v x| ≤ C (1 + F) (ρ − |x|)` for
`ρ − 1 < |x| < ρ`, for `Δv = f` in `B_ρ`, `v = 0` on `∂B_ρ`, `|v| ≤ 1`, `|f| ≤ F`. -/
private theorem exists_component_barrier :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (ρ F : ℝ) (v f : ℝ² → ℝ), 1 < ρ →
      ContinuousOn v (closedBall 0 ρ) → (∀ x ∈ ball (0 : ℝ²) ρ, ContDiffAt ℝ 2 v x) →
      (∀ x ∈ ball (0 : ℝ²) ρ, Δ v x = f x) → (∀ x : ℝ², ‖x‖ = ρ → v x = 0) →
      (∀ x ∈ ball (0 : ℝ²) ρ, |v x| ≤ 1) → (∀ x ∈ ball (0 : ℝ²) ρ, |f x| ≤ F) →
      ∀ x : ℝ², ρ - 1 < ‖x‖ → ‖x‖ < ρ → |v x| ≤ C * (1 + F) * (ρ - ‖x‖) := by
  obtain ⟨C, hC⟩ := boundary_distance_barrier (Λ := 0) (c₀ := 1) le_rfl one_pos
  refine ⟨max C 0, le_max_right _ _, fun ρ F v f hρ hcont hv heq hzero hU hF x hx1 hx2 ↦ ?_⟩
  have hr : 0 < ‖x‖ := by linarith
  set u : ℝ² := ‖x‖⁻¹ • x with hu
  have hun : ‖u‖ = 1 := by rw [hu, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hr.ne']
  have hxu : x = ‖x‖ • u := by rw [hu, smul_smul, mul_inv_cancel₀ hr.ne', one_smul]
  clear_value u
  set z : ℝ² := (ρ + 1) • u with hz
  have hdist (a : ℝ) : dist (a • u) z = |a - (ρ + 1)| := by
    rw [dist_eq_norm, hz, ← sub_smul, norm_smul, hun, mul_one, Real.norm_eq_abs]
  have hnz : ‖z‖ = ρ + 1 := by
    rw [hz, norm_smul, hun, mul_one, Real.norm_of_nonneg (by linarith)]
  have hdisj : Disjoint (ball z 1) (ball (0 : ℝ²) ρ) := by
    refine Set.disjoint_left.mpr fun p hp hpA ↦ ?_
    have h1 := norm_sub_norm_le z p
    rw [← dist_eq_norm, dist_comm] at h1
    have h2 : ‖p‖ < ρ := mem_ball_zero_iff.mp hpA
    linarith [mem_ball.mp hp]
  have hyz : dist (ρ • u) z = 1 := by
    rw [hdist, show ρ - (ρ + 1) = -1 by ring, abs_neg, abs_one]
  have hpt : ρ • u + ((ρ - ‖x‖) / 1) • (ρ • u - z) = x := by
    rw [hz, ← sub_smul, smul_smul, ← add_smul]
    conv_rhs => rw [hxu]
    congr 1
    ring
  have hmem : x ∈ ball (0 : ℝ²) ρ ∩ ball z (1 + 1) := by
    refine ⟨mem_ball_zero_iff.mpr hx2, mem_ball.mpr ?_⟩
    rw [hxu, hdist, abs_of_nonpos (by linarith)]
    linarith
  have hclos : closure (ball (0 : ℝ²) ρ ∩ ball z (1 + 1)) ⊆ closedBall 0 ρ :=
    closure_minimal (inter_subset_left.trans ball_subset_closedBall) isClosed_closedBall
  have hfr : frontier (ball (0 : ℝ²) ρ) = sphere 0 ρ := frontier_ball 0 (by linarith)
  have hF0 : 0 ≤ F := (abs_nonneg _).trans (hF x (mem_ball_zero_iff.mpr hx2))
  have h := hC (ball (0 : ℝ²) ρ) (ρ • u) z 1 1 1 F v (fun _ ↦ 0) f (fun _ ↦ 0) isOpen_ball
    one_pos (by norm_num) hdisj hyz (fun p hp ↦ hv p hp.1) (hcont.mono hclos)
    (fun p hp ↦ by simp [heq p hp.1]) (fun _ _ ↦ le_rfl)
    (fun p hp ↦ hzero p (mem_sphere_zero_iff_norm.mp (hfr ▸ hp.1)))
    (fun p hp ↦ hU p hp.1) (fun p hp ↦ hF p hp.1) (fun _ _ ↦ by simp)
    (ρ - ‖x‖) (by linarith) (by linarith) (by rw [hpt]; exact subset_closure hmem)
  rw [hpt] at h
  refine h.trans ?_
  rw [div_one, one_mul]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (le_max_left _ _) (by linarith)) (by linarith)

/-- The barrier for a solution of `Lφ = G` on `B_ρ` vanishing on `∂B_ρ`, with `|φ| ≤ 1` and
`|G| ≤ g`: `|φ x| ≤ (2C(g + 4) + 1)(ρ − |x|)` in `B_ρ`, `C` absolute. -/
private theorem exists_disc_barrier (hw : IsVortexProfile w) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (ρ g : ℝ) (F f : ℝ² → ℂ), 1 < ρ →
      ContinuousOn f (closedBall 0 ρ) → (∀ x ∈ ball (0 : ℝ²) ρ, ContDiffAt ℝ 2 f x) →
      (∀ x ∈ ball (0 : ℝ²) ρ, linearizedOp w f x = F x) → (∀ x : ℝ², ‖x‖ = ρ → f x = 0) →
      (∀ x ∈ ball (0 : ℝ²) ρ, ‖f x‖ ≤ 1) → (∀ x ∈ ball (0 : ℝ²) ρ, ‖F x‖ ≤ g) →
      ∀ x ∈ ball (0 : ℝ²) ρ, ‖f x‖ ≤ (2 * C * (g + 4) + 1) * (ρ - ‖x‖) := by
  obtain ⟨C, hC0, hC⟩ := exists_component_barrier
  refine ⟨C, hC0, fun ρ g F f hρ hc hd hL hb h1 hG x hx ↦ ?_⟩
  have hxρ : ‖x‖ < ρ := mem_ball_zero_iff.mp hx
  have hg : 0 ≤ g := (norm_nonneg _).trans (hG x hx)
  have hK : 1 ≤ 2 * C * (g + 4) + 1 := by nlinarith
  rcases le_or_gt ‖x‖ (ρ - 1) with hle | hlt
  · calc ‖f x‖ ≤ 1 := h1 x hx
      _ ≤ 1 * (ρ - ‖x‖) := by linarith
      _ ≤ _ := mul_le_mul_of_nonneg_right hK (by linarith)
  have hΔ : ∀ y ∈ ball (0 : ℝ²) ρ, ‖Δ f y‖ ≤ g + 3 := fun y hy ↦
    norm_laplacian_le hw (hL y hy) (hG y hy) (h1 y hy)
  have hre := hC ρ (g + 3) (fun y ↦ (f y).re) (fun y ↦ (Δ f y).re) hρ
    (Complex.continuous_re.comp_continuousOn hc)
    (fun y hy ↦ Complex.reCLM.contDiff.contDiffAt.comp y (hd y hy))
    (fun y hy ↦ by
      have := (hd y hy).laplacian_CLM_comp_left (l := Complex.reCLM)
      simpa [Function.comp_def] using this)
    (fun y hy ↦ by simp [hb y hy])
    (fun y hy ↦ (Complex.abs_re_le_norm _).trans (h1 y hy))
    (fun y hy ↦ (Complex.abs_re_le_norm _).trans (hΔ y hy)) x hlt hxρ
  have him := hC ρ (g + 3) (fun y ↦ (f y).im) (fun y ↦ (Δ f y).im) hρ
    (Complex.continuous_im.comp_continuousOn hc)
    (fun y hy ↦ Complex.imCLM.contDiff.contDiffAt.comp y (hd y hy))
    (fun y hy ↦ by
      have := (hd y hy).laplacian_CLM_comp_left (l := Complex.imCLM)
      simpa [Function.comp_def] using this)
    (fun y hy ↦ by simp [hb y hy])
    (fun y hy ↦ (Complex.abs_im_le_norm _).trans (h1 y hy))
    (fun y hy ↦ (Complex.abs_im_le_norm _).trans (hΔ y hy)) x hlt hxρ
  have hd0 : 0 ≤ ρ - ‖x‖ := by linarith
  calc ‖f x‖ ≤ |(f x).re| + |(f x).im| := Complex.norm_le_abs_re_add_abs_im _
    _ ≤ C * (1 + (g + 3)) * (ρ - ‖x‖) + C * (1 + (g + 3)) * (ρ - ‖x‖) := add_le_add hre him
    _ ≤ (2 * C * (g + 4) + 1) * (ρ - ‖x‖) := by nlinarith

/-! ### Blow-up sequences -/

/-- The barrier, uniform in `n` (for large `n`): `|φₙ x| ≤ K (Rₙ − |x|)` in `B_{Rₙ}`. -/
private theorem exists_barrier (hw : IsVortexProfile w) (h : IsBlowupSeq w R N G φ) :
    ∃ K : ℝ, ∀ᶠ n in atTop, ∀ x ∈ ball (0 : ℝ²) (R n), ‖φ n x‖ ≤ K * (R n - ‖x‖) := by
  obtain ⟨C, -, hC⟩ := exists_disc_barrier hw
  refine ⟨2 * C * (1 + 4) + 1, ?_⟩
  filter_upwards [h.tendsto.eventually (gt_mem_nhds one_pos)] with n hn
  have hd := h.disc n
  exact hC (R n) 1 (G n) (φ n) (h.one_lt n) hd.1 hd.2.1 hd.2.2.1 hd.2.2.2.1
    (IsBlowupSeq.norm_le_one hw h n)
    (fun x _ ↦ (hw.norm_le_of_normStarStar (h.ne_top n) x).trans hn.le)

/-- Along a subsequence, `ψₙ → 0` locally uniformly on `B_{R'} \ {0}`: the D11 limit satisfies
the barrier form of D3 on `B_{R'}`. -/
private theorem exists_tendsto_psi_zero (hw : IsVortexProfile w) (h : IsBlowupSeq w R N G φ)
    {R' : ℝ} (hR : Tendsto R atTop (𝓝 R')) :
    ∃ σ : ℕ → ℕ, StrictMono σ ∧
      TendstoLocallyUniformlyOn (fun n ↦ psi w (φ (σ n))) 0 atTop (ball (0 : ℝ²) R' \ {0}) := by
  have hR' : 1 ≤ R' := ge_of_tendsto hR (Eventually.of_forall fun n ↦ (h.one_lt n).le)
  have hR'0 : 0 < R' := by linarith
  have hexh : ∀ K ⊆ ball (0 : ℝ²) R', IsCompact K → ∀ᶠ n in atTop, K ⊆ ball 0 (R n) := by
    intro K hK hKc
    obtain ⟨r', hr', hKr⟩ := exists_lt_subset_ball hKc.isClosed hK
    filter_upwards [hR.eventually (lt_mem_nhds hr')] with n hn
    exact hKr.trans (ball_subset_ball hn.le)
  have hGlim : TendstoLocallyUniformlyOn G 0 atTop (ball (0 : ℝ²) R') := by
    refine TendstoUniformlyOn.tendstoLocallyUniformlyOn ?_
    rw [Metric.tendstoUniformlyOn_iff]
    intro δ hδ
    filter_upwards [h.tendsto.eventually (gt_mem_nhds hδ)] with n hn x _
    rw [Pi.zero_apply, dist_zero_left]
    exact (hw.norm_le_of_normStarStar (h.ne_top n) x).trans_lt hn
  obtain ⟨σ, φ', hσ, hconv, hcd, hL'⟩ := hw.linearizedOp_compactness isOpen_ball
    (Ωₙ := fun n ↦ ball 0 (R n)) (fun _ ↦ isOpen_ball) hexh (φ := φ) (G := G) (g := 0)
    (fun n x hx ↦ (h.disc n).2.1 x hx) (fun n ↦ (h.continuous n).continuousOn)
    (fun n x hx ↦ (h.disc n).2.2.1 x hx)
    (fun K hK hKc ↦ ⟨1, by
      filter_upwards [hexh K hK hKc] with n hn x hx
      exact IsBlowupSeq.norm_le_one hw h n x (hn hx)⟩)
    hGlim (fun _ _ ↦ ⟨univ, univ_mem, 0, 1, one_pos, fun _ _ _ _ ↦ by simp⟩)
  obtain ⟨K, hK⟩ := exists_barrier hw h
  have hball : ∀ x ∈ ball (0 : ℝ²) R', ∀ᶠ n in atTop, x ∈ ball (0 : ℝ²) (R (σ n)) :=
    fun x hx ↦ hσ.tendsto_atTop.eventually
      ((hexh {x} (singleton_subset_iff.2 hx) isCompact_singleton).mono fun _ hn ↦ hn rfl)
  have hbar : ∀ x ∈ ball (0 : ℝ²) R', ‖φ' x‖ ≤ K * (R' - ‖x‖) := by
    intro x hx
    refine le_of_tendsto_of_tendsto (hconv.tendsto_at hx).norm
      (((hR.comp hσ.tendsto_atTop).sub_const ‖x‖).const_mul K) ?_
    filter_upwards [hσ.tendsto_atTop.eventually hK, hball x hx] with n hn hxn
    exact hn x hxn
  have hψ1 : ∀ x ∈ ball (0 : ℝ²) R', ‖psi w φ' x‖ ≤ 1 := by
    intro x hx
    refine le_of_tendsto ((hconv.tendsto_at hx).div_const (Complex.I * vortex w x)).norm ?_
    filter_upwards [hball x hx] with n hxn
    exact h.le_one (σ n) x hxn
  have hpsi := hw.tendstoLocallyUniformlyOn_psi isOpen_ball hconv
  have hm : HasModesAtLeast (psi w φ') 3 (Ioo 0 R') := by
    refine hasModesAtLeast_of_tendstoLocallyUniformlyOn (isOpen_ball.sdiff isClosed_singleton)
      ?_ hpsi ?_ ?_
    · intro r hr
      refine ⟨hr.1, fun x hx ↦ ⟨?_, ?_⟩⟩
      · rw [mem_ball_zero_iff, mem_sphere_zero_iff_norm.1 hx]
        exact hr.2
      · rintro rfl
        rw [mem_sphere_zero_iff_norm, norm_zero] at hx
        linarith [hr.1]
    · intro r hr
      filter_upwards [hσ.tendsto_atTop.eventually (hR.eventually (lt_mem_nhds hr.2))] with n hn
      have hsub : sphere (0 : ℝ²) r ⊆ closedBall 0 (R (σ n)) := fun x hx ↦ by
        rw [mem_closedBall_zero_iff, mem_sphere_zero_iff_norm.1 hx]
        exact hn.le
      show ContinuousOn (fun x ↦ φ (σ n) x / (Complex.I * vortex w x)) _
      exact ((h.disc (σ n)).1.mono hsub).div
        (continuous_const.mul hw.contDiff_vortex.continuous).continuousOn
        fun x hx ↦ mul_ne_zero Complex.I_ne_zero (hw.vortex_ne_zero (ne_of_mem_sphere hx hr.1.ne'))
    · intro r hr
      filter_upwards [hσ.tendsto_atTop.eventually (hR.eventually (lt_mem_nhds hr.2))] with n hn
      intro r' hr' j hj
      rw [mem_singleton_iff] at hr'
      subst hr'
      exact (h.disc (σ n)).2.2.2.2.2.2.1 r' ⟨hr.1, hn.le⟩ j hj
  have hzero := hw.eqOn_zero_of_disc_of_le hR'0
    (fun x hx ↦ hcd.contDiffAt (isOpen_ball.mem_nhds hx)) (fun x hx ↦ by simpa using hL' x hx)
    hbar ⟨1, hψ1⟩ hm
  refine ⟨σ, hσ, hpsi.congr_right fun x hx ↦ ?_⟩
  simp [psi, hzero hx.1]

/-- Blueprint D7: for a blow-up sequence with radii `Rₙ → R'`, `φₙ/(iW) → 0` uniformly on the
annuli `ε ≤ |x| < Rₙ`, for each `ε > 0`. -/
theorem IsVortexProfile.blowup_tendsto_zero_of_tendsto (hw : IsVortexProfile w)
    (h : IsBlowupSeq w R N G φ) {R' : ℝ} (hR : Tendsto R atTop (𝓝 R')) {ε : ℝ} (hε : 0 < ε) :
    ∀ δ > 0, ∀ᶠ n in atTop, ∀ x : ℝ², ε ≤ ‖x‖ → ‖x‖ < R n → ‖psi w (φ n) x‖ ≤ δ := by
  intro δ hδ
  by_contra hcon
  rw [not_eventually] at hcon
  obtain ⟨σ₀, hσ₀, hy⟩ := extraction_of_frequently_atTop hcon
  have hex : ∀ n, ∃ y : ℝ², ε ≤ ‖y‖ ∧ ‖y‖ < R (σ₀ n) ∧ δ < ‖psi w (φ (σ₀ n)) y‖ := by
    intro n
    have := hy n
    push Not at this
    exact this
  choose y hy1 hy2 hy3 using hex
  obtain ⟨B, hB⟩ := hR.bddAbove_range
  have hyB : ∀ n, y n ∈ closedBall (0 : ℝ²) B := fun n ↦
    mem_closedBall_zero_iff.2 ((hy2 n).le.trans (hB ⟨σ₀ n, rfl⟩))
  obtain ⟨y', -, σ₁, hσ₁, hyc⟩ := tendsto_subseq_of_bounded isBounded_closedBall hyB
  have hτ : StrictMono (fun n ↦ σ₀ (σ₁ n)) := hσ₀.comp hσ₁
  have hRτ : Tendsto (fun n ↦ R (σ₀ (σ₁ n))) atTop (𝓝 R') := hR.comp hτ.tendsto_atTop
  have hnorm : Tendsto (fun n ↦ ‖y (σ₁ n)‖) atTop (𝓝 ‖y'‖) := hyc.norm
  have hy'ε : ε ≤ ‖y'‖ := ge_of_tendsto hnorm (Eventually.of_forall fun n ↦ hy1 _)
  have hy'R : ‖y'‖ ≤ R' :=
    le_of_tendsto_of_tendsto hnorm hRτ (Eventually.of_forall fun n ↦ (hy2 _).le)
  have h' := h.comp_strictMono hτ
  rcases hy'R.lt_or_eq with hlt | heq
  · -- interior limit point: the limit vanishes
    obtain ⟨σ₂, hσ₂, hconv⟩ := exists_tendsto_psi_zero hw h' hRτ
    have hy'0 : y' ≠ 0 := norm_pos_iff.1 (hε.trans_le hy'ε)
    have hy'mem : y' ∈ ball (0 : ℝ²) R' \ {0} :=
      ⟨mem_ball_zero_iff.2 hlt, fun h0 ↦ hy'0 (mem_singleton_iff.1 h0)⟩
    have hyc₂ : Tendsto (fun n ↦ y (σ₁ (σ₂ n))) atTop (𝓝 y') := hyc.comp hσ₂.tendsto_atTop
    have hlim := hconv.tendsto_comp continuousWithinAt_const hy'mem
      (tendsto_nhdsWithin_iff.2 ⟨hyc₂,
        hyc₂.eventually ((isOpen_ball.sdiff isClosed_singleton).mem_nhds hy'mem)⟩)
    obtain ⟨n, hn⟩ := (hlim.norm.eventually (gt_mem_nhds (by simpa using hδ))).exists
    exact lt_asymm (hy3 (σ₁ (σ₂ n))) (by simpa using hn)
  · -- boundary limit point: the barrier
    obtain ⟨K, hK⟩ := exists_barrier hw h'
    have hwε : 0 < w ε := hw.pos hε
    have hd : Tendsto (fun n ↦ K * (R (σ₀ (σ₁ n)) - ‖y (σ₁ n)‖) / w ε) atTop (𝓝 0) := by
      have := ((hRτ.sub hnorm).const_mul K).div_const (w ε)
      rwa [heq, sub_self, mul_zero, zero_div] at this
    obtain ⟨n, hn1, hn2⟩ := ((hd.eventually (gt_mem_nhds hδ)).and hK).exists
    have hx0 : y (σ₁ n) ≠ 0 := norm_pos_iff.1 (hε.trans_le (hy1 _))
    have hwle : w ε ≤ w ‖y (σ₁ n)‖ :=
      hw.strictMonoOn.monotoneOn (mem_Ici.2 hε.le) (mem_Ici.2 (norm_nonneg _)) (hy1 _)
    have hφb : ‖φ (σ₀ (σ₁ n)) (y (σ₁ n))‖ ≤ K * (R (σ₀ (σ₁ n)) - ‖y (σ₁ n)‖) :=
      hn2 (y (σ₁ n)) (mem_ball_zero_iff.2 (hy2 _))
    have hψb : ‖psi w (φ (σ₀ (σ₁ n))) (y (σ₁ n))‖
        ≤ K * (R (σ₀ (σ₁ n)) - ‖y (σ₁ n)‖) / w ε := by
      rw [psi, norm_div, norm_mul, Complex.norm_I, one_mul, hw.norm_vortex_eq hx0]
      calc ‖φ (σ₀ (σ₁ n)) (y (σ₁ n))‖ / w ‖y (σ₁ n)‖
          ≤ ‖φ (σ₀ (σ₁ n)) (y (σ₁ n))‖ / w ε :=
            div_le_div_of_nonneg_left (norm_nonneg _) hwε hwle
        _ ≤ _ := div_le_div_of_nonneg_right hφb hwε.le
    linarith [hy3 (σ₁ n)]

end GLSolvability
