/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GLSolvability.Proof.ModeRemainder.Blowup
public import GLSolvability.Proof.ModeRemainder.Limits
public import GLSolvability.Proof.ModeRemainder.Rescaling
public import GLSolvability.Proof.ModeRemainder.Liouville
public import GLSolvability.Proof.Fourier.Reduction
public import GLSolvability.Proof.Elliptic.Compactness
public import GLSolvability.Proof.Setup.Norms

/-!
# No concentration at the origin

Node D8 of `BLUEPRINT.md` (proof of Proposition 5.6 of the paper). A blow-up sequence
(`IsBlowupSeq`) has no points `xₙ → 0` with `|φₙ/(iW)(xₙ)| ≥ 1/2`: the rescaled quotients
`qₙ(y) = ψₙ(|xₙ| y)` solve `reducedOp` with coefficients converging to those of the model (5.20)
(V8, V12), with forcing at most `C |xₙ| ‖Gₙ‖_** / |y| → 0` (G4); E6 on `ℝ² \ {0}` gives a bounded
limit with modes `≥ 3` solving (5.20), which vanishes by D4, while `|q(xₙ/|xₙ|)| ≥ 1/2` persists
along a subsequence.

## Main results

* `GLSolvability.IsVortexProfile.blowup_no_concentration`
-/

@[expose] public section

open Set Filter Topology Metric
open scoped Laplacian NNReal

namespace GLSolvability

open ReducedOpForm

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

variable {w : ℝ → ℝ} {R : ℕ → ℝ} {N : ℕ → ℕ} {G φ : ℕ → ℝ² → ℂ}

/-- A compact subset of `ℝ² \ {0}` lies in a closed annulus. -/
private theorem exists_annulus_of_isCompact {K : Set ℝ²} (hK : IsCompact K) (hK0 : K ⊆ {0}ᶜ) :
    ∃ δ M : ℝ, 0 < δ ∧ ∀ y ∈ K, δ ≤ ‖y‖ ∧ ‖y‖ ≤ M := by
  obtain ⟨M, hM⟩ := isBounded_iff_forall_norm_le.mp hK.isBounded
  rcases K.eq_empty_or_nonempty with rfl | hne
  · exact ⟨1, 0, one_pos, by simp⟩
  obtain ⟨y₀, hy₀, hmin⟩ := hK.exists_isMinOn hne continuous_norm.continuousOn
  exact ⟨‖y₀‖, M, norm_pos_iff.mpr (hK0 hy₀), fun y hy ↦ ⟨hmin hy, hM y hy⟩⟩

/-- Locally uniform convergence on `ℝ² \ {0}` from uniform bounds on closed annuli. -/
private theorem tendstoLocallyUniformlyOn_compl_zero {X : Type*} [NormedAddCommGroup X]
    {F : ℕ → ℝ² → X} {f : ℝ² → X}
    (h : ∀ δ M : ℝ, 0 < δ → ∃ a : ℕ → ℝ, Tendsto a atTop (𝓝 0) ∧
      ∀ᶠ n in atTop, ∀ y : ℝ², δ ≤ ‖y‖ → ‖y‖ ≤ M → ‖F n y - f y‖ ≤ a n) :
    TendstoLocallyUniformlyOn F f atTop {0}ᶜ := by
  rw [tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_compl_singleton]
  intro K hK0 hK
  obtain ⟨δ, M, hδ, hKb⟩ := exists_annulus_of_isCompact hK hK0
  obtain ⟨a, ha, hb⟩ := h δ M hδ
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  filter_upwards [hb, ha.eventually (gt_mem_nhds hε)] with n hn han y hy
  rw [dist_comm, dist_eq_norm]
  exact (hn y (hKb y hy).1 (hKb y hy).2).trans_lt han

/-- Eventually `λₙ M < 1` when `λₙ → 0`. -/
private theorem eventually_mul_lt_one {lam : ℕ → ℝ} (hlam : Tendsto lam atTop (𝓝 0))
    (hpos : ∀ n, 0 < lam n) (M : ℝ) : ∀ᶠ n in atTop, ∀ s : ℝ, s ≤ M → lam n * s < 1 := by
  have hp : (0 : ℝ) < 1 / (|M| + 1) := by positivity
  filter_upwards [hlam.eventually (gt_mem_nhds hp)] with n hn s hs
  have h1 : lam n * (|M| + 1) < 1 := by rwa [lt_div_iff₀ (by positivity)] at hn
  have h2 : lam n * s ≤ lam n * |M| :=
    mul_le_mul_of_nonneg_left (hs.trans (le_abs_self M)) (hpos n).le
  nlinarith [hpos n]

/-- Blueprint D8: a blow-up sequence has no points `xₙ → 0` in `B_{Rₙ} \ {0}` with
`|φₙ/(iW)(xₙ)| ≥ 1/2` for every `n`. -/
theorem IsVortexProfile.blowup_no_concentration (hw : IsVortexProfile w)
    (h : IsBlowupSeq w R N G φ) {x : ℕ → ℝ²} (hx0 : ∀ n, x n ≠ 0) (hxR : ∀ n, ‖x n‖ < R n)
    (hx : Tendsto x atTop (𝓝 0)) : ¬ ∀ n, 1 / 2 ≤ ‖psi w (φ n) (x n)‖ := by
  -- `‖xₙ‖ < Rₙ` is not needed: `xₙ → 0` and `Rₙ > 1`
  have _ := hxR
  intro hhalf
  -- the scales `λₙ = |xₙ|`
  set lam : ℕ → ℝ := fun n ↦ ‖x n‖ with hlam
  have hlam0 : ∀ n, 0 < lam n := fun n ↦ norm_pos_iff.mpr (hx0 n)
  have hlamt : Tendsto lam atTop (𝓝 0) := by simpa using hx.norm
  -- the rescaled problems
  set q : ℕ → ℝ² → ℂ := fun n y ↦ psi w (φ n) (lam n • y) with hq
  set β : ℕ → ℝ → ℝ := fun n r ↦ lam n * (deriv w (lam n * r) / w (lam n * r)) with hβ
  set γ : ℕ → ℝ → ℝ := fun n r ↦ lam n ^ 2 * w (lam n * r) ^ 2 with hγ
  set f : ℕ → ℝ² → ℂ := fun n y ↦ ((lam n ^ 2 : ℝ) : ℂ) * psi w (G n) (lam n • y) with hf
  set Ωn : ℕ → Set ℝ² := fun n ↦ ball 0 (R n / lam n) \ {0} with hΩn
  have hΩn_open : ∀ n, IsOpen (Ωn n) := fun n ↦ isOpen_ball.sdiff isClosed_singleton
  have hΩn0 : ∀ n, Ωn n ⊆ {0}ᶜ := fun n y hy ↦ hy.2
  have hmem : ∀ n, ∀ y ∈ Ωn n, lam n • y ∈ ball (0 : ℝ²) (R n) ∧ lam n • y ≠ 0 := by
    intro n y hy
    obtain ⟨hy1, hy2⟩ := hy
    rw [mem_ball_zero_iff] at hy1
    refine ⟨?_, smul_ne_zero (hlam0 n).ne' hy2⟩
    rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg (hlam0 n).le]
    rwa [lt_div_iff₀ (hlam0 n), mul_comm] at hy1
  -- the domains exhaust `ℝ² \ {0}`
  have hexh : ∀ K ⊆ ({0}ᶜ : Set ℝ²), IsCompact K → ∀ᶠ n in atTop, K ⊆ Ωn n := by
    intro K hK0 hK
    obtain ⟨M, hM⟩ := isBounded_iff_forall_norm_le.mp hK.isBounded
    filter_upwards [eventually_mul_lt_one hlamt hlam0 M] with n hn y hy
    refine ⟨?_, hK0 hy⟩
    rw [mem_ball_zero_iff, lt_div_iff₀ (hlam0 n), mul_comm]
    exact (hn _ (hM y hy)).trans (h.one_lt n)
  -- regularity
  have hqC2 : ∀ n, ∀ y ∈ Ωn n, ContDiffAt ℝ 2 (q n) y := by
    intro n y hy
    obtain ⟨hb, hne⟩ := hmem n y hy
    have hψ := hw.contDiffAt_psi hne ((h.disc n).2.1 _ hb)
    exact hψ.comp y (contDiff_const_smul (lam n)).contDiffAt
  -- the rescaled equation, in E6's form
  have heqn : ∀ n, ∀ y ∈ Ωn n, Δ (q n) y +
      ∑ j, redB (β n) j y (fderiv ℝ (q n) y (EuclideanSpace.single j 1)) +
        redQ (γ n) y (q n y) = f n y := by
    intro n y hy
    obtain ⟨hb, hne⟩ := hmem n y hy
    have hL := (linearizedOp_eq_iff hw hne ((h.disc n).2.1 _ hb)).mp ((h.disc n).2.2.1 _ hb)
    have hs := reducedOp_comp_smul (fun r ↦ deriv w r / w r) (fun r ↦ w r ^ 2) (psi w (φ n))
      (hlam0 n) y
    rw [hL] at hs
    rw [← reducedOp_eq_sum]
    exact hs
  -- continuity of the coefficients and the forcing
  have hβc : ∀ n, ContinuousOn (β n) (Ioi 0) := by
    intro n r hr
    have hr' : 0 < lam n * r := mul_pos (hlam0 n) hr
    have h1 : ContinuousAt (fun r ↦ lam n * r) r := by fun_prop
    have hd : ContinuousAt (deriv w) (lam n * r) :=
      hw.continuousOn_deriv.continuousAt (Ioi_mem_nhds hr')
    exact (continuousAt_const.mul ((hd.comp h1).div ((hw.continuousAt hr').comp h1)
      (hw.pos hr').ne')).continuousWithinAt
  have hγc : ∀ n, ContinuousOn (γ n) (Ioi 0) := by
    intro n r hr
    have hr' : 0 < lam n * r := mul_pos (hlam0 n) hr
    have h1 : ContinuousAt (fun r ↦ lam n * r) r := by fun_prop
    exact (continuousAt_const.mul (((hw.continuousAt hr').comp h1).pow 2)).continuousWithinAt
  have hfc : ∀ n, ContinuousOn (f n) (Ωn n) := by
    intro n y hy
    obtain ⟨-, hne⟩ := hmem n y hy
    have hW : ContinuousAt (fun z ↦ Complex.I * vortex w z) (lam n • y) :=
      (continuous_const.mul hw.contDiff_vortex.continuous).continuousAt
    have hne' : Complex.I * vortex w (lam n • y) ≠ 0 :=
      mul_ne_zero Complex.I_ne_zero (hw.vortex_ne_zero hne)
    have hpsi : ContinuousAt (psi w (G n)) (lam n • y) :=
      ((h.continuous n).continuousAt).div hW hne'
    have hs : ContinuousAt (fun z : ℝ² ↦ lam n • z) y := by fun_prop
    exact (continuousAt_const.mul (hpsi.comp hs)).continuousWithinAt
  -- the bound `|qₙ| ≤ 1`
  have hbdd : ∀ K ⊆ ({0}ᶜ : Set ℝ²), IsCompact K →
      ∃ C : ℝ, ∀ᶠ n in atTop, ∀ y ∈ K, ‖q n y‖ ≤ C := by
    intro K hK0 hK
    refine ⟨1, ?_⟩
    filter_upwards [hexh K hK0 hK] with n hn y hy
    exact h.le_one n _ (hmem n y (hn hy)).1
  -- convergence of the first-order coefficients (V12)
  obtain ⟨Cl, hCl, -⟩ := hw.exists_logDeriv_bounds
  have hCl0 : 0 ≤ Cl := by
    have := (hCl 1 ⟨one_pos, le_rfl⟩).1
    rw [mul_one] at this
    exact (abs_nonneg _).trans this
  have hβbound : ∀ n, ∀ r, 0 < r → lam n * r ≤ 1 → |β n r - r⁻¹| ≤ Cl * lam n ^ 2 * r := by
    intro n r hr h1
    have hs : 0 < lam n * r := mul_pos (hlam0 n) hr
    have hb := (hCl (lam n * r) ⟨hs, h1⟩).1
    have hinv : lam n * (1 / (lam n * r)) = r⁻¹ := by
      field_simp [(hlam0 n).ne', hr.ne']
    have e : β n r - r⁻¹ = lam n * (deriv w (lam n * r) / w (lam n * r) - 1 / (lam n * r)) := by
      rw [mul_sub, hinv]
    rw [e, abs_mul, abs_of_pos (hlam0 n)]
    calc lam n * |deriv w (lam n * r) / w (lam n * r) - 1 / (lam n * r)|
        ≤ lam n * (Cl * (lam n * r)) := mul_le_mul_of_nonneg_left hb (hlam0 n).le
      _ = Cl * lam n ^ 2 * r := by ring
  have hBlim : ∀ j, TendstoLocallyUniformlyOn (fun n ↦ redB (β n) j)
      (redB (fun r ↦ r⁻¹) j) atTop {0}ᶜ := by
    intro j
    apply tendstoLocallyUniformlyOn_compl_zero
    intro δ M hδ
    refine ⟨fun n ↦ 2 * (Cl * lam n ^ 2 * M), ?_, ?_⟩
    · have : Tendsto (fun n ↦ 2 * (Cl * lam n ^ 2 * M)) atTop (𝓝 (2 * (Cl * 0 ^ 2 * M))) :=
        (((hlamt.pow 2).const_mul Cl).mul_const M).const_mul 2
      simpa using this
    · filter_upwards [eventually_mul_lt_one hlamt hlam0 M] with n hn y hy1 hy2
      have hy0 : 0 < ‖y‖ := hδ.trans_le hy1
      refine (norm_redB_sub_le _ _ j y).trans ?_
      have hb := hβbound n ‖y‖ hy0 (hn _ hy2).le
      have hM : Cl * lam n ^ 2 * ‖y‖ ≤ Cl * lam n ^ 2 * M :=
        mul_le_mul_of_nonneg_left hy2 (by positivity)
      change 2 * |β n ‖y‖ - ‖y‖⁻¹| ≤ _
      linarith
  -- the zeroth-order coefficients tend to `0`
  have hQlim : TendstoLocallyUniformlyOn (fun n ↦ redQ (γ n)) (fun _ ↦ 0) atTop {0}ᶜ := by
    apply tendstoLocallyUniformlyOn_compl_zero
    intro δ M hδ
    refine ⟨fun n ↦ 2 * lam n ^ 2, ?_, ?_⟩
    · simpa using (hlamt.pow 2).const_mul 2
    · refine Eventually.of_forall fun n y hy1 _ ↦ ?_
      have hy0 : 0 < ‖y‖ := hδ.trans_le hy1
      have hs : 0 < lam n * ‖y‖ := mul_pos (hlam0 n) hy0
      rw [sub_zero]
      refine (norm_redQ_le _ y).trans ?_
      have h0 := hw.pos hs
      have h1 := hw.lt_one hs
      have hγle : |γ n ‖y‖| ≤ lam n ^ 2 := by
        change |lam n ^ 2 * w (lam n * ‖y‖) ^ 2| ≤ lam n ^ 2
        rw [abs_of_nonneg (by positivity)]
        have : w (lam n * ‖y‖) ^ 2 ≤ 1 := by nlinarith
        nlinarith [sq_nonneg (lam n)]
      linarith
  -- the forcing tends to `0` (G4)
  obtain ⟨C4, hC4, hpsiG⟩ := hw.exists_norm_psi_le_of_normStarStar
  have hflim : TendstoLocallyUniformlyOn f (fun _ ↦ 0) atTop {0}ᶜ := by
    apply tendstoLocallyUniformlyOn_compl_zero
    intro δ M hδ
    refine ⟨fun n ↦ lam n * C4 * (normStarStar w (G n)).toReal / δ, ?_, ?_⟩
    · have := ((hlamt.mul_const C4).mul h.tendsto).div_const δ
      simpa using this
    · filter_upwards [eventually_mul_lt_one hlamt hlam0 M] with n hn y hy1 hy2
      have hy0 : 0 < ‖y‖ := hδ.trans_le hy1
      have hs : 0 < lam n * ‖y‖ := mul_pos (hlam0 n) hy0
      have hnorm : ‖lam n • y‖ = lam n * ‖y‖ := by
        rw [norm_smul, Real.norm_of_nonneg (hlam0 n).le]
      have hb := hpsiG (G n) (h.ne_top n) (lam n • y) (by rw [hnorm]; exact hs)
        (by rw [hnorm]; linarith [hn _ hy2])
      rw [hnorm] at hb
      set g := (normStarStar w (G n)).toReal
      have hg : 0 ≤ g := ENNReal.toReal_nonneg
      rw [sub_zero]
      change ‖((lam n ^ 2 : ℝ) : ℂ) * psi w (G n) (lam n • y)‖ ≤ _
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      calc lam n ^ 2 * ‖psi w (G n) (lam n • y)‖
          ≤ lam n ^ 2 * (C4 * g / (lam n * ‖y‖)) :=
            mul_le_mul_of_nonneg_left hb (by positivity)
        _ = lam n * C4 * g / ‖y‖ := by
            field_simp [(hlam0 n).ne', hy0.ne']
        _ ≤ lam n * C4 * g / δ :=
            div_le_div_of_nonneg_left (by have := hlam0 n; positivity) hδ hy1
  -- E6 on `ℝ² \ {0}`
  obtain ⟨σ, v, hσ, hconv, hvC2, hveq⟩ := elliptic_compactness (F := ℂ)
    isOpen_compl_singleton hΩn_open hexh (u := q) (fₙ := f) (Bₙ := fun n ↦ redB (β n))
    (Qₙ := fun n ↦ redQ (γ n)) (B := redB (fun r ↦ r⁻¹)) (Q := fun _ ↦ 0) (f := fun _ ↦ 0)
    hqC2 (fun n j ↦ (continuousOn_redB (hβc n) j).mono (hΩn0 n))
    (fun n ↦ (continuousOn_redQ (hγc n)).mono (hΩn0 n)) hfc heqn hbdd hBlim hQlim hflim
    (fun j y hy ↦ holder_redB_inv j hy) (fun y _ ↦ holder_const 0 y)
    (fun y _ ↦ holder_const 0 y)
  -- the limit: `C²`, bounded by `1`, modes `≥ 3`, solving the model (5.20)
  have hvC2' : ∀ y : ℝ², y ≠ 0 → ContDiffAt ℝ 2 v y := fun y hy ↦
    hvC2.contDiffAt (isOpen_compl_singleton.mem_nhds hy)
  have hvb : ∀ y : ℝ², y ≠ 0 → ‖v y‖ ≤ 1 := by
    intro y hy
    have ht := (hconv.tendsto_at (show y ∈ ({0}ᶜ : Set ℝ²) from hy)).norm
    refine le_of_tendsto ht ?_
    have hev := hσ.tendsto_atTop.eventually
      (hexh {y} (singleton_subset_iff.mpr hy) isCompact_singleton)
    filter_upwards [hev] with n hn
    exact h.le_one (σ n) _ (hmem (σ n) y (hn rfl)).1
  have hsph : ∀ r : ℝ, 0 < r → sphere (0 : ℝ²) r ⊆ {0}ᶜ := by
    intro r hr y hy h0
    rw [mem_singleton_iff] at h0
    rw [h0, mem_sphere_zero_iff_norm, norm_zero] at hy
    exact hr.ne hy
  have hmodes : HasModesAtLeast v 3 (Ioi 0) := by
    refine hasModesAtLeast_of_tendstoLocallyUniformlyOn (q := fun n ↦ q (σ n))
      isOpen_compl_singleton (fun r hr ↦ ⟨hr, hsph r hr⟩) hconv (fun r hr ↦ ?_) (fun r hr ↦ ?_)
    · filter_upwards [hσ.tendsto_atTop.eventually
        (hexh _ (hsph r hr) (isCompact_sphere 0 r))] with n hn
      exact fun y hy ↦ (hqC2 (σ n) y (hn hy)).continuousAt.continuousWithinAt
    · filter_upwards [hσ.tendsto_atTop.eventually (eventually_mul_lt_one hlamt hlam0 r)]
        with n hn
      intro r' hr' j hj
      rw [mem_singleton_iff] at hr'
      subst hr'
      change angularMode (fun z ↦ psi w (φ (σ n)) (lam (σ n) • z)) j r' = 0
      rw [GLSolvability.angularMode_comp_smul _ (lam (σ n)) r' j]
      exact (h.disc (σ n)).2.2.2.2.2.2.1 _
        ⟨mul_pos (hlam0 _) hr, ((hn r' le_rfl).trans (h.one_lt _)).le⟩ j hj
  have hmodel : ∀ y : ℝ², y ≠ 0 → reducedOp (fun r ↦ r⁻¹) 0 v y = 0 := by
    intro y hy
    have := hveq y hy
    rw [reducedOp_eq_sum, redQ_zero]
    simpa using this
  -- D4: the limit vanishes
  have hv0 := eq_zero_of_reducedOp_model_eq_zero hvC2' hvb hmodes hmodel
  -- but `|qₙ(xₙ/λₙ)| ≥ 1/2` on the unit circle
  have hu := (tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_compl_singleton).mp hconv
    (sphere 0 1) (hsph 1 one_pos) (isCompact_sphere 0 1)
  rw [Metric.tendstoUniformlyOn_iff] at hu
  obtain ⟨n, hn⟩ := (hu (1 / 2) (by norm_num)).exists
  have he : (lam (σ n))⁻¹ • x (σ n) ∈ sphere (0 : ℝ²) 1 := by
    rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (hlam0 _).le)]
    exact inv_mul_cancel₀ (hlam0 _).ne'
  have h1 := hn _ he
  rw [hv0 _ (hsph 1 one_pos he), dist_zero_left] at h1
  have hqe : q (σ n) ((lam (σ n))⁻¹ • x (σ n)) = psi w (φ (σ n)) (x (σ n)) := by
    change psi w (φ (σ n)) (lam (σ n) • (lam (σ n))⁻¹ • x (σ n)) = _
    rw [smul_smul, mul_inv_cancel₀ (hlam0 _).ne', one_smul]
  rw [hqe] at h1
  linarith [hhalf (σ n)]

end GLSolvability
