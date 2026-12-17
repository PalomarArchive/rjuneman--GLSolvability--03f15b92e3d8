/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GLSolvability.Infra.ModeZero.Decay
public import GLSolvability.Infra.ModeZero.OriginSingular
public import GLSolvability.Preliminaries.Analysis.Calculus.LocalExtr.SecondDeriv

/-!
# Nondegeneracy in mode zero

Node Z4 of `BLUEPRINT.md` (Section 2 of the paper; replaces the references [4], [14] in the proof
of Lemma 2.2). No nonzero solution of (2.6), `z'' = 2w² z − (1/r + 2w'/w) z'`, is bounded at `0`
and tends to `0` at `∞`: a positive interior maximum contradicts `z'' = 2w² z > 0` there, and a
supremum approached at `0` contradicts `(p z')' = 2p w² z > 0` with `p z' → 0` (Z2: bounded
solutions are multiples of the regular one). The same interior-maximum argument shows that a
solution tending to `0` at `∞` and positive near `∞` is positive on `(0, ∞)`; with Z2's span it
is then `≍ r⁻²` at `0`. Applied to Z3's decaying solution this gives `z₂,₀`.

## Main results

* `GLSolvability.IsVortexProfile.eqOn_zero_of_isModeZeroSolution`
* `GLSolvability.IsVortexProfile.pos_of_isModeZeroSolution`
* `GLSolvability.IsVortexProfile.exists_tendsto_of_isModeZeroSolution`
* `GLSolvability.IsVortexProfile.exists_modeZero_decaying_pos`
-/

@[expose] public section

open Set Filter Topology Real

namespace GLSolvability

variable {w : ℝ → ℝ}

/-! ### A positive interior maximum is impossible -/

private theorem not_isLocalMax (hw : IsVortexProfile w) {z z' : ℝ → ℝ}
    (hz : IsModeZeroSolution w (Ioi 0) z z') {r₀ : ℝ} (hr₀ : 0 < r₀) (hmax : IsLocalMax z r₀)
    (hpos : 0 < z r₀) : False := by
  obtain ⟨h1, h2⟩ := hz r₀ hr₀
  have hd0 : z' r₀ = 0 := hmax.hasDerivAt_eq_zero h1
  have heq : deriv z =ᶠ[𝓝 r₀] z' := by
    filter_upwards [Ioi_mem_nhds hr₀] with r hr
    exact (hz r hr).1.deriv
  have hdd : deriv (deriv z) r₀ = 2 * w r₀ ^ 2 * z r₀ := by
    rw [heq.deriv_eq, h2.deriv, hd0, mul_zero, sub_zero]
  have hle := hmax.deriv_deriv_nonpos h1.continuousAt
  have hw0 := hw.pos hr₀
  rw [hdd] at hle
  have : 0 < 2 * w r₀ ^ 2 * z r₀ := by positivity
  linarith

/-- A function continuous on `(lo, ∞)`, below `z t` near `lo⁺` and near `∞`, has a local maximum
in `(lo, ∞)` with value at least `z t`. -/
private theorem exists_isLocalMax {z : ℝ → ℝ} {lo t : ℝ} (hc : ContinuousOn z (Ioi lo))
    (ht : lo < t) (hlo : ∀ᶠ r in 𝓝[>] lo, z r < z t) (hinf : ∀ᶠ r in atTop, z r < z t) :
    ∃ r₀, lo < r₀ ∧ IsLocalMax z r₀ ∧ z t ≤ z r₀ := by
  obtain ⟨u, hu, hu'⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 hlo
  obtain ⟨R, hR⟩ := eventually_atTop.1 hinf
  have hmu : lo < min u t := lt_min hu ht
  set ρ := (lo + min u t) / 2 with hρ
  have hρ1 : lo < ρ := by linarith
  have hρ2 : ρ < min u t := by linarith
  have hρt : ρ < t := hρ2.trans_le (min_le_right _ _)
  set R' := max R (t + 1) with hR'
  have htR : t < R' := (lt_add_one t).trans_le (le_max_right _ _)
  have hmem : t ∈ Icc ρ R' := ⟨hρt.le, htR.le⟩
  obtain ⟨r₀, hr₀, hmax⟩ := isCompact_Icc.exists_isMaxOn ⟨t, hmem⟩
    (hc.mono fun r hr ↦ mem_Ioi.2 (hρ1.trans_le hr.1))
  have hzt : z t ≤ z r₀ := hmax hmem
  have hr₀ρ : ρ < r₀ := by
    rcases eq_or_lt_of_le hr₀.1 with h | h
    · exfalso
      have : z ρ < z t := hu' ⟨hρ1, hρ2.trans_le (min_le_left _ _)⟩
      rw [← h] at hzt
      linarith
    · exact h
  have hr₀R : r₀ < R' := by
    rcases eq_or_lt_of_le hr₀.2 with h | h
    · exfalso
      have := hR R' (le_max_left _ _)
      rw [h] at hzt
      linarith
    · exact h
  exact ⟨r₀, hρ1.trans hr₀ρ, hmax.isLocalMax (Icc_mem_nhds hr₀ρ hr₀R), hzt⟩

/-! ### Limits at the origin -/

private theorem tendsto_id_nhdsGT : Tendsto (fun r : ℝ ↦ r) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds

private theorem tendsto_of_abs_sub_le {f g : ℝ → ℝ} {L δ : ℝ} (hδ : 0 < δ)
    (hb : ∀ r ∈ Ioc 0 δ, |f r - L| ≤ g r) (hg : Tendsto g (𝓝[>] 0) (𝓝 0)) :
    Tendsto f (𝓝[>] 0) (𝓝 L) := by
  refine tendsto_iff_norm_sub_tendsto_zero.mpr
    (squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hg)
  filter_upwards [Ioo_mem_nhdsGT hδ] with r hr
  rw [Real.norm_eq_abs]
  exact hb r ⟨hr.1, hr.2.le⟩

private theorem isModeZeroSolution_neg {z z' : ℝ → ℝ} (hz : IsModeZeroSolution w (Ioi 0) z z') :
    IsModeZeroSolution w (Ioi 0) (fun r ↦ -z r) (fun r ↦ -z' r) := by
  intro r hr
  obtain ⟨h1, h2⟩ := hz r hr
  exact ⟨h1.neg, h2.neg.congr_deriv (by ring)⟩

/-- The flux `p z' = w² r z'` of a solution of (2.6) has derivative `2 p w² z` (blueprint Z4;
also used by Z8). -/
theorem IsVortexProfile.hasDerivAt_flux_of_isModeZeroSolution (hw : IsVortexProfile w)
    {z z' : ℝ → ℝ} (hz : IsModeZeroSolution w (Ioi 0) z z') {r : ℝ} (hr : 0 < r) :
    HasDerivAt (fun s ↦ w s ^ 2 * s * z' s) (2 * w r ^ 4 * r * z r) r := by
  have hwr : w r ≠ 0 := (hw.pos hr).ne'
  have hr0 : r ≠ 0 := hr.ne'
  obtain ⟨-, h2⟩ := hz r hr
  refine ((((hw.hasDerivAt hr).pow 2).mul (hasDerivAt_id r)).mul h2).congr_deriv ?_
  simp only [Pi.mul_apply, Pi.pow_apply, id]
  field_simp
  ring

/-- A solution with `z → c > 0` and `z' → 0` at `0⁺` cannot tend to `0` at `∞`. -/
private theorem false_of_tendsto_pos (hw : IsVortexProfile w) {z z' : ℝ → ℝ}
    (hz : IsModeZeroSolution w (Ioi 0) z z') {c : ℝ} (hc : 0 < c)
    (hz0 : Tendsto z (𝓝[>] 0) (𝓝 c)) (hz'0 : Tendsto z' (𝓝[>] 0) (𝓝 0))
    (hlim : Tendsto z atTop (𝓝 0)) : False := by
  have hcont : ContinuousOn z (Ioi 0) := fun r hr ↦ (hz r hr).1.continuousAt.continuousWithinAt
  set g : ℝ → ℝ := fun s ↦ w s ^ 2 * s * z' s with hg
  -- `p z' → 0` at `0⁺`
  have hw0 : Tendsto w (𝓝[>] 0) (𝓝 0) := by
    have h := (hw.continuousOn 0 (mem_Ici.2 le_rfl)).tendsto
    rw [hw.apply_zero] at h
    exact h.mono_left (nhdsWithin_mono _ Ioi_subset_Ici_self)
  have hg0 : Tendsto g (𝓝[>] 0) (𝓝 0) := by
    simpa using ((hw0.pow 2).mul tendsto_id_nhdsGT).mul hz'0
  -- `z > 0` on `(0, u)`
  obtain ⟨u, hu, hu'⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 (hz0.eventually (lt_mem_nhds hc))
  have hu0 : 0 < u := hu
  have hgmono : StrictMonoOn g (Ioo 0 u) := by
    refine strictMonoOn_of_deriv_pos (convex_Ioo 0 u) (fun r hr ↦
      (hw.hasDerivAt_flux_of_isModeZeroSolution hz hr.1).continuousAt.continuousWithinAt)
      fun r hr ↦ ?_
    rw [interior_Ioo] at hr
    rw [(hw.hasDerivAt_flux_of_isModeZeroSolution hz hr.1).deriv]
    have := hw.pos hr.1
    have : 0 < z r := hu' hr
    have := hr.1
    positivity
  have hgnn : ∀ r ∈ Ioo 0 u, 0 ≤ g r := fun r hr ↦ by
    refine le_of_tendsto hg0 ?_
    filter_upwards [Ioo_mem_nhdsGT hr.1] with s hs
    exact (hgmono ⟨hs.1, hs.2.trans hr.2⟩ hr hs.2).le
  have hz'pos : ∀ r ∈ Ioo 0 u, 0 < z' r := fun r hr ↦ by
    have h1 : g (r / 2) < g r :=
      hgmono ⟨by linarith [hr.1], by linarith [hr.1, hr.2]⟩ hr (by linarith [hr.1])
    have h2 := hgnn (r / 2) ⟨by linarith [hr.1], by linarith [hr.1, hr.2]⟩
    have hgr : 0 < g r := by linarith
    have := hw.pos hr.1
    have hp : 0 < w r ^ 2 * r := by have := hr.1; positivity
    exact pos_of_mul_pos_right hgr hp.le
  have hzmono : StrictMonoOn z (Ioo 0 u) := by
    refine strictMonoOn_of_deriv_pos (convex_Ioo 0 u) (hcont.mono Ioo_subset_Ioi_self)
      fun r hr ↦ ?_
    rw [interior_Ioo] at hr
    rw [(hz r hr.1).1.deriv]
    exact hz'pos r hr
  -- `z (u/4) ≥ c` and `z (u/2) > z (u/4)`
  have hq : c ≤ z (u / 4) := by
    refine le_of_tendsto hz0 ?_
    filter_upwards [Ioo_mem_nhdsGT (by linarith : (0 : ℝ) < u / 4)] with s hs
    exact (hzmono ⟨hs.1, by linarith [hs.2]⟩ ⟨by linarith, by linarith⟩ hs.2).le
  have hh : z (u / 4) < z (u / 2) :=
    hzmono ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (by linarith)
  set t := u / 2
  have hzt : c < z t := hq.trans_lt hh
  obtain ⟨r₀, hr₀, hmax, hle⟩ := exists_isLocalMax hcont (by positivity : (0 : ℝ) < t)
    (hz0.eventually (gt_mem_nhds hzt)) (hlim.eventually (gt_mem_nhds (hc.trans hzt)))
  exact not_isLocalMax hw hz hr₀ hmax ((hc.trans hzt).trans_le hle)

/-- **Nondegeneracy in mode `0`** (blueprint Z4): a solution of (2.6) on `(0, ∞)` that is bounded
near `0` and tends to `0` at `∞` vanishes. -/
theorem IsVortexProfile.eqOn_zero_of_isModeZeroSolution (hw : IsVortexProfile w)
    {z z' : ℝ → ℝ} (hz : IsModeZeroSolution w (Ioi 0) z z') {M : ℝ}
    (hM : ∀ᶠ r in 𝓝[>] 0, |z r| ≤ M) (hlim : Tendsto z atTop (𝓝 0)) : EqOn z 0 (Ioi 0) := by
  obtain ⟨z₁, z₁', hz₁, δ, hδ, C, hb⟩ := hw.exists_modeZero_regular
  have h₁ : Tendsto z₁ (𝓝[>] 0) (𝓝 1) :=
    tendsto_of_abs_sub_le hδ (fun r hr ↦ (hb r hr).1)
      (by simpa using (tendsto_id_nhdsGT.pow 2).const_mul C)
  have h₁' : Tendsto z₁' (𝓝[>] 0) (𝓝 0) :=
    tendsto_of_abs_sub_le hδ (fun r hr ↦ by simpa using (hb r hr).2)
      (by simpa using tendsto_id_nhdsGT.const_mul C)
  obtain ⟨c, hc, hc'⟩ := hw.exists_eqOn_smul_of_bounded hz₁ h₁ hz hM
  have hzc : Tendsto z (𝓝[>] 0) (𝓝 c) := by
    have h := h₁.const_mul c
    rw [mul_one] at h
    refine h.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with r hr
    simp [hc hr]
  have hz'0 : Tendsto z' (𝓝[>] 0) (𝓝 0) := by
    have h := h₁'.const_mul c
    rw [mul_zero] at h
    refine h.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with r hr
    simp [hc' hr]
  rcases lt_trichotomy c 0 with hneg | rfl | hpos
  · exact (false_of_tendsto_pos hw (isModeZeroSolution_neg hz) (neg_pos.2 hneg) hzc.neg
      (by simpa using hz'0.neg) (by simpa using hlim.neg)).elim
  · intro r hr
    simpa using hc hr
  · exact (false_of_tendsto_pos hw hz hpos hzc hz'0 hlim).elim

/-- **Positivity** (blueprint Z4): a solution of (2.6) on `(0, ∞)` that tends to `0` at `∞` and
is eventually positive is positive on `(0, ∞)`. -/
theorem IsVortexProfile.pos_of_isModeZeroSolution (hw : IsVortexProfile w) {z z' : ℝ → ℝ}
    (hz : IsModeZeroSolution w (Ioi 0) z z') (hlim : Tendsto z atTop (𝓝 0))
    (hev : ∀ᶠ r in atTop, 0 < z r) : ∀ r ∈ Ioi 0, 0 < z r := by
  have hcont : ContinuousOn z (Ioi 0) := fun r hr ↦ (hz r hr).1.continuousAt.continuousWithinAt
  by_contra! hneg
  obtain ⟨r₂, hr₂, hr₂z⟩ := hneg
  obtain ⟨A, hA⟩ := eventually_atTop.1 hev
  set S : Set ℝ := {r | 0 < r ∧ z r ≤ 0} with hS
  have hSne : S.Nonempty := ⟨r₂, hr₂, hr₂z⟩
  have hSbdd : BddAbove S := by
    refine ⟨A, fun r hr ↦ ?_⟩
    by_contra! h
    exact absurd (hA r h.le) (not_lt.2 hr.2)
  set r₁ := sSup S with hr₁
  have hr₁pos : 0 < r₁ := lt_of_lt_of_le hr₂ (le_csSup hSbdd ⟨hr₂, hr₂z⟩)
  have hz1 : z r₁ ≤ 0 := by
    by_contra! h
    have hca : ContinuousAt z r₁ := (hz r₁ hr₁pos).1.continuousAt
    obtain ⟨η, hη, hball⟩ := Metric.eventually_nhds_iff.1 (hca.eventually (lt_mem_nhds h))
    obtain ⟨s, hs, hsr⟩ := exists_lt_of_lt_csSup hSne (sub_lt_self r₁ hη)
    have hsle : s ≤ r₁ := le_csSup hSbdd hs
    have := hball (show dist s r₁ < η by rw [Real.dist_eq, abs_lt]; constructor <;> linarith)
    exact absurd hs.2 (not_le.2 this)
  have hgt : ∀ r, r₁ < r → 0 < z r := fun r hr ↦ by
    by_contra! h
    exact absurd (le_csSup hSbdd ⟨hr₁pos.trans hr, h⟩) (not_le.2 hr)
  set t := r₁ + 1
  have ht : 0 < z t := hgt t (lt_add_one r₁)
  have hlo : ∀ᶠ r in 𝓝[>] r₁, z r < z t := by
    have hca : ContinuousAt z r₁ := (hz r₁ hr₁pos).1.continuousAt
    exact (hca.tendsto.mono_left nhdsWithin_le_nhds).eventually
      (gt_mem_nhds (hz1.trans_lt ht))
  obtain ⟨r₀, hr₀, hmax, hle⟩ := exists_isLocalMax
    (hcont.mono (Ioi_subset_Ioi hr₁pos.le)) (lt_add_one r₁) hlo (hlim.eventually (gt_mem_nhds ht))
  exact not_isLocalMax hw hz (hr₁pos.trans hr₀) hmax (ht.trans_le hle)

/-- **Behaviour at the origin** (blueprint Z4): a positive solution of (2.6) on `(0, ∞)` tending to
`0` at `∞` satisfies `r² z → b` and `r³ z' → −2b` at `0⁺` for some `b > 0`. -/
theorem IsVortexProfile.exists_tendsto_of_isModeZeroSolution (hw : IsVortexProfile w)
    {z z' : ℝ → ℝ} (hz : IsModeZeroSolution w (Ioi 0) z z') (hlim : Tendsto z atTop (𝓝 0))
    (hpos : ∀ r ∈ Ioi 0, 0 < z r) :
    ∃ b > 0, Tendsto (fun r ↦ r ^ 2 * z r) (𝓝[>] 0) (𝓝 b) ∧
      Tendsto (fun r ↦ r ^ 3 * z' r) (𝓝[>] 0) (𝓝 (-2 * b)) := by
  obtain ⟨z₁, z₁', hz₁, δ₁, hδ₁, C₁, hb₁⟩ := hw.exists_modeZero_regular
  obtain ⟨z₂, z₂', hz₂, δ₂, hδ₂, C₂, hb₂⟩ := hw.exists_modeZero_singular
  have h₁ : Tendsto z₁ (𝓝[>] 0) (𝓝 1) :=
    tendsto_of_abs_sub_le hδ₁ (fun r hr ↦ (hb₁ r hr).1)
      (by simpa using (tendsto_id_nhdsGT.pow 2).const_mul C₁)
  have h₁' : Tendsto (fun r ↦ r ^ 3 * z₁' r) (𝓝[>] 0) (𝓝 0) := by
    refine tendsto_of_abs_sub_le hδ₁ (fun r hr ↦ ?_)
      (by simpa using (tendsto_id_nhdsGT.pow 4).const_mul C₁)
    rw [sub_zero, abs_mul, abs_of_pos (pow_pos hr.1 3)]
    calc r ^ 3 * |z₁' r| ≤ r ^ 3 * (C₁ * r) :=
          mul_le_mul_of_nonneg_left (hb₁ r hr).2 (by have := hr.1; positivity)
      _ = C₁ * r ^ 4 := by ring
  have hδ : 0 < min δ₂ 1 := lt_min hδ₂ one_pos
  have h₂ : Tendsto (fun r ↦ r ^ 2 * z₂ r) (𝓝[>] 0) (𝓝 1) := by
    refine tendsto_of_abs_sub_le hδ (fun r hr ↦ ?_)
      (by simpa using ((tendsto_id_nhdsGT.pow 2).add tendsto_id_nhdsGT).const_mul |C₂|)
    have hr0 := hr.1
    have hr1 : r ≤ 1 := hr.2.trans (min_le_right _ _)
    have h := (hb₂ r ⟨hr0, hr.2.trans (min_le_left _ _)⟩).1
    have hlog : r * |Real.log r| ≤ 1 := by
      have := Real.abs_log_mul_self_lt r hr0 hr1
      rw [abs_mul, abs_of_pos hr0, mul_comm] at this
      exact this.le
    have e : r ^ 2 * z₂ r - 1 = r ^ 2 * (z₂ r - (r ^ 2)⁻¹) := by
      field_simp
    rw [e, abs_mul, abs_of_pos (by positivity)]
    calc r ^ 2 * |z₂ r - (r ^ 2)⁻¹| ≤ r ^ 2 * (|C₂| * (1 + |Real.log r|)) := by
          gcongr
          exact h.trans (mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity))
      _ = |C₂| * (r ^ 2 + r * (r * |Real.log r|)) := by ring
      _ ≤ |C₂| * (r ^ 2 + r * 1) := by gcongr
      _ = |C₂| * (r ^ 2 + r) := by ring
  have h₂' : Tendsto (fun r ↦ r ^ 3 * z₂' r) (𝓝[>] 0) (𝓝 (-2)) := by
    refine tendsto_of_abs_sub_le hδ₂ (fun r hr ↦ ?_)
      (by simpa using (tendsto_id_nhdsGT.pow 2).const_mul |C₂|)
    have hr0 := hr.1
    have h := (hb₂ r hr).2
    have e : r ^ 3 * z₂' r - -2 = r ^ 3 * (z₂' r + 2 * (r ^ 3)⁻¹) := by
      field_simp
      ring
    rw [e, abs_mul, abs_of_pos (by positivity)]
    calc r ^ 3 * |z₂' r + 2 * (r ^ 3)⁻¹| ≤ r ^ 3 * (|C₂| / r) := by
          gcongr
          exact h.trans (div_le_div_of_nonneg_right (le_abs_self _) hr0.le)
      _ = |C₂| * r ^ 2 := by field_simp
  obtain ⟨a, b, e, e'⟩ := hw.exists_eqOn_add_smul hz₁ h₁ hz₂ h₂ hz
  have hL : Tendsto (fun r ↦ r ^ 2 * z r) (𝓝[>] 0) (𝓝 b) := by
    have h : Tendsto (fun r ↦ a * (r ^ 2 * z₁ r) + b * (r ^ 2 * z₂ r)) (𝓝[>] 0)
        (𝓝 (a * (0 ^ 2 * 1) + b * 1)) :=
      (((tendsto_id_nhdsGT.pow 2).mul h₁).const_mul a).add (h₂.const_mul b)
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, mul_one,
      zero_add] at h
    refine h.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with r hr
    simp only [e hr, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  have hL' : Tendsto (fun r ↦ r ^ 3 * z' r) (𝓝[>] 0) (𝓝 (-2 * b)) := by
    have h : Tendsto (fun r ↦ a * (r ^ 3 * z₁' r) + b * (r ^ 3 * z₂' r)) (𝓝[>] 0)
        (𝓝 (a * 0 + b * (-2))) := (h₁'.const_mul a).add (h₂'.const_mul b)
    rw [mul_zero, zero_add, mul_comm] at h
    refine h.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with r hr
    simp only [e' hr, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  have hb0 : 0 ≤ b := by
    refine ge_of_tendsto hL ?_
    filter_upwards [self_mem_nhdsWithin] with r hr
    have := hpos r hr
    have : (0 : ℝ) < r := hr
    positivity
  refine ⟨b, lt_of_le_of_ne hb0 ?_, hL, hL'⟩
  intro hb
  subst hb
  have hM : ∀ᶠ r in 𝓝[>] 0, |z r| ≤ |a| * 2 := by
    filter_upwards [self_mem_nhdsWithin, h₁.eventually (Metric.ball_mem_nhds 1 one_pos)]
      with r hr hr'
    rw [e hr]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, zero_mul, add_zero, abs_mul]
    have : |z₁ r| ≤ 2 := by
      rw [Real.dist_eq, abs_lt] at hr'
      rw [abs_le]
      constructor <;> linarith [hr'.1, hr'.2]
    gcongr
  have h0 := IsVortexProfile.eqOn_zero_of_isModeZeroSolution hw hz hM hlim (mem_Ioi.2 one_pos)
  have h1 := hpos 1 (mem_Ioi.2 one_pos)
  rw [h0] at h1
  exact lt_irrefl _ h1

/-- **The solution `z₂,₀`** (blueprint Z4, with Z3): a solution of (2.6) on `(0, ∞)`, positive,
`≍ r^{−1/2} e^{−√2 r}` at `∞` (with the derivative bound of Z3), and with `r² z → b > 0`,
`r³ z' → −2b` at `0⁺`. -/
theorem IsVortexProfile.exists_modeZero_decaying_pos (hw : IsVortexProfile w) :
    ∃ z z' : ℝ → ℝ, IsModeZeroSolution w (Ioi 0) z z' ∧ (∀ r ∈ Ioi 0, 0 < z r) ∧
      (∃ R₀ > 0, ∃ c C : ℝ, 0 < c ∧ ∀ r, R₀ ≤ r →
        c * (r ^ (-(1 / 2 : ℝ)) * exp (-(√2 * r))) ≤ z r ∧
        z r ≤ C * (r ^ (-(1 / 2 : ℝ)) * exp (-(√2 * r))) ∧
        |z' r + √2 * z r| ≤ C * (r ^ (-(3 / 2 : ℝ)) * exp (-(√2 * r)))) ∧
      ∃ b > 0, Tendsto (fun r ↦ r ^ 2 * z r) (𝓝[>] 0) (𝓝 b) ∧
        Tendsto (fun r ↦ r ^ 3 * z' r) (𝓝[>] 0) (𝓝 (-2 * b)) := by
  obtain ⟨z, z', hz, R₀, hR₀, c, C, hc, hb⟩ := hw.exists_modeZero_decaying
  have hE : Tendsto (fun r : ℝ ↦ r ^ (-(1 / 2 : ℝ)) * exp (-(√2 * r))) atTop (𝓝 0) := by
    have h1 := tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 2)
    have h2 : Tendsto (fun r : ℝ ↦ exp (-(√2 * r))) atTop (𝓝 0) :=
      Real.tendsto_exp_neg_atTop_nhds_zero.comp
        (tendsto_id.const_mul_atTop (by positivity : (0 : ℝ) < √2))
    simpa using h1.mul h2
  have hlow : ∀ r, R₀ ≤ r → 0 < z r := fun r hr ↦ by
    have : 0 < r := hR₀.trans_le hr
    exact lt_of_lt_of_le (by positivity) (hb r hr).1
  have hE' : Tendsto (fun r : ℝ ↦ C * (r ^ (-(1 / 2 : ℝ)) * exp (-(√2 * r)))) atTop (𝓝 0) := by
    simpa using hE.const_mul C
  have hlim : Tendsto z atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hE' ?_ ?_
    · filter_upwards [eventually_ge_atTop R₀] with r hr
      exact (hlow r hr).le
    · filter_upwards [eventually_ge_atTop R₀] with r hr
      exact (hb r hr).2.1
  have hev : ∀ᶠ r in atTop, 0 < z r := by
    filter_upwards [eventually_ge_atTop R₀] with r hr
    exact hlow r hr
  have hpos := IsVortexProfile.pos_of_isModeZeroSolution hw hz hlim hev
  exact ⟨z, z', hz, hpos, ⟨R₀, hR₀, c, C, hc, hb⟩,
    IsVortexProfile.exists_tendsto_of_isModeZeroSolution hw hz hlim hpos⟩

end GLSolvability
