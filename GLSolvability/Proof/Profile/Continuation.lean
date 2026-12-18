/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GLSolvability.Proof.Profile.LocalRegular
public import GLSolvability.Proof.Profile.LocalUniqueness
public import GLSolvability.Proof.Profile.Truncated
public import GLSolvability.Preliminaries.Analysis.ODE.GlobalExistence

/-!
# The shooting family

Node V3 of `BLUEPRINT.md`, second part (continuation and continuous dependence). For every
`α ∈ ℝ` there is a unique solution `W α` of the truncated profile equation on `(0, ∞)` with
`W α (r)/r → α` at `0`. Near `0` it is the regular solution `r a_α(r²)` of V1; from a small
radius `r₀` on it is continued as a solution of the first-order system for `(w, w')`, which is
globally Lipschitz in the state because the nonlinearity is truncated
(`exists_hasDerivWithinAt_Ici_of_lipschitzWith`). The family is odd in `α`, `W 0 = 0`, and
`(W α, (W α)')` depends
continuously on `α`, uniformly on `(0, r₁]` for every `r₁`.

Where `|W α| ≤ 2`, `W α` solves the profile equation (1.3) itself
(`SolvesTruncatedProfileODE.solvesProfileODE`); this is all that the shooting argument of V4
uses.

## Main results

* `GLSolvability.exists_shootingFamily`
-/

@[expose] public section

open Filter Set Topology
open scoped ContDiff NNReal

namespace GLSolvability

private noncomputable def profileState (w : ℝ → ℝ) (r : ℝ) : ℝ × ℝ := (w r, deriv w r)

private theorem deriv_regular_profile {a : ℝ → ℝ} {r : ℝ}
    (ha : DifferentiableAt ℝ a (r ^ 2)) :
    deriv (fun t ↦ t * a (t ^ 2)) r = a (r ^ 2) + 2 * r ^ 2 * deriv a (r ^ 2) := by
  have hp : HasDerivAt (fun t : ℝ ↦ t ^ 2) (2 * r) r := by
    have h : HasDerivAt (id ^ 2 : ℝ → ℝ) (2 * r) r := by
      simpa using (hasDerivAt_id r).pow 2
    exact h.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)
  have hc := ha.hasDerivAt.comp r (h := fun t : ℝ ↦ t ^ 2) hp
  have hd := ((hasDerivAt_id r).mul hc).deriv
  calc
    _ = _ := hd
    _ = _ := by simp only [Function.comp_apply, id_eq]; ring

/-- Uniform local germs supplied by V1, with estimates on both components of the state. -/
private theorem exists_local_truncated_family {A : ℝ} (hA : 0 ≤ A) :
    ∃ ρ > 0, ∃ L : ℝ, ∃ C ≥ 0, ∃ w : ℝ → ℝ → ℝ, ∀ α ∈ Icc (-A) A,
      SolvesTruncatedProfileODE (w α) (Ioo 0 (2 * ρ)) ∧ w α 0 = 0 ∧
      ContinuousAt (w α) 0 ∧ Tendsto (fun r ↦ w α r / r) (𝓝[>] 0) (𝓝 α) ∧
      (∀ r ∈ Ioo 0 (2 * ρ), |w α r - α * r| ≤ L * |α| * r ^ 3 ∧
        |deriv (w α) r - α| ≤ L * |α| * r ^ 2) ∧
      ∀ β ∈ Icc (-A) A, ∀ r ∈ Ioo 0 (2 * ρ),
        dist (profileState (w α) r) (profileState (w β) r) ≤ C * |α - β| := by
  obtain ⟨δ, hδ, a, L₀, ha⟩ := exists_regular_local_solution A
  let L := max L₀ 0
  have hL : 0 ≤ L := le_max_right ..
  have hL₀ : L₀ ≤ L := le_max_left ..
  let B := A * (1 + L * δ)
  have hB : 0 ≤ B := by dsimp [B]; positivity
  let ρ := min (Real.sqrt δ / 2) (1 / (B + 1))
  have hρ : 0 < ρ := lt_min (half_pos (Real.sqrt_pos.mpr hδ)) (by positivity)
  have hρδ : 2 * ρ ≤ Real.sqrt δ := by
    have h : ρ ≤ Real.sqrt δ / 2 := min_le_left ..
    linarith
  have hρB : ρ ≤ 1 / (B + 1) := min_le_right ..
  have hSB {r : ℝ} (hr : r ∈ Ioo 0 (2 * ρ)) : r ∈ Ioo 0 (Real.sqrt δ) :=
    ⟨hr.1, hr.2.trans_le hρδ⟩
  have hs {r : ℝ} (hr : r ∈ Ioo 0 (2 * ρ)) : r ^ 2 ∈ Ioo (-δ) δ := by
    refine ⟨by linarith [sq_nonneg r], Real.sq_lt.mpr ⟨?_, (hSB hr).2⟩⟩
    linarith [hr.1, Real.sqrt_nonneg δ]
  let w (α r : ℝ) := r * a α (r ^ 2)
  have hzero : (0 : ℝ) ∈ Ioo (-δ) δ := ⟨by linarith, hδ⟩
  have hcA (α : ℝ) (hα : α ∈ Icc (-A) A) :
      ContinuousAt (fun r : ℝ ↦ a α (r ^ 2)) 0 := by
    have hca := ((ha α hα).1.contDiffAt (isOpen_Ioo.mem_nhds hzero)).continuousAt
    have hp : ContinuousAt (fun r : ℝ ↦ r ^ 2) 0 := continuousAt_id.pow 2
    exact ContinuousAt.comp (by simpa only [zero_pow (by decide : 2 ≠ 0)] using hca) hp
  have hder (α : ℝ) (hα : α ∈ Icc (-A) A) (r : ℝ) (hr : r ∈ Ioo 0 (2 * ρ)) :
      deriv (w α) r = a α (r ^ 2) + 2 * r ^ 2 * deriv (a α) (r ^ 2) :=
    deriv_regular_profile
      (((ha α hα).1.contDiffAt (isOpen_Ioo.mem_nhds (hs hr))).differentiableAt (by simp))
  let C := max (4 * ρ) (2 + 8 * ρ ^ 2 * L)
  refine ⟨ρ, hρ, 3 * L, C, (show 0 ≤ C from (by positivity : 0 ≤ 4 * ρ).trans (le_max_left ..)),
    w, fun α hα ↦ ?_⟩
  obtain ⟨_, ha₀, hwode, _, _, hbound, hlip⟩ := ha α hα
  have hb (s : ℝ) (hs : s ∈ Ioo (-δ) δ) :
      |a α s - α| ≤ L * |α| * |s| ∧ |deriv (a α) s| ≤ L * |α| := by
    obtain ⟨h₁, h₂⟩ := hbound s hs
    have hh := mul_le_mul_of_nonneg_right hL₀ (abs_nonneg α)
    exact ⟨h₁.trans (mul_le_mul_of_nonneg_right hh (abs_nonneg s)), h₂.trans hh⟩
  have hsmall (r : ℝ) (hr : r ∈ Ioo 0 (2 * ρ)) : |w α r| ≤ 2 := by
    have hrs := hs hr
    have haB : |a α (r ^ 2)| ≤ B := by
      have hh := (hb _ hrs).1
      rw [abs_of_nonneg (sq_nonneg r)] at hh
      calc
        _ ≤ |a α (r ^ 2) - α| + |α| := by
          simpa only [sub_add_cancel] using abs_add_le (a α (r ^ 2) - α) α
        _ ≤ |α| * (1 + L * δ) := by
          have hp := mul_le_mul_of_nonneg_left hrs.2.le
            (mul_nonneg hL (abs_nonneg α))
          nlinarith
        _ ≤ B := mul_le_mul_of_nonneg_right (abs_le.mpr hα) (by positivity)
    have hρ' : ρ * (B + 1) ≤ 1 := (le_div_iff₀ (by positivity)).mp hρB
    dsimp only [w]
    rw [abs_mul, abs_of_pos hr.1]
    have h₂ := mul_le_mul_of_nonneg_right hr.2.le hB
    nlinarith [mul_le_mul_of_nonneg_left haB hr.1.le]
  refine ⟨(hwode.mono fun _ hr ↦ hSB hr).solvesTruncatedProfileODE hsmall, by simp [w],
    continuousAt_id.mul (hcA α hα), ?_, ?_, ?_⟩
  · have hc : Tendsto (fun r : ℝ ↦ a α (r ^ 2)) (𝓝[>] 0) (𝓝 α) := by
      simpa only [zero_pow (by decide : 2 ≠ 0), ha₀] using
        (hcA α hα).tendsto.mono_left nhdsWithin_le_nhds
    refine hc.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with r hr
    dsimp only [w]
    rw [mul_div_cancel_left₀ _ (ne_of_gt (show 0 < r from hr))]
  · intro r hr
    have h := hb _ (hs hr)
    have h₁ := h.1
    rw [abs_of_nonneg (sq_nonneg r)] at h₁
    constructor
    · rw [show w α r - α * r = r * (a α (r ^ 2) - α) by dsimp [w]; ring,
        abs_mul, abs_of_pos hr.1]
      nlinarith [mul_le_mul_of_nonneg_left h₁ hr.1.le,
        mul_nonneg (mul_nonneg hL (abs_nonneg α)) (pow_nonneg hr.1.le 3)]
    · rw [hder α hα r hr, add_sub_right_comm]
      refine (abs_add_le ..).trans ?_
      rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2 * r ^ 2)]
      nlinarith [mul_le_mul_of_nonneg_left h.2 (by positivity : 0 ≤ 2 * r ^ 2)]
  · intro β hβ r hr
    obtain ⟨h₁, h₂⟩ := hlip β hβ _ (hs hr)
    have h₂' := h₂.trans (mul_le_mul_of_nonneg_right hL₀ (abs_nonneg _))
    have hr₂ : r ^ 2 ≤ (2 * ρ) ^ 2 := pow_le_pow_left₀ hr.1.le hr.2.le 2
    rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]
    apply max_le
    · change |w α r - w β r| ≤ _
      rw [show w α r - w β r = r * (a α (r ^ 2) - a β (r ^ 2)) by dsimp [w]; ring,
        abs_mul, abs_of_pos hr.1]
      calc
        _ ≤ r * (2 * |α - β|) := mul_le_mul_of_nonneg_left h₁ hr.1.le
        _ ≤ (4 * ρ) * |α - β| := by
          nlinarith [mul_le_mul_of_nonneg_right hr.2.le (abs_nonneg (α - β))]
        _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_left ..) (abs_nonneg _)
    · change |deriv (w α) r - deriv (w β) r| ≤ _
      rw [hder α hα r hr, hder β hβ r hr, add_sub_add_comm, ← mul_sub]
      refine (abs_add_le ..).trans ?_
      rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2 * r ^ 2)]
      calc
        _ ≤ 2 * |α - β| + (2 * r ^ 2) * (L * |α - β|) :=
          add_le_add h₁ (mul_le_mul_of_nonneg_left h₂' (by positivity))
        _ ≤ (2 + 8 * ρ ^ 2 * L) * |α - β| := by
          nlinarith [mul_le_mul_of_nonneg_right hr₂ (mul_nonneg hL (abs_nonneg (α - β)))]
        _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right ..) (abs_nonneg _)

private theorem truncated_congr {f g : ℝ → ℝ} {J : Set ℝ} (hJ : IsOpen J)
    (hf : SolvesTruncatedProfileODE f J) (he : EqOn f g J) : SolvesTruncatedProfileODE g J := by
  refine ⟨hf.1.congr (fun r hr ↦ (he hr).symm), fun r hr ↦ ?_⟩
  have h₁ : deriv f =ᶠ[𝓝 r] deriv g := by
    filter_upwards [hJ.mem_nhds hr] with t ht using
      (he.eventuallyEq_of_mem (hJ.mem_nhds ht)).deriv_eq
  rw [← h₁.deriv_eq, ← h₁.eq_of_nhds, ← he hr]
  exact hf.2 r hr

private theorem continuousOn_profileState {w : ℝ → ℝ} {J : Set ℝ} (hJ : IsOpen J)
    (hw : SolvesTruncatedProfileODE w J) : ContinuousOn (profileState w) J :=
  hw.1.continuousOn.prodMk (hw.1.continuousOn_deriv_of_isOpen hJ (by norm_num))

/-- The state continued from an interior radius agrees with the local profile on the overlap. -/
private theorem exists_truncated_continuation {w : ℝ → ℝ} {ρ R : ℝ}
    (hρ : 0 < ρ) (hρR : ρ < R) (hw : SolvesTruncatedProfileODE w (Ioo 0 R)) :
    ∃ W : ℝ → ℝ, SolvesTruncatedProfileODE W (Ioi 0) ∧ EqOn W w (Iio R) := by
  obtain ⟨Y, hinit, hY, hdY, hDY⟩ := exists_hasDerivWithinAt_Ici_of_lipschitzWith
    (F := truncatedProfileField) (t₀ := ρ) (M := 0)
    (continuousOn_truncatedProfileField.mono (prod_mono (fun _ ht ↦ hρ.trans_le ht) Subset.rfl))
    (fun _ ht ↦ lipschitzWith_truncatedProfileField hρ ht)
    (fun t _ ↦ by simp [truncatedProfileField_zero]) (profileState w ρ)
  have hover : EqOn (profileState w) Y (Ioo ρ R) := by
    intro r hr
    have hsub : Icc ρ r ⊆ Ioo 0 R := fun t ht ↦ ⟨hρ.trans_le ht.1, ht.2.trans_lt hr.2⟩
    have he := ODE_solution_unique_of_mem_Icc_right
      (v := truncatedProfileField) (s := fun _ ↦ univ) (a := ρ) (b := r)
      (fun t ht ↦ (lipschitzWith_truncatedProfileField hρ ht.1).lipschitzOnWith)
      ((continuousOn_profileState isOpen_Ioo hw).mono hsub)
      (fun _ ht ↦
        (hw.hasDerivAt_field isOpen_Ioo (hsub (Ico_subset_Icc_self ht))).hasDerivWithinAt)
      (fun _ _ ↦ mem_univ _)
      (hY.mono Icc_subset_Ici_self) (fun t ht ↦ hdY t ht.1) (fun _ _ ↦ mem_univ _) hinit.symm
    exact he ⟨hr.1.le, le_rfl⟩
  let W (r : ℝ) := if r < R then w r else (Y r).1
  have hleft : EqOn w W (Ioo 0 R) := fun r hr ↦ by simp [W, hr.2]
  have hright : EqOn (fun r ↦ (Y r).1) W (Ioi ρ) := by
    intro r hr
    by_cases h : r < R
    · simpa only [W, ite_eq_left h, profileState] using (congrArg Prod.fst (hover ⟨hr, h⟩)).symm
    · simp [W, h]
  have hw₁ := truncated_congr isOpen_Ioo hw hleft
  have hw₂ := truncated_congr isOpen_Ioi
    (solvesTruncatedProfileODE_of_hasDerivAt isOpen_Ioi (fun _ ht ↦ hρ.trans ht) hDY).1 hright
  have hc (r : ℝ) (hr : r ∈ Ioi (0 : ℝ)) :
      ContDiffAt ℝ 2 W r ∧
      deriv (deriv W) r + (1 / r) * deriv W r - (1 / r ^ 2) * W r +
        truncatedNonlinearity (W r) = 0 := by
    by_cases h : r < R
    · exact ⟨hw₁.1.contDiffAt (isOpen_Ioo.mem_nhds ⟨hr, h⟩), hw₁.2 r ⟨hr, h⟩⟩
    · have h' : r ∈ Ioi ρ := hρR.trans_le (le_of_not_gt h)
      exact ⟨hw₂.1.contDiffAt (isOpen_Ioi.mem_nhds h'), hw₂.2 r h'⟩
  exact ⟨W, ⟨fun r hr ↦ (hc r hr).1.contDiffWithinAt, fun r hr ↦ (hc r hr).2⟩,
    fun r hr ↦ ite_eq_left hr⟩

private theorem exists_truncated_solution (α : ℝ) :
    ∃ W : ℝ → ℝ, SolvesTruncatedProfileODE W (Ioi 0) ∧ W 0 = 0 ∧
      ContinuousWithinAt W (Ici 0) 0 ∧ Tendsto (fun r ↦ W r / r) (𝓝[>] 0) (𝓝 α) := by
  obtain ⟨ρ, hρ, _, _, _, w, hw⟩ := exists_local_truncated_family (abs_nonneg α)
  obtain ⟨hode, hw₀, hc, hq, _, _⟩ := hw α (abs_le.mp le_rfl)
  have hρ' : ρ < 2 * ρ := by linarith
  obtain ⟨W, hW, hEq⟩ := exists_truncated_continuation hρ hρ' hode
  have he : W =ᶠ[𝓝 0] w α := hEq.eventuallyEq_of_mem (Iio_mem_nhds (by positivity))
  refine ⟨W, hW, he.eq_of_nhds.trans hw₀,
    (hc.congr_of_eventuallyEq he).continuousWithinAt, hq.congr' ?_⟩
  filter_upwards [he.filter_mono nhdsWithin_le_nhds] with r hr
  rw [hr]

private theorem tendsto_zero_of_profile_quotient {w : ℝ → ℝ} {α : ℝ}
    (h : Tendsto (fun r ↦ w r / r) (𝓝[>] 0) (𝓝 α)) : Tendsto w (𝓝[>] 0) (𝓝 0) := by
  have ht : Tendsto (fun r : ℝ ↦ r) (𝓝[>] 0) (𝓝 0) :=
    continuousAt_id.tendsto.mono_left nhdsWithin_le_nhds
  have hh : Tendsto (fun r : ℝ ↦ (w r / r) * r) (𝓝[>] 0) (𝓝 0) := by simpa using h.mul ht
  refine hh.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with r hr using div_mul_cancel₀ _ (ne_of_gt hr)

private theorem eqOn_truncated_of_quotient_limit {w v : ℝ → ℝ} {R α : ℝ}
    (hR : 0 < R) (hw : SolvesTruncatedProfileODE w (Ioo 0 R))
    (hv : SolvesTruncatedProfileODE v (Ioo 0 R))
    (hwq : Tendsto (fun r ↦ w r / r) (𝓝[>] 0) (𝓝 α))
    (hvq : Tendsto (fun r ↦ v r / r) (𝓝[>] 0) (𝓝 α)) :
    EqOn w v (Ioo 0 R) := by
  have hsmall : ∀ᶠ r in 𝓝[>] (0 : ℝ), |w r| ≤ 2 ∧ |v r| ≤ 2 :=
    ((tendsto_zero_of_profile_quotient hwq).abs.eventually
      (eventually_le_nhds (by norm_num))).and
      ((tendsto_zero_of_profile_quotient hvq).abs.eventually
        (eventually_le_nhds (by norm_num)))
  obtain ⟨ε, hε, hb⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hsmall
  let d := min ε R
  have hd : 0 < d := lt_min hε hR
  have hsub : Ioo 0 d ⊆ Ioo 0 R := Ioo_subset_Ioo_right (min_le_right ..)
  have hs : ∀ r ∈ Ioo 0 d, |w r| ≤ 2 ∧ |v r| ≤ 2 :=
    fun r hr ↦ hb (Ioo_subset_Ioo_right (min_le_left ..) hr)
  obtain ⟨b, hb₀, he⟩ := eventuallyEq_of_solvesProfileODE hd
    ((hw.mono hsub).solvesProfileODE fun r hr ↦ (hs r hr).1)
    ((hv.mono hsub).solvesProfileODE fun r hr ↦ (hs r hr).2) hwq hvq
  let p := min b R / 2
  have hp : 0 < p := half_pos (lt_min hb₀ hR)
  have hpb : p ∈ Ioo 0 b :=
    ⟨hp, (half_lt_self (lt_min hb₀ hR)).trans_le (min_le_left ..)⟩
  have hpR : p ∈ Ioo 0 R :=
    ⟨hp, (half_lt_self (lt_min hb₀ hR)).trans_le (min_le_right ..)⟩
  exact eqOn_of_solvesTruncatedProfileODE isOpen_Ioo ordConnected_Ioo Ioo_subset_Ioi_self
    hw hv hpR (he hpb) (he.eventuallyEq_of_mem (isOpen_Ioo.mem_nhds hpb)).deriv_eq

private theorem eqOn_profileState {w v : ℝ → ℝ} {J : Set ℝ} (hJ : IsOpen J)
    (he : EqOn w v J) : EqOn (profileState w) (profileState v) J :=
  fun _ hr ↦ Prod.ext (he hr) (he.eventuallyEq_of_mem (hJ.mem_nhds hr)).deriv_eq

private theorem profileState_dist_le {a b : ℝ} (ha : 0 < a) {w v : ℝ → ℝ}
    (hw : SolvesTruncatedProfileODE w (Ioi 0)) (hv : SolvesTruncatedProfileODE v (Ioi 0))
    {D : ℝ} (hD : dist (profileState w a) (profileState v a) ≤ D) :
    ∀ r ∈ Icc a b, dist (profileState w r) (profileState v r) ≤
      D * Real.exp ((Real.toNNReal (1 + 1 / a + 1 / a ^ 2 + 11) : ℝ≥0) * (r - a)) := by
  have hsub : Icc a b ⊆ Ioi (0 : ℝ) := fun _ h ↦ ha.trans_le h.1
  exact dist_le_of_trajectories_ODE_of_mem (v := truncatedProfileField) (s := fun _ ↦ univ)
    (fun t ht ↦ (lipschitzWith_truncatedProfileField ha ht.1).lipschitzOnWith)
    ((continuousOn_profileState isOpen_Ioi hw).mono hsub)
    (fun t ht ↦ (hw.hasDerivAt_field isOpen_Ioi (hsub (Ico_subset_Icc_self ht))).hasDerivWithinAt)
    (fun _ _ ↦ mem_univ _)
    ((continuousOn_profileState isOpen_Ioi hv).mono hsub)
    (fun t ht ↦ (hv.hasDerivAt_field isOpen_Ioi (hsub (Ico_subset_Icc_self ht))).hasDerivWithinAt)
    (fun _ _ ↦ mem_univ _) hD

/-- **The shooting family** (blueprint V3). There is a family `W : ℝ → ℝ → ℝ` such that:
* each `W α` solves the truncated profile equation on `(0, ∞)`, vanishes at `0`, is continuous
  from the right at `0`, and has `W α (r)/r → α`;
* (uniqueness) every solution of the truncated equation on `(0, ε)` with `w(r)/r → α` agrees with
  `W α` there;
* (symmetry) `W 0 = 0` and `W (−α) = −W α` on `[0, ∞)`;
* (uniform behaviour near `0`) for each `A` there are `ρ > 0` and `L` with
  `|W α r − α r| ≤ L |α| r³` and `|(W α)'(r) − α| ≤ L |α| r²` for `|α| ≤ A`, `0 < r < ρ`;
* (continuous dependence) `W α → W α₀` and `(W α)' → (W α₀)'` as `α → α₀`, uniformly on `(0, r₁]`
  for every `r₁`. -/
theorem exists_shootingFamily :
    ∃ W : ℝ → ℝ → ℝ,
      (∀ α, SolvesTruncatedProfileODE (W α) (Ioi 0) ∧ W α 0 = 0 ∧
        ContinuousWithinAt (W α) (Ici 0) 0 ∧ Tendsto (fun r ↦ W α r / r) (𝓝[>] 0) (𝓝 α)) ∧
      (∀ (α ε : ℝ) (w : ℝ → ℝ), 0 < ε → SolvesTruncatedProfileODE w (Ioo 0 ε) →
        Tendsto (fun r ↦ w r / r) (𝓝[>] 0) (𝓝 α) → EqOn w (W α) (Ioo 0 ε)) ∧
      EqOn (W 0) 0 (Ici 0) ∧ (∀ α, EqOn (W (-α)) (fun r ↦ -W α r) (Ici 0)) ∧
      (∀ A : ℝ, ∃ ρ > 0, ∃ L : ℝ, ∀ α ∈ Icc (-A) A, ∀ r ∈ Ioo 0 ρ,
        |W α r - α * r| ≤ L * |α| * r ^ 3 ∧ |deriv (W α) r - α| ≤ L * |α| * r ^ 2) ∧
      ∀ α₀ r₁ ε : ℝ, 0 < ε → ∃ η > 0, ∀ α, |α - α₀| < η → ∀ r ∈ Ioc 0 r₁,
        |W α r - W α₀ r| ≤ ε ∧ |deriv (W α) r - deriv (W α₀) r| ≤ ε := by
  choose W hW using exists_truncated_solution
  have huniq (α R : ℝ) (w : ℝ → ℝ) (hR : 0 < R)
      (hw : SolvesTruncatedProfileODE w (Ioo 0 R))
      (hq : Tendsto (fun r ↦ w r / r) (𝓝[>] 0) (𝓝 α)) : EqOn w (W α) (Ioo 0 R) :=
    eqOn_truncated_of_quotient_limit hR hw ((hW α).1.mono Ioo_subset_Ioi_self)
      hq (hW α).2.2.2
  refine ⟨W, hW, huniq, ?_, ?_, ?_, ?_⟩
  · intro r hr
    rcases eq_or_lt_of_le (show 0 ≤ r from hr) with h | h
    · subst r
      exact (hW 0).2.1
    · have hq : Tendsto (fun r : ℝ ↦ (0 : ℝ) / r) (𝓝[>] 0) (𝓝 0) := by simp
      exact (huniq 0 (r + 1) (fun _ ↦ 0) (by linarith)
        (solvesTruncatedProfileODE_zero _) hq ⟨h, lt_add_one _⟩).symm
  · intro α r hr
    rcases eq_or_lt_of_le (show 0 ≤ r from hr) with h | h
    · subst r
      simp [(hW (-α)).2.1, (hW α).2.1]
    · have hq : Tendsto (fun r ↦ (-W α r) / r) (𝓝[>] 0) (𝓝 (-α)) := by
        simpa only [neg_div] using (hW α).2.2.2.neg
      exact (huniq (-α) (r + 1) (fun t ↦ -W α t) (by linarith)
        (((hW α).1.mono Ioo_subset_Ioi_self).neg) hq ⟨h, lt_add_one _⟩).symm
  · intro A
    by_cases hA : 0 ≤ A
    · obtain ⟨ρ, hρ, L, _, _, w, hw⟩ := exists_local_truncated_family hA
      refine ⟨ρ, hρ, L, fun α hα r hr ↦ ?_⟩
      obtain ⟨hode, _, _, hq, hb, _⟩ := hw α hα
      have he := huniq α (2 * ρ) (w α) (by positivity) hode hq
      have ht : r ∈ Ioo 0 (2 * ρ) := ⟨hr.1, by linarith [hr.2]⟩
      have hd := (he.eventuallyEq_of_mem (isOpen_Ioo.mem_nhds ht)).deriv_eq
      rw [← he ht, ← hd]
      exact hb r ht
    · exact ⟨1, zero_lt_one, 0, fun α hα ↦ (hA ((abs_nonneg α).trans (abs_le.mpr hα))).elim⟩
  · intro α₀ r₁ ε hε
    let A := |α₀| + 1
    have hA : 0 ≤ A := by dsimp [A]; positivity
    obtain ⟨ρ, hρ, _, C, hC, w, hw⟩ := exists_local_truncated_family hA
    have hα₀ : α₀ ∈ Icc (-A) A := abs_le.mp (le_add_of_nonneg_right zero_le_one)
    let K := Real.toNNReal (1 + 1 / ρ + 1 / ρ ^ 2 + 11)
    let P := Real.exp ((K : ℝ) * max (r₁ - ρ) 0)
    have hP : 1 ≤ P := Real.one_le_exp_iff.mpr (mul_nonneg K.coe_nonneg (le_max_right ..))
    let D := (C + 1) * P
    have hD : 0 < D := mul_pos (by linarith) (zero_lt_one.trans_le hP)
    let η := min 1 (ε / D)
    refine ⟨η, lt_min zero_lt_one (div_pos hε hD), fun α hα r hr ↦ ?_⟩
    have hα₁ : |α - α₀| < 1 := hα.trans_le (min_le_left ..)
    have hαA : α ∈ Icc (-A) A := abs_le.mp (by
      have hh := abs_add_le (α - α₀) α₀
      rw [sub_add_cancel] at hh
      dsimp [A]
      linarith)
    have hnear (t : ℝ) (ht : t ∈ Ioo 0 (2 * ρ)) :
        dist (profileState (W α) t) (profileState (W α₀) t) ≤ C * |α - α₀| := by
      obtain ⟨hu, _, _, huq, _, hLip⟩ := hw α hαA
      obtain ⟨hv, _, _, hvq, _, _⟩ := hw α₀ hα₀
      have h₂ρ : 0 < 2 * ρ := by positivity
      rw [← eqOn_profileState isOpen_Ioo (huniq α (2 * ρ) (w α) h₂ρ hu huq) ht,
        ← eqOn_profileState isOpen_Ioo (huniq α₀ (2 * ρ) (w α₀) h₂ρ hv hvq) ht]
      exact hLip α₀ hα₀ t ht
    have hbound : dist (profileState (W α) r) (profileState (W α₀) r) ≤ D * |α - α₀| := by
      have hcoef : C ≤ D := by
        calc
          C ≤ C + 1 := le_add_of_nonneg_right zero_le_one
          _ ≤ D := le_mul_of_one_le_right (by positivity) hP
      by_cases hn : r < ρ
      · exact (hnear r ⟨hr.1, by linarith⟩).trans
          (mul_le_mul_of_nonneg_right hcoef (abs_nonneg _))
      · have ht : ρ ∈ Ioo 0 (2 * ρ) := ⟨hρ, by linarith⟩
        have hg := profileState_dist_le hρ (hW α).1 (hW α₀).1 (hnear ρ ht) r
          (show r ∈ Icc ρ r₁ from ⟨le_of_not_gt hn, hr.2⟩)
        have hexp : Real.exp ((K : ℝ) * (r - ρ)) ≤ P :=
          Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
            ((sub_le_sub_right hr.2 _).trans (le_max_left ..)) K.coe_nonneg)
        calc
          _ ≤ (C * |α - α₀|) * Real.exp ((K : ℝ) * (r - ρ)) := hg
          _ ≤ (C * |α - α₀|) * P := mul_le_mul_of_nonneg_left hexp (by positivity)
          _ ≤ ((C + 1) * |α - α₀|) * P := by
            gcongr
            linarith
          _ = _ := by dsimp [D]; ring
    have hsmall : D * |α - α₀| ≤ ε := by
      have hh := (le_div_iff₀ hD).mp (hα.le.trans (min_le_right .. : η ≤ ε / D))
      simpa only [mul_comm D] using hh
    have hb := hbound.trans hsmall
    rwa [Prod.dist_eq, Real.dist_eq, Real.dist_eq, max_le_iff] at hb

end GLSolvability
