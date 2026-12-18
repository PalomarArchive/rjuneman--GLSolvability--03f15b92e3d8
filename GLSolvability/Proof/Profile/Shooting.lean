/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GLSolvability.Proof.Profile.Continuation
public import GLSolvability.Proof.Profile.ShootingBounds

/-!
# Existence of the profile by shooting

Node V4 of `BLUEPRINT.md` ((S2) of the note, after Chen–Elliott–Qi [1, §2]). Let `W α` be the
shooting family of V3. For `α > 0` the solution starts with `w' > 0` and `0 < w < 1`; let `T(α)`
be the first radius where this fails. Either `w'(T) = 0` with `w(T) < 1` (the solution *turns*),
or `w(T) = 1` with `w'(T) > 0` (it *overshoots*), or `T = ∞`. The turning and overshooting slopes
form disjoint open sets (continuous dependence, V3, with `w''(T) < 0` at a first critical point
and `w'(T) > 0` at a first time `w = 1`); both are nonempty (slopes `≤ 1/6` turn before `r = 3`,
slopes `≥ 2` overshoot before `r = 1`). Since `(0, ∞)` is connected, some `α* > 0` does neither,
and `W α*` is increasing with values in `(0, 1)`, so it tends to `1` and is a profile.

## Main results

* `GLSolvability.exists_isVortexProfile`
-/

@[expose] public section

open Set Filter Topology

namespace GLSolvability

/-- `w` turns at `z`: first critical point before reaching `1`. -/
private def Turns (w : ℝ → ℝ) (z : ℝ) : Prop :=
  0 < z ∧ deriv w z = 0 ∧ (∀ r ∈ Ioo 0 z, 0 < deriv w r) ∧ ∀ r ∈ Ioc 0 z, w r < 1

/-- `w` overshoots at `z`: first time `w = 1`, with `w' > 0` up to `z`. -/
private def Overshoots (w : ℝ → ℝ) (z : ℝ) : Prop :=
  0 < z ∧ w z = 1 ∧ (∀ r ∈ Ioc 0 z, 0 < deriv w r) ∧ ∀ r ∈ Ioo 0 z, w r < 1

private theorem not_turns_and_overshoots {w : ℝ → ℝ} {z₁ z₂ : ℝ} (h₁ : Turns w z₁)
    (h₂ : Overshoots w z₂) : False := by
  rcases le_or_gt z₂ z₁ with h | h
  · exact absurd h₂.2.1 (h₁.2.2.2 z₂ ⟨h₂.1, h⟩).ne
  · exact absurd h₁.2.1 (h₂.2.2.1 z₁ ⟨h₁.1, h.le⟩).ne'

private theorem exists_good_near_zero {w : ℝ → ℝ} {α ρ C : ℝ} (hα : 0 < α) (hρ : 0 < ρ)
    (h0 : ∀ r ∈ Ioo 0 ρ, |w r - α * r| ≤ C * r ^ 3 ∧ |deriv w r - α| ≤ C * r ^ 2) :
    ∃ ρ' > 0, ρ' ≤ ρ ∧ ∀ r ∈ Ioo 0 ρ', 0 < w r ∧ w r < 1 ∧ 0 < deriv w r := by
  set K := |C| + α + 1 with hK
  have hK1 : 1 ≤ K := by linarith [abs_nonneg C]
  refine ⟨min ρ (min α 1 / (2 * K)), lt_min hρ (by positivity), min_le_left _ _, fun r hr ↦ ?_⟩
  obtain ⟨h1, h2⟩ := h0 r ⟨hr.1, hr.2.trans_le (min_le_left _ _)⟩
  have hr0 := hr.1
  have hrK : r < min α 1 / (2 * K) := hr.2.trans_le (min_le_right _ _)
  have hm1 : min α 1 ≤ 1 := min_le_right _ _
  have hmα : min α 1 ≤ α := min_le_left _ _
  have hrK' : 2 * K * r < min α 1 := by rwa [lt_div_iff₀ (by positivity), mul_comm] at hrK
  have hr1 : r < 1 := by nlinarith
  have hr2 : r ^ 2 ≤ r := by nlinarith
  have hr3 : r ^ 3 ≤ r := by nlinarith
  have hC3 : C * r ^ 3 ≤ |C| * r :=
    (le_abs_self C |> fun h ↦ by nlinarith [abs_nonneg C, pow_pos hr0 3])
  have hC2 : C * r ^ 2 ≤ |C| * r := by nlinarith [abs_nonneg C, le_abs_self C, pow_pos hr0 2]
  obtain ⟨h1l, h1u⟩ := abs_le.mp h1
  obtain ⟨h2l, h2u⟩ := abs_le.mp h2
  refine ⟨?_, ?_, ?_⟩ <;> nlinarith [abs_nonneg C]

private theorem solvesProfileODE_of_abs_le_one {w : ℝ → ℝ}
    (hW : SolvesTruncatedProfileODE w (Ioi 0)) {T : ℝ} (hT : 0 < T)
    (hb : ∀ r ∈ Ioc 0 T, |w r| ≤ 1) :
    ∃ t > T, SolvesProfileODE w (Ioo 0 t) := by
  have hc : ContinuousAt w T := (hW.1.contDiffAt (Ioi_mem_nhds hT)).continuousAt
  have hev : ∀ᶠ r in 𝓝 T, |w r| < 2 :=
    hc.abs.eventually_lt continuousAt_const ((hb T ⟨hT, le_rfl⟩).trans_lt (by norm_num))
  obtain ⟨l, u, hu, hsu⟩ := mem_nhds_iff_exists_Ioo_subset.mp hev
  refine ⟨u, hu.2, (hW.mono fun r (hr : r ∈ Ioo 0 u) ↦ hr.1).solvesProfileODE fun r hr ↦ ?_⟩
  rcases le_or_gt r T with h | h
  · exact (hb r ⟨hr.1, h⟩).trans (by norm_num)
  · exact (hsu ⟨hu.1.trans h, hr.2⟩).le

private theorem continuousAt_deriv {w : ℝ → ℝ} (hW : SolvesTruncatedProfileODE w (Ioi 0)) {r : ℝ}
    (hr : 0 < r) : ContinuousAt (deriv w) r :=
  (hW.1.continuousOn_deriv_of_isOpen isOpen_Ioi (by norm_num)).continuousAt (Ioi_mem_nhds hr)

private theorem continuousAt_w {w : ℝ → ℝ} (hW : SolvesTruncatedProfileODE w (Ioi 0)) {r : ℝ}
    (hr : 0 < r) : ContinuousAt w r :=
  (hW.1.contDiffAt (Ioi_mem_nhds hr)).continuousAt

/-- Positivity of `w` up to `T` from `w' > 0` before `T` and the bounds near `0`. -/
private theorem pos_of_deriv_pos {w : ℝ → ℝ} {α ρ C : ℝ} (hW : SolvesTruncatedProfileODE w (Ioi 0))
    (hα : 0 < α) (hρ : 0 < ρ)
    (h0 : ∀ r ∈ Ioo 0 ρ, |w r - α * r| ≤ C * r ^ 3 ∧ |deriv w r - α| ≤ C * r ^ 2)
    {T : ℝ} (hd : ∀ r ∈ Ioo 0 T, 0 < deriv w r) : ∀ r ∈ Ioc 0 T, 0 < w r := by
  obtain ⟨ρ', hρ', -, hgood⟩ := exists_good_near_zero hα hρ h0
  intro r hr
  have hmono : MonotoneOn w (Ioc 0 T) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ioc 0 T)
      (fun x hx ↦ (continuousAt_w hW hx.1).continuousWithinAt) (fun x hx ↦ ?_) (fun x hx ↦ ?_)
    · rw [interior_Ioc] at hx
      exact ((hW.1.contDiffAt (Ioi_mem_nhds hx.1)).differentiableAt (by norm_num))
        |>.differentiableWithinAt
    · rw [interior_Ioc] at hx
      exact (hd x hx).le
  set s := min r (ρ' / 2)
  have hs : 0 < s := lt_min hr.1 (half_pos hρ')
  have hsρ : s < ρ' := (min_le_right _ _).trans_lt (half_lt_self hρ')
  exact (hgood s ⟨hs, hsρ⟩).1.trans_le
    (hmono ⟨hs, (min_le_left _ _).trans hr.2⟩ hr (min_le_left _ _))

/-- **Exit time.** If `w' ≤ 0` or `w ≥ 1` at some `z > 0`, then `w` turns or overshoots at some
`T ≤ z`. -/
private theorem exists_turns_or_overshoots {w : ℝ → ℝ} {α ρ C z : ℝ}
    (hW : SolvesTruncatedProfileODE w (Ioi 0)) (hα : 0 < α) (hρ : 0 < ρ)
    (h0 : ∀ r ∈ Ioo 0 ρ, |w r - α * r| ≤ C * r ^ 3 ∧ |deriv w r - α| ≤ C * r ^ 2)
    (hz : 0 < z) (hE : deriv w z ≤ 0 ∨ 1 ≤ w z) :
    ∃ T ∈ Ioc 0 z, Turns w T ∨ Overshoots w T := by
  obtain ⟨ρ', hρ', -, hgood⟩ := exists_good_near_zero hα hρ h0
  have hzρ : ρ' ≤ z := by
    by_contra h
    have := hgood z ⟨hz, lt_of_not_ge h⟩
    rcases hE with h' | h' <;> linarith [this.2.1, this.2.2]
  set E := Icc (ρ' / 2) z ∩ (fun r ↦ (deriv w r, w r)) ⁻¹' {p : ℝ × ℝ | p.1 ≤ 0 ∨ 1 ≤ p.2}
    with hEdef
  have hpos : ∀ r ∈ Icc (ρ' / 2) z, 0 < r := fun r hr ↦ (half_pos hρ').trans_le hr.1
  have hEc : IsClosed E := by
    refine ContinuousOn.preimage_isClosed_of_isClosed ?_ isClosed_Icc ?_
    · exact fun r hr ↦ ((continuousAt_deriv hW (hpos r hr)).prodMk
        (continuousAt_w hW (hpos r hr))).continuousWithinAt
    · exact (isClosed_le continuous_fst continuous_const).union
        (isClosed_le continuous_const continuous_snd)
  have hzE : z ∈ E := ⟨⟨by linarith, le_rfl⟩, hE⟩
  have hEb : BddBelow E := ⟨ρ' / 2, fun r hr ↦ hr.1.1⟩
  set T := sInf E with hTdef
  have hTE : T ∈ E := hEc.csInf_mem ⟨z, hzE⟩ hEb
  have hT0 : 0 < T := hpos T hTE.1
  have hTz : T ≤ z := hTE.1.2
  -- before `T`
  have hbefore : ∀ r ∈ Ioo 0 T, w r < 1 ∧ 0 < deriv w r := by
    intro r hr
    by_cases hrρ : r < ρ'
    · exact ⟨(hgood r ⟨hr.1, hrρ⟩).2.1, (hgood r ⟨hr.1, hrρ⟩).2.2⟩
    · by_contra hbad
      have hrE : r ∈ E := by
        refine ⟨⟨by linarith [not_lt.mp hrρ], hr.2.le.trans hTz⟩, ?_⟩
        show deriv w r ≤ 0 ∨ 1 ≤ w r
        rcases not_and_or.mp hbad with h | h
        · exact Or.inr (not_lt.mp h)
        · exact Or.inl (not_lt.mp h)
      exact absurd (csInf_le hEb hrE) (not_le.mpr hr.2)
  -- limits from the left at `T`
  have hleft {f : ℝ → ℝ} {c : ℝ} (hf : ContinuousAt f T) (h : ∀ r ∈ Ioo 0 T, f r ≤ c) :
      f T ≤ c := by
    refine le_of_tendsto (hf.tendsto.mono_left (nhdsWithin_le_nhds (s := Iio T))) ?_
    filter_upwards [Ioo_mem_nhdsLT hT0] with r hr using h r hr
  have hwT : w T ≤ 1 := hleft (continuousAt_w hW hT0) fun r hr ↦ (hbefore r hr).1.le
  have hdT : 0 ≤ deriv w T := by
    have := hleft (f := fun r ↦ -deriv w r) (c := 0) (continuousAt_deriv hW hT0).neg
      fun r hr ↦ by simp only [Left.neg_nonpos_iff]; exact (hbefore r hr).2.le
    simpa using this
  have hwpos := pos_of_deriv_pos hW hα hρ h0 fun r hr ↦ (hbefore r hr).2
  obtain ⟨t, htT, hsol⟩ := solvesProfileODE_of_abs_le_one hW hT0 fun r hr ↦ by
    rw [abs_le]
    refine ⟨by linarith [hwpos r hr], ?_⟩
    rcases hr.2.lt_or_eq with h | h
    · exact (hbefore r ⟨hr.1, h⟩).1.le
    · rw [h]; exact hwT
  refine ⟨T, ⟨hT0, hTz⟩, ?_⟩
  rcases hwT.lt_or_eq with h1 | h1
  · -- turns
    left
    have hd0 : deriv w T = 0 := by
      rcases hTE.2 with h | h
      · exact le_antisymm h hdT
      · exact absurd h (not_le.mpr h1)
    refine ⟨hT0, hd0, fun r hr ↦ (hbefore r hr).2, fun r hr ↦ ?_⟩
    rcases hr.2.lt_or_eq with h | h
    · exact (hbefore r ⟨hr.1, h⟩).1
    · rw [h]; exact h1
  · -- overshoots
    right
    have hdpos := hsol.deriv_pos_of_first_eq_one ⟨hT0, htT⟩ h1 fun r hr ↦ (hbefore r hr).1
    refine ⟨hT0, h1, fun r hr ↦ ?_, fun r hr ↦ (hbefore r hr).1⟩
    rcases hr.2.lt_or_eq with h | h
    · exact (hbefore r ⟨hr.1, h⟩).2
    · rw [h]; exact hdpos

/-- Bounds near `0` for each `α > 0`, from V3's uniform clause. -/
private def NearZero (W : ℝ → ℝ → ℝ) : Prop :=
  ∀ α > 0, ∃ ρ > 0, ∃ C : ℝ, ∀ r ∈ Ioo 0 ρ,
    |W α r - α * r| ≤ C * r ^ 3 ∧ |deriv (W α) r - α| ≤ C * r ^ 2

/-- V3's continuous dependence clause, verbatim. -/
private def ContDep (W : ℝ → ℝ → ℝ) : Prop :=
  ∀ α₀ r₁ ε : ℝ, 0 < ε → ∃ η > 0, ∀ α, |α - α₀| < η → ∀ r ∈ Ioc 0 r₁,
    |W α r - W α₀ r| ≤ ε ∧ |deriv (W α) r - deriv (W α₀) r| ≤ ε

private theorem differentiableAt_w {w : ℝ → ℝ} (hW : SolvesTruncatedProfileODE w (Ioi 0)) {r : ℝ}
    (hr : 0 < r) : DifferentiableAt ℝ w r :=
  (hW.1.contDiffAt (Ioi_mem_nhds hr)).differentiableAt (by norm_num)

/-- **`A` is open** (step 8). -/
private theorem isOpen_turns {W : ℝ → ℝ → ℝ} (hW : ∀ α, SolvesTruncatedProfileODE (W α) (Ioi 0))
    (hnear : NearZero W) (hcont : ContDep W) :
    IsOpen {α | 0 < α ∧ ∃ z, Turns (W α) z} := by
  rw [Metric.isOpen_iff]
  rintro α₀ ⟨hα₀, z, hz0, hdz, hinc, hlt⟩
  obtain ⟨ρ, hρ, C, h0⟩ := hnear α₀ hα₀
  set w := W α₀ with hwdef
  have hwpos := pos_of_deriv_pos (hW α₀) hα₀ hρ h0 hinc
  obtain ⟨t, hzt, hsol⟩ := solvesProfileODE_of_abs_le_one (hW α₀) hz0 fun r hr ↦
    abs_le.mpr ⟨by linarith [hwpos r hr], (hlt r hr).le⟩
  have hdd := (hsol.deriv_deriv_neg_of_first_critical ⟨hz0, hzt⟩ (hwpos z ⟨hz0, le_rfl⟩) hdz
    hinc).1
  have hsign := eventually_nhdsWithin_sign_eq_of_deriv_neg hdd hdz
  obtain ⟨l, u, hu, hsu⟩ := mem_nhds_iff_exists_Ioo_subset.mp hsign
  set z₁ := (z + u) / 2 with hz₁
  have hzz₁ : z < z₁ := by rw [hz₁]; linarith [hu.2]
  have hz₁u : z₁ < u := by rw [hz₁]; linarith [hu.2]
  have hz₁0 : 0 < z₁ := hz0.trans hzz₁
  have hneg : ∀ r ∈ Ioc z z₁, deriv w r < 0 := by
    intro r hr
    have h := hsu ⟨hu.1.trans hr.1, hr.2.trans_lt hz₁u⟩
    rwa [mem_ofPred, sign_neg (sub_neg.mpr hr.1), sign_eq_neg_one_iff] at h
  have hmono : MonotoneOn w (Ioc 0 z) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ioc 0 z)
      (fun x hx ↦ (continuousAt_w (hW α₀) hx.1).continuousWithinAt) (fun x hx ↦ ?_)
      (fun x hx ↦ ?_)
    · rw [interior_Ioc] at hx
      exact (differentiableAt_w (hW α₀) hx.1).differentiableWithinAt
    · rw [interior_Ioc] at hx
      exact (hinc x hx).le
  have hanti : AntitoneOn w (Icc z z₁) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc z z₁)
      (fun x hx ↦ (continuousAt_w (hW α₀) (hz0.trans_le hx.1)).continuousWithinAt)
      (fun x hx ↦ ?_) (fun x hx ↦ ?_)
    · rw [interior_Icc] at hx
      exact (differentiableAt_w (hW α₀) (hz0.trans hx.1)).differentiableWithinAt
    · rw [interior_Icc] at hx
      exact (hneg x ⟨hx.1, hx.2.le⟩).le
  have hwle : ∀ r ∈ Ioc 0 z₁, w r ≤ w z := by
    intro r hr
    rcases le_or_gt r z with h | h
    · exact hmono ⟨hr.1, h⟩ ⟨hz0, le_rfl⟩ h
    · exact hanti ⟨le_rfl, hzz₁.le⟩ ⟨h.le, hr.2⟩ h.le
  have hwz : w z < 1 := hlt z ⟨hz0, le_rfl⟩
  have hdz₁ : deriv w z₁ < 0 := hneg z₁ ⟨hzz₁, le_rfl⟩
  set ε := min (-deriv w z₁) (1 - w z) / 2 with hεdef
  have hε : 0 < ε := half_pos (lt_min (by linarith) (by linarith))
  have hε1 : ε < -deriv w z₁ :=
    (half_lt_self (lt_min (by linarith) (by linarith))).trans_le (min_le_left _ _)
  have hε2 : ε < 1 - w z :=
    (half_lt_self (lt_min (by linarith) (by linarith))).trans_le (min_le_right _ _)
  obtain ⟨η, hη, hclose⟩ := hcont α₀ z₁ ε hε
  refine ⟨min η α₀, lt_min hη hα₀, fun α hα ↦ ?_⟩
  rw [Metric.mem_ball, Real.dist_eq] at hα
  have hα1 : |α - α₀| < η := hα.trans_le (min_le_left _ _)
  have hαpos : 0 < α := by
    have := (abs_lt.mp (hα.trans_le (min_le_right _ _))).1
    linarith
  obtain ⟨ρα, hρα, Cα, h0α⟩ := hnear α hαpos
  have hc := hclose α hα1
  have hd1 : deriv (W α) z₁ < 0 := by
    have := (abs_le.mp (hc z₁ ⟨hz₁0, le_rfl⟩).2).2
    linarith
  obtain ⟨T, hT, hTO⟩ := exists_turns_or_overshoots (hW α) hαpos hρα h0α hz₁0 (Or.inl hd1.le)
  refine ⟨hαpos, ?_⟩
  rcases hTO with h | h
  · exact ⟨T, h⟩
  · exfalso
    have h1 := (abs_le.mp (hc T hT).1).2
    have h2 := hwle T hT
    have h3 := h.2.1
    linarith

/-- **`B` is open** (step 9). -/
private theorem isOpen_overshoots {W : ℝ → ℝ → ℝ}
    (hW : ∀ α, SolvesTruncatedProfileODE (W α) (Ioi 0)) (hnear : NearZero W) (hcont : ContDep W) :
    IsOpen {α | 0 < α ∧ ∃ z, Overshoots (W α) z} := by
  rw [Metric.isOpen_iff]
  rintro α₀ ⟨hα₀, z, hz0, hwz, hinc, hlt⟩
  obtain ⟨ρ, hρ, C, h0⟩ := hnear α₀ hα₀
  set w := W α₀ with hwdef
  have hdz : 0 < deriv w z := hinc z ⟨hz0, le_rfl⟩
  have hev : ∀ᶠ r in 𝓝 z, 0 < deriv w r :=
    continuousAt_const.eventually_lt (continuousAt_deriv (hW α₀) hz0) hdz
  obtain ⟨l, u, hu, hsu⟩ := mem_nhds_iff_exists_Ioo_subset.mp hev
  set z₁ := (z + u) / 2 with hz₁
  have hzz₁ : z < z₁ := by rw [hz₁]; linarith [hu.2]
  have hz₁u : z₁ < u := by rw [hz₁]; linarith [hu.2]
  have hz₁0 : 0 < z₁ := hz0.trans hzz₁
  have hinc₁ : ∀ r ∈ Ioc 0 z₁, 0 < deriv w r := by
    intro r hr
    rcases le_or_gt r z with h | h
    · exact hinc r ⟨hr.1, h⟩
    · exact hsu ⟨hu.1.trans h, hr.2.trans_lt hz₁u⟩
  have hsm : StrictMonoOn w (Icc z z₁) :=
    strictMonoOn_of_deriv_pos (convex_Icc z z₁)
      (fun x hx ↦ (continuousAt_w (hW α₀) (hz0.trans_le hx.1)).continuousWithinAt)
      fun x hx ↦ by
        rw [interior_Icc] at hx
        exact hinc₁ x ⟨hz0.trans hx.1, hx.2.le⟩
  have hw1 : 1 < w z₁ := hwz ▸ hsm ⟨le_rfl, hzz₁.le⟩ ⟨hzz₁.le, le_rfl⟩ hzz₁
  -- `m = inf_{(0, z₁]} w' > 0`
  obtain ⟨m, hm, hmle⟩ : ∃ m > 0, ∀ r ∈ Ioc 0 z₁, m ≤ deriv w r := by
    set ρ₂ := min (min ρ z₁) (min α₀ 1 / (2 * (|C| + 1))) with hρ₂
    have hρ₂0 : 0 < ρ₂ := lt_min (lt_min hρ hz₁0) (by positivity)
    have hρ₂z : ρ₂ ≤ z₁ := (min_le_left _ _).trans (min_le_right _ _)
    obtain ⟨x, hx, hxmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr hρ₂z)
      (fun r hr ↦ (continuousAt_deriv (hW α₀) (hρ₂0.trans_le hr.1)).continuousWithinAt)
    have hx0 : 0 < deriv w x := hinc₁ x ⟨hρ₂0.trans_le hx.1, hx.2⟩
    refine ⟨min (α₀ / 2) (deriv w x), lt_min (half_pos hα₀) hx0, fun r hr ↦ ?_⟩
    rcases lt_or_ge r ρ₂ with h | h
    · refine (min_le_left _ _).trans ?_
      have hrρ : r < ρ := h.trans_le ((min_le_left _ _).trans (min_le_left _ _))
      have hr2 : r < min α₀ 1 / (2 * (|C| + 1)) := h.trans_le (min_le_right _ _)
      have hm1 : min α₀ 1 ≤ 1 := min_le_right _ _
      have hmα : min α₀ 1 ≤ α₀ := min_le_left _ _
      have hr' : 2 * (|C| + 1) * r < min α₀ 1 := by
        rwa [lt_div_iff₀ (by positivity), mul_comm] at hr2
      have hr1 : r < 1 := by nlinarith [abs_nonneg C, hr.1]
      have h2 := (abs_le.mp (h0 r ⟨hr.1, hrρ⟩).2).1
      have hCr : C * r ^ 2 ≤ α₀ / 2 := by
        have : r ^ 2 ≤ r := by nlinarith [hr.1]
        have h3 : C * r ^ 2 ≤ |C| * r := by
          nlinarith [abs_nonneg C, le_abs_self C, hr.1, sq_nonneg r]
        nlinarith [abs_nonneg C, hr.1]
      linarith
    · exact (min_le_right _ _).trans (hxmin ⟨h, hr.2⟩)
  set ε := min m (w z₁ - 1) / 2 with hεdef
  have hε : 0 < ε := half_pos (lt_min hm (by linarith))
  have hε1 : ε < m := (half_lt_self (lt_min hm (by linarith))).trans_le (min_le_left _ _)
  have hε2 : ε < w z₁ - 1 :=
    (half_lt_self (lt_min hm (by linarith))).trans_le (min_le_right _ _)
  obtain ⟨η, hη, hclose⟩ := hcont α₀ z₁ ε hε
  refine ⟨min η α₀, lt_min hη hα₀, fun α hα ↦ ?_⟩
  rw [Metric.mem_ball, Real.dist_eq] at hα
  have hα1 : |α - α₀| < η := hα.trans_le (min_le_left _ _)
  have hαpos : 0 < α := by
    have := (abs_lt.mp (hα.trans_le (min_le_right _ _))).1
    linarith
  obtain ⟨ρα, hρα, Cα, h0α⟩ := hnear α hαpos
  have hc := hclose α hα1
  have hw1' : 1 ≤ W α z₁ := by
    have := (abs_le.mp (hc z₁ ⟨hz₁0, le_rfl⟩).1).1
    linarith
  obtain ⟨T, hT, hTO⟩ := exists_turns_or_overshoots (hW α) hαpos hρα h0α hz₁0 (Or.inr hw1')
  refine ⟨hαpos, ?_⟩
  rcases hTO with h | h
  · exfalso
    have h1 := (abs_le.mp (hc T hT).2).1
    have h2 := hmle T hT
    have h3 := h.2.1
    linarith
  · exact ⟨T, h⟩

/-- **Existence of the profile** (blueprint V4, Note (S2)): there is a vortex profile `w`, and it
satisfies `0 < w < 1` and `w' > 0` on `(0, ∞)`. -/
theorem exists_isVortexProfile :
    ∃ w : ℝ → ℝ, IsVortexProfile w ∧ ∀ r > 0, 0 < w r ∧ w r < 1 ∧ 0 < deriv w r := by
  obtain ⟨W, hW1, -, -, -, hunif, hcont⟩ := exists_shootingFamily
  have hW : ∀ α, SolvesTruncatedProfileODE (W α) (Ioi 0) := fun α ↦ (hW1 α).1
  have hnear : NearZero W := by
    intro α hα
    obtain ⟨ρ, hρ, L, h⟩ := hunif α
    exact ⟨ρ, hρ, L * |α|, fun r hr ↦ h α ⟨by linarith, le_rfl⟩ r hr⟩
  set A := {α | 0 < α ∧ ∃ z, Turns (W α) z} with hAdef
  set B := {α | 0 < α ∧ ∃ z, Overshoots (W α) z} with hBdef
  have hAo : IsOpen A := isOpen_turns hW hnear hcont
  have hBo : IsOpen B := isOpen_overshoots hW hnear hcont
  have hdisj : Disjoint A B := Set.disjoint_left.mpr fun α ⟨_, _, h₁⟩ ⟨_, _, h₂⟩ ↦
    not_turns_and_overshoots h₁ h₂
  have hsolve {α T : ℝ} (hb : ∀ r ∈ Ioo 0 T, 0 < W α r ∧ W α r < 1) :
      SolvesProfileODE (W α) (Ioo 0 T) :=
    ((hW α).mono fun r (hr : r ∈ Ioo 0 T) ↦ hr.1).solvesProfileODE fun r hr ↦
      abs_le.mpr ⟨by linarith [(hb r hr).1], by linarith [(hb r hr).2]⟩
  -- step 7: neither turning nor overshooting means good on `(0, ∞)`
  have hgood : ∀ α > 0, α ∉ A → α ∉ B →
      ∀ r > 0, 0 < W α r ∧ W α r < 1 ∧ 0 < deriv (W α) r := by
    intro α hα hA hB
    obtain ⟨ρ, hρ, C, h0⟩ := hnear α hα
    have h1 : ∀ r > 0, W α r < 1 ∧ 0 < deriv (W α) r := by
      intro r hr
      by_contra hbad
      have hE : deriv (W α) r ≤ 0 ∨ 1 ≤ W α r := by
        rcases not_and_or.mp hbad with h | h
        · exact Or.inr (not_lt.mp h)
        · exact Or.inl (not_lt.mp h)
      obtain ⟨T, -, hT | hT⟩ := exists_turns_or_overshoots (hW α) hα hρ h0 hr hE
      · exact hA ⟨hα, T, hT⟩
      · exact hB ⟨hα, T, hT⟩
    intro r hr
    have hpos := pos_of_deriv_pos (hW α) hα hρ h0 (T := r) fun x hx ↦ (h1 x hx.1).2
    exact ⟨hpos r ⟨hr, le_rfl⟩, (h1 r hr).1, (h1 r hr).2⟩
  -- step 10: `1/6 ∈ A`
  have hA6 : (1 / 6 : ℝ) ∈ A := by
    obtain ⟨ρ, hρ, C, h0⟩ := hnear (1 / 6) (by norm_num)
    by_contra hA
    by_cases hB : (1 / 6 : ℝ) ∈ B
    · obtain ⟨_, z, hz0, hwz, hinc, hlt⟩ := hB
      have hpos := pos_of_deriv_pos (hW _) (by norm_num) hρ h0 (T := z)
        fun x hx ↦ hinc x ⟨hx.1, hx.2.le⟩
      have hsol := hsolve (α := 1 / 6) (T := z) fun r hr ↦ ⟨hpos r ⟨hr.1, hr.2.le⟩, hlt r hr⟩
      rcases lt_or_ge 3 z with h3 | h3
      · exact hsol.false_of_slope_le h3 (fun r hr ↦ hpos r ⟨hr.1, hr.2.le⟩) hlt
          (fun r hr ↦ hinc r ⟨hr.1, hr.2.le⟩) hρ h0 le_rfl
      · have hb := hsol.shooting_bounds (fun r hr ↦ hpos r ⟨hr.1, hr.2.le⟩) hlt hρ h0
        have : W (1 / 6) z ≤ 1 / 2 := by
          refine le_of_tendsto ((continuousAt_w (hW _) hz0).tendsto.mono_left
            (nhdsWithin_le_nhds (s := Iio z))) ?_
          filter_upwards [Ioo_mem_nhdsLT hz0] with r hr
          have := (hb r hr).2.1
          linarith [hr.2]
        linarith
    · have hg := hgood (1 / 6) (by norm_num) hA hB
      have hsol := hsolve (α := 1 / 6) (T := 4) fun r hr ↦ ⟨(hg r hr.1).1, (hg r hr.1).2.1⟩
      exact hsol.false_of_slope_le (by norm_num) (fun r hr ↦ (hg r hr.1).1)
        (fun r hr ↦ (hg r hr.1).2.1) (fun r hr ↦ (hg r hr.1).2.2) hρ h0 le_rfl
  -- step 10: `2 ∈ B`
  have hB2 : (2 : ℝ) ∈ B := by
    obtain ⟨ρ, hρ, C, h0⟩ := hnear 2 (by norm_num)
    by_contra hB
    by_cases hA : (2 : ℝ) ∈ A
    · obtain ⟨_, z, hz0, hdz, hinc, hlt⟩ := hA
      have hpos := pos_of_deriv_pos (hW _) (by norm_num) hρ h0 hinc
      rcases lt_or_ge 1 z with h1 | h1
      · have hsol := hsolve (α := 2) (T := z) fun r hr ↦
          ⟨hpos r ⟨hr.1, hr.2.le⟩, hlt r ⟨hr.1, hr.2.le⟩⟩
        exact hsol.false_of_two_le_slope h1 (fun r hr ↦ hpos r ⟨hr.1, hr.2.le⟩)
          (fun r hr ↦ hlt r ⟨hr.1, hr.2.le⟩) hρ h0 le_rfl
      · obtain ⟨t, hzt, hsol⟩ := solvesProfileODE_of_abs_le_one (hW 2) hz0 fun r hr ↦
          abs_le.mpr ⟨by linarith [hpos r hr], (hlt r hr).le⟩
        have := (hsol.deriv_deriv_neg_of_first_critical ⟨hz0, hzt⟩ (hpos z ⟨hz0, le_rfl⟩) hdz
          hinc).2
        linarith
    · have hg := hgood 2 (by norm_num) hA hB
      have hsol := hsolve (α := 2) (T := 2) fun r hr ↦ ⟨(hg r hr.1).1, (hg r hr.1).2.1⟩
      exact hsol.false_of_two_le_slope (by norm_num) (fun r hr ↦ (hg r hr.1).1)
        (fun r hr ↦ (hg r hr.1).2.1) hρ h0 le_rfl
  -- step 11: connectedness
  have hcover : ¬ Ioi (0 : ℝ) ⊆ A ∪ B := by
    intro hsub
    rcases isPreconnected_Ioi.subset_or_subset hAo hBo hdisj hsub with h | h
    · exact Set.disjoint_left.mp hdisj (h (show (2 : ℝ) ∈ Ioi 0 by norm_num)) hB2
    · exact Set.disjoint_left.mp hdisj hA6 (h (show (1 / 6 : ℝ) ∈ Ioi 0 by norm_num))
  obtain ⟨α, hα, hαAB⟩ := Set.not_subset.mp hcover
  have hg := hgood α hα (fun h ↦ hαAB (Or.inl h)) (fun h ↦ hαAB (Or.inr h))
  have hsol : SolvesProfileODE (W α) (Ioi 0) :=
    (hW α).solvesProfileODE fun r hr ↦
      abs_le.mpr ⟨by linarith [(hg r hr).1], by linarith [(hg r hr).2.1]⟩
  refine ⟨W α, ⟨?_, hsol.1, hsol.2, (hW1 α).2.1, ?_⟩, hg⟩
  · intro r hr
    rcases (show (0 : ℝ) ≤ r from hr).eq_or_lt with h | h
    · subst h
      exact (hW1 α).2.2.1
    · exact (continuousAt_w (hW α) h).continuousWithinAt
  · exact hsol.tendsto_one_of_deriv_pos (fun r hr ↦ (hg r hr).1) (fun r hr ↦ (hg r hr).2.1)
      (fun r hr ↦ (hg r hr).2.2)

end GLSolvability
