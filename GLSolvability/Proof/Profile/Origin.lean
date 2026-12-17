/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GLSolvability.Proof.Profile.LocalRegular
public import GLSolvability.Proof.Profile.Positivity
public import GLSolvability.Proof.Profile.Symmetry

/-!
# Asymptotics of a profile at the origin

Node V8 of `BLUEPRINT.md` ((P3) of the note, with the sign). Every profile `w` has the form
`w(r) = r a(r²)` near `0`, with `a` smooth, `a(0) = α > 0` and `a'(0) = −α/8`. Hence
`w = αr − (α/8) r³ + O(r⁵)`, `w' = α − (3α/8) r² + O(r⁴)`, `w'' = −(3α/4) r + O(r³)` and
`w'/w = 1/r − r/4 + O(r³)` as `r ↓ 0`.

The proof identifies `w` near `0` with a regular solution of V1, by the uniqueness half of V1.
Then `α ≥ 0` because `w > 0` (V6), and `α ≠ 0` because the solution with `α = 0` is `0` (V2).

## Main results

* `GLSolvability.IsVortexProfile.exists_origin_expansion`
* `GLSolvability.IsVortexProfile.exists_origin_bounds`
-/

@[expose] public section

open Set Filter Topology
open scoped ContDiff

namespace GLSolvability

/-- **A profile is regular at the origin** (blueprint V8). For every profile `w` there are
`α > 0` with `w(r)/r → α`, and a smooth `a` on `(−δ, δ)` with `a(0) = α`, `a'(0) = −α/8` and
`4 s a'' + 8 a' + (1 − s a²) a = 0`, such that `w(r) = r a(r²)` on `[0, √δ)`. -/
theorem IsVortexProfile.exists_origin_expansion {w : ℝ → ℝ} (hw : IsVortexProfile w) :
    ∃ α > 0, Tendsto (fun r ↦ w r / r) (𝓝[>] 0) (𝓝 α) ∧
      ∃ δ > 0, ∃ a : ℝ → ℝ, ContDiffOn ℝ ∞ a (Ioo (-δ) δ) ∧ a 0 = α ∧ deriv a 0 = -α / 8 ∧
        (∀ s ∈ Ioo (-δ) δ,
          4 * s * deriv (deriv a) s + 8 * deriv a s + (1 - s * a s ^ 2) * a s = 0) ∧
        ∀ r ∈ Ico 0 (Real.sqrt δ), w r = r * a (r ^ 2) := by
  have hsol : SolvesProfileODE w (Ioo 0 1) := hw.solvesProfileODE.mono Ioo_subset_Ioi_self
  have h0 : Tendsto w (𝓝[>] 0) (𝓝 0) :=
    hw.tendsto_nhdsWithin_zero.mono_left (nhdsWithin_mono _ Ioi_subset_Ici_self)
  obtain ⟨α, hα, -⟩ := exists_tendsto_div_of_solvesProfileODE one_pos hsol h0
  have hαnn : 0 ≤ α := by
    apply ge_of_tendsto hα
    filter_upwards [self_mem_nhdsWithin] with r hr
    exact (div_pos (hw.pos hr) hr).le
  have hαpos : 0 < α := by
    rcases hαnn.lt_or_eq with h | h
    · exact h
    · subst h
      obtain ⟨ε', hε', he⟩ := eqOn_zero_of_solvesProfileODE one_pos hsol hα
      have := he ⟨half_pos hε', half_lt_self hε'⟩
      exact absurd this (hw.pos (half_pos hε')).ne'
  refine ⟨α, hαpos, hα, ?_⟩
  obtain ⟨δ₀, hδ₀, a, L, ha⟩ := exists_regular_local_solution α
  obtain ⟨hsm, ha0, hreg, hode, hd0, -, -⟩ := ha α ⟨by linarith, le_rfl⟩
  have hsq : 0 < Real.sqrt δ₀ := Real.sqrt_pos.mpr hδ₀
  have hreg_lim : Tendsto (fun r ↦ r * a α (r ^ 2) / r) (𝓝[>] 0) (𝓝 α) := by
    have hc : ContinuousAt (a α) 0 :=
      (hsm.contDiffAt (Ioo_mem_nhds (by linarith) hδ₀)).continuousAt
    have h2 : Tendsto (fun r : ℝ ↦ r ^ 2) (𝓝[>] 0) (𝓝 0) := by
      have := ((continuous_pow 2).tendsto (0:ℝ)).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
      simpa using this
    have : Tendsto (fun r : ℝ ↦ a α (r ^ 2)) (𝓝[>] 0) (𝓝 α) := by
      have := hc.tendsto.comp h2
      rwa [ha0] at this
    refine this.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with r hr
    field_simp [(show (0:ℝ) < r from hr).ne']
  obtain ⟨ε', hε', heq⟩ := eventuallyEq_of_solvesProfileODE hsq
    (hw.solvesProfileODE.mono Ioo_subset_Ioi_self) hreg hα hreg_lim
  refine ⟨min δ₀ (ε' ^ 2), lt_min hδ₀ (by positivity), a α, hsm.mono ?_, ha0, hd0, ?_, ?_⟩
  · exact Ioo_subset_Ioo (neg_le_neg (min_le_left _ _)) (min_le_left _ _)
  · intro s hs
    exact hode s ⟨lt_of_le_of_lt (neg_le_neg (min_le_left _ _)) hs.1,
      hs.2.trans_le (min_le_left _ _)⟩
  · intro r hr
    rcases hr.1.eq_or_lt with h | h
    · subst r
      simp [hw.apply_zero]
    have : Real.sqrt (min δ₀ (ε' ^ 2)) ≤ ε' := by
      calc _ ≤ Real.sqrt (ε' ^ 2) := Real.sqrt_le_sqrt (min_le_right _ _)
        _ = ε' := Real.sqrt_sq hε'.le
    exact heq ⟨h, hr.2.trans_le this⟩

private theorem derivFormula{w a : ℝ → ℝ} {δ : ℝ} (ha : ContDiffOn ℝ ∞ a (Ioo (-δ) δ))
    (hrep : ∀ r ∈ Ioo 0 (Real.sqrt δ), w r = r * a (r ^ 2)) {r : ℝ} (hr : r ∈ Ioo 0 (Real.sqrt δ)) :
    deriv w r = a (r ^ 2) + 2 * r ^ 2 * deriv a (r ^ 2) := by
  have hr2 : r ^ 2 < δ := (Real.lt_sqrt hr.1.le).mp hr.2
  have hmem : r ^ 2 ∈ Ioo (-δ) δ := ⟨by nlinarith [sq_nonneg r], hr2⟩
  have hda : DifferentiableAt ℝ a (r ^ 2) :=
    (ha.contDiffAt (Ioo_mem_nhds hmem.1 hmem.2)).differentiableAt (by simp)
  have hev : w =ᶠ[𝓝 r] fun r ↦ r * a (r ^ 2) :=
    Filter.eventuallyEq_of_mem (Ioo_mem_nhds hr.1 hr.2) hrep
  rw [hev.deriv_eq]
  have h : HasDerivAt (fun r : ℝ ↦ r * a (r ^ 2))
      (1 * a (r ^ 2) + r * (deriv a (r ^ 2) * (2 * r))) r := by
    have hp : HasDerivAt (fun r : ℝ ↦ r ^ 2) (2 * r) r := by
      simpa using hasDerivAt_pow 2 r
    have hc : HasDerivAt (fun r : ℝ ↦ a (r ^ 2)) (deriv a (r ^ 2) * (2 * r)) r :=
      HasDerivAt.comp (h := fun r : ℝ ↦ r ^ 2) r hda.hasDerivAt hp
    exact (hasDerivAt_id r).mul hc
  rw [h.deriv]
  ring

private theorem taylor2{a : ℝ → ℝ} {δ : ℝ} (hδ : 0 < δ) (ha : ContDiffOn ℝ ∞ a (Ioo (-δ) δ)) :
    ∃ M ≥ 0, ∀ s ∈ Icc 0 (δ/2), |deriv a s - deriv a 0| ≤ M * s ∧
      |a s - a 0 - deriv a 0 * s| ≤ M / 2 * s ^ 2 := by
  have ho : IsOpen (Ioo (-δ) δ) := isOpen_Ioo
  have hsub : Icc 0 (δ/2) ⊆ Ioo (-δ) δ := fun x hx => ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have h1 : ContDiffOn ℝ ∞ (deriv a) (Ioo (-δ) δ) := ha.deriv_of_isOpen ho (by simp)
  have h2 : ContinuousOn (deriv (deriv a)) (Ioo (-δ) δ) :=
    h1.continuousOn_deriv_of_isOpen ho (by simp)
  obtain ⟨M₀, hM₀⟩ := (isCompact_Icc).exists_bound_of_continuousOn (h2.mono hsub)
  set M := max M₀ 0
  have hdiff1 : ∀ x ∈ Ioo (-δ) δ, DifferentiableAt ℝ (deriv a) x := fun x hx =>
    (h1.contDiffAt (ho.mem_nhds hx)).differentiableAt (by simp)
  have hdiff0 : ∀ x ∈ Ioo (-δ) δ, DifferentiableAt ℝ a x := fun x hx =>
    (ha.contDiffAt (ho.mem_nhds hx)).differentiableAt (by simp)
  refine ⟨M, le_max_right _ _, fun s hs => ?_⟩
  have hd1 : ∀ t ∈ Icc 0 (δ/2), |deriv a t - deriv a 0| ≤ M * t := by
    intro t ht
    have := Convex.norm_image_sub_le_of_norm_deriv_le (f := deriv a) (s := Icc 0 (δ/2)) (C := M)
      (fun x hx => hdiff1 x (hsub hx)) (fun x hx => (hM₀ x hx).trans (le_max_left _ _))
      (convex_Icc _ _) ⟨le_rfl, by linarith [ht.1, ht.2]⟩ ht
    simpa [Real.norm_eq_abs, abs_of_nonneg ht.1] using this
  refine ⟨hd1 s hs, ?_⟩
  have key := image_norm_le_of_norm_deriv_right_le_deriv_boundary
    (f := fun t => a t - a 0 - deriv a 0 * t) (a := 0) (b := δ/2)
    (f' := fun t => deriv a t - deriv a 0)
    (B := fun t => M / 2 * t ^ 2) (B' := fun t => M * t) ?cont ?der (by simp) ?bder ?bound hs
  · simpa [Real.norm_eq_abs] using key
  case cont =>
    intro x hx
    exact (((hdiff0 x (hsub hx)).continuousAt.sub continuousAt_const).sub
      (continuousAt_const.mul continuousAt_id)).continuousWithinAt
  case der =>
    intro x hx
    have hx' : x ∈ Icc 0 (δ/2) := Ico_subset_Icc_self hx
    have := (((hdiff0 x (hsub hx')).hasDerivAt.sub_const (a 0)).sub
      ((hasDerivAt_id x).const_mul (deriv a 0)))
    convert this.hasDerivWithinAt using 1
    · funext t; simp [sub_sub]
    · ring
  case bder =>
    intro x
    have h := ((hasDerivAt_pow 2 x).const_mul (M / 2))
    exact h.congr_deriv (by norm_num; ring)
  case bound =>
    intro x hx
    simpa [Real.norm_eq_abs] using hd1 x (Ico_subset_Icc_self hx)

private theorem origin_first_bounds{w : ℝ → ℝ} (hw : IsVortexProfile w) :
    ∃ α > 0, Tendsto (fun r ↦ w r / r) (𝓝[>] 0) (𝓝 α) ∧ ∃ ρ > 0, ∃ C : ℝ, ∀ r ∈ Ioo 0 ρ,
      |w r - α * r| ≤ C * r ^ 3 ∧ |deriv w r - α| ≤ C * r ^ 2 ∧
      |w r - (α * r - α / 8 * r ^ 3)| ≤ C * r ^ 5 ∧
      |deriv w r - (α - 3 * α / 8 * r ^ 2)| ≤ C * r ^ 4 := by
  obtain ⟨α, hα, hlim, δ, hδ, a, ha, ha0, hd0, -, hrep⟩ := hw.exists_origin_expansion
  obtain ⟨M, hM, hT⟩ := taylor2 hδ ha
  rw [ha0, hd0] at hT
  set β := -α / 8 with hβ
  set K := |β| + M * δ with hK
  refine ⟨α, hα, hlim, Real.sqrt (δ / 2), Real.sqrt_pos.mpr (by positivity),
    max (3 * K) (5 * M / 2), fun r hr => ?_⟩
  have hr0 := hr.1
  have hs2 : r ^ 2 < δ / 2 := (Real.lt_sqrt hr0.le).mp hr.2
  have hrδ : r ∈ Ioo 0 (Real.sqrt δ) := ⟨hr0, (Real.lt_sqrt hr0.le).mpr (by linarith)⟩
  have hwr := hrep r (Ioo_subset_Ico_self hrδ)
  have hdw := derivFormula ha (fun t ht ↦ hrep t (Ioo_subset_Ico_self ht)) hrδ
  obtain ⟨h1, h2⟩ := hT (r ^ 2) ⟨sq_nonneg r, hs2.le⟩
  have hs0 : 0 ≤ r ^ 2 := sq_nonneg r
  have hKC : 3 * K ≤ max (3 * K) (5 * M / 2) := le_max_left _ _
  have hMC : 5 * M / 2 ≤ max (3 * K) (5 * M / 2) := le_max_right _ _
  have hA : |a (r ^ 2) - α| ≤ K * r ^ 2 := by
    have e : a (r ^ 2) - α = (a (r ^ 2) - α - β * r ^ 2) + β * r ^ 2 := by ring
    rw [e]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_of_nonneg hs0, hK]
    have : M / 2 * (r ^ 2) ^ 2 ≤ M * δ * r ^ 2 := by
      have := mul_le_mul_of_nonneg_left hs2.le (show 0 ≤ M / 2 * r ^ 2 by positivity)
      nlinarith
    nlinarith
  have hB : |deriv a (r ^ 2)| ≤ K := by
    have e : deriv a (r ^ 2) = (deriv a (r ^ 2) - β) + β := by ring
    rw [e]
    refine (abs_add_le _ _).trans ?_
    rw [hK]
    have : M * r ^ 2 ≤ M * δ := mul_le_mul_of_nonneg_left (by linarith) hM
    linarith
  have hK0 : 0 ≤ K := by positivity
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hwr, show r * a (r ^ 2) - α * r = r * (a (r ^ 2) - α) by ring, abs_mul,
      abs_of_pos hr0]
    calc r * |a (r ^ 2) - α| ≤ r * (K * r ^ 2) := mul_le_mul_of_nonneg_left hA hr0.le
      _ ≤ max (3 * K) (5 * M / 2) * r ^ 3 := by nlinarith [pow_pos hr0 3]
  · rw [hdw, show a (r ^ 2) + 2 * r ^ 2 * deriv a (r ^ 2) - α =
      (a (r ^ 2) - α) + 2 * r ^ 2 * deriv a (r ^ 2) by ring]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_of_nonneg (by positivity : (0:ℝ) ≤ 2 * r ^ 2)]
    have := mul_le_mul_of_nonneg_left hB (show (0:ℝ) ≤ 2 * r ^ 2 by positivity)
    nlinarith
  · rw [hwr, show r * a (r ^ 2) - (α * r - α / 8 * r ^ 3) = r * (a (r ^ 2) - α - β * r ^ 2) by
      rw [hβ]; ring, abs_mul, abs_of_pos hr0]
    calc r * |a (r ^ 2) - α - β * r ^ 2| ≤ r * (M / 2 * (r ^ 2) ^ 2) :=
          mul_le_mul_of_nonneg_left h2 hr0.le
      _ ≤ max (3 * K) (5 * M / 2) * r ^ 5 := by nlinarith [pow_pos hr0 5]
  · rw [hdw, show a (r ^ 2) + 2 * r ^ 2 * deriv a (r ^ 2) - (α - 3 * α / 8 * r ^ 2) =
      (a (r ^ 2) - α - β * r ^ 2) + 2 * r ^ 2 * (deriv a (r ^ 2) - β) by rw [hβ]; ring]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_of_nonneg (by positivity : (0:ℝ) ≤ 2 * r ^ 2)]
    have := mul_le_mul_of_nonneg_left h1 (show (0:ℝ) ≤ 2 * r ^ 2 by positivity)
    nlinarith [pow_pos hr0 4]

/-- **Expansion of a profile at the origin** (blueprint V8, paper (1.3)). For every profile `w`
there is `α > 0` with `w(r)/r → α`, `w = αr + O(r³)`, `w' = α + O(r²)`, and, with `β = −α/8`,
`w = αr + βr³ + O(r⁵)`, `w' = α + 3βr² + O(r⁴)`, `w'' = 6βr + O(r³)` and
`w'/w = 1/r + 2(β/α) r + O(r³) = 1/r − r/4 + O(r³)` as `r ↓ 0`. -/
theorem IsVortexProfile.exists_origin_bounds {w : ℝ → ℝ} (hw : IsVortexProfile w) :
    ∃ α > 0, Tendsto (fun r ↦ w r / r) (𝓝[>] 0) (𝓝 α) ∧ ∃ ρ > 0, ∃ C : ℝ, ∀ r ∈ Ioo 0 ρ,
      |w r - α * r| ≤ C * r ^ 3 ∧ |deriv w r - α| ≤ C * r ^ 2 ∧
      |w r - (α * r - α / 8 * r ^ 3)| ≤ C * r ^ 5 ∧
      |deriv w r - (α - 3 * α / 8 * r ^ 2)| ≤ C * r ^ 4 ∧
      |deriv (deriv w) r + 3 * α / 4 * r| ≤ C * r ^ 3 ∧
      |deriv w r / w r - (1 / r - r / 4)| ≤ C * r ^ 3 := by
  obtain ⟨α, hα, hlim, ρ, hρ, C, hbounds⟩ := origin_first_bounds hw
  have hC : 0 ≤ C := by
    have hh := (abs_nonneg _).trans (hbounds (ρ / 2) ⟨by linarith, by linarith⟩).1
    exact nonneg_of_mul_nonneg_left hh (pow_pos (half_pos hρ) 3)
  let R := min ρ (min 1 (Real.sqrt (α / (2 * (C + 1)))))
  have hR : 0 < R := lt_min hρ (lt_min one_pos (Real.sqrt_pos.mpr (by positivity)))
  let B := α + C
  have hB : 0 ≤ B := by positivity
  let D := 3 * C + B ^ 3 + 2 * (2 * C + C / 4) / α
  have hCD : C ≤ D := by dsimp [D]; linarith [show 0 ≤ B ^ 3 by positivity,
    show 0 ≤ 2 * (2 * C + C / 4) / α by positivity]
  refine ⟨α, hα, hlim, R, hR, D, fun r hr ↦ ?_⟩
  have hr0 := hr.1
  have hr1 : r ≤ 1 := hr.2.le.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hrs : r ^ 2 ≤ α / (2 * (C + 1)) :=
    (Real.lt_sqrt hr0.le).mp
      (hr.2.trans_le ((min_le_right _ _).trans (min_le_right _ _))) |>.le
  obtain ⟨h0, h1, h2, h3⟩ := hbounds r ⟨hr0, hr.2.trans_le (min_le_left _ _)⟩
  have hwpos := hw.pos hr0
  have hwlo : α * r / 2 ≤ w r := by
    have he := (le_div_iff₀ (show 0 < 2 * (C + 1) by positivity)).mp hrs
    have hh : C * r ^ 2 ≤ α / 2 := by nlinarith [sq_nonneg r]
    have hm := mul_le_mul_of_nonneg_right hh hr0.le
    linarith [(abs_le.mp h0).1]
  have hwhi : w r ≤ B * r := by
    have hr2 : r ^ 2 ≤ 1 := by nlinarith
    have hm := mul_le_mul_of_nonneg_left hr2 (show 0 ≤ C * r by positivity)
    dsimp [B]
    linarith [(abs_le.mp h0).2]
  let e := w r - (α * r - α / 8 * r ^ 3)
  let f := deriv w r - (α - 3 * α / 8 * r ^ 2)
  have he : |e| ≤ C * r ^ 5 := h2
  have hf : |f| ≤ C * r ^ 4 := h3
  refine ⟨h0.trans (by gcongr), h1.trans (by gcongr), h2.trans (by gcongr),
    h3.trans (by gcongr), ?_, ?_⟩
  · have hid : deriv (deriv w) r + 3 * α / 4 * r =
        e / r ^ 2 - f / r - (w r - α * r) + w r ^ 3 := by
      rw [hw.deriv_deriv_eq hr0]
      dsimp [e, f]
      field_simp [hr0.ne']
      ring
    have he' : |e / r ^ 2| ≤ C * r ^ 3 := by
      rw [abs_div, abs_of_pos (pow_pos hr0 2), div_le_iff₀ (pow_pos hr0 2)]
      rw [show C * r ^ 3 * r ^ 2 = C * r ^ 5 by ring]
      exact he
    have hf' : |f / r| ≤ C * r ^ 3 := by
      rw [abs_div, abs_of_pos hr0, div_le_iff₀ hr0]
      rw [show C * r ^ 3 * r = C * r ^ 4 by ring]
      exact hf
    have hcub : |w r ^ 3| ≤ B ^ 3 * r ^ 3 := by
      rw [abs_of_pos (pow_pos hwpos 3), ← mul_pow]
      exact pow_le_pow_left₀ hwpos.le hwhi _
    rw [hid]
    calc
      _ ≤ |e / r ^ 2 - f / r - (w r - α * r)| + |w r ^ 3| := abs_add_le _ _
      _ ≤ (|e / r ^ 2 - f / r| + |w r - α * r|) + |w r ^ 3| := by
        gcongr
        exact abs_sub _ _
      _ ≤ ((|e / r ^ 2| + |f / r|) + |w r - α * r|) + |w r ^ 3| := by
        gcongr
        exact abs_sub _ _
      _ ≤ (3 * C + B ^ 3) * r ^ 3 := by linarith
      _ ≤ D * r ^ 3 := by
        apply mul_le_mul_of_nonneg_right _ (pow_nonneg hr0.le _)
        dsimp [D]
        linarith [show 0 ≤ 2 * (2 * C + C / 4) / α by positivity]
  · have hid : deriv w r / w r - (1 / r - r / 4) =
        (r * f - e + (r ^ 2 / 4) * (w r - α * r)) / (r * w r) := by
      dsimp [e, f]
      field_simp [hr0.ne', hwpos.ne']
      ring
    have hn : |r * f - e + (r ^ 2 / 4) * (w r - α * r)| ≤ (2 * C + C / 4) * r ^ 5 := by
      calc
        _ ≤ |r * f - e| + |(r ^ 2 / 4) * (w r - α * r)| := abs_add_le _ _
        _ ≤ (r * |f| + |e|) + (r ^ 2 / 4) * |w r - α * r| := by
          rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ r ^ 2 / 4)]
          have ht : |r * f - e| ≤ |r * f| + |e| := abs_sub _ _
          rw [abs_mul, abs_of_pos hr0] at ht
          exact add_le_add_left ht _
        _ ≤ (r * (C * r ^ 4) + C * r ^ 5) + (r ^ 2 / 4) * (C * r ^ 3) := by
          gcongr
        _ = _ := by ring
    have hden := mul_le_mul_of_nonneg_left hwlo hr0.le
    have hcoef : 0 ≤ 2 * (2 * C + C / 4) / α := by positivity
    rw [hid, abs_div, abs_of_pos (mul_pos hr0 hwpos), div_le_iff₀ (mul_pos hr0 hwpos)]
    calc
      _ ≤ (2 * C + C / 4) * r ^ 5 := hn
      _ = (2 * (2 * C + C / 4) / α * r ^ 3) * (r * (α * r / 2)) := by
        field_simp [hα.ne']
      _ ≤ (2 * (2 * C + C / 4) / α * r ^ 3) * (r * w r) :=
        mul_le_mul_of_nonneg_left hden (by positivity)
      _ ≤ D * r ^ 3 * (r * w r) := by
        gcongr
        dsimp [D]
        linarith [show 0 ≤ B ^ 3 by positivity]

end GLSolvability
