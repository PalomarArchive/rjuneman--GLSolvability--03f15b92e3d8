/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GLSolvability.Proof.Profile.ProfileODE
public import GLSolvability.Preliminaries.Analysis.Calculus.ParametricIntegral
public import GLSolvability.Preliminaries.Analysis.ODE.Volterra
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Local regular solutions of the profile equation near the origin

Node V1 of `BLUEPRINT.md` (Note (S1); Hervé–Hervé [9, Prop. 1]). The profile equation (1.3),
`w'' + w'/r − w/r² + (1 − w²) w = 0`, has for each `α ∈ ℝ` a unique solution near `0` of the form
`w(r) = r a(r²)` with `a` smooth near `0` and `a(0) = α`. Here `a` solves
`4 s a'' + 8 a' + (1 − s a²) a = 0`, that is `(s² a')' = −(s/4)(1 − s a²) a`, and is the fixed
point of `a(s) = α − (1/4) ∫₀^s ∫₀¹ u N(σu, a(σu)) du dσ` with `N(t, x) = (1 − t x²) x`
(blueprint M2). The solutions depend Lipschitz-continuously on `α`, uniformly for `α` in a
compact set.

The converse (every solution vanishing at `0` is regular) is in `LocalUniqueness.lean`.

## Main results

* `GLSolvability.exists_regular_local_solution`
-/

@[expose] public section

open Filter MeasureTheory Set Topology
open scoped ContDiff

noncomputable section

namespace GLSolvability

private def profileNonlinearity (t x : ℝ) : ℝ := (1 - t * x ^ 2) * x

private def rayAverage (F : ℝ → ℝ) (s : ℝ) : ℝ :=
  ∫ u in (0 : ℝ)..1, u * F (s * u)

private def clamp (δ t : ℝ) : ℝ := max (-δ) (min δ t)

private theorem clamp_mem {δ : ℝ} (hδ : 0 ≤ δ) (t : ℝ) :
    clamp δ t ∈ Icc (-δ) δ :=
  ⟨le_max_left .., max_le (by linarith) (min_le_left ..)⟩

private theorem clamp_eq {δ t : ℝ} (ht : t ∈ Icc (-δ) δ) : clamp δ t = t := by
  simp [clamp, min_eq_right ht.2, max_eq_right ht.1]

private theorem ray_mem_Icc {δ s u : ℝ} (hs : s ∈ Icc (-δ) δ) (hu : u ∈ Icc (0 : ℝ) 1) :
    s * u ∈ Icc (-δ) δ := by
  apply abs_le.mp
  rw [abs_mul, abs_of_nonneg hu.1]
  exact (mul_le_of_le_one_right (abs_nonneg _) hu.2).trans (abs_le.mpr hs)

private theorem ray_mem_Ioo {δ s u : ℝ} (hs : s ∈ Ioo (-δ) δ) (hu : u ∈ Icc (0 : ℝ) 1) :
    s * u ∈ Ioo (-δ) δ := by
  apply abs_lt.mp
  rw [abs_mul, abs_of_nonneg hu.1]
  exact (mul_le_of_le_one_right (abs_nonneg _) hu.2).trans_lt (abs_lt.mpr hs)

private def clampedSource (δ : ℝ) (a : ℝ → ℝ) (t : ℝ) : ℝ :=
  profileNonlinearity t (a (clamp δ t))

private theorem continuous_clampedSource {δ : ℝ} (hδ : 0 ≤ δ) {a : ℝ → ℝ}
    (ha : ContinuousOn a (Icc (-δ) δ)) : Continuous (clampedSource δ a) := by
  have hc : Continuous (clamp δ) := continuous_const.max (continuous_const.min continuous_id)
  have he : Continuous (fun t ↦ a (clamp δ t)) := ha.comp_continuous hc (clamp_mem hδ)
  exact (continuous_const.sub (continuous_id.mul (he.pow 2))).mul he

private theorem continuous_rayAverage {F : ℝ → ℝ} (hF : Continuous F) :
    Continuous (rayAverage F) := by
  have h : ContDiffOn ℝ 0 (rayAverage F) univ :=
    contDiffOn_integral_mul_comp_mul (n := 0) isOpen_univ (fun _ _ _ _ ↦ mem_univ _)
      continuous_id (contDiffOn_zero.mpr hF.continuousOn)
  exact continuousOn_univ.mp h.continuousOn

private theorem abs_rayAverage_le {F : ℝ → ℝ} (hF : Continuous F) {δ s M : ℝ}
    (hs : s ∈ Icc (-δ) δ) (hM : ∀ t ∈ Icc (-δ) δ, |F t| ≤ M) :
    |rayAverage F s| ≤ M / 2 := by
  have hf : Continuous (fun u ↦ u * F (s * u)) :=
    continuous_id.mul (hF.comp (continuous_const.mul continuous_id))
  have hg : Continuous (fun u : ℝ ↦ u * M) := continuous_id.mul continuous_const
  rw [← Real.norm_eq_abs, rayAverage]
  calc
    _ ≤ ∫ u in (0 : ℝ)..1, ‖u * F (s * u)‖ :=
      intervalIntegral.norm_integral_le_integral_norm zero_le_one
    _ ≤ ∫ u in (0 : ℝ)..1, u * M :=
      intervalIntegral.integral_mono_on zero_le_one (hf.norm.intervalIntegrable _ _)
        (hg.intervalIntegrable _ _) fun u hu ↦ by
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hu.1]
          exact mul_le_mul_of_nonneg_left (hM _ (ray_mem_Icc hs hu)) hu.1
    _ = _ := by
      rw [intervalIntegral.integral_mul_const, integral_id]
      ring

private theorem rayAverage_sub {F G : ℝ → ℝ} (hF : Continuous F) (hG : Continuous G) (s : ℝ) :
    rayAverage F s - rayAverage G s = rayAverage (fun t ↦ F t - G t) s := by
  have hi {H : ℝ → ℝ} (hH : Continuous H) :
      IntervalIntegrable (fun u ↦ u * H (s * u)) volume 0 1 :=
    (continuous_id.mul (hH.comp (continuous_const.mul continuous_id))).intervalIntegrable _ _
  simp only [rayAverage, ← intervalIntegral.integral_sub (hi hF) (hi hG), mul_sub]

private theorem abs_profileNonlinearity_sub {δ R t x y : ℝ} (ht : t ∈ Icc (-δ) δ)
    (hx : |x| ≤ R) (hy : |y| ≤ R) :
    |profileNonlinearity t x - profileNonlinearity t y| ≤ (1 + 3 * δ * R ^ 2) * |x - y| := by
  have ht' : |t| ≤ δ := abs_le.mpr ht
  have hR : 0 ≤ R := (abs_nonneg x).trans hx
  have hδ : 0 ≤ δ := (abs_nonneg t).trans ht'
  have hxx : |x ^ 2| ≤ R ^ 2 := by
    rw [abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) hx _
  have hyy : |y ^ 2| ≤ R ^ 2 := by
    rw [abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) hy _
  have hxy : |x * y| ≤ R ^ 2 := by
    rw [abs_mul, pow_two]
    exact mul_le_mul hx hy (abs_nonneg _) hR
  have hsum : |x ^ 2 + x * y + y ^ 2| ≤ 3 * R ^ 2 := by
    calc
      _ ≤ |x ^ 2 + x * y| + |y ^ 2| := abs_add_le ..
      _ ≤ (|x ^ 2| + |x * y|) + |y ^ 2| := add_le_add_left (abs_add_le ..) _
      _ ≤ _ := by linarith
  have he : profileNonlinearity t x - profileNonlinearity t y =
      (x - y) * (1 - t * (x ^ 2 + x * y + y ^ 2)) := by
    unfold profileNonlinearity
    ring
  rw [he, abs_mul, mul_comm |x - y|]
  apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
  calc
    _ ≤ |(1 : ℝ)| + |-(t * (x ^ 2 + x * y + y ^ 2))| := by
      rw [sub_eq_add_neg]
      exact abs_add_le ..
    _ = 1 + |t| * |x ^ 2 + x * y + y ^ 2| := by rw [abs_one, abs_neg, abs_mul]
    _ ≤ _ := by
      have hh := mul_le_mul ht' hsum (abs_nonneg _) hδ
      linarith

private theorem abs_ray_sub_le {δ R D : ℝ} (hδ : 0 ≤ δ) {a b : ℝ → ℝ}
    (ha : ContinuousOn a (Icc (-δ) δ)) (hb : ContinuousOn b (Icc (-δ) δ))
    (haR : ∀ t ∈ Icc (-δ) δ, |a t| ≤ R) (hbR : ∀ t ∈ Icc (-δ) δ, |b t| ≤ R)
    (hD : ∀ t ∈ Icc (-δ) δ, |a t - b t| ≤ D) {s : ℝ} (hs : s ∈ Icc (-δ) δ) :
    |rayAverage (clampedSource δ a) s - rayAverage (clampedSource δ b) s| ≤
      ((1 + 3 * δ * R ^ 2) * D) / 2 := by
  have hca := continuous_clampedSource hδ ha
  have hcb := continuous_clampedSource hδ hb
  rw [rayAverage_sub hca hcb]
  apply abs_rayAverage_le (hca.sub hcb) hs
  intro t ht
  have ht' := clamp_mem hδ t
  exact (abs_profileNonlinearity_sub ht (haR _ ht') (hbR _ ht')).trans
    (mul_le_mul_of_nonneg_left (hD _ ht') (by positivity))

private def localMap (δ α : ℝ) (a : ℝ → ℝ) (s : ℝ) : ℝ :=
  α - (1 / 4) * ∫ σ in (0 : ℝ)..s, rayAverage (clampedSource δ a) σ

private theorem localMap_hasDerivAt {δ α : ℝ} (hδ : 0 ≤ δ) {a : ℝ → ℝ}
    (ha : ContinuousOn a (Icc (-δ) δ)) (s : ℝ) :
    HasDerivAt (localMap δ α a) (-(1 / 4) * rayAverage (clampedSource δ a) s) s := by
  have hc := continuous_rayAverage (continuous_clampedSource hδ ha)
  have hd := intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 s)
    (hc.stronglyMeasurable.stronglyMeasurableAtFilter) hc.continuousAt
  have he := (hasDerivAt_const s α).sub (hd.const_mul (1 / 4 : ℝ))
  rw [zero_sub, ← neg_mul] at he
  exact he.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)

private theorem abs_primitive_le {F : ℝ → ℝ} {δ M s : ℝ} (hδ : 0 ≤ δ)
    (hs : s ∈ Icc (-δ) δ) (hM : ∀ t ∈ Icc (-δ) δ, |F t| ≤ M) :
    |∫ t in (0 : ℝ)..s, F t| ≤ M * |s| := by
  simpa only [Real.norm_eq_abs, sub_zero, mul_comm M] using
    (intervalIntegral.norm_integral_le_of_norm_le_const
      (a := 0) (b := s) (C := M) (f := F) fun t ht ↦ by
        have h0 : (0 : ℝ) ∈ Icc (-δ) δ := ⟨by linarith, hδ⟩
        simpa only [Real.norm_eq_abs] using hM t (uIcc_subset_Icc h0 hs (uIoc_subset_uIcc ht)))

private theorem localMap_sub_bound {δ R D α : ℝ} (hδ : 0 ≤ δ) {a b : ℝ → ℝ}
    (ha : ContinuousOn a (Icc (-δ) δ)) (hb : ContinuousOn b (Icc (-δ) δ))
    (haR : ∀ t ∈ Icc (-δ) δ, |a t| ≤ R) (hbR : ∀ t ∈ Icc (-δ) δ, |b t| ≤ R)
    (hD : ∀ t ∈ Icc (-δ) δ, |a t - b t| ≤ D) {s : ℝ} (hs : s ∈ Icc (-δ) δ) :
    |localMap δ α a s - localMap δ α b s| ≤ (1 + 3 * δ * R ^ 2) * D * |s| / 8 := by
  have hA := continuous_rayAverage (continuous_clampedSource hδ ha)
  have hB := continuous_rayAverage (continuous_clampedSource hδ hb)
  have he : localMap δ α a s - localMap δ α b s =
      -(1 / 4 : ℝ) * ∫ σ in (0 : ℝ)..s,
        (rayAverage (clampedSource δ a) σ - rayAverage (clampedSource δ b) σ) := by
    rw [intervalIntegral.integral_sub (hA.intervalIntegrable ..) (hB.intervalIntegrable ..)]
    unfold localMap
    ring
  rw [he, abs_mul, abs_of_nonpos (by norm_num : -(1 / 4 : ℝ) ≤ 0), neg_neg]
  have h := abs_primitive_le hδ hs (fun _ ht ↦ abs_ray_sub_le hδ ha hb haR hbR hD ht)
  linarith

private theorem localMap_zero (δ α s : ℝ) : localMap δ α (fun _ ↦ 0) s = α := by
  simp [localMap, rayAverage, clampedSource, profileNonlinearity]

/-- The weighted contraction with constant weight gives the fixed points and parameter bounds. -/
private theorem exists_local_fixedPoints {A R δ : ℝ} (hA : 0 ≤ A) (hR : R = A + 1)
    (hδ : 0 < δ) (hδR : (1 + 3 * δ * R ^ 2) * δ * R ≤ 1) :
    ∃ a : ℝ → ℝ → ℝ, ∀ α ∈ Icc (-A) A,
      ContinuousOn (a α) (Icc (-δ) δ) ∧
      (∀ s ∈ Icc (-δ) δ, |a α s| ≤ R) ∧
      (∀ s ∈ Icc (-δ) δ, localMap δ α (a α) s = a α s) ∧
      (∀ s ∈ Icc (-δ) δ, |a α s| ≤ 2 * |α|) ∧
      ∀ β ∈ Icc (-A) A, ∀ s ∈ Icc (-δ) δ, |a α s - a β s| ≤ 2 * |α - β| := by
  let I := Icc (-δ) δ
  let C := {a : ℝ → ℝ | ContinuousOn a I}
  have hR₁ : 1 ≤ R := by linarith
  have hR₀ : 0 ≤ R := by linarith
  have h0 : (0 : ℝ) ∈ I := ⟨by linarith, hδ.le⟩
  have hC (u : ℕ → ℝ → ℝ) (v : ℝ → ℝ) (hu : ∀ n, u n ∈ C)
      (hv : ∀ ε > 0, ∀ᶠ n in atTop, ∀ r ∈ I, ‖u n r - v r‖ ≤ ε * (1 : ℝ)) :
      v ∈ C := by
    have hlim : TendstoUniformlyOn u v atTop I := by
      refine Metric.tendstoUniformlyOn_iff.mpr fun ε hε ↦ ?_
      filter_upwards [hv (ε / 2) (half_pos hε)] with n hn r hr
      rw [dist_eq_norm, norm_sub_rev]
      exact (hn r hr).trans_lt (by linarith)
    exact hlim.continuousOn (Frequently.of_forall hu)
  have hΦC {α : ℝ} (hα : α ∈ Icc (-A) A) (u : ℝ → ℝ) (hu : u ∈ C)
      (huR : ∀ r ∈ I, ‖u r‖ ≤ R * 1) :
      localMap δ α u ∈ C ∧ ∀ r ∈ I, ‖localMap δ α u r‖ ≤ R * 1 := by
    refine ⟨(continuous_iff_continuousAt.mpr fun s ↦
      (localMap_hasDerivAt hδ.le hu s).continuousAt).continuousOn, ?_⟩
    intro s hs
    have hb := localMap_sub_bound (α := α) hδ.le hu
      (continuousOn_const (c := (0 : ℝ)))
      (fun r hr ↦ by simpa [Real.norm_eq_abs] using huR r hr)
      (fun _ _ ↦ by simpa using hR₀)
      (fun r hr ↦ by simpa [Real.norm_eq_abs] using huR r hr) hs
    rw [localMap_zero] at hb
    have hscale : (1 + 3 * δ * R ^ 2) * R * |s| ≤ 1 := by
      calc
        _ ≤ (1 + 3 * δ * R ^ 2) * R * δ :=
          mul_le_mul_of_nonneg_left (abs_le.mpr hs) (by positivity)
        _ = (1 + 3 * δ * R ^ 2) * δ * R := by ring
        _ ≤ 1 := hδR
    rw [Real.norm_eq_abs, mul_one]
    calc
      _ ≤ |localMap δ α u s - α| + |α| := by
        simpa only [sub_add_cancel] using abs_add_le (localMap δ α u s - α) α
      _ ≤ R := by linarith [abs_le.mpr hα]
  have hΦlip (α : ℝ) (u : ℝ → ℝ) (hu : u ∈ C) (v : ℝ → ℝ) (hv : v ∈ C)
      (huR : ∀ r ∈ I, ‖u r‖ ≤ R * 1) (hvR : ∀ r ∈ I, ‖v r‖ ≤ R * 1)
      (D : ℝ) (hD : ∀ r ∈ I, ‖u r - v r‖ ≤ D * 1) (s : ℝ) (hs : s ∈ I) :
      ‖localMap δ α u s - localMap δ α v s‖ ≤ (1 / 2 : ℝ) * D * 1 := by
    have hD₀ : 0 ≤ D := by simpa only [mul_one] using (norm_nonneg _).trans (hD 0 h0)
    have hcoef₀ : 0 ≤ 1 + 3 * δ * R ^ 2 := by positivity
    have hcoef : (1 + 3 * δ * R ^ 2) * |s| ≤ 1 := by
      apply le_trans (mul_le_mul_of_nonneg_left (abs_le.mpr hs) hcoef₀)
      exact (le_mul_of_one_le_right (by positivity) hR₁).trans hδR
    have hb := localMap_sub_bound (α := α) hδ.le hu hv
      (fun r hr ↦ by simpa [Real.norm_eq_abs] using huR r hr)
      (fun r hr ↦ by simpa [Real.norm_eq_abs] using hvR r hr)
      (fun r hr ↦ by simpa [Real.norm_eq_abs] using hD r hr) hs
    have hsD := mul_le_mul_of_nonneg_right hcoef hD₀
    rw [Real.norm_eq_abs, mul_one]
    nlinarith
  have hex (α : ℝ) : ∃ a : ℝ → ℝ, α ∈ Icc (-A) A →
      a ∈ C ∧ (∀ r ∈ I, ‖a r‖ ≤ R * 1) ∧ (∀ r ∈ I, localMap δ α a r = a r) ∧
      ∀ v ∈ C, (∀ r ∈ I, ‖v r‖ ≤ R * 1) → ∀ e : ℝ,
        (∀ r ∈ I, ‖localMap δ α v r - v r‖ ≤ e * 1) →
          ∀ r ∈ I, ‖v r - a r‖ ≤ e / (1 - 1 / 2) * 1 := by
    by_cases hα : α ∈ Icc (-A) A
    · obtain ⟨a, ha, haR, hfix, herr⟩ := exists_fixedPoint_of_weighted_contraction
        (I := I) («ω» := fun _ ↦ (1 : ℝ)) (R := R) (q := 1 / 2)
        (fun _ _ ↦ zero_lt_one) (by norm_num) (by norm_num) C hC (localMap δ α)
        (hΦC hα) (hΦlip α) (u₀ := fun _ ↦ (0 : ℝ)) continuousOn_const
        (fun _ _ ↦ by simpa using hR₀)
      exact ⟨a, fun _ ↦ ⟨ha, haR, hfix, herr⟩⟩
    · exact ⟨fun _ ↦ 0, fun h ↦ (hα h).elim⟩
  choose a ha using hex
  refine ⟨a, fun α hα ↦ ?_⟩
  obtain ⟨hc, hbound, hfix, herr⟩ := ha α hα
  refine ⟨hc, (fun r hr ↦ by simpa [Real.norm_eq_abs] using hbound r hr), hfix, ?_, ?_⟩
  · intro r hr
    have h := herr (fun _ ↦ 0) continuousOn_const (fun _ _ ↦ by simpa using hR₀)
      |α| (fun _ _ ↦ by simp [localMap_zero, Real.norm_eq_abs]) r hr
    rw [zero_sub, norm_neg, Real.norm_eq_abs] at h
    convert h using 1
    ring
  · intro β hβ r hr
    obtain ⟨hbc, hbR, hbfix, _⟩ := ha β hβ
    have h := herr (a β) hbc hbR |α - β| (fun t ht ↦ by
      have he : localMap δ α (a β) t - a β t = α - β := by
        rw [← hbfix t ht]
        unfold localMap
        ring
      rw [he, Real.norm_eq_abs, mul_one]) r hr
    rw [norm_sub_rev, Real.norm_eq_abs] at h
    convert h using 1
    ring

private theorem localSolution_hasDerivAt {δ α : ℝ} (hδ : 0 ≤ δ) {a : ℝ → ℝ}
    (ha : ContinuousOn a (Icc (-δ) δ))
    (hfix : ∀ s ∈ Icc (-δ) δ, localMap δ α a s = a s) {s : ℝ} (hs : s ∈ Ioo (-δ) δ) :
    HasDerivAt a (-(1 / 4) * rayAverage (clampedSource δ a) s) s :=
  (localMap_hasDerivAt hδ ha s).congr_of_eventuallyEq
    (by filter_upwards [isOpen_Ioo.mem_nhds hs] with t ht
        exact (hfix t (Ioo_subset_Icc_self ht)).symm)

/-- The Volterra identity gains a derivative at each step of the smoothness induction. -/
private theorem localSolution_smooth {δ α : ℝ} (hδ : 0 ≤ δ) {a : ℝ → ℝ}
    (ha : ContinuousOn a (Icc (-δ) δ))
    (hfix : ∀ s ∈ Icc (-δ) δ, localMap δ α a s = a s) : ContDiffOn ℝ ∞ a (Ioo (-δ) δ) := by
  apply contDiffOn_infty.mpr
  intro n
  induction n with
  | zero => simpa only [Nat.cast_zero, contDiffOn_zero] using ha.mono Ioo_subset_Icc_self
  | succ n ih =>
    rw [Nat.cast_succ, contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioo]
    refine ⟨fun s hs ↦ (localSolution_hasDerivAt hδ ha hfix hs).differentiableAt
      |>.differentiableWithinAt, by simp, ?_⟩
    have hF : ContDiffOn ℝ n (clampedSource δ a) (Ioo (-δ) δ) := by
      have h := ((contDiffOn_const (c := (1 : ℝ))).sub (contDiffOn_id.mul (ih.pow 2))).mul ih
      apply h.congr
      intro t ht
      simp only [clampedSource, profileNonlinearity, clamp_eq (Ioo_subset_Icc_self ht), id_eq]
    have hS : ContDiffOn ℝ n (rayAverage (clampedSource δ a)) (Ioo (-δ) δ) :=
      contDiffOn_integral_mul_comp_mul isOpen_Ioo (fun _ hs _ hu ↦ ray_mem_Ioo hs hu)
        continuous_id hF
    exact (contDiffOn_const.mul hS).congr (fun s hs ↦
      (localSolution_hasDerivAt hδ ha hfix hs).deriv)

/-- Rewriting the ray average as a primitive removes the singular coefficient from the ODE. -/
private theorem sq_mul_rayAverage (F : ℝ → ℝ) (s : ℝ) :
    s ^ 2 * rayAverage F s = ∫ t in (0 : ℝ)..s, t * F t := by
  rcases eq_or_ne s 0 with rfl | hs
  · simp [rayAverage]
  · have h := intervalIntegral.integral_comp_mul_left (fun t ↦ t * F t) (a := 0) (b := 1) hs
    simp only [mul_zero, mul_one, smul_eq_mul] at h
    have he : (∫ u in (0 : ℝ)..1, (s * u) * F (s * u)) = s * rayAverage F s := by
      rw [rayAverage, ← intervalIntegral.integral_const_mul]
      congr 1
      funext u
      ring
    rw [he] at h
    calc
      _ = s * (s * rayAverage F s) := by ring
      _ = s * (s⁻¹ * ∫ t in (0 : ℝ)..s, t * F t) := by rw [h]
      _ = _ := by field_simp

private theorem localSolution_at_zero {δ α : ℝ} (hδ : 0 < δ) {a : ℝ → ℝ}
    (ha : ContinuousOn a (Icc (-δ) δ))
    (hfix : ∀ s ∈ Icc (-δ) δ, localMap δ α a s = a s) :
    a 0 = α ∧ deriv a 0 = -α / 8 := by
  have h0 : (0 : ℝ) ∈ Ioo (-δ) δ := ⟨by linarith, hδ⟩
  have ha0 : a 0 = α := by
    rw [← hfix 0 (Ioo_subset_Icc_self h0), localMap, intervalIntegral.integral_same]
    ring
  have hs : clampedSource δ a 0 = α := by
    simp [clampedSource, profileNonlinearity, clamp_eq (Ioo_subset_Icc_self h0), ha0]
  have hS : rayAverage (clampedSource δ a) 0 = α / 2 := by
    simp only [rayAverage, zero_mul, hs, intervalIntegral.integral_mul_const, integral_id]
    ring
  exact ⟨ha0, by rw [(localSolution_hasDerivAt hδ.le ha hfix h0).deriv, hS]; ring⟩

private theorem localSolution_ode {δ α : ℝ} (hδ : 0 < δ) {a : ℝ → ℝ}
    (ha : ContinuousOn a (Icc (-δ) δ))
    (hfix : ∀ s ∈ Icc (-δ) δ, localMap δ α a s = a s)
    (hc : ContDiffOn ℝ ∞ a (Ioo (-δ) δ)) {s : ℝ} (hs : s ∈ Ioo (-δ) δ) :
    4 * s * deriv (deriv a) s + 8 * deriv a s + (1 - s * a s ^ 2) * a s = 0 := by
  by_cases hs0 : s = 0
  · subst s
    obtain ⟨h0, hd0⟩ := localSolution_at_zero hδ ha hfix
    rw [h0, hd0]
    ring
  let F := clampedSource δ a
  have hF : Continuous (fun t ↦ t * F t) :=
    continuous_id.mul (continuous_clampedSource hδ.le ha)
  have hc' : ContDiffOn ℝ 1 (deriv a) (Ioo (-δ) δ) :=
    hc.deriv_of_isOpen isOpen_Ioo (WithTop.coe_le_coe.mpr le_top)
  have hda : HasDerivAt (deriv a) (deriv (deriv a) s) s :=
    ((hc'.contDiffAt (isOpen_Ioo.mem_nhds hs)).differentiableAt one_ne_zero).hasDerivAt
  have hleft := ((hasDerivAt_id s).pow 2).mul hda
  have hright := (intervalIntegral.integral_hasDerivAt_right (hF.intervalIntegrable 0 s)
    hF.stronglyMeasurable.stronglyMeasurableAtFilter hF.continuousAt).const_mul (-(1 / 4) : ℝ)
  have he : (fun t ↦ t ^ 2 * deriv a t) =ᶠ[𝓝 s]
      (fun t ↦ -(1 / 4 : ℝ) * ∫ u in (0 : ℝ)..t, u * F u) := by
    filter_upwards [isOpen_Ioo.mem_nhds hs] with t ht
    rw [(localSolution_hasDerivAt hδ.le ha hfix ht).deriv, ← sq_mul_rayAverage]
    ring
  have he' := hleft.unique (hright.congr_of_eventuallyEq he)
  change 2 * s ^ (2 - 1) * 1 * deriv a s + s ^ 2 * deriv (deriv a) s =
    -(1 / 4) * (s * F s) at he'
  have he'' : s * (4 * s * deriv (deriv a) s + 8 * deriv a s + F s) = 0 := by
    norm_num at he'
    linear_combination 4 * he'
  have hzero := (mul_eq_zero.mp he'').resolve_left hs0
  simpa only [F, clampedSource, clamp_eq (Ioo_subset_Icc_self hs), profileNonlinearity] using hzero

private theorem solvesProfileODE_of_regular {δ : ℝ} (hδ : 0 < δ) {a : ℝ → ℝ}
    (ha : ContDiffOn ℝ ∞ a (Ioo (-δ) δ))
    (hode : ∀ s ∈ Ioo (-δ) δ,
      4 * s * deriv (deriv a) s + 8 * deriv a s + (1 - s * a s ^ 2) * a s = 0) :
    SolvesProfileODE (fun r ↦ r * a (r ^ 2)) (Ioo 0 (Real.sqrt δ)) := by
  let J := Ioo (0 : ℝ) (Real.sqrt δ)
  have hs (r : ℝ) (hr : r ∈ J) : r ^ 2 ∈ Ioo (-δ) δ :=
    ⟨by linarith [sq_nonneg r], Real.sq_lt.mpr ⟨by
      linarith [Real.sqrt_nonneg δ, hr.1], hr.2⟩⟩
  have hc : ContDiffOn ℝ 2 a (Ioo (-δ) δ) := ha.of_le (WithTop.coe_le_coe.mpr le_top)
  have hc' := hc.deriv_of_isOpen isOpen_Ioo (by norm_num : (1 : ℕ∞ω) + 1 ≤ 2)
  have hda (r : ℝ) (hr : r ∈ J) :
      HasDerivAt a (deriv a (r ^ 2)) (r ^ 2) :=
    ((hc.contDiffAt (isOpen_Ioo.mem_nhds (hs r hr))).differentiableAt (by norm_num)).hasDerivAt
  have hdda (r : ℝ) (hr : r ∈ J) :
      HasDerivAt (deriv a) (deriv (deriv a) (r ^ 2)) (r ^ 2) :=
    ((hc'.contDiffAt (isOpen_Ioo.mem_nhds (hs r hr))).differentiableAt one_ne_zero).hasDerivAt
  have hp (r : ℝ) : HasDerivAt (fun t : ℝ ↦ t ^ 2) (2 * r) r := by
    have h := (hasDerivAt_id r).pow 2
    have h' : HasDerivAt (id ^ 2 : ℝ → ℝ) (2 * r) r := by simpa using h
    exact h'.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)
  have hw (r : ℝ) (hr : r ∈ J) :
      HasDerivAt (fun t ↦ t * a (t ^ 2)) (a (r ^ 2) + 2 * r ^ 2 * deriv a (r ^ 2)) r := by
    have h := (hasDerivAt_id r).mul ((hda r hr).comp r (h := fun t : ℝ ↦ t ^ 2) (hp r))
    convert h using 1 <;> first | rfl | (simp only [Function.comp_apply, id_eq]; ring)
  refine ⟨contDiffOn_id.mul (hc.comp (contDiffOn_id.pow 2) hs), ?_⟩
  intro r hr
  have hrJ : r ∈ J := hr
  have he : deriv (fun t ↦ t * a (t ^ 2)) =ᶠ[𝓝 r]
      (fun t ↦ a (t ^ 2) + 2 * t ^ 2 * deriv a (t ^ 2)) :=
    by filter_upwards [isOpen_Ioo.mem_nhds hrJ] with t ht using (hw t ht).deriv
  have hder : HasDerivAt (fun t ↦ a (t ^ 2) + 2 * t ^ 2 * deriv a (t ^ 2))
      (6 * r * deriv a (r ^ 2) + 4 * r ^ 3 * deriv (deriv a) (r ^ 2)) r := by
    have d1 := (hda r hr).comp r (h := fun t : ℝ ↦ t ^ 2) (hp r)
    have d2 := (hdda r hr).comp r (h := fun t : ℝ ↦ t ^ 2) (hp r)
    convert d1.add (((hp r).const_mul (2 : ℝ)).mul d2) using 1 <;>
      first | rfl | (simp only [Function.comp_apply]; ring)
  rw [he.deriv_eq, hder.deriv, (hw r hr).deriv]
  have hr0 : r ≠ 0 := ne_of_gt hr.1
  have hh := hode _ (hs r hr)
  dsimp only [Function.comp_def, id_eq]
  calc
    _ = r * (4 * r ^ 2 * deriv (deriv a) (r ^ 2) + 8 * deriv a (r ^ 2) +
        (1 - r ^ 2 * a (r ^ 2) ^ 2) * a (r ^ 2)) := by
      field_simp
      ring
    _ = 0 := by rw [hh, mul_zero]

/-- **Regular solutions near the origin** (blueprint V1, existence). For every `A` there are
`δ > 0` and functions `a α`, smooth on `(−δ, δ)` with `a α 0 = α`, such that for `|α| ≤ A` the
function `r ↦ r a α (r²)` solves the profile equation on `(0, √δ)`. Moreover `a α` solves
`4 s a'' + 8 a' + (1 − s a²) a = 0` on `(−δ, δ)`, `(a α)'(0) = −α/8`, `a α = α + O(|α| s)` and
`(a α)' = O(|α|)` uniformly in `α`, and `a α` and its derivative are Lipschitz in
`α ∈ [−A, A]`, uniformly on `(−δ, δ)`. -/
theorem exists_regular_local_solution (A : ℝ) :
    ∃ δ > 0, ∃ a : ℝ → ℝ → ℝ, ∃ L : ℝ, ∀ α ∈ Icc (-A) A,
      ContDiffOn ℝ ∞ (a α) (Ioo (-δ) δ) ∧ a α 0 = α ∧
      SolvesProfileODE (fun r ↦ r * a α (r ^ 2)) (Ioo 0 (Real.sqrt δ)) ∧
      (∀ s ∈ Ioo (-δ) δ,
        4 * s * deriv (deriv (a α)) s + 8 * deriv (a α) s + (1 - s * a α s ^ 2) * a α s = 0) ∧
      deriv (a α) 0 = -α / 8 ∧
      (∀ s ∈ Ioo (-δ) δ, |a α s - α| ≤ L * |α| * |s| ∧ |deriv (a α) s| ≤ L * |α|) ∧
      ∀ β ∈ Icc (-A) A, ∀ s ∈ Ioo (-δ) δ,
        |a α s - a β s| ≤ 2 * |α - β| ∧ |deriv (a α) s - deriv (a β) s| ≤ L * |α - β| := by
  by_cases hA : 0 ≤ A
  · let R := A + 1
    let δ := 1 / (R * (1 + 3 * R ^ 2))
    have hR : 0 < R := by dsimp [R]; linarith
    have hP : 0 < R * (1 + 3 * R ^ 2) := by positivity
    have hδ : 0 < δ := by dsimp [δ]; positivity
    have hδ1 : δ ≤ 1 := by
      dsimp [δ]
      rw [div_le_one₀ hP]
      nlinarith [sq_nonneg R, mul_nonneg hR.le (sq_nonneg R)]
    have hδR : (1 + 3 * δ * R ^ 2) * δ * R ≤ 1 := by
      have he : (1 + 3 * R ^ 2) * δ * R = 1 := by
        dsimp [δ]
        field_simp
      calc
        _ ≤ (1 + 3 * R ^ 2) * δ * R := by
          apply mul_le_mul_of_nonneg_right _ hR.le
          apply mul_le_mul_of_nonneg_right _ hδ.le
          nlinarith [mul_le_mul_of_nonneg_right hδ1 (sq_nonneg R)]
        _ = 1 := he
    obtain ⟨a, ha⟩ := exists_local_fixedPoints hA (rfl : R = A + 1) hδ hδR
    let L := (1 + 3 * δ * R ^ 2) / 4
    have hR0 : 0 ≤ R := hR.le
    have hzero : ContinuousOn (fun _ : ℝ ↦ (0 : ℝ)) (Icc (-δ) δ) := continuousOn_const
    have hzeroR : ∀ s ∈ Icc (-δ) δ, |(fun _ : ℝ ↦ (0 : ℝ)) s| ≤ R := by
      intro s hs
      simpa using hR0
    have hzeroS (s : ℝ) : rayAverage (clampedSource δ (fun _ ↦ 0)) s = 0 := by
      simp [rayAverage, clampedSource, profileNonlinearity]
    refine ⟨δ, hδ, a, L, fun α hα ↦ ?_⟩
    obtain ⟨hc, hbound, hfix, hamp, hlip⟩ := ha α hα
    have hsmooth := localSolution_smooth hδ.le hc hfix
    have hODE (s : ℝ) (hs : s ∈ Ioo (-δ) δ) :=
      localSolution_ode hδ hc hfix hsmooth hs
    obtain ⟨h0, hd0⟩ := localSolution_at_zero hδ hc hfix
    have hD (s : ℝ) (hs : s ∈ Ioo (-δ) δ) :
        deriv (a α) s = -(1 / 4) * rayAverage (clampedSource δ (a α)) s :=
      (localSolution_hasDerivAt hδ.le hc hfix hs).deriv
    have haZero (s : ℝ) (hs : s ∈ Icc (-δ) δ) : |a α s - 0| ≤ 2 * |α| := by
      simpa only [sub_zero] using hamp s hs
    refine ⟨hsmooth, h0, solvesProfileODE_of_regular hδ hsmooth hODE, hODE, hd0, ?_, ?_⟩
    · intro s hs
      have hs' := Ioo_subset_Icc_self hs
      have hval := localMap_sub_bound (α := α) hδ.le hc hzero hbound hzeroR haZero hs'
      rw [hfix s hs', localMap_zero] at hval
      have hder := abs_ray_sub_le hδ.le hc hzero hbound hzeroR haZero hs'
      rw [hzeroS, sub_zero] at hder
      constructor
      · convert hval using 1
        dsimp only [L]
        ring
      · rw [hD s hs, abs_mul, abs_of_nonpos (by norm_num : -(1 / 4 : ℝ) ≤ 0), neg_neg]
        dsimp only [L]
        linarith
    · intro β hβ s hs
      have hs' := Ioo_subset_Icc_self hs
      obtain ⟨hbc, hbR, hbfix, _, _⟩ := ha β hβ
      have hder := abs_ray_sub_le hδ.le hc hbc hbound hbR (hlip β hβ) hs'
      refine ⟨hlip β hβ s hs', ?_⟩
      rw [hD s hs, (localSolution_hasDerivAt hδ.le hbc hbfix hs).deriv,
        ← mul_sub, abs_mul, abs_of_nonpos (by norm_num : -(1 / 4 : ℝ) ≤ 0), neg_neg]
      dsimp only [L]
      linarith
  · refine ⟨1, zero_lt_one, fun _ _ ↦ 0, 0, fun α hα ↦ ?_⟩
    exfalso
    exact hA ((abs_nonneg α).trans (abs_le.mpr hα))

end GLSolvability
