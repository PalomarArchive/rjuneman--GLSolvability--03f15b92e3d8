/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GLSolvability.Proof.Profile.Positivity
public import GLSolvability.Preliminaries.Analysis.ODE.MaximumPrinciple

/-!
# Asymptotics of the profile at infinity

Node V9 of `BLUEPRINT.md` ((P4) of the note, (1.4) of the paper). For every profile `w`,
`w = 1 − 1/(2r²) − 9/(8r⁴) + O(r⁻⁶)`, `w' = r⁻³ + O(r⁻⁵)` and `w'' = −3r⁻⁴ + O(r⁻⁶)` as `r → ∞`.

`v = 1 − w` solves the massive equation `v'' + v'/r − c v = −1/r²` with
`c = 2 − 3v + v² + 1/r² → 2`. A barrier `B r⁻ⁿ` and the maximum principle (M7) turn a forcing
of size `r⁻ⁿ` into a solution of size `r⁻ⁿ` (`abs_le_div_pow_of_massive`). Applied to `v`
(`n = 2`), to `v − 1/(2r²)` (`n = 4`) and to `v − 1/(2r²) − 9/(8r⁴)` (`n = 6`), this gives the
expansion of `w`. For `w'`, `q = r v'` has `q' = r(c v − 1/r²) = 2r⁻³ + O(r⁻⁵)`, and
`q + r⁻² ± K r⁻⁴/4` are monotone; since `v` is bounded and positive, `q + r⁻² = O(r⁻⁴)`. The
bound for `w''` follows from the equation.

## Main results

* `GLSolvability.abs_le_div_pow_of_massive`
* `GLSolvability.IsVortexProfile.exists_infinity_bounds`
-/

@[expose] public section

open Set Filter Topology

namespace GLSolvability

/-- Derivative of `a / y ^ n` at `x ≠ 0`. -/
private theorem hasDerivAt_div_pow (a : ℝ) (n : ℕ) {x : ℝ} (hx : x ≠ 0) :
    HasDerivAt (fun y => a / y ^ n) (-(n * a) / x ^ (n + 1)) x := by
  have h := (hasDerivAt_const x a).fun_div (hasDerivAt_pow n x) (pow_ne_zero n hx)
  refine h.congr_deriv ?_
  rcases n with _ | n
  · simp
  · simp only [Nat.add_sub_cancel]
    field_simp
    push_cast
    ring

/-- First and second derivatives of `f - a / y ^ n` on `(R, ∞)`, `R ≥ 0`. -/
private theorem sub_div_pow_facts {f : ℝ → ℝ} {R : ℝ} (hR : 0 ≤ R) (a : ℝ) (n : ℕ)
    (hf₁ : ∀ y > R, DifferentiableAt ℝ f y) (hf₂ : ∀ y > R, DifferentiableAt ℝ (deriv f) y)
    {r : ℝ} (hr : R < r) :
    DifferentiableAt ℝ (fun y => f y - a / y ^ n) r ∧
    DifferentiableAt ℝ (deriv fun y => f y - a / y ^ n) r ∧
    deriv (fun y => f y - a / y ^ n) r = deriv f r + n * a / r ^ (n + 1) ∧
    deriv (deriv fun y => f y - a / y ^ n) r =
      deriv (deriv f) r - n * (n + 1) * a / r ^ (n + 2) := by
  have h1 : ∀ y > R, HasDerivAt (fun y => f y - a / y ^ n)
      (deriv f y + n * a / y ^ (n + 1)) y := by
    intro y hy
    have := (hf₁ y hy).hasDerivAt.fun_sub (hasDerivAt_div_pow a n (hR.trans_lt hy).ne')
    refine this.congr_deriv ?_
    ring
  have hev : deriv (fun y => f y - a / y ^ n) =ᶠ[𝓝 r]
      fun y => deriv f y + n * a / y ^ (n + 1) := by
    filter_upwards [Ioi_mem_nhds hr] with y hy using (h1 y hy).deriv
  have h2 : HasDerivAt (deriv fun y => f y - a / y ^ n)
      (deriv (deriv f) r - n * (n + 1) * a / r ^ (n + 2)) r := by
    have := (hf₂ r hr).hasDerivAt.fun_add
      (hasDerivAt_div_pow (n * a) (n + 1) (hR.trans_lt hr).ne')
    refine (this.congr_of_eventuallyEq hev).congr_deriv ?_
    push_cast
    ring
  have h2' : HasDerivAt (deriv fun y => f y - a / y ^ n)
      (deriv (deriv f) r - n * (n + 1) * a / r ^ (n + 2)) r := h2
  refine ⟨(h1 r hr).differentiableAt, h2.differentiableAt, (h1 r hr).deriv, h2'.deriv⟩

/-- The radial operator applied to `f - a / y ^ n`. -/
private theorem radial_sub_div_pow {f c : ℝ → ℝ} {R : ℝ} (hR : 0 ≤ R) (a : ℝ) (n : ℕ)
    (hf₁ : ∀ y > R, DifferentiableAt ℝ f y) (hf₂ : ∀ y > R, DifferentiableAt ℝ (deriv f) y)
    {r : ℝ} (hr : R < r) :
    deriv (deriv fun y => f y - a / y ^ n) r + deriv (fun y => f y - a / y ^ n) r / r -
        c r * (f r - a / r ^ n) =
      (deriv (deriv f) r + deriv f r / r - c r * f r) -
        (n ^ 2 * a / r ^ (n + 2) - c r * a / r ^ n) := by
  obtain ⟨-, -, h3, h4⟩ := sub_div_pow_facts hR a n hf₁ hf₂ hr
  have hr0 : r ≠ 0 := (hR.trans_lt hr).ne'
  rw [h3, h4]
  field_simp
  ring

/-- One-sided version of the barrier lemma. -/
private theorem le_div_pow_of_massive {u c : ℝ → ℝ} {R K : ℝ} {n : ℕ} (hR : 0 < R)
    (hRn : 2 * (n : ℝ) ^ 2 ≤ R ^ 2) (hc : ContinuousOn c (Ici R)) (hc₁ : ∀ r ≥ R, 1 ≤ c r)
    (hu : ContinuousOn u (Ici R)) (hu₁ : ∀ r > R, DifferentiableAt ℝ u r)
    (hu₂ : ∀ r > R, DifferentiableAt ℝ (deriv u) r) (hlim : Tendsto u atTop (𝓝 0))
    (hL : ∀ r > R, |deriv (deriv u) r + deriv u r / r - c r * u r| ≤ K / r ^ n) :
    ∀ r ≥ R, u r ≤ max (2 * K) (R ^ n * |u R|) / r ^ n := by
  set B := max (2 * K) (R ^ n * |u R|) with hB
  have hB0 : 0 ≤ B := le_max_of_le_right (by positivity)
  have hB2K : 2 * K ≤ B := le_max_left _ _
  have hBR : R ^ n * |u R| ≤ B := le_max_right _ _
  set f : ℝ → ℝ := fun y => u y - B / y ^ n with hf
  have hfacts := fun y (hy : R < y) => sub_div_pow_facts hR.le B n hu₁ hu₂ hy
  have hLf : ∀ y > R,
      0 ≤ deriv (deriv f) y + (fun z => 1 / z) y * deriv f y + (fun z => -c z) y * f y := by
    intro y hy
    have hy0 : 0 < y := hR.trans hy
    have heq := radial_sub_div_pow (c := c) hR.le B n hu₁ hu₂ hy
    have hcy := hc₁ y hy.le
    have hn : (n : ℝ) ^ 2 / y ^ 2 ≤ 1 / 2 := by
      rw [div_le_iff₀ (by positivity)]
      have : R ^ 2 ≤ y ^ 2 := pow_le_pow_left₀ hR.le hy.le 2
      linarith
    have hLu := (abs_le.mp (hL y hy)).1
    have hyn : 0 < y ^ n := pow_pos hy0 n
    have hkey : K / y ^ n ≤ B / y ^ n * (c y - n ^ 2 / y ^ 2) := by
      calc K / y ^ n ≤ B / 2 / y ^ n := by gcongr; linarith
        _ = B / y ^ n * (1 / 2) := by ring
        _ ≤ B / y ^ n * (c y - n ^ 2 / y ^ 2) := by
          gcongr
          linarith
    have hid : n ^ 2 * B / y ^ (n + 2) - c y * B / y ^ n =
        -(B / y ^ n * (c y - n ^ 2 / y ^ 2)) := by
      field_simp
      ring
    have hform : deriv (deriv f) y + (fun z => 1 / z) y * deriv f y + (fun z => -c z) y * f y =
        deriv (deriv fun y => u y - B / y ^ n) y + deriv (fun y => u y - B / y ^ n) y / y -
          c y * (u y - B / y ^ n) := by
      simp only [f]
      ring
    rw [hform, heq, hid]
    linarith
  intro r hr
  have hr0 : 0 < r := hR.trans_le hr
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 hlim ε hε
  set R' := max N (r + 1) with hR'
  have hrR' : r < R' := lt_of_lt_of_le (lt_add_one r) (le_max_right _ _)
  have huR' : u R' < ε := by
    have := hN R' (le_max_left _ _)
    rw [Real.dist_eq, sub_zero] at this
    exact (le_abs_self _).trans_lt this
  have hsub : Icc R R' ⊆ Ici R := Icc_subset_Ici_self
  have hM := le_max_of_secondOrder_nonneg (u := f) (β := fun z => 1 / z) (γ := fun z => -c z)
    (a := R) (b := R')
    (continuousOn_const.div continuousOn_id fun y hy => (hR.trans_le hy.1).ne')
    (hc.mono hsub).neg (fun y hy => by have := hc₁ y hy.1; linarith)
    ((hu.mono hsub).sub (continuousOn_const.div (continuousOn_pow n)
      fun y hy => pow_ne_zero n (hR.trans_le hy.1).ne'))
    (fun y hy => (hfacts y hy.1).1) (fun y hy => (hfacts y hy.1).2.1)
    (fun y hy => hLf y hy.1) r ⟨hr, hrR'.le⟩
  have hfR : f R ≤ 0 := by
    simp only [f]
    have hRn' : 0 < R ^ n := pow_pos hR n
    have : u R ≤ B / R ^ n := by
      rw [le_div_iff₀ hRn']
      calc u R * R ^ n ≤ |u R| * R ^ n := by gcongr; exact le_abs_self _
        _ ≤ B := by linarith
    linarith
  have hfR' : f R' ≤ ε := by
    simp only [f]
    have : 0 ≤ B / R' ^ n := div_nonneg hB0 (pow_nonneg (hR.le.trans (hr.trans hrR'.le)) n)
    linarith
  have : f r ≤ ε := hM.trans (max_le hε.le (max_le (hfR.trans hε.le) hfR'))
  simp only [f] at this
  linarith

/-- **Decay transfer for a massive radial equation.** Let `R > 0` with `2n² ≤ R²`, `c ≥ 1`
continuous on `[R, ∞)`, and `u` continuous on `[R, ∞)`, twice differentiable on `(R, ∞)`, with
`u → 0` at `∞` and `|u'' + u'/r − c u| ≤ K r⁻ⁿ` on `(R, ∞)`. Then
`|u(r)| ≤ max (2K) (Rⁿ |u(R)|) r⁻ⁿ` on `[R, ∞)`. -/
theorem abs_le_div_pow_of_massive {u c : ℝ → ℝ} {R K : ℝ} {n : ℕ} (hR : 0 < R)
    (hRn : 2 * (n : ℝ) ^ 2 ≤ R ^ 2) (hc : ContinuousOn c (Ici R)) (hc₁ : ∀ r ≥ R, 1 ≤ c r)
    (hu : ContinuousOn u (Ici R)) (hu₁ : ∀ r > R, DifferentiableAt ℝ u r)
    (hu₂ : ∀ r > R, DifferentiableAt ℝ (deriv u) r) (hlim : Tendsto u atTop (𝓝 0))
    (hL : ∀ r > R, |deriv (deriv u) r + deriv u r / r - c r * u r| ≤ K / r ^ n) :
    ∀ r ≥ R, |u r| ≤ max (2 * K) (R ^ n * |u R|) / r ^ n := by
  intro r hr
  have h₁ := le_div_pow_of_massive hR hRn hc hc₁ hu hu₁ hu₂ hlim hL r hr
  have hdn : deriv (fun y => -u y) = fun y => -deriv u y := by
    funext y; exact deriv.fun_neg
  have h₂ := le_div_pow_of_massive (u := fun y => -u y) hR hRn hc hc₁ hu.neg
    (fun y hy => (hu₁ y hy).neg) (fun y hy => by rw [hdn]; exact (hu₂ y hy).neg)
    (by simpa using hlim.neg)
    (fun y hy => by
      rw [hdn]
      simp only
      rw [deriv.fun_neg]
      have := hL y hy
      rw [← abs_neg]
      convert this using 2
      ring) r hr
  simp only [abs_neg] at h₂
  exact abs_le.mpr ⟨by linarith, h₁⟩

private theorem abs_mul_pow_le {x A r : ℝ} {k : ℕ} (hr : 0 < r) (h : |x| ≤ A / r ^ k) :
    |x * r ^ k| ≤ A := by
  rw [abs_mul, abs_of_pos (pow_pos hr k)]
  rwa [le_div_iff₀ (pow_pos hr k)] at h

private theorem abs_div_pow_le {P K r : ℝ} {k : ℕ} (hr : 0 < r) (h : |P| ≤ K) :
    |P / r ^ k| ≤ K / r ^ k := by
  rw [abs_div, abs_of_pos (pow_pos hr k)]
  exact div_le_div_of_nonneg_right h (pow_pos hr k).le

/-- Step 5: the monotonicity argument for `q = r v'`. -/
private theorem mul_deriv_add_bounds {v c : ℝ → ℝ} {R K : ℝ} (hR : 0 < R) (hK : 0 ≤ K)
    (hv₁ : ∀ r > 0, DifferentiableAt ℝ v r) (hv₂ : ∀ r > 0, DifferentiableAt ℝ (deriv v) r)
    (hE : ∀ r > 0, deriv (deriv v) r + deriv v r / r - c r * v r = -1 / r ^ 2)
    (hvpos : ∀ r > 0, 0 < v r) (hvlt : ∀ r ≥ R, v r < 1 / 3)
    (hX : ∀ r ≥ R, |c r * v r - 1 / r ^ 2 - 2 / r ^ 4| ≤ K / r ^ 6) :
    ∀ r ≥ R, -(K / 4 / r ^ 4) ≤ r * deriv v r + 1 / r ^ 2 ∧
      r * deriv v r + 1 / r ^ 2 ≤ K / 4 / r ^ 4 := by
  -- `q = r v'` and its derivative
  have hq : ∀ t > 0, HasDerivAt (fun y => y * deriv v y)
      (t * (c t * v t - 1 / t ^ 2 - 2 / t ^ 4) + 2 / t ^ 3) t := by
    intro t ht
    have := (hasDerivAt_id' t).fun_mul (hv₂ t ht).hasDerivAt
    refine this.congr_deriv ?_
    have hdd : deriv (deriv v) t = -1 / t ^ 2 - deriv v t / t + c t * v t := by
      linarith [hE t ht]
    rw [hdd]
    field_simp
    ring
  have hgp : ∀ t > 0, HasDerivAt (fun y => y * deriv v y + 1 / y ^ 2 + K / 4 / y ^ 4)
      (t * (c t * v t - 1 / t ^ 2 - 2 / t ^ 4) - K / t ^ 5) t := by
    intro t ht
    have := ((hq t ht).fun_add (hasDerivAt_div_pow 1 2 ht.ne')).fun_add
      (hasDerivAt_div_pow (K / 4) 4 ht.ne')
    refine this.congr_deriv ?_
    field_simp
    ring
  have hgm : ∀ t > 0, HasDerivAt (fun y => y * deriv v y + 1 / y ^ 2 - K / 4 / y ^ 4)
      (t * (c t * v t - 1 / t ^ 2 - 2 / t ^ 4) + K / t ^ 5) t := by
    intro t ht
    have := ((hq t ht).fun_add (hasDerivAt_div_pow 1 2 ht.ne')).fun_sub
      (hasDerivAt_div_pow (K / 4) 4 ht.ne')
    refine this.congr_deriv ?_
    field_simp
    ring
  have htX : ∀ t ≥ R, |t * (c t * v t - 1 / t ^ 2 - 2 / t ^ 4)| ≤ K / t ^ 5 := by
    intro t ht
    have ht0 : 0 < t := by linarith
    rw [abs_mul, abs_of_pos ht0]
    calc t * |c t * v t - 1 / t ^ 2 - 2 / t ^ 4| ≤ t * (K / t ^ 6) := by
          gcongr; exact hX t ht
      _ = K / t ^ 5 := by field_simp
  have hanti : AntitoneOn (fun y => y * deriv v y + 1 / y ^ 2 + K / 4 / y ^ 4) (Ici R) := by
    apply antitoneOn_of_deriv_nonpos (convex_Ici R)
    · exact fun t ht => (hgp t (by simp at ht; linarith)).continuousAt.continuousWithinAt
    · rw [interior_Ici]
      exact fun t ht => (hgp t (by simp at ht; linarith)).differentiableAt.differentiableWithinAt
    · rw [interior_Ici]
      intro t ht
      simp only [mem_Ioi] at ht
      rw [(hgp t (by linarith)).deriv]
      linarith [(abs_le.mp (htX t ht.le)).2]
  have hmono : MonotoneOn (fun y => y * deriv v y + 1 / y ^ 2 - K / 4 / y ^ 4) (Ici R) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici R)
    · exact fun t ht => (hgm t (by simp at ht; linarith)).continuousAt.continuousWithinAt
    · rw [interior_Ici]
      exact fun t ht => (hgm t (by simp at ht; linarith)).differentiableAt.differentiableWithinAt
    · rw [interior_Ici]
      intro t ht
      simp only [mem_Ioi] at ht
      rw [(hgm t (by linarith)).deriv]
      linarith [(abs_le.mp (htX t ht.le)).1]
  -- the two contradictions
  have hlow : ∀ r ≥ R, 0 ≤ r * deriv v r + 1 / r ^ 2 + K / 4 / r ^ 4 := by
    intro r hr
    by_contra hneg
    rw [not_le] at hneg
    set ε := -(r * deriv v r + 1 / r ^ 2 + K / 4 / r ^ 4) with hε_def
    have hε : 0 < ε := by linarith
    have hr0 : 0 < r := by linarith
    have hqt : ∀ t ≥ r, t * deriv v t ≤ -ε := by
      intro t ht
      have h := hanti (mem_Ici.2 hr) (mem_Ici.2 (hr.trans ht)) ht
      have ht0 : 0 < t := by linarith
      have : 0 ≤ 1 / t ^ 2 := by positivity
      have : 0 ≤ K / 4 / t ^ 4 := by positivity
      simp only at h
      linarith
    have hh : AntitoneOn (fun t => v t + ε * Real.log t) (Ici r) := by
      have hd : ∀ t ≥ r, HasDerivAt (fun t => v t + ε * Real.log t)
          (deriv v t + ε * t⁻¹) t := fun t ht =>
        (hv₁ t (by linarith)).hasDerivAt.fun_add
          ((Real.hasDerivAt_log (by linarith)).const_mul ε)
      apply antitoneOn_of_deriv_nonpos (convex_Ici r)
      · exact fun t ht => (hd t ht).continuousAt.continuousWithinAt
      · rw [interior_Ici]
        exact fun t ht => (hd t (le_of_lt ht)).differentiableAt.differentiableWithinAt
      · rw [interior_Ici]
        intro t ht
        simp only [mem_Ioi] at ht
        have ht0 : 0 < t := by linarith
        rw [(hd t ht.le).deriv]
        have h := hqt t ht.le
        have : deriv v t + ε * t⁻¹ = (t * deriv v t + ε) / t := by field_simp
        rw [this]
        exact div_nonpos_of_nonpos_of_nonneg (by linarith) ht0.le
    obtain ⟨t, ht1, ht2⟩ := ((Real.tendsto_log_atTop.eventually_gt_atTop
      ((v r + ε * Real.log r) / ε)).and (eventually_ge_atTop r)).exists
    have h1 := hh (mem_Ici.2 le_rfl) (mem_Ici.2 ht2) ht2
    have h2 := (div_lt_iff₀ hε).1 ht1
    have h3 := hvpos t (by linarith)
    simp only at h1
    linarith
  have hupp : ∀ r ≥ R, r * deriv v r + 1 / r ^ 2 - K / 4 / r ^ 4 ≤ 0 := by
    intro r hr
    by_contra hpos
    rw [not_le] at hpos
    set ε := r * deriv v r + 1 / r ^ 2 - K / 4 / r ^ 4 with hε_def
    have hr0 : 0 < r := by linarith
    set T := max r (max 1 (2 / ε)) with hT
    have hTr : r ≤ T := le_max_left _ _
    have hT1 : 1 ≤ T := (le_max_left _ _).trans (le_max_right _ _)
    have hTe : 2 / ε ≤ T := (le_max_right _ _).trans (le_max_right _ _)
    have hqt : ∀ t ≥ T, ε / 2 ≤ t * deriv v t := by
      intro t ht
      have h := hmono (mem_Ici.2 hr) (mem_Ici.2 (hr.trans (hTr.trans ht))) (hTr.trans ht)
      have ht0 : 0 < t := by linarith
      have : 0 ≤ K / 4 / t ^ 4 := by positivity
      have hinv : 1 / t ^ 2 ≤ ε / 2 := by
        rw [div_le_iff₀ (by positivity)]
        have : 2 / ε ≤ t := hTe.trans ht
        rw [div_le_iff₀ hpos] at this
        nlinarith
      simp only at h
      linarith
    have hh : MonotoneOn (fun t => v t - ε / 2 * Real.log t) (Ici T) := by
      have hd : ∀ t ≥ T, HasDerivAt (fun t => v t - ε / 2 * Real.log t)
          (deriv v t - ε / 2 * t⁻¹) t := fun t ht =>
        (hv₁ t (by linarith)).hasDerivAt.fun_sub
          ((Real.hasDerivAt_log (by linarith)).const_mul (ε / 2))
      apply monotoneOn_of_deriv_nonneg (convex_Ici T)
      · exact fun t ht => (hd t ht).continuousAt.continuousWithinAt
      · rw [interior_Ici]
        exact fun t ht => (hd t (le_of_lt ht)).differentiableAt.differentiableWithinAt
      · rw [interior_Ici]
        intro t ht
        simp only [mem_Ioi] at ht
        have ht0 : 0 < t := by linarith
        rw [(hd t ht.le).deriv]
        have h := hqt t ht.le
        have : deriv v t - ε / 2 * t⁻¹ = (t * deriv v t - ε / 2) / t := by field_simp
        rw [this]
        exact div_nonneg (by linarith) ht0.le
    have hε2 : 0 < ε / 2 := by linarith
    obtain ⟨t, ht1, ht2⟩ := ((Real.tendsto_log_atTop.eventually_gt_atTop
      ((1 - v T + ε / 2 * Real.log T) / (ε / 2))).and (eventually_ge_atTop T)).exists
    have h1 := hh (mem_Ici.2 le_rfl) (mem_Ici.2 ht2) ht2
    have h2 := (div_lt_iff₀ hε2).1 ht1
    have h3 := hvlt t (by linarith)
    simp only at h1
    linarith
  exact fun r hr => ⟨by linarith [hlow r hr], by linarith [hupp r hr]⟩

/-- **Asymptotics of a profile at infinity** (blueprint V9, (P4) of the note, (1.4) of the
paper): `w = 1 − 1/(2r²) + O(r⁻⁴)`, more precisely `w = 1 − 1/(2r²) − 9/(8r⁴) + O(r⁻⁶)`,
`w' = r⁻³ + O(r⁻⁵)` and `w'' = −3r⁻⁴ + O(r⁻⁶)` as `r → ∞`. -/
theorem IsVortexProfile.exists_infinity_bounds {w : ℝ → ℝ} (hw : IsVortexProfile w) :
    ∃ R C : ℝ, 0 < R ∧ ∀ r, R ≤ r →
      |w r - (1 - 1 / (2 * r ^ 2))| ≤ C / r ^ 4 ∧
      |w r - (1 - 1 / (2 * r ^ 2) - 9 / (8 * r ^ 4))| ≤ C / r ^ 6 ∧
      |deriv w r - 1 / r ^ 3| ≤ C / r ^ 5 ∧
      |deriv (deriv w) r + 3 / r ^ 4| ≤ C / r ^ 6 := by
  /- `v = 1 - w` and the massive equation (E). -/
  obtain ⟨v, hv⟩ : ∃ v : ℝ → ℝ, v = fun r => 1 - w r := ⟨_, rfl⟩
  have hvr : ∀ r, v r = 1 - w r := fun r => by rw [hv]
  have hdv : ∀ r, deriv v r = -deriv w r := fun r => by rw [hv]; exact deriv_const_sub 1
  have hdv' : deriv v = fun r => -deriv w r := funext hdv
  have hddv : ∀ r, deriv (deriv v) r = -deriv (deriv w) r := fun r => by
    rw [hdv']; exact deriv.fun_neg
  have hv₁ : ∀ r > 0, DifferentiableAt ℝ v r := fun r hr => by
    rw [hv]; exact (hw.differentiableAt hr).const_sub 1
  have hv₂ : ∀ r > 0, DifferentiableAt ℝ (deriv v) r := fun r hr => by
    rw [hdv']; exact (hw.differentiableAt_deriv hr).neg
  obtain ⟨c, hc⟩ : ∃ c : ℝ → ℝ, c = fun r => 2 - 3 * v r + v r ^ 2 + 1 / r ^ 2 := ⟨_, rfl⟩
  have hcr : ∀ r, c r = 2 - 3 * v r + v r ^ 2 + 1 / r ^ 2 := fun r => by rw [hc]
  have hE : ∀ r > 0, deriv (deriv v) r + deriv v r / r - c r * v r = -1 / r ^ 2 := by
    intro r hr
    rw [hddv, hdv, hw.deriv_deriv_eq hr, hcr, hvr]
    field_simp
    ring
  have hvpos : ∀ r > 0, 0 < v r := fun r hr => by rw [hvr]; exact sub_pos.2 (hw.lt_one hr)
  have hvlim : Tendsto v atTop (𝓝 0) := by
    rw [hv]; simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hw.tendsto_atTop
  obtain ⟨N, hN⟩ := eventually_atTop.1
    (hvlim.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 3)))
  have hcont : ∀ R > 0, ContinuousOn v (Ici R) := fun R hR r hr =>
    (hv₁ r (hR.trans_le hr)).continuousAt.continuousWithinAt
  have hccont : ∀ R > 0, ContinuousOn c (Ici R) := by
    intro R hR r hr
    have hr0 : r ≠ 0 := (hR.trans_le hr).ne'
    have hvc := (hv₁ r (hR.trans_le hr)).continuousAt
    rw [hc]
    exact (((continuousAt_const.sub (continuousAt_const.mul hvc)).add (hvc.pow 2)).add
      (continuousAt_const.div (continuousAt_id.pow 2) (pow_ne_zero 2 hr0))).continuousWithinAt
  have hc₁ : ∀ r ≥ N, 0 < r → 1 ≤ c r := by
    intro r hr hr0
    have h1 := hN r hr
    have h2 : 0 ≤ v r ^ 2 := sq_nonneg _
    have h3 : 0 ≤ 1 / r ^ 2 := by positivity
    rw [hcr]; linarith
  /- Stage 2: `v = O(r⁻²)`. -/
  set R₁ : ℝ := max N 3 with hR₁
  have hR₁3 : 3 ≤ R₁ := le_max_right _ _
  have hR₁N : N ≤ R₁ := le_max_left _ _
  have hR₁0 : 0 < R₁ := by linarith
  have hA := abs_le_div_pow_of_massive (u := v) (c := c) (K := 1) (n := 2) hR₁0
    (by push_cast; nlinarith) (hccont R₁ hR₁0)
    (fun r hr => hc₁ r (hR₁N.trans hr) (by linarith)) (hcont R₁ hR₁0)
    (fun r hr => hv₁ r (by linarith)) (fun r hr => hv₂ r (by linarith)) hvlim
    (fun r hr => by
      rw [hE r (by linarith), abs_div, abs_neg, abs_one, abs_of_pos (pow_pos (by linarith) 2)])
  set A := max (2 * 1) (R₁ ^ 2 * |v R₁|) with hA_def
  have hA0 : 0 ≤ A := le_max_of_le_right (by positivity)
  /- Stage 3: `e = v - 1/(2r²) = O(r⁻⁴)`. -/
  obtain ⟨e, he⟩ : ∃ e : ℝ → ℝ, e = fun y => v y - 1 / 2 / y ^ 2 := ⟨_, rfl⟩
  have her : ∀ r, e r = v r - 1 / 2 / r ^ 2 := fun r => by rw [he]
  have he₁ : ∀ r > 0, DifferentiableAt ℝ e r := fun r hr => by
    rw [he]; exact (sub_div_pow_facts le_rfl (1 / 2) 2 hv₁ hv₂ hr).1
  have he₂ : ∀ r > 0, DifferentiableAt ℝ (deriv e) r := fun r hr => by
    rw [he]; exact (sub_div_pow_facts le_rfl (1 / 2) 2 hv₁ hv₂ hr).2.1
  have hLe : ∀ r > 0, deriv (deriv e) r + deriv e r / r - c r * e r =
      -1 / r ^ 2 - ((2 : ℕ) ^ 2 * (1 / 2) / r ^ (2 + 2) - c r * (1 / 2) / r ^ 2) := by
    intro r hr
    rw [← hE r hr, he]
    exact radial_sub_div_pow (c := c) le_rfl (1 / 2) 2 hv₁ hv₂ hr
  have helim : Tendsto e atTop (𝓝 0) := by
    rw [he]
    simpa using hvlim.sub (tendsto_const_nhds.div_atTop (tendsto_pow_atTop two_ne_zero))
  set K₂ : ℝ := (3 * A + A ^ 2 + 1) / 2 + 2 with hK₂
  set R₂ : ℝ := max R₁ 6 with hR₂
  have hR₂6 : 6 ≤ R₂ := le_max_right _ _
  have hR₂1 : R₁ ≤ R₂ := le_max_left _ _
  have hR₂0 : 0 < R₂ := by linarith
  -- scaled variables
  have hx : ∀ r ≥ R₁, |v r * r ^ 2| ≤ A := fun r hr =>
    abs_mul_pow_le (by linarith) (hA r hr)
  have hs : ∀ r ≥ (1 : ℝ), 0 < 1 / r ^ 2 ∧ 1 / r ^ 2 ≤ 1 := by
    intro r hr
    have hr0 : 0 < r := by linarith
    refine ⟨by positivity, ?_⟩
    rw [div_le_one (by positivity)]
    nlinarith
  have hB₂ := abs_le_div_pow_of_massive (u := e) (c := c) (K := K₂) (n := 4) hR₂0
    (by push_cast; nlinarith) (hccont R₂ hR₂0)
    (fun r hr => hc₁ r (hR₁N.trans (hR₂1.trans hr)) (by linarith))
    (fun r hr => (he₁ r (by linarith [mem_Ici.1 hr])).continuousAt.continuousWithinAt)
    (fun r hr => he₁ r (by linarith)) (fun r hr => he₂ r (by linarith)) helim
    (fun r hr => by
      have hr0 : 0 < r := by linarith
      set x := v r * r ^ 2 with hxdef
      set s := 1 / r ^ 2 with hsdef
      have hxA := abs_le.mp (hx r (by linarith))
      obtain ⟨hs0, hs1⟩ := hs r (by linarith)
      have hid : deriv (deriv e) r + deriv e r / r - c r * e r =
          ((-3 * x + x ^ 2 * s + 1) / 2 - 2) / r ^ 4 := by
        rw [hLe r hr0, hcr, hxdef, hsdef]
        field_simp
        ring
      rw [hid]
      have h1 : x ^ 2 ≤ A ^ 2 := sq_le_sq' hxA.1 hxA.2
      have h2 : x ^ 2 * s ≤ x ^ 2 := mul_le_of_le_one_right (sq_nonneg x) hs1
      have h3 : 0 ≤ x ^ 2 * s := mul_nonneg (sq_nonneg x) hs0.le
      have h5 : 0 ≤ A ^ 2 := sq_nonneg A
      refine abs_div_pow_le hr0 (abs_le.mpr ⟨?_, ?_⟩) <;> linarith)
  set B₂ := max (2 * K₂) (R₂ ^ 4 * |e R₂|) with hB₂_def
  have hB₂0 : 0 ≤ B₂ := le_max_of_le_right (by positivity)
  have hy : ∀ r ≥ R₂, |e r * r ^ 4| ≤ B₂ := fun r hr =>
    abs_mul_pow_le (by linarith) (hB₂ r hr)
  /- Stage 4: `e₂ = v - 1/(2r²) - 9/(8r⁴) = O(r⁻⁶)`. -/
  obtain ⟨e₂, he₂d⟩ : ∃ e₂ : ℝ → ℝ, e₂ = fun y => e y - 9 / 8 / y ^ 4 := ⟨_, rfl⟩
  have he₂r : ∀ r, e₂ r = e r - 9 / 8 / r ^ 4 := fun r => by rw [he₂d]
  have hf₁ : ∀ r > 0, DifferentiableAt ℝ e₂ r := fun r hr => by
    rw [he₂d]; exact (sub_div_pow_facts le_rfl (9 / 8) 4 he₁ he₂ hr).1
  have hf₂ : ∀ r > 0, DifferentiableAt ℝ (deriv e₂) r := fun r hr => by
    rw [he₂d]; exact (sub_div_pow_facts le_rfl (9 / 8) 4 he₁ he₂ hr).2.1
  have hLe₂ : ∀ r > 0, deriv (deriv e₂) r + deriv e₂ r / r - c r * e₂ r =
      (-1 / r ^ 2 - ((2 : ℕ) ^ 2 * (1 / 2) / r ^ (2 + 2) - c r * (1 / 2) / r ^ 2)) -
        ((4 : ℕ) ^ 2 * (9 / 8) / r ^ (4 + 2) - c r * (9 / 8) / r ^ 4) := by
    intro r hr
    rw [← hLe r hr, he₂d]
    exact radial_sub_div_pow (c := c) le_rfl (9 / 8) 4 he₁ he₂ hr
  have he₂lim : Tendsto e₂ atTop (𝓝 0) := by
    rw [he₂d]
    simpa using helim.sub (tendsto_const_nhds.div_atTop (tendsto_pow_atTop four_ne_zero))
  set K₃ : ℝ := 3 * B₂ / 2 + A ^ 2 / 2 + 9 / 16 + 27 * B₂ / 8 + 9 * A ^ 2 / 8 + 18 with hK₃
  set R₃ : ℝ := max R₂ 9 with hR₃
  have hR₃9 : 9 ≤ R₃ := le_max_right _ _
  have hR₃2 : R₂ ≤ R₃ := le_max_left _ _
  have hR₃0 : 0 < R₃ := by linarith
  have hB₃ := abs_le_div_pow_of_massive (u := e₂) (c := c) (K := K₃) (n := 6) hR₃0
    (by push_cast; nlinarith) (hccont R₃ hR₃0)
    (fun r hr => hc₁ r (hR₁N.trans (hR₂1.trans (hR₃2.trans hr))) (by linarith))
    (fun r hr => (hf₁ r (by linarith [mem_Ici.1 hr])).continuousAt.continuousWithinAt)
    (fun r hr => hf₁ r (by linarith)) (fun r hr => hf₂ r (by linarith)) he₂lim
    (fun r hr => by
      have hr0 : 0 < r := by linarith
      set x := v r * r ^ 2 with hxdef
      set y := e r * r ^ 4 with hydef
      set s := 1 / r ^ 2 with hsdef
      have hxA := abs_le.mp (hx r (by linarith))
      have hyB : |y| ≤ B₂ := hy r (by linarith)
      have hyB' := abs_le.mp hyB
      obtain ⟨hs0, hs1⟩ := hs r (by linarith)
      have hid : deriv (deriv e₂) r + deriv e₂ r / r - c r * e₂ r =
          ((-3 * y + x ^ 2) / 2 + 9 * (-1 / 2 - 3 * y * s + x ^ 2 * s) / 8 - 18) / r ^ 6 := by
        rw [hLe₂ r hr0, hcr, hxdef, hydef, hsdef, her]
        field_simp
        ring
      rw [hid]
      have hys : |y * s| ≤ B₂ := by
        rw [abs_mul, abs_of_pos hs0]
        exact (mul_le_of_le_one_right (abs_nonneg y) hs1).trans hyB
      have hys' := abs_le.mp hys
      have h1 : x ^ 2 ≤ A ^ 2 := sq_le_sq' hxA.1 hxA.2
      have h2 : x ^ 2 * s ≤ x ^ 2 := mul_le_of_le_one_right (sq_nonneg x) hs1
      have h3 : 0 ≤ x ^ 2 * s := mul_nonneg (sq_nonneg x) hs0.le
      have h4 : 0 ≤ x ^ 2 := sq_nonneg x
      have h5 : 0 ≤ A ^ 2 := sq_nonneg A
      refine abs_div_pow_le hr0 (abs_le.mpr ⟨?_, ?_⟩) <;> linarith)
  set B₃ := max (2 * K₃) (R₃ ^ 6 * |e₂ R₃|) with hB₃_def
  have hB₃0 : 0 ≤ B₃ := le_max_of_le_right (by positivity)
  have hz : ∀ r ≥ R₃, |e₂ r * r ^ 6| ≤ B₃ := fun r hr =>
    abs_mul_pow_le (by linarith) (hB₃ r hr)
  /- Stage 5: `X = c v - 1/r² - 2/r⁴ = O(r⁻⁶)` and `w' = r⁻³ + O(r⁻⁵)`. -/
  set K₄ : ℝ := 2 * B₃ + 3 * B₂ * (A + 1 / 2) + A ^ 3 + B₂ with hK₄
  have hK₄0 : 0 ≤ K₄ := by positivity
  have hX : ∀ r ≥ R₃, |c r * v r - 1 / r ^ 2 - 2 / r ^ 4| ≤ K₄ / r ^ 6 := by
    intro r hr
    have hr0 : 0 < r := by linarith
    set x := v r * r ^ 2 with hxdef
    set y := e r * r ^ 4 with hydef
    set z := e₂ r * r ^ 6 with hzdef
    have hxA : |x| ≤ A := hx r (by linarith)
    have hyB : |y| ≤ B₂ := hy r (by linarith)
    have hzB : |z| ≤ B₃ := hz r hr
    have hid : c r * v r - 1 / r ^ 2 - 2 / r ^ 4 =
        (2 * z - 3 * y * (x + 1 / 2) + x ^ 3 + y) / r ^ 6 := by
      rw [hcr, hxdef, hydef, hzdef, he₂r, her]
      field_simp
      ring
    rw [hid]
    refine abs_div_pow_le hr0 ?_
    calc |2 * z - 3 * y * (x + 1 / 2) + x ^ 3 + y|
        ≤ |2 * z| + |3 * y * (x + 1 / 2)| + |x ^ 3| + |y| := by
          have := abs_sub (2 * z) (3 * y * (x + 1 / 2))
          have := abs_add_le (2 * z - 3 * y * (x + 1 / 2)) (x ^ 3)
          have := abs_add_le (2 * z - 3 * y * (x + 1 / 2) + x ^ 3) y
          linarith
      _ ≤ 2 * B₃ + 3 * B₂ * (A + 1 / 2) + A ^ 3 + B₂ := by
          have hx12 : |x + 1 / 2| ≤ A + 1 / 2 := by
            have := abs_add_le x (1 / 2); rw [abs_of_pos (by norm_num : (0:ℝ) < 1 / 2)] at this
            linarith
          gcongr
          · rw [abs_mul]; norm_num; exact hzB
          · rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 3)]
            exact mul_le_mul (mul_le_mul_of_nonneg_left hyB (by norm_num)) hx12 (abs_nonneg _)
              (by positivity)
          · rw [abs_pow]; gcongr
  have hqb := mul_deriv_add_bounds hR₃0 hK₄0 hv₁ hv₂ hE hvpos
    (fun r hr => hN r (by linarith)) hX
  have hw' : ∀ r ≥ R₃, |deriv w r - 1 / r ^ 3| ≤ K₄ / 4 / r ^ 5 := by
    intro r hr
    have hr0 : 0 < r := by linarith
    have hid : deriv w r - 1 / r ^ 3 = -(r * deriv v r + 1 / r ^ 2) / r ^ 1 := by
      rw [hdv]; field_simp; ring
    have hb : |-(r * deriv v r + 1 / r ^ 2)| ≤ K₄ / 4 / r ^ 4 := by
      rw [abs_neg, abs_le]
      constructor <;> linarith [(hqb r hr).1, (hqb r hr).2]
    rw [hid, abs_div, abs_of_pos (pow_pos hr0 1)]
    calc |-(r * deriv v r + 1 / r ^ 2)| / r ^ 1 ≤ K₄ / 4 / r ^ 4 / r ^ 1 := by gcongr
      _ = K₄ / 4 / r ^ 5 := by field_simp
  /- Stage 6: `w''`. -/
  have hw'' : ∀ r ≥ R₃, |deriv (deriv w) r + 3 / r ^ 4| ≤ (K₄ + K₄ / 4) / r ^ 6 := by
    intro r hr
    have hr0 : 0 < r := by linarith
    have hid : deriv (deriv w) r + 3 / r ^ 4 =
        -(c r * v r - 1 / r ^ 2 - 2 / r ^ 4) - (deriv w r - 1 / r ^ 3) / r := by
      have h := hE r hr0
      rw [hddv, hdv] at h
      linear_combination -h
    rw [hid]
    have h1 := hX r hr
    have h2 : |(deriv w r - 1 / r ^ 3) / r| ≤ K₄ / 4 / r ^ 6 := by
      rw [abs_div, abs_of_pos hr0]
      calc |deriv w r - 1 / r ^ 3| / r ≤ K₄ / 4 / r ^ 5 / r := by gcongr; exact hw' r hr
        _ = K₄ / 4 / r ^ 6 := by field_simp
    calc |-(c r * v r - 1 / r ^ 2 - 2 / r ^ 4) - (deriv w r - 1 / r ^ 3) / r|
        ≤ |c r * v r - 1 / r ^ 2 - 2 / r ^ 4| + |(deriv w r - 1 / r ^ 3) / r| := by
          have := abs_sub (-(c r * v r - 1 / r ^ 2 - 2 / r ^ 4)) ((deriv w r - 1 / r ^ 3) / r)
          rwa [abs_neg] at this
      _ ≤ K₄ / r ^ 6 + K₄ / 4 / r ^ 6 := add_le_add h1 h2
      _ = (K₄ + K₄ / 4) / r ^ 6 := by ring
  /- Conclusion. -/
  refine ⟨R₃, B₂ + B₃ + 2 * K₄, hR₃0, fun r hr => ?_⟩
  have hr0 : 0 < r := by linarith
  have hC : ∀ {D : ℝ} {k : ℕ}, D ≤ B₂ + B₃ + 2 * K₄ → D / r ^ k ≤ (B₂ + B₃ + 2 * K₄) / r ^ k :=
    fun hD => div_le_div_of_nonneg_right hD (pow_pos hr0 _).le
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hid : w r - (1 - 1 / (2 * r ^ 2)) = -e r := by rw [her, hvr]; ring
    rw [hid, abs_neg]
    exact (hB₂ r (hR₃2.trans hr)).trans (hC (by linarith))
  · have hid : w r - (1 - 1 / (2 * r ^ 2) - 9 / (8 * r ^ 4)) = -e₂ r := by
      rw [he₂r, her, hvr]; ring
    rw [hid, abs_neg]
    exact (hB₃ r hr).trans (hC (by linarith))
  · exact (hw' r hr).trans (hC (by linarith))
  · exact (hw'' r hr).trans (hC (by linarith))

end GLSolvability
