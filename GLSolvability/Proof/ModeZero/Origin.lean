/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GLSolvability.Proof.ModeZero.Real
public import GLSolvability.Proof.ModeSystem.Basic
public import GLSolvability.Proof.Profile.Origin
public import GLSolvability.Preliminaries.Analysis.ODE.Volterra

/-!
# The imaginary part of mode zero: the equation and the regular solution

Node Z2 of `BLUEPRINT.md` (Section 2 of the paper), first part. The imaginary part of mode `0`
solves (2.6), `(p z')' = 2 p w² z` with `p = w² r`, i.e. `z'' = 2w² z − (1/r + 2w'/w) z'`; this is
the second component of the mode-`0` system of K1. This file states (2.6) as a predicate, proves
its basic calculus (combinations, uniqueness, extension, reduction of order) and constructs the
regular solution `1 + O(r²)` near `0`: the fixed point of `z = 1 + T(2w² z)` on `(0, 1/2]`, with
`T f = ∫₀^r p⁻¹ ∫₀^s p f` the mode-zero inverse of Z1. The singular solution and the span are in
`Proof/ModeZero/OriginSingular.lean`.

## Main definitions

* `GLSolvability.IsModeZeroSolution`: `z` solves (2.6) on `I`, with derivative `z'`.

## Main results

* `GLSolvability.isModeZeroSolution_iff`
* `GLSolvability.IsModeZeroSolution.lincomb`
* `GLSolvability.IsVortexProfile.isModeZeroSolution_unique`
* `GLSolvability.IsVortexProfile.exists_isModeZeroSolution_extend`
* `GLSolvability.IsVortexProfile.isModeZeroSolution_mul`
* `GLSolvability.IsVortexProfile.exists_modeZero_regular_quarter`
* `GLSolvability.IsVortexProfile.exists_modeZero_regular`
-/

@[expose] public section

open Set Filter Topology MeasureTheory intervalIntegral

namespace GLSolvability

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

variable {w : ℝ → ℝ}

/-- `z` solves the imaginary-part equation (2.6) of mode `0` on `I`, `(p z')' = 2 p w² z` with
`p = w² r`, in first-order form: `z'` is the derivative of `z` and
`z'' = 2 w² z − (1/r + 2w'/w) z'` (blueprint Z2). -/
def IsModeZeroSolution (w : ℝ → ℝ) (I : Set ℝ) (z z' : ℝ → ℝ) : Prop :=
  ∀ r ∈ I, HasDerivAt z (z' r) r ∧
    HasDerivAt z' (2 * w r ^ 2 * z r - (r⁻¹ + 2 * (deriv w r / w r)) * z' r) r

/-- The second component of a solution of the homogeneous mode-`0` system of K1 solves (2.6)
(blueprint Z2; Z8 applies it to the amplitude of a mode-`0` kernel element). -/
theorem isModeZeroSolution_of_isModeSolution {I : Set ℝ} (hI₀ : I ⊆ Ioi 0)
    {u u' : ℝ → ℝ²} (hu : IsModeSolution w 0 1 I 0 u u') :
    IsModeZeroSolution w I (fun r ↦ u r 1) (fun r ↦ u' r 1) := by
  intro r hr
  obtain ⟨h1, h2⟩ := hu r hr
  have hr0 : r ≠ 0 := (hI₀ hr).ne'
  have e1 := (EuclideanSpace.proj (1 : Fin 2) : ℝ² →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt r h1
  have e2 := (EuclideanSpace.proj (1 : Fin 2) : ℝ² →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt r h2
  refine ⟨e1, e2.congr_deriv ?_⟩
  simp [modeCoupling_apply]
  field_simp
  ring

/-- (2.6) is the second component of the mode-`0` system of K1 (blueprint Z2). -/
theorem isModeZeroSolution_iff {I : Set ℝ} (hI₀ : I ⊆ Ioi 0) {z z' : ℝ → ℝ} :
    IsModeZeroSolution w I z z' ↔
      IsModeSolution w 0 1 I 0 (fun r ↦ !₂[0, z r]) (fun r ↦ !₂[0, z' r]) := by
  constructor
  · intro h r hr
    obtain ⟨h1, h2⟩ := h r hr
    have hr0 : r ≠ 0 := (hI₀ hr).ne'
    refine ⟨hasDerivAt_euclidean_pair (hasDerivAt_const r 0) h1,
      (hasDerivAt_euclidean_pair (hasDerivAt_const r 0) h2).congr_deriv ?_⟩
    ext i
    fin_cases i
    · simp [modeCoupling_apply]
    · simp [modeCoupling_apply]
      field_simp
      ring
  · intro h
    simpa using isModeZeroSolution_of_isModeSolution hI₀ h

/-- Linear combinations of solutions of (2.6) are solutions (blueprint Z2). -/
theorem IsModeZeroSolution.lincomb {I : Set ℝ} {z z' y y' : ℝ → ℝ}
    (hz : IsModeZeroSolution w I z z') (hy : IsModeZeroSolution w I y y') (a b : ℝ) :
    IsModeZeroSolution w I (fun r ↦ a * z r + b * y r) (fun r ↦ a * z' r + b * y' r) := by
  intro r hr
  obtain ⟨hz1, hz2⟩ := hz r hr
  obtain ⟨hy1, hy2⟩ := hy r hr
  exact ⟨(hz1.const_mul a).add (hy1.const_mul b),
    ((hz2.const_mul a).add (hy2.const_mul b)).congr_deriv (by ring)⟩

/-- **Uniqueness** (blueprint Z2): solutions of (2.6) on `(0, ∞)` with the same value and
derivative at one point `r₀ > 0` agree, derivatives included. -/
theorem IsVortexProfile.isModeZeroSolution_unique (hw : IsVortexProfile w) {z z' y y' : ℝ → ℝ}
    (hz : IsModeZeroSolution w (Ioi 0) z z') (hy : IsModeZeroSolution w (Ioi 0) y y')
    {r₀ : ℝ} (hr₀ : 0 < r₀) (h₀ : z r₀ = y r₀) (h₁ : z' r₀ = y' r₀) :
    EqOn z y (Ioi 0) ∧ EqOn z' y' (Ioi 0) := by
  have h := hw.isModeSolution_unique isOpen_Ioi ordConnected_Ioi subset_rfl
    ((isModeZeroSolution_iff subset_rfl).mp hz) ((isModeZeroSolution_iff subset_rfl).mp hy)
    (mem_Ioi.mpr hr₀) (by simp [h₀]) (by simp [h₁])
  exact ⟨fun r hr ↦ by simpa using congrArg (· 1) (h.1 hr),
    fun r hr ↦ by simpa using congrArg (· 1) (h.2 hr)⟩

/-- **Extension** (blueprint Z2): a solution of (2.6) on an open interval `J ⊆ (0, ∞)` extends to
a solution on `(0, ∞)`. -/
theorem IsVortexProfile.exists_isModeZeroSolution_extend (hw : IsVortexProfile w) {J : Set ℝ}
    (hJ : IsOpen J) (hJc : J.OrdConnected) (hJ₀ : J ⊆ Ioi 0) (hJne : J.Nonempty)
    {z z' : ℝ → ℝ} (hz : IsModeZeroSolution w J z z') :
    ∃ y y' : ℝ → ℝ, IsModeZeroSolution w (Ioi 0) y y' ∧ EqOn z y J ∧ EqOn z' y' J := by
  obtain ⟨v, v', hv, h1, h2⟩ := hw.exists_isModeSolution_extend isOpen_Ioi ordConnected_Ioi
    subset_rfl (f := 0) continuousOn_const hJ hJc hJ₀ hJne ((isModeZeroSolution_iff hJ₀).mp hz)
  refine ⟨_, _, isModeZeroSolution_of_isModeSolution subset_rfl hv, fun r hr ↦ ?_,
    fun r hr ↦ ?_⟩
  · simpa using congrArg (· 1) (h1 hr)
  · simpa using congrArg (· 1) (h2 hr)

/-- **Reduction of order** (blueprint Z2; for Z5): if `z` solves (2.6) on `J` without zeros and
`G' = (p z²)⁻¹`, then `z G` solves (2.6) on `J`, with derivative `z' G + (p z)⁻¹`. -/
theorem IsVortexProfile.isModeZeroSolution_mul (hw : IsVortexProfile w) {J : Set ℝ}
    (hJ₀ : J ⊆ Ioi 0) {z z' G : ℝ → ℝ} (hz : IsModeZeroSolution w J z z')
    (hz0 : ∀ r ∈ J, z r ≠ 0) (hG : ∀ r ∈ J, HasDerivAt G (w r ^ 2 * r * z r ^ 2)⁻¹ r) :
    IsModeZeroSolution w J (fun r ↦ z r * G r)
      (fun r ↦ z' r * G r + (w r ^ 2 * r * z r)⁻¹) := by
  intro r hr
  have hr0' : 0 < r := hJ₀ hr
  have hr0 : r ≠ 0 := hr0'.ne'
  have hwr : w r ≠ 0 := (hw.pos hr0').ne'
  have hzr := hz0 r hr
  obtain ⟨h1, h2⟩ := hz r hr
  have hP : HasDerivAt (fun s ↦ w s ^ 2 * s * z s)
      ((2 * w r * deriv w r * r + w r ^ 2) * z r + w r ^ 2 * r * z' r) r := by
    refine ((((hw.hasDerivAt hr0').pow 2).mul (hasDerivAt_id r)).mul h1).congr_deriv ?_
    simp only [Pi.mul_apply, Pi.pow_apply, id]
    ring
  have hPne : w r ^ 2 * r * z r ≠ 0 := by positivity
  refine ⟨(h1.mul (hG r hr)).congr_deriv ?_,
    ((h2.mul (hG r hr)).add (hP.inv hPne)).congr_deriv ?_⟩
  · field_simp
  · field_simp
    ring

private theorem intervalIntegrable_of_bdd {h : ℝ → ℝ} (hc : ContinuousOn h (Ioi 0)) {M : ℝ}
    (hM : ∀ t ∈ Ioc (0 : ℝ) 1, |h t| ≤ M) {s : ℝ} (hs : 0 < s) :
    IntervalIntegrable h volume 0 s := by
  have h01 : IntervalIntegrable h volume 0 1 := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
    refine ⟨(hc.mono Ioc_subset_Ioi_self).aestronglyMeasurable measurableSet_Ioc, ?_⟩
    refine HasFiniteIntegral.restrict_of_bounded M measure_Ioc_lt_top ?_
    exact ae_restrict_of_forall_mem measurableSet_Ioc fun t ht ↦ by
      simpa [Real.norm_eq_abs] using hM t ht
  have h1s : IntervalIntegrable h volume 1 s := by
    refine ContinuousOn.intervalIntegrable (hc.mono fun t ht ↦ ?_)
    exact lt_of_lt_of_le (lt_min one_pos hs) ht.1
  exact h01.trans h1s

/-- `|p⁻¹ ∫₀^s p f| ≤ K s` when `|f| ≤ K` on `(0, s]`. -/
private theorem abs_flux_le (hw : IsVortexProfile w) {f : ℝ → ℝ} {K s : ℝ} (hs : 0 < s)
    (hf : ∀ t ∈ Ioc 0 s, |f t| ≤ K) :
    |(w s ^ 2 * s)⁻¹ * modeZeroFlux w f s| ≤ K * s := by
  have hK : 0 ≤ K := (abs_nonneg _).trans (hf s ⟨hs, le_rfl⟩)
  have hws := hw.pos hs
  have h := norm_integral_le_of_norm_le_const (a := 0) (b := s) (C := w s ^ 2 * s * K)
    (f := fun t ↦ w t ^ 2 * t * f t) ?_
  · have hF : |modeZeroFlux w f s| ≤ w s ^ 2 * s * K * s := by
      simpa [modeZeroFlux, Real.norm_eq_abs, abs_of_pos hs] using h
    have hp : 0 < w s ^ 2 * s := by positivity
    rw [abs_mul, abs_inv, abs_of_pos hp, inv_mul_le_iff₀ hp]
    linarith
  · intro t ht
    rw [uIoc_of_le hs.le] at ht
    have ht0 := ht.1
    have hts := ht.2
    have hwt := hw.pos ht0
    have hmono : w t ≤ w s :=
      hw.strictMonoOn.monotoneOn (mem_Ici.mpr ht0.le) (mem_Ici.mpr hs.le) ht.2
    have hft := hf t ht
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (by positivity : 0 < w t ^ 2),
      abs_of_pos ht0]
    gcongr

/-- `|T f (r)| ≤ K r²` when `|f| ≤ K` on `(0, r]`. -/
private theorem abs_sol_le (hw : IsVortexProfile w) {f : ℝ → ℝ} {K r : ℝ} (hr : 0 < r)
    (hf : ∀ t ∈ Ioc 0 r, |f t| ≤ K) : |modeZeroRealSol w f r| ≤ K * r ^ 2 := by
  have hK : 0 ≤ K := (abs_nonneg _).trans (hf r ⟨hr, le_rfl⟩)
  have h := norm_integral_le_of_norm_le_const (a := 0) (b := r) (C := K * r)
    (f := fun s ↦ (w s ^ 2 * s)⁻¹ * modeZeroFlux w f s) ?_
  · have : |modeZeroRealSol w f r| ≤ K * r * r := by
      simpa [modeZeroRealSol, Real.norm_eq_abs, abs_of_pos hr] using h
    linarith [show K * r * r = K * r ^ 2 by ring]
  · intro s hs
    rw [uIoc_of_le hr.le] at hs
    rw [Real.norm_eq_abs]
    refine (abs_flux_le hw hs.1 fun t ht ↦ hf t ⟨ht.1, ht.2.trans hs.2⟩).trans ?_
    exact mul_le_mul_of_nonneg_left hs.2 hK

/-- Z1's derivative formulas for a right-hand side bounded on `(0, ∞)`. -/
private theorem hasDerivAt_sol (hw : IsVortexProfile w) {f : ℝ → ℝ}
    (hf : ContinuousOn f (Ioi 0)) {K : ℝ} (hK : ∀ t ∈ Ioi 0, |f t| ≤ K) {r : ℝ} (hr : 0 < r) :
    HasDerivAt (modeZeroRealSol w f) ((w r ^ 2 * r)⁻¹ * modeZeroFlux w f r) r ∧
      HasDerivAt (fun s ↦ (w s ^ 2 * s)⁻¹ * modeZeroFlux w f s)
        (f r - (r⁻¹ + 2 * (deriv w r / w r)) * ((w r ^ 2 * r)⁻¹ * modeZeroFlux w f r)) r := by
  have hK0 : 0 ≤ K := (abs_nonneg _).trans (hK 1 (by norm_num))
  refine hw.hasDerivAt_modeZeroRealSol hf (A := K) (fun t ht ↦ ?_) hr
  rw [le_div_iff₀ ht.1]
  nlinarith [hK t ht.1, ht.2, abs_nonneg (f t)]

/-- `T` is additive on continuous bounded right-hand sides. -/
private theorem modeZeroRealSol_sub (hw : IsVortexProfile w) {f g : ℝ → ℝ}
    (hf : ContinuousOn f (Ioi 0)) (hg : ContinuousOn g (Ioi 0)) {K : ℝ}
    (hfK : ∀ t ∈ Ioi 0, |f t| ≤ K) (hgK : ∀ t ∈ Ioi 0, |g t| ≤ K) {r : ℝ} (hr : 0 < r) :
    modeZeroRealSol w (f - g) r = modeZeroRealSol w f r - modeZeroRealSol w g r := by
  have hcw : ContinuousOn w (Ioi 0) := fun x hx ↦ (hw.continuousAt hx).continuousWithinAt
  have hpi : ∀ φ : ℝ → ℝ, ContinuousOn φ (Ioi 0) → (∀ t ∈ Ioi 0, |φ t| ≤ K) → ∀ s, 0 < s →
      IntervalIntegrable (fun t ↦ w t ^ 2 * t * φ t) volume 0 s := by
    intro φ hφ hφK s hs
    refine intervalIntegrable_of_bdd (h := fun t ↦ w t ^ 2 * t * φ t)
      (((hcw.pow 2).mul continuousOn_id).mul hφ) (M := K) ?_ hs
    intro t ht
    have hwt := hw.pos ht.1
    have hw1 := hw.lt_one ht.1
    rw [abs_mul, abs_mul, abs_of_pos (by positivity : 0 < w t ^ 2), abs_of_pos ht.1]
    have h1 : w t ^ 2 * t ≤ 1 := by nlinarith [ht.2]
    have h2 : 0 ≤ w t ^ 2 * t := by nlinarith [ht.1]
    nlinarith [hφK t ht.1, abs_nonneg (φ t)]
  have hflux : ∀ s, 0 ≤ s →
      modeZeroFlux w (f - g) s = modeZeroFlux w f s - modeZeroFlux w g s := by
    intro s hs
    rcases hs.eq_or_lt with rfl | hs
    · simp [modeZeroFlux]
    · simp only [modeZeroFlux, Pi.sub_apply, mul_sub]
      exact integral_sub (hpi f hf hfK s hs) (hpi g hg hgK s hs)
  have hqi : ∀ φ : ℝ → ℝ, ContinuousOn φ (Ioi 0) → (∀ t ∈ Ioi 0, |φ t| ≤ K) →
      IntervalIntegrable (fun s ↦ (w s ^ 2 * s)⁻¹ * modeZeroFlux w φ s) volume 0 r := by
    intro φ hφ hφK
    refine intervalIntegrable_of_bdd (M := K) (fun x hx ↦
      (hasDerivAt_sol hw hφ hφK hx).2.continuousAt.continuousWithinAt) ?_ hr
    intro t ht
    have hK0 : 0 ≤ K := (abs_nonneg _).trans (hφK 1 (by norm_num))
    exact (abs_flux_le hw ht.1 fun u hu ↦ hφK u hu.1).trans (by nlinarith [ht.2])
  simp only [modeZeroRealSol]
  rw [← integral_sub (hqi f hf hfK) (hqi g hg hgK)]
  refine integral_congr fun s hs ↦ ?_
  rw [uIcc_of_le hr.le] at hs
  simp only [hflux s hs.1, mul_sub]

/-! ### The regular solution -/

/-- The right-hand side `2 w² u(min t (1/2))` of the fixed-point problem. -/
private noncomputable def regF (w u : ℝ → ℝ) (t : ℝ) : ℝ := 2 * w t ^ 2 * u (min t (1 / 2))

private theorem min_mem {t : ℝ} (ht : 0 < t) : min t (1 / 2) ∈ Ioc (0 : ℝ) (1 / 2) :=
  ⟨lt_min ht (by norm_num), min_le_right _ _⟩

private theorem continuousOn_regF (hw : IsVortexProfile w) {u : ℝ → ℝ}
    (hu : ContinuousOn u (Ioc 0 (1 / 2))) : ContinuousOn (regF w u) (Ioi 0) := by
  have hcw : ContinuousOn w (Ioi 0) := fun x hx ↦ (hw.continuousAt hx).continuousWithinAt
  exact (continuousOn_const.mul (hcw.pow 2)).mul
    (hu.comp (continuous_id.min continuous_const).continuousOn fun t ht ↦ min_mem ht)

private theorem abs_regF_le (hw : IsVortexProfile w) {u : ℝ → ℝ} {D : ℝ}
    (hu : ∀ r ∈ Ioc (0 : ℝ) (1 / 2), |u r| ≤ D) {t : ℝ} (ht : t ∈ Ioi 0) :
    |regF w u t| ≤ 2 * D := by
  have hwt := hw.pos ht
  have hw1 := hw.lt_one ht
  have hD := hu _ (min_mem ht)
  rw [regF, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * w t ^ 2)]
  have : w t ^ 2 ≤ 1 := by nlinarith
  nlinarith [abs_nonneg (u (min t (1 / 2)))]

private theorem regF_sub (u v : ℝ → ℝ) : regF w u - regF w v = regF w (u - v) := by
  funext t
  simp only [regF, Pi.sub_apply]
  ring

/-- **The regular solution with explicit constants** (blueprint Z2): a solution of (2.6) on
`(0, ∞)` with `|z − 1| ≤ 4r²` and `|z'| ≤ 4r` on `(0, 1/4]`. -/
theorem IsVortexProfile.exists_modeZero_regular_quarter (hw : IsVortexProfile w) :
    ∃ z z' : ℝ → ℝ, IsModeZeroSolution w (Ioi 0) z z' ∧ ∀ r ∈ Ioc (0 : ℝ) (1 / 4),
      |z r - 1| ≤ 4 * r ^ 2 ∧ |z' r| ≤ 4 * r := by
  set I : Set ℝ := Ioc 0 (1 / 2) with hI
  have hC : ∀ (u : ℕ → ℝ → ℝ) (v : ℝ → ℝ), (∀ n, u n ∈ {u : ℝ → ℝ | ContinuousOn u I}) →
      (∀ ε > 0, ∀ᶠ n in atTop, ∀ r ∈ I, ‖u n r - v r‖ ≤ ε * (fun _ ↦ (1 : ℝ)) r) →
      v ∈ {u : ℝ → ℝ | ContinuousOn u I} := by
    intro u v hu h
    have hU : TendstoUniformlyOn u v atTop I := by
      rw [Metric.tendstoUniformlyOn_iff]
      intro ε hε
      filter_upwards [h (ε / 2) (half_pos hε)] with n hn r hr
      have := hn r hr
      rw [dist_comm, dist_eq_norm]
      simp only [mul_one] at this
      linarith
    exact hU.continuousOn (Frequently.of_forall hu)
  have hΦC : ∀ u ∈ {u : ℝ → ℝ | ContinuousOn u I},
      (∀ r ∈ I, ‖u r‖ ≤ 2 * (fun _ ↦ (1 : ℝ)) r) →
      (fun r ↦ 1 + modeZeroRealSol w (regF w u) r) ∈ {u : ℝ → ℝ | ContinuousOn u I} ∧
        ∀ r ∈ I, ‖(fun r ↦ 1 + modeZeroRealSol w (regF w u) r) r‖ ≤
          2 * (fun _ ↦ (1 : ℝ)) r := by
    intro u hu huR
    have huR' : ∀ r ∈ I, |u r| ≤ 2 := fun r hr ↦ by simpa using huR r hr
    have hFc := continuousOn_regF hw hu
    have hFb : ∀ t ∈ Ioi (0 : ℝ), |regF w u t| ≤ 2 * 2 := fun t ht ↦ abs_regF_le hw huR' ht
    refine ⟨fun r hr ↦
      ((hasDerivAt_sol hw hFc hFb hr.1).1.const_add 1).continuousAt.continuousWithinAt,
      fun r hr ↦ ?_⟩
    have h := abs_sol_le hw hr.1 fun t ht ↦ hFb t ht.1
    simp only [Real.norm_eq_abs, mul_one]
    have hr2 : r ^ 2 ≤ 1 / 4 := by nlinarith [hr.1, hr.2]
    calc |1 + modeZeroRealSol w (regF w u) r|
        ≤ |1| + |modeZeroRealSol w (regF w u) r| := abs_add_le _ _
      _ ≤ 1 + 2 * 2 * r ^ 2 := by rw [abs_one]; linarith
      _ ≤ 2 := by nlinarith
  have hlip : ∀ u ∈ {u : ℝ → ℝ | ContinuousOn u I}, ∀ v ∈ {u : ℝ → ℝ | ContinuousOn u I},
      (∀ r ∈ I, ‖u r‖ ≤ 2 * (fun _ ↦ (1 : ℝ)) r) →
      (∀ r ∈ I, ‖v r‖ ≤ 2 * (fun _ ↦ (1 : ℝ)) r) →
      ∀ D : ℝ, (∀ r ∈ I, ‖u r - v r‖ ≤ D * (fun _ ↦ (1 : ℝ)) r) →
      ∀ r ∈ I, ‖(fun r ↦ 1 + modeZeroRealSol w (regF w u) r) r -
        (fun r ↦ 1 + modeZeroRealSol w (regF w v) r) r‖ ≤
          1 / 2 * D * (fun _ ↦ (1 : ℝ)) r := by
    intro u hu v hv huR hvR D hD r hr
    have huR' : ∀ r ∈ I, |u r| ≤ 2 := fun r hr ↦ by simpa using huR r hr
    have hvR' : ∀ r ∈ I, |v r| ≤ 2 := fun r hr ↦ by simpa using hvR r hr
    have hD' : ∀ r ∈ I, |(u - v) r| ≤ D := fun r hr ↦ by simpa using hD r hr
    have hsub := modeZeroRealSol_sub hw (continuousOn_regF hw hu) (continuousOn_regF hw hv)
      (fun t ht ↦ abs_regF_le hw huR' ht) (fun t ht ↦ abs_regF_le hw hvR' ht) hr.1
    rw [regF_sub] at hsub
    have h := abs_sol_le hw hr.1 fun t ht ↦ abs_regF_le hw hD' (mem_Ioi.mpr ht.1)
    have hD0 : 0 ≤ D := (abs_nonneg _).trans (hD' r hr)
    have hr2 : r ^ 2 ≤ 1 / 4 := by nlinarith [hr.1, hr.2]
    simp only [Real.norm_eq_abs, mul_one, add_sub_add_left_eq_sub, ← hsub]
    nlinarith
  obtain ⟨u, huC, huR, hfix, -⟩ := exists_fixedPoint_of_weighted_contraction (I := I)
    (ω := fun _ ↦ (1 : ℝ)) (fun _ _ ↦ one_pos) (R := 2) (q := 1 / 2) (by norm_num)
    (by norm_num) {u : ℝ → ℝ | ContinuousOn u I} hC
    (fun u r ↦ 1 + modeZeroRealSol w (regF w u) r) hΦC hlip
    (u₀ := fun _ ↦ 1) continuousOn_const (fun r _ ↦ by norm_num)
  have huC' : ContinuousOn u I := huC
  have huR' : ∀ r ∈ I, |u r| ≤ 2 := fun r hr ↦ by simpa using huR r hr
  have hFc := continuousOn_regF hw huC'
  have hFb : ∀ t ∈ Ioi (0 : ℝ), |regF w u t| ≤ 2 * 2 := fun t ht ↦ abs_regF_le hw huR' ht
  have hsol : IsModeZeroSolution w (Ioo 0 (1 / 2)) (fun r ↦ 1 + modeZeroRealSol w (regF w u) r)
      (fun r ↦ (w r ^ 2 * r)⁻¹ * modeZeroFlux w (regF w u) r) := by
    intro r hr
    obtain ⟨h1, h2⟩ := hasDerivAt_sol hw hFc hFb hr.1
    refine ⟨h1.const_add 1, h2.congr_deriv ?_⟩
    have : regF w u r = 2 * w r ^ 2 * (1 + modeZeroRealSol w (regF w u) r) := by
      rw [regF, min_eq_left hr.2.le]
      congr 1
      exact (hfix r ⟨hr.1, hr.2.le⟩).symm
    rw [this]
  obtain ⟨y, y', hy, hy1, hy2⟩ :=
    hw.exists_isModeZeroSolution_extend isOpen_Ioo ordConnected_Ioo Ioo_subset_Ioi_self
      ⟨1 / 4, by norm_num, by norm_num⟩ hsol
  refine ⟨y, y', hy, fun r hr ↦ ?_⟩
  have hrJ : r ∈ Ioo (0 : ℝ) (1 / 2) := ⟨hr.1, by linarith [hr.2]⟩
  rw [← hy1 hrJ, ← hy2 hrJ]
  have hb := abs_sol_le hw hr.1 fun t ht ↦ hFb t ht.1
  have hb' := abs_flux_le hw hr.1 fun t ht ↦ hFb t ht.1
  constructor
  · simp only [add_sub_cancel_left]
    linarith
  · linarith

/-- **The regular solution at the origin** (blueprint Z2): a solution of (2.6) on `(0, ∞)` with
`z = 1 + O(r²)` and `z' = O(r)` near `0`. -/
theorem IsVortexProfile.exists_modeZero_regular (hw : IsVortexProfile w) :
    ∃ z z' : ℝ → ℝ, IsModeZeroSolution w (Ioi 0) z z' ∧ ∃ δ > 0, ∃ C : ℝ, ∀ r ∈ Ioc 0 δ,
      |z r - 1| ≤ C * r ^ 2 ∧ |z' r| ≤ C * r := by
  obtain ⟨z, z', hz, hb⟩ := hw.exists_modeZero_regular_quarter
  exact ⟨z, z', hz, 1 / 4, by norm_num, 4, hb⟩

end GLSolvability
