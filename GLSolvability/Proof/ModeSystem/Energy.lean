/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GLSolvability.Proof.ModeSystem.Basic

/-!
# Energy identity for `k ≥ 2`

Node K6 of `BLUEPRINT.md`. For `k ≥ 2` and `σ = ±1` the coupling matrix
`M_{k,σ} = [[k², 2σk], [2σk, k² + 2m]]` is positive definite when `m > 0`
(`det = k²(k² − 4 + 2m) > 0`). For a homogeneous solution `u` of the mode system, with
`p = w² r`, the function `F = p u·u'` satisfies `F' = p|u'|² + (w²/r) u·Mu ≥ 0` (K1's divergence
form). If `F → 0` at `0` and either `u(R) = 0` or `F → 0` at `∞`, then `F ≡ 0` on the interval,
hence `F' ≡ 0` there, so `u = 0` there and, by uniqueness, everywhere. This is the energy
identity `∫ w²r|u'|² + (w²/r) u·Mu = 0` of the paper in pointwise form (no integrals).

A solution on `(0, R)` that is continuous up to `R` extends to `(0, ∞)` (K1
`exists_isModeSolution_extend`), so the statements take global solutions.

## Main results

* `GLSolvability.inner_modeCoupling_pos`
* `GLSolvability.IsVortexProfile.eqOn_zero_of_isModeSolution_dirichlet`,
  `GLSolvability.IsVortexProfile.eqOn_zero_of_isModeSolution_dirichlet_Ioo`
* `GLSolvability.IsVortexProfile.eqOn_zero_of_isModeSolution_decay`
-/

@[expose] public section

open Set Filter Topology

namespace GLSolvability

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

variable {w : ℝ → ℝ} {k : ℕ} {σ : ℝ} {u u' : ℝ → ℝ²}

/-- The sign of a mode type squares to `1`. -/
theorem ModeType.sign_sq (l : ModeType) : l.sign ^ 2 = 1 := by
  cases l <;> norm_num [GLSolvability.ModeType.sign]

/-- `M_{k,σ}` is positive definite for `k ≥ 2`, `σ² = 1` and `m > 0` (blueprint K6). -/
theorem inner_modeCoupling_pos (hk : 2 ≤ k) (hσ : σ ^ 2 = 1) {m : ℝ} (hm : 0 < m) {v : ℝ²}
    (hv : v ≠ 0) : 0 < inner ℝ v (modeCoupling k σ m v) := by
  have hinner : inner ℝ v (modeCoupling k σ m v) =
      (k * v 0 + 2 * σ * v 1) ^ 2 + ((k : ℝ) ^ 2 - 4 + 2 * m) * v 1 ^ 2 := by
    rw [modeCoupling_apply]
    simp only [PiLp.inner_apply, Fin.sum_univ_two, RCLike.inner_apply, conj_trivial,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    linear_combination (-4 * v 1 ^ 2) * hσ
  rw [hinner]
  have hk' : (2 : ℝ) ≤ k := by exact_mod_cast hk
  rcases eq_or_ne (v 1) 0 with h1 | h1
  · have h0 : v 0 ≠ 0 := by
      intro h0
      apply hv
      ext i
      fin_cases i <;> simp [h0, h1]
    have hk0 : (k : ℝ) ≠ 0 := by positivity
    rw [h1]
    simp only [mul_zero, add_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow]
    positivity
  · have : 0 < ((k : ℝ) ^ 2 - 4 + 2 * m) * v 1 ^ 2 :=
      mul_pos (by nlinarith) (by positivity)
    nlinarith [sq_nonneg ((k : ℝ) * v 0 + 2 * σ * v 1)]

/-- The derivative of `F = w² r u·u'` for a homogeneous solution: `F' = p‖u'‖² + (w²/r) u·Mu`. -/
private theorem hasDerivAt_energy (hw : IsVortexProfile w)
    (hu : IsModeSolution w k σ (Ioi 0) 0 u u') {r : ℝ} (hr : 0 < r) :
    HasDerivAt (fun s ↦ w s ^ 2 * s * inner ℝ (u s) (u' s))
      (w r ^ 2 * r * ‖u' r‖ ^ 2 +
        w r ^ 2 / r * inner ℝ (u r) (modeCoupling k σ (w r ^ 2 * r ^ 2) (u r))) r := by
  have h := HasDerivAt.inner ℝ (hu r hr).1 (hu.hasDerivAt_weight_smul hw subset_rfl hr)
  have he : (fun s ↦ w s ^ 2 * s * inner ℝ (u s) (u' s)) =
      fun s ↦ inner ℝ (u s) ((w s ^ 2 * s) • u' s) := by
    funext s
    rw [inner_smul_right]
  rw [he]
  refine h.congr_deriv ?_
  simp only [Pi.zero_apply, smul_zero, zero_add, inner_smul_right, real_inner_self_eq_norm_sq]
  ring

/-- If `F = w² r u·u'` vanishes near one point `r₀ > 0`, the homogeneous solution vanishes. -/
private theorem eqOn_zero_of_eventuallyEq (hw : IsVortexProfile w) (hk : 2 ≤ k)
    (hσ : σ ^ 2 = 1) (hu : IsModeSolution w k σ (Ioi 0) 0 u u') {r₀ : ℝ} (hr₀ : 0 < r₀)
    (hF : (fun s ↦ w s ^ 2 * s * inner ℝ (u s) (u' s)) =ᶠ[𝓝 r₀] fun _ ↦ 0) :
    EqOn u 0 (Ioi 0) := by
  have hd := (hasDerivAt_energy hw hu hr₀).unique
    ((hasDerivAt_const r₀ (0 : ℝ)).congr_of_eventuallyEq hF)
  have hw0 := hw.pos hr₀
  have hp : 0 < w r₀ ^ 2 * r₀ := by positivity
  have hq : 0 < w r₀ ^ 2 / r₀ := by positivity
  have hM : 0 ≤ inner ℝ (u r₀) (modeCoupling k σ (w r₀ ^ 2 * r₀ ^ 2) (u r₀)) := by
    rcases eq_or_ne (u r₀) 0 with h | h
    · simp [h]
    · exact (inner_modeCoupling_pos hk hσ (by positivity) h).le
  have h1 : w r₀ ^ 2 * r₀ * ‖u' r₀‖ ^ 2 = 0 := by
    nlinarith [mul_nonneg hp.le (sq_nonneg ‖u' r₀‖), mul_nonneg hq.le hM]
  have h2 : inner ℝ (u r₀) (modeCoupling k σ (w r₀ ^ 2 * r₀ ^ 2) (u r₀)) = 0 := by
    nlinarith [mul_nonneg hp.le (sq_nonneg ‖u' r₀‖), mul_nonneg hq.le hM]
  have hu'0 : u' r₀ = 0 := by
    have : ‖u' r₀‖ ^ 2 = 0 := (mul_eq_zero.mp h1).resolve_left hp.ne'
    exact norm_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp this)
  have hu0 : u r₀ = 0 := by
    by_contra h
    exact (inner_modeCoupling_pos hk hσ (by positivity) h).ne' h2
  exact (IsVortexProfile.isModeSolution_unique hw isOpen_Ioi ordConnected_Ioi subset_rfl hu
    IsModeSolution.zero (mem_Ioi.mpr hr₀) hu0 hu'0).1

/-- `F = w² r u·u'` is monotone on `(0, ∞)`. -/
private theorem monotoneOn_energy (hw : IsVortexProfile w) (hk : 2 ≤ k) (hσ : σ ^ 2 = 1)
    (hu : IsModeSolution w k σ (Ioi 0) 0 u u') :
    MonotoneOn (fun s ↦ w s ^ 2 * s * inner ℝ (u s) (u' s)) (Ioi 0) := by
  have hD : ∀ r ∈ Ioi (0 : ℝ), HasDerivAt (fun s ↦ w s ^ 2 * s * inner ℝ (u s) (u' s))
      (w r ^ 2 * r * ‖u' r‖ ^ 2 +
        w r ^ 2 / r * inner ℝ (u r) (modeCoupling k σ (w r ^ 2 * r ^ 2) (u r))) r :=
    fun r hr ↦ hasDerivAt_energy hw hu hr
  refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ioi 0) (f' := fun r ↦
      w r ^ 2 * r * ‖u' r‖ ^ 2 +
        w r ^ 2 / r * inner ℝ (u r) (modeCoupling k σ (w r ^ 2 * r ^ 2) (u r)))
    (fun r hr ↦ (hD r hr).continuousAt.continuousWithinAt) ?_ ?_
  · intro r hr
    rw [interior_Ioi] at hr
    exact (hD r hr).hasDerivWithinAt
  · intro r hr
    rw [interior_Ioi] at hr
    have hr' : 0 < r := hr
    have hw0 := hw.pos hr'
    have hM : 0 ≤ inner ℝ (u r) (modeCoupling k σ (w r ^ 2 * r ^ 2) (u r)) := by
      rcases eq_or_ne (u r) 0 with h | h
      · simp [h]
      · exact (inner_modeCoupling_pos hk hσ (by positivity) h).le
    have : 0 ≤ w r ^ 2 / r := by positivity
    positivity

/-- `F ≥ 0` on `(0, ∞)` when `F` is monotone there and `F → 0` at `0⁺`. -/
private theorem energy_nonneg {F : ℝ → ℝ} (hF : MonotoneOn F (Ioi 0))
    (h0 : Tendsto F (𝓝[>] 0) (𝓝 0)) {r : ℝ} (hr : 0 < r) : 0 ≤ F r := by
  refine le_of_tendsto h0 ?_
  filter_upwards [Ioo_mem_nhdsGT hr] with t ht
  exact hF ht.1 hr ht.2.le

/-- **Energy identity, Dirichlet form** (blueprint K6): for `k ≥ 2`, a homogeneous solution on
`(0, ∞)` with `w² r u·u' → 0` at `0` and `u(R) = 0` for some `R > 0` vanishes identically. -/
theorem IsVortexProfile.eqOn_zero_of_isModeSolution_dirichlet (hw : IsVortexProfile w)
    (hk : 2 ≤ k) (hσ : σ ^ 2 = 1) (hu : IsModeSolution w k σ (Ioi 0) 0 u u')
    (h0 : Tendsto (fun r ↦ w r ^ 2 * r * inner ℝ (u r) (u' r)) (𝓝[>] 0) (𝓝 0)) {R : ℝ}
    (hR : 0 < R) (huR : u R = 0) : EqOn u 0 (Ioi 0) := by
  have hmono := monotoneOn_energy hw hk hσ hu
  refine eqOn_zero_of_eventuallyEq hw hk hσ hu (r₀ := R / 2) (by positivity) ?_
  filter_upwards [Ioo_mem_nhds (by positivity : (0 : ℝ) < R / 2) (by linarith : R / 2 < R)]
    with r hr
  refine le_antisymm ?_ (energy_nonneg hmono h0 hr.1)
  have := hmono (mem_Ioi.mpr hr.1) (mem_Ioi.mpr hR) hr.2.le
  simpa [huR] using this

/-- **Energy identity, whole half-line** (blueprint K6): for `k ≥ 2`, a homogeneous solution on
`(0, ∞)` with `w² r u·u' → 0` at `0` and at `∞` vanishes identically. -/
theorem IsVortexProfile.eqOn_zero_of_isModeSolution_decay (hw : IsVortexProfile w)
    (hk : 2 ≤ k) (hσ : σ ^ 2 = 1) (hu : IsModeSolution w k σ (Ioi 0) 0 u u')
    (h0 : Tendsto (fun r ↦ w r ^ 2 * r * inner ℝ (u r) (u' r)) (𝓝[>] 0) (𝓝 0))
    (hinf : Tendsto (fun r ↦ w r ^ 2 * r * inner ℝ (u r) (u' r)) atTop (𝓝 0)) :
    EqOn u 0 (Ioi 0) := by
  have hmono := monotoneOn_energy hw hk hσ hu
  refine eqOn_zero_of_eventuallyEq hw hk hσ hu (r₀ := 1) one_pos ?_
  filter_upwards [Ioi_mem_nhds one_pos] with r hr
  refine le_antisymm ?_ (energy_nonneg hmono h0 hr)
  refine ge_of_tendsto hinf ?_
  filter_upwards [eventually_ge_atTop r] with t ht
  exact hmono (mem_Ioi.mpr hr) (mem_Ioi.mpr (hr.trans_le ht)) ht

/-- **Energy identity, Dirichlet form on `(0, R)`** (blueprint K6): for `k ≥ 2`, a homogeneous
solution on `(0, R)` with `w² r u·u' → 0` at `0` and `u → 0` at `R⁻` vanishes on `(0, R)`. -/
theorem IsVortexProfile.eqOn_zero_of_isModeSolution_dirichlet_Ioo (hw : IsVortexProfile w)
    (hk : 2 ≤ k) (hσ : σ ^ 2 = 1) {R : ℝ} (hR : 0 < R)
    (hu : IsModeSolution w k σ (Ioo 0 R) 0 u u')
    (h0 : Tendsto (fun r ↦ w r ^ 2 * r * inner ℝ (u r) (u' r)) (𝓝[>] 0) (𝓝 0))
    (huR : Tendsto u (𝓝[<] R) (𝓝 0)) : EqOn u 0 (Ioo 0 R) := by
  obtain ⟨v, v', hv, huv, hu'v'⟩ := IsVortexProfile.exists_isModeSolution_extend hw isOpen_Ioi
    ordConnected_Ioi subset_rfl continuousOn_const isOpen_Ioo ordConnected_Ioo
    Ioo_subset_Ioi_self (nonempty_Ioo.mpr hR) hu
  have hv0 : Tendsto (fun r ↦ w r ^ 2 * r * inner ℝ (v r) (v' r)) (𝓝[>] 0) (𝓝 0) := by
    refine h0.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT hR] with r hr
    rw [huv hr, hu'v' hr]
  have hvR : v R = 0 := by
    have h1 : Tendsto v (𝓝[<] R) (𝓝 (v R)) :=
      (hv R hR).1.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    have h2 : Tendsto v (𝓝[<] R) (𝓝 0) := by
      refine huR.congr' ?_
      filter_upwards [Ioo_mem_nhdsLT hR] with r hr
      exact huv hr
    exact tendsto_nhds_unique h1 h2
  have hz := IsVortexProfile.eqOn_zero_of_isModeSolution_dirichlet hw hk hσ hv hv0 hR hvR
  intro r hr
  rw [huv hr]
  exact hz hr.1

end GLSolvability
