/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
import GLSolvability.Infra.ModeOne.Origin
import GLSolvability.Infra.ModeOne.Infinity
import GLSolvability.Infra.ModeOne.Translation
import GLSolvability.Infra.ModeSystem.Positivity

/-!
# Nondegeneracy in mode one

Node T4 of `BLUEPRINT.md` (Lemma 3.3 of the paper), proved without the nondegeneracy theorem of
Pacard and Rivière: a solution of the homogeneous mode-one system (3.9) that is `O(r⁻¹)` at `0`
and bounded at `∞` is a multiple of the translation solution `z₁₁ = (1/r, −w'/w)` (T1).

The solutions `O(r⁻¹)` at `0` are spanned by the columns `0` and `2` of the origin basis (T2),
and the bounded ones by `z₁₁` and the decaying exponential column of the infinity basis (T3).
Both spans contain `z₁₁`; if they were equal, the regular column `r(1,1) + O(r³)` would tend to
`0` at both ends while positive near `0`, which K5 (ii) excludes.

## Main results

* `GLSolvability.IsVortexProfile.mode_one_kernel`: the kernel statement.
* `GLSolvability.IsVortexProfile.modeOne_eqOn_zero_of_tendsto_zero`: a solution tending to `0` at
  `0` and bounded at `∞` is zero (so the regular column is unbounded at `∞`).
* `GLSolvability.IsVortexProfile.modeOne_eqOn_zero_of_isBigO_inv_sq`: a solution `O(r⁻¹)` at `0`
  and `O(r⁻²)` at `∞` is zero (so the decaying exponential column is not `O(r⁻¹)` at `0`).
* `GLSolvability.IsVortexProfile.modeOne_tendsto_atTop_of_isBigO_one`: bounded solutions decay
  at infinity.
-/

open Set Filter Topology Asymptotics Real

namespace GLSolvability

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

variable {w : ℝ → ℝ} {v v' : ℝ → ℝ²}

/-! ### Elementary helpers -/

/-- A number `a` with `|a| g ≤ M` eventually, where `g → ∞`, vanishes. -/
private theorem eq_zero_of_eventually_le {l : Filter ℝ} [l.NeBot] {g : ℝ → ℝ}
    (hg : Tendsto g l atTop) {a M : ℝ} (h : ∀ᶠ r in l, |a| * g r ≤ M) : a = 0 := by
  by_contra ha
  have hpos : 0 < |a| := abs_pos.2 ha
  obtain ⟨r, h1, h2⟩ := (h.and (hg.eventually_gt_atTop ((M + 1) / |a|))).exists
  have h3 : (M + 1) / |a| * |a| < g r * |a| := mul_lt_mul_of_pos_right h2 hpos
  rw [div_mul_cancel₀ _ hpos.ne'] at h3
  linarith

/-- A component is bounded by the norm. -/
private theorem abs_apply_le_norm (x : ℝ²) (j : Fin 2) : |x j| ≤ ‖x‖ := by
  have := PiLp.norm_apply_le x j
  rwa [Real.norm_eq_abs] at this

/-- `‖x‖ ≤ |x₀| + |x₁|` on `ℝ²` (copied from T1, where it is private). -/
private theorem norm_le_abs_add_abs (x : ℝ²) : ‖x‖ ≤ |x 0| + |x 1| := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_two, Real.norm_eq_abs, Real.norm_eq_abs]
  rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ |x 0| + |x 1|)]
  refine Real.sqrt_le_sqrt ?_
  nlinarith [abs_nonneg (x 0), abs_nonneg (x 1)]

/-- Components of a limit (copied from K5, where it is private). -/
private theorem tendsto_component {l : Filter ℝ} {u : ℝ → ℝ²} (h : Tendsto u l (𝓝 0)) (i : Fin 2) :
    Tendsto (fun s ↦ u s i) l (𝓝 0) := by
  have h' := ((EuclideanSpace.proj i : ℝ² →L[ℝ] ℝ).continuous.tendsto 0).comp h
  rw [map_zero] at h'
  exact h'

private theorem abs_le_of_abs_sub_le {a b e : ℝ} (h : |a - b| ≤ e) : |a| ≤ |b| + e := by
  have := abs_sub_abs_le_abs_sub a b
  linarith

private theorem abs_ge_of_abs_sub_le {a b e : ℝ} (h : |a - b| ≤ e) : |b| - e ≤ |a| := by
  have := abs_sub_abs_le_abs_sub b a
  rw [abs_sub_comm] at this
  linarith

/-- `C e ≤ |C| K` for `0 ≤ e ≤ K`. -/
private theorem mul_le_abs_mul {C e K : ℝ} (he : 0 ≤ e) (hK : e ≤ K) : C * e ≤ |C| * K :=
  (mul_le_mul_of_nonneg_right (le_abs_self C) he).trans
    (mul_le_mul_of_nonneg_left hK (abs_nonneg C))

/-- Facts on `(0, 1]`. -/
private theorem small_facts {r : ℝ} (hr : 0 < r) (hr1 : r ≤ 1) :
    1 ≤ r⁻¹ ∧ r ≤ r⁻¹ ∧ r ^ 3 ≤ r⁻¹ ∧ r * |log r| ≤ r⁻¹ := by
  have hi : 0 < r⁻¹ := inv_pos.2 hr
  have hm : r * r⁻¹ = 1 := mul_inv_cancel₀ hr.ne'
  have h1 : 1 ≤ r⁻¹ := by nlinarith [mul_le_mul_of_nonneg_right hr1 hi.le]
  have hr3 : r ^ 3 ≤ r := by nlinarith [pow_pos hr 2]
  have hlog : r * |log r| ≤ 1 := by
    rw [abs_of_nonpos (Real.log_nonpos hr.le hr1)]
    have h := Real.log_le_sub_one_of_pos hi
    rw [Real.log_inv] at h
    nlinarith
  refine ⟨h1, by linarith, by linarith, by linarith⟩

/-- The components of the mode-one Euler columns. -/
private theorem eulerBasis_one_apply (r : ℝ) :
    eulerBasis 1 0 r 0 = r⁻¹ ∧ eulerBasis 1 0 r 1 = -r⁻¹ ∧
      eulerBasis 1 1 r 0 = r⁻¹ * log r ∧ eulerBasis 1 1 r 1 = -(r⁻¹ * log r) ∧
      eulerBasis 1 2 r 0 = r ∧ eulerBasis 1 2 r 1 = r ∧
      eulerBasis 1 3 r 0 = (r ^ 3)⁻¹ ∧ eulerBasis 1 3 r 1 = (r ^ 3)⁻¹ := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp [eulerBasis]

/-! ### At the origin -/

/-- **Euler coefficients.** A combination of the mode-one Euler columns that is `O(r⁻¹)` at `0⁺`
has no `r⁻¹ log r` and no `r⁻³` part. -/
private theorem euler_coeff {c : Fin 4 → ℝ}
    (h : (fun r ↦ ∑ i, c i • eulerBasis 1 i r) =O[𝓝[>] 0] fun r ↦ r⁻¹) :
    c 1 = 0 ∧ c 3 = 0 := by
  obtain ⟨M, hM⟩ := h.bound
  have key : ∀ᶠ r in 𝓝[>] (0 : ℝ), r ∈ Ioo 0 1 ∧
      |c 0 * r⁻¹ + c 1 * (r⁻¹ * log r)| ≤ M * r⁻¹ ∧ |c 2 * r + c 3 * (r ^ 3)⁻¹| ≤ M * r⁻¹ := by
    filter_upwards [Ioo_mem_nhdsGT one_pos, hM] with r hr hb
    refine ⟨hr, ?_⟩
    rw [Real.norm_eq_abs, abs_of_pos (inv_pos.2 hr.1)] at hb
    obtain ⟨e00, e01, e10, e11, e20, e21, e30, e31⟩ := eulerBasis_one_apply r
    have h0 := (abs_apply_le_norm _ 0).trans hb
    have h1 := (abs_apply_le_norm _ 1).trans hb
    simp only [Fin.sum_univ_four, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, e00, e01, e10, e11,
      e20, e21, e30, e31] at h0 h1
    rw [abs_le] at h0 h1 ⊢
    rw [abs_le]
    constructor <;> constructor <;> linarith [h0.1, h0.2, h1.1, h1.2]
  constructor
  · -- the `log` coefficient
    refine eq_zero_of_eventually_le (g := fun r ↦ -log r)
      (tendsto_neg_atBot_atTop.comp tendsto_log_nhdsGT_zero) (M := M + |c 0|) ?_
    filter_upwards [key] with r hk
    obtain ⟨hr, hA, -⟩ := hk
    have hr0 := hr.1
    have hi : 0 < r⁻¹ := inv_pos.2 hr0
    have hlog : log r < 0 := Real.log_neg hr0 hr.2
    have e : c 0 * r⁻¹ + c 1 * (r⁻¹ * log r) = r⁻¹ * (c 0 + c 1 * log r) := by ring
    rw [e, abs_mul, abs_of_pos hi] at hA
    have hA' : |c 0 + c 1 * log r| ≤ M := le_of_mul_le_mul_left (by linarith) hi
    have h1 : |c 1 * log r| ≤ |c 0 + c 1 * log r| + |c 0| := by
      have := abs_sub (c 0 + c 1 * log r) (c 0)
      rwa [add_sub_cancel_left] at this
    rw [abs_mul, abs_of_neg hlog] at h1
    linarith
  · -- the `r⁻³` coefficient
    refine eq_zero_of_eventually_le (g := fun r ↦ r⁻¹ ^ 2)
      ((tendsto_pow_atTop two_ne_zero).comp tendsto_inv_nhdsGT_zero) (M := M + |c 2|) ?_
    filter_upwards [key] with r hk
    obtain ⟨hr, -, hB⟩ := hk
    have hr0 := hr.1
    have hi : 0 < r⁻¹ := inv_pos.2 hr0
    obtain ⟨-, hrr, -, -⟩ := small_facts hr0 hr.2.le
    have h1 : |c 3 * (r ^ 3)⁻¹| ≤ |c 2 * r + c 3 * (r ^ 3)⁻¹| + |c 2 * r| := by
      have := abs_sub (c 2 * r + c 3 * (r ^ 3)⁻¹) (c 2 * r)
      rwa [add_sub_cancel_left] at this
    rw [abs_mul, abs_mul, abs_of_pos hr0, abs_of_pos (by positivity : (0 : ℝ) < (r ^ 3)⁻¹)] at h1
    have h2 : |c 2| * r ≤ |c 2| * r⁻¹ := mul_le_mul_of_nonneg_left hrr (abs_nonneg _)
    have h3 : |c 3| * r⁻¹ ^ 2 * r⁻¹ ≤ (M + |c 2|) * r⁻¹ := by
      have : |c 3| * r⁻¹ ^ 2 * r⁻¹ = |c 3| * (r ^ 3)⁻¹ := by rw [inv_pow]; ring
      rw [this]
      linarith
    exact le_of_mul_le_mul_right h3 hi

/-- The remainders of (3.12) are `O(r⁻¹)` at `0⁺`. -/
private theorem isBigO_sub_eulerBasis {u : Fin 4 → ℝ → ℝ²} {δ C : ℝ} (hδ : δ ∈ Ioc (0 : ℝ) (1 / 2))
    (hb : ∀ r ∈ Ioc 0 δ, ‖u 0 r - eulerBasis 1 0 r‖ ≤ C * r ∧
      ‖u 1 r - eulerBasis 1 1 r‖ ≤ C * r * |log r| ∧ ‖u 2 r - eulerBasis 1 2 r‖ ≤ C * r ^ 3 ∧
      ‖u 3 r - eulerBasis 1 3 r‖ ≤ C / r) (i : Fin 4) :
    (fun r ↦ u i r - eulerBasis 1 i r) =O[𝓝[>] 0] fun r ↦ r⁻¹ := by
  refine IsBigO.of_bound |C| ?_
  filter_upwards [Ioc_mem_nhdsGT hδ.1] with r hr
  have hr0 := hr.1
  have hr1 : r ≤ 1 := by linarith [hr.2, hδ.2]
  obtain ⟨-, hrr, hr3, hrl⟩ := small_facts hr0 hr1
  rw [Real.norm_eq_abs, abs_of_pos (inv_pos.2 hr0)]
  obtain ⟨b0, b1, b2, b3⟩ := hb r hr
  fin_cases i
  · exact b0.trans (mul_le_abs_mul hr0.le hrr)
  · refine b1.trans ?_
    rw [mul_assoc]
    exact mul_le_abs_mul (by positivity) hrl
  · exact b2.trans (mul_le_abs_mul (by positivity) hr3)
  · refine b3.trans ?_
    rw [div_eq_mul_inv]
    exact mul_le_abs_mul (by positivity) le_rfl

/-- **Coefficients at the origin.** For T2's basis, a combination `∑ cᵢ uᵢ` that is `O(r⁻¹)` at
`0⁺` has `c₁ = c₃ = 0`. -/
private theorem origin_coeff {u : Fin 4 → ℝ → ℝ²} {δ C : ℝ} (hδ : δ ∈ Ioc (0 : ℝ) (1 / 2))
    (hb : ∀ r ∈ Ioc 0 δ, ‖u 0 r - eulerBasis 1 0 r‖ ≤ C * r ∧
      ‖u 1 r - eulerBasis 1 1 r‖ ≤ C * r * |log r| ∧ ‖u 2 r - eulerBasis 1 2 r‖ ≤ C * r ^ 3 ∧
      ‖u 3 r - eulerBasis 1 3 r‖ ≤ C / r) {c : Fin 4 → ℝ}
    (h : (fun r ↦ ∑ i, c i • u i r) =O[𝓝[>] 0] fun r ↦ r⁻¹) :
    c 1 = 0 ∧ c 3 = 0 := by
  have hrem : (fun r ↦ ∑ i, c i • (u i r - eulerBasis 1 i r)) =O[𝓝[>] 0] fun r ↦ r⁻¹ :=
    IsBigO.fun_sum fun i _ ↦ (isBigO_sub_eulerBasis hδ hb i).const_smul_left (c i)
  refine euler_coeff ((h.sub hrem).congr_left fun r ↦ ?_)
  simp only [smul_sub, Finset.sum_sub_distrib, sub_sub_cancel]

/-- The regular column `u₂ = r(1,1) + O(r³)` tends to `0` at `0⁺` and is positive near `0`. -/
private theorem regular_column {u₂ : ℝ → ℝ²} {δ C : ℝ} (hδ : δ ∈ Ioc (0 : ℝ) (1 / 2))
    (hb : ∀ r ∈ Ioc 0 δ, ‖u₂ r - eulerBasis 1 2 r‖ ≤ C * r ^ 3) :
    Tendsto u₂ (𝓝[>] 0) (𝓝 0) ∧ ∀ᶠ r in 𝓝[>] 0, 0 < u₂ r 0 ∧ 0 < u₂ r 1 := by
  have hcomp : ∀ r ∈ Ioc 0 δ, ∀ j : Fin 2, |u₂ r j - r| ≤ C * r ^ 3 := by
    intro r hr j
    obtain ⟨-, -, -, -, e20, e21, -, -⟩ := eulerBasis_one_apply r
    have := (abs_apply_le_norm (u₂ r - eulerBasis 1 2 r) j).trans (hb r hr)
    rw [PiLp.sub_apply] at this
    fin_cases j
    · simpa [e20] using this
    · simpa [e21] using this
  have hlim : Tendsto (fun r : ℝ ↦ 2 * r + 2 * |C| * r ^ 3) (𝓝[>] 0) (𝓝 0) := by
    have : Continuous fun r : ℝ ↦ 2 * r + 2 * |C| * r ^ 3 := by fun_prop
    simpa using (this.tendsto' 0 _ (by simp)).mono_left nhdsWithin_le_nhds
  have hsmall : Tendsto (fun r : ℝ ↦ |C| * r ^ 2) (𝓝[>] 0) (𝓝 0) := by
    have : Continuous fun r : ℝ ↦ |C| * r ^ 2 := by fun_prop
    simpa using (this.tendsto' 0 _ (by simp)).mono_left nhdsWithin_le_nhds
  constructor
  · refine squeeze_zero_norm' ?_ hlim
    filter_upwards [Ioc_mem_nhdsGT hδ.1] with r hr
    have hr0 := hr.1
    refine (norm_le_abs_add_abs _).trans ?_
    have h0 := abs_le_of_abs_sub_le (hcomp r hr 0)
    have h1 := abs_le_of_abs_sub_le (hcomp r hr 1)
    rw [abs_of_pos hr0] at h0 h1
    have : C * r ^ 3 ≤ |C| * r ^ 3 := mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity)
    linarith
  · filter_upwards [Ioc_mem_nhdsGT hδ.1, hsmall.eventually (gt_mem_nhds one_pos)] with r hr hC
    have hr0 := hr.1
    have h3 : C * r ^ 3 < r := by
      have : C * r ^ 3 ≤ |C| * r ^ 2 * r := by
        rw [mul_assoc, ← pow_succ]
        exact mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity)
      have : |C| * r ^ 2 * r < 1 * r := mul_lt_mul_of_pos_right hC hr0
      linarith
    have h0 := hcomp r hr 0
    have h1 := hcomp r hr 1
    rw [abs_le] at h0 h1
    exact ⟨by linarith, by linarith⟩

/-! ### At infinity -/

/-- Copied from T3, where it is private. -/
private theorem tendsto_rpow_neg_half_mul_exp :
    Tendsto (fun r : ℝ ↦ r ^ (-(1 / 2 : ℝ)) * exp (√2 * r)) atTop atTop := by
  refine (tendsto_exp_mul_div_rpow_atTop (1 / 2) √2 (by positivity)).congr' ?_
  filter_upwards [eventually_gt_atTop 0] with r hr
  rw [Real.rpow_neg hr.le]
  ring

/-- A component bounded by `p E + C q E` with `0 ≤ p, q ≤ 1` is at most `(1 + |C|) E`. -/
private theorem abs_le_of_envelope {x p q C E : ℝ} (h : |x - p * E| ≤ C * (q * E)) (hp0 : 0 ≤ p)
    (hp1 : p ≤ 1) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hE : 0 ≤ E) : |x| ≤ (1 + |C|) * E := by
  have h1 := abs_le_of_abs_sub_le h
  rw [abs_of_nonneg (mul_nonneg hp0 hE)] at h1
  have h2 : p * E ≤ E := mul_le_of_le_one_left hE hp1
  have h3 : C * (q * E) ≤ |C| * E :=
    mul_le_abs_mul (mul_nonneg hq0 hE) (mul_le_of_le_one_left hE hq1)
  linarith

/-- **Bounded at `∞` implies decaying at `∞`.** A solution of (3.9) bounded at `∞` has no component
on the two growing columns of T3's basis, so it tends to `0` there. -/
theorem IsVortexProfile.modeOne_tendsto_atTop_of_isBigO_one (hw : IsVortexProfile w)
    (hv : IsModeSolution w 1 1 (Ioi 0) 0 v v') (hinf : v =O[atTop] fun _ ↦ (1 : ℝ)) :
    Tendsto v atTop (𝓝 0) := by
  obtain ⟨U, U', -, hU0, -, ⟨R₀, hR₀, C, hb⟩, -, hspan⟩ := hw.exists_modeOne_infinity_basis
  obtain ⟨Cz, hCz, hz⟩ := hw.exists_norm_translationSol_le
  obtain ⟨d, hd, -⟩ := hspan v v' hv
  obtain ⟨M, hM⟩ := hinf.bound
  have hvec : ∀ r, 0 < r → v r = d 0 • translationSol w r + d 1 • U 1 r + d 2 • U 2 r +
      d 3 • U 3 r := by
    intro r hr
    have := hd (show r ∈ Ioi 0 from hr)
    simpa [Finset.sum_apply, Fin.sum_univ_four, hU0] using this
  have hcomp : ∀ r, 0 < r → ∀ j : Fin 2, v r j = d 0 * translationSol w r j + d 1 * U 1 r j +
      d 2 * U 2 r j + d 3 * U 3 r j := by
    intro r hr j
    rw [hvec r hr]
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  -- the large-`r` filter
  have hev : ∀ᶠ r in atTop, R₀ ≤ r ∧ 2 * |C| + 1 ≤ r ∧ |v r 0| ≤ M ∧ |v r 1| ≤ M := by
    filter_upwards [eventually_ge_atTop R₀, eventually_ge_atTop (2 * |C| + 1), hM] with r h1 h2 h3
    rw [norm_one, mul_one] at h3
    exact ⟨h1, h2, (abs_apply_le_norm _ 0).trans h3, (abs_apply_le_norm _ 1).trans h3⟩
  -- pointwise bounds for large `r`
  have bnd : ∀ r, R₀ ≤ r → 2 * |C| + 1 ≤ r →
      (∀ j : Fin 2, |translationSol w r j| ≤ Cz) ∧ |U 1 r 1| ≤ 1 + |C| ∧
      (∀ j : Fin 2, |U 3 r j| ≤ (1 + |C|) * exp (-(√2 * r))) ∧
      r ^ (-(1 / 2 : ℝ)) * exp (√2 * r) / 2 ≤ |U 2 r 1| ∧ r / 2 ≤ |U 1 r 0| := by
    intro r hrR hrC
    have hr1 : 1 ≤ r := by linarith
    have hr0 : 0 < r := by linarith
    have rp : ∀ a : ℝ, 0 ≤ a → r ^ (-a) ≤ 1 := fun a ha ↦
      Real.rpow_le_one_of_one_le_of_nonpos hr1 (by linarith)
    obtain ⟨⟨a1, a2, -, -⟩, ⟨-, b2, -, -⟩, ⟨d1, d2, -, -⟩⟩ := hb r hrR
    have hE : 0 ≤ exp (-(√2 * r)) := (exp_pos _).le
    refine ⟨fun j ↦ ?_, ?_, fun j ↦ ?_, ?_, ?_⟩
    · refine (abs_apply_le_norm _ j).trans ((hz r hr0).1.trans ?_)
      exact div_le_self hCz hr1
    · have h := abs_le_of_abs_sub_le (a := U 1 r 1) (b := -r⁻¹) (e := C * log r / r ^ 3)
        (by rw [sub_neg_eq_add]; exact a2)
      rw [abs_neg, abs_of_pos (inv_pos.2 hr0)] at h
      have h1 : r⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hr1
      have h2 : log r / r ^ 3 ≤ 1 := by
        rw [div_le_one (by positivity)]
        have : r ^ 1 ≤ r ^ 3 := pow_le_pow_right₀ hr1 (by norm_num)
        linarith [ModeOneInfinity.log_le_self' hr0, pow_one r]
      have h3 : C * log r / r ^ 3 ≤ |C| := by
        rw [mul_div_assoc]
        simpa using mul_le_abs_mul (C := C)
          (div_nonneg (Real.log_nonneg hr1) (by positivity)) h2
      linarith
    · fin_cases j
      · exact abs_le_of_envelope d1 (by positivity) (rp _ (by norm_num)) (by positivity)
          (rp _ (by norm_num)) hE
      · exact abs_le_of_envelope d2 (by positivity) (rp _ (by norm_num)) (by positivity)
          (rp _ (by norm_num)) hE
    · have h := abs_ge_of_abs_sub_le b2
      have hX : 0 < r ^ (-(1 / 2 : ℝ)) * exp (√2 * r) := by positivity
      rw [abs_of_pos hX] at h
      have e : r ^ (-(3 / 2 : ℝ)) * exp (√2 * r) = r⁻¹ * (r ^ (-(1 / 2 : ℝ)) * exp (√2 * r)) := by
        rw [← ModeOneInfinity.rpow_neg_one' r, ← mul_assoc,
          ModeOneInfinity.rpow_mul_rpow_of_add hr0
            (show (-1 : ℝ) + -(1 / 2) = -(3 / 2) by norm_num)]
      rw [e] at h
      have h1 : C * r⁻¹ ≤ 1 / 2 := by
        have : C * r⁻¹ ≤ |C| * r⁻¹ :=
          mul_le_mul_of_nonneg_right (le_abs_self _) (inv_pos.2 hr0).le
        have : |C| * r⁻¹ ≤ 1 / 2 := by
          rw [← div_eq_mul_inv, div_le_iff₀ hr0]; linarith
        linarith
      nlinarith
    · have h := abs_ge_of_abs_sub_le a1
      rw [abs_of_pos hr0] at h
      have h2 : log r / r ≤ 1 := by
        rw [div_le_one hr0]; exact ModeOneInfinity.log_le_self' hr0
      have h3 : C * log r / r ≤ |C| := by
        rw [mul_div_assoc]
        simpa using mul_le_abs_mul (C := C) (div_nonneg (Real.log_nonneg hr1) hr0.le) h2
      linarith
  -- the coefficient of the exponentially growing column vanishes
  have hd2 : d 2 = 0 := by
    refine eq_zero_of_eventually_le tendsto_rpow_neg_half_mul_exp
      (M := 2 * (M + |d 0| * Cz + |d 1| * (1 + |C|) + |d 3| * (1 + |C|))) ?_
    filter_upwards [hev] with r hk
    obtain ⟨hrR, hrC, -, hv1⟩ := hk
    have hr0 : 0 < r := by linarith
    obtain ⟨bz, b11, b3, g21, -⟩ := bnd r hrR hrC
    have hE1 : exp (-(√2 * r)) ≤ 1 := exp_le_one_iff.2 (by
      have := Real.sqrt_nonneg 2; nlinarith)
    have b31 : |U 3 r 1| ≤ 1 + |C| := (b3 1).trans (by
      have := abs_nonneg C; nlinarith)
    have e : d 2 * U 2 r 1 = v r 1 - d 0 * translationSol w r 1 - d 1 * U 1 r 1 -
        d 3 * U 3 r 1 := by rw [hcomp r hr0 1]; ring
    have hab : |d 2| * |U 2 r 1| ≤ M + |d 0| * Cz + |d 1| * (1 + |C|) + |d 3| * (1 + |C|) := by
      rw [← abs_mul, e]
      have s1 := abs_sub (v r 1 - d 0 * translationSol w r 1 - d 1 * U 1 r 1) (d 3 * U 3 r 1)
      have s2 := abs_sub (v r 1 - d 0 * translationSol w r 1) (d 1 * U 1 r 1)
      have s3 := abs_sub (v r 1) (d 0 * translationSol w r 1)
      rw [abs_mul] at s1 s2 s3
      have := mul_le_mul_of_nonneg_left (bz 1) (abs_nonneg (d 0))
      have := mul_le_mul_of_nonneg_left b11 (abs_nonneg (d 1))
      have := mul_le_mul_of_nonneg_left b31 (abs_nonneg (d 3))
      linarith
    have := mul_le_mul_of_nonneg_left g21 (abs_nonneg (d 2))
    linarith
  -- the coefficient of the algebraically growing column vanishes
  have hd1 : d 1 = 0 := by
    refine eq_zero_of_eventually_le tendsto_id
      (M := 2 * (M + |d 0| * Cz + |d 3| * (1 + |C|))) ?_
    filter_upwards [hev] with r hk
    obtain ⟨hrR, hrC, hv0, -⟩ := hk
    have hr0 : 0 < r := by linarith
    obtain ⟨bz, -, b3, -, g10⟩ := bnd r hrR hrC
    have hE1 : exp (-(√2 * r)) ≤ 1 := exp_le_one_iff.2 (by
      have := Real.sqrt_nonneg 2; nlinarith)
    have b30 : |U 3 r 0| ≤ 1 + |C| := (b3 0).trans (by
      have := abs_nonneg C; nlinarith)
    have e : d 1 * U 1 r 0 = v r 0 - d 0 * translationSol w r 0 - d 3 * U 3 r 0 := by
      rw [hcomp r hr0 0, hd2]; ring
    have hab : |d 1| * |U 1 r 0| ≤ M + |d 0| * Cz + |d 3| * (1 + |C|) := by
      rw [← abs_mul, e]
      have s1 := abs_sub (v r 0 - d 0 * translationSol w r 0) (d 3 * U 3 r 0)
      have s2 := abs_sub (v r 0) (d 0 * translationSol w r 0)
      rw [abs_mul] at s1 s2
      have := mul_le_mul_of_nonneg_left (bz 0) (abs_nonneg (d 0))
      have := mul_le_mul_of_nonneg_left b30 (abs_nonneg (d 3))
      linarith
    have := mul_le_mul_of_nonneg_left g10 (abs_nonneg (d 1))
    simp only [id]
    linarith
  -- what is left decays
  have hlim : Tendsto (fun r ↦ |d 0| * Cz * r⁻¹ + |d 3| * (2 * (1 + |C|)) * exp (-(√2 * r)))
      atTop (𝓝 0) := by
    have hexp : Tendsto (fun r : ℝ ↦ exp (-(√2 * r))) atTop (𝓝 0) :=
      tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop (by positivity))
    simpa using (tendsto_inv_atTop_zero.const_mul (|d 0| * Cz)).add
      (hexp.const_mul (|d 3| * (2 * (1 + |C|))))
  refine squeeze_zero_norm' ?_ hlim
  filter_upwards [hev] with r hk
  obtain ⟨hrR, hrC, -, -⟩ := hk
  have hr0 : 0 < r := by linarith
  obtain ⟨-, -, b3, -, -⟩ := bnd r hrR hrC
  rw [hvec r hr0, hd1, hd2, zero_smul, zero_smul, add_zero, add_zero]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
  have h1 : ‖translationSol w r‖ ≤ Cz * r⁻¹ := by
    rw [← div_eq_mul_inv]; exact (hz r hr0).1
  have h2 : ‖U 3 r‖ ≤ 2 * (1 + |C|) * exp (-(√2 * r)) :=
    (norm_le_abs_add_abs _).trans (by linarith [b3 0, b3 1])
  have := mul_le_mul_of_nonneg_left h1 (abs_nonneg (d 0))
  have := mul_le_mul_of_nonneg_left h2 (abs_nonneg (d 3))
  linarith

/-! ### The kernel -/

/-- `z₁₁` is `O(r⁻¹)` at `0⁺` and bounded at `∞` (T1's envelope). -/
private theorem translationSol_isBigO (hw : IsVortexProfile w) :
    (translationSol w =O[𝓝[>] 0] fun r ↦ r⁻¹) ∧ translationSol w =O[atTop] fun _ ↦ (1 : ℝ) := by
  obtain ⟨Cz, hCz, hz⟩ := hw.exists_norm_translationSol_le
  constructor
  · refine IsBigO.of_bound Cz ?_
    filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r)
    rw [Real.norm_eq_abs, abs_of_pos (inv_pos.2 hr), ← div_eq_mul_inv]
    exact (hz r hr).1
  · refine IsBigO.of_bound Cz ?_
    filter_upwards [eventually_ge_atTop 1] with r hr
    rw [norm_one, mul_one]
    exact (hz r (by linarith)).1.trans (div_le_self hCz hr)

/-- **Paper Lemma 3.3** (blueprint T4): a solution of the homogeneous mode-one system of type 1
that is `O(r⁻¹)` at `0` and bounded at `∞` is a multiple of the translation solution `z₁₁`, with
its derivative. -/
theorem IsVortexProfile.mode_one_kernel (hw : IsVortexProfile w)
    (hv : IsModeSolution w 1 1 (Ioi 0) 0 v v') (h0 : v =O[𝓝[>] 0] fun r ↦ r⁻¹)
    (hinf : v =O[atTop] fun _ ↦ (1 : ℝ)) :
    ∃ a : ℝ, EqOn v (a • translationSol w) (Ioi 0) ∧
      EqOn v' (a • translationSolDeriv w) (Ioi 0) := by
  obtain ⟨u, u', hu, ⟨δ, hδ, C, hb⟩, -, hspan⟩ := hw.exists_modeOne_origin_basis
  have hb' : ∀ r ∈ Ioc 0 δ, ‖u 0 r - eulerBasis 1 0 r‖ ≤ C * r ∧
      ‖u 1 r - eulerBasis 1 1 r‖ ≤ C * r * |log r| ∧ ‖u 2 r - eulerBasis 1 2 r‖ ≤ C * r ^ 3 ∧
      ‖u 3 r - eulerBasis 1 3 r‖ ≤ C / r := fun r hr ↦
    ⟨(hb r hr).1.1, (hb r hr).2.1.1, (hb r hr).2.2.1.1, (hb r hr).2.2.2.1⟩
  -- solutions `O(r⁻¹)` at `0` lie in the span of `u 0` and `u 2`
  have key : ∀ {y y' : ℝ → ℝ²}, IsModeSolution w 1 1 (Ioi 0) 0 y y' →
      (y =O[𝓝[>] 0] fun r ↦ r⁻¹) → ∃ c₀ c₂ : ℝ, EqOn y (c₀ • u 0 + c₂ • u 2) (Ioi 0) := by
    intro y y' hy hy0
    obtain ⟨c, hc, -⟩ := hspan y y' hy
    have hc' : ∀ r ∈ Ioi (0 : ℝ), y r = ∑ i, c i • u i r := fun r hr ↦ by
      rw [hc hr, Finset.sum_apply]; rfl
    have hO : (fun r ↦ ∑ i, c i • u i r) =O[𝓝[>] 0] fun r ↦ r⁻¹ :=
      hy0.congr' (eventually_mem_nhdsWithin.mono hc') EventuallyEq.rfl
    obtain ⟨h1, h3⟩ := origin_coeff hδ hb' hO
    refine ⟨c 0, c 2, fun r hr ↦ ?_⟩
    rw [hc' r hr]
    simp [Fin.sum_univ_four, h1, h3]
  obtain ⟨hz0, hzinf⟩ := translationSol_isBigO hw
  obtain ⟨c₀, c₂, hvc⟩ := key hv h0
  obtain ⟨e₀, e₂, hze⟩ := key hw.isModeSolution_translationSol hz0
  obtain ⟨hu2lim, hu2pos⟩ := regular_column hδ fun r hr ↦ (hb' r hr).2.2.1
  -- `z₁₁` has a nonzero `u 0` component
  have he₀ : e₀ ≠ 0 := by
    intro he
    have hlim : Tendsto (translationSol w) (𝓝[>] 0) (𝓝 0) := by
      have : Tendsto (fun r ↦ e₂ • u 2 r) (𝓝[>] 0) (𝓝 0) := by
        simpa using hu2lim.const_smul e₂
      refine this.congr' (eventually_mem_nhdsWithin.mono fun r hr ↦ ?_)
      rw [hze hr, he]
      simp
    have h := tendsto_component hlim 0
    simp only [translationSol_apply_zero] at h
    exact not_tendsto_nhds_of_tendsto_atTop tendsto_inv_nhdsGT_zero 0 h
  set a := c₀ / e₀ with ha
  set b := c₂ - a * e₂ with hbdef
  have hvab : EqOn v (a • translationSol w + b • u 2) (Ioi 0) := by
    intro r hr
    rw [hvc hr]
    have hz := hze hr
    simp only [Pi.add_apply, Pi.smul_apply] at hz ⊢
    rw [hz, smul_add, smul_smul, smul_smul, add_assoc, ← add_smul, hbdef, ha]
    congr 1
    · rw [div_mul_cancel₀ _ he₀]
    · congr 1; ring
  -- the `u 2` component vanishes
  have hb0 : b = 0 := by
    by_contra hb0
    have hu2inf : u 2 =O[atTop] fun _ ↦ (1 : ℝ) := by
      refine ((hinf.sub (hzinf.const_smul_left a)).const_smul_left b⁻¹).congr'
        ?_ EventuallyEq.rfl
      filter_upwards [eventually_gt_atTop 0] with r hr
      show b⁻¹ • (v r - a • translationSol w r) = u 2 r
      rw [hvab (show r ∈ Ioi 0 from hr)]
      simp only [Pi.smul_apply, Pi.add_apply, add_sub_cancel_left, smul_smul,
        inv_mul_cancel₀ hb0, one_smul]
    exact (hu 2).false_of_tendsto_zero_of_pos le_rfl hu2lim
      (hw.modeOne_tendsto_atTop_of_isBigO_one (hu 2) hu2inf) (Or.inl hu2pos)
  have hva : EqOn v (a • translationSol w) (Ioi 0) := by
    intro r hr
    rw [hvab hr, hb0, zero_smul, add_zero]
  refine ⟨a, hva, fun r hr ↦ ?_⟩
  have hev : v =ᶠ[𝓝 r] a • translationSol w := eventually_of_mem (Ioi_mem_nhds hr) hva
  have h2 : HasDerivAt (a • translationSol w) (a • translationSolDeriv w r) r :=
    (hw.isModeSolution_translationSol r hr).1.const_smul a
  exact (hv r hr).1.unique (h2.congr_of_eventuallyEq hev)

/-- A solution of the homogeneous mode-one system of type 1 that tends to `0` at `0` and is
bounded at `∞` is zero (blueprint T4; in particular the regular column `r(1,1) + O(r³)` of the
origin basis is unbounded at `∞`). -/
theorem IsVortexProfile.modeOne_eqOn_zero_of_tendsto_zero (hw : IsVortexProfile w)
    (hv : IsModeSolution w 1 1 (Ioi 0) 0 v v') (h0 : Tendsto v (𝓝[>] 0) (𝓝 0))
    (hinf : v =O[atTop] fun _ ↦ (1 : ℝ)) :
    EqOn v 0 (Ioi 0) ∧ EqOn v' 0 (Ioi 0) := by
  have h1 : (fun _ ↦ (1 : ℝ)) =O[𝓝[>] (0 : ℝ)] fun r ↦ r⁻¹ := by
    refine IsBigO.of_bound 1 ?_
    filter_upwards [Ioc_mem_nhdsGT one_pos] with r hr
    rw [norm_one, one_mul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hr.1)]
    exact (small_facts hr.1 hr.2).1
  obtain ⟨a, ha, ha'⟩ := IsVortexProfile.mode_one_kernel hw hv (h0.isBigO_one ℝ |>.trans h1) hinf
  have ha0 : a = 0 := by
    refine eq_zero_of_eventually_le tendsto_inv_nhdsGT_zero (M := 1) ?_
    have hlim := tendsto_component h0 0
    filter_upwards [self_mem_nhdsWithin, hlim.eventually (Iio_mem_nhds one_pos),
      hlim.eventually (Ioi_mem_nhds (neg_lt_zero.2 one_pos))] with r (hr : 0 < r) h1 h2
    have e : v r 0 = a * r⁻¹ := by rw [ha hr]; simp
    rw [e] at h1 h2
    rw [← abs_of_pos (inv_pos.2 hr), ← abs_mul, abs_le]
    exact ⟨le_of_lt h2, le_of_lt h1⟩
  constructor
  · intro r hr; rw [ha hr, ha0]; simp
  · intro r hr; rw [ha' hr, ha0]; simp

/-- A solution of the homogeneous mode-one system of type 1 that is `O(r⁻¹)` at `0` and `O(r⁻²)`
at `∞` is zero (blueprint T4; in particular the decaying exponential column of the infinity basis
is not `O(r⁻¹)` at `0`). -/
theorem IsVortexProfile.modeOne_eqOn_zero_of_isBigO_inv_sq (hw : IsVortexProfile w)
    (hv : IsModeSolution w 1 1 (Ioi 0) 0 v v') (h0 : v =O[𝓝[>] 0] fun r ↦ r⁻¹)
    (hinf : v =O[atTop] fun r ↦ (r ^ 2)⁻¹) :
    EqOn v 0 (Ioi 0) ∧ EqOn v' 0 (Ioi 0) := by
  have h1 : (fun r : ℝ ↦ (r ^ 2)⁻¹) =O[atTop] fun _ ↦ (1 : ℝ) := by
    refine IsBigO.of_bound 1 ?_
    filter_upwards [eventually_ge_atTop 1] with r hr
    rw [norm_one, one_mul, Real.norm_eq_abs, abs_of_pos (by positivity)]
    exact inv_le_one_of_one_le₀ (one_le_pow₀ hr)
  obtain ⟨a, ha, ha'⟩ := IsVortexProfile.mode_one_kernel hw hv h0 (hinf.trans h1)
  have ha0 : a = 0 := by
    obtain ⟨M, hM⟩ := hinf.bound
    refine eq_zero_of_eventually_le tendsto_id (M := M) ?_
    filter_upwards [eventually_gt_atTop 0, hM] with r hr hb
    have e : v r 0 = a * r⁻¹ := by rw [ha (show r ∈ Ioi 0 from hr)]; simp
    have h := (abs_apply_le_norm _ 0).trans hb
    rw [e, abs_mul, abs_of_pos (inv_pos.2 hr), Real.norm_eq_abs,
      abs_of_pos (by positivity : (0 : ℝ) < (r ^ 2)⁻¹)] at h
    have h2 := mul_le_mul_of_nonneg_right h (by positivity : (0 : ℝ) ≤ r ^ 2)
    have l1 : |a| * r⁻¹ * r ^ 2 = |a| * r := by field_simp
    have l2 : M * (r ^ 2)⁻¹ * r ^ 2 = M := by field_simp
    rw [l1, l2] at h2
    simpa using h2
  constructor
  · intro r hr; rw [ha hr, ha0]; simp
  · intro r hr; rw [ha' hr, ha0]; simp

end GLSolvability
