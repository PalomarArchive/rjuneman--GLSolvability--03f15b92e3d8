/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GLSolvability.Infra.HigherModes.BasisWeights
public import GLSolvability.Infra.ModeSystem.Positivity

/-!
# Coefficients of the matched higher-mode basis

Node H4 of `BLUEPRINT.md` (Proposition 4.4 of the paper).

* `d22_ne_zero`: the regular origin column `u₂ = r^k(1,1) + O(r^{k+2})` (H1) has a nonzero
  component on the growing exponential column of H2 (K5 makes `u₂` positive, so its `r^k` and
  `−k r^{k−2}` growth cancel, and then H3 forbids a bounded `u₂`).
* `e3_ne_zero`: the decaying exponential column `U₃` (H2) has a nonzero `r^{−k−2}(1,1)` component at
  `0` (K5 makes `U₃` positive, so its `r^{−k}(1, −1)` part vanishes, and then H3 forbids
  `U₃ = O(r^{k−2})`).
* `coeff1_ne_zero`: `u₁ − μ u₂` with no growing exponential part has a nonzero `r^k` component at
  `∞` (else it is bounded, `O(r^{k−2})` at `0`, hence zero by H3, against H1's independence).

## Main results

* `regular_column`
* `d22_ne_zero`
* `e3_ne_zero`
* `coeff1_ne_zero`
-/

@[expose] public section

open Set Filter Topology Asymptotics Real

namespace GLSolvability.HigherModeBasis

open ModeOneBasis

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

variable {w : ℝ → ℝ}

/-- The regular column tends to `0` at `0⁺` with positive components near `0`. -/
theorem regular_column {k : ℕ} (hk : 2 ≤ k) {u₂ : ℝ → ℝ²}
    (h : u₂ =O[𝓝[>] 0] fun r ↦ r ^ (k : ℤ))
    (hr : (fun r ↦ u₂ r - eulerBasis k 2 r) =O[𝓝[>] 0] fun r ↦ r ^ ((k : ℤ) + 2)) :
    Tendsto u₂ (𝓝[>] 0) (𝓝 0) ∧ ∀ᶠ r in 𝓝[>] 0, 0 < u₂ r 0 ∧ 0 < u₂ r 1 := by
  have hpos : ∀ᶠ r in 𝓝[>] (0 : ℝ), 0 < r ^ (k : ℤ) := by
    filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r)
    exact zpow_pos hr _
  refine ⟨h.trans_tendsto (v_zpow_tendsto (by omega)), ?_⟩
  have comp : ∀ j : Fin 2, ∀ᶠ r in 𝓝[>] 0, 0 < u₂ r j := fun j ↦
    eventually_pos_of_isLittleO ((isBigO_apply hr j).trans_isLittleO (v_zpow_isLittleO (by omega)))
      hpos (Eventually.of_forall fun r ↦ by
        obtain ⟨-, -, a, b⟩ := eulerBasis_apply (k := k) r
        fin_cases j
        · simp [a]
        · simp [b])
  exact (comp 0).and (comp 1)

/-- Exponentially decaying components are bounded at `∞`. -/
private theorem w_Gm_one (p : ℝ) :
    (fun r : ℝ ↦ r ^ p * exp (-(√2 * r))) =O[atTop] fun _ ↦ (1 : ℝ) :=
  (w_Gm_zpow p 0).trans (w_zpow_one le_rfl)

/-- **`d₂₂ ≠ 0`.** The regular origin column has a nonzero component on the growing exponential
column of H2. -/
theorem d22_ne_zero (hw : IsVortexProfile w) {k : ℕ} (hk : 2 ≤ k) {u₂ u₂' : ℝ → ℝ²}
    {U : Fin 4 → ℝ → ℝ²} {d : Fin 4 → ℝ} (hu₂ : IsModeSolution w k 1 (Ioi 0) 0 u₂ u₂')
    (O2 : u₂ =O[𝓝[>] 0] fun r ↦ r ^ (k : ℤ))
    (hlim : Tendsto u₂ (𝓝[>] 0) (𝓝 0)) (hpos : ∀ᶠ r in 𝓝[>] 0, 0 < u₂ r 0 ∧ 0 < u₂ r 1)
    (hd : EqOn u₂ (∑ j, d j • U j) (Ioi 0))
    (A00 : (fun r ↦ U 0 r 0) =O[atTop] fun r ↦ r ^ (-(k : ℤ)))
    (A01 : (fun r ↦ U 0 r 1) =O[atTop] fun r ↦ r ^ (-(k : ℤ) - 2))
    (S0 : (fun r ↦ U 1 r 0 - r ^ (k : ℤ)) =O[atTop] fun r ↦ r ^ ((k : ℤ) - 2))
    (S1 : (fun r ↦ U 1 r 1 - -(k * r ^ ((k : ℤ) - 2))) =O[atTop] fun r ↦ r ^ ((k : ℤ) - 4))
    (A30 : (fun r ↦ U 3 r 0) =O[atTop] fun r ↦ r ^ (-(5 / 2 : ℝ)) * exp (-(√2 * r)))
    (A31 : (fun r ↦ U 3 r 1) =O[atTop] fun r ↦ r ^ (-(1 / 2 : ℝ)) * exp (-(√2 * r))) :
    d 2 ≠ 0 := by
  intro hd2
  have hk0 : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  have hall : ∀ r, 0 < r → 0 < u₂ r 0 ∧ 0 < u₂ r 1 := fun r hr ↦
    hu₂.pos_of_tendsto_nhdsGT_zero (by omega) hlim hpos hr
  have hcomp : ∀ r, 0 < r → ∀ j, u₂ r j = d 0 * U 0 r j + d 1 * U 1 r j + d 3 * U 3 r j := by
    intro r hr j
    rw [hd (show r ∈ Ioi 0 from hr), sum_four_apply, hd2]
    ring
  -- the `r^k` growth of the first component and the `−k r^{k−2}` growth of the second cancel
  have h1 : 0 ≤ d 1 := by
    refine nonneg_of_isLittleO (l := atTop) (f := fun r ↦ u₂ r 0) (g := fun r ↦ r ^ (k : ℤ))
      (ρ := fun r ↦ d 0 * U 0 r 0 + d 1 * (U 1 r 0 - r ^ (k : ℤ)) + d 3 * U 3 r 0) ?_ ?_ ?_ ?_
    · exact (((A00.trans_isLittleO (w_zpow_isLittleO (by omega))).const_mul_left _).add
        ((S0.trans_isLittleO (w_zpow_isLittleO (by omega))).const_mul_left _)).add
        (((A30.trans (w_Gm_zpow _ 0)).trans_isLittleO (w_zpow_isLittleO (by omega))).const_mul_left
          _)
    · filter_upwards [eventually_gt_atTop 0] with r hr
      exact zpow_pos hr _
    · filter_upwards [eventually_gt_atTop 0] with r hr
      rw [hcomp r hr]; ring
    · filter_upwards [eventually_gt_atTop 0] with r hr
      exact (hall r hr).1
  have h2 : 0 ≤ -(k * d 1) := by
    refine nonneg_of_isLittleO (l := atTop) (f := fun r ↦ u₂ r 1) (g := fun r ↦ r ^ ((k : ℤ) - 2))
      (ρ := fun r ↦ d 0 * U 0 r 1 + d 1 * (U 1 r 1 - -(k * r ^ ((k : ℤ) - 2))) + d 3 * U 3 r 1)
      ?_ ?_ ?_ ?_
    · exact (((A01.trans_isLittleO (w_zpow_isLittleO (by omega))).const_mul_left _).add
        ((S1.trans_isLittleO (w_zpow_isLittleO (by omega))).const_mul_left _)).add
        (((A31.trans (w_Gm_zpow _ ((k : ℤ) - 3))).trans_isLittleO
          (w_zpow_isLittleO (by omega))).const_mul_left _)
    · filter_upwards [eventually_gt_atTop 0] with r hr
      exact zpow_pos hr _
    · filter_upwards [eventually_gt_atTop 0] with r hr
      rw [hcomp r hr]; ring
    · filter_upwards [eventually_gt_atTop 0] with r hr
      exact (hall r hr).2
  have hd1 : d 1 = 0 := by nlinarith
  -- so `u₂` is bounded at `∞`, against H3
  have hbdd : u₂ =O[atTop] fun _ ↦ (1 : ℝ) := by
    have hj : ∀ j : Fin 2, (fun r ↦ U 0 r j) =O[atTop] (fun _ ↦ (1 : ℝ)) →
        (fun r ↦ U 3 r j) =O[atTop] (fun _ ↦ (1 : ℝ)) →
        (fun r ↦ u₂ r j) =O[atTop] fun _ ↦ (1 : ℝ) := by
      intro j h0 h3
      refine ((h0.const_mul_left (d 0)).add (h3.const_mul_left (d 3))).congr' ?_
        EventuallyEq.rfl
      filter_upwards [eventually_gt_atTop 0] with r hr
      rw [hcomp r hr, hd1]; ring
    exact isBigO_of_apply (hj 0 (A00.trans (w_zpow_one (by omega))) (A30.trans (w_Gm_one _)))
      (hj 1 (A01.trans (w_zpow_one (by omega))) (A31.trans (w_Gm_one _)))
  have h0 := (hw.higher_mode_kernel_trivial hk hu₂ (O2.trans (v_zpow_inv (by omega))) hbdd).1
  have := (hall 1 one_pos).1
  rw [h0 (mem_Ioi.2 one_pos)] at this
  simp at this

/-- **`e₃ ≠ 0`.** The decaying exponential column has a nonzero `r^{−k−2}(1,1)` component at
`0`. -/
theorem e3_ne_zero (hw : IsVortexProfile w) {k : ℕ} (hk : 2 ≤ k) {u : Fin 4 → ℝ → ℝ²}
    {U₃ U₃' : ℝ → ℝ²} {e : Fin 4 → ℝ} (hU₃ : IsModeSolution w k 1 (Ioi 0) 0 U₃ U₃')
    (he : EqOn U₃ (∑ i, e i • u i) (Ioi 0))
    (B0 : (fun r ↦ U₃ r 0) =O[atTop] fun r ↦ r ^ (-(5 / 2 : ℝ)) * exp (-(√2 * r)))
    (B1 : (fun r ↦ U₃ r 1) =O[atTop] fun r ↦ r ^ (-(1 / 2 : ℝ)) * exp (-(√2 * r)))
    (P0 : (fun r ↦ U₃ r 0 - k * (r ^ (-(5 / 2 : ℝ)) * exp (-(√2 * r)))) =o[atTop]
      fun r ↦ r ^ (-(5 / 2 : ℝ)) * exp (-(√2 * r)))
    (P1 : (fun r ↦ U₃ r 1 - r ^ (-(1 / 2 : ℝ)) * exp (-(√2 * r))) =o[atTop]
      fun r ↦ r ^ (-(1 / 2 : ℝ)) * exp (-(√2 * r)))
    (O1 : u 1 =O[𝓝[>] 0] fun r ↦ r ^ ((k : ℤ) - 2)) (O2 : u 2 =O[𝓝[>] 0] fun r ↦ r ^ (k : ℤ))
    (R0 : (fun r ↦ u 0 r - eulerBasis k 0 r) =O[𝓝[>] 0] fun r ↦ r ^ (1 - (k : ℤ))) :
    e 3 ≠ 0 := by
  intro he3
  have hk0 : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  have hinv : (fun r : ℝ ↦ r ^ (-1 : ℤ)) = fun r ↦ r⁻¹ := funext zpow_neg_one
  have hdec : U₃ =O[atTop] fun r : ℝ ↦ r ^ (-1 : ℤ) :=
    isBigO_of_apply (B0.trans (w_Gm_zpow _ _)) (B1.trans (w_Gm_zpow _ _))
  have hlim : Tendsto U₃ atTop (𝓝 0) :=
    hdec.trans_tendsto (by rw [hinv]; exact tendsto_inv_atTop_zero)
  have hbdd : U₃ =O[atTop] fun _ ↦ (1 : ℝ) := hdec.trans (w_zpow_one (by norm_num))
  -- `U₃` is positive near `∞`, hence everywhere (K5)
  have hposinf : ∀ᶠ r in atTop, 0 < U₃ r 0 ∧ 0 < U₃ r 1 := by
    have g5 : ∀ᶠ r in atTop, 0 < k * (r ^ (-(5 / 2 : ℝ)) * exp (-(√2 * r))) := by
      filter_upwards [eventually_gt_atTop 0] with r hr; positivity
    have g1 : ∀ᶠ r in atTop, 0 < r ^ (-(1 / 2 : ℝ)) * exp (-(√2 * r)) := by
      filter_upwards [eventually_gt_atTop 0] with r hr; positivity
    exact (eventually_pos_of_isLittleO (P0.const_mul_right hk0.ne') g5
      (Eventually.of_forall fun r ↦ by ring)).and
      (eventually_pos_of_isLittleO P1 g1 (Eventually.of_forall fun r ↦ by ring))
  have hall : ∀ r, 0 < r → 0 < U₃ r 0 ∧ 0 < U₃ r 1 := fun r hr ↦
    hU₃.pos_of_tendsto_atTop (by omega) hlim hposinf hr
  have hcomp : ∀ r, 0 < r → ∀ j, U₃ r j = e 0 * u 0 r j + e 1 * u 1 r j + e 2 * u 2 r j := by
    intro r hr j
    rw [he (show r ∈ Ioi 0 from hr), sum_four_apply, he3]
    ring
  -- the `r^{−k}(1, −1)` part vanishes (components of opposite signs otherwise)
  have hg : ∀ᶠ r in 𝓝[>] (0 : ℝ), 0 < r ^ (-(k : ℤ)) := by
    filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r)
    exact zpow_pos hr _
  have hρ : ∀ j : Fin 2, (fun r ↦ e 0 * (u 0 r - eulerBasis k 0 r) j + e 1 * u 1 r j +
      e 2 * u 2 r j) =o[𝓝[>] 0] fun r ↦ r ^ (-(k : ℤ)) := fun j ↦
    ((((isBigO_apply R0 j).trans_isLittleO (v_zpow_isLittleO (by omega))).const_mul_left _).add
      (((isBigO_apply O1 j).trans_isLittleO (v_zpow_isLittleO (by omega))).const_mul_left _)).add
      (((isBigO_apply O2 j).trans_isLittleO (v_zpow_isLittleO (by omega))).const_mul_left _)
  have hpos0 : ∀ j : Fin 2, ∀ᶠ r in 𝓝[>] (0 : ℝ), 0 < U₃ r j := fun j ↦ by
    filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r)
    fin_cases j
    exacts [(hall r hr).1, (hall r hr).2]
  have h1 : 0 ≤ e 0 := by
    refine nonneg_of_isLittleO (hρ 0) hg ?_ (hpos0 0)
    filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r)
    obtain ⟨a, -⟩ := eulerBasis_apply (k := k) r
    rw [hcomp r hr, PiLp.sub_apply, a]; ring
  have h2 : 0 ≤ -e 0 := by
    refine nonneg_of_isLittleO (hρ 1) hg ?_ (hpos0 1)
    filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r)
    obtain ⟨-, b, -⟩ := eulerBasis_apply (k := k) r
    rw [hcomp r hr, PiLp.sub_apply, b]; ring
  have he0 : e 0 = 0 := by linarith
  -- so `U₃ = O(r^{k−2})` at `0` and bounded at `∞`, against H3
  have h0 : U₃ =O[𝓝[>] 0] fun r ↦ r⁻¹ := by
    refine (((O1.trans (v_zpow_inv (by omega))).const_smul_left (e 1)).add
      ((O2.trans (v_zpow_inv (by omega))).const_smul_left (e 2))).congr' ?_ EventuallyEq.rfl
    filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r)
    rw [he (show r ∈ Ioi 0 from hr)]
    simp [Fin.sum_univ_four, he0, he3]
  have hz := (hw.higher_mode_kernel_trivial hk hU₃ h0 hbdd).1
  have := (hall 1 one_pos).1
  rw [hz (mem_Ioi.2 one_pos)] at this
  simp at this

/-- **The `r^k` coefficient at `∞` of `u₁ − μ u₂`** (no growing exponential part) is nonzero. -/
theorem coeff1_ne_zero (hw : IsVortexProfile w) {k : ℕ} (hk : 2 ≤ k) {u u' U : Fin 4 → ℝ → ℝ²}
    (hu : ∀ i, IsModeSolution w k 1 (Ioi 0) 0 (u i) (u' i))
    (hindu : ∀ c : Fin 4 → ℝ, EqOn (∑ i, c i • u i) 0 (Ioi 0) → c = 0) {a : Fin 4 → ℝ} {μ : ℝ}
    (ha : EqOn (u 1 - μ • u 2) (∑ j, a j • U j) (Ioi 0)) (ha2 : a 2 = 0)
    (O1 : u 1 =O[𝓝[>] 0] fun r ↦ r ^ ((k : ℤ) - 2)) (O2 : u 2 =O[𝓝[>] 0] fun r ↦ r ^ (k : ℤ))
    (A00 : (fun r ↦ U 0 r 0) =O[atTop] fun r ↦ r ^ (-(k : ℤ)))
    (A01 : (fun r ↦ U 0 r 1) =O[atTop] fun r ↦ r ^ (-(k : ℤ) - 2))
    (A30 : (fun r ↦ U 3 r 0) =O[atTop] fun r ↦ r ^ (-(5 / 2 : ℝ)) * exp (-(√2 * r)))
    (A31 : (fun r ↦ U 3 r 1) =O[atTop] fun r ↦ r ^ (-(1 / 2 : ℝ)) * exp (-(√2 * r))) :
    a 1 ≠ 0 := by
  intro ha1
  have hz : IsModeSolution w k 1 (Ioi 0) 0 (u 1 - μ • u 2) (u' 1 - μ • u' 2) := by
    have := (hu 1).sub ((hu 2).smul μ)
    rwa [smul_zero, sub_zero] at this
  have h0 : (u 1 - μ • u 2) =O[𝓝[>] 0] fun r ↦ r⁻¹ :=
    (O1.trans (v_zpow_inv (by omega))).sub ((O2.trans (v_zpow_inv (by omega))).const_smul_left μ)
  have hbdd : (u 1 - μ • u 2) =O[atTop] fun _ ↦ (1 : ℝ) := by
    have hj : ∀ j : Fin 2, (fun r ↦ U 0 r j) =O[atTop] (fun _ ↦ (1 : ℝ)) →
        (fun r ↦ U 3 r j) =O[atTop] (fun _ ↦ (1 : ℝ)) →
        (fun r ↦ (u 1 - μ • u 2) r j) =O[atTop] fun _ ↦ (1 : ℝ) := by
      intro j h0 h3
      refine ((h0.const_mul_left (a 0)).add (h3.const_mul_left (a 3))).congr' ?_
        EventuallyEq.rfl
      filter_upwards [eventually_gt_atTop 0] with r hr
      rw [ha (show r ∈ Ioi 0 from hr), sum_four_apply, ha1, ha2]; ring
    exact isBigO_of_apply (hj 0 (A00.trans (w_zpow_one (by omega))) (A30.trans (w_Gm_one _)))
      (hj 1 (A01.trans (w_zpow_one (by omega))) (A31.trans (w_Gm_one _)))
  have hz0 := (hw.higher_mode_kernel_trivial hk hz h0 hbdd).1
  have h := congrFun (hindu ![0, 1, -μ, 0] fun r hr ↦ by
    have := hz0 hr
    simp only [Pi.sub_apply, Pi.smul_apply, Pi.zero_apply] at this
    simp [Fin.sum_univ_four, this, ← sub_eq_add_neg]) 1
  simp at h

end GLSolvability.HigherModeBasis
