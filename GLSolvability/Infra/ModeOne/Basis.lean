/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
import GLSolvability.Infra.ModeOne.BasisColumns

/-!
# The matched global basis of mode one

Node T5 of `BLUEPRINT.md` (Proposition 3.4 of the paper): four independent homogeneous solutions
`z₁₁, z₂₁, z₃₁, z₄₁` of the mode-one system (3.9) with the envelopes (3.10) at `0` and at `∞`,
and matching envelopes for their derivatives. Indices are `Fin 4` (`z 0, …, z 3` for the paper's
`z₁₁, …, z₄₁`).

* `z 0` is the translation solution `z₁₁ = (1/r, −w'/w)` (T1).
* `z 2` is the regular origin column `r(1,1) + O(r³)` (T2); by T4 and K5 it grows like the
  exponential column `(r^{-5/2}e^{√2r}, r^{-1/2}e^{√2r})` of T3, with a nonzero coefficient.
* `z 1` is the logarithmic origin column `r⁻¹ log r (1,−1) + …` (T2) minus the multiple of `z 2`
  that cancels its exponential growth, so it is `(O(r), O(r⁻¹))` at `∞`.
* `z 3` is the decaying exponential column of T3; it is `O(r⁻³)` at `0`.

The envelopes at `0` hold on `(0, 1/2]` and those at `∞` on `[1/2, ∞)` (compactness covers the
middle), so that T8 can split at `1/2`.

## Main results

* `GLSolvability.IsModeOneBasis`: the conclusion, as a predicate (T6–T8 use it).
* `GLSolvability.IsVortexProfile.mode_one_fundamental_system`
-/

open Set Filter Topology Asymptotics Real

namespace GLSolvability

open ModeOneBasis

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

variable {w : ℝ → ℝ}

/-- The conclusion of **paper Proposition 3.4** (blueprint T5) for `z`, with derivatives `z'`:
the `z i` solve the homogeneous mode-one system of type 1 on `(0, ∞)`, `z 0` is the translation
solution, the four are independent, and they satisfy the envelopes (3.10): on `(0, 1/2]` they are
`O(r⁻¹)`, `O(r⁻¹ |log r|)`, `O(r)`, `O(r⁻³)` with derivatives `O(r⁻²)`, `O(r⁻² |log r|)`, `O(1)`,
`O(r⁻⁴)`; on `[1/2, ∞)` their components are `(O(r⁻¹), O(r⁻³))`, `(O(r), O(r⁻¹))`,
`(O(r^{-5/2}e^{√2r}), O(r^{-1/2}e^{√2r}))`, `(O(r^{-5/2}e^{-√2r}), O(r^{-1/2}e^{-√2r}))`, with
derivatives `(O(r⁻²), O(r⁻⁴))`, `(O(1), O(r⁻²))` and the same exponential envelopes. -/
def IsModeOneBasis (w : ℝ → ℝ) (z z' : Fin 4 → ℝ → ℝ²) : Prop :=
  (∀ i, IsModeSolution w 1 1 (Ioi 0) 0 (z i) (z' i)) ∧
    z 0 = translationSol w ∧ z' 0 = translationSolDeriv w ∧
    (∀ c : Fin 4 → ℝ, EqOn (∑ i, c i • z i) 0 (Ioi 0) → c = 0) ∧
    ∃ C : ℝ, (∀ r ∈ Ioc (0 : ℝ) (1 / 2),
        (‖z 0 r‖ ≤ C / r ∧ ‖z' 0 r‖ ≤ C / r ^ 2) ∧
        (‖z 1 r‖ ≤ C * |log r| / r ∧ ‖z' 1 r‖ ≤ C * |log r| / r ^ 2) ∧
        (‖z 2 r‖ ≤ C * r ∧ ‖z' 2 r‖ ≤ C) ∧
        (‖z 3 r‖ ≤ C / r ^ 3 ∧ ‖z' 3 r‖ ≤ C / r ^ 4)) ∧
      ∀ r, 1 / 2 ≤ r →
        (|z 0 r 0| ≤ C / r ∧ |z 0 r 1| ≤ C / r ^ 3 ∧
          |z' 0 r 0| ≤ C / r ^ 2 ∧ |z' 0 r 1| ≤ C / r ^ 4) ∧
        (|z 1 r 0| ≤ C * r ∧ |z 1 r 1| ≤ C / r ∧ |z' 1 r 0| ≤ C ∧ |z' 1 r 1| ≤ C / r ^ 2) ∧
        (|z 2 r 0| ≤ C * (r ^ (-(5 / 2 : ℝ)) * exp (√2 * r)) ∧
          |z 2 r 1| ≤ C * (r ^ (-(1 / 2 : ℝ)) * exp (√2 * r)) ∧
          |z' 2 r 0| ≤ C * (r ^ (-(5 / 2 : ℝ)) * exp (√2 * r)) ∧
          |z' 2 r 1| ≤ C * (r ^ (-(1 / 2 : ℝ)) * exp (√2 * r))) ∧
        (|z 3 r 0| ≤ C * (r ^ (-(5 / 2 : ℝ)) * exp (-(√2 * r))) ∧
          |z 3 r 1| ≤ C * (r ^ (-(1 / 2 : ℝ)) * exp (-(√2 * r))) ∧
          |z' 3 r 0| ≤ C * (r ^ (-(5 / 2 : ℝ)) * exp (-(√2 * r))) ∧
          |z' 3 r 1| ≤ C * (r ^ (-(1 / 2 : ℝ)) * exp (-(√2 * r))))

/-! ### Combinations -/

/-- A combination of `O(g)` functions is `O(g)` (vectors, filters eventually in `(0, ∞)`). -/
private theorem isBigO_of_eqOn_sum {l : Filter ℝ} (hl : ∀ᶠ r in l, 0 < r) {v : ℝ → ℝ²}
    {u : Fin 4 → ℝ → ℝ²} {c : Fin 4 → ℝ} {g : ℝ → ℝ} (hv : EqOn v (∑ i, c i • u i) (Ioi 0))
    (hu : ∀ i, u i =O[l] g) : v =O[l] g := by
  refine (IsBigO.fun_sum (s := Finset.univ) (A := fun i ↦ c i • u i)
    (fun i _ ↦ (hu i).const_smul_left (c i))).congr' ?_ EventuallyEq.rfl
  filter_upwards [hl] with r hr
  show ∑ i, c i • u i r = v r
  rw [hv (mem_Ioi.2 hr), Finset.sum_apply]
  rfl

/-- A component of a combination is `O(g)` at `∞` when the components with nonzero coefficients
are. -/
private theorem isBigO_apply_of_eqOn_sum {v : ℝ → ℝ²} {U : Fin 4 → ℝ → ℝ²} {c : Fin 4 → ℝ}
    {g : ℝ → ℝ} (hv : EqOn v (∑ j, c j • U j) (Ioi 0)) (k : Fin 2)
    (hU : ∀ j, c j ≠ 0 → (fun r ↦ U j r k) =O[atTop] g) : (fun r ↦ v r k) =O[atTop] g := by
  have h : ∀ j, (fun r ↦ c j * U j r k) =O[atTop] g := fun j ↦ by
    by_cases hj : c j = 0
    · rw [hj]; simpa using isBigO_zero g atTop
    · exact (hU j hj).const_mul_left _
  refine ((((h 0).add (h 1)).add (h 2)).add (h 3)).congr' ?_ EventuallyEq.rfl
  filter_upwards [eventually_gt_atTop 0] with r hr
  rw [hv (mem_Ioi.2 hr), sum_four_apply]

/-! ### Continuity of the weights -/

private theorem cw_inv : ContinuousOn (fun r : ℝ ↦ r⁻¹) (Ioi 0) :=
  continuousOn_inv₀.mono fun _ hr ↦ ne_of_gt hr

private theorem cw_inv_pow (n : ℕ) : ContinuousOn (fun r : ℝ ↦ (r ^ n)⁻¹) (Ioi 0) :=
  (continuousOn_pow n).inv₀ fun _ hr ↦ pow_ne_zero n (ne_of_gt hr)

private theorem cw_log_div : ContinuousOn (fun r : ℝ ↦ |log r| / r) (Ioi 0) :=
  ((continuousOn_log.mono fun _ hr ↦ ne_of_gt hr).abs).div (continuousOn_id' _)
    fun _ hr ↦ ne_of_gt hr

private theorem cw_log_div_sq : ContinuousOn (fun r : ℝ ↦ |log r| / r ^ 2) (Ioi 0) :=
  ((continuousOn_log.mono fun _ hr ↦ ne_of_gt hr).abs).div (continuousOn_pow 2)
    fun _ hr ↦ pow_ne_zero 2 (ne_of_gt hr)

private theorem cw_exp (p s : ℝ) : ContinuousOn (fun r : ℝ ↦ r ^ p * exp (s * r)) (Ioi 0) :=
  (ModeOneInfinity.continuousOn_rpow_const' p).mul (Continuous.continuousOn (by fun_prop))

private theorem cw_exp_neg (p : ℝ) : ContinuousOn (fun r : ℝ ↦ r ^ p * exp (-(√2 * r))) (Ioi 0) :=
  (ModeOneInfinity.continuousOn_rpow_const' p).mul (Continuous.continuousOn (by fun_prop))

/-! ### Independence -/

/-- **Independence** of `z₁₁, u₁ − μ u₂, u₂, U₃`. -/
private theorem independence {u U : Fin 4 → ℝ → ℝ²} {d₁ d₂ e : Fin 4 → ℝ}
    (hindU : ∀ c : Fin 4 → ℝ, EqOn (∑ i, c i • U i) 0 (Ioi 0) → c = 0)
    (hU0 : U 0 = translationSol w)
    (hd₁ : EqOn (u 1) (∑ j, d₁ j • U j) (Ioi 0)) (hd₂ : EqOn (u 2) (∑ j, d₂ j • U j) (Ioi 0))
    (hd22 : d₂ 2 ≠ 0) (he : EqOn (U 3) (∑ i, e i • u i) (Ioi 0)) (he3 : e 3 ≠ 0)
    (O0 : u 0 =O[𝓝[>] 0] fun r ↦ r⁻¹) (O1 : u 1 =O[𝓝[>] 0] fun r ↦ |log r| / r)
    (O2 : u 2 =O[𝓝[>] 0] fun r ↦ r)
    (R1 : (fun r ↦ u 1 r - eulerBasis 1 1 r) =O[𝓝[>] 0] fun r ↦ r⁻¹)
    (R3 : (fun r ↦ u 3 r - eulerBasis 1 3 r) =O[𝓝[>] 0] fun r ↦ r⁻¹) (c : Fin 4 → ℝ)
    (hc : EqOn (∑ i, c i • ![translationSol w, u 1 - (d₁ 2 / d₂ 2) • u 2, u 2, U 3] i) 0
      (Ioi 0)) : c = 0 := by
  set μ := d₁ 2 / d₂ 2 with hμ
  have hμ2 : d₁ 2 - μ * d₂ 2 = 0 := by rw [hμ, div_mul_cancel₀ _ hd22, sub_self]
  have hc' : ∀ r, 0 < r → ∀ k : Fin 2, c 0 * translationSol w r k +
      c 1 * (u 1 r k - μ * u 2 r k) + c 2 * u 2 r k + c 3 * U 3 r k = 0 := by
    intro r hr k
    have := congrArg (fun x : ℝ² ↦ x k) (hc (mem_Ioi.2 hr))
    simp only [sum_four_apply] at this
    simpa using this
  have hU : ∀ {v : ℝ → ℝ²} {d : Fin 4 → ℝ}, EqOn v (∑ j, d j • U j) (Ioi 0) → ∀ r, 0 < r →
      ∀ k, v r k = d 0 * U 0 r k + d 1 * U 1 r k + d 2 * U 2 r k + d 3 * U 3 r k :=
    fun hv r hr k ↦ by rw [hv (mem_Ioi.2 hr), sum_four_apply]
  have hz0 : ∀ r k, translationSol w r k = U 0 r k := fun r k ↦ by rw [hU0]
  -- the `U₂` coefficient
  have hc2 : c 2 = 0 := by
    have key := hindU ![c 0 + c 1 * (d₁ 0 - μ * d₂ 0) + c 2 * d₂ 0,
      c 1 * (d₁ 1 - μ * d₂ 1) + c 2 * d₂ 1, c 1 * (d₁ 2 - μ * d₂ 2) + c 2 * d₂ 2,
      c 1 * (d₁ 3 - μ * d₂ 3) + c 2 * d₂ 3 + c 3] fun r hr ↦ by
        ext k
        rw [sum_four_apply]
        have h := hc' r hr k
        rw [hz0, hU hd₁ r hr, hU hd₂ r hr] at h
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
          Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons, Pi.zero_apply,
          PiLp.zero_apply]
        linear_combination h
    have h2 := congrFun key 2
    simp only [Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Pi.zero_apply,
      hμ2, mul_zero, zero_add] at h2
    exact (mul_eq_zero.1 h2).resolve_right hd22
  have hzO : (fun r ↦ translationSol w r 0) =O[𝓝[>] 0] fun r ↦ r⁻¹ := by
    simpa using isBigO_refl (fun r : ℝ ↦ r⁻¹) (𝓝[>] 0)
  have hpos : ∀ᶠ r in 𝓝[>] (0 : ℝ), 0 < r := self_mem_nhdsWithin
  -- the `r⁻³` part at `0`
  have hc3 : c 3 = 0 := by
    have h := eq_zero_of_isBigO (l := 𝓝[>] 0) (h := fun r ↦ (r ^ 3)⁻¹)
      (g := fun r ↦ |log r| / r) (a := c 3 * e 3)
      (by filter_upwards [hpos] with r hr; positivity) ?_ v_log_isLittleO_inv3
    · exact (mul_eq_zero.1 h).resolve_right he3
    have b0 := (isBigO_apply O0 0).trans v_inv_log
    have b1 := isBigO_apply O1 0
    have b2 := (isBigO_apply O2 0).trans (v_id_inv.trans v_inv_log)
    have b3 := (isBigO_apply R3 0).trans v_inv_log
    have bz := hzO.trans v_inv_log
    refine ((((bz.const_mul_left (c 0)).add ((b1.sub (b2.const_mul_left μ)).const_mul_left
      (c 1))).add (((((b0.const_mul_left (e 0)).add (b1.const_mul_left (e 1))).add
      (b2.const_mul_left (e 2))).add (b3.const_mul_left (e 3))).const_mul_left (c 3))).neg_left
      ).congr' ?_ EventuallyEq.rfl
    filter_upwards [hpos] with r hr
    have h1 := hc' r hr 0
    obtain ⟨-, -, -, -, -, -, a3, -⟩ := eulerBasis_one_apply r
    have hUe : U 3 r 0 = e 0 * u 0 r 0 + e 1 * u 1 r 0 + e 2 * u 2 r 0 + e 3 * u 3 r 0 := by
      rw [he (mem_Ioi.2 hr), sum_four_apply]
    rw [hc2] at h1
    simp only [PiLp.sub_apply, a3]
    linear_combination -h1 + c 3 * hUe
  -- the `r⁻¹ log r` part at `0`
  have hc1 : c 1 = 0 := by
    refine eq_zero_of_isBigO (l := 𝓝[>] 0) (h := fun r ↦ r⁻¹ * log r) (g := fun r ↦ r⁻¹)
      ?_ ?_ v_inv_isLittleO_log
    · filter_upwards [Ioo_mem_nhdsGT one_pos] with r hr
      exact mul_ne_zero (inv_ne_zero hr.1.ne') (Real.log_neg hr.1 hr.2).ne
    have b1 := isBigO_apply R1 0
    have b2 := (isBigO_apply O2 0).trans v_id_inv
    refine (((hzO.const_mul_left (c 0)).add ((b1.sub (b2.const_mul_left μ)).const_mul_left
      (c 1))).neg_left).congr' ?_ EventuallyEq.rfl
    filter_upwards [hpos] with r hr
    have h1 := hc' r hr 0
    obtain ⟨-, -, a1, -⟩ := eulerBasis_one_apply r
    rw [hc2, hc3] at h1
    simp only [PiLp.sub_apply, a1]
    linear_combination -h1
  have hc0 : c 0 = 0 := by
    have h1 := hc' 1 one_pos 0
    rw [hc1, hc2, hc3] at h1
    simpa using h1
  funext i
  fin_cases i
  exacts [hc0, hc1, hc2, hc3]

/-- Components of a combination. -/
private theorem apply_of_eqOn_sum {v : ℝ → ℝ²} {U : Fin 4 → ℝ → ℝ²} {d : Fin 4 → ℝ}
    (hv : EqOn v (∑ j, d j • U j) (Ioi 0)) {r : ℝ} (hr : 0 < r) (k : Fin 2) :
    v r k = d 0 * U 0 r k + d 1 * U 1 r k + d 2 * U 2 r k + d 3 * U 3 r k := by
  rw [hv (mem_Ioi.2 hr), sum_four_apply]

/-- `u₁ − μ u₂ = ∑ (d₁ⱼ − μ d₂ⱼ) Uⱼ`. -/
private theorem eqOn_sub_smul {v₁ v₂ : ℝ → ℝ²} {U : Fin 4 → ℝ → ℝ²} {d₁ d₂ : Fin 4 → ℝ} (μ : ℝ)
    (h₁ : EqOn v₁ (∑ j, d₁ j • U j) (Ioi 0)) (h₂ : EqOn v₂ (∑ j, d₂ j • U j) (Ioi 0)) :
    EqOn (v₁ - μ • v₂) (∑ j, (d₁ j - μ * d₂ j) • U j) (Ioi 0) := by
  intro r hr
  ext k
  simp only [sum_four_apply, Pi.sub_apply, Pi.smul_apply, PiLp.sub_apply, PiLp.smul_apply,
    smul_eq_mul]
  rw [apply_of_eqOn_sum h₁ hr k, apply_of_eqOn_sum h₂ hr k]
  ring

/-- **Paper Proposition 3.4** (blueprint T5): the homogeneous mode-one system of type 1 has a
matched global basis, `z 0` the translation solution, with the envelopes (3.10) at `0` and `∞`
(`IsModeOneBasis`). -/
theorem IsVortexProfile.mode_one_fundamental_system (hw : IsVortexProfile w) :
    ∃ z z' : Fin 4 → ℝ → ℝ², IsModeOneBasis w z z' := by
  obtain ⟨u, u', hu, ⟨δ, hδ, Cu, hbu⟩, -, hspanu⟩ := hw.exists_modeOne_origin_basis
  obtain ⟨U, U', hU, hU0, hU0', ⟨R₀, -, CU, hbU⟩, hindU, hspanU⟩ :=
    hw.exists_modeOne_infinity_basis
  -- envelopes of the two bases
  obtain ⟨O0, O0', O1, O1', O2, O2', O3, O3', R1, R2, R3⟩ := origin_isBigO hδ.1 hbu
  obtain ⟨A00, A01, A00', A01'⟩ := col0_atTop hw
  have A00u : (fun r ↦ U 0 r 0) =O[atTop] fun r ↦ r⁻¹ := by rw [hU0]; exact A00
  have A01u : (fun r ↦ U 0 r 1) =O[atTop] fun r ↦ (r ^ 3)⁻¹ := by rw [hU0]; exact A01
  have A00u' : (fun r ↦ U' 0 r 0) =O[atTop] fun r ↦ (r ^ 2)⁻¹ := by rw [hU0']; exact A00'
  have A01u' : (fun r ↦ U' 0 r 1) =O[atTop] fun r ↦ (r ^ 4)⁻¹ := by rw [hU0']; exact A01'
  obtain ⟨A10, A11, A10', A11', S0, S1⟩ :=
    col1_atTop (V := U 1) (V' := U' 1) fun r hr ↦ (hbU r hr).1
  obtain ⟨A20, A21, A20', A21', -, -⟩ := colExp_atTop (V := U 2) (V' := U' 2)
    (E := fun r ↦ exp (√2 * r)) (s := √2) fun r hr ↦ (hbU r hr).2.1
  obtain ⟨A30, A31, A30', A31', P0, P1⟩ := colExp_atTop (V := U 3) (V' := U' 3)
    (E := fun r ↦ exp (-(√2 * r))) (s := -√2) fun r hr ↦ by
      obtain ⟨a, b, c, d⟩ := (hbU r hr).2.2
      refine ⟨a, b, ?_, ?_⟩
      · rw [neg_mul, sub_neg_eq_add]; exact c
      · rw [neg_mul, sub_neg_eq_add]; exact d
  -- the coefficients
  obtain ⟨d₁, hd₁, hd₁'⟩ := hspanU (u 1) (u' 1) (hu 1)
  obtain ⟨d₂, hd₂, hd₂'⟩ := hspanU (u 2) (u' 2) (hu 2)
  obtain ⟨e, he, he'⟩ := hspanu (U 3) (U' 3) (hU 3)
  obtain ⟨hlim₂, hpos₂⟩ := regular_column O2 R2
  have hd22 := d22_ne_zero hw (hu 2) hlim₂ hpos₂ hd₂ A00u A01u S0 S1 A30 A31
  have he3 := e3_ne_zero hw (hU 3) he A30 A31 P0 P1 O0 O2 R1
  set μ := d₁ 2 / d₂ 2 with hμ
  have hμ2 : d₁ 2 - μ * d₂ 2 = 0 := by rw [hμ, div_mul_cancel₀ _ hd22, sub_self]
  -- the four solutions
  have hz1 : IsModeSolution w 1 1 (Ioi 0) 0 (u 1 - μ • u 2) (u' 1 - μ • u' 2) := by
    have := (hu 1).sub ((hu 2).smul μ)
    rwa [smul_zero, sub_zero] at this
  have hz : ∀ i, IsModeSolution w 1 1 (Ioi 0) 0
      (![translationSol w, u 1 - μ • u 2, u 2, U 3] i)
      (![translationSolDeriv w, u' 1 - μ • u' 2, u' 2, U' 3] i) := by
    intro i
    fin_cases i
    exacts [hw.isModeSolution_translationSol, hz1, hu 2, hU 3]
  refine ⟨_, _, hz, rfl, rfl, independence hindU hU0 hd₁ hd₂ hd22 he he3 O0 O1 O2 R1 R3, ?_⟩
  -- continuity and positivity of the weights
  have c0 := continuousOn_of_isModeSolution hw.isModeSolution_translationSol
  have c1 := continuousOn_of_isModeSolution hz1
  have c2 := continuousOn_of_isModeSolution (hu 2)
  have c3 := continuousOn_of_isModeSolution (hU 3)
  have p0 : ∀ r ∈ Ioc (0 : ℝ) (1 / 2), 0 < r := fun r hr ↦ hr.1
  have pl : ∀ r ∈ Ioc (0 : ℝ) (1 / 2), 0 < |log r| := fun r hr ↦
    abs_pos.2 (Real.log_neg hr.1 (by linarith [hr.2])).ne
  have pi : ∀ r : ℝ, 1 / 2 ≤ r → 0 < r := fun r hr ↦ by linarith
  have hpos0 : ∀ᶠ r in 𝓝[>] (0 : ℝ), 0 < r := self_mem_nhdsWithin
  -- envelopes on `(0, 1/2]`
  obtain ⟨Cz, -, hzT⟩ := hw.exists_norm_translationSol_le
  have F0 : ∀ᶠ C in atTop, ∀ r ∈ Ioc (0 : ℝ) (1 / 2), ‖translationSol w r‖ ≤ C / r := by
    filter_upwards [eventually_ge_atTop Cz] with C hC r hr
    exact (hzT r hr.1).1.trans (div_le_div_of_nonneg_right hC hr.1.le)
  have F0' : ∀ᶠ C in atTop, ∀ r ∈ Ioc (0 : ℝ) (1 / 2),
      ‖translationSolDeriv w r‖ ≤ C / r ^ 2 := by
    filter_upwards [eventually_ge_atTop Cz] with C hC r hr
    exact (hzT r hr.1).2.trans (div_le_div_of_nonneg_right hC (pow_pos hr.1 2).le)
  have F1 : ∀ᶠ C in atTop, ∀ r ∈ Ioc (0 : ℝ) (1 / 2), ‖(u 1 - μ • u 2) r‖ ≤ C * |log r| / r :=
    (eventually_bound_origin c1.1 cw_log_div
    (fun r hr ↦ by have := p0 r hr; have := pl r hr; positivity)
    (O1.sub ((O2.trans (v_id_inv.trans v_inv_log)).const_smul_left μ))).mono
    fun C h r hr ↦ by rw [mul_div_assoc]; exact h r hr
  have F1' : ∀ᶠ C in atTop, ∀ r ∈ Ioc (0 : ℝ) (1 / 2),
      ‖(u' 1 - μ • u' 2) r‖ ≤ C * |log r| / r ^ 2 :=
    (eventually_bound_origin c1.2 cw_log_div_sq
    (fun r hr ↦ by have := p0 r hr; have := pl r hr; positivity)
    (O1'.sub ((O2'.trans (v_one_inv2.trans v_inv2_log)).const_smul_left μ))).mono
    fun C h r hr ↦ by rw [mul_div_assoc]; exact h r hr
  have F2 := eventually_bound_origin c2.1 (continuousOn_id' _) p0 O2
  have F2' : ∀ᶠ C in atTop, ∀ r ∈ Ioc (0 : ℝ) (1 / 2), ‖u' 2 r‖ ≤ C :=
    (eventually_bound_origin c2.2 continuousOn_const (fun _ _ ↦ one_pos) O2').mono
    fun C h r hr ↦ by rw [← mul_one C]; exact h r hr
  have F3 : ∀ᶠ C in atTop, ∀ r ∈ Ioc (0 : ℝ) (1 / 2), ‖U 3 r‖ ≤ C / r ^ 3 :=
    (eventually_bound_origin c3.1 (cw_inv_pow 3)
    (fun r hr ↦ by have := p0 r hr; positivity)
    (isBigO_of_eqOn_sum hpos0 he fun i ↦ by
      fin_cases i
      exacts [O0.trans v_inv_div, O1.trans v_log_inv3, (O2.trans v_id_inv).trans v_inv_div,
        O3])).mono fun C h r hr ↦ by rw [div_eq_mul_inv]; exact h r hr
  have F3' : ∀ᶠ C in atTop, ∀ r ∈ Ioc (0 : ℝ) (1 / 2), ‖U' 3 r‖ ≤ C / r ^ 4 :=
    (eventually_bound_origin c3.2 (cw_inv_pow 4)
    (fun r hr ↦ by have := p0 r hr; positivity)
    (isBigO_of_eqOn_sum hpos0 he' fun i ↦ by
      fin_cases i
      exacts [O0'.trans v_inv2_inv4, O1'.trans v_log_inv4,
        (O2'.trans v_one_inv2).trans v_inv2_inv4, O3'])).mono
    fun C h r hr ↦ by rw [div_eq_mul_inv]; exact h r hr
  -- envelopes on `[1/2, ∞)`
  have G00 : ∀ᶠ C in atTop, ∀ r, 1 / 2 ≤ r → |translationSol w r 0| ≤ C / r :=
    (eventually_bound_atTop (continuousOn_apply c0.1 0) cw_inv
    (fun r hr ↦ inv_pos.2 (pi r hr)) A00).mono
    fun C h r hr ↦ by rw [div_eq_mul_inv]; exact h r hr
  have G01 : ∀ᶠ C in atTop, ∀ r, 1 / 2 ≤ r → |translationSol w r 1| ≤ C / r ^ 3 :=
    (eventually_bound_atTop (continuousOn_apply c0.1 1) (cw_inv_pow 3)
    (fun r hr ↦ by have := pi r hr; positivity) A01).mono
    fun C h r hr ↦ by rw [div_eq_mul_inv]; exact h r hr
  have G00' : ∀ᶠ C in atTop, ∀ r, 1 / 2 ≤ r → |translationSolDeriv w r 0| ≤ C / r ^ 2 :=
    (eventually_bound_atTop (continuousOn_apply c0.2 0) (cw_inv_pow 2)
    (fun r hr ↦ by have := pi r hr; positivity) A00').mono
    fun C h r hr ↦ by rw [div_eq_mul_inv]; exact h r hr
  have G01' : ∀ᶠ C in atTop, ∀ r, 1 / 2 ≤ r → |translationSolDeriv w r 1| ≤ C / r ^ 4 :=
    (eventually_bound_atTop (continuousOn_apply c0.2 1) (cw_inv_pow 4)
    (fun r hr ↦ by have := pi r hr; positivity) A01').mono
    fun C h r hr ↦ by rw [div_eq_mul_inv]; exact h r hr
  have hz1U := eqOn_sub_smul μ hd₁ hd₂
  have hz1U' := eqOn_sub_smul μ hd₁' hd₂'
  have G10 := eventually_bound_atTop (continuousOn_apply c1.1 0) (continuousOn_id' _) pi
    (isBigO_apply_of_eqOn_sum hz1U 0 fun j hj ↦ by
      fin_cases j
      exacts [A00u.trans w_inv_id, A10, absurd hμ2 hj, A30.trans (w_Gm5_one.trans w_one_id)])
  have G11 : ∀ᶠ C in atTop, ∀ r, 1 / 2 ≤ r → |(u 1 - μ • u 2) r 1| ≤ C / r :=
    (eventually_bound_atTop (continuousOn_apply c1.1 1) cw_inv
    (fun r hr ↦ inv_pos.2 (pi r hr))
    (isBigO_apply_of_eqOn_sum hz1U 1 fun j hj ↦ by
      fin_cases j
      exacts [A01u.trans (w_inv_pow_inv (by norm_num)), A11, absurd hμ2 hj,
        A31.trans (w_Gm1_inv_sq.trans (w_inv_pow_inv (by norm_num)))])).mono
    fun C h r hr ↦ by rw [div_eq_mul_inv]; exact h r hr
  have G10' : ∀ᶠ C in atTop, ∀ r, 1 / 2 ≤ r → |(u' 1 - μ • u' 2) r 0| ≤ C :=
    (eventually_bound_atTop (continuousOn_apply c1.2 0) continuousOn_const
    (fun _ _ ↦ one_pos)
    (isBigO_apply_of_eqOn_sum hz1U' 0 fun j hj ↦ by
      fin_cases j
      exacts [A00u'.trans (w_inv_pow_one 2), A10', absurd hμ2 hj, A30'.trans w_Gm5_one])).mono
    fun C h r hr ↦ by rw [← mul_one C]; exact h r hr
  have G11' : ∀ᶠ C in atTop, ∀ r, 1 / 2 ≤ r → |(u' 1 - μ • u' 2) r 1| ≤ C / r ^ 2 :=
    (eventually_bound_atTop (continuousOn_apply c1.2 1) (cw_inv_pow 2)
    (fun r hr ↦ by have := pi r hr; positivity)
    (isBigO_apply_of_eqOn_sum hz1U' 1 fun j hj ↦ by
      fin_cases j
      exacts [A01u'.trans (w_inv_pow (by norm_num)), A11', absurd hμ2 hj,
        A31'.trans w_Gm1_inv_sq])).mono
    fun C h r hr ↦ by rw [div_eq_mul_inv]; exact h r hr
  have G20 := eventually_bound_atTop (continuousOn_apply c2.1 0) (cw_exp _ _)
    (fun r hr ↦ by have := pi r hr; positivity)
    (isBigO_apply_of_eqOn_sum hd₂ 0 fun j _ ↦ by
      fin_cases j
      exacts [A00u.trans (w_inv_id.trans w_id_Gp5), A10.trans w_id_Gp5, A20,
        A30.trans w_exp_neg_le_exp])
  have G21 := eventually_bound_atTop (continuousOn_apply c2.1 1) (cw_exp _ _)
    (fun r hr ↦ by have := pi r hr; positivity)
    (isBigO_apply_of_eqOn_sum hd₂ 1 fun j _ ↦ by
      fin_cases j
      exacts [A01u.trans ((w_inv_pow_inv (by norm_num)).trans w_inv_Gp1),
        A11.trans w_inv_Gp1, A21, A31.trans w_exp_neg_le_exp])
  have G20' := eventually_bound_atTop (continuousOn_apply c2.2 0) (cw_exp _ _)
    (fun r hr ↦ by have := pi r hr; positivity)
    (isBigO_apply_of_eqOn_sum hd₂' 0 fun j _ ↦ by
      fin_cases j
      exacts [A00u'.trans ((w_inv_pow_one 2).trans (w_one_id.trans w_id_Gp5)),
        A10'.trans (w_one_id.trans w_id_Gp5), A20', A30'.trans w_exp_neg_le_exp])
  have G21' := eventually_bound_atTop (continuousOn_apply c2.2 1) (cw_exp _ _)
    (fun r hr ↦ by have := pi r hr; positivity)
    (isBigO_apply_of_eqOn_sum hd₂' 1 fun j _ ↦ by
      fin_cases j
      exacts [A01u'.trans ((w_inv_pow_inv (by norm_num)).trans w_inv_Gp1),
        A11'.trans ((w_inv_pow_inv (by norm_num)).trans w_inv_Gp1), A21',
        A31'.trans w_exp_neg_le_exp])
  have G30 := eventually_bound_atTop (continuousOn_apply c3.1 0) (cw_exp_neg _)
    (fun r hr ↦ by have := pi r hr; positivity) A30
  have G31 := eventually_bound_atTop (continuousOn_apply c3.1 1) (cw_exp_neg _)
    (fun r hr ↦ by have := pi r hr; positivity) A31
  have G30' := eventually_bound_atTop (continuousOn_apply c3.2 0) (cw_exp_neg _)
    (fun r hr ↦ by have := pi r hr; positivity) A30'
  have G31' := eventually_bound_atTop (continuousOn_apply c3.2 1) (cw_exp_neg _)
    (fun r hr ↦ by have := pi r hr; positivity) A31'
  obtain ⟨C, f0, f0', f1, f1', f2, f2', f3, f3', g00, g01, g00', g01', g10, g11, g10', g11', g20,
      g21, g20', g21', g30, g31, g30', g31'⟩ :=
    (F0.and <| F0'.and <| F1.and <| F1'.and <| F2.and <| F2'.and <| F3.and <| F3'.and <|
      G00.and <| G01.and <| G00'.and <| G01'.and <| G10.and <| G11.and <| G10'.and <|
      G11'.and <| G20.and <| G21.and <| G20'.and <| G21'.and <| G30.and <| G31.and <|
      G30'.and G31').exists
  exact ⟨C, fun r hr ↦ ⟨⟨f0 r hr, f0' r hr⟩, ⟨f1 r hr, f1' r hr⟩, ⟨f2 r hr, f2' r hr⟩,
    ⟨f3 r hr, f3' r hr⟩⟩, fun r hr ↦ ⟨⟨g00 r hr, g01 r hr, g00' r hr, g01' r hr⟩,
    ⟨g10 r hr, g11 r hr, g10' r hr, g11' r hr⟩, ⟨g20 r hr, g21 r hr, g20' r hr, g21' r hr⟩,
    ⟨g30 r hr, g31 r hr, g30' r hr, g31' r hr⟩⟩⟩

end GLSolvability
