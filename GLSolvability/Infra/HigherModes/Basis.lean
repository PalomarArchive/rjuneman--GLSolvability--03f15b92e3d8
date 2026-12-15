/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
import GLSolvability.Infra.HigherModes.BasisColumns

/-!
# The matched global basis of the higher modes

Node H4 of `BLUEPRINT.md` (Proposition 4.4 of the paper): for `k ≥ 2`, four independent
homogeneous solutions `z₁,ₖ, …, z₄,ₖ` of the mode-`k` system (4.9) of type 1 with the envelopes
(4.10) at `0` and at `∞`, and matching envelopes for their derivatives. Indices are `Fin 4`
(`z 0, …, z 3` for the paper's `z₁,ₖ, …, z₄,ₖ`); constants depend on `k`.

* `z 3` is the decaying exponential column of H2; by H3 and K5 it has a nonzero `r^{−2−k}`
  coefficient at `0`.
* `z 0` is the decaying algebraic column `(r^{−k}, −k r^{−k−2}) + …` of H2 minus the multiple of
  `z 3` that cancels its `r^{−2−k}` part at `0`, so it is `O(r^{−k})` at `0`.
* `z 2` is the regular origin column `r^k(1,1) + …` of H1; by H3 and K5 it has a nonzero
  exponentially growing coefficient at `∞`.
* `z 1` is the origin column `r^{k−2}(1,−1) + …` of H1 minus the multiple of `z 2` that cancels its
  exponential growth, so it is `(O(r^k), O(r^{k−2}))` at `∞`. (The paper's proof omits this
  subtraction; the statement is unaffected.)

The envelopes at `0` hold on `(0, 1/2]` and those at `∞` on `[1/2, ∞)`, so that H7 can split at
`1/2`.

## Main results

* `GLSolvability.IsHighModeBasis`: the conclusion, as a predicate (H5–H7 use it).
* `GLSolvability.IsVortexProfile.higher_mode_fundamental_system`
-/

open Set Filter Topology Asymptotics Real

namespace GLSolvability

open HigherModeBasis ModeOneBasis

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

variable {w : ℝ → ℝ}

/-- The conclusion of **paper Proposition 4.4** (blueprint H4) for `z`, with derivatives `z'`, in
mode `k`: the `z i` solve the homogeneous mode-`k` system of type 1 on `(0, ∞)`, the four are
independent, and they satisfy the envelopes (4.10): on `(0, 1/2]` they are `O(r^{−k})`,
`O(r^{k−2})`, `O(r^k)`, `O(r^{−k−2})` with derivatives `O(r^{−k−1})`, `O(r^{k−3})`, `O(r^{k−1})`,
`O(r^{−k−3})`; on `[1/2, ∞)` their components are `(O(r^{−k}), O(r^{−k−2}))`,
`(O(r^k), O(r^{k−2}))`, `(O(r^{-5/2}e^{√2r}), O(r^{-1/2}e^{√2r}))`,
`(O(r^{-5/2}e^{-√2r}), O(r^{-1/2}e^{-√2r}))`, with derivatives `(O(r^{−k−1}), O(r^{−k−3}))`,
`(O(r^{k−1}), O(r^{k−3}))` and the same exponential envelopes. -/
def IsHighModeBasis (w : ℝ → ℝ) (k : ℕ) (z z' : Fin 4 → ℝ → ℝ²) : Prop :=
  (∀ i, IsModeSolution w k 1 (Ioi 0) 0 (z i) (z' i)) ∧
    (∀ c : Fin 4 → ℝ, EqOn (∑ i, c i • z i) 0 (Ioi 0) → c = 0) ∧
    ∃ C : ℝ, (∀ r ∈ Ioc (0 : ℝ) (1 / 2),
        (‖z 0 r‖ ≤ C * r ^ (-(k : ℤ)) ∧ ‖z' 0 r‖ ≤ C * r ^ (-(k : ℤ) - 1)) ∧
        (‖z 1 r‖ ≤ C * r ^ ((k : ℤ) - 2) ∧ ‖z' 1 r‖ ≤ C * r ^ ((k : ℤ) - 3)) ∧
        (‖z 2 r‖ ≤ C * r ^ (k : ℤ) ∧ ‖z' 2 r‖ ≤ C * r ^ ((k : ℤ) - 1)) ∧
        (‖z 3 r‖ ≤ C * r ^ (-(k : ℤ) - 2) ∧ ‖z' 3 r‖ ≤ C * r ^ (-(k : ℤ) - 3))) ∧
      ∀ r, 1 / 2 ≤ r →
        (|z 0 r 0| ≤ C * r ^ (-(k : ℤ)) ∧ |z 0 r 1| ≤ C * r ^ (-(k : ℤ) - 2) ∧
          |z' 0 r 0| ≤ C * r ^ (-(k : ℤ) - 1) ∧ |z' 0 r 1| ≤ C * r ^ (-(k : ℤ) - 3)) ∧
        (|z 1 r 0| ≤ C * r ^ (k : ℤ) ∧ |z 1 r 1| ≤ C * r ^ ((k : ℤ) - 2) ∧
          |z' 1 r 0| ≤ C * r ^ ((k : ℤ) - 1) ∧ |z' 1 r 1| ≤ C * r ^ ((k : ℤ) - 3)) ∧
        (|z 2 r 0| ≤ C * (r ^ (-(5 / 2 : ℝ)) * exp (√2 * r)) ∧
          |z 2 r 1| ≤ C * (r ^ (-(1 / 2 : ℝ)) * exp (√2 * r)) ∧
          |z' 2 r 0| ≤ C * (r ^ (-(5 / 2 : ℝ)) * exp (√2 * r)) ∧
          |z' 2 r 1| ≤ C * (r ^ (-(1 / 2 : ℝ)) * exp (√2 * r))) ∧
        (|z 3 r 0| ≤ C * (r ^ (-(5 / 2 : ℝ)) * exp (-(√2 * r))) ∧
          |z 3 r 1| ≤ C * (r ^ (-(1 / 2 : ℝ)) * exp (-(√2 * r))) ∧
          |z' 3 r 0| ≤ C * (r ^ (-(5 / 2 : ℝ)) * exp (-(√2 * r))) ∧
          |z' 3 r 1| ≤ C * (r ^ (-(1 / 2 : ℝ)) * exp (-(√2 * r))))

/-! ### Combinations -/

/-- A combination is `O(g)` when the vectors with nonzero coefficients are (filters eventually in
`(0, ∞)`). -/
private theorem isBigO_of_eqOn_sum {l : Filter ℝ} (hl : ∀ᶠ r in l, 0 < r) {v : ℝ → ℝ²}
    {u : Fin 4 → ℝ → ℝ²} {c : Fin 4 → ℝ} {g : ℝ → ℝ} (hv : EqOn v (∑ i, c i • u i) (Ioi 0))
    (hu : ∀ i, c i ≠ 0 → u i =O[l] g) : v =O[l] g := by
  have h : ∀ i, (fun r ↦ c i • u i r) =O[l] g := fun i ↦ by
    by_cases hi : c i = 0
    · simp only [hi, zero_smul]; exact isBigO_zero g l
    · exact (hu i hi).const_smul_left (c i)
  refine ((((h 0).add (h 1)).add (h 2)).add (h 3)).congr' ?_ EventuallyEq.rfl
  filter_upwards [hl] with r hr
  rw [hv (mem_Ioi.2 hr)]
  simp [Fin.sum_univ_four]

/-- A component of a combination is `O(g)` at `∞` when the components with nonzero coefficients
are.
Copied from `Infra/ModeOne/Basis.lean`. -/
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

/-- Components of a combination (copied from `Infra/ModeOne/Basis.lean`, where it is private). -/
private theorem apply_of_eqOn_sum {v : ℝ → ℝ²} {U : Fin 4 → ℝ → ℝ²} {d : Fin 4 → ℝ}
    (hv : EqOn v (∑ j, d j • U j) (Ioi 0)) {r : ℝ} (hr : 0 < r) (k : Fin 2) :
    v r k = d 0 * U 0 r k + d 1 * U 1 r k + d 2 * U 2 r k + d 3 * U 3 r k := by
  rw [hv (mem_Ioi.2 hr), sum_four_apply]

/-- `v₁ − μ v₂ = ∑ (d₁ⱼ − μ d₂ⱼ) Uⱼ`.
Copied from `Infra/ModeOne/Basis.lean`. -/
private theorem eqOn_sub_smul {v₁ v₂ : ℝ → ℝ²} {U : Fin 4 → ℝ → ℝ²} {d₁ d₂ : Fin 4 → ℝ} (μ : ℝ)
    (h₁ : EqOn v₁ (∑ j, d₁ j • U j) (Ioi 0)) (h₂ : EqOn v₂ (∑ j, d₂ j • U j) (Ioi 0)) :
    EqOn (v₁ - μ • v₂) (∑ j, (d₁ j - μ * d₂ j) • U j) (Ioi 0) := by
  intro r hr
  ext k
  simp only [sum_four_apply, Pi.sub_apply, Pi.smul_apply, PiLp.sub_apply, PiLp.smul_apply,
    smul_eq_mul]
  rw [apply_of_eqOn_sum h₁ hr k, apply_of_eqOn_sum h₂ hr k]
  ring

/-- Components of `v₁ − μ v₂`. -/
private theorem sub_smul_apply (v₁ v₂ : ℝ → ℝ²) (μ r : ℝ) (j : Fin 2) :
    (v₁ - μ • v₂) r j = v₁ r j - μ * v₂ r j := by
  simp

/-! ### Continuity of the weights -/

private theorem cw_zpow (n : ℤ) : ContinuousOn (fun r : ℝ ↦ r ^ n) (Ioi 0) :=
  (continuousOn_zpow₀ n).mono fun _ hr ↦ Set.mem_compl_singleton_iff.2 (ne_of_gt hr)

private theorem cw_exp (p : ℝ) : ContinuousOn (fun r : ℝ ↦ r ^ p * exp (√2 * r)) (Ioi 0) :=
  (ModeOneInfinity.continuousOn_rpow_const' p).mul (Continuous.continuousOn (by fun_prop))

private theorem cw_exp_neg (p : ℝ) : ContinuousOn (fun r : ℝ ↦ r ^ p * exp (-(√2 * r))) (Ioi 0) :=
  (ModeOneInfinity.continuousOn_rpow_const' p).mul (Continuous.continuousOn (by fun_prop))

/-! ### Independence -/

/-- **Independence** of `U₀ − ν U₃`, `∑ aⱼ Uⱼ` (`a₂ = 0`, `a₁ ≠ 0`), `∑ dⱼ Uⱼ` (`d₂ ≠ 0`), `U₃`:
linear algebra in the independent family `U`. -/
private theorem independence {U z : Fin 4 → ℝ → ℝ²} {a d : Fin 4 → ℝ} {ν : ℝ}
    (hindU : ∀ c : Fin 4 → ℝ, EqOn (∑ i, c i • U i) 0 (Ioi 0) → c = 0)
    (h0 : ∀ r, z 0 r = (U 0 - ν • U 3) r) (h1 : EqOn (z 1) (∑ j, a j • U j) (Ioi 0))
    (ha2 : a 2 = 0) (ha1 : a 1 ≠ 0) (h2 : EqOn (z 2) (∑ j, d j • U j) (Ioi 0)) (hd2 : d 2 ≠ 0)
    (h3 : ∀ r, z 3 r = U 3 r) (c : Fin 4 → ℝ) (hc : EqOn (∑ i, c i • z i) 0 (Ioi 0)) :
    c = 0 := by
  have hc' : ∀ r, 0 < r → ∀ j : Fin 2,
      c 0 * z 0 r j + c 1 * z 1 r j + c 2 * z 2 r j + c 3 * z 3 r j = 0 := by
    intro r hr j
    have := congrArg (fun x : ℝ² ↦ x j) (hc (mem_Ioi.2 hr))
    simp only [sum_four_apply] at this
    simpa using this
  have key := hindU ![c 0 + c 1 * a 0 + c 2 * d 0, c 1 * a 1 + c 2 * d 1,
    c 1 * a 2 + c 2 * d 2, -(ν * c 0) + c 1 * a 3 + c 2 * d 3 + c 3] fun r hr ↦ by
      ext j
      rw [sum_four_apply]
      have h := hc' r hr j
      rw [h0, sub_smul_apply, apply_of_eqOn_sum h1 hr, apply_of_eqOn_sum h2 hr, h3] at h
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons, Pi.zero_apply,
        PiLp.zero_apply]
      linear_combination h
  have k0 := congrFun key 0
  have k1 := congrFun key 1
  have k2 := congrFun key 2
  have k3 := congrFun key 3
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons, Pi.zero_apply, ha2, mul_zero,
    zero_add] at k0 k1 k2 k3
  have hc2 : c 2 = 0 := (mul_eq_zero.1 k2).resolve_right hd2
  rw [hc2, zero_mul, add_zero] at k1
  have hc1 : c 1 = 0 := (mul_eq_zero.1 k1).resolve_right ha1
  rw [hc1, hc2] at k0 k3
  simp only [zero_mul, add_zero] at k0 k3
  rw [k0] at k3
  simp only [mul_zero, neg_zero, zero_add] at k3
  funext i
  fin_cases i
  exacts [k0, hc1, hc2, k3]

/-! ### The matched basis -/

/-- **Paper Proposition 4.4** (blueprint H4): for `k ≥ 2`, the homogeneous mode-`k` system of
type 1 has a matched global basis with the envelopes (4.10) at `0` and `∞` (`IsHighModeBasis`). -/
theorem IsVortexProfile.higher_mode_fundamental_system (hw : IsVortexProfile w) {k : ℕ}
    (hk : 2 ≤ k) : ∃ z z' : Fin 4 → ℝ → ℝ², IsHighModeBasis w k z z' := by
  obtain ⟨u, u', hu, ⟨δ, hδ, Cu, hbu⟩, hindu, hspanu⟩ := hw.exists_highMode_origin_basis hk
  obtain ⟨U, U', hU, ⟨R₀, -, CU, hbU⟩, hindU, hspanU⟩ := hw.exists_highMode_infinity_basis hk
  -- envelopes of the two bases
  obtain ⟨O0, O0', O1, O1', O2, O2', O3, O3', R0, R2⟩ := origin_isBigO hk hδ hbu
  obtain ⟨A00, A01, A00', A01'⟩ := col0_atTop (V := U 0) (V' := U' 0) fun r hr ↦ (hbU r hr).1
  obtain ⟨A10, A11, A10', A11', S0, S1⟩ :=
    col1_atTop (V := U 1) (V' := U' 1) fun r hr ↦ (hbU r hr).2.1
  obtain ⟨A20, A21, A20', A21', -, -⟩ := colExp_atTop (V := U 2) (V' := U' 2)
    (E := fun r ↦ exp (√2 * r)) (s := √2) fun r hr ↦ (hbU r hr).2.2.1
  obtain ⟨A30, A31, A30', A31', P0, P1⟩ := colExp_atTop (V := U 3) (V' := U' 3)
    (E := fun r ↦ exp (-(√2 * r))) (s := -√2) fun r hr ↦ by
      obtain ⟨a, b, c, d⟩ := (hbU r hr).2.2.2
      refine ⟨a, b, ?_, ?_⟩
      · rw [neg_mul, neg_mul, sub_neg_eq_add]; exact c
      · rw [neg_mul, sub_neg_eq_add]; exact d
  -- the coefficients
  obtain ⟨d₁, hd₁, hd₁'⟩ := hspanU (u 1) (u' 1) (hu 1)
  obtain ⟨d₂, hd₂, hd₂'⟩ := hspanU (u 2) (u' 2) (hu 2)
  obtain ⟨e, he, he'⟩ := hspanu (U 3) (U' 3) (hU 3)
  obtain ⟨f, hf, hf'⟩ := hspanu (U 0) (U' 0) (hU 0)
  obtain ⟨hlim₂, hpos₂⟩ := regular_column hk O2 R2
  have hd22 := d22_ne_zero hw hk (hu 2) O2 hlim₂ hpos₂ hd₂ A00 A01 S0 S1 A30 A31
  have he3 := e3_ne_zero hw hk (hU 3) he A30 A31 P0 P1 O1 O2 R0
  set μ := d₁ 2 / d₂ 2 with hμ
  have hμ2 : d₁ 2 - μ * d₂ 2 = 0 := by rw [hμ, div_mul_cancel₀ _ hd22, sub_self]
  set ν := f 3 / e 3 with hν
  have hν3 : f 3 - ν * e 3 = 0 := by rw [hν, div_mul_cancel₀ _ he3, sub_self]
  have hz1U := eqOn_sub_smul μ hd₁ hd₂
  have hz1U' := eqOn_sub_smul μ hd₁' hd₂'
  have hz0u := eqOn_sub_smul ν hf he
  have hz0u' := eqOn_sub_smul ν hf' he'
  have ha1 := coeff1_ne_zero hw hk hu hindu hz1U hμ2 O1 O2 A00 A01 A30 A31
  -- the four solutions
  have hz0 : IsModeSolution w k 1 (Ioi 0) 0 (U 0 - ν • U 3) (U' 0 - ν • U' 3) := by
    have := (hU 0).sub ((hU 3).smul ν)
    rwa [smul_zero, sub_zero] at this
  have hz1 : IsModeSolution w k 1 (Ioi 0) 0 (u 1 - μ • u 2) (u' 1 - μ • u' 2) := by
    have := (hu 1).sub ((hu 2).smul μ)
    rwa [smul_zero, sub_zero] at this
  have hz : ∀ i, IsModeSolution w k 1 (Ioi 0) 0
      (![U 0 - ν • U 3, u 1 - μ • u 2, u 2, U 3] i)
      (![U' 0 - ν • U' 3, u' 1 - μ • u' 2, u' 2, U' 3] i) := by
    intro i
    fin_cases i
    exacts [hz0, hz1, hu 2, hU 3]
  refine ⟨_, _, hz, independence hindU (fun _ ↦ rfl) hz1U hμ2 ha1 hd₂ hd22 (fun _ ↦ rfl), ?_⟩
  -- continuity and positivity of the weights
  have c0 := continuousOn_of_isModeSolution hz0
  have c1 := continuousOn_of_isModeSolution hz1
  have c2 := continuousOn_of_isModeSolution (hu 2)
  have c3 := continuousOn_of_isModeSolution (hU 3)
  have p0 : ∀ n : ℤ, ∀ r ∈ Ioc (0 : ℝ) (1 / 2), 0 < r ^ n := fun n r hr ↦ zpow_pos hr.1 n
  have pi : ∀ n : ℤ, ∀ r : ℝ, 1 / 2 ≤ r → 0 < r ^ n := fun n r hr ↦
    zpow_pos (by linarith) n
  have pe : ∀ p : ℝ, ∀ r : ℝ, 1 / 2 ≤ r → 0 < r ^ p * exp (√2 * r) := fun p r hr ↦ by
    have : 0 < r := by linarith
    positivity
  have pe' : ∀ p : ℝ, ∀ r : ℝ, 1 / 2 ≤ r → 0 < r ^ p * exp (-(√2 * r)) := fun p r hr ↦ by
    have : 0 < r := by linarith
    positivity
  have hpos0 : ∀ᶠ r in 𝓝[>] (0 : ℝ), 0 < r := self_mem_nhdsWithin
  have Z : ∀ {m n : ℤ}, n ≤ m → (fun r : ℝ ↦ r ^ m) =O[𝓝[>] 0] fun r ↦ r ^ n := v_zpow_le
  -- envelopes on `(0, 1/2]`
  have F0 := eventually_bound_origin c0.1 (cw_zpow (-(k : ℤ))) (p0 _)
    (isBigO_of_eqOn_sum hpos0 hz0u fun i hi ↦ by
      fin_cases i
      exacts [O0, O1.trans (Z (by omega)), O2.trans (Z (by omega)), absurd hν3 hi])
  have F0' := eventually_bound_origin c0.2 (cw_zpow (-(k : ℤ) - 1)) (p0 _)
    (isBigO_of_eqOn_sum hpos0 hz0u' fun i hi ↦ by
      fin_cases i
      exacts [O0', O1'.trans (Z (by omega)), O2'.trans (Z (by omega)), absurd hν3 hi])
  have F1 := eventually_bound_origin c1.1 (cw_zpow ((k : ℤ) - 2)) (p0 _)
    (O1.sub ((O2.trans (Z (by omega))).const_smul_left μ))
  have F1' := eventually_bound_origin c1.2 (cw_zpow ((k : ℤ) - 3)) (p0 _)
    (O1'.sub ((O2'.trans (Z (by omega))).const_smul_left μ))
  have F2 := eventually_bound_origin c2.1 (cw_zpow _) (p0 _) O2
  have F2' := eventually_bound_origin c2.2 (cw_zpow _) (p0 _) O2'
  have F3 := eventually_bound_origin c3.1 (cw_zpow (-(k : ℤ) - 2)) (p0 _)
    (isBigO_of_eqOn_sum hpos0 he fun i _ ↦ by
      fin_cases i
      exacts [O0.trans (Z (by omega)), O1.trans (Z (by omega)), O2.trans (Z (by omega)), O3])
  have F3' := eventually_bound_origin c3.2 (cw_zpow (-(k : ℤ) - 3)) (p0 _)
    (isBigO_of_eqOn_sum hpos0 he' fun i _ ↦ by
      fin_cases i
      exacts [O0'.trans (Z (by omega)), O1'.trans (Z (by omega)), O2'.trans (Z (by omega)),
        O3'])
  -- envelopes on `[1/2, ∞)`
  have W : ∀ {m n : ℤ}, m ≤ n → (fun r : ℝ ↦ r ^ m) =O[atTop] fun r ↦ r ^ n := w_zpow_le
  have G0 : ∀ j : Fin 2, ∀ {n : ℤ}, (fun r ↦ U 0 r j) =O[atTop] (fun r ↦ r ^ n) →
      (fun r ↦ U 3 r j) =O[atTop] (fun r ↦ r ^ n) →
      ∀ᶠ C in atTop, ∀ r, 1 / 2 ≤ r → |(U 0 - ν • U 3) r j| ≤ C * r ^ n := fun j n h0 h3 ↦
    eventually_bound_atTop (continuousOn_apply c0.1 j) (cw_zpow _) (pi _)
      ((h0.sub (h3.const_mul_left ν)).congr_left fun r ↦ (sub_smul_apply _ _ _ _ _).symm)
  have G0' : ∀ j : Fin 2, ∀ {n : ℤ}, (fun r ↦ U' 0 r j) =O[atTop] (fun r ↦ r ^ n) →
      (fun r ↦ U' 3 r j) =O[atTop] (fun r ↦ r ^ n) →
      ∀ᶠ C in atTop, ∀ r, 1 / 2 ≤ r → |(U' 0 - ν • U' 3) r j| ≤ C * r ^ n := fun j n h0 h3 ↦
    eventually_bound_atTop (continuousOn_apply c0.2 j) (cw_zpow _) (pi _)
      ((h0.sub (h3.const_mul_left ν)).congr_left fun r ↦ (sub_smul_apply _ _ _ _ _).symm)
  have G00 := G0 0 A00 (A30.trans (w_Gm_zpow _ _))
  have G01 := G0 1 A01 (A31.trans (w_Gm_zpow _ _))
  have G00' := G0' 0 A00' (A30'.trans (w_Gm_zpow _ _))
  have G01' := G0' 1 A01' (A31'.trans (w_Gm_zpow _ _))
  have G10 := eventually_bound_atTop (continuousOn_apply c1.1 0) (cw_zpow (k : ℤ)) (pi _)
    (isBigO_apply_of_eqOn_sum hz1U 0 fun j hj ↦ by
      fin_cases j
      exacts [A00.trans (W (by omega)), A10, absurd hμ2 hj, A30.trans (w_Gm_zpow _ _)])
  have G11 := eventually_bound_atTop (continuousOn_apply c1.1 1) (cw_zpow ((k : ℤ) - 2)) (pi _)
    (isBigO_apply_of_eqOn_sum hz1U 1 fun j hj ↦ by
      fin_cases j
      exacts [A01.trans (W (by omega)), A11, absurd hμ2 hj, A31.trans (w_Gm_zpow _ _)])
  have G10' := eventually_bound_atTop (continuousOn_apply c1.2 0) (cw_zpow ((k : ℤ) - 1)) (pi _)
    (isBigO_apply_of_eqOn_sum hz1U' 0 fun j hj ↦ by
      fin_cases j
      exacts [A00'.trans (W (by omega)), A10', absurd hμ2 hj, A30'.trans (w_Gm_zpow _ _)])
  have G11' := eventually_bound_atTop (continuousOn_apply c1.2 1) (cw_zpow ((k : ℤ) - 3)) (pi _)
    (isBigO_apply_of_eqOn_sum hz1U' 1 fun j hj ↦ by
      fin_cases j
      exacts [A01'.trans (W (by omega)), A11', absurd hμ2 hj, A31'.trans (w_Gm_zpow _ _)])
  have G20 := eventually_bound_atTop (continuousOn_apply c2.1 0) (cw_exp (-(5 / 2 : ℝ)))
    (pe _)
    (isBigO_apply_of_eqOn_sum hd₂ 0 fun j _ ↦ by
      fin_cases j
      exacts [A00.trans (w_zpow_Gp _ _), A10.trans (w_zpow_Gp _ _), A20,
        A30.trans w_exp_neg_le_exp])
  have G21 := eventually_bound_atTop (continuousOn_apply c2.1 1) (cw_exp (-(1 / 2 : ℝ)))
    (pe _)
    (isBigO_apply_of_eqOn_sum hd₂ 1 fun j _ ↦ by
      fin_cases j
      exacts [A01.trans (w_zpow_Gp _ _), A11.trans (w_zpow_Gp _ _), A21,
        A31.trans w_exp_neg_le_exp])
  have G20' := eventually_bound_atTop (continuousOn_apply c2.2 0) (cw_exp (-(5 / 2 : ℝ)))
    (pe _)
    (isBigO_apply_of_eqOn_sum hd₂' 0 fun j _ ↦ by
      fin_cases j
      exacts [A00'.trans (w_zpow_Gp _ _), A10'.trans (w_zpow_Gp _ _), A20',
        A30'.trans w_exp_neg_le_exp])
  have G21' := eventually_bound_atTop (continuousOn_apply c2.2 1) (cw_exp (-(1 / 2 : ℝ)))
    (pe _)
    (isBigO_apply_of_eqOn_sum hd₂' 1 fun j _ ↦ by
      fin_cases j
      exacts [A01'.trans (w_zpow_Gp _ _), A11'.trans (w_zpow_Gp _ _), A21',
        A31'.trans w_exp_neg_le_exp])
  have G30 := eventually_bound_atTop (continuousOn_apply c3.1 0) (cw_exp_neg _) (pe' _) A30
  have G31 := eventually_bound_atTop (continuousOn_apply c3.1 1) (cw_exp_neg _) (pe' _) A31
  have G30' := eventually_bound_atTop (continuousOn_apply c3.2 0) (cw_exp_neg _) (pe' _) A30'
  have G31' := eventually_bound_atTop (continuousOn_apply c3.2 1) (cw_exp_neg _) (pe' _) A31'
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
