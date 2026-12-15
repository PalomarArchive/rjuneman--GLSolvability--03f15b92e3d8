/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
import GLSolvability.Infra.HigherModes.Nondegeneracy
import GLSolvability.Infra.ModeOne.BasisWeights

/-!
# Asymptotic weights for the matched higher-mode basis

Node H4 of `BLUEPRINT.md` (Proposition 4.4 of the paper).

Comparisons between the integer-power weights `r ^ n` (`n : ℤ`) at `0⁺` and at `∞`, and with the
exponential envelopes `r^p e^{±√2 r}`; the columns of H1 at `0⁺` and of H2 at `∞` as
`Asymptotics.IsBigO`, with the remainders used for the signs of the coefficients.

## Main results

* `v_zpow_le`
* `v_zpow_isLittleO`
* `v_zpow_tendsto`
* `v_zpow_inv`
* `w_zpow_le`
* `w_zpow_isLittleO`
* `w_zpow_one`
* `w_zpow_Gp`
* `w_Gm_zpow`
* `eulerBasis_apply`
* `origin_isBigO`
* `col0_atTop`
* `col1_atTop`
* `colExp_atTop`
-/

open Set Filter Topology Asymptotics Real

namespace GLSolvability.HigherModeBasis

open ModeOneBasis HigherModeOrigin

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

/-! ### Integer powers at `0⁺` -/

/-- At `0⁺`, `r^m = O(r^n)` for `n ≤ m`. -/
theorem v_zpow_le {m n : ℤ} (h : n ≤ m) : (fun r : ℝ ↦ r ^ m) =O[𝓝[>] 0] fun r ↦ r ^ n :=
  isBigO_origin_of_le 1 (fun r hr ↦ by
    rw [Real.norm_eq_abs, abs_of_pos (zpow_pos hr.1 _), one_mul]
    exact zpow_le_zpow_right_of_le_one₀ hr.1 (by linarith [hr.2]) h)
    fun r hr ↦ (zpow_pos hr.1 _).le

/-- At `0⁺`, `r^m = o(r^n)` for `n < m`. -/
theorem v_zpow_isLittleO {m n : ℤ} (h : n < m) :
    (fun r : ℝ ↦ r ^ m) =o[𝓝[>] 0] fun r ↦ r ^ n := by
  have hlim : (fun r : ℝ ↦ r) =o[𝓝[>] 0] fun _ ↦ (1 : ℝ) :=
    (isLittleO_one_iff ℝ).2 (tendsto_nhdsWithin_of_tendsto_nhds (continuous_id.tendsto' 0 0 rfl))
  refine (v_zpow_le (show n + 1 ≤ m by omega)).trans_isLittleO ?_
  refine (hlim.mul_isBigO (isBigO_refl (fun r : ℝ ↦ r ^ n) _)).congr' ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r)
    rw [zpow_add_one₀ hr.ne', mul_comm]
  · exact Eventually.of_forall fun r ↦ one_mul _

/-- At `0⁺`, `r^n → 0` for `0 < n`. -/
theorem v_zpow_tendsto {n : ℤ} (h : 0 < n) : Tendsto (fun r : ℝ ↦ r ^ n) (𝓝[>] 0) (𝓝 0) :=
  (isLittleO_one_iff ℝ).1 ((v_zpow_isLittleO h).congr_right fun r ↦ zpow_zero r)

/-- At `0⁺`, `r^m = O(r⁻¹)` for `-1 ≤ m`. -/
theorem v_zpow_inv {m : ℤ} (h : -1 ≤ m) : (fun r : ℝ ↦ r ^ m) =O[𝓝[>] 0] fun r ↦ r⁻¹ :=
  (v_zpow_le h).congr_right fun r ↦ zpow_neg_one r

/-! ### Integer powers and exponentials at `∞` -/

/-- At `∞`, `r^m = O(r^n)` for `m ≤ n`. -/
theorem w_zpow_le {m n : ℤ} (h : m ≤ n) : (fun r : ℝ ↦ r ^ m) =O[atTop] fun r ↦ r ^ n :=
  IsBigO.of_bound 1 (eventually_atTop.2 ⟨1, fun r hr ↦ by
    have h0 : 0 < r := by linarith
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (zpow_pos h0 _),
      abs_of_pos (zpow_pos h0 _), one_mul]
    exact zpow_le_zpow_right₀ hr h⟩)

/-- At `∞`, `r^m = o(r^n)` for `m < n`. -/
theorem w_zpow_isLittleO {m n : ℤ} (h : m < n) : (fun r : ℝ ↦ r ^ m) =o[atTop] fun r ↦ r ^ n := by
  have hlim : (fun r : ℝ ↦ r⁻¹) =o[atTop] fun _ ↦ (1 : ℝ) :=
    (isLittleO_one_iff ℝ).2 tendsto_inv_atTop_zero
  refine (w_zpow_le (show m ≤ n - 1 by omega)).trans_isLittleO ?_
  refine (hlim.mul_isBigO (isBigO_refl (fun r : ℝ ↦ r ^ n) _)).congr' ?_ ?_
  · filter_upwards [eventually_gt_atTop 0] with r hr
    rw [zpow_sub_one₀ hr.ne', mul_comm]
  · exact Eventually.of_forall fun r ↦ one_mul _

/-- At `∞`, integer powers are bounded when nonpositive. -/
theorem w_zpow_one {m : ℤ} (h : m ≤ 0) : (fun r : ℝ ↦ r ^ m) =O[atTop] fun _ ↦ (1 : ℝ) :=
  (w_zpow_le h).congr_right fun r ↦ zpow_zero r

/-- At `∞`, every integer power is `O(r^p e^{√2 r})`. -/
theorem w_zpow_Gp (n : ℤ) (p : ℝ) :
    (fun r : ℝ ↦ r ^ n) =O[atTop] fun r ↦ r ^ p * exp (√2 * r) := by
  have h := (isLittleO_rpow_exp_pos_mul_atTop ((n : ℝ) - p)
    (by positivity : (0 : ℝ) < √2)).isBigO.mul (isBigO_refl (fun r : ℝ ↦ r ^ p) atTop)
  refine h.congr' ?_ ?_
  · filter_upwards [eventually_gt_atTop 0] with r hr
    rw [← Real.rpow_add hr, sub_add_cancel, Real.rpow_intCast]
  · exact Eventually.of_forall fun r ↦ mul_comm _ _

/-- At `∞`, `r^p e^{−√2 r}` is `O` of every integer power. -/
theorem w_Gm_zpow (p : ℝ) (n : ℤ) :
    (fun r : ℝ ↦ r ^ p * exp (-(√2 * r))) =O[atTop] fun r ↦ r ^ n := by
  have h := (isLittleO_rpow_exp_pos_mul_atTop (p - (n : ℝ))
    (by positivity : (0 : ℝ) < √2)).isBigO.mul
    (isBigO_refl (fun r : ℝ ↦ r ^ (n : ℝ) * exp (-(√2 * r))) atTop)
  refine h.congr' ?_ ?_
  · filter_upwards [eventually_gt_atTop 0] with r hr
    rw [← mul_assoc, ← Real.rpow_add hr, sub_add_cancel]
  · filter_upwards [eventually_gt_atTop 0] with r hr
    rw [mul_left_comm, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one, Real.rpow_intCast]

/-- `f = L + O(r^n)` with `L = O(r^m)`, `n ≤ m`, is `O(r^m)` at `∞`. -/
private theorem w_of_sub {f L : ℝ → ℝ} {R C : ℝ} {m n : ℤ} (hmn : n ≤ m)
    (hL : L =O[atTop] fun r ↦ r ^ m) (h : ∀ r, R ≤ r → |f r - L r| ≤ C * r ^ n) :
    f =O[atTop] fun r ↦ r ^ m :=
  isBigO_of_sub (isBigO_sub_of_le h) hL (w_zpow_le hmn)

/-! ### The Euler columns -/

/-- A multiple of a fixed vector inherits the bound of its coefficient. -/
private theorem isBigO_smul_vec {l : Filter ℝ} {a g : ℝ → ℝ} (v : ℝ²) (h : a =O[l] g) :
    (fun r ↦ a r • v) =O[l] g :=
  (isBigO_of_le' l (c := ‖v‖) fun r ↦ by rw [norm_smul, mul_comm]).trans h

/-- The Euler columns for `k ≥ 2` and their derivatives, as `O` of their powers (any filter). -/
private theorem eulerBasis_isBigO {k : ℕ} (hk : 2 ≤ k) (l : Filter ℝ) :
    (eulerBasis k 0 =O[l] fun r ↦ r ^ (-(k : ℤ))) ∧
    (eulerBasisDeriv k 0 =O[l] fun r ↦ r ^ (-(k : ℤ) - 1)) ∧
    (eulerBasis k 1 =O[l] fun r ↦ r ^ ((k : ℤ) - 2)) ∧
    (eulerBasisDeriv k 1 =O[l] fun r ↦ r ^ ((k : ℤ) - 3)) ∧
    (eulerBasis k 2 =O[l] fun r ↦ r ^ (k : ℤ)) ∧
    (eulerBasisDeriv k 2 =O[l] fun r ↦ r ^ ((k : ℤ) - 1)) ∧
    (eulerBasis k 3 =O[l] fun r ↦ r ^ (-(k : ℤ) - 2)) ∧
    (eulerBasisDeriv k 3 =O[l] fun r ↦ r ^ (-(k : ℤ) - 3)) := by
  have hk1 : k ≠ 1 := by omega
  have e1 : eulerBasis k 1 = fun r ↦ r ^ ((k : ℤ) - 2) • !₂[(1 : ℝ), -1] := by
    funext r
    simp only [eulerBasis, Matrix.cons_val_one, Matrix.cons_val_zero, if_neg hk1]
  have e1' : eulerBasisDeriv k 1 =
      fun r ↦ (((k : ℝ) - 2) * r ^ ((k : ℤ) - 3)) • !₂[(1 : ℝ), -1] := by
    funext r
    simp only [eulerBasisDeriv, Matrix.cons_val_one, Matrix.cons_val_zero, if_neg hk1]
  refine ⟨isBigO_smul_vec _ (isBigO_refl _ _),
    isBigO_smul_vec _ ((isBigO_refl _ _).const_mul_left _), ?_, ?_,
    isBigO_smul_vec _ (isBigO_refl _ _),
    isBigO_smul_vec _ ((isBigO_refl _ _).const_mul_left _),
    isBigO_smul_vec _ (isBigO_refl _ _),
    isBigO_smul_vec _ ((isBigO_refl _ _).const_mul_left _)⟩
  · rw [e1]; exact isBigO_smul_vec _ (isBigO_refl _ _)
  · rw [e1']; exact isBigO_smul_vec _ ((isBigO_refl _ _).const_mul_left _)

/-- The components of the Euler columns used for the signs of the coefficients. -/
theorem eulerBasis_apply {k : ℕ} (r : ℝ) :
    eulerBasis k 0 r 0 = r ^ (-(k : ℤ)) ∧ eulerBasis k 0 r 1 = -r ^ (-(k : ℤ)) ∧
      eulerBasis k 2 r 0 = r ^ (k : ℤ) ∧ eulerBasis k 2 r 1 = r ^ (k : ℤ) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [eulerBasis]

/-! ### H1's columns at `0⁺` -/

/-- Copied from `Infra/ModeOne/BasisColumns.lean`, where it is private. -/
private theorem isBigO_origin_of_sub {v e : ℝ → ℝ²} {M : ℝ → ℝ} {δ C : ℝ} (hδ : 0 < δ)
    (h : ∀ r ∈ Ioc 0 δ, ‖v r - e r‖ ≤ C * M r) : (fun r ↦ v r - e r) =O[𝓝[>] 0] M :=
  IsBigO.of_bound |C| (eventually_of_mem (Ioc_mem_nhdsGT hδ) fun r hr ↦ by
    rw [Real.norm_eq_abs (M r)]
    exact (h r hr).trans ((le_abs_self _).trans (abs_mul C (M r)).le))

/-- Copied from `Infra/ModeOne/BasisColumns.lean`, where it is private. -/
private theorem isBigO_of_sub' {l : Filter ℝ} {v e : ℝ → ℝ²} {M g : ℝ → ℝ}
    (h : (fun r ↦ v r - e r) =O[l] M) (he : e =O[l] g) (hM : M =O[l] g) : v =O[l] g :=
  ((h.trans hM).add he).congr_left fun _ ↦ sub_add_cancel _ _

/-- The remainder of H1's column `0` (with the `|log r|` of `k = 2`) is at most `|C| r^{1−k}`. -/
private theorem rem0_le {k : ℕ} {r C : ℝ} (hr0 : 0 < r) (hr2 : r ≤ 1 / 2) :
    C * (r ^ (2 - (k : ℤ)) * (if k = 2 then |log r| else 1)) ≤ |C| * r ^ (1 - (k : ℤ)) := by
  obtain ⟨l1, l2⟩ := logFactor_facts (k := k) hr0 hr2
  have hk0 := zpow_pos hr0 (k : ℤ)
  rw [zpow_sub₀ hr0.ne', zpow_sub₀ hr0.ne', zpow_ofNat, zpow_one, div_mul_eq_mul_div]
  have hX : 0 ≤ r ^ 2 * (if k = 2 then |log r| else 1) / r ^ (k : ℤ) := by positivity
  exact (mul_le_mul_of_nonneg_right (le_abs_self C) hX).trans
    (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right l2 hk0.le) (abs_nonneg C))

/-- **H1's columns at `0⁺`** as `O` statements, with the remainders of columns `0` and `2`. -/
theorem origin_isBigO {k : ℕ} (hk : 2 ≤ k) {u u' : Fin 4 → ℝ → ℝ²} {δ C : ℝ}
    (hδ : δ ∈ Ioc (0 : ℝ) (1 / 2))
    (hb : ∀ r ∈ Ioc 0 δ,
      (‖u 0 r - eulerBasis k 0 r‖ ≤ C * (r ^ (2 - (k : ℤ)) * (if k = 2 then |log r| else 1)) ∧
        ‖u' 0 r - eulerBasisDeriv k 0 r‖ ≤ C * r ^ (1 - (k : ℤ))) ∧
      (‖u 1 r - eulerBasis k 1 r‖ ≤ C * r ^ (k : ℤ) ∧
        ‖u' 1 r - eulerBasisDeriv k 1 r‖ ≤ C * r ^ ((k : ℤ) - 1)) ∧
      (‖u 2 r - eulerBasis k 2 r‖ ≤ C * r ^ ((k : ℤ) + 2) ∧
        ‖u' 2 r - eulerBasisDeriv k 2 r‖ ≤ C * r ^ ((k : ℤ) + 1)) ∧
      (‖u 3 r - eulerBasis k 3 r‖ ≤ C * r ^ (-(k : ℤ)) ∧
        ‖u' 3 r - eulerBasisDeriv k 3 r‖ ≤ C * r ^ (-(k : ℤ) - 1))) :
    (u 0 =O[𝓝[>] 0] fun r ↦ r ^ (-(k : ℤ))) ∧ (u' 0 =O[𝓝[>] 0] fun r ↦ r ^ (-(k : ℤ) - 1)) ∧
    (u 1 =O[𝓝[>] 0] fun r ↦ r ^ ((k : ℤ) - 2)) ∧ (u' 1 =O[𝓝[>] 0] fun r ↦ r ^ ((k : ℤ) - 3)) ∧
    (u 2 =O[𝓝[>] 0] fun r ↦ r ^ (k : ℤ)) ∧ (u' 2 =O[𝓝[>] 0] fun r ↦ r ^ ((k : ℤ) - 1)) ∧
    (u 3 =O[𝓝[>] 0] fun r ↦ r ^ (-(k : ℤ) - 2)) ∧
    (u' 3 =O[𝓝[>] 0] fun r ↦ r ^ (-(k : ℤ) - 3)) ∧
    ((fun r ↦ u 0 r - eulerBasis k 0 r) =O[𝓝[>] 0] fun r ↦ r ^ (1 - (k : ℤ))) ∧
    ((fun r ↦ u 2 r - eulerBasis k 2 r) =O[𝓝[>] 0] fun r ↦ r ^ ((k : ℤ) + 2)) := by
  obtain ⟨e0, e0', e1, e1', e2, e2', e3, e3'⟩ := eulerBasis_isBigO hk (𝓝[>] 0)
  have r0 := isBigO_origin_of_sub (M := fun r ↦ r ^ (1 - (k : ℤ))) hδ.1 fun r hr ↦
    (hb r hr).1.1.trans (rem0_le hr.1 (hr.2.trans hδ.2))
  have r0' := isBigO_origin_of_sub (M := fun r ↦ r ^ (1 - (k : ℤ))) hδ.1 fun r hr ↦ (hb r hr).1.2
  have r1 := isBigO_origin_of_sub (M := fun r ↦ r ^ (k : ℤ)) hδ.1 fun r hr ↦ (hb r hr).2.1.1
  have r1' := isBigO_origin_of_sub (M := fun r ↦ r ^ ((k : ℤ) - 1)) hδ.1 fun r hr ↦
    (hb r hr).2.1.2
  have r2 := isBigO_origin_of_sub (M := fun r ↦ r ^ ((k : ℤ) + 2)) hδ.1 fun r hr ↦
    (hb r hr).2.2.1.1
  have r2' := isBigO_origin_of_sub (M := fun r ↦ r ^ ((k : ℤ) + 1)) hδ.1 fun r hr ↦
    (hb r hr).2.2.1.2
  have r3 := isBigO_origin_of_sub (M := fun r ↦ r ^ (-(k : ℤ))) hδ.1 fun r hr ↦
    (hb r hr).2.2.2.1
  have r3' := isBigO_origin_of_sub (M := fun r ↦ r ^ (-(k : ℤ) - 1)) hδ.1 fun r hr ↦
    (hb r hr).2.2.2.2
  exact ⟨isBigO_of_sub' r0 e0 (v_zpow_le (by omega)), isBigO_of_sub' r0' e0' (v_zpow_le (by omega)),
    isBigO_of_sub' r1 e1 (v_zpow_le (by omega)), isBigO_of_sub' r1' e1' (v_zpow_le (by omega)),
    isBigO_of_sub' r2 e2 (v_zpow_le (by omega)), isBigO_of_sub' r2' e2' (v_zpow_le (by omega)),
    isBigO_of_sub' r3 e3 (v_zpow_le (by omega)), isBigO_of_sub' r3' e3' (v_zpow_le (by omega)),
    r0, r2⟩

/-! ### H2's columns at `∞` -/

/-- H2's decaying algebraic column. -/
theorem col0_atTop {k : ℕ} {V V' : ℝ → ℝ²} {R C : ℝ}
    (h : ∀ r, R ≤ r → |V r 0 - r ^ (-(k : ℤ))| ≤ C * r ^ (-(k : ℤ) - 2) ∧
      |V r 1 + k * r ^ (-(k : ℤ) - 2)| ≤ C * r ^ (-(k : ℤ) - 4) ∧
      |V' r 0 + k * r ^ (-(k : ℤ) - 1)| ≤ C * r ^ (-(k : ℤ) - 3) ∧
      |V' r 1 - k * (k + 2) * r ^ (-(k : ℤ) - 3)| ≤ C * r ^ (-(k : ℤ) - 5)) :
    ((fun r ↦ V r 0) =O[atTop] fun r ↦ r ^ (-(k : ℤ))) ∧
    ((fun r ↦ V r 1) =O[atTop] fun r ↦ r ^ (-(k : ℤ) - 2)) ∧
    ((fun r ↦ V' r 0) =O[atTop] fun r ↦ r ^ (-(k : ℤ) - 1)) ∧
    ((fun r ↦ V' r 1) =O[atTop] fun r ↦ r ^ (-(k : ℤ) - 3)) :=
  ⟨w_of_sub (L := fun r ↦ r ^ (-(k : ℤ))) (n := -(k : ℤ) - 2) (by omega) (isBigO_refl _ _)
      fun r hr ↦ (h r hr).1,
    w_of_sub (L := fun r ↦ -(k * r ^ (-(k : ℤ) - 2))) (n := -(k : ℤ) - 4) (by omega)
      ((isBigO_refl _ _).const_mul_left _).neg_left
      fun r hr ↦ by rw [sub_neg_eq_add]; exact (h r hr).2.1,
    w_of_sub (L := fun r ↦ -(k * r ^ (-(k : ℤ) - 1))) (n := -(k : ℤ) - 3) (by omega)
      ((isBigO_refl _ _).const_mul_left _).neg_left
      fun r hr ↦ by rw [sub_neg_eq_add]; exact (h r hr).2.2.1,
    w_of_sub (L := fun r ↦ k * (k + 2) * r ^ (-(k : ℤ) - 3)) (n := -(k : ℤ) - 5)
      (by omega)
      ((isBigO_refl _ _).const_mul_left _) fun r hr ↦ (h r hr).2.2.2⟩

/-- H2's growing algebraic column, with the remainders of its components. -/
theorem col1_atTop {k : ℕ} {V V' : ℝ → ℝ²} {R C : ℝ}
    (h : ∀ r, R ≤ r → |V r 0 - r ^ (k : ℤ)| ≤ C * r ^ ((k : ℤ) - 2) ∧
      |V r 1 + k * r ^ ((k : ℤ) - 2)| ≤ C * r ^ ((k : ℤ) - 4) ∧
      |V' r 0 - k * r ^ ((k : ℤ) - 1)| ≤ C * r ^ ((k : ℤ) - 3) ∧
      |V' r 1 + k * (k - 2) * r ^ ((k : ℤ) - 3)| ≤ C * r ^ ((k : ℤ) - 5)) :
    ((fun r ↦ V r 0) =O[atTop] fun r ↦ r ^ (k : ℤ)) ∧
    ((fun r ↦ V r 1) =O[atTop] fun r ↦ r ^ ((k : ℤ) - 2)) ∧
    ((fun r ↦ V' r 0) =O[atTop] fun r ↦ r ^ ((k : ℤ) - 1)) ∧
    ((fun r ↦ V' r 1) =O[atTop] fun r ↦ r ^ ((k : ℤ) - 3)) ∧
    ((fun r ↦ V r 0 - r ^ (k : ℤ)) =O[atTop] fun r ↦ r ^ ((k : ℤ) - 2)) ∧
    ((fun r ↦ V r 1 - -(k * r ^ ((k : ℤ) - 2))) =O[atTop] fun r ↦ r ^ ((k : ℤ) - 4)) :=
  ⟨w_of_sub (L := fun r ↦ r ^ (k : ℤ)) (n := (k : ℤ) - 2) (by omega) (isBigO_refl _ _)
      fun r hr ↦ (h r hr).1,
    w_of_sub (L := fun r ↦ -(k * r ^ ((k : ℤ) - 2))) (n := (k : ℤ) - 4) (by omega)
      ((isBigO_refl _ _).const_mul_left _).neg_left
      fun r hr ↦ by rw [sub_neg_eq_add]; exact (h r hr).2.1,
    w_of_sub (L := fun r ↦ k * r ^ ((k : ℤ) - 1)) (n := (k : ℤ) - 3) (by omega)
      ((isBigO_refl _ _).const_mul_left _) fun r hr ↦ (h r hr).2.2.1,
    w_of_sub (L := fun r ↦ -(k * (k - 2) * r ^ ((k : ℤ) - 3))) (n := (k : ℤ) - 5)
      (by omega)
      ((isBigO_refl _ _).const_mul_left _).neg_left
      fun r hr ↦ by rw [sub_neg_eq_add]; exact (h r hr).2.2.2,
    isBigO_sub_of_le (L := fun r ↦ r ^ (k : ℤ)) fun r hr ↦ (h r hr).1,
    isBigO_sub_of_le (L := fun r ↦ -(k * r ^ ((k : ℤ) - 2))) fun r hr ↦ by
      rw [sub_neg_eq_add]; exact (h r hr).2.1⟩

/-- An exponential column of H2 (leading term `(k r^{-5/2} E, r^{-1/2} E)`) obeys its envelopes. -/
theorem colExp_atTop {k : ℕ} {V V' : ℝ → ℝ²} {E : ℝ → ℝ} {s R C : ℝ}
    (h : ∀ r, R ≤ r →
      |V r 0 - k * (r ^ (-(5 / 2 : ℝ)) * E r)| ≤ C * (r ^ (-(7 / 2 : ℝ)) * E r) ∧
      |V r 1 - r ^ (-(1 / 2 : ℝ)) * E r| ≤ C * (r ^ (-(3 / 2 : ℝ)) * E r) ∧
      |V' r 0 - s * k * (r ^ (-(5 / 2 : ℝ)) * E r)| ≤ C * (r ^ (-(7 / 2 : ℝ)) * E r) ∧
      |V' r 1 - s * (r ^ (-(1 / 2 : ℝ)) * E r)| ≤ C * (r ^ (-(3 / 2 : ℝ)) * E r)) :
    ((fun r ↦ V r 0) =O[atTop] fun r ↦ r ^ (-(5 / 2 : ℝ)) * E r) ∧
    ((fun r ↦ V r 1) =O[atTop] fun r ↦ r ^ (-(1 / 2 : ℝ)) * E r) ∧
    ((fun r ↦ V' r 0) =O[atTop] fun r ↦ r ^ (-(5 / 2 : ℝ)) * E r) ∧
    ((fun r ↦ V' r 1) =O[atTop] fun r ↦ r ^ (-(1 / 2 : ℝ)) * E r) ∧
    ((fun r ↦ V r 0 - k * (r ^ (-(5 / 2 : ℝ)) * E r)) =o[atTop]
      fun r ↦ r ^ (-(5 / 2 : ℝ)) * E r) ∧
    ((fun r ↦ V r 1 - r ^ (-(1 / 2 : ℝ)) * E r) =o[atTop]
      fun r ↦ r ^ (-(1 / 2 : ℝ)) * E r) := by
  have o5 := w_rpow_isLittleO E (a := -(5 / 2)) (b := -(7 / 2)) (by norm_num)
  have o1 := w_rpow_isLittleO E (a := -(1 / 2)) (b := -(3 / 2)) (by norm_num)
  have a0 := isBigO_sub_of_le (f := fun r ↦ V r 0)
    (L := fun r ↦ k * (r ^ (-(5 / 2 : ℝ)) * E r)) fun r hr ↦ (h r hr).1
  have a1 := isBigO_sub_of_le (f := fun r ↦ V r 1) (L := fun r ↦ r ^ (-(1 / 2 : ℝ)) * E r)
    fun r hr ↦ (h r hr).2.1
  have a2 := isBigO_sub_of_le (f := fun r ↦ V' r 0)
    (L := fun r ↦ s * k * (r ^ (-(5 / 2 : ℝ)) * E r)) fun r hr ↦ (h r hr).2.2.1
  have a3 := isBigO_sub_of_le (f := fun r ↦ V' r 1)
    (L := fun r ↦ s * (r ^ (-(1 / 2 : ℝ)) * E r)) fun r hr ↦ (h r hr).2.2.2
  exact ⟨isBigO_of_sub a0 ((isBigO_refl _ _).const_mul_left _) o5.isBigO,
    isBigO_of_sub a1 (isBigO_refl _ _) o1.isBigO,
    isBigO_of_sub a2 ((isBigO_refl _ _).const_mul_left _) o5.isBigO,
    isBigO_of_sub a3 ((isBigO_refl _ _).const_mul_left s) o1.isBigO,
    a0.trans_isLittleO o5, a1.trans_isLittleO o1⟩

end GLSolvability.HigherModeBasis
