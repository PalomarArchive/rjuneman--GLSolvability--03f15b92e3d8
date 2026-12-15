/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
import GLSolvability.Infra.ModeOne.BasisWeights

/-!
# Columns and coefficients of the matched mode-one basis

Node T5 of `BLUEPRINT.md` (Proposition 3.4 of the paper).

* The envelopes of T2's columns at `0⁺` and of T3's columns at `∞` as `Asymptotics.IsBigO`.
* `d22_ne_zero`: the regular origin column `u₂ = r(1,1) + O(r³)` has a nonzero component on the
  growing exponential column of T3 (K5 makes `u₂` positive, so its `r` and `−r⁻¹` growth cancel,
  and then T4 forbids a bounded `u₂`).
* `e3_ne_zero`: the decaying exponential column `U₃` has a nonzero `r⁻³` component at `0` (K5 makes
  `U₃` positive, so its `r⁻¹ log r (1, −1)` part vanishes, and then T4 forbids `U₃ = O(r⁻¹)`).

## Main results

* `origin_isBigO`
* `col0_atTop`
* `col1_atTop`
* `colExp_atTop`
* `d22_ne_zero`
* `e3_ne_zero`
-/

open Set Filter Topology Asymptotics Real

namespace GLSolvability.ModeOneBasis

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

variable {w : ℝ → ℝ}

/-! ### T2's columns at `0⁺` -/

private theorem isBigO_origin_of_sub {v e : ℝ → ℝ²} {M : ℝ → ℝ} {δ C : ℝ} (hδ : 0 < δ)
    (h : ∀ r ∈ Ioc 0 δ, ‖v r - e r‖ ≤ C * M r) : (fun r ↦ v r - e r) =O[𝓝[>] 0] M :=
  IsBigO.of_bound |C| (eventually_of_mem (Ioc_mem_nhdsGT hδ) fun r hr ↦ by
    rw [Real.norm_eq_abs (M r)]
    exact (h r hr).trans ((le_abs_self _).trans (abs_mul C (M r)).le))

private theorem isBigO_of_sub' {l : Filter ℝ} {v e : ℝ → ℝ²} {M g : ℝ → ℝ}
    (h : (fun r ↦ v r - e r) =O[l] M) (he : e =O[l] g) (hM : M =O[l] g) : v =O[l] g :=
  ((h.trans hM).add he).congr_left fun _ ↦ sub_add_cancel _ _

private theorem eulerBasis_isBigO :
    (eulerBasis 1 0 =O[𝓝[>] 0] fun r ↦ r⁻¹) ∧ (eulerBasisDeriv 1 0 =O[𝓝[>] 0] fun r ↦ (r ^ 2)⁻¹) ∧
    (eulerBasis 1 1 =O[𝓝[>] 0] fun r ↦ |log r| / r) ∧
    (eulerBasisDeriv 1 1 =O[𝓝[>] 0] fun r ↦ |log r| / r ^ 2) ∧
    (eulerBasis 1 2 =O[𝓝[>] 0] fun r ↦ r) ∧ (eulerBasisDeriv 1 2 =O[𝓝[>] 0] fun _ ↦ (1 : ℝ)) ∧
    (eulerBasis 1 3 =O[𝓝[>] 0] fun r ↦ (r ^ 3)⁻¹) ∧
    (eulerBasisDeriv 1 3 =O[𝓝[>] 0] fun r ↦ (r ^ 4)⁻¹) := by
  have pos : ∀ r ∈ Ioc (0 : ℝ) (1 / 2), 0 < r := fun r hr ↦ hr.1
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine isBigO_origin_of_le 2 (fun r hr ↦ ?_) fun r hr ↦ (inv_pos.2 (pos r hr)).le
    obtain ⟨a, b, -⟩ := eulerBasis_one_apply r
    have := norm_le_of_apply (x := eulerBasis 1 0 r) (a := r⁻¹) (by rw [a]) (by rw [b, abs_neg])
    rwa [abs_of_pos (inv_pos.2 (pos r hr))] at this
  · refine isBigO_origin_of_le 2 (fun r hr ↦ ?_) fun r hr ↦ by have := pos r hr; positivity
    obtain ⟨a, b, -⟩ := eulerBasisDeriv_one_apply r
    have := norm_le_of_apply (x := eulerBasisDeriv 1 0 r) (a := (r ^ 2)⁻¹) (by rw [a, abs_neg])
      (by rw [b])
    rwa [abs_of_pos (by have := pos r hr; positivity)] at this
  · refine isBigO_origin_of_le 2 (fun r hr ↦ ?_) fun r hr ↦ by have := pos r hr; positivity
    obtain ⟨-, -, a, b, -⟩ := eulerBasis_one_apply r
    have := norm_le_of_apply (x := eulerBasis 1 1 r) (a := r⁻¹ * log r) (by rw [a])
      (by rw [b, abs_neg])
    rwa [abs_mul, abs_of_pos (inv_pos.2 (pos r hr)), inv_mul_eq_div] at this
  · refine isBigO_origin_of_le 6 (fun r hr ↦ ?_) fun r hr ↦ by have := pos r hr; positivity
    obtain ⟨-, -, a, b, -⟩ := eulerBasisDeriv_one_apply r
    have := norm_le_of_apply (x := eulerBasisDeriv 1 1 r) (a := (1 - log r) / r ^ 2) (by rw [a])
      (by rw [b, abs_neg])
    obtain ⟨h0, -, h2, h3, -⟩ := log_facts hr
    refine this.trans ?_
    rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < r ^ 2), h2,
      abs_of_pos (by linarith : (0 : ℝ) < 1 - log r), mul_div_assoc', ← mul_div_assoc]
    exact div_le_div_of_nonneg_right (by linarith) (by positivity)
  · refine isBigO_origin_of_le 2 (fun r hr ↦ ?_) fun r hr ↦ (pos r hr).le
    obtain ⟨-, -, -, -, a, b, -⟩ := eulerBasis_one_apply r
    have := norm_le_of_apply (x := eulerBasis 1 2 r) (a := r) (by rw [a]) (by rw [b])
    rwa [abs_of_pos (pos r hr)] at this
  · refine isBigO_origin_of_le 2 (fun r hr ↦ ?_) fun _ _ ↦ zero_le_one
    obtain ⟨-, -, -, -, a, b, -⟩ := eulerBasisDeriv_one_apply r
    have := norm_le_of_apply (x := eulerBasisDeriv 1 2 r) (a := 1) (by rw [a]) (by rw [b])
    rwa [abs_one] at this
  · refine isBigO_origin_of_le 2 (fun r hr ↦ ?_) fun r hr ↦ by have := pos r hr; positivity
    obtain ⟨-, -, -, -, -, -, a, b⟩ := eulerBasis_one_apply r
    have := norm_le_of_apply (x := eulerBasis 1 3 r) (a := (r ^ 3)⁻¹) (by rw [a]) (by rw [b])
    rwa [abs_of_pos (by have := pos r hr; positivity)] at this
  · refine isBigO_origin_of_le 6 (fun r hr ↦ ?_) fun r hr ↦ by have := pos r hr; positivity
    obtain ⟨-, -, -, -, -, -, a, b⟩ := eulerBasisDeriv_one_apply r
    have := norm_le_of_apply (x := eulerBasisDeriv 1 3 r) (a := 3 * (r ^ 4)⁻¹)
      (by rw [a, abs_neg]) (by rw [b, abs_neg])
    rw [abs_of_pos (by have := pos r hr; positivity)] at this
    linarith

/-- **T2's columns at `0⁺`** as `O` statements, with the remainders used for the coefficients. -/
theorem origin_isBigO {u u' : Fin 4 → ℝ → ℝ²} {δ C : ℝ} (hδ : 0 < δ)
    (hb : ∀ r ∈ Ioc 0 δ,
      (‖u 0 r - eulerBasis 1 0 r‖ ≤ C * r ∧ ‖u' 0 r - eulerBasisDeriv 1 0 r‖ ≤ C) ∧
      (‖u 1 r - eulerBasis 1 1 r‖ ≤ C * r * |log r| ∧
        ‖u' 1 r - eulerBasisDeriv 1 1 r‖ ≤ C * |log r|) ∧
      (‖u 2 r - eulerBasis 1 2 r‖ ≤ C * r ^ 3 ∧ ‖u' 2 r - eulerBasisDeriv 1 2 r‖ ≤ C * r ^ 2) ∧
      (‖u 3 r - eulerBasis 1 3 r‖ ≤ C / r ∧ ‖u' 3 r - eulerBasisDeriv 1 3 r‖ ≤ C / r ^ 2)) :
    (u 0 =O[𝓝[>] 0] fun r ↦ r⁻¹) ∧ (u' 0 =O[𝓝[>] 0] fun r ↦ (r ^ 2)⁻¹) ∧
    (u 1 =O[𝓝[>] 0] fun r ↦ |log r| / r) ∧ (u' 1 =O[𝓝[>] 0] fun r ↦ |log r| / r ^ 2) ∧
    (u 2 =O[𝓝[>] 0] fun r ↦ r) ∧ (u' 2 =O[𝓝[>] 0] fun _ ↦ (1 : ℝ)) ∧
    (u 3 =O[𝓝[>] 0] fun r ↦ (r ^ 3)⁻¹) ∧ (u' 3 =O[𝓝[>] 0] fun r ↦ (r ^ 4)⁻¹) ∧
    ((fun r ↦ u 1 r - eulerBasis 1 1 r) =O[𝓝[>] 0] fun r ↦ r⁻¹) ∧
    ((fun r ↦ u 2 r - eulerBasis 1 2 r) =O[𝓝[>] 0] fun r ↦ r ^ 3) ∧
    ((fun r ↦ u 3 r - eulerBasis 1 3 r) =O[𝓝[>] 0] fun r ↦ r⁻¹) := by
  obtain ⟨e0, e0', e1, e1', e2, e2', e3, e3'⟩ := eulerBasis_isBigO
  have r0 := isBigO_origin_of_sub (M := fun r ↦ r) hδ fun r hr ↦ (hb r hr).1.1
  have r0' := isBigO_origin_of_sub (v := u' 0) (e := eulerBasisDeriv 1 0)
    (M := fun _ ↦ (1 : ℝ)) hδ fun r hr ↦ le_of_le_of_eq (hb r hr).1.2 (mul_one C).symm
  have r1 := isBigO_origin_of_sub (M := fun r ↦ r * |log r|) hδ fun r hr ↦ by
    rw [← mul_assoc]; exact (hb r hr).2.1.1
  have r1' := isBigO_origin_of_sub (M := fun r ↦ |log r|) hδ fun r hr ↦ (hb r hr).2.1.2
  have r2 := isBigO_origin_of_sub (M := fun r ↦ r ^ 3) hδ fun r hr ↦ (hb r hr).2.2.1.1
  have r2' := isBigO_origin_of_sub (M := fun r ↦ r ^ 2) hδ fun r hr ↦ (hb r hr).2.2.1.2
  have r3 := isBigO_origin_of_sub (M := fun r ↦ r⁻¹) hδ fun r hr ↦ by
    rw [← div_eq_mul_inv]; exact (hb r hr).2.2.2.1
  have r3' := isBigO_origin_of_sub (M := fun r ↦ (r ^ 2)⁻¹) hδ fun r hr ↦ by
    rw [← div_eq_mul_inv]; exact (hb r hr).2.2.2.2
  exact ⟨isBigO_of_sub' r0 e0 v_id_inv, isBigO_of_sub' r0' e0' v_one_inv2,
    isBigO_of_sub' r1 e1 (v_rlog_inv.trans v_inv_log), isBigO_of_sub' r1' e1' v_log_log,
    isBigO_of_sub' r2 e2 v_cube_id, isBigO_of_sub' r2' e2' v_sq_one,
    isBigO_of_sub' r3 e3 v_inv_div, isBigO_of_sub' r3' e3' v_inv2_inv4,
    r1.trans v_rlog_inv, r2, r3⟩

/-- The regular column tends to `0` at `0⁺` with positive components near `0`. -/
theorem regular_column {u₂ : ℝ → ℝ²} (h : u₂ =O[𝓝[>] 0] fun r ↦ r)
    (hr : (fun r ↦ u₂ r - eulerBasis 1 2 r) =O[𝓝[>] 0] fun r ↦ r ^ 3) :
    Tendsto u₂ (𝓝[>] 0) (𝓝 0) ∧ ∀ᶠ r in 𝓝[>] 0, 0 < u₂ r 0 ∧ 0 < u₂ r 1 := by
  have hlim : Tendsto (fun r : ℝ ↦ r) (𝓝[>] 0) (𝓝 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds (continuous_id.tendsto' 0 0 rfl)
  have hsmall : (fun r : ℝ ↦ r ^ 3) =o[𝓝[>] 0] fun r ↦ r := by
    have h2 : (fun r : ℝ ↦ r ^ 2) =o[𝓝[>] 0] fun _ ↦ (1 : ℝ) := by
      rw [isLittleO_one_iff]
      simpa using hlim.pow 2
    exact (h2.mul_isBigO (isBigO_refl (fun r : ℝ ↦ r) _)).congr (fun r ↦ by ring) fun r ↦ one_mul r
  have hpos : ∀ᶠ r in 𝓝[>] (0 : ℝ), 0 < r := self_mem_nhdsWithin
  refine ⟨h.trans_tendsto hlim, ?_⟩
  have comp : ∀ j : Fin 2, ∀ᶠ r in 𝓝[>] 0, 0 < u₂ r j := fun j ↦
    eventually_pos_of_isLittleO ((isBigO_apply hr j).trans_isLittleO hsmall) hpos
      (Eventually.of_forall fun r ↦ by
        obtain ⟨-, -, -, -, a, b, -⟩ := eulerBasis_one_apply r
        fin_cases j
        · simp [a]
        · simp [b])
  exact (comp 0).and (comp 1)

/-! ### T3's columns at `∞` -/

/-- The translation solution and its derivative have algebraic decay at infinity. -/
theorem col0_atTop (hw : IsVortexProfile w) :
    ((fun r ↦ translationSol w r 0) =O[atTop] fun r ↦ r⁻¹) ∧
    ((fun r ↦ translationSol w r 1) =O[atTop] fun r ↦ (r ^ 3)⁻¹) ∧
    ((fun r ↦ translationSolDeriv w r 0) =O[atTop] fun r ↦ (r ^ 2)⁻¹) ∧
    ((fun r ↦ translationSolDeriv w r 1) =O[atTop] fun r ↦ (r ^ 4)⁻¹) := by
  obtain ⟨C, hC⟩ := hw.exists_translationSol_infinity
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa using isBigO_refl (fun r : ℝ ↦ r⁻¹) atTop
  · refine isBigO_of_sub (L := fun r ↦ -(r ^ 3)⁻¹) (M := fun r ↦ (r ^ 5)⁻¹)
      (isBigO_sub_of_le (C := C) (R := 1) fun r hr ↦ ?_) (isBigO_refl _ _).neg_left
      (w_inv_pow (by norm_num))
    rw [sub_neg_eq_add, ← div_eq_mul_inv]; exact (hC r hr).1
  · simpa using (isBigO_refl (fun r : ℝ ↦ (r ^ 2)⁻¹) atTop)
  · refine isBigO_of_sub (L := fun r ↦ 3 / r ^ 4) (M := fun r ↦ (r ^ 6)⁻¹)
      (isBigO_sub_of_le (C := C) (R := 1) fun r hr ↦ ?_)
      (((isBigO_refl (fun r : ℝ ↦ (r ^ 4)⁻¹) atTop).const_mul_left 3).congr_left
        fun r ↦ (div_eq_mul_inv 3 _).symm) (w_inv_pow (by norm_num))
    rw [← div_eq_mul_inv]; exact (hC r hr).2

/-- The algebraic growth column and its derivative satisfy their envelopes at infinity. -/
theorem col1_atTop {V V' : ℝ → ℝ²} {R C : ℝ}
    (h : ∀ r, R ≤ r → |V r 0 - r| ≤ C * log r / r ∧ |V r 1 + r⁻¹| ≤ C * log r / r ^ 3 ∧
      |V' r 0 - 1| ≤ C * log r / r ^ 2 ∧ |V' r 1 - (r ^ 2)⁻¹| ≤ C * log r / r ^ 4) :
    ((fun r ↦ V r 0) =O[atTop] fun r ↦ r) ∧ ((fun r ↦ V r 1) =O[atTop] fun r ↦ r⁻¹) ∧
    ((fun r ↦ V' r 0) =O[atTop] fun _ ↦ (1 : ℝ)) ∧
    ((fun r ↦ V' r 1) =O[atTop] fun r ↦ (r ^ 2)⁻¹) ∧
    ((fun r ↦ V r 0 - r) =O[atTop] fun _ ↦ (1 : ℝ)) ∧
    ((fun r ↦ V r 1 - -r⁻¹) =O[atTop] fun r ↦ (r ^ 2)⁻¹) := by
  have m1 : (fun r : ℝ ↦ log r / r) =O[atTop] fun _ ↦ (1 : ℝ) :=
    (w_log_div (m := 0) (n := 1) le_rfl).congr (fun r ↦ by rw [pow_one])
      fun r ↦ by rw [pow_zero, inv_one]
  have m2 : (fun r : ℝ ↦ log r / r ^ 2) =O[atTop] fun _ ↦ (1 : ℝ) :=
    (w_log_div (m := 0) (n := 2) (by norm_num)).congr (fun _ ↦ rfl)
      fun r ↦ by rw [pow_zero, inv_one]
  have a0 := isBigO_sub_of_le (f := fun r ↦ V r 0) (L := fun r ↦ r) (M := fun r ↦ log r / r)
    fun r hr ↦ by rw [← mul_div_assoc]; exact (h r hr).1
  have a1 := isBigO_sub_of_le (f := fun r ↦ V r 1) (L := fun r ↦ -r⁻¹)
    (M := fun r ↦ log r / r ^ 3) fun r hr ↦ by
      rw [← mul_div_assoc, sub_neg_eq_add]; exact (h r hr).2.1
  have a2 := isBigO_sub_of_le (f := fun r ↦ V' r 0) (L := fun _ ↦ 1) (M := fun r ↦ log r / r ^ 2)
    fun r hr ↦ by rw [← mul_div_assoc]; exact (h r hr).2.2.1
  have a3 := isBigO_sub_of_le (f := fun r ↦ V' r 1) (L := fun r ↦ (r ^ 2)⁻¹)
    (M := fun r ↦ log r / r ^ 4) fun r hr ↦ by rw [← mul_div_assoc]; exact (h r hr).2.2.2
  have m3 : (fun r : ℝ ↦ log r / r ^ 3) =O[atTop] fun r ↦ (r ^ 2)⁻¹ := w_log_div (by norm_num)
  exact ⟨isBigO_of_sub a0 (isBigO_refl _ _) (m1.trans w_one_id),
    isBigO_of_sub a1 (isBigO_refl _ _).neg_left (m3.trans (w_inv_pow_inv (by norm_num))),
    isBigO_of_sub a2 (isBigO_refl _ _) m2,
    isBigO_of_sub a3 (isBigO_refl _ _) (w_log_div (by norm_num)), a0.trans m1, a1.trans m3⟩

/-- An exponential column satisfying the asymptotic estimates obeys its envelopes. -/
theorem colExp_atTop {V V' : ℝ → ℝ²} {E : ℝ → ℝ} {s R C : ℝ}
    (h : ∀ r, R ≤ r →
      |V r 0 - r ^ (-(5 / 2 : ℝ)) * E r| ≤ C * (r ^ (-(7 / 2 : ℝ)) * E r) ∧
      |V r 1 - r ^ (-(1 / 2 : ℝ)) * E r| ≤ C * (r ^ (-(3 / 2 : ℝ)) * E r) ∧
      |V' r 0 - s * (r ^ (-(5 / 2 : ℝ)) * E r)| ≤ C * (r ^ (-(7 / 2 : ℝ)) * E r) ∧
      |V' r 1 - s * (r ^ (-(1 / 2 : ℝ)) * E r)| ≤ C * (r ^ (-(3 / 2 : ℝ)) * E r)) :
    ((fun r ↦ V r 0) =O[atTop] fun r ↦ r ^ (-(5 / 2 : ℝ)) * E r) ∧
    ((fun r ↦ V r 1) =O[atTop] fun r ↦ r ^ (-(1 / 2 : ℝ)) * E r) ∧
    ((fun r ↦ V' r 0) =O[atTop] fun r ↦ r ^ (-(5 / 2 : ℝ)) * E r) ∧
    ((fun r ↦ V' r 1) =O[atTop] fun r ↦ r ^ (-(1 / 2 : ℝ)) * E r) ∧
    ((fun r ↦ V r 0 - r ^ (-(5 / 2 : ℝ)) * E r) =o[atTop]
      fun r ↦ r ^ (-(5 / 2 : ℝ)) * E r) ∧
    ((fun r ↦ V r 1 - r ^ (-(1 / 2 : ℝ)) * E r) =o[atTop]
      fun r ↦ r ^ (-(1 / 2 : ℝ)) * E r) := by
  have o5 := w_rpow_isLittleO E (a := -(5 / 2)) (b := -(7 / 2)) (by norm_num)
  have o1 := w_rpow_isLittleO E (a := -(1 / 2)) (b := -(3 / 2)) (by norm_num)
  have a0 := isBigO_sub_of_le (f := fun r ↦ V r 0) (L := fun r ↦ r ^ (-(5 / 2 : ℝ)) * E r)
    fun r hr ↦ (h r hr).1
  have a1 := isBigO_sub_of_le (f := fun r ↦ V r 1) (L := fun r ↦ r ^ (-(1 / 2 : ℝ)) * E r)
    fun r hr ↦ (h r hr).2.1
  have a2 := isBigO_sub_of_le (f := fun r ↦ V' r 0)
    (L := fun r ↦ s * (r ^ (-(5 / 2 : ℝ)) * E r)) fun r hr ↦ (h r hr).2.2.1
  have a3 := isBigO_sub_of_le (f := fun r ↦ V' r 1)
    (L := fun r ↦ s * (r ^ (-(1 / 2 : ℝ)) * E r)) fun r hr ↦ (h r hr).2.2.2
  exact ⟨isBigO_of_sub a0 (isBigO_refl _ _) o5.isBigO,
    isBigO_of_sub a1 (isBigO_refl _ _) o1.isBigO,
    isBigO_of_sub a2 ((isBigO_refl _ _).const_mul_left s) o5.isBigO,
    isBigO_of_sub a3 ((isBigO_refl _ _).const_mul_left s) o1.isBigO,
    a0.trans_isLittleO o5, a1.trans_isLittleO o1⟩

/-! ### The coefficients -/

/-- **`d₂₂ ≠ 0`.** The regular origin column has a nonzero component on the growing exponential
column of T3. -/
theorem d22_ne_zero (hw : IsVortexProfile w) {u₂ u₂' : ℝ → ℝ²} {U : Fin 4 → ℝ → ℝ²}
    {d : Fin 4 → ℝ} (hu₂ : IsModeSolution w 1 1 (Ioi 0) 0 u₂ u₂')
    (hlim : Tendsto u₂ (𝓝[>] 0) (𝓝 0)) (hpos : ∀ᶠ r in 𝓝[>] 0, 0 < u₂ r 0 ∧ 0 < u₂ r 1)
    (hd : EqOn u₂ (∑ j, d j • U j) (Ioi 0))
    (A00 : (fun r ↦ U 0 r 0) =O[atTop] fun r ↦ r⁻¹)
    (A01 : (fun r ↦ U 0 r 1) =O[atTop] fun r ↦ (r ^ 3)⁻¹)
    (S0 : (fun r ↦ U 1 r 0 - r) =O[atTop] fun _ ↦ (1 : ℝ))
    (S1 : (fun r ↦ U 1 r 1 - -r⁻¹) =O[atTop] fun r ↦ (r ^ 2)⁻¹)
    (A30 : (fun r ↦ U 3 r 0) =O[atTop] fun r ↦ r ^ (-(5 / 2 : ℝ)) * exp (-(√2 * r)))
    (A31 : (fun r ↦ U 3 r 1) =O[atTop] fun r ↦ r ^ (-(1 / 2 : ℝ)) * exp (-(√2 * r))) :
    d 2 ≠ 0 := by
  intro hd2
  have hall : ∀ r, 0 < r → 0 < u₂ r 0 ∧ 0 < u₂ r 1 := fun r hr ↦
    hu₂.pos_of_tendsto_nhdsGT_zero le_rfl hlim hpos hr
  have hcomp : ∀ r, 0 < r → ∀ k, u₂ r k = d 0 * U 0 r k + d 1 * U 1 r k + d 3 * U 3 r k := by
    intro r hr k
    rw [hd (show r ∈ Ioi 0 from hr), sum_four_apply, hd2]
    ring
  -- the `r` growth of the first component and the `−r⁻¹` decay of the second cancel
  have h1 : 0 ≤ d 1 := by
    refine nonneg_of_isLittleO (f := fun r ↦ u₂ r 0) (g := fun r ↦ r)
      (ρ := fun r ↦ d 0 * U 0 r 0 + d 1 * (U 1 r 0 - r) + d 3 * U 3 r 0) ?_
      (eventually_gt_atTop 0) ?_ ?_
    · exact ((((A00.trans w_inv_one).const_mul_left _).add (S0.const_mul_left _)).add
        ((A30.trans w_Gm5_one).const_mul_left _)).trans_isLittleO (isLittleO_const_id_atTop 1)
    · filter_upwards [eventually_gt_atTop 0] with r hr
      rw [hcomp r hr]; ring
    · filter_upwards [eventually_gt_atTop 0] with r hr
      exact (hall r hr).1
  have h2 : 0 ≤ -d 1 := by
    refine nonneg_of_isLittleO (l := atTop) (f := fun r ↦ u₂ r 1) (g := fun r ↦ r⁻¹)
      (ρ := fun r ↦ d 0 * U 0 r 1 + d 1 * (U 1 r 1 - -r⁻¹) + d 3 * U 3 r 1) ?_ ?_ ?_ ?_
    · exact ((((A01.trans (w_inv_pow (by norm_num))).const_mul_left _).add
        (S1.const_mul_left _)).add ((A31.trans w_Gm1_inv_sq).const_mul_left _)).trans_isLittleO
        w_inv_sq_isLittleO
    · filter_upwards [eventually_gt_atTop 0] with r hr
      exact inv_pos.2 hr
    · filter_upwards [eventually_gt_atTop 0] with r hr
      rw [hcomp r hr]; ring
    · filter_upwards [eventually_gt_atTop 0] with r hr
      exact (hall r hr).2
  have hd1 : d 1 = 0 := by linarith
  -- so `u₂` is bounded at `∞`, against T4
  have hbdd : u₂ =O[atTop] fun _ ↦ (1 : ℝ) := by
    have hk : ∀ k : Fin 2, (fun r ↦ U 0 r k) =O[atTop] (fun _ ↦ (1 : ℝ)) →
        (fun r ↦ U 3 r k) =O[atTop] (fun _ ↦ (1 : ℝ)) →
        (fun r ↦ u₂ r k) =O[atTop] fun _ ↦ (1 : ℝ) := by
      intro k h0 h3
      refine ((h0.const_mul_left (d 0)).add (h3.const_mul_left (d 3))).congr' ?_
        EventuallyEq.rfl
      filter_upwards [eventually_gt_atTop 0] with r hr
      rw [hcomp r hr, hd1]; ring
    exact isBigO_of_apply (hk 0 (A00.trans w_inv_one) (A30.trans w_Gm5_one))
      (hk 1 (A01.trans (w_inv_pow_one 3)) ((A31.trans w_Gm1_inv_sq).trans (w_inv_pow_one 2)))
  have h0 := (hw.modeOne_eqOn_zero_of_tendsto_zero hu₂ hlim hbdd).1
  have := (hall 1 one_pos).1
  rw [h0 (mem_Ioi.2 one_pos)] at this
  simp at this

/-- **`e₃ ≠ 0`.** The decaying exponential column has a nonzero `r⁻³` component at `0`. -/
theorem e3_ne_zero (hw : IsVortexProfile w) {u : Fin 4 → ℝ → ℝ²} {U₃ U₃' : ℝ → ℝ²}
    {e : Fin 4 → ℝ} (hU₃ : IsModeSolution w 1 1 (Ioi 0) 0 U₃ U₃')
    (he : EqOn U₃ (∑ i, e i • u i) (Ioi 0))
    (B0 : (fun r ↦ U₃ r 0) =O[atTop] fun r ↦ r ^ (-(5 / 2 : ℝ)) * exp (-(√2 * r)))
    (B1 : (fun r ↦ U₃ r 1) =O[atTop] fun r ↦ r ^ (-(1 / 2 : ℝ)) * exp (-(√2 * r)))
    (P0 : (fun r ↦ U₃ r 0 - r ^ (-(5 / 2 : ℝ)) * exp (-(√2 * r))) =o[atTop]
      fun r ↦ r ^ (-(5 / 2 : ℝ)) * exp (-(√2 * r)))
    (P1 : (fun r ↦ U₃ r 1 - r ^ (-(1 / 2 : ℝ)) * exp (-(√2 * r))) =o[atTop]
      fun r ↦ r ^ (-(1 / 2 : ℝ)) * exp (-(√2 * r)))
    (O0 : u 0 =O[𝓝[>] 0] fun r ↦ r⁻¹) (O2 : u 2 =O[𝓝[>] 0] fun r ↦ r)
    (R1 : (fun r ↦ u 1 r - eulerBasis 1 1 r) =O[𝓝[>] 0] fun r ↦ r⁻¹) : e 3 ≠ 0 := by
  intro he3
  have hinf : U₃ =O[atTop] fun r ↦ (r ^ 2)⁻¹ :=
    isBigO_of_apply ((B0.trans w_Gm5_Gm1).trans w_Gm1_inv_sq) (B1.trans w_Gm1_inv_sq)
  have hlim : Tendsto U₃ atTop (𝓝 0) :=
    hw.modeOne_tendsto_atTop_of_isBigO_one hU₃ (hinf.trans (w_inv_pow_one 2))
  -- `U₃` is positive near `∞`, hence everywhere (K5)
  have hposinf : ∀ᶠ r in atTop, 0 < U₃ r 0 ∧ 0 < U₃ r 1 := by
    have g5 : ∀ᶠ r in atTop, 0 < r ^ (-(5 / 2 : ℝ)) * exp (-(√2 * r)) := by
      filter_upwards [eventually_gt_atTop 0] with r hr; positivity
    have g1 : ∀ᶠ r in atTop, 0 < r ^ (-(1 / 2 : ℝ)) * exp (-(√2 * r)) := by
      filter_upwards [eventually_gt_atTop 0] with r hr; positivity
    exact (eventually_pos_of_isLittleO P0 g5 (Eventually.of_forall fun r ↦ by ring)).and
      (eventually_pos_of_isLittleO P1 g1 (Eventually.of_forall fun r ↦ by ring))
  have hall : ∀ r, 0 < r → 0 < U₃ r 0 ∧ 0 < U₃ r 1 := fun r hr ↦
    hU₃.pos_of_tendsto_atTop le_rfl hlim hposinf hr
  have hcomp : ∀ r, 0 < r → ∀ k, U₃ r k = e 0 * u 0 r k + e 1 * u 1 r k + e 2 * u 2 r k := by
    intro r hr k
    rw [he (show r ∈ Ioi 0 from hr), sum_four_apply, he3]
    ring
  -- the `r⁻¹ log r (1, −1)` part vanishes (components of opposite signs otherwise)
  have hg : ∀ᶠ r in 𝓝[>] (0 : ℝ), 0 < -(r⁻¹ * log r) := by
    filter_upwards [Ioo_mem_nhdsGT one_pos] with r hr
    have := Real.log_neg hr.1 hr.2
    have := inv_pos.2 hr.1
    nlinarith
  have hρ : ∀ k : Fin 2, (fun r ↦ e 0 * u 0 r k + e 1 * (u 1 r - eulerBasis 1 1 r) k +
      e 2 * u 2 r k) =o[𝓝[>] 0] fun r ↦ -(r⁻¹ * log r) := fun k ↦
    ((((isBigO_apply O0 k).const_mul_left _).add ((isBigO_apply R1 k).const_mul_left _)).add
      ((isBigO_apply (O2.trans v_id_inv) k).const_mul_left _)).trans_isLittleO
      v_inv_isLittleO_log.neg_right
  have hpos0 : ∀ k : Fin 2, ∀ᶠ r in 𝓝[>] (0 : ℝ), 0 < U₃ r k := fun k ↦ by
    filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r)
    fin_cases k
    exacts [(hall r hr).1, (hall r hr).2]
  have h1 : 0 ≤ -e 1 := by
    refine nonneg_of_isLittleO (hρ 0) hg ?_ (hpos0 0)
    filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r)
    obtain ⟨-, -, a, -⟩ := eulerBasis_one_apply r
    rw [hcomp r hr, PiLp.sub_apply, a]; ring
  have h2 : 0 ≤ e 1 := by
    refine nonneg_of_isLittleO (hρ 1) hg ?_ (hpos0 1)
    filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r)
    obtain ⟨-, -, -, b, -⟩ := eulerBasis_one_apply r
    rw [hcomp r hr, PiLp.sub_apply, b]; ring
  have he1 : e 1 = 0 := by linarith
  -- so `U₃ = O(r⁻¹)` at `0` and `O(r⁻²)` at `∞`, against T4
  have h0 : U₃ =O[𝓝[>] 0] fun r ↦ r⁻¹ := by
    refine ((O0.const_smul_left (e 0)).add ((O2.trans v_id_inv).const_smul_left (e 2))).congr'
      ?_ EventuallyEq.rfl
    filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r)
    rw [he (show r ∈ Ioi 0 from hr)]
    simp [Fin.sum_univ_four, he1, he3]
  have hz := (hw.modeOne_eqOn_zero_of_isBigO_inv_sq hU₃ h0 hinf).1
  have := (hall 1 one_pos).1
  rw [hz (mem_Ioi.2 one_pos)] at this
  simp at this

end GLSolvability.ModeOneBasis
