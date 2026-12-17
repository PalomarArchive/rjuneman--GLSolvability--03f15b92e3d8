/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GLSolvability.Infra.HigherModes.Basis
public import GLSolvability.Infra.ModeSystem.Lagrange
public import GLSolvability.Infra.Elementary
public import GLSolvability.Preliminaries.Analysis.InnerProductSpace.PiL2

/-!
# Symplectic normalization of the higher-mode basis

Node H5 of `BLUEPRINT.md` (as T6 for mode one). For `k ≥ 2` and a matched basis `z` (H4,
`IsHighModeBasis`), the Lagrange pairings (K4) `ω(z₀, z₂)` and `ω(z₁, z₂)` tend to `0` at `0⁺`
and `ω(z₀, z₃)`, `ω(z₁, z₃)` tend to `0` at `∞`, so they vanish; independence makes `ω(z₀, z₁)`
and `ω(z₂, z₃)` nonzero (K4 `lagrangePairing_ne_zero`), and rescaling `z₁` and `z₃` (K4
`isSymplecticBasis_smul`) gives a symplectic basis that is still matched.

## Main results

* `GLSolvability.IsHighModeBasis.exists_isSymplecticBasis`
* `GLSolvability.IsVortexProfile.exists_highMode_symplecticBasis`
-/

@[expose] public section

open Set Real Filter Topology

namespace GLSolvability

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

variable {w : ℝ → ℝ} {k : ℕ}

/-! ### Copies of the private helpers of `Infra/ModeOne/Symplectic.lean` -/

/-! ### New helpers -/

/-- `x ≤ C r^m` with `m ≤ k`, `r ≥ 1` gives `x ≤ C r^k`. -/
private theorem le_mul_pow_of_le_zpow {x C r : ℝ} {m : ℤ} (hx : x ≤ C * r ^ m) (hC : 0 ≤ C)
    (hr : 1 ≤ r) (hm : m ≤ k) : x ≤ C * r ^ k :=
  hx.trans ((mul_le_mul_of_nonneg_left (zpow_le_zpow_right₀ hr hm) hC).trans_eq
    (by rw [zpow_natCast]))

/-- `r³ r^m r^n = r^j` for `3 + m + n = j`. -/
private theorem pow_three_mul_zpow_mul_zpow {r : ℝ} (hr : 0 < r) {m n : ℤ} {j : ℕ}
    (h : 3 + m + n = j) : r ^ 3 * (r ^ m * r ^ n) = r ^ j := by
  rw [← zpow_natCast r 3, ← mul_assoc, ← zpow_add₀ hr.ne', ← zpow_add₀ hr.ne', ← zpow_natCast]
  congr 1

/-- Rescaling columns `1` and `3` of a matched higher-mode basis by nonzero constants keeps it
matched. -/
private theorem isHighModeBasis_rescale {z z' : Fin 4 → ℝ → ℝ²} (hz : IsHighModeBasis w k z z')
    {c₁ c₃ : ℝ} (hc₁ : c₁ ≠ 0) (hc₃ : c₃ ≠ 0) :
    IsHighModeBasis w k ![z 0, c₁ • z 1, z 2, c₃ • z 3] ![z' 0, c₁ • z' 1, z' 2, c₃ • z' 3] := by
  obtain ⟨hsol, hind, C, hC0, hCi⟩ := hz
  refine ⟨fun i ↦ ?_, fun c hc ↦ ?_, ?_⟩
  · fin_cases i
    · exact hsol 0
    · simpa using (hsol 1).smul c₁
    · exact hsol 2
    · simpa using (hsol 3).smul c₃
  · have hd := hind ![c 0, c 1 * c₁, c 2, c 3 * c₃] (by
      intro r hr
      have := hc hr
      simp only [Fin.sum_univ_four, Finset.sum_apply, Pi.smul_apply, Pi.zero_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
        Matrix.head_cons, Matrix.tail_cons] at this ⊢
      rw [← this, mul_smul, mul_smul])
    have e0 := congrFun hd 0
    have e1 := congrFun hd 1
    have e2 := congrFun hd 2
    have e3 := congrFun hd 3
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons, Pi.zero_apply,
      mul_eq_zero, hc₁, hc₃, or_false] at e0 e1 e2 e3
    funext i
    fin_cases i <;> simp [e0, e1, e2, e3]
  · set M : ℝ := 1 + |c₁| + |c₃| with hM
    have hM1 : 1 ≤ M := by have := abs_nonneg c₁; have := abs_nonneg c₃; linarith
    have hc₁M : |c₁| ≤ M := by have := abs_nonneg c₃; linarith
    have hc₃M : |c₃| ≤ M := by have := abs_nonneg c₁; linarith
    refine ⟨M * C, fun r hr ↦ ?_, fun r hr ↦ ?_⟩
    · obtain ⟨⟨a1, a2⟩, ⟨b1, b2⟩, ⟨c1, c2⟩, ⟨d1, d2⟩⟩ := hC0 r hr
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons, Pi.smul_apply, norm_smul,
        Real.norm_eq_abs]
      refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
      · exact (le_mul_of_le_of_one_le_left a1 (norm_nonneg _) hM1).trans_eq (by ring)
      · exact (le_mul_of_le_of_one_le_left a2 (norm_nonneg _) hM1).trans_eq (by ring)
      · exact (abs_mul_le_mul b1 (norm_nonneg _) hc₁M).trans_eq (by ring)
      · exact (abs_mul_le_mul b2 (norm_nonneg _) hc₁M).trans_eq (by ring)
      · exact (le_mul_of_le_of_one_le_left c1 (norm_nonneg _) hM1).trans_eq (by ring)
      · exact (le_mul_of_le_of_one_le_left c2 (norm_nonneg _) hM1).trans_eq (by ring)
      · exact (abs_mul_le_mul d1 (norm_nonneg _) hc₃M).trans_eq (by ring)
      · exact (abs_mul_le_mul d2 (norm_nonneg _) hc₃M).trans_eq (by ring)
    · obtain ⟨⟨a1, a2, a3, a4⟩, ⟨b1, b2, b3, b4⟩, ⟨c1, c2, c3, c4⟩, ⟨d1, d2, d3, d4⟩⟩ :=
        hCi r hr
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons, Pi.smul_apply,
        PiLp.smul_apply, smul_eq_mul, abs_mul]
      refine ⟨⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩⟩
      · exact (le_mul_of_le_of_one_le_left a1 (abs_nonneg _) hM1).trans_eq (by ring)
      · exact (le_mul_of_le_of_one_le_left a2 (abs_nonneg _) hM1).trans_eq (by ring)
      · exact (le_mul_of_le_of_one_le_left a3 (abs_nonneg _) hM1).trans_eq (by ring)
      · exact (le_mul_of_le_of_one_le_left a4 (abs_nonneg _) hM1).trans_eq (by ring)
      · exact (abs_mul_le_mul b1 (abs_nonneg _) hc₁M).trans_eq (by ring)
      · exact (abs_mul_le_mul b2 (abs_nonneg _) hc₁M).trans_eq (by ring)
      · exact (abs_mul_le_mul b3 (abs_nonneg _) hc₁M).trans_eq (by ring)
      · exact (abs_mul_le_mul b4 (abs_nonneg _) hc₁M).trans_eq (by ring)
      · exact (le_mul_of_le_of_one_le_left c1 (abs_nonneg _) hM1).trans_eq (by ring)
      · exact (le_mul_of_le_of_one_le_left c2 (abs_nonneg _) hM1).trans_eq (by ring)
      · exact (le_mul_of_le_of_one_le_left c3 (abs_nonneg _) hM1).trans_eq (by ring)
      · exact (le_mul_of_le_of_one_le_left c4 (abs_nonneg _) hM1).trans_eq (by ring)
      · exact (abs_mul_le_mul d1 (abs_nonneg _) hc₃M).trans_eq (by ring)
      · exact (abs_mul_le_mul d2 (abs_nonneg _) hc₃M).trans_eq (by ring)
      · exact (abs_mul_le_mul d3 (abs_nonneg _) hc₃M).trans_eq (by ring)
      · exact (abs_mul_le_mul d4 (abs_nonneg _) hc₃M).trans_eq (by ring)

/-- The four cross pairings of a matched higher-mode basis vanish at `1`: `ω(z₀, z₂)` and
`ω(z₁, z₂)` are `O(r²)` at `0⁺`, `ω(z₀, z₃)` and `ω(z₁, z₃)` are `O(r^{k+1} e^{−√2 r})` at `∞`. -/
private theorem cross_pairings (hw : IsVortexProfile w) (hk : 2 ≤ k) {z z' : Fin 4 → ℝ → ℝ²}
    (hz : IsHighModeBasis w k z z') :
    lagrangePairing w (z 0) (z' 0) (z 2) (z' 2) 1 = 0 ∧
      lagrangePairing w (z 0) (z' 0) (z 3) (z' 3) 1 = 0 ∧
      lagrangePairing w (z 1) (z' 1) (z 2) (z' 2) 1 = 0 ∧
      lagrangePairing w (z 1) (z' 1) (z 3) (z' 3) 1 = 0 := by
  obtain ⟨hsol, -, C, hC0, hCi⟩ := hz
  have hC : 0 ≤ C := by
    have := (hCi 1 (by norm_num)).1.1
    simpa using (abs_nonneg _).trans this
  obtain ⟨_, K, -, hwK⟩ := hw.exists_bound_min
  have hwr : ∀ r ∈ Ioc (0 : ℝ) (1 / 2), w r ≤ K * r := fun r hr ↦ by
    have := (hwK r hr.1).2
    rwa [min_eq_left (by linarith [hr.2])] at this
  have h1 : (1 : ℝ) ∈ Ioi 0 := by norm_num
  have hl0 : ∀ᶠ s in 𝓝[>] (0 : ℝ), s ∈ Ioi 0 := self_mem_nhdsWithin
  have hlT : ∀ᶠ s in atTop, s ∈ Ioi (0 : ℝ) := Ioi_mem_atTop 0
  -- limits at `0⁺`: `|ω| ≤ 2 K² C² r²` on `(0, 1/2]`
  have hlin : Tendsto (fun r : ℝ ↦ 2 * K ^ 2 * C ^ 2 * r ^ 2) (𝓝[>] 0) (𝓝 0) := by
    have : Continuous fun r : ℝ ↦ 2 * K ^ 2 * C ^ 2 * r ^ 2 := by fun_prop
    simpa using (this.tendsto' 0 _ (by simp)).mono_left nhdsWithin_le_nhds
  have t02 : Tendsto (lagrangePairing w (z 0) (z' 0) (z 2) (z' 2)) (𝓝[>] 0) (𝓝 0) := by
    refine squeeze_zero_norm' ?_ hlin
    filter_upwards [Ioc_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2)] with r hr
    obtain ⟨⟨a1, a2⟩, -, ⟨c1, c2⟩, -⟩ := hC0 r hr
    rw [Real.norm_eq_abs]
    refine (abs_lagrangePairing_le_norm hw hr.1 (hwr r hr) a1 a2 c1 c2).trans_eq ?_
    have e1 := pow_three_mul_zpow_mul_zpow (m := -(k : ℤ)) (n := (k : ℤ) - 1) (j := 2) hr.1
      (by ring)
    have e2 := pow_three_mul_zpow_mul_zpow (m := -(k : ℤ) - 1) (n := (k : ℤ)) (j := 2) hr.1
      (by ring)
    linear_combination K ^ 2 * C ^ 2 * e1 + K ^ 2 * C ^ 2 * e2
  have t12 : Tendsto (lagrangePairing w (z 1) (z' 1) (z 2) (z' 2)) (𝓝[>] 0) (𝓝 0) := by
    refine squeeze_zero_norm' ?_ hlin
    filter_upwards [Ioc_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2)] with r hr
    obtain ⟨-, ⟨b1, b2⟩, ⟨c1, c2⟩, -⟩ := hC0 r hr
    rw [Real.norm_eq_abs]
    refine (abs_lagrangePairing_le_norm hw hr.1 (hwr r hr) b1 b2 c1 c2).trans ?_
    have e1 := pow_three_mul_zpow_mul_zpow (m := (k : ℤ) - 2) (n := (k : ℤ) - 1) (j := 2 * k)
      hr.1 (by push_cast; ring)
    have e2 := pow_three_mul_zpow_mul_zpow (m := (k : ℤ) - 3) (n := (k : ℤ)) (j := 2 * k)
      hr.1 (by push_cast; ring)
    have hpow : r ^ (2 * k) ≤ r ^ 2 :=
      pow_le_pow_of_le_one hr.1.le (by linarith [hr.2]) (by omega)
    have e : K ^ 2 * r ^ 3 * (C * r ^ ((k : ℤ) - 2) * (C * r ^ ((k : ℤ) - 1)) +
        C * r ^ ((k : ℤ) - 3) * (C * r ^ (k : ℤ))) = 2 * K ^ 2 * C ^ 2 * r ^ (2 * k) := by
      linear_combination K ^ 2 * C ^ 2 * e1 + K ^ 2 * C ^ 2 * e2
    rw [e]
    exact mul_le_mul_of_nonneg_left hpow (by positivity)
  -- limits at `∞`: `|ω| ≤ 4 C² r^{k+1} e^{−√2 r}` on `[1, ∞)`
  have hexp : Tendsto (fun r : ℝ ↦ 4 * C ^ 2 * (r ^ ((k + 1 : ℕ) : ℝ) * exp (-√2 * r))) atTop
      (𝓝 0) := by
    simpa using (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero ((k + 1 : ℕ) : ℝ) √2
      (by positivity)).const_mul (4 * C ^ 2)
  have hE : ∀ r : ℝ, 1 ≤ r → ∀ (u u' : ℝ → ℝ²),
      (|u r 0| ≤ C * r ^ k ∧ |u r 1| ≤ C * r ^ k ∧ |u' r 0| ≤ C * r ^ k ∧
        |u' r 1| ≤ C * r ^ k) →
      |lagrangePairing w u u' (z 3) (z' 3) r| ≤
        4 * C ^ 2 * (r ^ ((k + 1 : ℕ) : ℝ) * exp (-√2 * r)) := by
    intro r hr u u' hu
    have hr0 : 0 < r := one_pos.trans_le hr
    obtain ⟨-, -, -, d1, d2, d3, d4⟩ := hCi r (by linarith)
    have he : 0 ≤ exp (-(√2 * r)) := (exp_pos _).le
    have hv := abs_lagrangePairing_le_comp hw (b := C * exp (-(√2 * r))) hr0 hu
      ⟨d1.trans (mul_rpow_neg_le hC he hr (by norm_num)),
        d2.trans (mul_rpow_neg_le hC he hr (by norm_num)),
        d3.trans (mul_rpow_neg_le hC he hr (by norm_num)),
        d4.trans (mul_rpow_neg_le hC he hr (by norm_num))⟩
    refine hv.trans_eq ?_
    rw [Real.rpow_natCast, neg_mul]
    ring
  have t03 : Tendsto (lagrangePairing w (z 0) (z' 0) (z 3) (z' 3)) atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ hexp
    filter_upwards [eventually_ge_atTop 1] with r hr
    obtain ⟨⟨a1, a2, a3, a4⟩, -⟩ := hCi r (by linarith)
    exact hE r hr _ _ ⟨le_mul_pow_of_le_zpow a1 hC hr (by omega),
      le_mul_pow_of_le_zpow a2 hC hr (by omega), le_mul_pow_of_le_zpow a3 hC hr (by omega),
      le_mul_pow_of_le_zpow a4 hC hr (by omega)⟩
  have t13 : Tendsto (lagrangePairing w (z 1) (z' 1) (z 3) (z' 3)) atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ hexp
    filter_upwards [eventually_ge_atTop 1] with r hr
    obtain ⟨-, ⟨b1, b2, b3, b4⟩, -⟩ := hCi r (by linarith)
    exact hE r hr _ _ ⟨le_mul_pow_of_le_zpow b1 hC hr le_rfl,
      le_mul_pow_of_le_zpow b2 hC hr (by omega), le_mul_pow_of_le_zpow b3 hC hr (by omega),
      le_mul_pow_of_le_zpow b4 hC hr (by omega)⟩
  exact ⟨hw.lagrangePairing_eq_of_tendsto isOpen_Ioi ordConnected_Ioi subset_rfl (hsol 0)
      (hsol 2) hl0 t02 h1,
    hw.lagrangePairing_eq_of_tendsto isOpen_Ioi ordConnected_Ioi subset_rfl (hsol 0)
      (hsol 3) hlT t03 h1,
    hw.lagrangePairing_eq_of_tendsto isOpen_Ioi ordConnected_Ioi subset_rfl (hsol 1)
      (hsol 2) hl0 t12 h1,
    hw.lagrangePairing_eq_of_tendsto isOpen_Ioi ordConnected_Ioi subset_rfl (hsol 1)
      (hsol 3) hlT t13 h1⟩

/-- Blueprint H5: for `k ≥ 2`, a matched higher-mode basis can be rescaled (its columns `1` and
`3`) into a matched basis that is symplectic (K4) at `1`. -/
theorem IsHighModeBasis.exists_isSymplecticBasis (hw : IsVortexProfile w) (hk : 2 ≤ k)
    {z z' : Fin 4 → ℝ → ℝ²} (hz : IsHighModeBasis w k z z') :
    ∃ y y' : Fin 4 → ℝ → ℝ², IsHighModeBasis w k y y' ∧ IsSymplecticBasis w y y' 1 := by
  obtain ⟨h02, h03, h12, h13⟩ := cross_pairings hw hk hz
  obtain ⟨h01, h23⟩ := hw.lagrangePairing_ne_zero isOpen_Ioi ordConnected_Ioi subset_rfl hz.1
    hz.2.1 (by norm_num : (1 : ℝ) ∈ Ioi 0) h02 h03 h12
  refine ⟨_, _, isHighModeBasis_rescale hz (neg_ne_zero.mpr (inv_ne_zero h01))
    (neg_ne_zero.mpr (inv_ne_zero h23)), isSymplecticBasis_smul h02 h03 h12 h13 ?_ ?_⟩
  · rw [neg_mul, inv_mul_cancel₀ h01]
  · rw [neg_mul, inv_mul_cancel₀ h23]

/-- Blueprint H5: for `k ≥ 2`, the homogeneous mode-`k` system of type 1 has a matched basis (H4)
that is symplectic (K4) at `1`. -/
theorem IsVortexProfile.exists_highMode_symplecticBasis (hw : IsVortexProfile w) (hk : 2 ≤ k) :
    ∃ z z' : Fin 4 → ℝ → ℝ², IsHighModeBasis w k z z' ∧ IsSymplecticBasis w z z' 1 := by
  obtain ⟨z, z', hz⟩ := hw.higher_mode_fundamental_system hk
  exact hz.exists_isSymplecticBasis hw hk

end GLSolvability
