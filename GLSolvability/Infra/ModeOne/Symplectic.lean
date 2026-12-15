/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
import GLSolvability.Infra.ModeOne.Basis
import GLSolvability.Infra.ModeSystem.Lagrange

/-!
# Symplectic normalization of the mode-one basis

Node T6 of `BLUEPRINT.md`. For a matched basis `z` (T5, `IsModeOneBasis`), the Lagrange pairings
(K4) `ω(z₀, z₂)` and `ω(z₁, z₂)` vanish (they tend to `0` at `0⁺`, by the envelopes at `0` and
`w² ≤ K r²`), and `ω(z₀, z₃)`, `ω(z₁, z₃)` vanish (they tend to `0` at `∞`). Independence then
makes `ω(z₀, z₁)` and `ω(z₂, z₃)` nonzero (K4 `lagrangePairing_ne_zero`), and rescaling `z₁` and
`z₃` (K4 `isSymplecticBasis_smul`) gives a symplectic basis that is still matched, with `z₀ = z₁₁`
unchanged.

## Main results

* `GLSolvability.IsModeOneBasis.exists_isSymplecticBasis`
* `GLSolvability.IsVortexProfile.exists_modeOne_symplecticBasis`
-/

open Set Real Filter Topology

namespace GLSolvability

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

variable {w : ℝ → ℝ}

/-- `|u·v| ≤ |u₀| |v₀| + |u₁| |v₁|`. -/
private theorem abs_inner_le_comp (u v : ℝ²) :
    |inner ℝ u v| ≤ |u 0| * |v 0| + |u 1| * |v 1| := by
  have h : inner ℝ u v = u 0 * v 0 + u 1 * v 1 := by
    simp only [PiLp.inner_apply, Fin.sum_univ_two, RCLike.inner_apply, conj_trivial]
    ring
  rw [h, ← abs_mul, ← abs_mul]
  exact abs_add_le _ _

/-- The pairing at infinity, from componentwise bounds (`w ≤ 1`). -/
private theorem abs_lagrangePairing_le_comp (hw : IsVortexProfile w) {u u' v v' : ℝ → ℝ²}
    {r a b : ℝ} (hr : 0 < r)
    (hu : |u r 0| ≤ a ∧ |u r 1| ≤ a ∧ |u' r 0| ≤ a ∧ |u' r 1| ≤ a)
    (hv : |v r 0| ≤ b ∧ |v r 1| ≤ b ∧ |v' r 0| ≤ b ∧ |v' r 1| ≤ b) :
    |lagrangePairing w u u' v v' r| ≤ r * (4 * (a * b)) := by
  obtain ⟨hu0, hu1, hu0', hu1'⟩ := hu
  obtain ⟨hv0, hv1, hv0', hv1'⟩ := hv
  have ha : 0 ≤ a := (abs_nonneg _).trans hu0
  have hb : 0 ≤ b := (abs_nonneg _).trans hv0
  have hw1 : w r ^ 2 ≤ 1 := by
    have := hw.pos hr; have := hw.lt_one hr; nlinarith
  have h1 : |inner ℝ (u r) (v' r)| ≤ 2 * (a * b) := by
    refine (abs_inner_le_comp _ _).trans ?_
    have := mul_le_mul hu0 hv0' (abs_nonneg _) ha
    have := mul_le_mul hu1 hv1' (abs_nonneg _) ha
    linarith
  have h2 : |inner ℝ (u' r) (v r)| ≤ 2 * (a * b) := by
    refine (abs_inner_le_comp _ _).trans ?_
    have := mul_le_mul hu0' hv0 (abs_nonneg _) ha
    have := mul_le_mul hu1' hv1 (abs_nonneg _) ha
    linarith
  rw [lagrangePairing, abs_mul, abs_mul, abs_of_nonneg (sq_nonneg _), abs_of_pos hr]
  calc w r ^ 2 * r * |inner ℝ (u r) (v' r) - inner ℝ (u' r) (v r)|
      ≤ 1 * r * (2 * (a * b) + 2 * (a * b)) := by
        refine mul_le_mul (mul_le_mul_of_nonneg_right hw1 hr.le) ?_ (abs_nonneg _)
          (by linarith)
        exact (abs_sub _ _).trans (add_le_add h1 h2)
    _ = r * (4 * (a * b)) := by ring

/-- The pairing near the origin, from norm bounds and `w ≤ K r`. -/
private theorem abs_lagrangePairing_le_norm (hw : IsVortexProfile w) {u u' v v' : ℝ → ℝ²}
    {r K a a' b b' : ℝ} (hr : 0 < r) (hwK : w r ≤ K * r) (hu : ‖u r‖ ≤ a) (hu' : ‖u' r‖ ≤ a')
    (hv : ‖v r‖ ≤ b) (hv' : ‖v' r‖ ≤ b') :
    |lagrangePairing w u u' v v' r| ≤ K ^ 2 * r ^ 3 * (a * b' + a' * b) := by
  have ha : 0 ≤ a := (norm_nonneg _).trans hu
  have ha' : 0 ≤ a' := (norm_nonneg _).trans hu'
  have hwK2 : w r ^ 2 ≤ K ^ 2 * r ^ 2 := by
    rw [← mul_pow]; exact pow_le_pow_left₀ (hw.pos hr).le hwK 2
  have h1 : |inner ℝ (u r) (v' r)| ≤ a * b' :=
    (abs_real_inner_le_norm _ _).trans (mul_le_mul hu hv' (norm_nonneg _) ha)
  have h2 : |inner ℝ (u' r) (v r)| ≤ a' * b :=
    (abs_real_inner_le_norm _ _).trans (mul_le_mul hu' hv (norm_nonneg _) ha')
  rw [lagrangePairing, abs_mul, abs_mul, abs_of_nonneg (sq_nonneg _), abs_of_pos hr]
  calc w r ^ 2 * r * |inner ℝ (u r) (v' r) - inner ℝ (u' r) (v r)|
      ≤ K ^ 2 * r ^ 2 * r * (a * b' + a' * b) := by
        refine mul_le_mul (mul_le_mul_of_nonneg_right hwK2 hr.le) ?_ (abs_nonneg _)
          (by positivity)
        exact (abs_sub _ _).trans (add_le_add h1 h2)
    _ = K ^ 2 * r ^ 3 * (a * b' + a' * b) := by ring

/-- `C / rⁿ ≤ C r` for `r ≥ 1`, `C ≥ 0`. -/
private theorem div_pow_le_mul {C r : ℝ} (hC : 0 ≤ C) (hr : 1 ≤ r) (n : ℕ) :
    C / r ^ n ≤ C * r :=
  (div_le_self hC (one_le_pow₀ hr)).trans (le_mul_of_one_le_right hC hr)

/-- `C (r^{-a} e) ≤ C e` for `r ≥ 1`, `a ≥ 0`, `C, e ≥ 0`. -/
private theorem mul_rpow_neg_le {C r e a : ℝ} (hC : 0 ≤ C) (he : 0 ≤ e) (hr : 1 ≤ r)
    (ha : 0 ≤ a) : C * (r ^ (-a) * e) ≤ C * e := by
  have : r ^ (-a) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hr (by linarith)
  gcongr
  exact mul_le_of_le_one_left he this

/-- `|c| a ≤ M B` from `a ≤ B`, `|c| ≤ M`. -/
private theorem abs_mul_le_mul {a B c M : ℝ} (h : a ≤ B) (ha : 0 ≤ a) (hc : |c| ≤ M) :
    |c| * a ≤ M * B :=
  mul_le_mul hc h ha ((abs_nonneg c).trans hc)

/-- `a ≤ M B` from `a ≤ B`, `1 ≤ M`. -/
private theorem le_mul_of_le {a B M : ℝ} (h : a ≤ B) (ha : 0 ≤ a) (hM : 1 ≤ M) : a ≤ M * B :=
  h.trans (le_mul_of_one_le_left (ha.trans h) hM)

/-- Rescaling columns `1` and `3` of a matched basis by nonzero constants keeps it matched. -/
private theorem isModeOneBasis_rescale {z z' : Fin 4 → ℝ → ℝ²} (hz : IsModeOneBasis w z z')
    {c₁ c₃ : ℝ} (hc₁ : c₁ ≠ 0) (hc₃ : c₃ ≠ 0) :
    IsModeOneBasis w ![z 0, c₁ • z 1, z 2, c₃ • z 3] ![z' 0, c₁ • z' 1, z' 2, c₃ • z' 3] := by
  obtain ⟨hsol, h0, h0', hind, C, hC0, hCi⟩ := hz
  refine ⟨fun i ↦ ?_, by simpa using h0, by simpa using h0', fun c hc ↦ ?_, ?_⟩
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
      · exact (le_mul_of_le a1 (norm_nonneg _) hM1).trans_eq (by ring)
      · exact (le_mul_of_le a2 (norm_nonneg _) hM1).trans_eq (by ring)
      · exact (abs_mul_le_mul b1 (norm_nonneg _) hc₁M).trans_eq (by ring)
      · exact (abs_mul_le_mul b2 (norm_nonneg _) hc₁M).trans_eq (by ring)
      · exact (le_mul_of_le c1 (norm_nonneg _) hM1).trans_eq (by ring)
      · exact (le_mul_of_le c2 (norm_nonneg _) hM1).trans_eq (by ring)
      · exact (abs_mul_le_mul d1 (norm_nonneg _) hc₃M).trans_eq (by ring)
      · exact (abs_mul_le_mul d2 (norm_nonneg _) hc₃M).trans_eq (by ring)
    · obtain ⟨⟨a1, a2, a3, a4⟩, ⟨b1, b2, b3, b4⟩, ⟨c1, c2, c3, c4⟩, ⟨d1, d2, d3, d4⟩⟩ :=
        hCi r hr
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons, Pi.smul_apply,
        PiLp.smul_apply, smul_eq_mul, abs_mul]
      refine ⟨⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩⟩
      · exact (le_mul_of_le a1 (abs_nonneg _) hM1).trans_eq (by ring)
      · exact (le_mul_of_le a2 (abs_nonneg _) hM1).trans_eq (by ring)
      · exact (le_mul_of_le a3 (abs_nonneg _) hM1).trans_eq (by ring)
      · exact (le_mul_of_le a4 (abs_nonneg _) hM1).trans_eq (by ring)
      · exact (abs_mul_le_mul b1 (abs_nonneg _) hc₁M).trans_eq (by ring)
      · exact (abs_mul_le_mul b2 (abs_nonneg _) hc₁M).trans_eq (by ring)
      · exact (abs_mul_le_mul b3 (abs_nonneg _) hc₁M).trans_eq (by ring)
      · exact (abs_mul_le_mul b4 (abs_nonneg _) hc₁M).trans_eq (by ring)
      · exact (le_mul_of_le c1 (abs_nonneg _) hM1).trans_eq (by ring)
      · exact (le_mul_of_le c2 (abs_nonneg _) hM1).trans_eq (by ring)
      · exact (le_mul_of_le c3 (abs_nonneg _) hM1).trans_eq (by ring)
      · exact (le_mul_of_le c4 (abs_nonneg _) hM1).trans_eq (by ring)
      · exact (abs_mul_le_mul d1 (abs_nonneg _) hc₃M).trans_eq (by ring)
      · exact (abs_mul_le_mul d2 (abs_nonneg _) hc₃M).trans_eq (by ring)
      · exact (abs_mul_le_mul d3 (abs_nonneg _) hc₃M).trans_eq (by ring)
      · exact (abs_mul_le_mul d4 (abs_nonneg _) hc₃M).trans_eq (by ring)

/-- The four cross pairings of a matched basis vanish at `1`. -/
private theorem cross_pairings (hw : IsVortexProfile w) {z z' : Fin 4 → ℝ → ℝ²}
    (hz : IsModeOneBasis w z z') :
    lagrangePairing w (z 0) (z' 0) (z 2) (z' 2) 1 = 0 ∧
      lagrangePairing w (z 0) (z' 0) (z 3) (z' 3) 1 = 0 ∧
      lagrangePairing w (z 1) (z' 1) (z 2) (z' 2) 1 = 0 ∧
      lagrangePairing w (z 1) (z' 1) (z 3) (z' 3) 1 = 0 := by
  obtain ⟨hsol, -, -, -, C, hC0, hCi⟩ := hz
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
  -- limits at `0⁺`: `|ω| ≤ M r` on `(0, 1/2]`
  have hlin : Tendsto (fun r : ℝ ↦ 2 * K ^ 2 * C ^ 2 * r) (𝓝[>] 0) (𝓝 0) := by
    have : Tendsto (fun r : ℝ ↦ 2 * K ^ 2 * C ^ 2 * r) (𝓝 0) (𝓝 (2 * K ^ 2 * C ^ 2 * 0)) :=
      (continuous_const.mul continuous_id).tendsto 0
    simpa using tendsto_nhdsWithin_of_tendsto_nhds this
  have t02 : Tendsto (lagrangePairing w (z 0) (z' 0) (z 2) (z' 2)) (𝓝[>] 0) (𝓝 0) := by
    refine squeeze_zero_norm' ?_ hlin
    filter_upwards [Ioc_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2)] with r hr
    obtain ⟨⟨a1, a2⟩, -, ⟨c1, c2⟩, -⟩ := hC0 r hr
    rw [Real.norm_eq_abs]
    refine (abs_lagrangePairing_le_norm hw hr.1 (hwr r hr) a1 a2 c1 c2).trans ?_
    have hr0 := hr.1
    have hr1 : r ≤ 1 := by linarith [hr.2]
    have e : K ^ 2 * r ^ 3 * (C / r * C + C / r ^ 2 * (C * r)) = 2 * K ^ 2 * C ^ 2 * r * r := by
      field_simp; ring
    rw [e]
    exact mul_le_of_le_one_right (by positivity) hr1
  have t12 : Tendsto (lagrangePairing w (z 1) (z' 1) (z 2) (z' 2)) (𝓝[>] 0) (𝓝 0) := by
    refine squeeze_zero_norm' ?_ hlin
    filter_upwards [Ioc_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2)] with r hr
    obtain ⟨-, ⟨b1, b2⟩, ⟨c1, c2⟩, -⟩ := hC0 r hr
    rw [Real.norm_eq_abs]
    refine (abs_lagrangePairing_le_norm hw hr.1 (hwr r hr) b1 b2 c1 c2).trans ?_
    have hr0 := hr.1
    have hlog : |log r| * r ≤ 1 := by
      have := Real.abs_log_mul_self_lt r hr0 (by linarith [hr.2])
      rw [abs_mul, abs_of_pos hr0] at this
      exact this.le
    have e : K ^ 2 * r ^ 3 * (C * |log r| / r * C + C * |log r| / r ^ 2 * (C * r)) =
        2 * K ^ 2 * C ^ 2 * r * (|log r| * r) := by
      field_simp; ring
    rw [e]
    exact mul_le_of_le_one_right (by positivity) hlog
  -- limits at `∞`: `|ω| ≤ 4 C² r² e^{−√2 r}` on `[1, ∞)`
  have hexp : Tendsto (fun r : ℝ ↦ 4 * C ^ 2 * (r ^ (2 : ℝ) * exp (-√2 * r))) atTop (𝓝 0) := by
    simpa using (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 2 √2 (by positivity)).const_mul
      (4 * C ^ 2)
  have hE : ∀ r : ℝ, 1 ≤ r → ∀ (u u' : ℝ → ℝ²),
      (|u r 0| ≤ C * r ∧ |u r 1| ≤ C * r ∧ |u' r 0| ≤ C * r ∧ |u' r 1| ≤ C * r) →
      |lagrangePairing w u u' (z 3) (z' 3) r| ≤ 4 * C ^ 2 * (r ^ (2 : ℝ) * exp (-√2 * r)) := by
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
    rw [Real.rpow_two, neg_mul]
    ring
  have t03 : Tendsto (lagrangePairing w (z 0) (z' 0) (z 3) (z' 3)) atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ hexp
    filter_upwards [eventually_ge_atTop 1] with r hr
    obtain ⟨⟨a1, a2, a3, a4⟩, -⟩ := hCi r (by linarith)
    exact hE r hr _ _ ⟨a1.trans (by simpa using div_pow_le_mul hC hr 1),
      a2.trans (div_pow_le_mul hC hr 3), a3.trans (div_pow_le_mul hC hr 2),
      a4.trans (div_pow_le_mul hC hr 4)⟩
  have t13 : Tendsto (lagrangePairing w (z 1) (z' 1) (z 3) (z' 3)) atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ hexp
    filter_upwards [eventually_ge_atTop 1] with r hr
    obtain ⟨-, ⟨b1, b2, b3, b4⟩, -⟩ := hCi r (by linarith)
    exact hE r hr _ _ ⟨b1, b2.trans (by simpa using div_pow_le_mul hC hr 1),
      b3.trans (le_mul_of_one_le_right hC hr), b4.trans (div_pow_le_mul hC hr 2)⟩
  have hsol' := fun i ↦ hsol i
  exact ⟨hw.lagrangePairing_eq_of_tendsto isOpen_Ioi ordConnected_Ioi subset_rfl (hsol' 0)
      (hsol' 2) hl0 t02 h1,
    hw.lagrangePairing_eq_of_tendsto isOpen_Ioi ordConnected_Ioi subset_rfl (hsol' 0)
      (hsol' 3) hlT t03 h1,
    hw.lagrangePairing_eq_of_tendsto isOpen_Ioi ordConnected_Ioi subset_rfl (hsol' 1)
      (hsol' 2) hl0 t12 h1,
    hw.lagrangePairing_eq_of_tendsto isOpen_Ioi ordConnected_Ioi subset_rfl (hsol' 1)
      (hsol' 3) hlT t13 h1⟩

/-- Blueprint T6: a matched mode-one basis can be rescaled (its columns `1` and `3`) into a
matched basis that is symplectic (K4) at `1`. -/
theorem IsModeOneBasis.exists_isSymplecticBasis (hw : IsVortexProfile w)
    {z z' : Fin 4 → ℝ → ℝ²} (hz : IsModeOneBasis w z z') :
    ∃ y y' : Fin 4 → ℝ → ℝ², IsModeOneBasis w y y' ∧ IsSymplecticBasis w y y' 1 := by
  obtain ⟨h02, h03, h12, h13⟩ := cross_pairings hw hz
  obtain ⟨h01, h23⟩ := hw.lagrangePairing_ne_zero isOpen_Ioi ordConnected_Ioi subset_rfl hz.1
    hz.2.2.2.1 (by norm_num : (1 : ℝ) ∈ Ioi 0) h02 h03 h12
  refine ⟨_, _, isModeOneBasis_rescale hz (neg_ne_zero.mpr (inv_ne_zero h01))
    (neg_ne_zero.mpr (inv_ne_zero h23)), isSymplecticBasis_smul h02 h03 h12 h13 ?_ ?_⟩
  · rw [neg_mul, inv_mul_cancel₀ h01]
  · rw [neg_mul, inv_mul_cancel₀ h23]

/-- Blueprint T6: the homogeneous mode-one system of type 1 has a matched basis (T5) that is
symplectic (K4) at `1`, with `z 0` the translation solution. -/
theorem IsVortexProfile.exists_modeOne_symplecticBasis (hw : IsVortexProfile w) :
    ∃ z z' : Fin 4 → ℝ → ℝ², IsModeOneBasis w z z' ∧ IsSymplecticBasis w z z' 1 := by
  obtain ⟨z, z', hz⟩ := hw.mode_one_fundamental_system
  exact hz.exists_isSymplecticBasis hw

end GLSolvability
