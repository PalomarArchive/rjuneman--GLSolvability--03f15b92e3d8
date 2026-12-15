/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
import GLSolvability.Infra.HigherModes.Origin
import GLSolvability.Infra.HigherModes.Infinity
import GLSolvability.Infra.ModeSystem.Energy
import GLSolvability.Infra.ModeSystem.Conjugacy

/-!
# Nondegeneracy in the higher modes

Node H3 of `BLUEPRINT.md` (Lemma 4.3 of the paper), proved without the nondegeneracy theorem of
Pacard and Rivière: for `k ≥ 2`, a solution of the homogeneous mode-`k` system (4.9) of type 1
that is `O(r⁻¹)` at `0` and bounded at `∞` is zero. (Type 2 follows by the conjugacy of K2.)

By the origin basis (H1), such a solution is a combination of the columns `r^{k−2}(1,−1) + …` and
`r^k(1,1) + …`, so it is `O(r^{k−2})` with derivative `O(r^{k−3})` at `0`; by the infinity basis
(H2) it is a combination of the decaying columns, so it is `O(r^{−k})` with derivative
`O(r^{−k−1})` at `∞`. Then `w² r u·u' → 0` at both ends and the energy identity (K6) applies.

## Main results

* `GLSolvability.IsVortexProfile.highMode_bound_origin_of_isBigO`: a solution `O(r⁻¹)` at `0` is
  `O(r^{k−2})` with derivative `O(r^{k−3})` (for D1, D3).
* `GLSolvability.IsVortexProfile.tendsto_highMode_flux_nhdsGT_zero`: its flux `w² r v·v'` tends to
  `0` at `0` (the boundary term of K6 at the origin).
* `GLSolvability.IsVortexProfile.higher_mode_kernel_trivial`
* `GLSolvability.IsVortexProfile.higher_mode_kernel_trivial_of_sq_eq_one`: both types (K2).
-/

open Set Filter Topology Asymptotics Real

namespace GLSolvability

open HigherModeOrigin

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

variable {w : ℝ → ℝ} {k : ℕ} {v v' : ℝ → ℝ²}

/-! ### Elementary helpers -/

/-- `‖x‖ ≤ |x₀| + |x₁|` on `ℝ²` (copied from T4, where it is private). -/
private theorem norm_le_abs_add_abs (x : ℝ²) : ‖x‖ ≤ |x 0| + |x 1| := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_two, Real.norm_eq_abs, Real.norm_eq_abs]
  rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ |x 0| + |x 1|)]
  refine Real.sqrt_le_sqrt ?_
  nlinarith [abs_nonneg (x 0), abs_nonneg (x 1)]

/-- A component is bounded by the norm (copied from T4, where it is private). -/
private theorem abs_apply_le_norm (x : ℝ²) (j : Fin 2) : |x j| ≤ ‖x‖ := by
  have := PiLp.norm_apply_le x j
  rwa [Real.norm_eq_abs] at this

/-- `C e ≤ |C| K` for `0 ≤ e ≤ K` (copied from T4, where it is private). -/
private theorem mul_le_abs_mul {C e K : ℝ} (he : 0 ≤ e) (hK : e ≤ K) : C * e ≤ |C| * K :=
  (mul_le_mul_of_nonneg_right (le_abs_self C) he).trans
    (mul_le_mul_of_nonneg_left hK (abs_nonneg C))

/-- A number `a` with `|a| g ≤ M` beyond `R`, where `g → ∞`, vanishes (copied from H2's
`InfinityIndependence`, where it is private). -/
private theorem eq_zero_of_abs_mul_le {a M R : ℝ} {g : ℝ → ℝ} (hg : Tendsto g atTop atTop)
    (h : ∀ r, R < r → |a| * g r ≤ M) : a = 0 := by
  by_contra ha
  have hpos : 0 < |a| := abs_pos.2 ha
  obtain ⟨r, hr1, hr2⟩ := ((hg.eventually_gt_atTop ((M + 1) / |a|)).and
    (eventually_gt_atTop R)).exists
  have h1 := h r hr2
  have h2 : (M + 1) / |a| * |a| < g r * |a| := mul_lt_mul_of_pos_right hr1 hpos
  rw [div_mul_cancel₀ _ hpos.ne'] at h2
  linarith

/-- A lower bound from an asymptotic expansion with a small relative error (copied from H2's
`InfinityIndependence`, where it is private). -/
private theorem half_le_of_sub {a X C ρ : ℝ} (h : |a - X| ≤ C * (ρ * X)) (hX : 0 ≤ X)
    (hρ : 0 ≤ ρ) (hCρ : |C| * ρ ≤ 1 / 2) : X / 2 ≤ |a| := by
  have h1 := abs_sub_abs_le_abs_sub X a
  rw [abs_sub_comm, abs_of_nonneg hX] at h1
  have h2 : C * (ρ * X) ≤ |C| * ρ * X := by
    rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_abs_self C) hρ) hX
  have h3 : |C| * ρ * X ≤ 1 / 2 * X := mul_le_mul_of_nonneg_right hCρ hX
  linarith

/-- An upper bound from an asymptotic expansion: `|a − X| ≤ C Y`, `|X| ≤ A Z`, `0 ≤ Y ≤ Z` and
`A + |C| ≤ K` give `|a| ≤ K Z`. -/
private theorem abs_le_of_sub_le {a X C Y A Z K : ℝ} (h : |a - X| ≤ C * Y) (hX : |X| ≤ A * Z)
    (hY : 0 ≤ Y) (hYZ : Y ≤ Z) (hK : A + |C| ≤ K) : |a| ≤ K * Z := by
  have hZ : 0 ≤ Z := hY.trans hYZ
  have h1 := abs_sub_abs_le_abs_sub a X
  have h2 : C * Y ≤ |C| * Z := mul_le_abs_mul hY hYZ
  have h3 : A * Z + |C| * Z ≤ K * Z := by rw [← add_mul]; exact mul_le_mul_of_nonneg_right hK hZ
  linarith

/-! ### Step 1: at the origin -/

/-- Blueprint H3, step 1: for `k ≥ 2`, a homogeneous type-1 solution of the mode-`k` system that is
`O(r⁻¹)` at `0` is `O(r^{k−2})` with derivative `O(r^{k−3})` near `0` (H1). -/
theorem IsVortexProfile.highMode_bound_origin_of_isBigO (hw : IsVortexProfile w) (hk : 2 ≤ k)
    (hv : IsModeSolution w k 1 (Ioi 0) 0 v v') (h0 : v =O[𝓝[>] 0] fun r ↦ r⁻¹) :
    ∃ δ > 0, ∃ C, ∀ r ∈ Ioc 0 δ, ‖v r‖ ≤ C * r ^ ((k : ℤ) - 2) ∧
      ‖v' r‖ ≤ C * r ^ ((k : ℤ) - 3) := by
  obtain ⟨M, hM⟩ := h0.bound
  obtain ⟨δ₀, hδ₀, hsub⟩ := mem_nhdsGT_iff_exists_Ioc_subset.1 hM
  have hM' : ∀ r ∈ Ioc 0 δ₀, ‖v r‖ ≤ M * r⁻¹ := fun r hr ↦ by
    have h := hsub hr
    simp only [mem_ofPred_eq, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hr.1)] at h
    exact h
  obtain ⟨u, u', -, ⟨δ, hδ, C, hb⟩, -, hspan⟩ :=
    IsVortexProfile.exists_highMode_origin_basis hw hk
  obtain ⟨c, hvc, hvc'⟩ := hspan v v' hv
  set δ₁ := min δ δ₀ with hδ₁
  have hδ₁0 : 0 < δ₁ := lt_min hδ.1 hδ₀
  have hδ₁δ : δ₁ ≤ δ := min_le_left _ _
  have hδ₁2 : δ₁ ≤ 1 / 2 := hδ₁δ.trans hδ.2
  have hC : 0 ≤ C := by
    have := (norm_nonneg _).trans (hb δ ⟨hδ.1, le_rfl⟩).2.1.1
    exact nonneg_of_mul_nonneg_left this (zpow_pos hδ.1 _)
  have henv : OriginEnvelopes k u δ₁ C := fun r hr ↦
    have h := hb r ⟨hr.1, hr.2.trans hδ₁δ⟩
    ⟨h.1.1, h.2.1.1, h.2.2.1.1, h.2.2.2.1⟩
  obtain ⟨h0, h3⟩ := singular_coeffs_eq_zero hk hδ₁0 hδ₁2 hC henv c (M := M) fun r hr ↦ by
    have := hvc hr.1
    simp only [Finset.sum_apply, Pi.smul_apply] at this
    rw [← this]
    exact hM' r ⟨hr.1, hr.2.trans (min_le_right _ _)⟩
  have hk1 : k ≠ 1 := by omega
  have hkR : (2 : ℝ) ≤ k := by exact_mod_cast hk
  refine ⟨δ₁, hδ₁0, (|c 1| + |c 2|) * (2 * k + 2 + C), fun r hr ↦ ?_⟩
  have hr0 := hr.1
  have hr1 : r ≤ 1 := by linarith [hr.2]
  obtain ⟨-, ⟨b1, b1'⟩, ⟨b2, b2'⟩, -⟩ := hb r ⟨hr0, hr.2.trans hδ₁δ⟩
  have ev : v r = c 1 • u 1 r + c 2 • u 2 r := by
    rw [hvc hr0]; simp [Fin.sum_univ_four, h0, h3]
  have ev' : v' r = c 1 • u' 1 r + c 2 • u' 2 r := by
    rw [hvc' hr0]; simp [Fin.sum_univ_four, h0, h3]
  have z : ∀ j : ℤ, 0 < r ^ j := fun j ↦ zpow_pos hr0 j
  have mono : ∀ {i j : ℤ}, i ≤ j → r ^ j ≤ r ^ i := fun h ↦
    zpow_le_zpow_right_of_le_one₀ hr0 hr1 h
  have tl : ∀ a b : ℝ, ‖(!₂[a, b] : ℝ²)‖ ≤ |a| + |b| := fun a b ↦ by
    simpa using norm_le_abs_add_abs (!₂[a, b] : ℝ²)
  have nE1 : ‖eulerBasis k 1 r‖ ≤ 2 * r ^ ((k : ℤ) - 2) := by
    have : eulerBasis k 1 r = !₂[r ^ ((k : ℤ) - 2), -r ^ ((k : ℤ) - 2)] := by
      ext i; fin_cases i <;> simp [eulerBasis, hk1]
    rw [this]; refine (tl _ _).trans ?_
    rw [abs_neg, abs_of_pos (z _)]; linarith
  have nE2 : ‖eulerBasis k 2 r‖ ≤ 2 * r ^ ((k : ℤ) - 2) := by
    have : eulerBasis k 2 r = !₂[r ^ (k : ℤ), r ^ (k : ℤ)] := by
      ext i; fin_cases i <;> simp [eulerBasis]
    rw [this]; refine (tl _ _).trans ?_
    rw [abs_of_pos (z _)]; linarith [mono (show (k : ℤ) - 2 ≤ k by omega)]
  have nE1' : ‖eulerBasisDeriv k 1 r‖ ≤ 2 * k * r ^ ((k : ℤ) - 3) := by
    have : eulerBasisDeriv k 1 r = !₂[((k : ℝ) - 2) * r ^ ((k : ℤ) - 3),
        -(((k : ℝ) - 2) * r ^ ((k : ℤ) - 3))] := by
      ext i; fin_cases i <;> simp [eulerBasisDeriv, hk1]
    rw [this]; refine (tl _ _).trans ?_
    rw [abs_neg, abs_mul, abs_of_nonneg (by linarith : (0 : ℝ) ≤ (k : ℝ) - 2), abs_of_pos (z _)]
    nlinarith [z ((k : ℤ) - 3)]
  have nE2' : ‖eulerBasisDeriv k 2 r‖ ≤ 2 * k * r ^ ((k : ℤ) - 3) := by
    have : eulerBasisDeriv k 2 r =
        !₂[(k : ℝ) * r ^ ((k : ℤ) - 1), (k : ℝ) * r ^ ((k : ℤ) - 1)] := by
      ext i; fin_cases i <;> simp [eulerBasisDeriv]
    rw [this]; refine (tl _ _).trans ?_
    rw [abs_mul, Nat.abs_cast, abs_of_pos (z _)]
    nlinarith [mono (show (k : ℤ) - 3 ≤ k - 1 by omega), z ((k : ℤ) - 1)]
  have n1 : ‖u 1 r‖ ≤ (2 * k + 2 + C) * r ^ ((k : ℤ) - 2) := by
    have := norm_le_insert' (u 1 r) (eulerBasis k 1 r)
    nlinarith [mono (show (k : ℤ) - 2 ≤ k by omega), z (k : ℤ)]
  have n2 : ‖u 2 r‖ ≤ (2 * k + 2 + C) * r ^ ((k : ℤ) - 2) := by
    have := norm_le_insert' (u 2 r) (eulerBasis k 2 r)
    nlinarith [mono (show (k : ℤ) - 2 ≤ k + 2 by omega), z ((k : ℤ) + 2)]
  have n1' : ‖u' 1 r‖ ≤ (2 * k + 2 + C) * r ^ ((k : ℤ) - 3) := by
    have := norm_le_insert' (u' 1 r) (eulerBasisDeriv k 1 r)
    nlinarith [mono (show (k : ℤ) - 3 ≤ k - 1 by omega), z ((k : ℤ) - 1), z ((k : ℤ) - 3)]
  have n2' : ‖u' 2 r‖ ≤ (2 * k + 2 + C) * r ^ ((k : ℤ) - 3) := by
    have := norm_le_insert' (u' 2 r) (eulerBasisDeriv k 2 r)
    nlinarith [mono (show (k : ℤ) - 3 ≤ k + 1 by omega), z ((k : ℤ) + 1), z ((k : ℤ) - 3)]
  constructor
  · rw [ev]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
    nlinarith [mul_le_mul_of_nonneg_left n1 (abs_nonneg (c 1)),
      mul_le_mul_of_nonneg_left n2 (abs_nonneg (c 2))]
  · rw [ev']
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
    nlinarith [mul_le_mul_of_nonneg_left n1' (abs_nonneg (c 1)),
      mul_le_mul_of_nonneg_left n2' (abs_nonneg (c 2))]

/-! ### Step 2: at infinity -/

/-- `e^{−√2 r} ≤ r⁻¹` for `r > 0`. -/
private theorem exp_neg_le_inv {r : ℝ} (hr : 0 < r) : exp (-(√2 * r)) ≤ r⁻¹ := by
  have hs : 1 ≤ √2 := by
    rw [show (1 : ℝ) = √1 by simp]; exact Real.sqrt_le_sqrt (by norm_num)
  have h1 : r ≤ exp (√2 * r) := by
    have := Real.add_one_le_exp (√2 * r)
    nlinarith
  rw [Real.exp_neg]
  exact inv_anti₀ hr h1

/-- Column `0` of H2 (`r^{−k}`): all four components are `≤ K r⁻¹` for `r ≥ 1`. -/
private theorem col0_le {k : ℕ} (hk : 1 ≤ k) {C r x0 x1 y0 y1 : ℝ} (hr1 : 1 ≤ r)
    (a0 : |x0 - r ^ (-(k : ℤ))| ≤ C * r ^ (-(k : ℤ) - 2))
    (a1 : |x1 + k * r ^ (-(k : ℤ) - 2)| ≤ C * r ^ (-(k : ℤ) - 4))
    (a0' : |y0 + k * r ^ (-(k : ℤ) - 1)| ≤ C * r ^ (-(k : ℤ) - 3))
    (a1' : |y1 - k * (k + 2) * r ^ (-(k : ℤ) - 3)| ≤ C * r ^ (-(k : ℤ) - 5)) :
    |x0| ≤ ((k : ℝ) * (k + 2) + 2 + |C|) * r⁻¹ ∧ |x1| ≤ ((k : ℝ) * (k + 2) + 2 + |C|) * r⁻¹ ∧
      |y0| ≤ ((k : ℝ) * (k + 2) + 2 + |C|) * r⁻¹ ∧
      |y1| ≤ ((k : ℝ) * (k + 2) + 2 + |C|) * r⁻¹ := by
  have hr0 : 0 < r := by linarith
  have zle : ∀ n : ℤ, n ≤ -1 → r ^ n ≤ r⁻¹ := fun n hn ↦ by
    have := zpow_le_zpow_right₀ hr1 hn
    rwa [zpow_neg_one] at this
  have zp : ∀ n : ℤ, 0 < r ^ n := fun n ↦ zpow_pos hr0 n
  have hkpos : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have kK : (k : ℝ) + |C| ≤ (k : ℝ) * (k + 2) + 2 + |C| := by nlinarith
  have oK : 1 + |C| ≤ (k : ℝ) * (k + 2) + 2 + |C| := by nlinarith
  have kkK : (k : ℝ) * (k + 2) + |C| ≤ (k : ℝ) * (k + 2) + 2 + |C| := by linarith
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine abs_le_of_sub_le a0 (A := 1) ?_ (zp _).le (zle _ (by omega)) oK
    rw [abs_of_pos (zp _), one_mul]; exact zle _ (by omega)
  · refine abs_le_of_sub_le (X := -(k * r ^ (-(k : ℤ) - 2))) (A := k)
      (by rwa [sub_neg_eq_add]) ?_ (zp _).le (zle _ (by omega)) kK
    rw [abs_neg, abs_mul, Nat.abs_cast, abs_of_pos (zp _)]
    exact mul_le_mul_of_nonneg_left (zle _ (by omega)) hkpos
  · refine abs_le_of_sub_le (X := -(k * r ^ (-(k : ℤ) - 1))) (A := k)
      (by rwa [sub_neg_eq_add]) ?_ (zp _).le (zle _ (by omega)) kK
    rw [abs_neg, abs_mul, Nat.abs_cast, abs_of_pos (zp _)]
    exact mul_le_mul_of_nonneg_left (zle _ (by omega)) hkpos
  · refine abs_le_of_sub_le a1' (A := k * (k + 2)) ?_ (zp _).le (zle _ (by omega)) kkK
    rw [abs_mul, abs_of_pos (zp _), abs_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_left (zle _ (by omega)) (by positivity)

/-- Column `3` of H2 (`e^{−√2 r}`): all four components are `≤ K r⁻¹` for `r ≥ 1`. -/
private theorem col3_le {k : ℕ} {C r x0 x1 y0 y1 : ℝ} (hr1 : 1 ≤ r)
    (e0 : |x0 - k * (r ^ (-(5 / 2 : ℝ)) * exp (-(√2 * r)))| ≤
      C * (r ^ (-(7 / 2 : ℝ)) * exp (-(√2 * r))))
    (e1 : |x1 - r ^ (-(1 / 2 : ℝ)) * exp (-(√2 * r))| ≤
      C * (r ^ (-(3 / 2 : ℝ)) * exp (-(√2 * r))))
    (e0' : |y0 + √2 * k * (r ^ (-(5 / 2 : ℝ)) * exp (-(√2 * r)))| ≤
      C * (r ^ (-(7 / 2 : ℝ)) * exp (-(√2 * r))))
    (e1' : |y1 + √2 * (r ^ (-(1 / 2 : ℝ)) * exp (-(√2 * r)))| ≤
      C * (r ^ (-(3 / 2 : ℝ)) * exp (-(√2 * r)))) :
    |x0| ≤ ((k : ℝ) * (k + 2) + 2 + |C|) * r⁻¹ ∧ |x1| ≤ ((k : ℝ) * (k + 2) + 2 + |C|) * r⁻¹ ∧
      |y0| ≤ ((k : ℝ) * (k + 2) + 2 + |C|) * r⁻¹ ∧
      |y1| ≤ ((k : ℝ) * (k + 2) + 2 + |C|) * r⁻¹ := by
  have hr0 : 0 < r := by linarith
  have hE : 0 < exp (-(√2 * r)) := exp_pos _
  have pE : ∀ a : ℝ, 0 ≤ a → r ^ (-a) * exp (-(√2 * r)) ≤ r⁻¹ := fun a ha ↦
    (mul_le_of_le_one_left hE.le
      (Real.rpow_le_one_of_one_le_of_nonpos hr1 (by linarith))).trans (exp_neg_le_inv hr0)
  have pE0 : ∀ a : ℝ, 0 ≤ r ^ (-a) * exp (-(√2 * r)) := fun a ↦
    (mul_pos (Real.rpow_pos_of_pos hr0 _) hE).le
  have hkpos : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hs0 := Real.sqrt_nonneg 2
  have hs2 : √2 ≤ 2 := by
    nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]
  have kK : (k : ℝ) + |C| ≤ (k : ℝ) * (k + 2) + 2 + |C| := by nlinarith
  have oK : 1 + |C| ≤ (k : ℝ) * (k + 2) + 2 + |C| := by nlinarith
  have skK : √2 * k + |C| ≤ (k : ℝ) * (k + 2) + 2 + |C| := by nlinarith
  have sK : √2 + |C| ≤ (k : ℝ) * (k + 2) + 2 + |C| := by nlinarith
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine abs_le_of_sub_le e0 (A := k) ?_ (pE0 _) (pE _ (by norm_num)) kK
    rw [abs_mul, Nat.abs_cast, abs_of_nonneg (pE0 _)]
    exact mul_le_mul_of_nonneg_left (pE _ (by norm_num)) hkpos
  · refine abs_le_of_sub_le e1 (A := 1) ?_ (pE0 _) (pE _ (by norm_num)) oK
    rw [abs_of_nonneg (pE0 _), one_mul]; exact pE _ (by norm_num)
  · refine abs_le_of_sub_le (X := -(√2 * k * (r ^ (-(5 / 2 : ℝ)) * exp (-(√2 * r)))))
      (A := √2 * k) (by rwa [sub_neg_eq_add]) ?_ (pE0 _) (pE _ (by norm_num)) skK
    rw [abs_neg, abs_mul, abs_of_nonneg (pE0 _), abs_of_nonneg (by positivity : (0 : ℝ) ≤ √2 * k)]
    exact mul_le_mul_of_nonneg_left (pE _ (by norm_num)) (by positivity)
  · refine abs_le_of_sub_le (X := -(√2 * (r ^ (-(1 / 2 : ℝ)) * exp (-(√2 * r)))))
      (A := √2) (by rwa [sub_neg_eq_add]) ?_ (pE0 _) (pE _ (by norm_num)) sK
    rw [abs_neg, abs_mul, abs_of_nonneg (pE0 _), abs_of_nonneg hs0]
    exact mul_le_mul_of_nonneg_left (pE _ (by norm_num)) hs0

/-- Column `1` of H2 (`r^k`): the second component is `≤ K r^k`, the first `≥ r^k / 2`. -/
private theorem col1_bounds {k : ℕ} {C r x0 x1 : ℝ} (hr1 : 1 ≤ r) (hrC : 2 * |C| + 1 ≤ r)
    (b0 : |x0 - r ^ (k : ℤ)| ≤ C * r ^ ((k : ℤ) - 2))
    (b1 : |x1 + k * r ^ ((k : ℤ) - 2)| ≤ C * r ^ ((k : ℤ) - 4)) :
    |x1| ≤ ((k : ℝ) * (k + 2) + 2 + |C|) * r ^ (k : ℤ) ∧ r ^ (k : ℤ) / 2 ≤ |x0| := by
  have hr0 : 0 < r := by linarith
  have zp : ∀ n : ℤ, 0 < r ^ n := fun n ↦ zpow_pos hr0 n
  have zlek : ∀ n : ℤ, n ≤ k → r ^ n ≤ r ^ (k : ℤ) := fun n hn ↦ zpow_le_zpow_right₀ hr1 hn
  have hkpos : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have kK : (k : ℝ) + |C| ≤ (k : ℝ) * (k + 2) + 2 + |C| := by nlinarith
  refine ⟨?_, ?_⟩
  · refine abs_le_of_sub_le (X := -(k * r ^ ((k : ℤ) - 2))) (A := k)
      (by rwa [sub_neg_eq_add]) ?_ (zp _).le (zlek _ (by omega)) kK
    rw [abs_neg, abs_mul, Nat.abs_cast, abs_of_pos (zp _)]
    exact mul_le_mul_of_nonneg_left (zlek _ (by omega)) hkpos
  · have e : r ^ ((k : ℤ) - 2) = (r ^ 2)⁻¹ * r ^ (k : ℤ) := by
      rw [zpow_sub₀ hr0.ne', div_eq_inv_mul, zpow_two, pow_two]
    refine half_le_of_sub (b0.trans_eq (by rw [e])) (zp _).le (by positivity) ?_
    have hr2 : r ≤ r ^ 2 := by rw [sq]; exact le_mul_of_one_le_left hr0.le hr1
    rw [← div_eq_mul_inv, div_le_iff₀ (by positivity)]
    linarith [abs_nonneg C]

/-- Column `2` of H2 (`e^{√2 r}`): the second component is `≥ r^{−1/2} e^{√2 r} / 2`. -/
private theorem col2_ge {C r x1 : ℝ} (hr1 : 1 ≤ r) (hrC : 2 * |C| + 1 ≤ r)
    (g1 : |x1 - r ^ (-(1 / 2 : ℝ)) * exp (√2 * r)| ≤ C * (r ^ (-(3 / 2 : ℝ)) * exp (√2 * r))) :
    r ^ (-(1 / 2 : ℝ)) * exp (√2 * r) / 2 ≤ |x1| := by
  have hr0 : 0 < r := by linarith
  have e3 : r ^ (-(3 / 2 : ℝ)) * exp (√2 * r) = r⁻¹ * (r ^ (-(1 / 2 : ℝ)) * exp (√2 * r)) := by
    rw [← ModeOneInfinity.rpow_neg_one' r, ← mul_assoc,
      ModeOneInfinity.rpow_mul_rpow_of_add hr0 (show (-1 : ℝ) + -(1 / 2) = -(3 / 2) by norm_num)]
  refine half_le_of_sub (g1.trans_eq (by rw [e3])) (by positivity) (inv_pos.2 hr0).le ?_
  rw [← div_eq_mul_inv, div_le_iff₀ hr0]
  linarith

/-- `r^{−1/2} e^{√2 r} / r^k → ∞`. -/
private theorem tendsto_growth (k : ℕ) :
    Tendsto (fun r : ℝ ↦ r ^ (-(1 / 2 : ℝ)) * exp (√2 * r) / r ^ (k : ℤ)) atTop atTop := by
  refine (tendsto_exp_mul_div_rpow_atTop ((k : ℝ) + 1 / 2) √2 (by positivity)).congr' ?_
  filter_upwards [eventually_gt_atTop 0] with r hr
  rw [Real.rpow_add hr, Real.rpow_neg hr.le, Real.rpow_natCast, zpow_natCast]
  field_simp

/-- **At `∞`** (H2): a solution of (4.9) bounded at `∞` has no component on the two growing
columns of H2's basis, so it and its derivative are `O(r⁻¹)` there. -/
private theorem highMode_bound_atTop_of_isBigO_one (hw : IsVortexProfile w) (hk : 2 ≤ k)
    (hv : IsModeSolution w k 1 (Ioi 0) 0 v v') (hinf : v =O[atTop] fun _ ↦ (1 : ℝ)) :
    ∃ R > 0, ∃ B, ∀ r, R ≤ r → ‖v r‖ ≤ B * r⁻¹ ∧ ‖v' r‖ ≤ B * r⁻¹ := by
  obtain ⟨U, U', -, ⟨R₀, hR₀, C, hb⟩, -, hspan⟩ := hw.exists_highMode_infinity_basis hk
  obtain ⟨d, hd, hd'⟩ := hspan v v' hv
  obtain ⟨M, hM⟩ := hinf.bound
  obtain ⟨R₁, hR₁⟩ := eventually_atTop.1 hM
  have hcomp : ∀ r, 0 < r → ∀ j : Fin 2, v r j = d 0 * U 0 r j + d 1 * U 1 r j +
      d 2 * U 2 r j + d 3 * U 3 r j := by
    intro r hr j
    rw [hd (show r ∈ Ioi 0 from hr)]
    simp [Finset.sum_apply, Fin.sum_univ_four]
  have hcomp' : ∀ r, 0 < r → ∀ j : Fin 2, v' r j = d 0 * U' 0 r j + d 1 * U' 1 r j +
      d 2 * U' 2 r j + d 3 * U' 3 r j := by
    intro r hr j
    rw [hd' (show r ∈ Ioi 0 from hr)]
    simp [Finset.sum_apply, Fin.sum_univ_four]
  set K : ℝ := (k : ℝ) * (k + 2) + 2 + |C| with hK
  have hK0 : 0 ≤ K := by rw [hK]; positivity
  set R : ℝ := max (max R₀ (2 * |C| + 1)) R₁ with hR
  have hRR₀ : R₀ ≤ R := (le_max_left _ _).trans (le_max_left _ _)
  have hRC : 2 * |C| + 1 ≤ R := (le_max_right _ _).trans (le_max_left _ _)
  have hRR₁ : R₁ ≤ R := le_max_right _ _
  have hR1 : 1 ≤ R := hR₀.trans hRR₀
  have hR0 : 0 < R := by linarith
  -- pointwise bounds beyond `R`
  have bnd : ∀ r, R ≤ r →
      (|U 0 r 0| ≤ K * r⁻¹ ∧ |U 0 r 1| ≤ K * r⁻¹ ∧ |U' 0 r 0| ≤ K * r⁻¹ ∧
        |U' 0 r 1| ≤ K * r⁻¹) ∧
      (|U 3 r 0| ≤ K * r⁻¹ ∧ |U 3 r 1| ≤ K * r⁻¹ ∧ |U' 3 r 0| ≤ K * r⁻¹ ∧
        |U' 3 r 1| ≤ K * r⁻¹) ∧
      (|U 1 r 1| ≤ K * r ^ (k : ℤ) ∧ r ^ (k : ℤ) / 2 ≤ |U 1 r 0|) ∧
      r ^ (-(1 / 2 : ℝ)) * exp (√2 * r) / 2 ≤ |U 2 r 1| ∧ |v r 0| ≤ |M| ∧ |v r 1| ≤ |M| := by
    intro r hr
    have hr1 : 1 ≤ r := hR1.trans hr
    have hrC : 2 * |C| + 1 ≤ r := hRC.trans hr
    obtain ⟨⟨a0, a1, a0', a1'⟩, ⟨b0, b1, -, -⟩, ⟨-, g1, -, -⟩, ⟨e0, e1, e0', e1'⟩⟩ :=
      hb r (hRR₀.trans hr)
    have h := hR₁ r (hRR₁.trans hr)
    rw [norm_one, mul_one] at h
    exact ⟨col0_le (by omega) hr1 a0 a1 a0' a1', col3_le hr1 e0 e1 e0' e1',
      col1_bounds hr1 hrC b0 b1,
      col2_ge hr1 hrC g1, (abs_apply_le_norm _ 0).trans (h.trans (le_abs_self M)),
      (abs_apply_le_norm _ 1).trans (h.trans (le_abs_self M))⟩
  -- the coefficient of the growing exponential vanishes
  have hd2 : d 2 = 0 := by
    set N := |M| + (|d 0| + |d 1| + |d 3|) * K with hN
    refine eq_zero_of_abs_mul_le (tendsto_growth k) (R := R) (M := 2 * N) fun r hr ↦ ?_
    have hrR := hr.le
    have hr1 : 1 ≤ r := hR1.trans hrR
    have hr0 : 0 < r := by linarith
    obtain ⟨⟨-, b01, -, -⟩, ⟨-, b31, -, -⟩, ⟨b11, -⟩, g21, -, hv1⟩ := bnd r hrR
    have hrk : 1 ≤ r ^ (k : ℤ) := one_le_zpow₀ hr1 (by omega)
    have hinv : r⁻¹ ≤ r ^ (k : ℤ) := (inv_le_one_of_one_le₀ hr1).trans hrk
    have b01' : |U 0 r 1| ≤ K * r ^ (k : ℤ) :=
      b01.trans (mul_le_mul_of_nonneg_left hinv hK0)
    have b31' : |U 3 r 1| ≤ K * r ^ (k : ℤ) :=
      b31.trans (mul_le_mul_of_nonneg_left hinv hK0)
    have e : d 2 * U 2 r 1 = v r 1 - d 0 * U 0 r 1 - d 1 * U 1 r 1 - d 3 * U 3 r 1 := by
      rw [hcomp r hr0 1]; ring
    have hab : |d 2| * |U 2 r 1| ≤ N * r ^ (k : ℤ) := by
      rw [← abs_mul, e]
      have s1 := abs_sub (v r 1 - d 0 * U 0 r 1 - d 1 * U 1 r 1) (d 3 * U 3 r 1)
      have s2 := abs_sub (v r 1 - d 0 * U 0 r 1) (d 1 * U 1 r 1)
      have s3 := abs_sub (v r 1) (d 0 * U 0 r 1)
      rw [abs_mul] at s1 s2 s3
      have t0 := mul_le_mul_of_nonneg_left b01' (abs_nonneg (d 0))
      have t1 := mul_le_mul_of_nonneg_left b11 (abs_nonneg (d 1))
      have t3 := mul_le_mul_of_nonneg_left b31' (abs_nonneg (d 3))
      have tM : |M| ≤ |M| * r ^ (k : ℤ) := le_mul_of_one_le_right (abs_nonneg M) hrk
      have : N * r ^ (k : ℤ) = |M| * r ^ (k : ℤ) + |d 0| * (K * r ^ (k : ℤ)) +
          |d 1| * (K * r ^ (k : ℤ)) + |d 3| * (K * r ^ (k : ℤ)) := by rw [hN]; ring
      linarith
    have h1 := mul_le_mul_of_nonneg_left g21 (abs_nonneg (d 2))
    have hzk : 0 < r ^ (k : ℤ) := zpow_pos hr0 _
    rw [← mul_div_assoc, div_le_iff₀ hzk]
    linarith
  -- the coefficient of `r^k` vanishes
  have hd1 : d 1 = 0 := by
    set N := |M| + (|d 0| + |d 3|) * K with hN
    refine eq_zero_of_abs_mul_le (tendsto_zpow_atTop_atTop (n := (k : ℤ)) (by omega)) (R := R)
      (M := 2 * N) fun r hr ↦ ?_
    have hrR := hr.le
    have hr1 : 1 ≤ r := hR1.trans hrR
    have hr0 : 0 < r := by linarith
    obtain ⟨⟨b00, -, -, -⟩, ⟨b30, -, -, -⟩, ⟨-, g10⟩, -, hv0, -⟩ := bnd r hrR
    have hinv : r⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hr1
    have b00' : |U 0 r 0| ≤ K := b00.trans (mul_le_of_le_one_right hK0 hinv)
    have b30' : |U 3 r 0| ≤ K := b30.trans (mul_le_of_le_one_right hK0 hinv)
    have e : d 1 * U 1 r 0 = v r 0 - d 0 * U 0 r 0 - d 3 * U 3 r 0 := by
      rw [hcomp r hr0 0, hd2]; ring
    have hab : |d 1| * |U 1 r 0| ≤ N := by
      rw [← abs_mul, e]
      have s1 := abs_sub (v r 0 - d 0 * U 0 r 0) (d 3 * U 3 r 0)
      have s2 := abs_sub (v r 0) (d 0 * U 0 r 0)
      rw [abs_mul] at s1 s2
      have t0 := mul_le_mul_of_nonneg_left b00' (abs_nonneg (d 0))
      have t3 := mul_le_mul_of_nonneg_left b30' (abs_nonneg (d 3))
      have : N = |M| + |d 0| * K + |d 3| * K := by rw [hN]; ring
      linarith
    have h1 := mul_le_mul_of_nonneg_left g10 (abs_nonneg (d 1))
    linarith
  -- what is left is `O(r⁻¹)` with its derivative
  refine ⟨R, hR0, 2 * ((|d 0| + |d 3|) * K), fun r hr ↦ ?_⟩
  have hr0 : 0 < r := by linarith
  obtain ⟨⟨c00, c01, c00', c01'⟩, ⟨c30, c31, c30', c31'⟩, -⟩ := bnd r hr
  have comp : ∀ (y : ℝ²) (x0 x1 z0 z1 : ℝ), y 0 = d 0 * x0 + d 3 * z0 →
      y 1 = d 0 * x1 + d 3 * z1 → |x0| ≤ K * r⁻¹ → |x1| ≤ K * r⁻¹ → |z0| ≤ K * r⁻¹ →
      |z1| ≤ K * r⁻¹ → ‖y‖ ≤ 2 * ((|d 0| + |d 3|) * K) * r⁻¹ := by
    intro y x0 x1 z0 z1 hy0 hy1 h0 h1 h2 h3
    refine (norm_le_abs_add_abs y).trans ?_
    rw [hy0, hy1]
    have q0 := abs_add_le (d 0 * x0) (d 3 * z0)
    have q1 := abs_add_le (d 0 * x1) (d 3 * z1)
    rw [abs_mul, abs_mul] at q0 q1
    have := mul_le_mul_of_nonneg_left h0 (abs_nonneg (d 0))
    have := mul_le_mul_of_nonneg_left h1 (abs_nonneg (d 0))
    have := mul_le_mul_of_nonneg_left h2 (abs_nonneg (d 3))
    have := mul_le_mul_of_nonneg_left h3 (abs_nonneg (d 3))
    have : 2 * ((|d 0| + |d 3|) * K) * r⁻¹ =
        2 * (|d 0| * (K * r⁻¹)) + 2 * (|d 3| * (K * r⁻¹)) := by ring
    linarith
  constructor
  · refine comp (v r) _ _ _ _ ?_ ?_ c00 c01 c30 c31
    · rw [hcomp r hr0 0, hd1, hd2]; ring
    · rw [hcomp r hr0 1, hd1, hd2]; ring
  · refine comp (v' r) _ _ _ _ ?_ ?_ c00' c01' c30' c31'
    · rw [hcomp' r hr0 0, hd1, hd2]; ring
    · rw [hcomp' r hr0 1, hd1, hd2]; ring

/-! ### Step 3: the energy identity -/

/-- Blueprint H3: for `k ≥ 2`, the flux `w² r v·v'` of a homogeneous type-1 solution of the mode-`k`
system that is `O(r⁻¹)` at `0` tends to `0` at `0` (the boundary term of K6 at the origin). -/
theorem IsVortexProfile.tendsto_highMode_flux_nhdsGT_zero (hw : IsVortexProfile w) (hk : 2 ≤ k)
    (hv : IsModeSolution w k 1 (Ioi 0) 0 v v') (h0 : v =O[𝓝[>] 0] fun r ↦ r⁻¹) :
    Tendsto (fun r ↦ w r ^ 2 * r * inner ℝ (v r) (v' r)) (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨δ, hδ, C, hC⟩ := IsVortexProfile.highMode_bound_origin_of_isBigO hw hk hv h0
  obtain ⟨cw, Cw, _hcw, hwb⟩ := hw.exists_bound_min
  -- `|w² r v·v'| ≤ Cw² C² r²`
  have hlim : Tendsto (fun r : ℝ ↦ Cw ^ 2 * C ^ 2 * r ^ 2) (𝓝[>] 0) (𝓝 0) := by
    have : Continuous fun r : ℝ ↦ Cw ^ 2 * C ^ 2 * r ^ 2 := by fun_prop
    simpa using (this.tendsto' 0 _ (by simp)).mono_left nhdsWithin_le_nhds
  refine squeeze_zero_norm' ?_ hlim
  filter_upwards [Ioc_mem_nhdsGT (lt_min hδ one_pos)] with r hr
  have hr0 := hr.1
  have hrδ : r ≤ δ := hr.2.trans (min_le_left _ _)
  have hr1 : r ≤ 1 := hr.2.trans (min_le_right _ _)
  obtain ⟨h1, h2⟩ := hC r ⟨hr0, hrδ⟩
  have hv1 : ‖v r‖ ≤ |C| := by
    refine h1.trans ?_
    have := zpow_le_zpow_right_of_le_one₀ hr0 hr1 (show (0 : ℤ) ≤ (k : ℤ) - 2 by omega)
    rw [zpow_zero] at this
    simpa using mul_le_abs_mul (C := C) (zpow_pos hr0 _).le this
  have hv2 : ‖v' r‖ ≤ |C| * r⁻¹ := by
    refine h2.trans ?_
    have := zpow_le_zpow_right_of_le_one₀ hr0 hr1 (show (-1 : ℤ) ≤ (k : ℤ) - 3 by omega)
    rw [zpow_neg_one] at this
    exact mul_le_abs_mul (zpow_pos hr0 _).le this
  have hw2 : w r ^ 2 ≤ Cw ^ 2 * r ^ 2 := by
    have h := (hwb r hr0).2
    rw [min_eq_left hr1] at h
    rw [← mul_pow]
    exact pow_le_pow_left₀ (hw.pos hr0).le h 2
  have hin : |inner ℝ (v r) (v' r)| ≤ |C| * (|C| * r⁻¹) :=
    (abs_real_inner_le_norm _ _).trans (mul_le_mul hv1 hv2 (norm_nonneg _) (abs_nonneg _))
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (sq_nonneg _), abs_of_pos hr0]
  calc w r ^ 2 * r * |inner ℝ (v r) (v' r)|
      ≤ Cw ^ 2 * r ^ 2 * r * (|C| * (|C| * r⁻¹)) := by gcongr
    _ = Cw ^ 2 * C ^ 2 * r ^ 2 := by rw [← sq_abs C]; field_simp

/-- The boundary term at `∞`: a solution of (4.9) bounded at `∞` has `w² r v·v' → 0` there. -/
private theorem tendsto_flux_atTop (hw : IsVortexProfile w) (hk : 2 ≤ k)
    (hv : IsModeSolution w k 1 (Ioi 0) 0 v v') (hinf : v =O[atTop] fun _ ↦ (1 : ℝ)) :
    Tendsto (fun r ↦ w r ^ 2 * r * inner ℝ (v r) (v' r)) atTop (𝓝 0) := by
  obtain ⟨R, hR, B, hB⟩ := highMode_bound_atTop_of_isBigO_one hw hk hv hinf
  -- `|w² r v·v'| ≤ B² r⁻¹`
  have hlim : Tendsto (fun r : ℝ ↦ B ^ 2 * r⁻¹) atTop (𝓝 0) := by
    simpa using tendsto_inv_atTop_zero.const_mul (B ^ 2)
  refine squeeze_zero_norm' ?_ hlim
  filter_upwards [eventually_ge_atTop R] with r hr
  have hr0 : 0 < r := hR.trans_le hr
  obtain ⟨h1, h2⟩ := hB r hr
  have hi : 0 ≤ r⁻¹ := (inv_pos.2 hr0).le
  have hv1 : ‖v r‖ ≤ |B| * r⁻¹ := h1.trans (mul_le_abs_mul hi le_rfl)
  have hv2 : ‖v' r‖ ≤ |B| * r⁻¹ := h2.trans (mul_le_abs_mul hi le_rfl)
  have hw2 : w r ^ 2 ≤ 1 := by
    have := hw.pos hr0
    have := hw.lt_one hr0
    nlinarith
  have hin : |inner ℝ (v r) (v' r)| ≤ |B| * r⁻¹ * (|B| * r⁻¹) :=
    (abs_real_inner_le_norm _ _).trans (mul_le_mul hv1 hv2 (norm_nonneg _) (by positivity))
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (sq_nonneg _), abs_of_pos hr0]
  calc w r ^ 2 * r * |inner ℝ (v r) (v' r)|
      ≤ 1 * r * (|B| * r⁻¹ * (|B| * r⁻¹)) := by gcongr
    _ = B ^ 2 * r⁻¹ := by rw [← sq_abs B]; field_simp

/-- **Paper Lemma 4.3** (blueprint H3): for `k ≥ 2`, a solution of the homogeneous mode-`k` system
of type 1 that is `O(r⁻¹)` at `0` and bounded at `∞` is zero, with its derivative. -/
theorem IsVortexProfile.higher_mode_kernel_trivial (hw : IsVortexProfile w) (hk : 2 ≤ k)
    (hv : IsModeSolution w k 1 (Ioi 0) 0 v v') (h0 : v =O[𝓝[>] 0] fun r ↦ r⁻¹)
    (hinf : v =O[atTop] fun _ ↦ (1 : ℝ)) :
    EqOn v 0 (Ioi 0) ∧ EqOn v' 0 (Ioi 0) := by
  have hz : EqOn v 0 (Ioi 0) :=
    hw.eqOn_zero_of_isModeSolution_decay hk (by norm_num : (1 : ℝ) ^ 2 = 1) hv
      (IsVortexProfile.tendsto_highMode_flux_nhdsGT_zero hw hk hv h0)
      (tendsto_flux_atTop hw hk hv hinf)
  refine ⟨hz, fun r hr ↦ ?_⟩
  have hev : v =ᶠ[𝓝 r] fun _ ↦ (0 : ℝ²) := by
    filter_upwards [Ioi_mem_nhds hr] with x hx using hz hx
  exact (hv r hr).1.unique ((hasDerivAt_const r (0 : ℝ²)).congr_of_eventuallyEq hev)

/-- **Paper Lemma 4.3 for both types** (blueprint H3, with K2): for `k ≥ 2` and `σ² = 1`, a
solution of the homogeneous mode-`k` system with sign `σ` that is `O(r⁻¹)` at `0` and bounded at
`∞` is zero, with its derivative. -/
theorem IsVortexProfile.higher_mode_kernel_trivial_of_sq_eq_one (hw : IsVortexProfile w)
    (hk : 2 ≤ k) {σ : ℝ} (hσ : σ ^ 2 = 1) (hv : IsModeSolution w k σ (Ioi 0) 0 v v')
    (h0 : v =O[𝓝[>] 0] fun r ↦ r⁻¹) (hinf : v =O[atTop] fun _ ↦ (1 : ℝ)) :
    EqOn v 0 (Ioi 0) ∧ EqOn v' 0 (Ioi 0) := by
  have hσ' : σ = 1 ∨ σ = -1 := by
    have : (σ - 1) * (σ + 1) = 0 := by ring_nf; linarith
    rcases mul_eq_zero.1 this with h | h
    · left; linarith
    · right; linarith
  rcases hσ' with rfl | rfl
  · exact IsVortexProfile.higher_mode_kernel_trivial hw hk hv h0 hinf
  have h := isModeSolution_neg_iff.1 hv
  have hf : (fun r ↦ signFlip ((0 : ℝ → ℝ²) r)) = 0 := by funext r; simp
  rw [hf] at h
  obtain ⟨h1, h2⟩ := IsVortexProfile.higher_mode_kernel_trivial hw hk h
    ((isBigO_of_le _ fun r ↦ by rw [norm_signFlip]).trans h0)
    ((isBigO_of_le _ fun r ↦ by rw [norm_signFlip]).trans hinf)
  refine ⟨fun r hr ↦ ?_, fun r hr ↦ ?_⟩
  · have := h1 hr
    simp only [Pi.zero_apply] at this ⊢
    rw [← norm_eq_zero, ← norm_signFlip, this, norm_zero]
  · have := h2 hr
    simp only [Pi.zero_apply] at this ⊢
    rw [← norm_eq_zero, ← norm_signFlip, this, norm_zero]

end GLSolvability
