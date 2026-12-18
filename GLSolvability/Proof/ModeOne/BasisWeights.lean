/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GLSolvability.Proof.ModeOne.Nondegeneracy
public import GLSolvability.Preliminaries.Analysis.InnerProductSpace.PiL2

/-!
# Asymptotic weights for the matched mode-one basis

Node T5 of `BLUEPRINT.md` (Proposition 3.4 of the paper).

The bounds use the following comparisons and compactness arguments.

* bounds near an end upgraded by compactness to `(0, 1/2]` or `[1/2, ∞)`, for every large
  constant (`eventually_bound_origin`, `eventually_bound_atTop`), so that the twenty-four
  envelopes can be combined with one `filter_upwards`;
* coefficient extraction: `eq_zero_of_isBigO` (a nonzero multiple of `h` is not `o(h)`) and
  `nonneg_of_isLittleO` (the sign of the leading coefficient of a positive function);
* the comparisons between the envelope weights at `0⁺` and at `∞`.

## Main results

* `eventually_bound_origin`
* `eventually_bound_atTop`
* `eq_zero_of_isBigO`
* `nonneg_of_isLittleO`
* `eventually_pos_of_isLittleO`
-/

@[expose] public section

open Set Filter Topology Asymptotics Real

namespace GLSolvability.ModeOneBasis

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

variable {w : ℝ → ℝ}

/-! ### Vectors in `ℝ²` -/

/-- A component of a vector-valued function inherits its norm bound. -/
theorem isBigO_apply {l : Filter ℝ} {v : ℝ → ℝ²} {g : ℝ → ℝ} (h : v =O[l] g) (j : Fin 2) :
    (fun r ↦ v r j) =O[l] g :=
  (isBigO_of_le l fun r ↦ by
    rw [Real.norm_eq_abs]; exact EuclideanSpace.abs_apply_le_norm (v r) j).trans h

/-- Big-O bounds on both components give a bound for the vector-valued function. -/
theorem isBigO_of_apply {l : Filter ℝ} {v : ℝ → ℝ²} {g : ℝ → ℝ}
    (h0 : (fun r ↦ v r 0) =O[l] g) (h1 : (fun r ↦ v r 1) =O[l] g) : v =O[l] g := by
  refine (isBigO_of_le l fun r ↦ ?_).trans (h0.norm_left.add h1.norm_left)
  rw [Real.norm_eq_abs (‖v r 0‖ + ‖v r 1‖), abs_of_nonneg (by positivity), Real.norm_eq_abs,
    Real.norm_eq_abs]
  exact EuclideanSpace.norm_le_abs_add_abs (v r)

/-- Evaluation at a component preserves continuity on a set. -/
theorem continuousOn_apply {v : ℝ → ℝ²} {s : Set ℝ} (hv : ContinuousOn v s) (j : Fin 2) :
    ContinuousOn (fun r ↦ v r j) s :=
  (EuclideanSpace.proj j : ℝ² →L[ℝ] ℝ).continuous.comp_continuousOn hv

/-- A mode solution and its first derivative are continuous. -/
theorem continuousOn_of_isModeSolution {k : ℕ} {σ : ℝ} {I : Set ℝ} {f u u' : ℝ → ℝ²}
    (hu : IsModeSolution w k σ I f u u') : ContinuousOn u I ∧ ContinuousOn u' I :=
  ⟨fun r hr ↦ (hu r hr).1.continuousAt.continuousWithinAt,
    fun r hr ↦ (hu r hr).2.continuousAt.continuousWithinAt⟩

/-- Evaluate a component of a linear combination of four columns. -/
theorem sum_four_apply (c : Fin 4 → ℝ) (U : Fin 4 → ℝ → ℝ²) (r : ℝ) (k : Fin 2) :
    (∑ j, c j • U j) r k = c 0 * U 0 r k + c 1 * U 1 r k + c 2 * U 2 r k + c 3 * U 3 r k := by
  simp [Fin.sum_univ_four]

/-- The components of the derivatives of the mode-one Euler columns. -/
theorem eulerBasisDeriv_one_apply (r : ℝ) :
    eulerBasisDeriv 1 0 r 0 = -(r ^ 2)⁻¹ ∧ eulerBasisDeriv 1 0 r 1 = (r ^ 2)⁻¹ ∧
      eulerBasisDeriv 1 1 r 0 = (1 - log r) / r ^ 2 ∧
      eulerBasisDeriv 1 1 r 1 = -((1 - log r) / r ^ 2) ∧
      eulerBasisDeriv 1 2 r 0 = 1 ∧ eulerBasisDeriv 1 2 r 1 = 1 ∧
      eulerBasisDeriv 1 3 r 0 = -(3 * (r ^ 4)⁻¹) ∧ eulerBasisDeriv 1 3 r 1 = -(3 * (r ^ 4)⁻¹) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp [eulerBasisDeriv] <;> ring

/-- `‖x‖ ≤ 2 |a|` when the components of `x` are `±a`. -/
theorem norm_le_of_apply {x : ℝ²} {a : ℝ} (h0 : |x 0| = |a|) (h1 : |x 1| = |a|) :
    ‖x‖ ≤ 2 * |a| := by
  have := EuclideanSpace.norm_le_abs_add_abs x
  linarith

/-! ### Compactness: from a bound near an end to a bound on `(0, 1/2]` or `[1/2, ∞)` -/

/-- A continuous `O(g)` function at `0⁺`, with `g` continuous and positive, is bounded by `C g` on
`(0, 1/2]` for all large `C`. -/
theorem eventually_bound_origin {E : Type*} [SeminormedAddCommGroup E] {v : ℝ → E} {g : ℝ → ℝ}
    (hv : ContinuousOn v (Ioi 0)) (hg : ContinuousOn g (Ioi 0))
    (hgpos : ∀ r ∈ Ioc (0 : ℝ) (1 / 2), 0 < g r) (h : v =O[𝓝[>] 0] g) :
    ∀ᶠ C in atTop, ∀ r ∈ Ioc (0 : ℝ) (1 / 2), ‖v r‖ ≤ C * g r := by
  obtain ⟨c, hc⟩ := h.bound
  obtain ⟨ε, hε, hεs⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 hc
  have hε0 : 0 < ε := hε
  set a := min (ε / 2) (1 / 2) with ha
  have ha0 : 0 < a := lt_min (by linarith) (by norm_num)
  have hsub : Icc a (1 / 2) ⊆ Ioi 0 := fun r hr ↦ ha0.trans_le hr.1
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := a) (b := 1 / 2)).exists_bound_of_continuousOn
    (f := fun r ↦ ‖v r‖ / g r)
    ((hv.mono hsub).norm.div (hg.mono hsub) fun r hr ↦ (hgpos r ⟨ha0.trans_le hr.1, hr.2⟩).ne')
  filter_upwards [eventually_ge_atTop (max c M)] with C hC r hr
  have hg0 := hgpos r hr
  rcases lt_or_ge r ε with hrε | hrε
  · have h1 : ‖v r‖ ≤ c * ‖g r‖ := hεs ⟨hr.1, hrε⟩
    rw [Real.norm_eq_abs, abs_of_pos hg0] at h1
    exact h1.trans (mul_le_mul_of_nonneg_right ((le_max_left _ _).trans hC) hg0.le)
  · have hra : r ∈ Icc a (1 / 2) := ⟨(min_le_left _ _).trans (by linarith), hr.2⟩
    have h1 := hM r hra
    rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (norm_nonneg _) hg0.le),
      div_le_iff₀ hg0] at h1
    exact h1.trans (mul_le_mul_of_nonneg_right ((le_max_right _ _).trans hC) hg0.le)

/-- A continuous real function that is `O(g)` at `∞`, with `g` continuous and positive, is bounded
by `C g` on `[1/2, ∞)` for all large `C`. -/
theorem eventually_bound_atTop {f g : ℝ → ℝ} (hf : ContinuousOn f (Ioi 0))
    (hg : ContinuousOn g (Ioi 0)) (hgpos : ∀ r, 1 / 2 ≤ r → 0 < g r) (h : f =O[atTop] g) :
    ∀ᶠ C in atTop, ∀ r, 1 / 2 ≤ r → |f r| ≤ C * g r := by
  obtain ⟨c, hc⟩ := h.bound
  obtain ⟨R, hR⟩ := eventually_atTop.1 hc
  set b := max R (1 / 2)
  have hsub : Icc (1 / 2) b ⊆ Ioi 0 := fun r hr ↦ lt_of_lt_of_le (by norm_num) hr.1
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := 1 / 2) (b := b)).exists_bound_of_continuousOn
    (f := fun r ↦ |f r| / g r)
    ((hf.mono hsub).abs.div (hg.mono hsub) fun r hr ↦ (hgpos r hr.1).ne')
  filter_upwards [eventually_ge_atTop (max c M)] with C hC r hr
  have hg0 := hgpos r hr
  rcases le_or_gt R r with hRr | hRr
  · have h1 := hR r hRr
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hg0] at h1
    exact h1.trans (mul_le_mul_of_nonneg_right ((le_max_left _ _).trans hC) hg0.le)
  · have hrb : r ∈ Icc (1 / 2) b := ⟨hr, hRr.le.trans (le_max_left _ _)⟩
    have h1 := hM r hrb
    rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (abs_nonneg _) hg0.le),
      div_le_iff₀ hg0] at h1
    exact h1.trans (mul_le_mul_of_nonneg_right ((le_max_right _ _).trans hC) hg0.le)

/-! ### Coefficient extraction -/

/-- A coefficient `a` with `a h = O(g)`, `g = o(h)` and `h ≠ 0` eventually vanishes. -/
theorem eq_zero_of_isBigO {l : Filter ℝ} [l.NeBot] {h g : ℝ → ℝ} {a : ℝ}
    (hh : ∀ᶠ r in l, h r ≠ 0) (H : (fun r ↦ a * h r) =O[l] g) (hg : g =o[l] h) : a = 0 := by
  by_contra ha
  refine isLittleO_irrefl hh.frequently ?_
  refine ((H.trans_isLittleO hg).const_mul_left a⁻¹).congr_left fun r ↦ ?_
  rw [← mul_assoc, inv_mul_cancel₀ ha, one_mul]

/-- If `f = a g + o(g)` with `g > 0` and `f > 0` eventually, then `0 ≤ a`. -/
theorem nonneg_of_isLittleO {l : Filter ℝ} [l.NeBot] {f g ρ : ℝ → ℝ} {a : ℝ}
    (hρ : ρ =o[l] g) (hg : ∀ᶠ r in l, 0 < g r) (hf : ∀ᶠ r in l, f r = a * g r + ρ r)
    (hpos : ∀ᶠ r in l, 0 < f r) : 0 ≤ a := by
  by_contra! ha
  obtain ⟨r, h1, h2, h3, h4⟩ :=
    ((hρ.bound (by linarith : (0 : ℝ) < -a / 2)).and (hg.and (hf.and hpos))).exists
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos h2] at h1
  have h5 := le_abs_self (ρ r)
  have h6 : a * g r < 0 := mul_neg_of_neg_of_pos ha h2
  linarith

/-- If `f = g + o(g)` with `g > 0` eventually, then `f > 0` eventually. -/
theorem eventually_pos_of_isLittleO {l : Filter ℝ} {f g ρ : ℝ → ℝ}
    (hρ : ρ =o[l] g) (hg : ∀ᶠ r in l, 0 < g r) (hf : ∀ᶠ r in l, f r = g r + ρ r) :
    ∀ᶠ r in l, 0 < f r := by
  filter_upwards [hρ.bound (by norm_num : (0 : ℝ) < 1 / 2), hg, hf] with r h1 h2 h3
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos h2] at h1
  have := neg_abs_le (ρ r)
  linarith

/-! ### Weights at `∞` -/

private theorem isBigO_atTop_of_le {E : Type*} [Norm E] {f : ℝ → E} {g : ℝ → ℝ} (c : ℝ)
    (h : ∀ r, 1 ≤ r → ‖f r‖ ≤ c * g r) (hg : ∀ r, 1 ≤ r → 0 ≤ g r) : f =O[atTop] g :=
  IsBigO.of_bound c (eventually_atTop.2 ⟨1, fun r hr ↦ by
    rw [Real.norm_eq_abs (g r), abs_of_nonneg (hg r hr)]; exact h r hr⟩)

/-- A remainder bound on `[R, ∞)` as an `O`. -/
theorem isBigO_sub_of_le {f L M : ℝ → ℝ} {C R : ℝ} (h : ∀ r, R ≤ r → |f r - L r| ≤ C * M r) :
    (fun r ↦ f r - L r) =O[atTop] M :=
  IsBigO.of_bound |C| (eventually_atTop.2 ⟨R, fun r hr ↦ by
    rw [Real.norm_eq_abs, Real.norm_eq_abs]
    exact (h r hr).trans ((le_abs_self _).trans (abs_mul C (M r)).le)⟩)

/-- `f = L + O(M)` with `L, M = O(g)` is `O(g)`. -/
theorem isBigO_of_sub {l : Filter ℝ} {f L M g : ℝ → ℝ} (h : (fun r ↦ f r - L r) =O[l] M)
    (hL : L =O[l] g) (hM : M =O[l] g) : f =O[l] g :=
  ((h.trans hM).add hL).congr_left fun r ↦ by ring

private theorem one_le_of_one_le {r : ℝ} (hr : 1 ≤ r) : 0 < r ∧ r⁻¹ ≤ 1 ∧ (r ^ 2)⁻¹ ≤ r⁻¹ := by
  have h0 : 0 < r := by linarith
  refine ⟨h0, inv_le_one_of_one_le₀ hr, inv_anti₀ h0 ?_⟩
  nlinarith

/-- At infinity, r⁻¹ is O(r). -/
theorem w_inv_id : (fun r : ℝ ↦ r⁻¹) =O[atTop] fun r ↦ r :=
  isBigO_atTop_of_le 1 (fun r hr ↦ by
    obtain ⟨h0, h1, -⟩ := one_le_of_one_le hr
    rw [Real.norm_eq_abs, abs_of_pos (inv_pos.2 h0)]; linarith) fun r hr ↦ by linarith

/-- At infinity, 1 is O(r). -/
theorem w_one_id : (fun _ : ℝ ↦ (1 : ℝ)) =O[atTop] fun r ↦ r :=
  isBigO_atTop_of_le 1 (fun r hr ↦ by simpa using hr) fun r hr ↦ by linarith

/-- At infinity, r⁻¹ is bounded. -/
theorem w_inv_one : (fun r : ℝ ↦ r⁻¹) =O[atTop] fun _ ↦ (1 : ℝ) :=
  isBigO_atTop_of_le 1 (fun r hr ↦ by
    obtain ⟨h0, h1, -⟩ := one_le_of_one_le hr
    rw [Real.norm_eq_abs, abs_of_pos (inv_pos.2 h0)]; linarith) fun _ _ ↦ zero_le_one

/-- At infinity, r⁻ⁿ is O(r⁻ᵐ) when m ≤ n. -/
theorem w_inv_pow {m n : ℕ} (hmn : m ≤ n) :
    (fun r : ℝ ↦ (r ^ n)⁻¹) =O[atTop] fun r ↦ (r ^ m)⁻¹ :=
  isBigO_atTop_of_le 1 (fun r hr ↦ by
    have h0 : 0 < r := by linarith
    rw [Real.norm_eq_abs, abs_of_pos (by positivity), one_mul]
    exact inv_anti₀ (by positivity) (pow_le_pow_right₀ hr hmn)) fun r hr ↦ by
      have h0 : 0 < r := by linarith
      positivity

/-- At infinity, r⁻ⁿ is O(r⁻¹) for n ≥ 1. -/
theorem w_inv_pow_inv {n : ℕ} (hn : 1 ≤ n) : (fun r : ℝ ↦ (r ^ n)⁻¹) =O[atTop] fun r ↦ r⁻¹ :=
  (w_inv_pow hn).congr_right fun r ↦ by rw [pow_one]

/-- Inverse natural powers are bounded at infinity. -/
theorem w_inv_pow_one (n : ℕ) : (fun r : ℝ ↦ (r ^ n)⁻¹) =O[atTop] fun _ ↦ (1 : ℝ) :=
  (w_inv_pow (Nat.zero_le n)).congr_right fun r ↦ by rw [pow_zero, inv_one]

/-- At infinity, (log r)/rⁿ is O(r⁻ᵐ) when m + 1 ≤ n. -/
theorem w_log_div {n m : ℕ} (hmn : m + 1 ≤ n) :
    (fun r : ℝ ↦ log r / r ^ n) =O[atTop] fun r ↦ (r ^ m)⁻¹ :=
  isBigO_atTop_of_le 1 (fun r hr ↦ by
    have h0 : 0 < r := by linarith
    have hl := Real.log_nonneg hr
    have hlr := ModeOneInfinity.log_le_self' h0
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), one_mul, div_le_iff₀ (by positivity)]
    calc log r ≤ r := hlr
      _ = (r ^ m)⁻¹ * r ^ (m + 1) := by field_simp; ring
      _ ≤ (r ^ m)⁻¹ * r ^ n := by gcongr) fun r hr ↦ by
      have h0 : 0 < r := by linarith
      positivity

/-- `r^{b} E = o(r^{a} E)` at `∞` for `b + 1 = a`. -/
theorem w_rpow_isLittleO (E : ℝ → ℝ) {a b : ℝ} (hab : b + 1 = a) :
    (fun r : ℝ ↦ r ^ b * E r) =o[atTop] fun r ↦ r ^ a * E r := by
  have h1 : (fun r : ℝ ↦ r⁻¹) =o[atTop] fun _ ↦ (1 : ℝ) :=
    (isLittleO_one_iff ℝ).2 tendsto_inv_atTop_zero
  refine (h1.mul_isBigO (isBigO_refl (fun r ↦ r ^ a * E r) atTop)).congr' ?_ ?_
  · filter_upwards [eventually_gt_atTop 0] with r hr
    rw [← ModeOneInfinity.rpow_neg_one' r, ← mul_assoc,
      ModeOneInfinity.rpow_mul_rpow_of_add hr (show (-1 : ℝ) + a = b by linarith)]
  · exact Eventually.of_forall fun r ↦ one_mul _

/-- At infinity, r⁻² is o(r⁻¹). -/
theorem w_inv_sq_isLittleO : (fun r : ℝ ↦ (r ^ 2)⁻¹) =o[atTop] fun r ↦ r⁻¹ := by
  have h1 : (fun r : ℝ ↦ r⁻¹) =o[atTop] fun _ ↦ (1 : ℝ) :=
    (isLittleO_one_iff ℝ).2 tendsto_inv_atTop_zero
  refine (h1.mul_isBigO (isBigO_refl (fun r : ℝ ↦ r⁻¹) atTop)).congr (fun r ↦ ?_) fun r ↦ ?_
  · rw [pow_two, mul_inv]
  · exact one_mul _

/-- The decaying envelope `r^{p} e^{−√2 r}` is at most `r^{p}`, hence `≤ 1` for `p ≤ 0`. -/
private theorem w_rpow_exp_neg_le {p r : ℝ} (hr : 1 ≤ r) (hp : p ≤ 0) :
    0 ≤ r ^ p * exp (-(√2 * r)) ∧ r ^ p * exp (-(√2 * r)) ≤ 1 := by
  have h0 : 0 < r := by linarith
  refine ⟨by positivity, (mul_le_of_le_one_left (by positivity)
    (Real.rpow_le_one_of_one_le_of_nonpos hr hp)).trans (exp_le_one_iff.2 ?_)⟩
  have := Real.sqrt_nonneg 2
  nlinarith

/-- The decaying first-component exponential envelope is bounded at infinity. -/
theorem w_Gm5_one :
    (fun r : ℝ ↦ r ^ (-(5 / 2 : ℝ)) * exp (-(√2 * r))) =O[atTop] fun _ ↦ (1 : ℝ) :=
  isBigO_atTop_of_le 1 (fun r hr ↦ by
    obtain ⟨h1, h2⟩ := w_rpow_exp_neg_le hr (by norm_num : -(5 / 2 : ℝ) ≤ 0)
    rw [Real.norm_eq_abs, abs_of_nonneg h1]; linarith) fun _ _ ↦ zero_le_one

/-- The decaying first-component envelope is O of the second-component envelope. -/
theorem w_Gm5_Gm1 :
    (fun r : ℝ ↦ r ^ (-(5 / 2 : ℝ)) * exp (-(√2 * r))) =O[atTop]
      fun r ↦ r ^ (-(1 / 2 : ℝ)) * exp (-(√2 * r)) :=
  isBigO_atTop_of_le 1 (fun r hr ↦ by
    have h0 : 0 < r := by linarith
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), one_mul]
    exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le hr (by norm_num))
      (exp_pos _).le) fun r hr ↦ by
      have h0 : 0 < r := by linarith
      positivity

/-- The decaying second-component exponential envelope is O(r⁻²) at infinity. -/
theorem w_Gm1_inv_sq :
    (fun r : ℝ ↦ r ^ (-(1 / 2 : ℝ)) * exp (-(√2 * r))) =O[atTop] fun r ↦ (r ^ 2)⁻¹ := by
  have h := (isLittleO_rpow_exp_pos_mul_atTop (3 / 2) (by positivity : (0 : ℝ) < √2)).isBigO.mul
    (isBigO_refl (fun r : ℝ ↦ r ^ (-2 : ℝ) * exp (-(√2 * r))) atTop)
  refine h.congr' ?_ ?_
  · filter_upwards [eventually_gt_atTop 0] with r hr
    rw [← mul_assoc, ModeOneInfinity.rpow_mul_rpow_of_add hr
      (show (3 / 2 : ℝ) + -2 = -(1 / 2) by norm_num)]
  · filter_upwards [eventually_gt_atTop 0] with r hr
    rw [ModeOneInfinity.rpow_neg_two hr, mul_left_comm, ← Real.exp_add]
    simp

/-- The growing first-component exponential envelope dominates r at infinity. -/
theorem w_id_Gp5 : (fun r : ℝ ↦ r) =O[atTop] fun r ↦ r ^ (-(5 / 2 : ℝ)) * exp (√2 * r) := by
  have h := (isLittleO_rpow_exp_pos_mul_atTop (7 / 2) (by positivity : (0 : ℝ) < √2)).isBigO.mul
    (isBigO_refl (fun r : ℝ ↦ r ^ (-(5 / 2) : ℝ)) atTop)
  refine h.congr' ?_ ?_
  · filter_upwards [eventually_gt_atTop 0] with r hr
    rw [ModeOneInfinity.rpow_mul_rpow_of_add hr (show (7 / 2 : ℝ) + -(5 / 2) = 1 by norm_num),
      Real.rpow_one]
  · exact Eventually.of_forall fun r ↦ mul_comm _ _

/-- The growing second-component exponential envelope dominates r⁻¹ at infinity. -/
theorem w_inv_Gp1 : (fun r : ℝ ↦ r⁻¹) =O[atTop] fun r ↦ r ^ (-(1 / 2 : ℝ)) * exp (√2 * r) :=
  isBigO_atTop_of_le 1 (fun r hr ↦ by
    have h0 : 0 < r := by linarith
    rw [Real.norm_eq_abs, abs_of_pos (inv_pos.2 h0), one_mul, ← ModeOneInfinity.rpow_neg_one' r]
    calc r ^ (-1 : ℝ) ≤ r ^ (-(1 / 2 : ℝ)) := Real.rpow_le_rpow_of_exponent_le hr (by norm_num)
      _ ≤ r ^ (-(1 / 2 : ℝ)) * exp (√2 * r) :=
        le_mul_of_one_le_right (by positivity) (one_le_exp (by positivity))) fun r hr ↦ by
      have h0 : 0 < r := by linarith
      positivity

/-- With the same power weight, the decaying exponential is O of the growing one. -/
theorem w_exp_neg_le_exp {p : ℝ} :
    (fun r : ℝ ↦ r ^ p * exp (-(√2 * r))) =O[atTop] fun r ↦ r ^ p * exp (√2 * r) :=
  isBigO_atTop_of_le 1 (fun r hr ↦ by
    have h0 : 0 < r := by linarith
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), one_mul]
    refine mul_le_mul_of_nonneg_left (exp_le_exp.2 ?_) (by positivity)
    have := Real.sqrt_nonneg 2
    nlinarith) fun r hr ↦ by
      have h0 : 0 < r := by linarith
      positivity

/-! ### Weights at `0⁺` -/

/-- Facts on `(0, 1/2]` (copied from T2, where it is private). -/
theorem log_facts {r : ℝ} (hr : r ∈ Ioc (0 : ℝ) (1 / 2)) :
    0 < r ∧ r ≤ 1 / 2 ∧ |log r| = -log r ∧ 1 / 2 ≤ -log r ∧ r * -log r ≤ 1 := by
  have hr0 := hr.1
  have hr2 : r ≤ 1 / 2 := hr.2
  have hneg : log r < 0 := Real.log_neg hr0 (by linarith)
  refine ⟨hr0, hr2, abs_of_neg hneg, ?_, ?_⟩
  · have h1 : log r ≤ log (1 / 2) := Real.log_le_log hr0 hr2
    rw [one_div, Real.log_inv] at h1
    have := Real.log_two_gt_d9
    norm_num at this
    linarith
  · have h1 := Real.log_le_sub_one_of_pos (inv_pos.mpr hr0)
    rw [Real.log_inv] at h1
    have : r * (r⁻¹ - 1) = 1 - r := by field_simp
    nlinarith

/-- A bound on (0, 1/2] gives an asymptotic bound at the origin. -/
theorem isBigO_origin_of_le {E : Type*} [Norm E] {f : ℝ → E} {g : ℝ → ℝ} (c : ℝ)
    (h : ∀ r ∈ Ioc (0 : ℝ) (1 / 2), ‖f r‖ ≤ c * g r)
    (hg : ∀ r ∈ Ioc (0 : ℝ) (1 / 2), 0 ≤ g r) : f =O[𝓝[>] 0] g :=
  IsBigO.of_bound c (eventually_of_mem (Ioc_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2))
    fun r hr ↦ by rw [Real.norm_eq_abs (g r), abs_of_nonneg (hg r hr)]; exact h r hr)

/-- At the origin, r is O(r⁻¹). -/
theorem v_id_inv : (fun r : ℝ ↦ r) =O[𝓝[>] 0] fun r ↦ r⁻¹ :=
  isBigO_origin_of_le 1 (fun r hr ↦ by
    obtain ⟨h0, h1, -⟩ := log_facts hr
    rw [Real.norm_eq_abs, abs_of_pos h0, one_mul]
    have : 2 ≤ r⁻¹ := (le_inv_comm₀ two_pos h0).2 (by norm_num; linarith)
    linarith) fun r hr ↦ (inv_pos.2 hr.1).le

/-- At the origin, r⁻¹ is O(|log r|/r). -/
theorem v_inv_log : (fun r : ℝ ↦ r⁻¹) =O[𝓝[>] 0] fun r ↦ |log r| / r :=
  isBigO_origin_of_le 2 (fun r hr ↦ by
    obtain ⟨h0, -, h2, h3, -⟩ := log_facts hr
    rw [Real.norm_eq_abs, abs_of_pos (inv_pos.2 h0), h2, ← mul_div_assoc, inv_eq_one_div]
    exact div_le_div_of_nonneg_right (by linarith) h0.le) fun r hr ↦ by
      have := hr.1
      positivity

/-- At the origin, |log r|/r is O(r⁻³). -/
theorem v_log_inv3 : (fun r : ℝ ↦ |log r| / r) =O[𝓝[>] 0] fun r ↦ (r ^ 3)⁻¹ :=
  isBigO_origin_of_le 1 (fun r hr ↦ by
    obtain ⟨h0, h1, h2, h3, h4⟩ := log_facts hr
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), h2, one_mul, div_le_iff₀ h0]
    rw [show (r ^ 3)⁻¹ * r = (r ^ 2)⁻¹ by field_simp, le_inv_comm₀ (by linarith) (by positivity)]
    rw [← one_div, le_div_iff₀ (by linarith)]
    nlinarith) fun r hr ↦ by
      have := hr.1
      positivity

/-- At the origin, 1 is O(r⁻²). -/
theorem v_one_inv2 : (fun _ : ℝ ↦ (1 : ℝ)) =O[𝓝[>] 0] fun r ↦ (r ^ 2)⁻¹ :=
  isBigO_origin_of_le 1 (fun r hr ↦ by
    obtain ⟨h0, h1, -⟩ := log_facts hr
    rw [norm_one, one_mul, one_le_inv₀ (by positivity)]
    nlinarith) fun r hr ↦ by
      have := hr.1
      positivity

/-- At the origin, r⁻² is O(|log r|/r²). -/
theorem v_inv2_log : (fun r : ℝ ↦ (r ^ 2)⁻¹) =O[𝓝[>] 0] fun r ↦ |log r| / r ^ 2 :=
  isBigO_origin_of_le 2 (fun r hr ↦ by
    obtain ⟨h0, -, h2, h3, -⟩ := log_facts hr
    rw [Real.norm_eq_abs, abs_of_pos (by positivity), h2, ← mul_div_assoc, inv_eq_one_div]
    exact div_le_div_of_nonneg_right (by linarith) (by positivity)) fun r hr ↦ by
      have := hr.1
      positivity

/-- At the origin, |log r|/r² is O(r⁻⁴). -/
theorem v_log_inv4 : (fun r : ℝ ↦ |log r| / r ^ 2) =O[𝓝[>] 0] fun r ↦ (r ^ 4)⁻¹ :=
  isBigO_origin_of_le 1 (fun r hr ↦ by
    obtain ⟨h0, h1, h2, h3, h4⟩ := log_facts hr
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), h2, one_mul, div_le_iff₀ (by positivity)]
    rw [show (r ^ 4)⁻¹ * r ^ 2 = (r ^ 2)⁻¹ by field_simp, le_inv_comm₀ (by linarith)
      (by positivity), ← one_div, le_div_iff₀ (by linarith)]
    nlinarith) fun r hr ↦ by
      have := hr.1
      positivity

/-- At the origin, r |log r| is O(r⁻¹). -/
theorem v_rlog_inv : (fun r : ℝ ↦ r * |log r|) =O[𝓝[>] 0] fun r ↦ r⁻¹ :=
  isBigO_origin_of_le 1 (fun r hr ↦ by
    obtain ⟨h0, h1, h2, h3, h4⟩ := log_facts hr
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), h2, one_mul]
    have : 1 ≤ r⁻¹ := by rw [one_le_inv₀ h0]; linarith
    linarith) fun r hr ↦ (inv_pos.2 hr.1).le

/-- At the origin, r³ is O(r). -/
theorem v_cube_id : (fun r : ℝ ↦ r ^ 3) =O[𝓝[>] 0] fun r ↦ r :=
  isBigO_origin_of_le 1 (fun r hr ↦ by
    obtain ⟨h0, h1, -⟩ := log_facts hr
    rw [Real.norm_eq_abs, abs_of_pos (by positivity), one_mul]
    exact pow_le_of_le_one h0.le (by linarith) (by norm_num)) fun r hr ↦ hr.1.le

/-- At the origin, r² is bounded. -/
theorem v_sq_one : (fun r : ℝ ↦ r ^ 2) =O[𝓝[>] 0] fun _ ↦ (1 : ℝ) :=
  isBigO_origin_of_le 1 (fun r hr ↦ by
    obtain ⟨h0, h1, -⟩ := log_facts hr
    rw [Real.norm_eq_abs, abs_of_pos (by positivity), one_mul]
    nlinarith) fun _ _ ↦ zero_le_one

/-- At the origin, |log r| is O(|log r|/r²). -/
theorem v_log_log : (fun r : ℝ ↦ |log r|) =O[𝓝[>] 0] fun r ↦ |log r| / r ^ 2 :=
  isBigO_origin_of_le 1 (fun r hr ↦ by
    obtain ⟨h0, h1, -⟩ := log_facts hr
    rw [Real.norm_eq_abs, abs_abs, one_mul, le_div_iff₀ (by positivity)]
    have : r ^ 2 ≤ 1 := by nlinarith
    exact mul_le_of_le_one_right (abs_nonneg _) this) fun r hr ↦ by
      have := hr.1
      positivity

/-- At the origin, r⁻¹ is O(r⁻³). -/
theorem v_inv_div : (fun r : ℝ ↦ r⁻¹) =O[𝓝[>] 0] fun r ↦ (r ^ 3)⁻¹ :=
  v_inv_log.trans v_log_inv3

/-- At the origin, r⁻² is O(r⁻⁴). -/
theorem v_inv2_inv4 : (fun r : ℝ ↦ (r ^ 2)⁻¹) =O[𝓝[>] 0] fun r ↦ (r ^ 4)⁻¹ :=
  v_inv2_log.trans v_log_inv4

/-- `r⁻¹ = o(r⁻¹ log r)` at `0⁺`. -/
theorem v_inv_isLittleO_log : (fun r : ℝ ↦ r⁻¹) =o[𝓝[>] 0] fun r ↦ r⁻¹ * log r := by
  have h1 : (fun _ ↦ (1 : ℝ)) =o[𝓝[>] (0 : ℝ)] fun r ↦ log r := by
    rw [isLittleO_one_left_iff]
    exact (tendsto_abs_atBot_atTop.comp tendsto_log_nhdsGT_zero).congr fun r ↦ by
      simp [Real.norm_eq_abs]
  exact ((isBigO_refl (fun r : ℝ ↦ r⁻¹) _).mul_isLittleO h1).congr_left fun r ↦ mul_one _

/-- `|log r|/r = o(r⁻³)` at `0⁺`. -/
theorem v_log_isLittleO_inv3 : (fun r : ℝ ↦ |log r| / r) =o[𝓝[>] 0] fun r ↦ (r ^ 3)⁻¹ := by
  have h1 : (fun r : ℝ ↦ r ^ 2 * |log r|) =o[𝓝[>] 0] fun _ ↦ (1 : ℝ) := by
    rw [isLittleO_one_iff]
    have hlim : Tendsto (fun r : ℝ ↦ r) (𝓝[>] 0) (𝓝 0) := tendsto_nhdsWithin_of_tendsto_nhds
      (continuous_id.tendsto' 0 0 rfl)
    refine squeeze_zero' ?_ ?_ hlim
    · filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r)
      positivity
    · filter_upwards [Ioc_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2)] with r hr
      obtain ⟨h0, h1, h2, h3, h4⟩ := log_facts hr
      rw [h2]
      nlinarith
  refine (h1.mul_isBigO (isBigO_refl (fun r : ℝ ↦ (r ^ 3)⁻¹) _)).congr' ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r)
    field_simp
  · exact Eventually.of_forall fun r ↦ one_mul _

/-! ### Combinations of basis columns -/

/-- A component of a combination is `O(g)` at `∞` when the components with nonzero coefficients
are. -/
theorem isBigO_apply_of_eqOn_sum {v : ℝ → ℝ²} {U : Fin 4 → ℝ → ℝ²} {c : Fin 4 → ℝ}
    {g : ℝ → ℝ} (hv : EqOn v (∑ j, c j • U j) (Ioi 0)) (k : Fin 2)
    (hU : ∀ j, c j ≠ 0 → (fun r ↦ U j r k) =O[atTop] g) : (fun r ↦ v r k) =O[atTop] g := by
  have h : ∀ j, (fun r ↦ c j * U j r k) =O[atTop] g := fun j ↦ by
    by_cases hj : c j = 0
    · rw [hj]; simpa using isBigO_zero g atTop
    · exact (hU j hj).const_mul_left _
  refine ((((h 0).add (h 1)).add (h 2)).add (h 3)).congr' ?_ EventuallyEq.rfl
  filter_upwards [eventually_gt_atTop 0] with r hr
  rw [hv (mem_Ioi.2 hr), sum_four_apply]

/-- `r^p e^{−√2 r}` is continuous on `(0, ∞)`. -/
theorem continuousOn_rpow_mul_exp_neg (p : ℝ) :
    ContinuousOn (fun r : ℝ ↦ r ^ p * exp (-(√2 * r))) (Ioi 0) :=
  (ModeOneInfinity.continuousOn_rpow_const' p).mul (Continuous.continuousOn (by fun_prop))

/-- Components of a combination. -/
theorem apply_of_eqOn_sum {v : ℝ → ℝ²} {U : Fin 4 → ℝ → ℝ²} {d : Fin 4 → ℝ}
    (hv : EqOn v (∑ j, d j • U j) (Ioi 0)) {r : ℝ} (hr : 0 < r) (k : Fin 2) :
    v r k = d 0 * U 0 r k + d 1 * U 1 r k + d 2 * U 2 r k + d 3 * U 3 r k := by
  rw [hv (mem_Ioi.2 hr), sum_four_apply]

/-- `u₁ − μ u₂ = ∑ (d₁ⱼ − μ d₂ⱼ) Uⱼ`. -/
theorem eqOn_sub_smul {v₁ v₂ : ℝ → ℝ²} {U : Fin 4 → ℝ → ℝ²} {d₁ d₂ : Fin 4 → ℝ} (μ : ℝ)
    (h₁ : EqOn v₁ (∑ j, d₁ j • U j) (Ioi 0)) (h₂ : EqOn v₂ (∑ j, d₂ j • U j) (Ioi 0)) :
    EqOn (v₁ - μ • v₂) (∑ j, (d₁ j - μ * d₂ j) • U j) (Ioi 0) := by
  intro r hr
  ext k
  simp only [sum_four_apply, Pi.sub_apply, Pi.smul_apply, PiLp.sub_apply, PiLp.smul_apply,
    smul_eq_mul]
  rw [apply_of_eqOn_sum h₁ hr k, apply_of_eqOn_sum h₂ hr k]
  ring

/-- `v − e = O(M)` at `0⁺` from a bound `‖v − e‖ ≤ C M` on `(0, δ]`. -/
theorem isBigO_origin_of_sub {v e : ℝ → ℝ²} {M : ℝ → ℝ} {δ C : ℝ} (hδ : 0 < δ)
    (h : ∀ r ∈ Ioc 0 δ, ‖v r - e r‖ ≤ C * M r) : (fun r ↦ v r - e r) =O[𝓝[>] 0] M :=
  IsBigO.of_bound |C| (eventually_of_mem (Ioc_mem_nhdsGT hδ) fun r hr ↦ by
    rw [Real.norm_eq_abs (M r)]
    exact (h r hr).trans ((le_abs_self _).trans (abs_mul C (M r)).le))

/-- `v = O(g)` from `v − e = O(M)`, `e = O(g)` and `M = O(g)`. -/
theorem isBigO_of_sub' {l : Filter ℝ} {v e : ℝ → ℝ²} {M g : ℝ → ℝ}
    (h : (fun r ↦ v r - e r) =O[l] M) (he : e =O[l] g) (hM : M =O[l] g) : v =O[l] g :=
  ((h.trans hM).add he).congr_left fun _ ↦ sub_add_cancel _ _

end GLSolvability.ModeOneBasis
