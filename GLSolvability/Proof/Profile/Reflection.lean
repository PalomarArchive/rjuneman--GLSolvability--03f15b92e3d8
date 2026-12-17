/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import Mathlib

/-!
# The reflection comparison

Node V15 of `BLUEPRINT.md`: the comparison argument of Hervé–Hervé [9, Prop. 3] and
Chen–Elliott–Qi [1, Lemma 5.4], in the logarithmic variable `t = log r`.

For `a(t) = e^{2t}` and `b(t) = e^{4T₀ - 2t}`, let `φ` and `ψ` solve
`φ'' = φ - a (1 - φ²) φ` and `ψ'' = ψ - b (1 - ψ²) ψ`, with the same zero and the same positive
slope at `T₀`. If `φ > 0` and `ψ ≤ 1` on `(T₀, T)`, then `φ < ψ` on `(T₀, T)`.

The proof uses the Wronskian `W = ψ φ' - φ ψ'` and `β = b (1 - ψ²) - a (1 - φ²)`, which satisfy
`W' = φ ψ β` and `W(T₀) = 0`; the ratio `φ / ψ` is strictly decreasing and tends to `1` at `T₀`.

In node V6 this is applied to `φ(t) = w(e^t)` and its reflection `ψ(t) = -φ(2T₀ - t)` across the
last zero `e^{T₀}` of a profile `w`.

## Main result

* `GLSolvability.reflection_comparison`
-/

@[expose] public section

open Set Filter Topology

namespace GLSolvability

/-- At a zero, the right-hand difference quotient tends to the derivative. -/
private theorem rightQuotient {f : ℝ → ℝ} {x d : ℝ}
    (hf : HasDerivAt f d x) (hzero : f x = 0) :
    Tendsto (fun t ↦ f t / (t - x)) (𝓝[>] x) (𝓝 d) := by
  have he : slope f x = fun t ↦ f t / (t - x) := by
    funext t
    rw [slope_def_field, hzero, sub_zero]
  rw [← he]
  exact (hasDerivAt_iff_tendsto_slope_left_right.mp hf).2

/-- The two equations give the derivative of the Wronskian. -/
private theorem wronskianDeriv {φ ψ a b : ℝ → ℝ} {t : ℝ}
    (hφ : DifferentiableAt ℝ φ t) (hψ : DifferentiableAt ℝ ψ t)
    (hφ' : DifferentiableAt ℝ (deriv φ) t) (hψ' : DifferentiableAt ℝ (deriv ψ) t)
    (hφode : deriv (deriv φ) t = φ t - a t * (1 - φ t ^ 2) * φ t)
    (hψode : deriv (deriv ψ) t = ψ t - b t * (1 - ψ t ^ 2) * ψ t) :
    HasDerivAt (fun u ↦ ψ u * deriv φ u - φ u * deriv ψ u)
      (φ t * ψ t * (b t * (1 - ψ t ^ 2) - a t * (1 - φ t ^ 2))) t := by
  have h := (hψ.hasDerivAt.mul hφ'.hasDerivAt).sub (hφ.hasDerivAt.mul hψ'.hasDerivAt)
  convert h using 1 <;> try rfl
  rw [hφode, hψode]
  ring

/-- A positive derivative of ψ and a negative derivative of β give the initial signs. -/
private theorem initialSigns {ψ β : ℝ → ℝ} {x T p q : ℝ} (hT : x < T)
    (hψ : HasDerivAt ψ p x) (hβ : HasDerivAt β q x)
    (hψ₀ : ψ x = 0) (hβ₀ : β x = 0) (hp : 0 < p) (hq : q < 0) :
    ∃ d ∈ Ioo x T, ∀ t ∈ Ioc x d, 0 < ψ t ∧ β t < 0 := by
  have hp' := (tendsto_order.1 (rightQuotient hψ hψ₀)).1 0 hp
  have hq' := (tendsto_order.1 (rightQuotient hβ hβ₀)).2 0 hq
  obtain ⟨e, he, hs⟩ := (nhdsGT_basis_Ioc x).eventually_iff.mp (hp'.and hq')
  obtain ⟨d, hd, hde⟩ := exists_between (lt_min he hT)
  refine ⟨d, ⟨hd, hde.trans_le (min_le_right _ _)⟩, fun t ht ↦ ?_⟩
  have ht' : 0 < t - x := sub_pos.mpr ht.1
  have h := hs ⟨ht.1, ht.2.trans (hde.le.trans (min_le_left _ _))⟩
  exact ⟨by simpa using (lt_div_iff₀ ht').mp h.1,
    by simpa using (div_lt_iff₀ ht').mp h.2⟩

/-- A continuous function with negative derivative between two points decreases across them. -/
private theorem negative_from_deriv {W : ℝ → ℝ} {x t : ℝ} (hxt : x < t)
    (hc : Continuous W) (hzero : W x = 0)
    (hneg : ∀ u ∈ Ioo x t, deriv W u < 0) : W t < 0 := by
  have ha := strictAntiOn_of_deriv_neg (convex_Icc x t) hc.continuousOn
    (by simpa only [interior_Icc] using hneg)
  simpa only [hzero] using ha (left_mem_Icc.mpr hxt.le) (right_mem_Icc.mpr hxt.le) hxt

/-- The quotient is strictly below its initial limit when the Wronskian is negative. -/
private theorem ratioComparison {φ ψ : ℝ → ℝ} {x s p : ℝ}
    (hφ : Differentiable ℝ φ) (hψ : Differentiable ℝ ψ)
    (hφx : HasDerivAt φ p x) (hψx : HasDerivAt ψ p x) (hp : 0 < p)
    (hφ₀ : φ x = 0) (hψ₀ : ψ x = 0)
    (hpos : ∀ t ∈ Ioc x s, 0 < ψ t)
    (hW : ∀ t ∈ Ioo x s, ψ t * deriv φ t - φ t * deriv ψ t < 0) :
    ∀ t ∈ Ioc x s, φ t < ψ t := by
  let g : ℝ → ℝ := fun t ↦ φ t / ψ t
  have hlim : Tendsto g (𝓝[>] x) (𝓝 1) := by
    have hl := (rightQuotient hφx hφ₀).div (rightQuotient hψx hψ₀) hp.ne'
    rw [div_self hp.ne'] at hl
    apply hl.congr'
    filter_upwards [self_mem_nhdsWithin] with t (ht : x < t)
    exact div_div_div_cancel_right₀ (sub_ne_zero.mpr ht.ne') _ _
  have ha : StrictAntiOn g (Ioc x s) := by
    apply strictAntiOn_of_deriv_neg (convex_Ioc x s)
    · exact hφ.continuous.continuousOn.div hψ.continuous.continuousOn
        (fun t ht ↦ (hpos t ht).ne')
    · intro t ht
      rw [interior_Ioc] at ht
      change deriv (φ / ψ) t < 0
      rw [((hφ t).hasDerivAt.div (hψ t).hasDerivAt
        (hpos t (Ioo_subset_Ioc_self ht)).ne').deriv]
      rw [mul_comm (deriv φ t) (ψ t)]
      exact div_neg_of_neg_of_pos (hW t ht) (sq_pos_of_pos (hpos t (Ioo_subset_Ioc_self ht)))
  intro t ht
  obtain ⟨m, hm, hmt⟩ := exists_between ht.1
  have hms : m ∈ Ioc x s := ⟨hm, hmt.le.trans ht.2⟩
  have hbound : g m ≤ 1 := by
    apply ge_of_tendsto hlim
    refine (nhdsGT_basis x).eventually_iff.mpr ⟨m, hm, fun u hu ↦ ?_⟩
    have hus : u ∈ Ioc x s := ⟨hu.1, hu.2.le.trans hms.2⟩
    exact (ha hus hms hu.2).le
  simpa only [one_mul] using (div_lt_iff₀ (hpos t ht)).mp ((ha hms ht hmt).trans_le hbound)

/-- **Reflection comparison** (blueprint V15; Hervé–Hervé [9, Prop. 3], Chen–Elliott–Qi
[1, Lemma 5.4]). Let `T₀ < T`, and let `φ, ψ : ℝ → ℝ` be `C²` solutions of
`φ'' = φ - e^{2t} (1 - φ²) φ` and `ψ'' = ψ - e^{4T₀ - 2t} (1 - ψ²) ψ`. If `φ(T₀) = ψ(T₀) = 0`,
`φ'(T₀) = ψ'(T₀) > 0`, and `φ > 0`, `ψ ≤ 1` on `(T₀, T)`, then `φ < ψ` on `(T₀, T)`. -/
theorem reflection_comparison {T₀ T : ℝ} (hT : T₀ < T) {φ ψ : ℝ → ℝ}
    (hφ : ContDiff ℝ 2 φ) (hψ : ContDiff ℝ 2 ψ)
    (hφ_ode : ∀ t, deriv (deriv φ) t = φ t - Real.exp (2 * t) * (1 - φ t ^ 2) * φ t)
    (hψ_ode : ∀ t, deriv (deriv ψ) t = ψ t - Real.exp (4 * T₀ - 2 * t) * (1 - ψ t ^ 2) * ψ t)
    (hφ₀ : φ T₀ = 0) (hψ₀ : ψ T₀ = 0) (hderiv : deriv φ T₀ = deriv ψ T₀)
    (hderiv_pos : 0 < deriv φ T₀)
    (hφ_pos : ∀ t ∈ Ioo T₀ T, 0 < φ t) (hψ_le : ∀ t ∈ Ioo T₀ T, ψ t ≤ 1) :
    ∀ t ∈ Ioo T₀ T, φ t < ψ t := by
  have hdφ := hφ.differentiable (by norm_num)
  have hdψ := hψ.differentiable (by norm_num)
  have hdφ' : Differentiable ℝ (deriv φ) :=
    ((contDiff_succ_iff_deriv (n := 1)).mp hφ).2.2.differentiable (by norm_num)
  have hdψ' : Differentiable ℝ (deriv ψ) :=
    ((contDiff_succ_iff_deriv (n := 1)).mp hψ).2.2.differentiable (by norm_num)
  let a : ℝ → ℝ := fun t ↦ Real.exp (2 * t)
  let b : ℝ → ℝ := fun t ↦ Real.exp (4 * T₀ - 2 * t)
  let β : ℝ → ℝ := fun t ↦ b t * (1 - ψ t ^ 2) - a t * (1 - φ t ^ 2)
  let W : ℝ → ℝ := fun t ↦ ψ t * deriv φ t - φ t * deriv ψ t
  have hW : ∀ t, HasDerivAt W (φ t * ψ t * β t) t := fun t ↦
    wronskianDeriv (hdφ t) (hdψ t) (hdφ' t) (hdψ' t) (hφ_ode t) (hψ_ode t)
  have hWc : Continuous W := continuous_iff_continuousAt.mpr fun t ↦ (hW t).continuousAt
  have hW₀ : W T₀ = 0 := by simp [W, hφ₀, hψ₀]
  have hb₀ : b T₀ = a T₀ := by
    dsimp [a, b]
    congr 1
    ring
  have hβ₀ : β T₀ = 0 := by simp [β, hφ₀, hψ₀, hb₀]
  have ha' : HasDerivAt a (2 * a T₀) T₀ := by
    simpa [a, mul_comm] using ((hasDerivAt_id T₀).const_mul (2 : ℝ)).exp
  have hb' : HasDerivAt b (-2 * b T₀) T₀ := by
    simpa [b, mul_comm] using
      ((hasDerivAt_const T₀ (4 * T₀)).sub ((hasDerivAt_id T₀).const_mul (2 : ℝ))).exp
  have hβ' : HasDerivAt β (-4 * a T₀) T₀ := by
    have hψsq := (hasDerivAt_const T₀ (1 : ℝ)).sub ((hdψ T₀).hasDerivAt.pow 2)
    have hφsq := (hasDerivAt_const T₀ (1 : ℝ)).sub ((hdφ T₀).hasDerivAt.pow 2)
    have h := (hb'.mul hψsq).sub (ha'.mul hφsq)
    convert h using 1 <;> try rfl
    simp [hφ₀, hψ₀, hb₀]
    ring
  have hratio {s : ℝ} (hpos : ∀ t ∈ Ioc T₀ s, 0 < ψ t)
      (hneg : ∀ t ∈ Ioo T₀ s, W t < 0) : ∀ t ∈ Ioc T₀ s, φ t < ψ t :=
    ratioComparison hdφ hdψ (hdφ T₀).hasDerivAt (hderiv ▸ (hdψ T₀).hasDerivAt)
      hderiv_pos hφ₀ hψ₀ hpos hneg
  have hWneg {s : ℝ} (hs : s ≤ T) (hpos : ∀ t ∈ Ioo T₀ s, 0 < ψ t)
      (hβneg : ∀ t ∈ Ioo T₀ s, β t < 0) :
      ∀ t ∈ Ioo T₀ s, W t < 0 := by
    intro t ht
    apply negative_from_deriv ht.1 hWc hW₀
    intro u hu
    have hus : u ∈ Ioo T₀ s := ⟨hu.1, hu.2.trans ht.2⟩
    rw [(hW u).deriv]
    exact mul_neg_of_pos_of_neg (mul_pos (hφ_pos u ⟨hu.1, hus.2.trans_le hs⟩)
      (hpos u hus)) (hβneg u hus)
  obtain ⟨d, hd, hstart⟩ := initialSigns hT (hdψ T₀).hasDerivAt hβ' hψ₀ hβ₀
    (hderiv ▸ hderiv_pos) (mul_neg_of_neg_of_pos (by norm_num) (Real.exp_pos _))
  have hdcomp : ∀ t ∈ Ioc T₀ d, φ t < ψ t :=
    hratio (fun t ht ↦ (hstart t ht).1) (hWneg hd.2.le
      (fun t ht ↦ (hstart t (Ioo_subset_Ioc_self ht)).1)
      (fun t ht ↦ (hstart t (Ioo_subset_Ioc_self ht)).2))
  intro t₁ ht₁
  by_contra! hfail
  have hdt₁ : d < t₁ := lt_of_not_ge fun h ↦ (hdcomp t₁ ⟨ht₁.1, h⟩).not_ge hfail
  let S := Icc d t₁ ∩ {t | ψ t ≤ φ t}
  have hS_closed : IsClosed S := isClosed_Icc.inter (isClosed_le hψ.continuous hφ.continuous)
  have ht₁S : t₁ ∈ S := ⟨⟨hdt₁.le, le_rfl⟩, hfail⟩
  have hS_bdd : BddBelow S := ⟨d, fun _ ht ↦ ht.1.1⟩
  let τ := sInf S
  have hτS : τ ∈ S := hS_closed.csInf_mem ⟨t₁, ht₁S⟩ hS_bdd
  have hτ : τ ∈ Ioo T₀ T := ⟨hd.1.trans_le hτS.1.1, hτS.1.2.trans_lt ht₁.2⟩
  have hbefore : ∀ t ∈ Ioo T₀ τ, φ t < ψ t := by
    intro t ht
    by_cases htd : t ≤ d
    · exact hdcomp t ⟨ht.1, htd⟩
    · exact lt_of_not_ge fun h ↦
        ht.2.not_ge (csInf_le hS_bdd ⟨⟨le_of_not_ge htd, ht.2.le.trans hτS.1.2⟩, h⟩)
  have hψpos : ∀ t ∈ Ioo T₀ τ, 0 < ψ t := fun t ht ↦
    (hφ_pos t ⟨ht.1, ht.2.trans hτ.2⟩).trans (hbefore t ht)
  have hβneg : ∀ t ∈ Ioo T₀ τ, β t < 0 := by
    intro t ht
    have hab : b t ≤ a t := Real.exp_le_exp.mpr (by linarith [ht.1])
    have hψsq : 0 ≤ 1 - ψ t ^ 2 := by
      have hh := hψ_le t ⟨ht.1, ht.2.trans hτ.2⟩
      nlinarith [mul_nonneg (hψpos t ht).le (sub_nonneg.mpr hh)]
    have hsq : φ t ^ 2 < ψ t ^ 2 := by
      have hh := hφ_pos t ⟨ht.1, ht.2.trans hτ.2⟩
      nlinarith [mul_pos (sub_pos.mpr (hbefore t ht)) (add_pos hh (hψpos t ht))]
    calc
      β t ≤ a t * (1 - ψ t ^ 2) - a t * (1 - φ t ^ 2) :=
        sub_le_sub_right (mul_le_mul_of_nonneg_right hab hψsq) _
      _ = a t * (φ t ^ 2 - ψ t ^ 2) := by ring
      _ < 0 := mul_neg_of_pos_of_neg (Real.exp_pos _) (sub_neg.mpr hsq)
  have hτle : φ τ ≤ ψ τ := by
    have hc : IsClosed {t | φ t ≤ ψ t} := isClosed_le hφ.continuous hψ.continuous
    apply hc.closure_subset_iff.mpr (fun t ht ↦ (hbefore t ht).le)
    rw [closure_Ioo hτ.1.ne]
    exact right_mem_Icc.mpr hτ.1.le
  have hψpos' : ∀ t ∈ Ioc T₀ τ, 0 < ψ t := by
    intro t ht
    rcases ht.2.lt_or_eq with hlt | rfl
    · exact hψpos t ⟨ht.1, hlt⟩
    · exact (hφ_pos τ hτ).trans_le hτle
  exact (hratio hψpos' (hWneg hτ.2.le hψpos hβneg) τ ⟨hτ.1, le_rfl⟩).not_ge hτS.2

end GLSolvability
