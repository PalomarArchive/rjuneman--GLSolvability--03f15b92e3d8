/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GLSolvability.Preliminaries.Analysis.ODE.LinearSecondOrder
public import GLSolvability.Preliminaries.Analysis.ODE.MaximumPrinciple

/-!
# The Dirichlet problem for second-order linear ODEs

Part of node E8 of `BLUEPRINT.md`. Let `p`, `q` and `f` be continuous on `[a, b]`, with `q ≤ 0`.
The two-point problem `c'' + p c' + q c = f` on `(a, b)`, `c(a) = α`, `c(b) = β`, has exactly one
solution continuous on `[a, b]` (complex-valued, real coefficients). Uniqueness is the
one-dimensional maximum principle (M7) applied to the real and imaginary parts of the difference;
existence is linear shooting with global existence (M1) for the coefficients extended to `ℝ`.

## Main results

* `eqOn_of_dirichlet_secondOrder`
* `exists_dirichlet_secondOrder`
-/

@[expose] public section

open Set Filter Topology

/-- A real-linear functional of a solution of the homogeneous Dirichlet problem with zero
boundary values is `≤ 0` on `[a, b]` (M7). -/
private theorem le_zero_of_dirichlet_homogeneous {p q : ℝ → ℝ} {a b : ℝ}
    (hp : ContinuousOn p (Icc a b)) (hq : ContinuousOn q (Icc a b))
    (hq₀ : ∀ t ∈ Icc a b, q t ≤ 0) {e e' : ℝ → ℂ} (he : ContinuousOn e (Icc a b))
    (hes : ∀ t ∈ Ioo a b, HasDerivAt e (e' t) t ∧ HasDerivAt e' (-(p t • e' t) - q t • e t) t)
    (ha : e a = 0) (hb : e b = 0) (ℓ : ℂ →L[ℝ] ℝ) :
    ∀ t ∈ Icc a b, ℓ (e t) ≤ 0 := by
  have h₁ (t : ℝ) (ht : t ∈ Ioo a b) : HasDerivAt (fun s => ℓ (e s)) (ℓ (e' t)) t :=
    ℓ.hasFDerivAt.comp_hasDerivAt t (hes t ht).1
  have h₂ (t : ℝ) (ht : t ∈ Ioo a b) :
      HasDerivAt (fun s => ℓ (e' s)) (-(p t * ℓ (e' t)) - q t * ℓ (e t)) t := by
    refine (ℓ.hasFDerivAt.comp_hasDerivAt t (hes t ht).2).congr_deriv ?_
    simp only [map_sub, map_neg, map_smul, smul_eq_mul]
  have hd (t : ℝ) (ht : t ∈ Ioo a b) :
      deriv (fun s => ℓ (e s)) =ᶠ[𝓝 t] fun s => ℓ (e' s) := by
    filter_upwards [Ioo_mem_nhds ht.1 ht.2] with s hs using (h₁ s hs).deriv
  have h := le_max_of_secondOrder_nonneg (u := fun s => ℓ (e s)) hp hq hq₀
    (ℓ.continuous.comp_continuousOn he) (fun t ht => (h₁ t ht).differentiableAt)
    (fun t ht => (h₂ t ht).differentiableAt.congr_of_eventuallyEq (hd t ht))
    (fun t ht => by
      rw [(hd t ht).deriv_eq, (h₂ t ht).deriv, (h₁ t ht).deriv]
      linarith)
  intro t ht
  simpa [ha, hb] using h t ht

/-- **Uniqueness for the Dirichlet problem** (blueprint E8): two solutions of
`c'' + p c' + q c = f` on `(a, b)`, continuous on `[a, b]`, with `p`, `q` continuous on `[a, b]`
and `q ≤ 0`, that agree at `a` and at `b` agree on `[a, b]`. -/
theorem eqOn_of_dirichlet_secondOrder {p q : ℝ → ℝ} {f : ℝ → ℂ} {a b : ℝ}
    (hp : ContinuousOn p (Icc a b)) (hq : ContinuousOn q (Icc a b))
    (hq₀ : ∀ t ∈ Icc a b, q t ≤ 0) {c c' d d' : ℝ → ℂ} (hc : ContinuousOn c (Icc a b))
    (hd : ContinuousOn d (Icc a b))
    (hcs : ∀ t ∈ Ioo a b, HasDerivAt c (c' t) t ∧ HasDerivAt c' (f t - p t • c' t - q t • c t) t)
    (hds : ∀ t ∈ Ioo a b, HasDerivAt d (d' t) t ∧ HasDerivAt d' (f t - p t • d' t - q t • d t) t)
    (ha : c a = d a) (hb : c b = d b) : EqOn c d (Icc a b) := by
  have hes (t : ℝ) (ht : t ∈ Ioo a b) :
      HasDerivAt (fun s => c s - d s) (c' t - d' t) t ∧
        HasDerivAt (fun s => c' s - d' s)
          (-(p t • (c' t - d' t)) - q t • (c t - d t)) t :=
    ⟨(hcs t ht).1.sub (hds t ht).1, ((hcs t ht).2.sub (hds t ht).2).congr_deriv (by
      rw [smul_sub, smul_sub]; abel)⟩
  have hle := le_zero_of_dirichlet_homogeneous hp hq hq₀ (hc.sub hd) hes
    (sub_eq_zero.mpr ha) (sub_eq_zero.mpr hb)
  intro t ht
  refine sub_eq_zero.mp (Complex.ext ?_ ?_)
  · have h₁ := hle Complex.reCLM t ht
    have h₂ := hle (-Complex.reCLM) t ht
    simp only [Complex.reCLM_apply, neg_apply, Pi.sub_apply] at h₁ h₂
    simp only [Complex.zero_re]
    linarith
  · have h₁ := hle Complex.imCLM t ht
    have h₂ := hle (-Complex.imCLM) t ht
    simp only [Complex.imCLM_apply, neg_apply, Pi.sub_apply] at h₁ h₂
    simp only [Complex.zero_im]
    linarith

/-- **Existence for the Dirichlet problem** (blueprint E8): if `p`, `q` and `f` are continuous on
`[a, b]`, `a < b` and `q ≤ 0`, then for all `α β : ℂ` there is a solution of
`c'' + p c' + q c = f` on `(a, b)`, continuous on `[a, b]`, with `c a = α` and `c b = β`. -/
theorem exists_dirichlet_secondOrder {p q : ℝ → ℝ} {f : ℝ → ℂ} {a b : ℝ} (hab : a < b)
    (hp : ContinuousOn p (Icc a b)) (hq : ContinuousOn q (Icc a b))
    (hq₀ : ∀ t ∈ Icc a b, q t ≤ 0) (hf : ContinuousOn f (Icc a b)) (α β : ℂ) :
    ∃ c c' : ℝ → ℂ, ContinuousOn c (Icc a b) ∧ c a = α ∧ c b = β ∧
      ∀ t ∈ Ioo a b, HasDerivAt c (c' t) t ∧ HasDerivAt c' (f t - p t • c' t - q t • c t) t := by
  -- Extend the coefficients to `ℝ` by clamping to `[a, b]`.
  set π : ℝ → ℝ := fun t => max a (min b t) with hπ_def
  have hπ : Continuous π := continuous_const.max (continuous_const.min continuous_id)
  have hπmem (t : ℝ) : π t ∈ Icc a b :=
    ⟨le_max_left _ _, max_le hab.le (min_le_left _ _)⟩
  have hπfix {t : ℝ} (ht : t ∈ Icc a b) : π t = t := by
    simp only [hπ_def, min_eq_right ht.2, max_eq_right ht.1]
  have hP : Continuous (p ∘ π) := hp.comp_continuous hπ hπmem
  have hQ : Continuous (q ∘ π) := hq.comp_continuous hπ hπmem
  have hF : Continuous (f ∘ π) := hf.comp_continuous hπ hπmem
  set B : ℝ → ℂ →L[ℝ] ℂ := fun t => (p ∘ π) t • ContinuousLinearMap.id ℝ ℂ with hB_def
  set C : ℝ → ℂ →L[ℝ] ℂ := fun t => (q ∘ π) t • ContinuousLinearMap.id ℝ ℂ with hC_def
  have hB : ContinuousOn B univ := (hP.smul continuous_const).continuousOn
  have hC : ContinuousOn C univ := (hQ.smul continuous_const).continuousOn
  -- Shoot with the homogeneous solution `y` and the forced solution `z`.
  obtain ⟨y, y', hya, hy'a, hy⟩ := exists_secondOrder_linearODE (f := fun _ => (0 : ℂ))
    isOpen_univ ordConnected_univ hB hC continuousOn_const (mem_univ a) 0 1
  obtain ⟨z, z', hza, -, hz⟩ := exists_secondOrder_linearODE isOpen_univ ordConnected_univ
    hB hC hF.continuousOn (mem_univ a) α 0
  simp only [hB_def, hC_def, smul_apply, ContinuousLinearMap.id_apply,
    Function.comp_apply, mem_univ, forall_const] at hy hz
  have hfix (t : ℝ) (ht : t ∈ Ioo a b) : π t = t := hπfix (Ioo_subset_Icc_self ht)
  -- `y b ≠ 0`, by uniqueness and `y' a = 1`.
  have hyb : y b ≠ 0 := by
    intro hyb
    have h0 : EqOn y (fun _ => 0) (Icc a b) :=
      eqOn_of_dirichlet_secondOrder (f := fun _ => 0) hp hq hq₀
        (fun t _ => (hy t).1.continuousAt.continuousWithinAt) continuousOn_const
        (d' := fun _ => 0)
        (fun t ht => by simpa only [hfix t ht] using hy t)
        (fun t _ => ⟨hasDerivAt_const _ _, by simpa using hasDerivAt_const t (0 : ℂ)⟩)
        hya hyb
    have hwa : HasDerivWithinAt (fun _ => (0 : ℂ)) 1 (Icc a b) a :=
      ((hy a).1.hasDerivWithinAt.congr (fun x hx => (h0 hx).symm)
        (h0 (left_mem_Icc.mpr hab.le)).symm).congr_deriv
        (by rw [hy'a])
    have := (uniqueDiffOn_Icc hab a (left_mem_Icc.mpr hab.le)).eq_deriv _ hwa
      (hasDerivWithinAt_const _ _ _)
    exact one_ne_zero this
  set k : ℂ := (β - z b) / y b with hk
  refine ⟨fun t => z t + k * y t, fun t => z' t + k * y' t,
    fun t _ => ((hz t).1.add ((hy t).1.const_mul k)).continuousAt.continuousWithinAt,
    by simp [hza, hya], by simp [hk, div_mul_cancel₀ _ hyb], fun t ht => ?_⟩
  refine ⟨(hz t).1.add ((hy t).1.const_mul k),
    ((hz t).2.add ((hy t).2.const_mul k)).congr_deriv ?_⟩
  simp only [hfix t ht, Complex.real_smul]
  ring
