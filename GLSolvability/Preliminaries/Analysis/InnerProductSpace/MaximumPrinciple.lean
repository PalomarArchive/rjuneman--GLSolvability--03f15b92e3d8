/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GLSolvability.Preliminaries.Analysis.Calculus.LocalExtr.Laplacian
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Topology.MetricSpace.ProperSpace

/-!
# The weak maximum principle

Node M8 of `BLUEPRINT.md` (Note §7(a)). Let `Ω` be a bounded open subset of a nontrivial
finite-dimensional real inner product space (in the application, the plane), `b` a bounded vector
field and `c ≤ 0` a bounded function on `Ω`, and `u` continuous on `closure Ω` and `C²` in `Ω`. If
`Δu + Du(b) + c u ≥ 0` in `Ω` and `u ≤ M` on `frontier Ω` with `M ≥ 0`, then `u ≤ M` on
`closure Ω`.

The proof perturbs `u` by `ε e^{α ⟪e, x⟫}` for a unit vector `e` and `α² - α B - C > 0`, so that
the perturbed function `v` satisfies `Lv > 0`, and uses `IsLocalMax.laplacian_nonpos` (blueprint
M3) at an interior positive maximum of `v`; then `ε → 0`.

## Main results

* `le_of_laplacian_add_nonneg`: the weak maximum principle.
* `le_of_laplacian_comparison`: the comparison principle (hence uniqueness for the Dirichlet
  problem).
-/

@[expose] public section

open Set
open scoped Laplacian InnerProductSpace

/-- The derivative of an exponential of a linear functional. -/
private theorem fderiv_mul_exp_clm {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (l : E →L[ℝ] ℝ) (ε : ℝ) (x : E) :
    fderiv ℝ (fun y ↦ ε * Real.exp (l y)) x = (ε * Real.exp (l x)) • l := by
  simpa only [smul_smul] using (l.hasFDerivAt.exp.const_mul ε).fderiv

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- The Laplacian of the exponential barrier follows from Parseval's identity. -/
private theorem laplacian_mul_exp_inner (e : E) (he : ‖e‖ = 1) (α ε : ℝ) (x : E) :
    Δ (fun y ↦ ε * Real.exp (α * ⟪e, y⟫_ℝ)) x =
      ε * Real.exp (α * ⟪e, x⟫_ℝ) * α ^ 2 := by
  let l : E →L[ℝ] ℝ := α • innerSL ℝ e
  let g : E → ℝ := fun y ↦ ε * Real.exp (l y)
  have hl (y : E) : l y = α * ⟪e, y⟫_ℝ := rfl
  change Δ g x = g x * α ^ 2
  have hd : fderiv ℝ g = fun y ↦ g y • l := funext (fderiv_mul_exp_clm l ε)
  have hg : HasFDerivAt g (g x • l) x := by
    simpa only [smul_smul] using (l.hasFDerivAt.exp.const_mul ε)
  have h₂ (z : E) : iteratedFDeriv ℝ 2 g x ![z, z] = g x * α ^ 2 * ⟪e, z⟫_ℝ ^ 2 := by
    rw [iteratedFDeriv_two_apply, hd, (hg.smul_const l).fderiv]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      ContinuousLinearMap.smulRight_apply, smul_apply, smul_eq_mul, hl]
    ring
  let basis := stdOrthonormalBasis ℝ E
  have hsum : ∑ i, ⟪e, basis i⟫_ℝ ^ 2 = 1 := by
    have hh := basis.sum_sq_norm_inner_right e
    simpa only [Real.norm_eq_abs, sq_abs, real_inner_comm e, he, one_pow] using hh
  rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis g basis]
  simp only [h₂, ← Finset.mul_sum, hsum, mul_one]

variable [Nontrivial E]

/-- **Weak maximum principle** (blueprint M8, Note §7(a)). Let `Ω` be bounded and open, let
`‖b‖ ≤ B` and `-C ≤ c ≤ 0` on `Ω`, and let `u` be continuous on `closure Ω` and `C²` in `Ω`. If
`Δu + Du(b) + c u ≥ 0` in `Ω` and `u ≤ M` on `frontier Ω`, where `M ≥ 0`, then `u ≤ M` on
`closure Ω`. -/
theorem le_of_laplacian_add_nonneg {Ω : Set E} (hΩ : IsOpen Ω) (hΩb : Bornology.IsBounded Ω)
    {u c : E → ℝ} {b : E → E} {B C M : ℝ}
    (hb : ∀ x ∈ Ω, ‖b x‖ ≤ B) (hc : ∀ x ∈ Ω, c x ≤ 0) (hcC : ∀ x ∈ Ω, -C ≤ c x)
    (hu : ContinuousOn u (closure Ω)) (hu₂ : ∀ x ∈ Ω, ContDiffAt ℝ 2 u x)
    (hL : ∀ x ∈ Ω, 0 ≤ Δ u x + fderiv ℝ u x (b x) + c x * u x)
    (hM₀ : 0 ≤ M) (hM : ∀ x ∈ frontier Ω, u x ≤ M) :
    ∀ x ∈ closure Ω, u x ≤ M := by
  intro x hx
  obtain ⟨e, he⟩ : ∃ e : E, ‖e‖ = 1 := exists_norm_eq E (by norm_num)
  let B' := max B 0
  let C' := max C 0
  let α := B' + C' + 1
  have hα : 1 ≤ α := by dsimp [α]; linarith [le_max_right B 0, le_max_right C 0]
  have hαpos : 0 < α := zero_lt_one.trans_le hα
  have hgap : 0 < α ^ 2 - α * B' - C' := by
    have h := mul_nonneg (sub_nonneg.mpr hα) (le_max_right C 0)
    dsimp [α] at h ⊢
    nlinarith only [h, hαpos]
  let l : E →L[ℝ] ℝ := α • innerSL ℝ e
  let g : E → ℝ := fun y ↦ Real.exp (l y)
  have hg : ContDiff ℝ 2 g := l.contDiff.exp
  have hcomp := hΩb.isCompact_closure
  obtain ⟨z, _, hz⟩ := hcomp.exists_isMaxOn ⟨x, hx⟩ hg.continuous.continuousOn
  let K := g z
  have hK : 0 < K := Real.exp_pos _
  apply le_of_forall_pos_le_add
  intro δ hδ
  let ε := δ / K
  have hε : 0 < ε := div_pos hδ hK
  have hεK : ε * K = δ := div_mul_cancel₀ _ hK.ne'
  let w : E → ℝ := fun y ↦ ε * g y
  let v : E → ℝ := u + w
  have hw : ContDiff ℝ 2 w := contDiff_const.mul hg
  have hv : ContinuousOn v (closure Ω) := hu.add hw.continuous.continuousOn
  have hv₂ (y : E) (hy : y ∈ Ω) : ContDiffAt ℝ 2 v y := (hu₂ y hy).add hw.contDiffAt
  have hLpos (y : E) (hy : y ∈ Ω) :
      0 < Δ v y + fderiv ℝ v y (b y) + c y * v y := by
    have hb' : -B' ≤ ⟪e, b y⟫_ℝ := by
      have hh := (abs_real_inner_le_norm e (b y)).trans_eq (by rw [he, one_mul])
      have hh' := (neg_abs_le (⟪e, b y⟫_ℝ)).trans' (neg_le_neg hh)
      exact (neg_le_neg ((hb y hy).trans (le_max_left B 0))).trans hh'
    have hc' : -C' ≤ c y := (neg_le_neg (le_max_left C 0)).trans (hcC y hy)
    have hcoef : 0 < α ^ 2 + α * ⟪e, b y⟫_ℝ + c y := by
      linarith [mul_le_mul_of_nonneg_left hb' hαpos.le]
    have hΔ : Δ w y = w y * α ^ 2 := laplacian_mul_exp_inner e he α ε y
    have hD : fderiv ℝ w y (b y) = w y * (α * ⟪e, b y⟫_ℝ) := by
      have hd := congrArg (fun L : E →L[ℝ] ℝ ↦ L (b y)) (fderiv_mul_exp_clm l ε y)
      exact hd
    change 0 < Δ (u + w) y + fderiv ℝ (u + w) y (b y) + c y * (u y + w y)
    rw [(hu₂ y hy).laplacian_add hw.contDiffAt,
      fderiv_add ((hu₂ y hy).differentiableAt (by norm_num))
        ((hw.differentiable (by norm_num)).differentiableAt),
      add_apply, hΔ, hD]
    have hwpos : 0 < w y := mul_pos hε (Real.exp_pos _)
    nlinarith only [hL y hy, mul_pos hwpos hcoef]
  obtain ⟨y, hy, hmax⟩ := hcomp.exists_isMaxOn ⟨x, hx⟩ hv
  have hupper : v y ≤ M + δ := by
    by_contra! hbad
    have hyn : y ∉ frontier Ω := by
      intro hyf
      have hwle : w y ≤ δ := (mul_le_mul_of_nonneg_left (hz hy) hε.le).trans_eq hεK
      exact hbad.not_ge (add_le_add (hM y hyf) hwle)
    have hyΩ : y ∈ Ω := by
      rw [closure_eq_self_union_frontier] at hy
      exact hy.resolve_right hyn
    have hlocal : IsLocalMax v y :=
      hmax.isLocalMax (Filter.mem_of_superset (hΩ.mem_nhds hyΩ) subset_closure)
    have hvpos : 0 < v y := by linarith
    have hnonpos := add_nonpos (hlocal.laplacian_nonpos (hv₂ y hyΩ))
      (mul_nonpos_of_nonpos_of_nonneg (hc y hyΩ) hvpos.le)
    have hbadL := hLpos y hyΩ
    rw [hlocal.fderiv_eq_zero, zero_apply, add_zero] at hbadL
    exact hbadL.not_ge hnonpos
  have huv : u x ≤ v x := le_add_of_nonneg_right (mul_pos hε (Real.exp_pos _)).le
  exact huv.trans ((hmax hx).trans hupper)

/-- **Comparison principle** (blueprint M8). Under the hypotheses on `Ω`, `b` and `c` of
`le_of_laplacian_add_nonneg`, if `u` and `v` are continuous on `closure Ω` and `C²` in `Ω`,
`L u ≥ L v` in `Ω` for `L = Δ + D(·)(b) + c`, and `u ≤ v` on `frontier Ω`, then `u ≤ v` on
`closure Ω`. -/
theorem le_of_laplacian_comparison {Ω : Set E} (hΩ : IsOpen Ω) (hΩb : Bornology.IsBounded Ω)
    {u v c : E → ℝ} {b : E → E} {B C : ℝ}
    (hb : ∀ x ∈ Ω, ‖b x‖ ≤ B) (hc : ∀ x ∈ Ω, c x ≤ 0) (hcC : ∀ x ∈ Ω, -C ≤ c x)
    (hu : ContinuousOn u (closure Ω)) (hu₂ : ∀ x ∈ Ω, ContDiffAt ℝ 2 u x)
    (hv : ContinuousOn v (closure Ω)) (hv₂ : ∀ x ∈ Ω, ContDiffAt ℝ 2 v x)
    (hL : ∀ x ∈ Ω, Δ v x + fderiv ℝ v x (b x) + c x * v x ≤
      Δ u x + fderiv ℝ u x (b x) + c x * u x)
    (hbd : ∀ x ∈ frontier Ω, u x ≤ v x) :
    ∀ x ∈ closure Ω, u x ≤ v x := by
  have hw₂ (x : E) (hx : x ∈ Ω) : ContDiffAt ℝ 2 (u - v) x := (hu₂ x hx).sub (hv₂ x hx)
  have hwL (x : E) (hx : x ∈ Ω) :
      0 ≤ Δ (u - v) x + fderiv ℝ (u - v) x (b x) + c x * (u - v) x := by
    rw [(hu₂ x hx).laplacian_sub (hv₂ x hx),
      fderiv_sub ((hu₂ x hx).differentiableAt (by norm_num))
        ((hv₂ x hx).differentiableAt (by norm_num)),
      sub_apply, Pi.sub_apply]
    nlinarith only [hL x hx]
  have h := le_of_laplacian_add_nonneg hΩ hΩb hb hc hcC (hu.sub hv) hw₂ hwL le_rfl
    (fun x hx ↦ sub_nonpos.mpr (hbd x hx))
  exact fun x hx ↦ sub_nonpos.mp (h x hx)
