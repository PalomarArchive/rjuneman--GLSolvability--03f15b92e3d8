/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GLSolvability.Proof.Annulus.Operators
public import GLSolvability.Proof.Elliptic.AnnulusDirichlet
public import GLSolvability.Preliminaries.Analysis.InnerProductSpace.MaximumPrinciple
public import GLSolvability.Preliminaries.Analysis.InnerProductSpace.PolarRepresentation

/-!
# Estimates for the massive annular operator

Nodes R4 and R5 of `BLUEPRINT.md` (Lemmas 5.3 and 5.4 of the paper). On the annulus
`A = {ρ < |x| < R}` with `ρ ≥ ρ₀`, the operator `D₂ = Δ + b·∇ − 2w²` has potential `−2w² ≤ −1`
(`w → 1`, V12), so the maximum principle (M8) with constant barriers bounds solutions by their
boundary values and the forcing (R4); and the barrier `|x|⁻²` satisfies `D₂(|x|⁻²) ≤ −|x|⁻²`, which
gives the weighted bound `sup r²|v| ≤ sup r²|f|` for zero boundary data (R5). Both hold for every
`v ∈ C²(A) ∩ C(Ā)`, not only for finite angular sums.

## Main results

* `GLSolvability.IsVortexProfile.exists_annulus_massive_estimate`
* `GLSolvability.IsVortexProfile.exists_annulus_massive_weighted_estimate`
-/

@[expose] public section

open Set Filter
open scoped Laplacian

namespace GLSolvability

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

variable {w : ℝ → ℝ}

/-- `D_m` of a constant. -/
private theorem annularScalarOp_const (w : ℝ → ℝ) (m c : ℝ) (x : ℝ²) :
    annularScalarOp w m (fun _ ↦ c) x = -(m * w ‖x‖ ^ 2) * c := by
  simp [annularScalarOp]

/-- The weak maximum principle for `D₂` on the annulus `ρ < |x| < R`, `ρ > 0`. -/
private theorem nonpos_of_annularScalarOp (hw : IsVortexProfile w) {ρ R : ℝ} (hρ : 0 < ρ)
    {u : ℝ² → ℝ} (hu : ContinuousOn u {x | ‖x‖ ∈ Icc ρ R})
    (hu₂ : ∀ x : ℝ², ‖x‖ ∈ Ioo ρ R → ContDiffAt ℝ 2 u x)
    (hL : ∀ x : ℝ², ‖x‖ ∈ Ioo ρ R → 0 ≤ annularScalarOp w 2 u x)
    (hbd : ∀ x : ℝ², ‖x‖ = ρ ∨ ‖x‖ = R → u x ≤ 0) :
    ∀ x : ℝ², ‖x‖ ∈ Icc ρ R → u x ≤ 0 := by
  set Ω : Set ℝ² := {x | ‖x‖ ∈ Ioo ρ R} with hΩ
  have hΩo : IsOpen Ω := isOpen_Ioo.preimage continuous_norm
  have hΩb : Bornology.IsBounded Ω :=
    (Metric.isBounded_closedBall (x := (0 : ℝ²)) (r := R)).subset fun x hx ↦
      mem_closedBall_zero_iff.mpr hx.2.le
  have hK : IsClosed {x : ℝ² | ‖x‖ ∈ Icc ρ R} := isClosed_Icc.preimage continuous_norm
  have hcl : closure Ω ⊆ {x | ‖x‖ ∈ Icc ρ R} :=
    closure_minimal (fun x hx ↦ Ioo_subset_Icc_self hx) hK
  have hM := le_of_laplacian_add_nonneg hΩo hΩb (u := u)
    (c := fun x ↦ -(2 * w ‖x‖ ^ 2)) (b := annularDrift w) (B := 2 / ρ) (C := 2) (M := 0)
    (fun x hx ↦ hw.norm_annularDrift_le hρ hx.1.le)
    (fun x _ ↦ (hw.annularPotential_mem_Icc x).2)
    (fun x _ ↦ (hw.annularPotential_mem_Icc x).1)
    (hu.mono hcl) hu₂ (fun x hx ↦ hL x hx) le_rfl
    (fun x hx ↦ by
      rw [hΩo.frontier_eq] at hx
      have h1 := hcl hx.1
      have h2 : ‖x‖ ∉ Ioo ρ R := hx.2
      rcases eq_or_lt_of_le h1.1 with h | h
      · exact hbd x (Or.inl h.symm)
      · rcases eq_or_lt_of_le h1.2 with h' | h'
        · exact hbd x (Or.inr h')
        · exact absurd ⟨h, h'⟩ h2)
  intro x hx
  rcases eq_or_lt_of_le hx.1 with h | h
  · exact hbd x (Or.inl h.symm)
  rcases eq_or_lt_of_le hx.2 with h' | h'
  · exact hbd x (Or.inr h')
  exact hM x (subset_closure ⟨h, h'⟩)

/-- `w² ≥ 3/4` far out (from `w → 1`). -/
private theorem exists_sq_ge (hw : IsVortexProfile w) :
    ∃ N : ℝ, ∀ r : ℝ, N ≤ r → 3 / 4 ≤ w r ^ 2 := by
  obtain ⟨N, hN⟩ := eventually_atTop.mp
    (hw.tendsto_atTop.eventually (lt_mem_nhds (by norm_num : (9 / 10 : ℝ) < 1)))
  exact ⟨N, fun r hr ↦ by nlinarith [hN r hr]⟩

/-- The barrier `c |x|⁻²` is `C²` off the origin. -/
private theorem contDiffAt_barrier (c : ℝ) {x : ℝ²} (hx : x ≠ 0) :
    ContDiffAt ℝ 2 (fun y : ℝ² ↦ c * (‖y‖ ^ 2)⁻¹) x :=
  contDiffAt_const.mul ((contDiff_norm_sq ℝ).contDiffAt.inv
    (pow_ne_zero 2 (norm_ne_zero_iff.mpr hx)))

private theorem hasDerivAt_inv_sq (c : ℝ) {s : ℝ} (hs : s ≠ 0) :
    HasDerivAt (fun s : ℝ ↦ c * (s ^ 2)⁻¹) (-2 * c / s ^ 3) s := by
  have h := ((hasDerivAt_pow 2 s).inv (pow_ne_zero 2 hs)).const_mul c
  refine h.congr_deriv ?_
  norm_num
  field_simp

private theorem hasDerivAt_inv_cube (c : ℝ) {s : ℝ} (hs : s ≠ 0) :
    HasDerivAt (fun s : ℝ ↦ -2 * c / s ^ 3) (6 * c / s ^ 4) s := by
  have h := ((hasDerivAt_pow 3 s).inv (pow_ne_zero 3 hs)).const_mul (-2 * c)
  simp only [div_eq_mul_inv]
  refine h.congr_deriv ?_
  norm_num
  field_simp
  ring

/-- `D₂(c|x|⁻²) = c(4r⁻⁴ − 4(w'/w)r⁻³ − 2w²r⁻²)` off the origin. -/
private theorem annularScalarOp_barrier (w : ℝ → ℝ) (c : ℝ) {x : ℝ²} (hx : x ≠ 0) :
    annularScalarOp w 2 (fun y : ℝ² ↦ c * (‖y‖ ^ 2)⁻¹) x =
      c * (4 / ‖x‖ ^ 4 - 4 * (deriv w ‖x‖ / w ‖x‖) / ‖x‖ ^ 3 - 2 * w ‖x‖ ^ 2 / ‖x‖ ^ 2) := by
  obtain ⟨θ, hθ⟩ := EuclideanSpace.exists_polar x
  have hr : 0 < ‖x‖ := norm_pos_iff.mpr hx
  set r := ‖x‖ with hr_def
  rw [← hθ, annularScalarOp_polar w 2 hr (hθ ▸ contDiffAt_barrier c hx)]
  have hrad : (fun s ↦ c * (‖EuclideanSpace.polar s θ‖ ^ 2)⁻¹) = fun s : ℝ ↦ c * (s ^ 2)⁻¹ := by
    funext s
    rw [EuclideanSpace.norm_polar, sq_abs]
  have hang : (fun φ ↦ c * (‖EuclideanSpace.polar r φ‖ ^ 2)⁻¹) = fun _ : ℝ ↦ c * (r ^ 2)⁻¹ := by
    funext φ
    rw [EuclideanSpace.norm_polar, sq_abs]
  have hd1 : deriv (fun s : ℝ ↦ c * (s ^ 2)⁻¹) r = -2 * c / r ^ 3 :=
    (hasDerivAt_inv_sq c hr.ne').deriv
  have hev : deriv (fun s : ℝ ↦ c * (s ^ 2)⁻¹) =ᶠ[nhds r] fun s ↦ -2 * c / s ^ 3 := by
    filter_upwards [eventually_ne_nhds hr.ne'] with s hs
    exact (hasDerivAt_inv_sq c hs).deriv
  have hd2 : deriv (deriv fun s : ℝ ↦ c * (s ^ 2)⁻¹) r = 6 * c / r ^ 4 := by
    rw [hev.deriv_eq]
    exact (hasDerivAt_inv_cube c hr.ne').deriv
  have hn : ‖EuclideanSpace.polar r θ‖ = r := by
    rw [EuclideanSpace.norm_polar, abs_of_pos hr]
  simp only [hrad, hang, hd1, hd2, hn, deriv_const', deriv_const, mul_zero]
  field_simp
  ring

/-- **Paper Lemma 5.3** (blueprint R4): there is `ρ₀ ≥ 2` such that for `ρ₀ ≤ ρ < R`, every
`v ∈ C²(A) ∩ C(Ā)` with `D₂ v = h` in `A`, `v = 0` on `|x| = R`, `|v| ≤ G` on `|x| = ρ` and
`|h| ≤ H` in `A` satisfies `|v| ≤ G + H` on `Ā`. -/
theorem IsVortexProfile.exists_annulus_massive_estimate (hw : IsVortexProfile w) :
    ∃ ρ₀ : ℝ, 2 ≤ ρ₀ ∧ ∀ (ρ R G H : ℝ) (v h : ℝ² → ℝ), ρ₀ ≤ ρ → ρ < R →
      ContinuousOn v {x | ‖x‖ ∈ Icc ρ R} → (∀ x : ℝ², ‖x‖ ∈ Ioo ρ R → ContDiffAt ℝ 2 v x) →
      (∀ x : ℝ², ‖x‖ ∈ Ioo ρ R → annularScalarOp w 2 v x = h x) →
      (∀ x : ℝ², ‖x‖ = R → v x = 0) → (∀ x : ℝ², ‖x‖ = ρ → |v x| ≤ G) →
      (∀ x : ℝ², ‖x‖ ∈ Ioo ρ R → |h x| ≤ H) →
      ∀ x : ℝ², ‖x‖ ∈ Icc ρ R → |v x| ≤ G + H := by
  obtain ⟨N, hN⟩ := exists_sq_ge hw
  refine ⟨max 2 N, le_max_left _ _, ?_⟩
  intro ρ R G H v h hρ₀ hρR hv hv₂ hD hR hG hH
  have hρ : 0 < ρ := by linarith [le_max_left 2 N]
  have hNρ : N ≤ ρ := (le_max_right 2 N).trans hρ₀
  -- `G, H ≥ 0`
  obtain ⟨x₁, hx₁⟩ := exists_norm_eq ℝ² hρ.le
  have hG0 : 0 ≤ G := (abs_nonneg _).trans (hG x₁ hx₁)
  obtain ⟨x₂, hx₂⟩ := exists_norm_eq ℝ² (show 0 ≤ (ρ + R) / 2 by linarith)
  have hH0 : 0 ≤ H :=
    (abs_nonneg _).trans (hH x₂ (by rw [hx₂]; constructor <;> linarith))
  set K := G + H with hK
  have hK0 : 0 ≤ K := by linarith
  have hx0 : ∀ x : ℝ², ‖x‖ ∈ Ioo ρ R → x ≠ 0 := fun x hx ↦
    norm_pos_iff.mp (hρ.trans hx.1)
  have hw2 : ∀ x : ℝ², ‖x‖ ∈ Ioo ρ R → 3 / 4 ≤ w ‖x‖ ^ 2 := fun x hx ↦
    hN _ (hNρ.trans hx.1.le)
  have hc : ∀ c : ℝ, ContinuousOn (fun _ : ℝ² ↦ c) {x | ‖x‖ ∈ Icc ρ R} :=
    fun c ↦ continuousOn_const
  -- upper bound: `v − K ≤ 0`
  have hup := nonpos_of_annularScalarOp hw hρ (u := v - fun _ ↦ K) (hv.sub (hc K))
    (fun x hx ↦ (hv₂ x hx).sub contDiffAt_const)
    (fun x hx ↦ by
      rw [annularScalarOp_sub w 2 (hv₂ x hx) contDiffAt_const, annularScalarOp_const, hD x hx]
      have := (abs_le.mp (hH x hx)).1
      nlinarith [hw2 x hx])
    (fun x hx ↦ by
      rcases hx with hx | hx
      · have := (abs_le.mp (hG x hx)).2
        simp only [Pi.sub_apply]
        linarith
      · simp only [Pi.sub_apply, hR x hx]
        linarith)
  -- lower bound: `−K − v ≤ 0`
  have hlo := nonpos_of_annularScalarOp hw hρ (u := (fun _ ↦ -K) - v) ((hc (-K)).sub hv)
    (fun x hx ↦ contDiffAt_const.sub (hv₂ x hx))
    (fun x hx ↦ by
      rw [annularScalarOp_sub w 2 contDiffAt_const (hv₂ x hx), annularScalarOp_const, hD x hx]
      have := (abs_le.mp (hH x hx)).2
      nlinarith [hw2 x hx])
    (fun x hx ↦ by
      rcases hx with hx | hx
      · have := (abs_le.mp (hG x hx)).1
        simp only [Pi.sub_apply]
        linarith
      · simp only [Pi.sub_apply, hR x hx]
        linarith)
  intro x hx
  have h1 := hup x hx
  have h2 := hlo x hx
  simp only [Pi.sub_apply] at h1 h2
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- **Paper Lemma 5.4** (blueprint R5): there is `ρ₀ ≥ 2` such that for `ρ₀ ≤ ρ < R`, every
`v ∈ C²(A) ∩ C(Ā)` with `D₂ v = f` in `A`, `v = 0` on both circles and `|x|² |f| ≤ S` in `A`
satisfies `|x|² |v| ≤ S` on `Ā`. -/
theorem IsVortexProfile.exists_annulus_massive_weighted_estimate (hw : IsVortexProfile w) :
    ∃ ρ₀ : ℝ, 2 ≤ ρ₀ ∧ ∀ (ρ R S : ℝ) (v f : ℝ² → ℝ), ρ₀ ≤ ρ → ρ < R →
      ContinuousOn v {x | ‖x‖ ∈ Icc ρ R} → (∀ x : ℝ², ‖x‖ ∈ Ioo ρ R → ContDiffAt ℝ 2 v x) →
      (∀ x : ℝ², ‖x‖ ∈ Ioo ρ R → annularScalarOp w 2 v x = f x) →
      (∀ x : ℝ², ‖x‖ = ρ ∨ ‖x‖ = R → v x = 0) →
      (∀ x : ℝ², ‖x‖ ∈ Ioo ρ R → ‖x‖ ^ 2 * |f x| ≤ S) →
      ∀ x : ℝ², ‖x‖ ∈ Icc ρ R → ‖x‖ ^ 2 * |v x| ≤ S := by
  obtain ⟨N, hN⟩ := exists_sq_ge hw
  refine ⟨max 3 N, by linarith [le_max_left 3 N], ?_⟩
  intro ρ R S v f hρ₀ hρR hv hv₂ hD hbd hS
  have hρ3 : 3 ≤ ρ := (le_max_left 3 N).trans hρ₀
  have hρ : 0 < ρ := by linarith
  have hNρ : N ≤ ρ := (le_max_right 3 N).trans hρ₀
  obtain ⟨x₂, hx₂⟩ := exists_norm_eq ℝ² (show 0 ≤ (ρ + R) / 2 by linarith)
  have hS0 : 0 ≤ S :=
    (mul_nonneg (sq_nonneg _) (abs_nonneg _)).trans
      (hS x₂ (by rw [hx₂]; constructor <;> linarith))
  have hpos : ∀ x : ℝ², ‖x‖ ∈ Icc ρ R → 0 < ‖x‖ := fun x hx ↦ hρ.trans_le hx.1
  have hne : ∀ x : ℝ², ‖x‖ ∈ Icc ρ R → x ≠ 0 := fun x hx ↦ norm_pos_iff.mp (hpos x hx)
  have hB : ∀ c : ℝ, ContinuousOn (fun y : ℝ² ↦ c * (‖y‖ ^ 2)⁻¹) {x | ‖x‖ ∈ Icc ρ R} :=
    fun c x hx ↦ (contDiffAt_barrier c (hne x hx)).continuousAt.continuousWithinAt
  -- `D₂(|x|⁻²) ≤ −|x|⁻²` and `|f| ≤ S |x|⁻²` in `A`
  have hkey : ∀ x : ℝ², ‖x‖ ∈ Ioo ρ R →
      4 / ‖x‖ ^ 4 - 4 * (deriv w ‖x‖ / w ‖x‖) / ‖x‖ ^ 3 - 2 * w ‖x‖ ^ 2 / ‖x‖ ^ 2 ≤
        -(‖x‖ ^ 2)⁻¹ := by
    intro x hx
    have hr : 0 < ‖x‖ := hρ.trans hx.1
    have hr3 : 3 ≤ ‖x‖ := hρ3.trans hx.1.le
    have hβ := hw.logDeriv_pos hr
    have hw2 := hN _ (hNρ.trans hx.1.le)
    have h1 : 0 ≤ 4 * (deriv w ‖x‖ / w ‖x‖) / ‖x‖ ^ 3 := by positivity
    have h2 : 4 / ‖x‖ ^ 4 ≤ (4 / 9) * (‖x‖ ^ 2)⁻¹ := by
      rw [div_le_iff₀ (by positivity)]
      have : 9 ≤ ‖x‖ ^ 2 := by nlinarith
      field_simp
      nlinarith
    have h3 : 2 * w ‖x‖ ^ 2 / ‖x‖ ^ 2 = 2 * w ‖x‖ ^ 2 * (‖x‖ ^ 2)⁻¹ := div_eq_mul_inv _ _
    have h4 : 0 < (‖x‖ ^ 2)⁻¹ := by positivity
    rw [h3]
    nlinarith
  have hf : ∀ x : ℝ², ‖x‖ ∈ Ioo ρ R → |f x| ≤ S * (‖x‖ ^ 2)⁻¹ := by
    intro x hx
    have hr : 0 < ‖x‖ ^ 2 := by have := hρ.trans hx.1; positivity
    rw [← div_eq_mul_inv, le_div_iff₀ hr, mul_comm]
    exact hS x hx
  -- upper bound: `v − S|x|⁻² ≤ 0`
  have hup := nonpos_of_annularScalarOp hw hρ (u := v - fun y ↦ S * (‖y‖ ^ 2)⁻¹)
    (hv.sub (hB S))
    (fun x hx ↦ (hv₂ x hx).sub (contDiffAt_barrier S (hne x (Ioo_subset_Icc_self hx))))
    (fun x hx ↦ by
      rw [annularScalarOp_sub w 2 (hv₂ x hx)
          (contDiffAt_barrier S (hne x (Ioo_subset_Icc_self hx))),
        annularScalarOp_barrier w S (hne x (Ioo_subset_Icc_self hx)), hD x hx]
      have := (abs_le.mp (hf x hx)).1
      nlinarith [mul_le_mul_of_nonneg_left (hkey x hx) hS0])
    (fun x hx ↦ by
      have hx' : ‖x‖ ∈ Icc ρ R := by rcases hx with hx | hx <;> rw [hx] <;> constructor <;> linarith
      simp only [Pi.sub_apply, hbd x hx]
      have : 0 < (‖x‖ ^ 2)⁻¹ := by have := hpos x hx'; positivity
      nlinarith)
  -- lower bound: `−S|x|⁻² − v ≤ 0`
  have hlo := nonpos_of_annularScalarOp hw hρ (u := (fun y ↦ -S * (‖y‖ ^ 2)⁻¹) - v)
    ((hB (-S)).sub hv)
    (fun x hx ↦ (contDiffAt_barrier (-S) (hne x (Ioo_subset_Icc_self hx))).sub (hv₂ x hx))
    (fun x hx ↦ by
      rw [annularScalarOp_sub w 2 (contDiffAt_barrier (-S) (hne x (Ioo_subset_Icc_self hx)))
          (hv₂ x hx),
        annularScalarOp_barrier w (-S) (hne x (Ioo_subset_Icc_self hx)), hD x hx]
      have := (abs_le.mp (hf x hx)).2
      nlinarith [mul_le_mul_of_nonneg_left (hkey x hx) hS0])
    (fun x hx ↦ by
      have hx' : ‖x‖ ∈ Icc ρ R := by rcases hx with hx | hx <;> rw [hx] <;> constructor <;> linarith
      simp only [Pi.sub_apply, hbd x hx]
      have : 0 < (‖x‖ ^ 2)⁻¹ := by have := hpos x hx'; positivity
      nlinarith)
  intro x hx
  have h1 := hup x hx
  have h2 := hlo x hx
  simp only [Pi.sub_apply] at h1 h2
  have hr2 : 0 < ‖x‖ ^ 2 := by have := hpos x hx; positivity
  have hinv : ‖x‖ ^ 2 * (‖x‖ ^ 2)⁻¹ = 1 := mul_inv_cancel₀ hr2.ne'
  have hab : |v x| ≤ S * (‖x‖ ^ 2)⁻¹ := abs_le.mpr ⟨by linarith, by linarith⟩
  calc ‖x‖ ^ 2 * |v x| ≤ ‖x‖ ^ 2 * (S * (‖x‖ ^ 2)⁻¹) :=
        mul_le_mul_of_nonneg_left hab hr2.le
    _ = S := by rw [mul_left_comm, hinv, mul_one]

end GLSolvability
