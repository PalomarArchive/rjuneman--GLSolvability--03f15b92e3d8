/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GLSolvability.Proof.Annulus.FourierBound

/-!
# The estimate for the massless annular operator

Node R3 of `BLUEPRINT.md` (Lemma 5.2 of the paper, for finite-mode data). Let
`v ∈ C²(A) ∩ C(Ā)` solve `D₀ v = h` on `A = {ρ < |x| < R}` with `v = 0` on the outer circle,
`|v| ≤ G` on the inner one, and `h` a finite angular sum of mean zero with `|x|² |h| ≤ S`. Then
`|v| ≤ G + (π²/3) S`: subtract the E8 solution with forcing `h` and zero data (bounded by R2); the
difference solves `D₀ = 0` and is bounded by its boundary values (maximum principle, M8).

## Main results

* `GLSolvability.IsVortexProfile.annulus_massless_estimate`
-/

@[expose] public section

open Set Real
open EuclideanSpace (polar)

namespace GLSolvability

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

variable {w : ℝ → ℝ}

/-- The maximum principle for `D₀` on the annulus: `D₀ e = 0` and `e ≤ G` on both circles
(`G ≥ 0`) give `e ≤ G` on the closed annulus. -/
private theorem le_of_annularScalarOp_massless_eq_zero (hw : IsVortexProfile w) {ρ R G : ℝ}
    (hρ : 0 < ρ) (hG : 0 ≤ G) {e : ℝ² → ℝ}
    (he : ContinuousOn e {x | ‖x‖ ∈ Icc ρ R})
    (he₂ : ∀ x : ℝ², ‖x‖ ∈ Ioo ρ R → ContDiffAt ℝ 2 e x)
    (heq : ∀ x : ℝ², ‖x‖ ∈ Ioo ρ R → annularScalarOp w 0 e x = 0)
    (hbd : ∀ x : ℝ², ‖x‖ = ρ ∨ ‖x‖ = R → e x ≤ G) :
    ∀ x : ℝ², ‖x‖ ∈ Icc ρ R → e x ≤ G := by
  set Ω : Set ℝ² := {x | ‖x‖ ∈ Ioo ρ R} with hΩ
  have hΩo : IsOpen Ω := isOpen_Ioo.preimage continuous_norm
  have hΩb : Bornology.IsBounded Ω :=
    (Metric.isBounded_closedBall (x := (0 : ℝ²)) (r := R)).subset fun x hx ↦
      mem_closedBall_zero_iff.mpr hx.2.le
  have hK : IsClosed {x : ℝ² | ‖x‖ ∈ Icc ρ R} := isClosed_Icc.preimage continuous_norm
  have hcl : closure Ω ⊆ {x | ‖x‖ ∈ Icc ρ R} :=
    closure_minimal (fun x hx ↦ Ioo_subset_Icc_self hx) hK
  have hM := le_of_laplacian_add_nonneg hΩo hΩb (u := e)
    (c := fun x ↦ -(0 * w ‖x‖ ^ 2)) (b := annularDrift w) (B := 2 / ρ) (C := 0) (M := G)
    (fun x hx ↦ hw.norm_annularDrift_le hρ hx.1.le) (fun x _ ↦ by simp) (fun x _ ↦ by simp)
    (he.mono hcl) he₂ (fun x hx ↦ (heq x hx).symm.le) hG
    (fun x hx ↦ by
      rw [hΩo.frontier_eq] at hx
      have h1 := hcl hx.1
      have h2 : ‖x‖ ∉ Ioo ρ R := hx.2
      refine hbd x ?_
      rcases eq_or_lt_of_le h1.1 with h | h
      · exact Or.inl h.symm
      · rcases eq_or_lt_of_le h1.2 with h' | h'
        · exact Or.inr h'
        · exact absurd ⟨h, h'⟩ h2)
  intro x hx
  rcases eq_or_lt_of_le hx.1 with h | h
  · exact hbd x (Or.inl h.symm)
  rcases eq_or_lt_of_le hx.2 with h' | h'
  · exact hbd x (Or.inr h')
  exact hM x (subset_closure ⟨h, h'⟩)

/-- **Paper Lemma 5.2, finite-mode data** (blueprint R3): `|v| ≤ G + (π²/3) S` on `Ā`, with `C`
independent of `ρ`, `R` and the number of modes. -/
theorem IsVortexProfile.annulus_massless_estimate (hw : IsVortexProfile w) {ρ R : ℝ}
    (hρ : 0 < ρ) (hρR : ρ < R) {N : ℕ} {v h : ℝ² → ℝ}
    (hv : ContinuousOn v {x | ‖x‖ ∈ Icc ρ R})
    (hv₂ : ∀ x : ℝ², ‖x‖ ∈ Ioo ρ R → ContDiffAt ℝ 2 v x)
    (heq : ∀ x : ℝ², ‖x‖ ∈ Ioo ρ R → annularScalarOp w 0 v x = h x)
    (hR : ∀ x : ℝ², ‖x‖ = R → v x = 0)
    (hh : IsFiniteAngularSum (fun x ↦ (h x : ℂ)) N (Icc ρ R))
    (hh₀ : ∀ r ∈ Icc ρ R, angularMode (fun x ↦ (h x : ℂ)) 0 r = 0) {G S : ℝ}
    (hG : ∀ x : ℝ², ‖x‖ = ρ → |v x| ≤ G)
    (hS : ∀ x : ℝ², ‖x‖ ∈ Ioo ρ R → ‖x‖ ^ 2 * |h x| ≤ S) :
    ∀ x : ℝ², ‖x‖ ∈ Icc ρ R → |v x| ≤ G + π ^ 2 / 3 * S := by
  obtain ⟨u, hu, hu₂, hueq, huρ, huR, -, -⟩ :=
    hw.exists_annulus_dirichlet (g₁ := fun _ ↦ 0) (g₂ := fun _ ↦ 0) le_rfl hρ hρR hh
      (isFiniteAngularSum_zero N _) (isFiniteAngularSum_zero N _)
  have hub := IsVortexProfile.abs_le_of_annularScalarOp_massless hw hρ hρR hu hu₂ hueq
    (fun x hx ↦ hx.elim (huρ x) (huR x)) hh hh₀ hS
  have hG₀ : 0 ≤ G :=
    (abs_nonneg _).trans (hG (polar ρ 0) (EuclideanSpace.norm_polar_of_pos hρ 0))
  have hD (x : ℝ²) (hx : ‖x‖ ∈ Ioo ρ R) : annularScalarOp w 0 (v - u) x = 0 := by
    rw [annularScalarOp_sub w 0 (hv₂ x hx) (hu₂ x hx), heq x hx, hueq x hx, sub_self]
  have hD' (x : ℝ²) (hx : ‖x‖ ∈ Ioo ρ R) : annularScalarOp w 0 (u - v) x = 0 := by
    rw [annularScalarOp_sub w 0 (hu₂ x hx) (hv₂ x hx), heq x hx, hueq x hx, sub_self]
  have h₁ := le_of_annularScalarOp_massless_eq_zero hw hρ hG₀ (hv.sub hu)
    (fun x hx ↦ (hv₂ x hx).sub (hu₂ x hx)) hD (fun x hx ↦ by
      rcases hx with hx | hx
      · simp only [Pi.sub_apply, huρ x hx, sub_zero]
        exact (le_abs_self _).trans (hG x hx)
      · simp [hR x hx, huR x hx, hG₀])
  have h₂ := le_of_annularScalarOp_massless_eq_zero hw hρ hG₀ (hu.sub hv)
    (fun x hx ↦ (hu₂ x hx).sub (hv₂ x hx)) hD' (fun x hx ↦ by
      rcases hx with hx | hx
      · simp only [Pi.sub_apply, huρ x hx, zero_sub]
        exact (neg_le_abs _).trans (hG x hx)
      · simp [hR x hx, huR x hx, hG₀])
  intro x hx
  have h1 := h₁ x hx
  have h2 := h₂ x hx
  have h3 := hub x hx
  simp only [Pi.sub_apply] at h1 h2
  calc |v x| = |(v x - u x) + u x| := by ring_nf
    _ ≤ |v x - u x| + |u x| := abs_add_le _ _
    _ ≤ G + π ^ 2 / 3 * S := add_le_add (abs_le.mpr ⟨by linarith, h1⟩) h3

end GLSolvability
