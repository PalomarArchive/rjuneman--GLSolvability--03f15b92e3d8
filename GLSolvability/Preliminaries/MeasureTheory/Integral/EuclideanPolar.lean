/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import Mathlib.Analysis.SpecialFunctions.PolarCoord
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Integrals over the Euclidean plane in polar coordinates

Node M16 of `BLUEPRINT.md`. Mathlib's `integral_comp_polarCoord_symm` computes integrals over
`ℝ × ℝ` in polar coordinates. This file transports it to `EuclideanSpace ℝ (Fin 2)`, the plane of
the challenge statements, through the measure-preserving equivalences
`EuclideanSpace ℝ (Fin 2) ≃ (Fin 2 → ℝ) ≃ ℝ × ℝ`:
`∫ f = ∫_{(0, ∞) × (-π, π)} f(r cos θ, r sin θ) r d(r, θ)`,
with the matching integrability statement and the iterated form.

The point `(r cos θ, r sin θ)` is written `!₂[r * cos θ, r * sin θ]`, which is definitionally
`EuclideanSpace.polar r θ` (defined in
`GLSolvability/Preliminaries/Analysis/InnerProductSpace/LaplacianPolar.lean`).

## Main results

* `EuclideanSpace.integral_comp_polar`
* `EuclideanSpace.integrableOn_comp_polar_iff`
* `EuclideanSpace.integral_eq_integral_polar_iterated`
-/

@[expose] public section

open MeasureTheory Set Real

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private def prodToPlane : (ℝ × ℝ) ≃ᵐ EuclideanSpace ℝ (Fin 2) :=
  MeasurableEquiv.finTwoArrow.symm.trans (MeasurableEquiv.toLp 2 (Fin 2 → ℝ))

private theorem measurePreserving_prodToPlane : MeasurePreserving prodToPlane :=
  (PiLp.volume_preserving_toLp (Fin 2)).comp (volume_preserving_finTwoArrow ℝ).symm

private theorem prodToPlane_apply (p : ℝ × ℝ) : prodToPlane p = !₂[p.1, p.2] := rfl

/-- **Integration over the plane in polar coordinates** (blueprint M16):
`∫_{(0, ∞) × (-π, π)} r • f(r cos θ, r sin θ) d(r, θ) = ∫ f`. -/
theorem EuclideanSpace.integral_comp_polar (f : EuclideanSpace ℝ (Fin 2) → E) :
    ∫ p in Ioi (0 : ℝ) ×ˢ Ioo (-π) π, p.1 • f !₂[p.1 * cos p.2, p.1 * sin p.2] =
      ∫ x, f x := by
  have h := integral_comp_polarCoord_symm (f ∘ prodToPlane)
  simp only [polarCoord_target, Function.comp_apply, polarCoord_symm_apply, prodToPlane_apply]
    at h
  exact h.trans (measurePreserving_prodToPlane.integral_comp prodToPlane.measurableEmbedding f)

/-- **Integrability in polar coordinates** (blueprint M16): `f` is integrable on the plane if and
only if `(r, θ) ↦ r • f(r cos θ, r sin θ)` is integrable on `(0, ∞) × (-π, π)`. -/
theorem EuclideanSpace.integrableOn_comp_polar_iff (f : EuclideanSpace ℝ (Fin 2) → E) :
    IntegrableOn (fun p : ℝ × ℝ ↦ p.1 • f !₂[p.1 * cos p.2, p.1 * sin p.2])
        (Ioi (0 : ℝ) ×ˢ Ioo (-π) π) ↔ Integrable f := by
  let g := f ∘ prodToPlane
  have h := integrableOn_image_iff_integrableOn_abs_det_fderiv_smul volume
    polarCoord.open_target.measurableSet
    (fun p _ => (hasFDerivAt_polarCoord_symm p).hasFDerivWithinAt) polarCoord.symm.injOn g
  rw [OpenPartialHomeomorph.symm_image_target_eq_source] at h
  simp only [det_fderivPolarCoordSymm] at h
  have hpos : EqOn (fun p : ℝ × ℝ => |p.1| • g (polarCoord.symm p))
      (fun p => p.1 • g (polarCoord.symm p)) polarCoord.target := by
    intro p hp
    change |p.1| • g (polarCoord.symm p) = p.1 • g (polarCoord.symm p)
    rw [abs_of_pos (show 0 < p.1 from hp.1)]
  calc
    IntegrableOn (fun p : ℝ × ℝ => p.1 • f !₂[p.1 * cos p.2, p.1 * sin p.2])
        (Ioi (0 : ℝ) ×ˢ Ioo (-π) π) ↔
      IntegrableOn (fun p => p.1 • g (polarCoord.symm p)) polarCoord.target := by
      simp only [polarCoord_target, g, Function.comp_apply, polarCoord_symm_apply,
        prodToPlane_apply]
    _ ↔ IntegrableOn (fun p => |p.1| • g (polarCoord.symm p)) polarCoord.target :=
      (integrableOn_congr_fun hpos polarCoord.open_target.measurableSet).symm
    _ ↔ IntegrableOn g polarCoord.source := h.symm
    _ ↔ Integrable g := by
      rw [integrableOn_congr_set_ae polarCoord_source_ae_eq_univ, integrableOn_univ]
    _ ↔ Integrable f :=
      measurePreserving_prodToPlane.integrable_comp_emb prodToPlane.measurableEmbedding

/-- **Iterated integral in polar coordinates** (blueprint M16): for integrable `f`,
`∫ f = ∫_{r > 0} ∫_{-π < θ < π} r • f(r cos θ, r sin θ) dθ dr`. -/
theorem EuclideanSpace.integral_eq_integral_polar_iterated [CompleteSpace E]
    {f : EuclideanSpace ℝ (Fin 2) → E} (hf : Integrable f) :
    ∫ x, f x = ∫ r in Ioi (0 : ℝ), ∫ θ in Ioo (-π) π, r • f !₂[r * cos θ, r * sin θ] := by
  have hi := (integrableOn_comp_polar_iff f).mpr hf
  rw [← integral_comp_polar f, Measure.volume_eq_prod, ← Measure.prod_restrict]
  rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict] at hi
  exact integral_prod _ hi
