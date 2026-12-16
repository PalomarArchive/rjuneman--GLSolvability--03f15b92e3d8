/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Derivatives of tail and head integrals on the real line

The fundamental theorem of calculus for the integrals `ρ ↦ ∫_ρ^∞ f` and `ρ ↦ ∫_{(a, ρ]} f`, at a
point `r > a` where `f` is continuous. These are the one-dimensional layers of the Green operators
used throughout `BLUEPRINT.md` (modes `0`, `1` and `k ≥ 2`).

## Main results

* `hasDerivAt_integral_Ioi`: the tail integral has derivative `−f r`.
* `hasDerivAt_integral_Ioc`: the head integral has derivative `f r`.
-/

@[expose] public section

open Set MeasureTheory Filter Topology

/-- The tail integral `ρ ↦ ∫_ρ^∞ f` has derivative `−f r` at every `r > a`, for `f` integrable and
continuous on `(a, ∞)`. -/
theorem hasDerivAt_integral_Ioi {f : ℝ → ℝ} {a r : ℝ} (hf : IntegrableOn f (Ioi a))
    (hc : ContinuousOn f (Ioi a)) (har : a < r) :
    HasDerivAt (fun ρ ↦ ∫ s in Ioi ρ, f s) (-f r) r := by
  have hii : IntervalIntegrable f volume a r :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le har.le).2 (hf.mono_set Ioc_subset_Ioi_self)
  refine ((intervalIntegral.integral_hasDerivAt_right hii
    (hc.stronglyMeasurableAtFilter isOpen_Ioi r har) (hc.continuousAt (Ioi_mem_nhds har))).const_sub
    (∫ s in Ioi a, f s)).congr_of_eventuallyEq ?_
  filter_upwards [Ioi_mem_nhds har] with ρ hρ
  rw [← intervalIntegral.integral_Ioi_sub_Ioi hf (le_of_lt hρ), sub_sub_cancel]

/-- The head integral `ρ ↦ ∫_{(a, ρ]} f` has derivative `f r` at `r > a`, for `f` integrable on
`(a, r]` and continuous on `(a, ∞)`. -/
theorem hasDerivAt_integral_Ioc {f : ℝ → ℝ} {a r : ℝ} (har : a < r)
    (hf : IntegrableOn f (Ioc a r)) (hc : ContinuousOn f (Ioi a)) :
    HasDerivAt (fun ρ ↦ ∫ s in Ioc a ρ, f s) (f r) r := by
  refine (intervalIntegral.integral_hasDerivAt_right
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le har.le).2 hf)
    (hc.stronglyMeasurableAtFilter isOpen_Ioi r har)
    (hc.continuousAt (Ioi_mem_nhds har))).congr_of_eventuallyEq ?_
  filter_upwards [Ioi_mem_nhds har] with ρ hρ
  rw [intervalIntegral.integral_of_le (le_of_lt hρ)]
