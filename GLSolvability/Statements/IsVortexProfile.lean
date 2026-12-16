/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import Mathlib

/-!
# The radial profile of the degree-one vortex

**Frozen.** `GLSolvability.IsVortexProfile` is a verbatim copy of `GLChallenge.IsVortexProfile` from
`Challenge.lean` (frozen by the author on 12 Dec 2026), under the library's namespace. The library
is stated in terms of this copy. `Solution.lean` repeats `Challenge.lean` verbatim and closes its
theorems from the library, which typechecks because the two definitions unfold to the same term. Do
not edit; CI compares it with the original (`scripts/check_statements.sh`).
-/

@[expose] public section

open MeasureTheory Filter Set
open scoped ENNReal NNReal Topology ComplexConjugate InnerProductSpace Laplacian

set_option autoImplicit false

noncomputable section

namespace GLSolvability

/-- The plane, `EuclideanSpace ℝ (Fin 2)` (item (i) of Section 1 of the note). -/
local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

/-- The radial profile (Definition 2.1 of the note): `w` is continuous on `[0, ∞)`, `C²` on
`(0, ∞)`, and satisfies (1.3) of the paper,
`w''(r) + (1/r) w'(r) - (1/r²) w(r) + (1 - w(r)²) w(r) = 0` for `r > 0`, `w(0) = 0` and
`w(r) → 1` as `r → ∞`.

Continuity on `[0, ∞)` constrains only the restriction of `w` to `[0, ∞)`; at `0` it is
continuity from the right. The derivatives are Mathlib's `deriv`, which at `r > 0`, where `w` is
`C²`, are the ordinary first and second derivatives. -/
structure IsVortexProfile (w : ℝ → ℝ) : Prop where
  continuousOn : ContinuousOn w (Ici 0)
  contDiffOn : ContDiffOn ℝ 2 w (Ioi 0)
  ode : ∀ r : ℝ, 0 < r →
    deriv (deriv w) r + (1 / r) * deriv w r - (1 / r ^ 2) * w r + (1 - w r ^ 2) * w r = 0
  apply_zero : w 0 = 0
  tendsto_atTop : Tendsto w atTop (𝓝 1)

end GLSolvability

end
