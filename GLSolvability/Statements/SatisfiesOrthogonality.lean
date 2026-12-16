/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GLSolvability.Statements.Vortex

/-!
# The orthogonality conditions (1.12)

**Frozen.** `GLSolvability.SatisfiesOrthogonality` is a verbatim copy of
`GLChallenge.SatisfiesOrthogonality` from `Challenge.lean` (frozen by the author on 12 Dec 2026),
under the library's namespace. The library is stated in terms of this copy. `Solution.lean` repeats
`Challenge.lean` verbatim and closes its theorems from the library, which typechecks because the two
definitions unfold to the same term. Do not edit; CI compares it with the original
(`scripts/check_statements.sh`).
-/

@[expose] public section

open MeasureTheory Filter Set
open scoped ENNReal NNReal Topology ComplexConjugate InnerProductSpace Laplacian

set_option autoImplicit false

noncomputable section

namespace GLSolvability

/-- The plane, `EuclideanSpace ℝ (Fin 2)` (item (i) of Section 1 of the note). -/
local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

/-- The orthogonality conditions (1.12) (Definition 3.3 of the note): for `j = 1, 2` the function
`Re(h ∂_{x_j}W̄) = ⟪h, ∂_{x_j} W⟫_ℝ` is integrable on `ℝ²` (with Lebesgue measure) and
`⟨h, ∂_{x_j} W⟩ = ∫_{ℝ²} Re(h ∂_{x_j}W̄) dx = 0`. Integrability is stated separately because the
integral of a non-integrable function is `0` in Mathlib. Integrability of `h ∂_{x_j}W̄` itself is
not required: when `‖h‖_** < ∞` its imaginary part can decay only like `|x|⁻¹` at infinity.
No condition `⟨h, iW⟩ = 0` is imposed. -/
def SatisfiesOrthogonality (w : ℝ → ℝ) (h : ℝ² → ℂ) : Prop :=
  ∀ j : Fin 2,
    let integrand (x : ℝ²) : ℝ :=
      ⟪h x, fderiv ℝ (vortex w) x (EuclideanSpace.single j 1)⟫_ℝ
    Integrable integrand ∧ (∫ x, integrand x) = 0

end GLSolvability

end
