/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import Mathlib
public import GLSolvability

/-!
# The degree-one vortex and solvability of the linearised Ginzburg–Landau equation

This file states Theorem V, Corollary V′, Theorem A and Theorem B of
`notes/informal-statements.tex` ("the note") using only Mathlib, and the nondegeneracy of the
vortex, (A1) of the note (the inclusion of the bounded kernel of `L_W` in the span of `iW`,
`∂_{x₁}W`, `∂_{x₂}W`). Theorems A and B are Theorem 1.1 and Remark 1.2 of

> M. del Pino, R. Juneman, M. Musso, *Solvability for the Ginzburg-Landau equation
> linearized at the degree-one vortex*, J. Funct. Anal. 289 (2025) 111105.

## Conventions

* The coordinates `x₁, x₂` of the note are `x 0, x 1`, so the note's `∂_{x_{j+1}}` is
  `fderiv ℝ f x (EuclideanSpace.single j 1)` for `j : Fin 2`.
* The profile `w` is a function `ℝ → ℝ`. Its values at negative arguments are unconstrained, and
  every definition depends on `w` only through its values on `[0, ∞)`.
* Where a function is not differentiable, `fderiv` is `0`; where it is not twice differentiable,
  `Δ` takes the junk value of `iteratedFDeriv`. Both are only applied here to smooth or `C²`
  functions.
* Quantities with values in `[0, ∞]` are in `ℝ≥0∞`, with `‖·‖ₑ` the norm in `ℝ≥0∞`; constants
  are in `ℝ≥0`.
-/

@[expose] public section

open MeasureTheory Filter Set
open scoped ENNReal NNReal Topology ComplexConjugate InnerProductSpace Laplacian

set_option autoImplicit false

noncomputable section

namespace GLChallenge

/-- The plane, `EuclideanSpace ℝ (Fin 2)` (item (i) of Section 1 of the note). -/
local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

/-! ## Section 1: Setting and notation

Items (i)–(iv) of Section 1 of the note use Mathlib directly: `EuclideanSpace ℝ (Fin 2)`, the
Laplacian `Δ`, the real inner product `⟪·, ·⟫_ℝ` on `ℂ` for `Re(u v̄)`, and `ContDiff ℝ 2`. Only
item (v) needs a definition. -/

/--The condition for h to be locally Hölder continuous on ℝ² -/
def LocallyHolder (h : ℝ² → ℂ) : Prop :=
  ∃ β : ℝ≥0, 0 < β ∧ β < 1 ∧ ∀ K : Set ℝ², IsCompact K → ∃ C : ℝ≥0, HolderOnWith C β h K

/-! ## Section 2: The vortex and the linearised operator -/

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

/-- The structure `IsVortexProfile` above and the library's copy `GLSolvability.IsVortexProfile` are
equivalent, field by field (blueprint X6). -/
theorem isVortexProfile_iff_library (w : ℝ → ℝ) :
    IsVortexProfile w ↔ GLSolvability.IsVortexProfile w :=
  ⟨fun h ↦ ⟨h.1, h.2, h.3, h.4, h.5⟩, fun h ↦ ⟨h.1, h.2, h.3, h.4, h.5⟩⟩

/-- **Theorem V** of the note (existence and uniqueness of the degree-one radial profile): there
is a function `w` with `IsVortexProfile w`, and any two such functions agree on `[0, ∞)`.
Since profiles are encoded as functions on `ℝ`, uniqueness is equality on `[0, ∞)`, as the note
specifies. -/
theorem isVortexProfile_exists_unique :
    (∃ w : ℝ → ℝ, IsVortexProfile w) ∧
      ∀ w₁ w₂ : ℝ → ℝ, IsVortexProfile w₁ → IsVortexProfile w₂ →
        ∀ r : ℝ, 0 ≤ r → w₁ r = w₂ r := by
  obtain ⟨⟨w, hw⟩, huniq⟩ := GLSolvability.theoremV
  exact ⟨⟨w, (isVortexProfile_iff_library w).2 hw⟩, fun w₁ w₂ h₁ h₂ ↦
    huniq w₁ w₂ ((isVortexProfile_iff_library w₁).1 h₁) ((isVortexProfile_iff_library w₂).1 h₂)⟩

open Classical in
/-- The degree-one vortex (Definition 2.2 of the note): `W(0) = 0` and
`W(x) = w(|x|) (x₁ + i x₂) / |x|` for `x ≠ 0`, that is `W = w(r) e^{iθ}`. -/
def vortex (w : ℝ → ℝ) (x : ℝ²) : ℂ :=
  if x = 0 then 0
  else (w ‖x‖ : ℂ) * ((x 0 : ℂ) + (x 1 : ℂ) * Complex.I) / (‖x‖ : ℂ)

/-- **Corollary V′** of the note (the vortex vanishes only at the origin): if `IsVortexProfile w`,
then `w(r) > 0` for every `r > 0`, and `W(x) ≠ 0` for every `x ≠ 0`. -/
theorem IsVortexProfile.pos_and_vortex_ne_zero {w : ℝ → ℝ} (hw : IsVortexProfile w) :
    (∀ r : ℝ, 0 < r → 0 < w r) ∧ ∀ x : ℝ², x ≠ 0 → vortex w x ≠ 0 := by
  exact GLSolvability.corollaryV ((isVortexProfile_iff_library w).1 hw)

/-- The linearised operator (Definition 2.3 of the note, (1.5) of the paper):
`L_W[φ] = Δφ + (1 - |W|²) φ - 2 Re(W̄ φ) W`, with Mathlib's Laplacian `Δ` and
`Re(W̄ φ) = ⟪W, φ⟫_ℝ`. It is used only for `φ ∈ C²(ℝ²)`. -/
def linearizedOp (w : ℝ → ℝ) (φ : ℝ² → ℂ) (x : ℝ²) : ℂ :=
  Δ φ x + ((1 - ‖vortex w x‖ ^ 2 : ℝ) : ℂ) * φ x
    - 2 * (⟪vortex w x, φ x⟫_ℝ : ℂ) * vortex w x

/-! ## Section 3: Norms and orthogonality -/

/-- The quotient `ψ = φ / (iW)` (Definition 3.1 of the note). For `φ` it gives `ψ₁ = Re ψ` and
`ψ₂ = Im ψ`; for `h` it gives `h₁ + i h₂ = h / (iW)`. It is defined at every point, with
`ψ(0) = 0` by Lean's convention `x / 0 = 0`; this value is never used, since every statement
involving `ψ` restricts to `x ≠ 0`, where `W(x) ≠ 0` by Corollary V′. -/
def psi (w : ℝ → ℝ) (φ : ℝ² → ℂ) (x : ℝ²) : ℂ :=
  φ x / (Complex.I * vortex w x)

/-- The norm `‖φ‖_*` of (1.15) (Definition 3.2 of the note), with values in `[0, ∞]`:
`sup_{0 < |x| ≤ 2} |ψ(x)| + sup_{|x| ≥ 2} (log |x|)⁻² |ψ₁(x)| + sup_{|x| ≥ 2} |ψ₂(x)|`. -/
def normStar (w : ℝ → ℝ) (φ : ℝ² → ℂ) : ℝ≥0∞ :=
  (⨆ (x : ℝ²) (_ : 0 < ‖x‖ ∧ ‖x‖ ≤ 2), ‖psi w φ x‖ₑ)
    + (⨆ (x : ℝ²) (_ : 2 ≤ ‖x‖), ENNReal.ofReal (|(psi w φ x).re| / Real.log ‖x‖ ^ 2))
    + (⨆ (x : ℝ²) (_ : 2 ≤ ‖x‖), ‖(psi w φ x).im‖ₑ)

/-- The norm `‖h‖_**` of (1.16) (Definition 3.2 of the note), with values in `[0, ∞]`:
`sup_{|x| ≤ 2} |h(x)| + sup_{|x| ≥ 2} |x|² |h₁(x)| + sup_{|x| ≥ 2} |h₂(x)|`. The first supremum
includes the origin and uses `h` itself. -/
def normStarStar (w : ℝ → ℝ) (h : ℝ² → ℂ) : ℝ≥0∞ :=
  (⨆ (x : ℝ²) (_ : ‖x‖ ≤ 2), ‖h x‖ₑ)
    + (⨆ (x : ℝ²) (_ : 2 ≤ ‖x‖), ENNReal.ofReal (‖x‖ ^ 2 * |(psi w h x).re|))
    + (⨆ (x : ℝ²) (_ : 2 ≤ ‖x‖), ‖(psi w h x).im‖ₑ)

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

/-! ## Section 4: Solvability statements -/

/-- **Theorem A** of the note (Theorem 1.1 of the paper). For every `w` with
`IsVortexProfile w` there is a constant `C > 0` such that for every locally Hölder continuous
`h : ℝ² → ℂ` with `‖h‖_** < ∞` that satisfies the orthogonality conditions, there exists
`φ ∈ C²(ℝ²)` with `L_W[φ] = h` on `ℝ²` and `‖φ‖_* ≤ C ‖h‖_**` (1.17). -/
theorem exists_solution_of_orthogonal (w : ℝ → ℝ) (hw : IsVortexProfile w) :
    ∃ C : ℝ≥0, 0 < C ∧ ∀ h : ℝ² → ℂ, LocallyHolder h → normStarStar w h < ⊤ →
      SatisfiesOrthogonality w h →
      ∃ φ : ℝ² → ℂ, ContDiff ℝ 2 φ ∧ (∀ x, linearizedOp w φ x = h x) ∧
        normStar w φ ≤ C * normStarStar w h := by
  exact GLSolvability.theoremA w ((isVortexProfile_iff_library w).1 hw)

/-- **Theorem B** of the note (Remark 1.2 of the paper, with a bound near the origin). For every
`w` with `IsVortexProfile w` there is a constant `C > 0` such that for every locally Hölder
continuous `h : ℝ² → ℂ` with `‖h‖_** < ∞` there exists `φ ∈ C²(ℝ²)` with `L_W[φ] = h` on `ℝ²`,
`sup_{0 < |x| ≤ 2} |ψ(x)| ≤ C ‖h‖_**`, and, for `|x| ≥ 2`, `|ψ₁(x)| ≤ C |x| ‖h‖_**` and
`|ψ₂(x)| ≤ C ‖h‖_**` (1.18). -/
theorem exists_solution (w : ℝ → ℝ) (hw : IsVortexProfile w) :
    ∃ C : ℝ≥0, 0 < C ∧ ∀ h : ℝ² → ℂ, LocallyHolder h → normStarStar w h < ⊤ →
      ∃ φ : ℝ² → ℂ, ContDiff ℝ 2 φ ∧ (∀ x, linearizedOp w φ x = h x) ∧
        (⨆ (x : ℝ²) (_ : 0 < ‖x‖ ∧ ‖x‖ ≤ 2), ‖psi w φ x‖ₑ) ≤ C * normStarStar w h ∧
        ∀ x : ℝ², 2 ≤ ‖x‖ →
          ‖(psi w φ x).re‖ₑ ≤ C * ‖x‖ₑ * normStarStar w h ∧
          ‖(psi w φ x).im‖ₑ ≤ C * normStarStar w h := by
  exact GLSolvability.theoremB w ((isVortexProfile_iff_library w).1 hw)

/-! ## Section 5: Nondegeneracy -/

/-- **Nondegeneracy** of the degree-one vortex ((A1) of the note; Pacard–Rivière [14, Theorem 3.2]
in the paper), the inclusion of the bounded kernel in the span. For every `w` with
`IsVortexProfile w`, every bounded `φ ∈ C²(ℝ²)` with `L_W[φ] = 0` on `ℝ²` is a real linear
combination of `iW`, `∂_{x₁}W` and `∂_{x₂}W`: there are `a, b, c ∈ ℝ` with
`φ = a iW + b ∂_{x₁}W + c ∂_{x₂}W` on `ℝ²`. -/
theorem exists_eq_of_linearizedOp_eq_zero (w : ℝ → ℝ) (hw : IsVortexProfile w) (φ : ℝ² → ℂ)
    (hφ : ContDiff ℝ 2 φ) (hbdd : ∃ M : ℝ, ∀ x, ‖φ x‖ ≤ M)
    (hL : ∀ x, linearizedOp w φ x = 0) :
    ∃ a b c : ℝ, ∀ x, φ x = (a : ℂ) * (Complex.I * vortex w x)
      + (b : ℂ) * fderiv ℝ (vortex w) x (EuclideanSpace.single 0 1)
      + (c : ℂ) * fderiv ℝ (vortex w) x (EuclideanSpace.single 1 1) := by
  exact GLSolvability.nondegeneracy w ((isVortexProfile_iff_library w).1 hw) φ hφ hbdd hL

end GLChallenge

end
