/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
import GLSolvability.Infra.ModeSystem.Basic
import GLSolvability.Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Lagrange pairing and variation of parameters

Node K4 of `BLUEPRINT.md`. With `p = w² r`, the mode system reads `(p u')' = p f + (p/r²) M u` with
`M = M_{k,σ}(w²r²)` symmetric. The Lagrange pairing `ω(u, v) = p (u·v' − u'·v)` of two solutions
has derivative `p (u·g − f·v)`, so it is constant on homogeneous solutions, and it is
nondegenerate. If four homogeneous solutions are normalised by `ω(z₀, z₁) = ω(z₂, z₃) = −1` and
`ω(zᵢ, zⱼ) = 0` for the cross pairs, then
`u = a₁ z₀ − a₀ z₁ + a₃ z₂ − a₂ z₃`, with `aᵢ' = p f·zᵢ` (any antiderivatives), solves the
inhomogeneous system, and every solution is `u` plus a combination of the `zᵢ`. This replaces the
Cramer's-rule computation in Proposition 3.8 of the paper.

## Main definitions

* `GLSolvability.lagrangePairing`: `ω(u, v)(r) = w(r)² r (u·v' − u'·v)`.
* `GLSolvability.IsSymplecticBasis`: the normalisation of four solutions at a point.
* `GLSolvability.variationOfParameters`: `a₁ z₀ − a₀ z₁ + a₃ z₂ − a₂ z₃`.

## Main results

* `GLSolvability.IsModeSolution.hasDerivAt_lagrangePairing`
* `GLSolvability.IsVortexProfile.lagrangePairing_eq`
* `GLSolvability.IsVortexProfile.isModeSolution_variationOfParameters`
* `GLSolvability.IsVortexProfile.exists_eqOn_variationOfParameters_add`
* `GLSolvability.IsVortexProfile.lagrangePairing_eq_of_tendsto`,
  `GLSolvability.isSymplecticBasis_smul` (for T6 and H5)
-/

open Set Filter Topology

namespace GLSolvability

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

variable {w : ℝ → ℝ} {k : ℕ} {σ : ℝ} {I : Set ℝ}

/-- The Lagrange pairing `ω(u, v)(r) = p(r) (u·v' − u'·v)`, `p = w² r`, of two solutions with
derivatives `u'`, `v'` (blueprint K4). -/
noncomputable def lagrangePairing (w : ℝ → ℝ) (u u' v v' : ℝ → ℝ²) (r : ℝ) : ℝ :=
  w r ^ 2 * r * (inner ℝ (u r) (v' r) - inner ℝ (u' r) (v r))

/-- Four homogeneous solutions `z i` (derivatives `z' i`) are a *symplectic basis* at `r₀` when
`ω(z₀, z₁) = ω(z₂, z₃) = −1` and `ω(zᵢ, zⱼ) = 0` for `i ∈ {0, 1}`, `j ∈ {2, 3}` (blueprint K4). -/
def IsSymplecticBasis (w : ℝ → ℝ) (z z' : Fin 4 → ℝ → ℝ²) (r₀ : ℝ) : Prop :=
  lagrangePairing w (z 0) (z' 0) (z 1) (z' 1) r₀ = -1 ∧
    lagrangePairing w (z 2) (z' 2) (z 3) (z' 3) r₀ = -1 ∧
    lagrangePairing w (z 0) (z' 0) (z 2) (z' 2) r₀ = 0 ∧
    lagrangePairing w (z 0) (z' 0) (z 3) (z' 3) r₀ = 0 ∧
    lagrangePairing w (z 1) (z' 1) (z 2) (z' 2) r₀ = 0 ∧
    lagrangePairing w (z 1) (z' 1) (z 3) (z' 3) r₀ = 0

/-- The variation-of-parameters combination `a₁ z₀ − a₀ z₁ + a₃ z₂ − a₂ z₃` (blueprint K4). Applied
to the derivatives `z'` it gives the derivative of the solution. -/
noncomputable def variationOfParameters (z : Fin 4 → ℝ → ℝ²) (a : Fin 4 → ℝ → ℝ) (r : ℝ) : ℝ² :=
  a 1 r • z 0 r - a 0 r • z 1 r + a 3 r • z 2 r - a 2 r • z 3 r

/-- `ω` is antisymmetric. -/
theorem lagrangePairing_comm (w : ℝ → ℝ) (u u' v v' : ℝ → ℝ²) (r : ℝ) :
    lagrangePairing w v v' u u' r = -lagrangePairing w u u' v v' r := by
  simp only [lagrangePairing, real_inner_comm (u r), real_inner_comm (u' r)]
  ring

/-- `ω(u, u) = 0`. -/
theorem lagrangePairing_self (w : ℝ → ℝ) (u u' : ℝ → ℝ²) (r : ℝ) :
    lagrangePairing w u u' u u' r = 0 := by
  simp only [lagrangePairing, real_inner_comm (u r), sub_self, mul_zero]

/-- `ω` is homogeneous in its first argument. -/
theorem lagrangePairing_smul_left (w : ℝ → ℝ) (c : ℝ) (u u' v v' : ℝ → ℝ²) (r : ℝ) :
    lagrangePairing w (c • u) (c • u') v v' r = c * lagrangePairing w u u' v v' r := by
  simp only [lagrangePairing, Pi.smul_apply, real_inner_smul_left]
  ring

/-- `ω` is homogeneous in its second argument. -/
theorem lagrangePairing_smul_right (w : ℝ → ℝ) (c : ℝ) (u u' v v' : ℝ → ℝ²) (r : ℝ) :
    lagrangePairing w u u' (c • v) (c • v') r = c * lagrangePairing w u u' v v' r := by
  simp only [lagrangePairing, Pi.smul_apply, real_inner_smul_right]
  ring

/-- `ω` is additive in its first argument. -/
theorem lagrangePairing_sum_left (w : ℝ → ℝ) {ι : Type*} (s : Finset ι) (c : ι → ℝ)
    (z z' : ι → ℝ → ℝ²) (v v' : ℝ → ℝ²) (r : ℝ) :
    lagrangePairing w (∑ i ∈ s, c i • z i) (∑ i ∈ s, c i • z' i) v v' r =
      ∑ i ∈ s, c i * lagrangePairing w (z i) (z' i) v v' r := by
  simp only [lagrangePairing, Finset.sum_apply, Pi.smul_apply, sum_inner, real_inner_smul_left,
    ← Finset.sum_sub_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  ring

/-- `ω` is additive in its second argument. -/
theorem lagrangePairing_sum_right (w : ℝ → ℝ) {ι : Type*} (s : Finset ι) (c : ι → ℝ)
    (z z' : ι → ℝ → ℝ²) (u u' : ℝ → ℝ²) (r : ℝ) :
    lagrangePairing w u u' (∑ i ∈ s, c i • z i) (∑ i ∈ s, c i • z' i) r =
      ∑ i ∈ s, c i * lagrangePairing w u u' (z i) (z' i) r := by
  rw [lagrangePairing_comm, lagrangePairing_sum_left, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [lagrangePairing_comm]
  ring

/-- `M_{k,σ}` is symmetric. -/
theorem inner_modeCoupling_comm (k : ℕ) (σ m : ℝ) (u v : ℝ²) :
    inner ℝ (modeCoupling k σ m u) v = inner ℝ u (modeCoupling k σ m v) := by
  simp only [modeCoupling_apply, PiLp.inner_apply, Fin.sum_univ_two, RCLike.inner_apply,
    conj_trivial]
  simp
  ring

/-- **Derivative of the Lagrange pairing** (blueprint K4): for solutions `u` of `Q u = f` and `v`
of `Q v = g` on `I ⊆ (0, ∞)`, `ω(u, v)' = p (u·g − f·v)`. -/
theorem IsModeSolution.hasDerivAt_lagrangePairing (hw : IsVortexProfile w) (hI₀ : I ⊆ Ioi 0)
    {f g u u' v v' : ℝ → ℝ²} (hu : IsModeSolution w k σ I f u u')
    (hv : IsModeSolution w k σ I g v v') {r : ℝ} (hr : r ∈ I) :
    HasDerivAt (lagrangePairing w u u' v v')
      (w r ^ 2 * r * (inner ℝ (u r) (g r) - inner ℝ (f r) (v r))) r := by
  have h1 := (hu r hr).1.inner ℝ (hv.hasDerivAt_weight_smul hw hI₀ hr)
  have h2 := (hu.hasDerivAt_weight_smul hw hI₀ hr).inner ℝ (hv r hr).1
  have he : lagrangePairing w u u' v v' =
      fun s ↦ inner ℝ (u s) ((w s ^ 2 * s) • v' s) - inner ℝ ((w s ^ 2 * s) • u' s) (v s) := by
    funext s
    simp only [lagrangePairing, real_inner_smul_left, real_inner_smul_right]
    ring
  rw [he]
  refine (h1.sub h2).congr_deriv ?_
  simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
    inner_modeCoupling_comm]
  ring

/-- **The pairing is constant** on homogeneous solutions (blueprint K4). -/
theorem IsVortexProfile.lagrangePairing_eq (hw : IsVortexProfile w) (hI : IsOpen I)
    (hIc : I.OrdConnected) (hI₀ : I ⊆ Ioi 0) {u u' v v' : ℝ → ℝ²}
    (hu : IsModeSolution w k σ I 0 u u') (hv : IsModeSolution w k σ I 0 v v') {r s : ℝ}
    (hr : r ∈ I) (hs : s ∈ I) :
    lagrangePairing w u u' v v' r = lagrangePairing w u u' v v' s := by
  have hd : ∀ t ∈ I, HasDerivAt (lagrangePairing w u u' v v') 0 t := fun t ht ↦ by
    simpa using IsModeSolution.hasDerivAt_lagrangePairing hw hI₀ hu hv ht
  exact hI.is_const_of_deriv_eq_zero hIc.isPreconnected
    (fun t ht ↦ (hd t ht).differentiableAt.differentiableWithinAt)
    (fun t ht ↦ (hd t ht).deriv) hr hs

/-- **The pairing is nondegenerate** (blueprint K4): a homogeneous solution pairing to zero at one
point with every homogeneous solution vanishes, with its derivative. -/
theorem IsVortexProfile.eqOn_zero_of_lagrangePairing (hw : IsVortexProfile w) (hI : IsOpen I)
    (hIc : I.OrdConnected) (hI₀ : I ⊆ Ioi 0) {u u' : ℝ → ℝ²}
    (hu : IsModeSolution w k σ I 0 u u') {r₀ : ℝ} (hr₀ : r₀ ∈ I)
    (h : ∀ v v' : ℝ → ℝ², IsModeSolution w k σ I 0 v v' → lagrangePairing w u u' v v' r₀ = 0) :
    EqOn u 0 I ∧ EqOn u' 0 I := by
  have hp : 0 < w r₀ ^ 2 * r₀ := mul_pos (pow_pos (hw.pos (hI₀ hr₀)) 2) (hI₀ hr₀)
  obtain ⟨v, v', hv₀, hv₁, hv⟩ := hw.exists_isModeSolution k σ hI hIc hI₀ (f := 0)
    continuousOn_const hr₀ 0 (u r₀)
  obtain ⟨y, y', hy₀, hy₁, hy⟩ := hw.exists_isModeSolution k σ hI hIc hI₀ (f := 0)
    continuousOn_const hr₀ (u' r₀) 0
  have h1 := h v v' hv
  have h2 := h y y' hy
  simp only [lagrangePairing, hv₀, hv₁, hy₀, hy₁, inner_zero_right, sub_zero, zero_sub,
    mul_eq_zero, hp.ne', false_or, neg_eq_zero, inner_self_eq_zero] at h1 h2
  exact IsVortexProfile.isModeSolution_unique hw hI hIc hI₀ hu IsModeSolution.zero hr₀ h1 h2

private theorem isModeSolution_sum {ι : Type*} (s : Finset ι) (c : ι → ℝ) {z z' : ι → ℝ → ℝ²}
    (hz : ∀ i, IsModeSolution w k σ I 0 (z i) (z' i)) :
    IsModeSolution w k σ I 0 (∑ i ∈ s, c i • z i) (∑ i ∈ s, c i • z' i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact (IsModeSolution.zero : IsModeSolution w k σ I 0 0 0)
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    simpa using ((hz i).smul (c i)).add ih

private theorem IsSymplecticBasis.pairing {z z' : Fin 4 → ℝ → ℝ²} {r₀ : ℝ}
    (hb : IsSymplecticBasis w z z' r₀) (i j : Fin 4) :
    lagrangePairing w (z i) (z' i) (z j) (z' j) r₀ =
      !![0, -1, 0, 0; 1, 0, 0, 0; 0, 0, 0, -1; 0, 0, 1, 0] i j := by
  obtain ⟨h01, h23, h02, h03, h12, h13⟩ := hb
  fin_cases i <;> fin_cases j <;>
    simp [lagrangePairing_self, h01, h23, h02, h03, h12, h13,
      lagrangePairing_comm w (z 0), lagrangePairing_comm w (z 1), lagrangePairing_comm w (z 2)]

private theorem IsSymplecticBasis.coeff {z z' : Fin 4 → ℝ → ℝ²} {r₀ : ℝ}
    (hb : IsSymplecticBasis w z z' r₀) (c : Fin 4 → ℝ) :
    lagrangePairing w (∑ i, c i • z i) (∑ i, c i • z' i) (z 1) (z' 1) r₀ = -c 0 ∧
      lagrangePairing w (∑ i, c i • z i) (∑ i, c i • z' i) (z 0) (z' 0) r₀ = c 1 ∧
      lagrangePairing w (∑ i, c i • z i) (∑ i, c i • z' i) (z 3) (z' 3) r₀ = -c 2 ∧
      lagrangePairing w (∑ i, c i • z i) (∑ i, c i • z' i) (z 2) (z' 2) r₀ = c 3 := by
  rw [lagrangePairing_sum_left, lagrangePairing_sum_left, lagrangePairing_sum_left,
    lagrangePairing_sum_left]
  simp [Fin.sum_univ_four, hb.pairing]

/-- **A symplectic basis is independent** (blueprint K4). -/
theorem IsSymplecticBasis.eq_zero_of_eqOn (hI : IsOpen I) {z z' : Fin 4 → ℝ → ℝ²}
    (hz : ∀ i, IsModeSolution w k σ I 0 (z i) (z' i)) {r₀ : ℝ} (hr₀ : r₀ ∈ I)
    (hb : IsSymplecticBasis w z z' r₀) {c : Fin 4 → ℝ} (hc : EqOn (∑ i, c i • z i) 0 I) :
    c = 0 := by
  have hS := (isModeSolution_sum Finset.univ c hz r₀ hr₀).1
  have hev : (∑ i, c i • z i) =ᶠ[𝓝 r₀] fun _ ↦ 0 :=
    Filter.eventually_of_mem (hI.mem_nhds hr₀) hc
  have hS' : (∑ i, c i • z' i) r₀ = 0 :=
    hS.unique ((hasDerivAt_const r₀ 0).congr_of_eventuallyEq hev)
  have hS0 : (∑ i, c i • z i) r₀ = 0 := hc hr₀
  have hj (j : Fin 4) :
      lagrangePairing w (∑ i, c i • z i) (∑ i, c i • z' i) (z j) (z' j) r₀ = 0 := by
    simp only [lagrangePairing, hS', hS0, inner_zero_left, sub_zero, mul_zero]
  obtain ⟨h0, h1, h2, h3⟩ := hb.coeff c
  rw [hj] at h0 h1 h2 h3
  funext i
  fin_cases i <;> simp <;> linarith

private theorem IsVortexProfile.variationOfParameters_inner (hw : IsVortexProfile w) (hI : IsOpen I)
    (hIc : I.OrdConnected) (hI₀ : I ⊆ Ioi 0) {z z' : Fin 4 → ℝ → ℝ²}
    (hz : ∀ i, IsModeSolution w k σ I 0 (z i) (z' i)) {r₀ : ℝ} (hr₀ : r₀ ∈ I)
    (hb : IsSymplecticBasis w z z' r₀) {r : ℝ} (hr : r ∈ I) (e : ℝ²) :
    variationOfParameters z (fun i _ ↦ inner ℝ e (z i r)) r = 0 ∧
      (w r ^ 2 * r) • variationOfParameters z' (fun i _ ↦ inner ℝ e (z i r)) r = e := by
  have hp : 0 < w r ^ 2 * r := mul_pos (pow_pos (hw.pos (hI₀ hr)) 2) (hI₀ hr)
  obtain ⟨y, y', hy₀, hy₁, hy⟩ := hw.exists_isModeSolution k σ hI hIc hI₀ (f := 0)
    continuousOn_const hr 0 ((w r ^ 2 * r)⁻¹ • e)
  obtain ⟨c, hc, hc'⟩ := hw.exists_eqOn_sum_of_isModeSolution hI hIc hI₀ hz
    (fun _ hc ↦ IsSymplecticBasis.eq_zero_of_eqOn hI hz hr₀ hb hc) hy
  -- the pairing of `y` with `z j` at `r`, computed from the data of `y`
  have hy_r (j : Fin 4) : lagrangePairing w y y' (z j) (z' j) r = -inner ℝ e (z j r) := by
    have hw0 : w r ≠ 0 := (hw.pos (hI₀ hr)).ne'
    have hr0 : r ≠ 0 := (hI₀ hr).ne'
    simp only [lagrangePairing, hy₀, hy₁, inner_zero_left, zero_sub, real_inner_smul_left]
    field_simp
  -- and from the expansion, transported to `r₀`
  have hy_r₀ (j : Fin 4) : lagrangePairing w y y' (z j) (z' j) r =
      lagrangePairing w (∑ i, c i • z i) (∑ i, c i • z' i) (z j) (z' j) r₀ := by
    rw [← IsVortexProfile.lagrangePairing_eq hw hI hIc hI₀ (isModeSolution_sum Finset.univ c hz)
      (hz j) hr hr₀]
    simp only [lagrangePairing, hc hr, hc' hr]
  obtain ⟨h0, h1, h2, h3⟩ := hb.coeff c
  rw [← hy_r₀, hy_r] at h0 h1 h2 h3
  have hyr := hc hr
  have hyr' := hc' hr
  simp only [Finset.sum_apply, Pi.smul_apply, Fin.sum_univ_four, hy₀, hy₁] at hyr hyr'
  constructor
  · rw [hyr]
    simp only [variationOfParameters]
    rw [show c 0 = inner ℝ e (z 1 r) by linarith, show c 1 = -inner ℝ e (z 0 r) by linarith,
      show c 2 = inner ℝ e (z 3 r) by linarith, show c 3 = -inner ℝ e (z 2 r) by linarith]
    module
  · have : variationOfParameters z' (fun i _ ↦ inner ℝ e (z i r)) r = (w r ^ 2 * r)⁻¹ • e := by
      rw [hyr']
      simp only [variationOfParameters]
      rw [show c 0 = inner ℝ e (z 1 r) by linarith, show c 1 = -inner ℝ e (z 0 r) by linarith,
        show c 2 = inner ℝ e (z 3 r) by linarith, show c 3 = -inner ℝ e (z 2 r) by linarith]
      module
    rw [this, smul_smul, mul_inv_cancel₀ hp.ne', one_smul]

/-- **Variation of parameters** (blueprint K4): for a symplectic basis `z` and antiderivatives
`aᵢ' = p f·zᵢ` on `I`, `variationOfParameters z a` solves `Q u = f` on `I`, with derivative
`variationOfParameters z' a`. -/
theorem IsVortexProfile.isModeSolution_variationOfParameters (hw : IsVortexProfile w)
    (hI : IsOpen I) (hIc : I.OrdConnected) (hI₀ : I ⊆ Ioi 0) {z z' : Fin 4 → ℝ → ℝ²}
    (hz : ∀ i, IsModeSolution w k σ I 0 (z i) (z' i)) {r₀ : ℝ} (hr₀ : r₀ ∈ I)
    (hb : IsSymplecticBasis w z z' r₀) {f : ℝ → ℝ²} {a : Fin 4 → ℝ → ℝ}
    (ha : ∀ i, ∀ r ∈ I, HasDerivAt (a i) (w r ^ 2 * r * inner ℝ (f r) (z i r)) r) :
    IsModeSolution w k σ I f (variationOfParameters z a) (variationOfParameters z' a) := by
  intro r hr
  obtain ⟨hA, hB⟩ := IsVortexProfile.variationOfParameters_inner hw hI hIc hI₀ hz hr₀ hb hr (f r)
  simp only [variationOfParameters] at hA hB
  have hz1 (i : Fin 4) := (hz i r hr).1
  have hz2 (i : Fin 4) := (hz i r hr).2
  simp only [Pi.zero_apply, zero_sub] at hz2
  constructor
  · have h := ((((ha 1 r hr).smul (hz1 0)).sub ((ha 0 r hr).smul (hz1 1))).add
      ((ha 3 r hr).smul (hz1 2))).sub ((ha 2 r hr).smul (hz1 3))
    refine h.congr_deriv ?_
    simp only [variationOfParameters]
    linear_combination (norm := module) (w r ^ 2 * r) • hA
  · have h := ((((ha 1 r hr).smul (hz2 0)).sub ((ha 0 r hr).smul (hz2 1))).add
      ((ha 3 r hr).smul (hz2 2))).sub ((ha 2 r hr).smul (hz2 3))
    refine h.congr_deriv ?_
    simp only [variationOfParameters, map_add, map_sub, map_smul]
    linear_combination (norm := module) hB

/-- **Every solution has this form** (blueprint K4): a solution of `Q v = f` on `I` is
`variationOfParameters z a` plus a combination of the `zᵢ`, derivatives included. -/
theorem IsVortexProfile.exists_eqOn_variationOfParameters_add (hw : IsVortexProfile w)
    (hI : IsOpen I) (hIc : I.OrdConnected) (hI₀ : I ⊆ Ioi 0) {z z' : Fin 4 → ℝ → ℝ²}
    (hz : ∀ i, IsModeSolution w k σ I 0 (z i) (z' i)) {r₀ : ℝ} (hr₀ : r₀ ∈ I)
    (hb : IsSymplecticBasis w z z' r₀) {f v v' : ℝ → ℝ²} {a : Fin 4 → ℝ → ℝ}
    (ha : ∀ i, ∀ r ∈ I, HasDerivAt (a i) (w r ^ 2 * r * inner ℝ (f r) (z i r)) r)
    (hv : IsModeSolution w k σ I f v v') :
    ∃ c : Fin 4 → ℝ, EqOn v (variationOfParameters z a + ∑ i, c i • z i) I ∧
      EqOn v' (variationOfParameters z' a + ∑ i, c i • z' i) I := by
  have hd := hv.sub
    (IsVortexProfile.isModeSolution_variationOfParameters hw hI hIc hI₀ hz hr₀ hb ha)
  rw [sub_self] at hd
  obtain ⟨c, hc, hc'⟩ := hw.exists_eqOn_sum_of_isModeSolution hI hIc hI₀ hz
    (fun _ hc ↦ IsSymplecticBasis.eq_zero_of_eqOn hI hz hr₀ hb hc) hd
  refine ⟨c, fun r hr ↦ ?_, fun r hr ↦ ?_⟩
  · have := hc hr
    simp only [Pi.sub_apply, Pi.add_apply] at this ⊢
    rw [← this]
    abel
  · have := hc' hr
    simp only [Pi.sub_apply, Pi.add_apply] at this ⊢
    rw [← this]
    abel

/-- **Evaluating the pairing at an end** (blueprint K4, for T6 and H5): the constant pairing of two
homogeneous solutions equals its limit along any filter eventually in `I` (e.g. `𝓝[>] 0`,
`atTop`). -/
theorem IsVortexProfile.lagrangePairing_eq_of_tendsto (hw : IsVortexProfile w) (hI : IsOpen I)
    (hIc : I.OrdConnected) (hI₀ : I ⊆ Ioi 0) {u u' v v' : ℝ → ℝ²}
    (hu : IsModeSolution w k σ I 0 u u') (hv : IsModeSolution w k σ I 0 v v') {l : Filter ℝ}
    [l.NeBot] (hl : ∀ᶠ s in l, s ∈ I) {L : ℝ}
    (h : Tendsto (lagrangePairing w u u' v v') l (𝓝 L)) {r : ℝ} (hr : r ∈ I) :
    lagrangePairing w u u' v v' r = L := by
  exact tendsto_nhds_unique (tendsto_const_nhds.congr'
      (hl.mono fun _ hs ↦ IsVortexProfile.lagrangePairing_eq hw hI hIc hI₀ hu hv hr hs)) h

/-- **Nondegeneracy against a basis** (blueprint K4): a homogeneous solution pairing to zero at
`r₀` with each of four independent homogeneous solutions vanishes, with its derivative. -/
theorem IsVortexProfile.eqOn_zero_of_lagrangePairing_basis (hw : IsVortexProfile w)
    (hI : IsOpen I) (hIc : I.OrdConnected) (hI₀ : I ⊆ Ioi 0) {z z' : Fin 4 → ℝ → ℝ²}
    (hz : ∀ i, IsModeSolution w k σ I 0 (z i) (z' i))
    (hind : ∀ c : Fin 4 → ℝ, EqOn (∑ i, c i • z i) 0 I → c = 0) {u u' : ℝ → ℝ²}
    (hu : IsModeSolution w k σ I 0 u u') {r₀ : ℝ} (hr₀ : r₀ ∈ I)
    (h : ∀ j, lagrangePairing w u u' (z j) (z' j) r₀ = 0) :
    EqOn u 0 I ∧ EqOn u' 0 I := by
  refine IsVortexProfile.eqOn_zero_of_lagrangePairing hw hI hIc hI₀ hu hr₀ fun v v' hv ↦ ?_
  obtain ⟨c, hc, hc'⟩ := hw.exists_eqOn_sum_of_isModeSolution hI hIc hI₀ hz hind hv
  have : lagrangePairing w u u' v v' r₀ =
      lagrangePairing w u u' (∑ i, c i • z i) (∑ i, c i • z' i) r₀ := by
    simp only [lagrangePairing, hc hr₀, hc' hr₀]
  rw [this, lagrangePairing_sum_right]
  simp [h]

/-- **The diagonal pairings of an independent family with vanishing cross pairings are nonzero**
(blueprint K4, for the rescaling in T6 and H5). -/
theorem IsVortexProfile.lagrangePairing_ne_zero (hw : IsVortexProfile w) (hI : IsOpen I)
    (hIc : I.OrdConnected) (hI₀ : I ⊆ Ioi 0) {z z' : Fin 4 → ℝ → ℝ²}
    (hz : ∀ i, IsModeSolution w k σ I 0 (z i) (z' i))
    (hind : ∀ c : Fin 4 → ℝ, EqOn (∑ i, c i • z i) 0 I → c = 0) {r₀ : ℝ} (hr₀ : r₀ ∈ I)
    (h02 : lagrangePairing w (z 0) (z' 0) (z 2) (z' 2) r₀ = 0)
    (h03 : lagrangePairing w (z 0) (z' 0) (z 3) (z' 3) r₀ = 0)
    (h12 : lagrangePairing w (z 1) (z' 1) (z 2) (z' 2) r₀ = 0) :
    lagrangePairing w (z 0) (z' 0) (z 1) (z' 1) r₀ ≠ 0 ∧
      lagrangePairing w (z 2) (z' 2) (z 3) (z' 3) r₀ ≠ 0 := by
  have hne (i : Fin 4) : ¬ EqOn (z i) 0 I := fun h0 ↦ by
    have hs : ∑ j, (Pi.single i (1 : ℝ) : Fin 4 → ℝ) j • z j = z i := by
      rw [Fin.sum_univ_four]
      fin_cases i <;> simp
    have := congrFun (hind (Pi.single i 1) (hs ▸ h0)) i
    simp at this
  constructor
  · intro h01
    refine hne 0 (IsVortexProfile.eqOn_zero_of_lagrangePairing_basis hw hI hIc hI₀ hz hind
      (hz 0) hr₀ fun j ↦ ?_).1
    fin_cases j <;> simp [lagrangePairing_self, h01, h02, h03]
  · intro h23
    refine hne 2 (IsVortexProfile.eqOn_zero_of_lagrangePairing_basis hw hI hIc hI₀ hz hind
      (hz 2) hr₀ fun j ↦ ?_).1
    fin_cases j <;> simp [lagrangePairing_self, h23, lagrangePairing_comm w (z 0) (z' 0) (z 2),
      lagrangePairing_comm w (z 1) (z' 1) (z 2), h02, h12]

/-- **Rescaling to a symplectic basis** (blueprint K4, for T6 and H5): with the four cross
pairings zero, rescaling `z₁` and `z₃` normalises the diagonal pairings to `−1`. -/
theorem isSymplecticBasis_smul {z z' : Fin 4 → ℝ → ℝ²} {r₀ c₁ c₃ : ℝ}
    (h02 : lagrangePairing w (z 0) (z' 0) (z 2) (z' 2) r₀ = 0)
    (h03 : lagrangePairing w (z 0) (z' 0) (z 3) (z' 3) r₀ = 0)
    (h12 : lagrangePairing w (z 1) (z' 1) (z 2) (z' 2) r₀ = 0)
    (h13 : lagrangePairing w (z 1) (z' 1) (z 3) (z' 3) r₀ = 0)
    (h01 : c₁ * lagrangePairing w (z 0) (z' 0) (z 1) (z' 1) r₀ = -1)
    (h23 : c₃ * lagrangePairing w (z 2) (z' 2) (z 3) (z' 3) r₀ = -1) :
    IsSymplecticBasis w ![z 0, c₁ • z 1, z 2, c₃ • z 3] ![z' 0, c₁ • z' 1, z' 2, c₃ • z' 3]
      r₀ := by
  simp [IsSymplecticBasis, lagrangePairing_smul_left, lagrangePairing_smul_right, h01, h23, h02,
    h03, h12, h13]

/-! ### Bounds on the pairing -/

/-- The pairing at infinity, from componentwise bounds (`w ≤ 1`). -/
theorem abs_lagrangePairing_le_comp (hw : IsVortexProfile w) {u u' v v' : ℝ → ℝ²}
    {r a b : ℝ} (hr : 0 < r)
    (hu : |u r 0| ≤ a ∧ |u r 1| ≤ a ∧ |u' r 0| ≤ a ∧ |u' r 1| ≤ a)
    (hv : |v r 0| ≤ b ∧ |v r 1| ≤ b ∧ |v' r 0| ≤ b ∧ |v' r 1| ≤ b) :
    |lagrangePairing w u u' v v' r| ≤ r * (4 * (a * b)) := by
  obtain ⟨hu0, hu1, hu0', hu1'⟩ := hu
  obtain ⟨hv0, hv1, hv0', hv1'⟩ := hv
  have ha : 0 ≤ a := (abs_nonneg _).trans hu0
  have hb : 0 ≤ b := (abs_nonneg _).trans hv0
  have hw1 : w r ^ 2 ≤ 1 := by
    have := hw.pos hr; have := hw.lt_one hr; nlinarith
  have h1 : |inner ℝ (u r) (v' r)| ≤ 2 * (a * b) := by
    refine (EuclideanSpace.abs_inner_fin_two_le _ _).trans ?_
    have := mul_le_mul hu0 hv0' (abs_nonneg _) ha
    have := mul_le_mul hu1 hv1' (abs_nonneg _) ha
    linarith
  have h2 : |inner ℝ (u' r) (v r)| ≤ 2 * (a * b) := by
    refine (EuclideanSpace.abs_inner_fin_two_le _ _).trans ?_
    have := mul_le_mul hu0' hv0 (abs_nonneg _) ha
    have := mul_le_mul hu1' hv1 (abs_nonneg _) ha
    linarith
  rw [lagrangePairing, abs_mul, abs_mul, abs_of_nonneg (sq_nonneg _), abs_of_pos hr]
  calc w r ^ 2 * r * |inner ℝ (u r) (v' r) - inner ℝ (u' r) (v r)|
      ≤ 1 * r * (2 * (a * b) + 2 * (a * b)) := by
        refine mul_le_mul (mul_le_mul_of_nonneg_right hw1 hr.le) ?_ (abs_nonneg _)
          (by linarith)
        exact (abs_sub _ _).trans (add_le_add h1 h2)
    _ = r * (4 * (a * b)) := by ring

/-- The pairing near the origin, from norm bounds and `w ≤ K r`. -/
theorem abs_lagrangePairing_le_norm (hw : IsVortexProfile w) {u u' v v' : ℝ → ℝ²}
    {r K a a' b b' : ℝ} (hr : 0 < r) (hwK : w r ≤ K * r) (hu : ‖u r‖ ≤ a) (hu' : ‖u' r‖ ≤ a')
    (hv : ‖v r‖ ≤ b) (hv' : ‖v' r‖ ≤ b') :
    |lagrangePairing w u u' v v' r| ≤ K ^ 2 * r ^ 3 * (a * b' + a' * b) := by
  have ha : 0 ≤ a := (norm_nonneg _).trans hu
  have ha' : 0 ≤ a' := (norm_nonneg _).trans hu'
  have hwK2 : w r ^ 2 ≤ K ^ 2 * r ^ 2 := by
    rw [← mul_pow]; exact pow_le_pow_left₀ (hw.pos hr).le hwK 2
  have h1 : |inner ℝ (u r) (v' r)| ≤ a * b' :=
    (abs_real_inner_le_norm _ _).trans (mul_le_mul hu hv' (norm_nonneg _) ha)
  have h2 : |inner ℝ (u' r) (v r)| ≤ a' * b :=
    (abs_real_inner_le_norm _ _).trans (mul_le_mul hu' hv (norm_nonneg _) ha')
  rw [lagrangePairing, abs_mul, abs_mul, abs_of_nonneg (sq_nonneg _), abs_of_pos hr]
  calc w r ^ 2 * r * |inner ℝ (u r) (v' r) - inner ℝ (u' r) (v r)|
      ≤ K ^ 2 * r ^ 2 * r * (a * b' + a' * b) := by
        refine mul_le_mul (mul_le_mul_of_nonneg_right hwK2 hr.le) ?_ (abs_nonneg _)
          (by positivity)
        exact (abs_sub _ _).trans (add_le_add h1 h2)
    _ = K ^ 2 * r ^ 3 * (a * b' + a' * b) := by ring

end GLSolvability
