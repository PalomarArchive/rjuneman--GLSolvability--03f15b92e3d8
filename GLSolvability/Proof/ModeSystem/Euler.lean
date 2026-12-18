/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GLSolvability.Preliminaries.Analysis.ODE.LinearSolutionSpace
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# The Euler model systems

Node K3 of `BLUEPRINT.md`: the Euler systems (3.13) and (4.12) of the paper,
`u'' + (3/r) u' − r⁻² M_k u = 0` on `(0, ∞)` with `M_k = [[k², 2k], [2k, k²]]`, for vectors
`u(r) ∈ ℝ² = EuclideanSpace ℝ (Fin 2)`. The matrix `M_k` has the eigenvector `(1, 1)` with
eigenvalue `k² + 2k` and the eigenvector `(1, −1)` with eigenvalue `k² − 2k`, so the system
decouples into two scalar Euler equations, with indicial roots `k, −k − 2` and `k − 2, −k`. For
`k = 1` the second pair is the double root `−1`.

## Main definitions

* `GLSolvability.eulerCoupling k`: the matrix `M_k` as a continuous linear map on `ℝ²`.
* `GLSolvability.IsEulerSolution k I u u'`: `u` solves the Euler system on `I`, with derivative
  `u'`.
* `GLSolvability.eulerBasis k`, `GLSolvability.eulerBasisDeriv k`: the four basis solutions of
  the paper and their derivatives.

## Main results

* `GLSolvability.isEulerSolution_eulerBasis`: each basis function solves the system on `(0, ∞)`.
* `GLSolvability.linearIndependent_eulerBasis`: their Cauchy data at any `r > 0` are linearly
  independent in `ℝ² × ℝ²`.
* `GLSolvability.exists_eqOn_sum_eulerBasis`: every solution on an open interval in `(0, ∞)` is a
  linear combination of the basis, with the same combination for the derivatives.
-/

@[expose] public section

open Set Filter Topology

namespace GLSolvability

/-- The coupling matrix `M_k = [[k², 2k], [2k, k²]]` of the Euler model systems (3.13) and (4.12)
of the paper, as a continuous linear map on `ℝ²`. -/
noncomputable def eulerCoupling (k : ℝ) :
    EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  Matrix.toEuclideanCLM (𝕜 := ℝ) !![k ^ 2, 2 * k; 2 * k, k ^ 2]

/-- `u` solves the Euler model system `u'' + (3/r) u' − r⁻² M_k u = 0` (paper (3.13), (4.12)) at
every point of `I`, with `u'` the derivative of `u`. -/
def IsEulerSolution (k : ℝ) (I : Set ℝ) (u u' : ℝ → EuclideanSpace ℝ (Fin 2)) : Prop :=
  ∀ r ∈ I, HasDerivAt u (u' r) r ∧
    HasDerivAt u' (-(3 / r) • u' r + (r ^ 2)⁻¹ • eulerCoupling k (u r)) r

/-- The basis of the Euler system for mode `k` (paper Lemmas 3.5 and 4.5). For `k ≥ 2`:
`r^{−k}(1, −1)`, `r^{k−2}(1, −1)`, `r^k(1, 1)`, `r^{−k−2}(1, 1)`. For `k = 1` the second function
is `r⁻¹ log r (1, −1)` instead, since `r^{k−2} = r^{−k}` there. -/
noncomputable def eulerBasis (k : ℕ) : Fin 4 → ℝ → EuclideanSpace ℝ (Fin 2) :=
  ![fun r ↦ r ^ (-(k : ℤ)) • !₂[1, -1],
    fun r ↦ (if k = 1 then r⁻¹ * Real.log r else r ^ ((k : ℤ) - 2)) • !₂[1, -1],
    fun r ↦ r ^ (k : ℤ) • !₂[1, 1],
    fun r ↦ r ^ (-(k : ℤ) - 2) • !₂[1, 1]]

/-- The derivatives of the functions `eulerBasis k`, on `(0, ∞)`. -/
noncomputable def eulerBasisDeriv (k : ℕ) : Fin 4 → ℝ → EuclideanSpace ℝ (Fin 2) :=
  ![fun r ↦ (-(k : ℝ) * r ^ (-(k : ℤ) - 1)) • !₂[1, -1],
    fun r ↦ (if k = 1 then (1 - Real.log r) / r ^ 2
      else ((k : ℝ) - 2) * r ^ ((k : ℤ) - 3)) • !₂[1, -1],
    fun r ↦ ((k : ℝ) * r ^ ((k : ℤ) - 1)) • !₂[1, 1],
    fun r ↦ ((-(k : ℝ) - 2) * r ^ (-(k : ℤ) - 3)) • !₂[1, 1]]

private abbrev Plane := EuclideanSpace ℝ (Fin 2)

private theorem zpow_pred {r : ℝ} (hr : r ≠ 0) (j : ℤ) : r ^ (j - 1) = r ^ j / r := by
  simpa only [zpow_one] using zpow_sub₀ hr j 1

private theorem eulerCoupling_minus (k : ℝ) :
    eulerCoupling k !₂[1, -1] = (k ^ 2 - 2 * k) • (!₂[1, -1] : Plane) := by
  rw [eulerCoupling, Matrix.toEuclideanCLM_toLp]
  ext i
  fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;> ring

private theorem eulerCoupling_plus (k : ℝ) :
    eulerCoupling k !₂[1, 1] = (k ^ 2 + 2 * k) • (!₂[1, 1] : Plane) := by
  rw [eulerCoupling, Matrix.toEuclideanCLM_toLp]
  ext i
  fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  exact add_comm _ _

private theorem euler_deriv_smul {k l r d : ℝ} {e : Plane} {f f' : ℝ → ℝ}
    (he : eulerCoupling k e = l • e) (hf : HasDerivAt f (f' r) r)
    (hf' : HasDerivAt f' d r) (hd : d = -(3 / r) * f' r + (r ^ 2)⁻¹ * (l * f r)) :
    HasDerivAt (fun s => f s • e) (f' r • e) r ∧
      HasDerivAt (fun s => f' s • e)
        (-(3 / r) • (f' r • e) + (r ^ 2)⁻¹ • eulerCoupling k (f r • e)) r := by
  refine ⟨hf.smul_const e, ?_⟩
  rw [map_smul, he, smul_smul, smul_smul, smul_smul, ← add_smul, mul_assoc,
    mul_comm (f r) l, ← hd]
  exact hf'.smul_const e

private theorem power_euler {k l : ℝ} {e : Plane} (he : eulerCoupling k e = l • e)
    (j : ℤ) (hj : (j : ℝ) ^ 2 + 2 * j = l) :
    IsEulerSolution k (Ioi 0) (fun r => r ^ j • e) (fun r => ((j : ℝ) * r ^ (j - 1)) • e) := by
  intro r hr
  have hr₀ : r ≠ 0 := (mem_Ioi.mp hr).ne'
  apply euler_deriv_smul he (hasDerivAt_zpow j r (Or.inl hr₀))
    ((hasDerivAt_zpow (j - 1) r (Or.inl hr₀)).const_mul (j : ℝ))
  rw [← hj, zpow_pred hr₀ (j - 1), zpow_pred hr₀ j]
  push_cast
  field_simp
  ring

private theorem log_euler :
    IsEulerSolution 1 (Ioi 0) (fun r => (r⁻¹ * Real.log r) • !₂[1, -1])
      (fun r => ((1 - Real.log r) / r ^ 2) • !₂[1, -1]) := by
  intro r hr
  have hr₀ : r ≠ 0 := (mem_Ioi.mp hr).ne'
  have hInv : HasDerivAt (fun s : ℝ => s⁻¹) (-1 / r ^ 2) r := (hasDerivAt_id r).inv hr₀
  have hLog := Real.hasDerivAt_log hr₀
  have h₁ : HasDerivAt (fun s => s⁻¹ * Real.log s) ((1 - Real.log r) / r ^ 2) r := by
    have h := hInv.mul hLog
    exact h.congr_deriv (by field_simp; ring)
  have h₂ := (hLog.const_sub 1).div ((hasDerivAt_id r).pow 2) (pow_ne_zero _ hr₀)
  apply euler_deriv_smul (eulerCoupling_minus 1) h₁ h₂
  simp only [Pi.pow_apply, Pi.div_apply, id_eq, Nat.cast_ofNat]
  field_simp
  ring

/-- Each Euler basis function solves the Euler system on `(0, ∞)` (blueprint K3). -/
theorem isEulerSolution_eulerBasis {k : ℕ} (hk : 1 ≤ k) (i : Fin 4) :
    IsEulerSolution k (Ioi 0) (eulerBasis k i) (eulerBasisDeriv k i) := by
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  fin_cases i
  · simpa [eulerBasis, eulerBasisDeriv] using
      power_euler (eulerCoupling_minus k) (-(k : ℤ)) (by push_cast; ring)
  · by_cases h : k = 1
    · subst k
      simpa [eulerBasis, eulerBasisDeriv] using log_euler
    · simpa [eulerBasis, eulerBasisDeriv, h, sub_sub] using
        power_euler (eulerCoupling_minus k) ((k : ℤ) - 2) (by push_cast; ring)
  · simpa [eulerBasis, eulerBasisDeriv] using
      power_euler (eulerCoupling_plus k) (k : ℤ) (by push_cast; ring)
  · simpa [eulerBasis, eulerBasisDeriv, sub_sub] using
      power_euler (eulerCoupling_plus k) (-(k : ℤ) - 2) (by push_cast; ring)

private theorem coefficients_eq_zero {a b c d x y : ℝ} (hdet : a * d - b * c ≠ 0)
    (h₀ : x * a + y * b = 0) (h₁ : x * c + y * d = 0) : x = 0 ∧ y = 0 := by
  have hx : x * (a * d - b * c) = 0 := by linear_combination d * h₀ - b * h₁
  have hy : y * (a * d - b * c) = 0 := by linear_combination a * h₁ - c * h₀
  exact ⟨(mul_eq_zero.mp hx).resolve_right hdet, (mul_eq_zero.mp hy).resolve_right hdet⟩

private theorem separated_data_independent (p q : Fin 4 → ℝ)
    (hm : p 0 * q 1 - p 1 * q 0 ≠ 0) (hp : p 2 * q 3 - p 3 * q 2 ≠ 0) :
    LinearIndependent ℝ (fun i : Fin 4 =>
      (p i • (![!₂[1, -1], !₂[1, -1], !₂[1, 1], !₂[1, 1]] : Fin 4 → Plane) i,
        q i • (![!₂[1, -1], !₂[1, -1], !₂[1, 1], !₂[1, 1]] : Fin 4 → Plane) i)) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc i
  have h₀ := congrArg (fun x : Plane × Plane => x.1 0) hc
  have h₁ := congrArg (fun x : Plane × Plane => x.1 1) hc
  have h₂ := congrArg (fun x : Plane × Plane => x.2 0) hc
  have h₃ := congrArg (fun x : Plane × Plane => x.2 1) hc
  simp [Fin.sum_univ_four, smul_smul] at h₀ h₁ h₂ h₃
  have hm₀ : c 0 * p 0 + c 1 * p 1 = 0 := by linarith only [h₀, h₁]
  have hm₁ : c 0 * q 0 + c 1 * q 1 = 0 := by linarith only [h₂, h₃]
  have hp₀ : c 2 * p 2 + c 3 * p 3 = 0 := by linarith only [h₀, h₁]
  have hp₁ : c 2 * q 2 + c 3 * q 3 = 0 := by linarith only [h₂, h₃]
  obtain ⟨h0, h1⟩ := coefficients_eq_zero hm hm₀ hm₁
  obtain ⟨h2, h3⟩ := coefficients_eq_zero hp hp₀ hp₁
  fin_cases i
  · exact h0
  · exact h1
  · exact h2
  · exact h3

private theorem power_det_ne_zero {r : ℝ} (hr : r ≠ 0) {i j : ℤ} (hij : i ≠ j) :
    r ^ i * ((j : ℝ) * r ^ (j - 1)) - r ^ j * ((i : ℝ) * r ^ (i - 1)) ≠ 0 := by
  rw [zpow_pred hr j, zpow_pred hr i]
  have he : r ^ i * ((j : ℝ) * (r ^ j / r)) - r ^ j * ((i : ℝ) * (r ^ i / r)) =
      (r ^ i * r ^ j / r) * ((j : ℝ) - i) := by ring
  rw [he]
  exact mul_ne_zero (div_ne_zero (mul_ne_zero (zpow_ne_zero _ hr) (zpow_ne_zero _ hr)) hr)
    (sub_ne_zero.mpr (by exact_mod_cast hij.symm))

/-- The Cauchy data of the four Euler basis functions at any `r > 0` are linearly independent in
`ℝ² × ℝ²` (blueprint K3). -/
theorem linearIndependent_eulerBasis {k : ℕ} (hk : 1 ≤ k) {r : ℝ} (hr : 0 < r) :
    LinearIndependent ℝ (fun i ↦ (eulerBasis k i r, eulerBasisDeriv k i r)) := by
  let p : Fin 4 → ℝ := ![r ^ (-(k : ℤ)), if k = 1 then r⁻¹ * Real.log r else r ^ ((k : ℤ) - 2),
    r ^ (k : ℤ), r ^ (-(k : ℤ) - 2)]
  let q : Fin 4 → ℝ := ![-(k : ℝ) * r ^ (-(k : ℤ) - 1),
    if k = 1 then (1 - Real.log r) / r ^ 2 else ((k : ℝ) - 2) * r ^ ((k : ℤ) - 3),
    (k : ℝ) * r ^ ((k : ℤ) - 1), (-(k : ℝ) - 2) * r ^ (-(k : ℤ) - 3)]
  have hm : p 0 * q 1 - p 1 * q 0 ≠ 0 := by
    by_cases h : k = 1
    · subst k
      simp only [p, q, Matrix.cons_val_zero, Matrix.cons_val_one, Nat.cast_one, ite_true,
        show (-(1 : ℤ) - 1) = -2 by norm_num, zpow_neg, zpow_ofNat, pow_one]
      have he : r⁻¹ * ((1 - Real.log r) / r ^ 2) - r⁻¹ * Real.log r * (-1 * (r ^ 2)⁻¹) =
          (r ^ 3)⁻¹ := by ring
      rw [he]
      exact inv_ne_zero (pow_ne_zero _ hr.ne')
    · have hne : (-(k : ℤ)) ≠ (k : ℤ) - 2 := by omega
      simpa [p, q, h, sub_sub] using power_det_ne_zero hr.ne' hne
  have hp : p 2 * q 3 - p 3 * q 2 ≠ 0 := by
    have hne : (k : ℤ) ≠ -(k : ℤ) - 2 := by omega
    simpa [p, q, sub_sub] using power_det_ne_zero hr.ne' hne
  have hd := separated_data_independent p q hm hp
  convert hd using 1
  funext i
  fin_cases i <;> rfl

/-- **The Euler basis spans the solutions** (blueprint K3). Every solution of the Euler system on
an open interval `I ⊆ (0, ∞)` is a linear combination of the four basis functions, and its
derivative is the same combination of their derivatives. -/
theorem exists_eqOn_sum_eulerBasis {k : ℕ} (hk : 1 ≤ k) {I : Set ℝ} (hI : IsOpen I)
    (hIc : I.OrdConnected) (hI₀ : I ⊆ Ioi 0) {u u' : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hu : IsEulerSolution k I u u') :
    ∃ c : Fin 4 → ℝ, EqOn u (∑ i, c i • eulerBasis k i) I ∧
      EqOn u' (∑ i, c i • eulerBasisDeriv k i) I := by
  rcases eq_empty_or_nonempty I with rfl | ⟨r₀, hr₀⟩
  · exact ⟨0, eqOn_empty _ _, eqOn_empty _ _⟩
  let B (r : ℝ) : Plane →L[ℝ] Plane := (3 / r) • ContinuousLinearMap.id ℝ Plane
  let C (r : ℝ) : Plane →L[ℝ] Plane := -(r ^ 2)⁻¹ • eulerCoupling k
  have hne (r : ℝ) (hr : r ∈ I) : r ≠ 0 := (mem_Ioi.mp (hI₀ hr)).ne'
  have hB : ContinuousOn B I :=
    (continuousOn_const.div continuousOn_id hne).smul continuousOn_const
  have hC : ContinuousOn C I :=
    (((continuousOn_id.pow 2).inv₀ (fun r hr => pow_ne_zero _ (hne r hr))).neg).smul
      continuousOn_const
  let data (i : Fin 4) := (eulerBasis k i r₀, eulerBasisDeriv k i r₀)
  let basis : Module.Basis (Fin 4) ℝ (Plane × Plane) :=
    basisOfLinearIndependentOfCardEqFinrank (b := data)
      (linearIndependent_eulerBasis hk (mem_Ioi.mp (hI₀ hr₀)))
      (by simp [Plane, Module.finrank_prod])
  have hdata (i : Fin 4) : data i = basis i :=
    (congrFun (coe_basisOfLinearIndependentOfCardEqFinrank _ _) i).symm
  have hsol {v v' : ℝ → Plane} (hv : IsEulerSolution k I v v') (r : ℝ) (hr : r ∈ I) :
      HasDerivAt v (v' r) r ∧ HasDerivAt v' (-B r (v' r) - C r (v r)) r := by
    simpa only [B, C, ContinuousLinearMap.id_apply, smul_apply, neg_smul, sub_neg_eq_add]
      using hv r hr
  have hv (i : Fin 4) : IsEulerSolution k I (eulerBasis k i) (eulerBasisDeriv k i) :=
    fun r hr => isEulerSolution_eulerBasis hk i r (hI₀ hr)
  let c : Fin 4 → ℝ := fun i => basis.repr (u r₀, u' r₀) i
  have he : EqOn u (∑ i, c i • eulerBasis k i) I :=
    eqOn_sum_of_secondOrder_linearODE hI hIc hB hC hr₀ (fun i => hsol (hv i))
      basis hdata (hsol hu)
  refine ⟨c, he, ?_⟩
  intro r hr
  have hh : u =ᶠ[𝓝 r] ∑ i, c i • eulerBasis k i := by
    have hn : ∀ᶠ t in 𝓝 r, t ∈ I := hI.mem_nhds hr
    exact hn.mono he
  have hderiv : HasDerivAt (∑ i, c i • eulerBasis k i) ((∑ i, c i • eulerBasisDeriv k i) r) r := by
    simpa only [Finset.sum_apply, Pi.smul_apply] using
      (HasDerivAt.sum fun i (_ : i ∈ Finset.univ) => ((hv i r hr).1).const_smul (c i))
  exact (hh.hasDerivAt_iff.mp (hu r hr).1).unique hderiv

end GLSolvability
