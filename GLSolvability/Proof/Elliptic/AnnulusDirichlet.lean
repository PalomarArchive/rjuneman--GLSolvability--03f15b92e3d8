/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GLSolvability.Preliminaries.Analysis.ODE.Dirichlet
public import GLSolvability.Preliminaries.Analysis.InnerProductSpace.MaximumPrinciple
public import GLSolvability.Proof.Annulus.Operators
public import GLSolvability.Proof.Fourier.Lift

/-!
# Finite-mode Dirichlet problems on annuli

Node E8 of `BLUEPRINT.md` (Note §6 (A2)). Let `0 < ρ < R` and `m ≥ 0`, and let
`D_m v = Δv + b·∇v − m w² v` be the scalar annular operator of R1 (`m = 0, 2` give `D₀`, `D₂`).
If the forcing `f` on `[ρ, R]` and the data on the circles `|x| = ρ` and `|x| = R` are finite
angular sums with modes `|j| ≤ N`, the Dirichlet problem `D_m v = f` has a solution in
`C²(A) ∩ C(Ā)` that is again a finite angular sum, whose angular modes solve the radial equations
`c'' + (1/r + 2w'/w) c' − (j²/r² + m w²) c = f̂_j`; and the solution is unique in `C²(A) ∩ C(Ā)`.

Each mode is a one-dimensional Dirichlet problem (`Preliminaries/Analysis/ODE/Dirichlet.lean`,
zero-order coefficient `≤ 0`). The modes are reassembled with the polar form of `D_m` (R1), and
uniqueness is the weak maximum principle (M8) with R1's drift bound.

## Main definitions

* `GLSolvability.IsAnnularModeSolution`: the radial equation of mode `j` on `(ρ, R)`.

## Main results

* `GLSolvability.angularMode_eq_of_finiteSum`
* `GLSolvability.angularMode_ofReal_neg`
* `GLSolvability.IsVortexProfile.eqOn_annulus_of_annularScalarOp`
* `GLSolvability.IsVortexProfile.exists_annulus_dirichlet`
-/

@[expose] public section

open Set Filter Topology
open scoped Real
open EuclideanSpace (polar)

namespace GLSolvability

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

variable {w : ℝ → ℝ}

/-- `c` solves the radial equation of angular mode `j` of `D_m` on `(ρ, R)` with right-hand side
`f`, `c'' + (1/r + 2w'/w) c' − (j²/r² + m w²) c = f`, and is continuous on `[ρ, R]`
(blueprint E8). -/
def IsAnnularModeSolution (w : ℝ → ℝ) (m : ℝ) (j : ℤ) (ρ R : ℝ) (f c : ℝ → ℂ) : Prop :=
  ContinuousOn c (Icc ρ R) ∧ ∃ c' : ℝ → ℂ, ∀ r ∈ Ioo ρ R, HasDerivAt c (c' r) r ∧
    HasDerivAt c' (f r - (r⁻¹ + 2 * (deriv w r / w r)) • c' r +
      ((j : ℝ) ^ 2 / r ^ 2 + m * w r ^ 2) • c r) r

/-! ### Fourier coefficients of finite sums -/

private theorem exp_int_eq_fourier (j : ℤ) (θ : ℝ) :
    Complex.exp (j * θ * Complex.I) = @AddCircle.fourier (2 * π) j (θ : AddCircle (2 * π)) := by
  rw [AddCircle.fourier_coe_apply, Complex.ofReal_mul, Complex.ofReal_ofNat]
  congr 1
  field_simp [Real.pi_ne_zero]

private theorem angularMode_eq_integral (q : ℝ² → ℂ) (j : ℤ) (r : ℝ) :
    angularMode q j r = (2 * π)⁻¹ •
      ∫ θ in -π..π, Complex.exp (↑(-j) * θ * Complex.I) * q (polar r θ) := by
  rw [angularMode, AddCircle.fourierCoeffOn_eq_integral, show π - -π = 2 * π by ring, one_div]
  simp only [← exp_int_eq_fourier, smul_eq_mul]

private theorem integral_exp_int (j n : ℤ) :
    (2 * π)⁻¹ • (∫ θ in -π..π,
      Complex.exp (↑(-n) * θ * Complex.I) * Complex.exp (↑j * θ * Complex.I)) =
      if n = j then (1 : ℂ) else 0 := by
  let : Fact (0 < 2 * π) := ⟨Real.two_pi_pos⟩
  have h := congrFun (AddCircle.fourierCoeff_fourier (T := 2 * π) j) n
  rw [AddCircle.fourierCoeff_eq_intervalIntegral _ _ (-π), show -π + 2 * π = π by ring] at h
  simpa only [one_div, ← exp_int_eq_fourier, smul_eq_mul, Pi.single_apply, eq_comm] using h

/-- **The modes of a finite angular sum are its coefficients** (blueprint E8): if
`q(polar r θ) = ∑_{|j| ≤ N} c_j e^{ijθ}` for all `θ`, then `q̂_j(r) = c_j` for `|j| ≤ N` and
`q̂_j(r) = 0` otherwise. -/
theorem angularMode_eq_of_finiteSum {q : ℝ² → ℂ} {N : ℕ} {r : ℝ} {c : ℤ → ℂ}
    (hq : ∀ θ : ℝ, q (polar r θ) =
      ∑ j ∈ Finset.Icc (-(N : ℤ)) N, c j * Complex.exp (j * θ * Complex.I)) (j : ℤ) :
    angularMode q j r = if |j| ≤ N then c j else 0 := by
  have hi (k : ℤ) : IntervalIntegrable (fun θ : ℝ ↦ Complex.exp (↑(-j) * θ * Complex.I) *
      (c k * Complex.exp (k * θ * Complex.I))) MeasureTheory.volume (-π) π :=
    (by fun_prop : Continuous _).intervalIntegrable _ _
  have hk (k : ℤ) : (2 * π)⁻¹ • ∫ θ in -π..π, Complex.exp (↑(-j) * θ * Complex.I) *
      (c k * Complex.exp (k * θ * Complex.I)) = if j = k then c k else 0 := by
    have he : (fun θ : ℝ ↦ Complex.exp (↑(-j) * θ * Complex.I) *
        (c k * Complex.exp (k * θ * Complex.I))) = fun θ : ℝ ↦ c k *
        (Complex.exp (↑(-j) * θ * Complex.I) * Complex.exp (k * θ * Complex.I)) := by
      funext θ
      ring
    rw [he, intervalIntegral.integral_const_mul, ← mul_smul_comm, integral_exp_int]
    split_ifs <;> simp
  rw [angularMode_eq_integral]
  simp_rw [hq, Finset.mul_sum]
  rw [intervalIntegral.integral_finsetSum (fun k _ ↦ hi k), Finset.smul_sum]
  simp_rw [hk, Finset.sum_ite_eq, Finset.mem_Icc, abs_le]

/-- `conj (e^{ikθ}) = e^{−ikθ}`. -/
theorem conj_exp_int (k : ℤ) (θ : ℝ) :
    starRingEnd ℂ (Complex.exp (k * θ * Complex.I)) = Complex.exp (↑(-k) * θ * Complex.I) := by
  rw [← Complex.exp_conj]
  congr 1
  simp only [map_mul, Complex.conj_I, Complex.conj_ofReal, map_intCast, Int.cast_neg]
  ring

/-- The modes of a real function are conjugate-symmetric: `v̂_{−j} = conj v̂_j`. -/
theorem angularMode_ofReal_neg (v : ℝ² → ℝ) (j : ℤ) (r : ℝ) :
    angularMode (fun x ↦ (v x : ℂ)) (-j) r =
      starRingEnd ℂ (angularMode (fun x ↦ (v x : ℂ)) j r) := by
  have hc (g : ℝ → ℂ) : starRingEnd ℂ (∫ θ in -π..π, g θ) =
      ∫ θ in -π..π, starRingEnd ℂ (g θ) := by
    simp only [intervalIntegral.integral_of_le (by linarith [Real.pi_pos] : -π ≤ π)]
    exact integral_conj.symm
  rw [angularMode_eq_integral, angularMode_eq_integral, Complex.real_smul, Complex.real_smul,
    map_mul, Complex.conj_ofReal, hc]
  congr 1
  refine intervalIntegral.integral_congr fun θ _ ↦ ?_
  rw [map_mul, Complex.conj_ofReal, conj_exp_int, neg_neg]

/-- `D_m` is linear on functions that are `C²` at the point (blueprint E8; for R3 and R8). -/
theorem annularScalarOp_sub (w : ℝ → ℝ) (m : ℝ) {u v : ℝ² → ℝ} {x : ℝ²}
    (hu : ContDiffAt ℝ 2 u x) (hv : ContDiffAt ℝ 2 v x) :
    annularScalarOp w m (u - v) x = annularScalarOp w m u x - annularScalarOp w m v x := by
  rw [annularScalarOp, annularScalarOp, annularScalarOp, hu.laplacian_sub hv,
    fderiv_sub (hu.differentiableAt (by norm_num)) (hv.differentiableAt (by norm_num))]
  simp only [sub_apply, Pi.sub_apply]
  ring

private theorem sub_nonpos_of_annular (hw : IsVortexProfile w) {m : ℝ}
    (hm : 0 ≤ m) {ρ R : ℝ} (hρ : 0 < ρ) {u v : ℝ² → ℝ}
    (hu : ContinuousOn u {x | ‖x‖ ∈ Icc ρ R}) (hv : ContinuousOn v {x | ‖x‖ ∈ Icc ρ R})
    (hu₂ : ∀ x : ℝ², ‖x‖ ∈ Ioo ρ R → ContDiffAt ℝ 2 u x)
    (hv₂ : ∀ x : ℝ², ‖x‖ ∈ Ioo ρ R → ContDiffAt ℝ 2 v x)
    (heq : ∀ x : ℝ², ‖x‖ ∈ Ioo ρ R → annularScalarOp w m u x = annularScalarOp w m v x)
    (h₁ : ∀ x : ℝ², ‖x‖ = ρ → u x = v x) (h₂ : ∀ x : ℝ², ‖x‖ = R → u x = v x) :
    ∀ x : ℝ², ‖x‖ ∈ Ioo ρ R → u x - v x ≤ 0 := by
  set Ω : Set ℝ² := {x | ‖x‖ ∈ Ioo ρ R} with hΩ
  have hΩo : IsOpen Ω := isOpen_Ioo.preimage continuous_norm
  have hΩb : Bornology.IsBounded Ω :=
    (Metric.isBounded_closedBall (x := (0 : ℝ²)) (r := R)).subset fun x hx ↦
      mem_closedBall_zero_iff.mpr hx.2.le
  have hK : IsClosed {x : ℝ² | ‖x‖ ∈ Icc ρ R} := isClosed_Icc.preimage continuous_norm
  have hcl : closure Ω ⊆ {x | ‖x‖ ∈ Icc ρ R} :=
    closure_minimal (fun x hx ↦ Ioo_subset_Icc_self hx) hK
  have hM := le_of_laplacian_add_nonneg hΩo hΩb (u := fun x ↦ u x - v x)
    (c := fun x ↦ -(m * w ‖x‖ ^ 2)) (b := annularDrift w) (B := 2 / ρ) (C := m) (M := 0)
    (fun x hx ↦ hw.norm_annularDrift_le hρ hx.1.le)
    (fun x _ ↦ by nlinarith [sq_nonneg (w ‖x‖)])
    (fun x hx ↦ by
      have h := hw.abs_lt_one (hρ.trans hx.1)
      have h2 : w ‖x‖ ^ 2 ≤ 1 := by
        rw [← sq_abs]
        nlinarith [abs_nonneg (w ‖x‖)]
      nlinarith)
    ((hu.sub hv).mono hcl) (fun x hx ↦ (hu₂ x hx).sub (hv₂ x hx))
    (fun x hx ↦ by
      have h := annularScalarOp_sub w m (hu₂ x hx) (hv₂ x hx)
      rw [heq x hx, sub_self, annularScalarOp] at h
      exact h.symm.le)
    le_rfl
    (fun x hx ↦ by
      rw [hΩo.frontier_eq] at hx
      have h1 := hcl hx.1
      have h2 : ‖x‖ ∉ Ioo ρ R := hx.2
      rcases eq_or_lt_of_le h1.1 with h | h
      · simp [h₁ x h.symm]
      · rcases eq_or_lt_of_le h1.2 with h' | h'
        · simp [h₂ x h']
        · exact absurd ⟨h, h'⟩ h2)
  intro x hx
  exact hM x (subset_closure hx)

/-- **Uniqueness in `C²(A) ∩ C(Ā)`** (blueprint E8): two functions continuous on the closed annulus
`ρ ≤ |x| ≤ R` (`ρ > 0`), `C²` in the open annulus, with `D_m u = D_m v` there (`m ≥ 0`) and equal
on both circles, are equal on the closed annulus. -/
theorem IsVortexProfile.eqOn_annulus_of_annularScalarOp (hw : IsVortexProfile w) {m : ℝ}
    (hm : 0 ≤ m) {ρ R : ℝ} (hρ : 0 < ρ) {u v : ℝ² → ℝ}
    (hu : ContinuousOn u {x | ‖x‖ ∈ Icc ρ R}) (hv : ContinuousOn v {x | ‖x‖ ∈ Icc ρ R})
    (hu₂ : ∀ x : ℝ², ‖x‖ ∈ Ioo ρ R → ContDiffAt ℝ 2 u x)
    (hv₂ : ∀ x : ℝ², ‖x‖ ∈ Ioo ρ R → ContDiffAt ℝ 2 v x)
    (heq : ∀ x : ℝ², ‖x‖ ∈ Ioo ρ R → annularScalarOp w m u x = annularScalarOp w m v x)
    (h₁ : ∀ x : ℝ², ‖x‖ = ρ → u x = v x) (h₂ : ∀ x : ℝ², ‖x‖ = R → u x = v x) :
    ∀ x : ℝ², ‖x‖ ∈ Icc ρ R → u x = v x := by
  have hle := sub_nonpos_of_annular hw hm hρ hu hv hu₂ hv₂ heq h₁ h₂
  have hge := sub_nonpos_of_annular hw hm hρ hv hu hv₂ hu₂ (fun x hx ↦ (heq x hx).symm)
    (fun x hx ↦ (h₁ x hx).symm) (fun x hx ↦ (h₂ x hx).symm)
  intro x hx
  rcases eq_or_lt_of_le hx.1 with h | h
  · exact h₁ x h.symm
  rcases eq_or_lt_of_le hx.2 with h' | h'
  · exact h₂ x h'
  have h3 := hle x ⟨h, h'⟩
  have h4 := hge x ⟨h, h'⟩
  linarith

/-! ### The angular exponentials `e^{ijθ}` on the plane -/

private theorem exists_polar (x : ℝ²) : ∃ θ : ℝ, polar ‖x‖ θ = x := by
  let z : ℂ := (x 0 : ℂ) + (x 1 : ℂ) * Complex.I
  have hz : ‖z‖ = ‖x‖ := by
    rw [Complex.norm_add_mul_I, EuclideanSpace.norm_eq, Fin.sum_univ_two]
    simp only [Real.norm_eq_abs, sq_abs]
  refine ⟨Complex.arg z, ?_⟩
  ext i
  fin_cases i
  · change ‖x‖ * Real.cos (Complex.arg z) = x 0
    rw [← hz, Complex.norm_mul_cos_arg]
    simp [z]
  · change ‖x‖ * Real.sin (Complex.arg z) = x 1
    rw [← hz, Complex.norm_mul_sin_arg]
    simp [z]

/-- `e^{iθ}` at `x = r e^{iθ}`. -/
private noncomputable def unitC (x : ℝ²) : ℂ :=
  ((x 0 : ℂ) + (x 1 : ℂ) * Complex.I) / (‖x‖ : ℂ)

/-- `e^{ijθ}` at `x = r e^{iθ}`. -/
private noncomputable def angExp (j : ℤ) (x : ℝ²) : ℂ := unitC x ^ j

private theorem unitC_polar {r : ℝ} (hr : 0 < r) (θ : ℝ) :
    unitC (polar r θ) = Complex.exp (θ * Complex.I) := by
  have hr' : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
  rw [unitC, EuclideanSpace.norm_polar_of_pos hr, Complex.exp_mul_I, div_eq_iff hr']
  simp [EuclideanSpace.polar, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  ring

private theorem angExp_polar (j : ℤ) {r : ℝ} (hr : 0 < r) (θ : ℝ) :
    angExp j (polar r θ) = Complex.exp (j * θ * Complex.I) := by
  rw [angExp, unitC_polar hr, ← Complex.exp_intCast_mul, mul_assoc]

private theorem contDiffAt_unitC {x : ℝ²} (hx : x ≠ 0) : ContDiffAt ℝ 2 unitC x := by
  have h0 : ContDiff ℝ 2 (fun y : ℝ² ↦ (y 0 : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp (by fun_prop : ContDiff ℝ 2 (fun y : ℝ² ↦ y 0))
  have h1 : ContDiff ℝ 2 (fun y : ℝ² ↦ (y 1 : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp (by fun_prop : ContDiff ℝ 2 (fun y : ℝ² ↦ y 1))
  have hn : ContDiffAt ℝ 2 (fun y : ℝ² ↦ (‖y‖ : ℂ)) x :=
    Complex.ofRealCLM.contDiff.contDiffAt.comp x (contDiffAt_norm ℝ hx)
  have hne : (‖x‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hx)
  have h := (h0.contDiffAt.add (h1.contDiffAt.mul (contDiffAt_const (c := Complex.I)))).mul
    (hn.fun_inv hne)
  unfold unitC
  simp only [div_eq_mul_inv]
  exact h

private theorem contDiffAt_angExp (j : ℤ) {x : ℝ²} (hx : x ≠ 0) :
    ContDiffAt ℝ 2 (angExp j) x := by
  have hu := contDiffAt_unitC hx
  have hne : unitC x ≠ 0 := by
    obtain ⟨θ, hθ⟩ := exists_polar x
    rw [← hθ, unitC_polar (norm_pos_iff.mpr hx)]
    exact Complex.exp_ne_zero _
  obtain ⟨n, rfl | rfl⟩ := Int.eq_nat_or_neg j
  · have he : angExp n = fun y ↦ unitC y ^ n := funext fun y ↦ zpow_natCast _ _
    rw [he]
    exact hu.pow n
  · have he : angExp (-n) = fun y ↦ (unitC y ^ n)⁻¹ :=
      funext fun y ↦ by rw [angExp, zpow_neg, zpow_natCast]
    rw [he]
    exact (hu.pow n).fun_inv (pow_ne_zero n hne)

/-- The derivative of `φ ↦ e^{ikφ}`. -/
theorem hasDerivAt_exp_int (k : ℤ) (φ : ℝ) :
    HasDerivAt (fun φ : ℝ ↦ Complex.exp (k * φ * Complex.I))
      (Complex.exp (k * φ * Complex.I) * (k * Complex.I)) φ := by
  have h := (((hasDerivAt_id' φ).ofReal_comp.const_mul (k : ℂ)).mul_const Complex.I).cexp
  convert h using 1
  simp only [Complex.ofReal_one, mul_one]

/-! ### Existence -/

/-- **Finite-mode Dirichlet problems on annuli** (blueprint E8, Note §6 (A2)): for `0 < ρ < R`,
`m ≥ 0`, a forcing `f` that is a finite angular sum on `[ρ, R]` and data `g₁` on `|x| = ρ`, `g₂` on
`|x| = R` that are finite angular sums (modes `|j| ≤ N`), there is `v ∈ C²(A) ∩ C(Ā)` with
`D_m v = f` in `A`, `v = g₁` on `|x| = ρ`, `v = g₂` on `|x| = R`; `v` is a finite angular sum with
modes `|j| ≤ N`, and every mode of `v` solves the radial equation with the same mode of `f`. -/
theorem IsVortexProfile.exists_annulus_dirichlet (hw : IsVortexProfile w) {m : ℝ} (hm : 0 ≤ m)
    {ρ R : ℝ} (hρ : 0 < ρ) (hρR : ρ < R) {N : ℕ} {f g₁ g₂ : ℝ² → ℝ}
    (hf : IsFiniteAngularSum (fun x ↦ (f x : ℂ)) N (Icc ρ R))
    (hg₁ : IsFiniteAngularSum (fun x ↦ (g₁ x : ℂ)) N {ρ})
    (hg₂ : IsFiniteAngularSum (fun x ↦ (g₂ x : ℂ)) N {R}) :
    ∃ v : ℝ² → ℝ, ContinuousOn v {x | ‖x‖ ∈ Icc ρ R} ∧
      (∀ x : ℝ², ‖x‖ ∈ Ioo ρ R → ContDiffAt ℝ 2 v x) ∧
      (∀ x : ℝ², ‖x‖ ∈ Ioo ρ R → annularScalarOp w m v x = f x) ∧
      (∀ x : ℝ², ‖x‖ = ρ → v x = g₁ x) ∧ (∀ x : ℝ², ‖x‖ = R → v x = g₂ x) ∧
      IsFiniteAngularSum (fun x ↦ (v x : ℂ)) N (Icc ρ R) ∧
      ∀ j : ℤ, IsAnnularModeSolution w m j ρ R (angularMode (fun x ↦ (f x : ℂ)) j)
        (angularMode (fun x ↦ (v x : ℂ)) j) := by
  obtain ⟨cf, hcf, hfs⟩ := hf
  obtain ⟨c₁, -, hg₁s⟩ := hg₁
  obtain ⟨c₂, -, hg₂s⟩ := hg₂
  have hIcc : Icc ρ R ⊆ Ioi 0 := fun t ht ↦ hρ.trans_le ht.1
  have hIoo : Ioo ρ R ⊆ Icc ρ R := Ioo_subset_Icc_self
  set S := Finset.Icc (-(N : ℤ)) N with hS
  have hSmem : ∀ k ∈ S, |k| ≤ (N : ℤ) := fun k hk ↦ by
    rw [hS] at hk
    exact abs_le.mpr (Finset.mem_Icc.mp hk)
  -- The coefficients of the radial equations.
  set p : ℝ → ℝ := fun t ↦ t⁻¹ + 2 * (deriv w t / w t) with hp_def
  set q : ℤ → ℝ → ℝ := fun j t ↦ -((j : ℝ) ^ 2 / t ^ 2 + m * w t ^ 2) with hq_def
  set F : ℤ → ℝ → ℂ := fun j ↦ angularMode (fun x ↦ (f x : ℂ)) j with hF_def
  have hwc : ContinuousOn w (Icc ρ R) := hw.contDiffOn.continuousOn.mono hIcc
  have hp : ContinuousOn p (Icc ρ R) :=
    (continuousOn_inv₀.mono fun t ht ↦ (hIcc ht).ne').add (continuousOn_const.mul
      ((hw.continuousOn_deriv.mono hIcc).div hwc fun t ht ↦ (hw.pos (hIcc ht)).ne'))
  have hq (j : ℤ) : ContinuousOn (q j) (Icc ρ R) :=
    ((continuousOn_const.div (continuousOn_pow 2) fun t ht ↦ pow_ne_zero 2 (hIcc ht).ne').add
      (continuousOn_const.mul (hwc.pow 2))).neg
  have hq₀ (j : ℤ) : ∀ t ∈ Icc ρ R, q j t ≤ 0 := fun t _ ↦ by
    have h1 := mul_nonneg hm (sq_nonneg (w t))
    have h2 := div_nonneg (sq_nonneg (j : ℝ)) (sq_nonneg t)
    simp only [hq_def]
    linarith
  have hqneg (j : ℤ) : q (-j) = q j := by
    funext t
    simp [hq_def]
  -- The modes of the data.
  have hFmode (j : ℤ) : ∀ t ∈ Icc ρ R, F j t = if |j| ≤ N then cf j t else 0 :=
    fun t ht ↦ by
      have h := angularMode_eq_of_finiteSum (q := fun x ↦ (f x : ℂ)) (N := N) (hfs t ht) j
      exact h
  have hFc (j : ℤ) : ContinuousOn (F j) (Icc ρ R) := by
    by_cases hj : |j| ≤ (N : ℤ)
    · exact (hcf j).congr fun t ht ↦ by rw [hFmode j t ht, ite_eq_left hj]
    · exact continuousOn_const.congr fun t ht ↦ by rw [hFmode j t ht, ite_eq_right hj]
  set G₁ : ℤ → ℂ := fun j ↦ angularMode (fun x ↦ (g₁ x : ℂ)) j ρ with hG₁_def
  set G₂ : ℤ → ℂ := fun j ↦ angularMode (fun x ↦ (g₂ x : ℂ)) j R with hG₂_def
  have hG₁ (j : ℤ) : G₁ j = if |j| ≤ N then c₁ j ρ else 0 :=
    angularMode_eq_of_finiteSum (q := fun x ↦ (g₁ x : ℂ)) (N := N) (hg₁s ρ rfl) j
  have hG₂ (j : ℤ) : G₂ j = if |j| ≤ N then c₂ j R else 0 :=
    angularMode_eq_of_finiteSum (q := fun x ↦ (g₂ x : ℂ)) (N := N) (hg₂s R rfl) j
  -- Solve each radial Dirichlet problem.
  have hsol (j : ℤ) :=
    exists_dirichlet_secondOrder hρR hp (hq j) (hq₀ j) (hFc j) (G₁ j) (G₂ j)
  choose a a' hac haρ haR hode using hsol
  -- The solutions are conjugate-symmetric.
  have hreal (j : ℤ) : ∀ t ∈ Icc ρ R, a (-j) t = starRingEnd ℂ (a j t) := by
    refine eqOn_of_dirichlet_secondOrder (d := fun t ↦ starRingEnd ℂ (a j t))
      (d' := fun t ↦ starRingEnd ℂ (a' j t)) hp (hq (-j)) (hq₀ (-j)) (hac (-j))
      (Complex.continuous_conj.comp_continuousOn (hac j)) (hode (-j)) (fun t ht ↦ ?_) ?_ ?_
    · refine ⟨(hode j t ht).1.star, ((hode j t ht).2.star).congr_deriv ?_⟩
      have hFn : F (-j) t = starRingEnd ℂ (F j t) := angularMode_ofReal_neg f j t
      rw [hFn, hqneg]
      simp only [Complex.real_smul, star_sub, star_mul', Complex.star_def, Complex.conj_ofReal]
    · rw [haρ, haρ, hG₁_def]
      exact angularMode_ofReal_neg g₁ j ρ
    · rw [haR, haR, hG₂_def]
      exact angularMode_ofReal_neg g₂ j R
  -- `C²` regularity of the radial solutions.
  have hC2a (k : ℤ) : ContDiffOn ℝ 2 (a k) (Ioo ρ R) :=
    contDiffOn_two_of_hasDerivAt isOpen_Ioo (fun t ht ↦ (hode k t ht).1)
      (fun t ht ↦ (hode k t ht).2) ((((hFc k).mono hIoo).sub ((hp.mono hIoo).smul
        fun t ht ↦ (hode k t ht).2.continuousAt.continuousWithinAt)).sub
        (((hq k).mono hIoo).smul ((hac k).mono hIoo)))
  -- The solution.
  set V : ℝ² → ℂ := fun x ↦ ∑ k ∈ S, a k ‖x‖ * angExp k x with hV_def
  have hVpolar {r : ℝ} (hr : 0 < r) (θ : ℝ) :
      V (polar r θ) = ∑ k ∈ S, a k r * Complex.exp (k * θ * Complex.I) := by
    simp only [hV_def, EuclideanSpace.norm_polar_of_pos hr, angExp_polar _ hr]
  have hneg_sum (g : ℤ → ℂ) : ∑ k ∈ S, g (-k) = ∑ k ∈ S, g k :=
    Finset.sum_nbij' (fun k ↦ -k) (fun k ↦ -k)
      (fun k hk ↦ by simp only [hS, Finset.mem_Icc] at hk ⊢; omega)
      (fun k hk ↦ by simp only [hS, Finset.mem_Icc] at hk ⊢; omega)
      (fun k _ ↦ neg_neg k) (fun k _ ↦ neg_neg k) (fun k _ ↦ rfl)
  have hrep (r : ℝ) (hr : r ∈ Icc ρ R) (θ : ℝ) :
      (((V (polar r θ)).re : ℝ) : ℂ) = ∑ k ∈ S, a k r * Complex.exp (k * θ * Complex.I) := by
    rw [hVpolar (hIcc hr) θ]
    refine Complex.conj_eq_iff_re.mp ?_
    rw [map_sum]
    have h1 : ∀ k ∈ S, starRingEnd ℂ (a k r * Complex.exp (k * θ * Complex.I)) =
        a (-k) r * Complex.exp (↑(-k) * θ * Complex.I) := by
      intro k _
      rw [map_mul, ← hreal k r hr, conj_exp_int]
    rw [Finset.sum_congr rfl h1]
    exact hneg_sum (fun k ↦ a k r * Complex.exp (k * θ * Complex.I))
  have hvmode (j : ℤ) (r : ℝ) (hr : r ∈ Icc ρ R) :
      angularMode (fun x ↦ (((V x).re : ℝ) : ℂ)) j r = if |j| ≤ N then a j r else 0 :=
    angularMode_eq_of_finiteSum (q := fun x ↦ (((V x).re : ℝ) : ℂ)) (N := N) (hrep r hr) j
  have hVC2 (x : ℝ²) (hx : ‖x‖ ∈ Ioo ρ R) : ContDiffAt ℝ 2 V x := by
    have hx0 : x ≠ 0 := norm_pos_iff.mp (hρ.trans hx.1)
    exact ContDiffAt.sum fun k _ ↦
      (((hC2a k).contDiffAt (isOpen_Ioo.mem_nhds hx)).comp x (contDiffAt_norm ℝ hx0)).mul
        (contDiffAt_angExp k hx0)
  have hvC2 (x : ℝ²) (hx : ‖x‖ ∈ Ioo ρ R) : ContDiffAt ℝ 2 (fun y ↦ (V y).re) x :=
    Complex.reCLM.contDiff.contDiffAt.comp x (hVC2 x hx)
  refine ⟨fun x ↦ (V x).re, ?_, hvC2, ?_, ?_, ?_, ⟨a, hac, hrep⟩, ?_⟩
  · -- Continuity on the closed annulus.
    have hVc : ContinuousOn V {x | ‖x‖ ∈ Icc ρ R} := by
      refine continuousOn_finsetSum S fun k _ ↦ ?_
      refine ((hac k).comp continuous_norm.continuousOn fun x hx ↦ hx).mul ?_
      intro x hx
      exact (contDiffAt_angExp k (norm_pos_iff.mp (hρ.trans_le hx.1))).continuousAt
        |>.continuousWithinAt
    exact Complex.continuous_re.comp_continuousOn hVc
  · -- The equation.
    intro x hx
    obtain ⟨θ, hθ⟩ := exists_polar x
    have hr : 0 < ‖x‖ := hρ.trans hx.1
    have hxI : ‖x‖ ∈ Icc ρ R := hIoo hx
    have hC := hvC2 x hx
    rw [← hθ] at hC ⊢
    set r := ‖x‖ with hr_def
    rw [annularScalarOp_polar w m hr hC]
    -- Radial derivatives.
    have hrad1 (s : ℝ) (hs : s ∈ Ioo ρ R) : HasDerivAt (fun s ↦ (V (polar s θ)).re)
        (∑ k ∈ S, a' k s * Complex.exp (k * θ * Complex.I)).re s := by
      have hsum : HasDerivAt (fun s ↦ ∑ k ∈ S, a k s * Complex.exp (k * θ * Complex.I))
          (∑ k ∈ S, a' k s * Complex.exp (k * θ * Complex.I)) s :=
        HasDerivAt.fun_sum fun k _ ↦ (hode k s hs).1.mul_const _
      refine (Complex.reCLM.hasFDerivAt.comp_hasDerivAt s hsum).congr_of_eventuallyEq ?_
      filter_upwards [Ioi_mem_nhds (hρ.trans hs.1)] with t ht
      simp only [Function.comp_apply, Complex.reCLM_apply, hVpolar ht θ]
    have hev : deriv (fun s ↦ (V (polar s θ)).re) =ᶠ[𝓝 r]
        fun s ↦ (∑ k ∈ S, a' k s * Complex.exp (k * θ * Complex.I)).re :=
      eventually_of_mem (isOpen_Ioo.mem_nhds hx) fun s hs ↦ (hrad1 s hs).deriv
    have hrad2 : HasDerivAt (fun s ↦ (∑ k ∈ S, a' k s * Complex.exp (k * θ * Complex.I)).re)
        (∑ k ∈ S, (F k r - p r • a' k r - q k r • a k r) *
          Complex.exp (k * θ * Complex.I)).re r := by
      have hsum := HasDerivAt.fun_sum (u := S) fun k _ ↦ (hode k r hx).2.mul_const
        (Complex.exp (k * θ * Complex.I))
      exact Complex.reCLM.hasFDerivAt.comp_hasDerivAt r hsum
    -- Angular derivatives.
    have hang : (fun φ : ℝ ↦ (V (polar r φ)).re) =
        fun φ : ℝ ↦ (∑ k ∈ S, a k r * Complex.exp (k * φ * Complex.I)).re :=
      funext fun φ : ℝ ↦ by rw [hVpolar hr φ]
    have hang1 (φ : ℝ) :
        HasDerivAt (fun φ : ℝ ↦ (∑ k ∈ S, a k r * Complex.exp (k * φ * Complex.I)).re)
        (∑ k ∈ S, a k r * (Complex.exp (k * φ * Complex.I) * (k * Complex.I))).re φ :=
      Complex.reCLM.hasFDerivAt.comp_hasDerivAt φ
        (HasDerivAt.fun_sum fun k _ ↦ (hasDerivAt_exp_int k φ).const_mul (a k r))
    have hang2 : HasDerivAt
        (fun φ : ℝ ↦ (∑ k ∈ S, a k r * (Complex.exp (k * φ * Complex.I) * (k * Complex.I))).re)
        (∑ k ∈ S, a k r * (Complex.exp (k * θ * Complex.I) * (k * Complex.I) *
          (k * Complex.I))).re θ :=
      Complex.reCLM.hasFDerivAt.comp_hasDerivAt θ
        (HasDerivAt.fun_sum fun k _ ↦ (((hasDerivAt_exp_int k θ).mul_const
          ((k : ℂ) * Complex.I))).const_mul (a k r))
    have hd1 : deriv (fun φ : ℝ ↦ (∑ k ∈ S, a k r * Complex.exp (k * φ * Complex.I)).re) =
        fun φ : ℝ ↦ (∑ k ∈ S, a k r * (Complex.exp (k * φ * Complex.I) * (k * Complex.I))).re :=
      funext fun φ : ℝ ↦ (hang1 φ).deriv
    -- The forcing.
    have hf' : f (polar r θ) = (∑ k ∈ S, F k r * Complex.exp (k * θ * Complex.I)).re := by
      have h := hfs r hxI θ
      beta_reduce at h
      have hsum : ∑ k ∈ S, cf k r * Complex.exp (k * θ * Complex.I) =
          ∑ k ∈ S, F k r * Complex.exp (k * θ * Complex.I) :=
        Finset.sum_congr rfl fun k hk ↦ by rw [hFmode k r hxI, ite_eq_left (hSmem k hk)]
      rw [hsum] at h
      rw [← h, Complex.ofReal_re]
    simp only [hev.deriv_eq, hrad2.deriv, (hrad1 r hx).deriv, hang, hd1, hang2.deriv,
      hVpolar hr θ, hf']
    rw [← Complex.re_ofReal_mul, ← Complex.re_ofReal_mul, ← Complex.re_ofReal_mul,
      ← Complex.add_re, ← Complex.add_re, ← Complex.sub_re]
    congr 1
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [hp_def, hq_def, Complex.real_smul]
    push_cast
    linear_combination ((k : ℂ) ^ 2 / (r : ℂ) ^ 2 * a k r * Complex.exp (k * θ * Complex.I)) *
      Complex.I_sq
  · -- The inner boundary.
    intro x hx
    obtain ⟨θ, hθ⟩ := exists_polar x
    rw [hx] at hθ
    rw [← hθ]
    apply Complex.ofReal_injective
    rw [hrep ρ (left_mem_Icc.mpr hρR.le) θ]
    refine Eq.trans ?_ (hg₁s ρ rfl θ).symm
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [haρ k, hG₁ k, ite_eq_left (hSmem k hk)]
  · -- The outer boundary.
    intro x hx
    obtain ⟨θ, hθ⟩ := exists_polar x
    rw [hx] at hθ
    rw [← hθ]
    apply Complex.ofReal_injective
    rw [hrep R (right_mem_Icc.mpr hρR.le) θ]
    refine Eq.trans ?_ (hg₂s R rfl θ).symm
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [haR k, hG₂ k, ite_eq_left (hSmem k hk)]
  · -- The modes.
    intro j
    have hev (t : ℝ) (ht : t ∈ Ioo ρ R) :
        angularMode (fun x ↦ (((V x).re : ℝ) : ℂ)) j =ᶠ[𝓝 t]
          fun s ↦ if |j| ≤ N then a j s else 0 :=
      eventually_of_mem (isOpen_Ioo.mem_nhds ht) fun s hs ↦ hvmode j s (hIoo hs)
    unfold IsAnnularModeSolution
    by_cases hj : |j| ≤ (N : ℤ)
    · refine ⟨(hac j).congr fun t ht ↦ by rw [hvmode j t ht, ite_eq_left hj], a' j,
        fun t ht ↦ ⟨?_, ?_⟩⟩
      · exact (hode j t ht).1.congr_of_eventuallyEq (by simpa only [ite_eq_left hj] using hev t ht)
      · refine (hode j t ht).2.congr_deriv ?_
        rw [hvmode j t (hIoo ht), ite_eq_left hj]
        simp only [hq_def, neg_smul, sub_neg_eq_add]
        rfl
    · refine ⟨continuousOn_const.congr fun t ht ↦ by rw [hvmode j t ht, ite_eq_right hj],
        fun _ ↦ 0, fun t ht ↦ ⟨?_, ?_⟩⟩
      · exact (hasDerivAt_const t (0 : ℂ)).congr_of_eventuallyEq
          (by simpa only [ite_eq_right hj] using hev t ht)
      · have hF0 : angularMode (fun x ↦ (f x : ℂ)) j t = 0 := by
          have h := hFmode j t (hIoo ht)
          rwa [ite_eq_right hj] at h
        rw [hvmode j t (hIoo ht), ite_eq_right hj, hF0]
        simpa using hasDerivAt_const t (0 : ℂ)

/-- **Uniqueness for the mode equations** (blueprint E8; for R2 and R8): two solutions of the
radial equation of mode `j` with the same right-hand side and the same values at `ρ` and `R`
agree on `[ρ, R]`. -/
theorem IsVortexProfile.eqOn_of_isAnnularModeSolution (hw : IsVortexProfile w) {m : ℝ}
    (hm : 0 ≤ m) {j : ℤ} {ρ R : ℝ} (hρ : 0 < ρ) {f c d : ℝ → ℂ}
    (hc : IsAnnularModeSolution w m j ρ R f c) (hd : IsAnnularModeSolution w m j ρ R f d)
    (hcρ : c ρ = d ρ) (hcR : c R = d R) : EqOn c d (Icc ρ R) := by
  obtain ⟨hc, c', hc'⟩ := hc
  obtain ⟨hd, d', hd'⟩ := hd
  have hIcc : Icc ρ R ⊆ Ioi 0 := fun t ht ↦ hρ.trans_le ht.1
  have hwc : ContinuousOn w (Icc ρ R) := hw.contDiffOn.continuousOn.mono hIcc
  refine eqOn_of_dirichlet_secondOrder (p := fun t ↦ t⁻¹ + 2 * (deriv w t / w t))
    (q := fun t ↦ -((j : ℝ) ^ 2 / t ^ 2 + m * w t ^ 2))
    ((continuousOn_inv₀.mono fun t ht ↦ (hIcc ht).ne').add (continuousOn_const.mul
      ((hw.continuousOn_deriv.mono hIcc).div hwc fun t ht ↦ (hw.pos (hIcc ht)).ne')))
    ((continuousOn_const.div (continuousOn_pow 2) fun t ht ↦ pow_ne_zero 2 (hIcc ht).ne').add
      (continuousOn_const.mul (hwc.pow 2))).neg
    (fun t _ ↦ ?_) hc hd
    (fun t ht ↦ ⟨(hc' t ht).1, (hc' t ht).2.congr_deriv (by rw [neg_smul, sub_neg_eq_add])⟩)
    (fun t ht ↦ ⟨(hd' t ht).1, (hd' t ht).2.congr_deriv (by rw [neg_smul, sub_neg_eq_add])⟩)
    hcρ hcR
  have h1 := mul_nonneg hm (sq_nonneg (w t))
  have h2 := div_nonneg (sq_nonneg (j : ℝ)) (sq_nonneg t)
  linarith

end GLSolvability
