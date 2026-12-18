/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GLSolvability.Proof.Fourier.Modes
public import GLSolvability.Proof.Fourier.Reduction
public import GLSolvability.Preliminaries.Analysis.Calculus.ContDiff.Deriv

/-!
# Lifting radial solutions to the plane

Node F4 of `BLUEPRINT.md`. A solution `u = (u₁, u₂)` of the radial system (1.23) of the paper,
`u'' + (1/r + 2β) u' − r⁻² M_{k,σ} u = f` with `M_{k,σ} = [[k², 2σk], [2σk, k² + 2γr²]]`, lifts to
`ψ = u₁ cos kθ + i u₂ sin kθ` (type 1, `σ = 1`) or `u₁ sin kθ + i u₂ cos kθ` (type 2, `σ = −1`),
and `ψ` solves `reducedOp β γ ψ = f₁ cos kθ + i f₂ sin kθ` (respectively type 2) off the origin.
Mode `0` lifts to `u₁ + i u₂` with the same system at `k = 0`. With `β = w'/w` and `γ = w²`,
`φ = iWψ` solves `Lφ = iW · (lift of f)` (F1).

The angular factors are written without an angle function: at `x = r e^{iθ}`,
`e^{ikθ} = ((x₀ + i x₁)/|x|)^k` (`angularPower`), whose real and imaginary parts are `cos kθ` and
`sin kθ`; this makes the lift visibly smooth off the origin.

## Main definitions

* `GLSolvability.modeCoupling k σ m`: the matrix `[[k², 2σk], [2σk, k² + 2m]]` (with `m = γr²`).
* `GLSolvability.angularPower k x`: `e^{ikθ}` at `x = r e^{iθ}`.
* `GLSolvability.modeLift k l u`, `GLSolvability.modeZeroLift u`: the lifts.

## Main results

* `GLSolvability.modeLift_polar`, `GLSolvability.modeZeroLift_polar`
* `GLSolvability.reducedOp_modeLift`, `GLSolvability.reducedOp_modeZeroLift`
* `GLSolvability.linearizedOp_iW_modeLift`, `GLSolvability.linearizedOp_iW_modeZeroLift`
* `GLSolvability.norm_modeLift_le`, `GLSolvability.modeLift_eq_of_polar`,
  `GLSolvability.continuousOn_modeLift`, `GLSolvability.psi_iW_mul`: the API used by the
  solvability results (bounds, identification with the data, continuity)
-/

@[expose] public section

open Real Set Filter Topology
open EuclideanSpace (polar)
open scoped ContDiff

noncomputable section

namespace GLSolvability

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

/-- The coupling matrix `M = [[k², 2σk], [2σk, k² + 2m]]` of the radial systems (1.23) of the
paper, as a continuous linear map on `ℝ²`. In the mode equations `m = γ(r) r²`, so for `L` it is
`w² r²` and `M = M_{k,σ}` of the blueprint's convention 4. -/
def modeCoupling (k : ℕ) (σ m : ℝ) : ℝ² →L[ℝ] ℝ² :=
  Matrix.toEuclideanCLM (𝕜 := ℝ) !![(k : ℝ) ^ 2, 2 * σ * k; 2 * σ * k, (k : ℝ) ^ 2 + 2 * m]

/-- `e^{ikθ}` at the point `x = r e^{iθ}` (`r > 0`) of the plane: `((x₀ + i x₁)/|x|)^k`. -/
def angularPower (k : ℕ) (x : ℝ²) : ℂ :=
  (((x 0 : ℂ) + (x 1 : ℂ) * Complex.I) / (‖x‖ : ℂ)) ^ k

/-- The lift of radial coefficients `u = (u₁, u₂)` to mode `k` of type `l` (F4): at
`x = r e^{iθ}`, `u₁(r) cos kθ + i u₂(r) sin kθ` for type 1 and `u₁(r) sin kθ + i u₂(r) cos kθ` for
type 2 (see `modeLift_polar`). -/
def modeLift (k : ℕ) (l : ModeType) (u : ℝ → ℝ²) (x : ℝ²) : ℂ :=
  match l with
  | .one => ((u ‖x‖ 0 * (angularPower k x).re : ℝ) : ℂ) +
      ((u ‖x‖ 1 * (angularPower k x).im : ℝ) : ℂ) * Complex.I
  | .two => ((u ‖x‖ 0 * (angularPower k x).im : ℝ) : ℂ) +
      ((u ‖x‖ 1 * (angularPower k x).re : ℝ) : ℂ) * Complex.I

/-- The lift of radial coefficients `u = (u₁, u₂)` to mode `0`: `x ↦ u₁(|x|) + i u₂(|x|)`. -/
def modeZeroLift (u : ℝ → ℝ²) (x : ℝ²) : ℂ :=
  modeZeroProfile (u ‖x‖)

/-- The entries of `modeCoupling`. -/
theorem modeCoupling_apply (k : ℕ) (σ m : ℝ) (v : ℝ²) :
    modeCoupling k σ m v =
      !₂[(k : ℝ) ^ 2 * v 0 + 2 * σ * k * v 1, 2 * σ * k * v 0 + ((k : ℝ) ^ 2 + 2 * m) * v 1] := by
  ext i
  fin_cases i <;> simp [modeCoupling, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

private theorem modeCoupling_eq_add_smul (k : ℕ) (σ m : ℝ) :
    modeCoupling k σ m = modeCoupling k σ 0 + m • modeCoupling 0 0 1 := by
  refine ContinuousLinearMap.ext fun v ↦ ?_
  ext i
  fin_cases i
  · simp [modeCoupling_apply]
  · simp [modeCoupling_apply]; ring

private theorem angularPower_polar (k : ℕ) {r : ℝ} (hr : 0 < r) (θ : ℝ) :
    angularPower k (polar r θ) = Complex.exp (((k * θ : ℝ) : ℂ) * Complex.I) := by
  have hr' : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
  have h : ((polar r θ 0 : ℂ) + (polar r θ 1 : ℂ) * Complex.I) / (r : ℂ) =
      Complex.exp ((θ : ℂ) * Complex.I) := by
    rw [Complex.exp_mul_I, div_eq_iff hr']
    simp [EuclideanSpace.polar, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    ring
  rw [angularPower, EuclideanSpace.norm_polar_of_pos hr, h, ← Complex.exp_natCast_mul]
  push_cast
  ring_nf

/-- In polar coordinates the lift is the mode profile: `modeLift k l u (r e^{iθ}) =
modeProfile k l (u r) θ` for `r > 0`. -/
theorem modeLift_polar (k : ℕ) (l : ModeType) (u : ℝ → ℝ²) {r : ℝ} (hr : 0 < r) (θ : ℝ) :
    modeLift k l u (polar r θ) = modeProfile k l (u r) θ := by
  cases l <;>
    simp only [modeLift, modeProfile, angularPower_polar k hr, EuclideanSpace.norm_polar_of_pos hr,
      Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]

/-- In polar coordinates the mode-`0` lift is `modeZeroProfile (u r)` for `r > 0`. -/
theorem modeZeroLift_polar (u : ℝ → ℝ²) {r : ℝ} (hr : 0 < r) (θ : ℝ) :
    modeZeroLift u (polar r θ) = modeZeroProfile (u r) := by
  rw [modeZeroLift, EuclideanSpace.norm_polar_of_pos hr]

private def secondDeriv (β γ : ℝ → ℝ) (k : ℕ) (σ : ℝ) (u u' f : ℝ → ℝ²) (r : ℝ) : ℝ² :=
  f r - (r⁻¹ + 2 * β r) • u' r + (r ^ 2)⁻¹ • modeCoupling k σ (γ r * r ^ 2) (u r)

private theorem continuousOn_secondDeriv {β γ : ℝ → ℝ} (k : ℕ) (σ : ℝ) {I : Set ℝ}
    (hI₀ : I ⊆ Ioi 0) {u u' f : ℝ → ℝ²} (hβ : ContinuousOn β I) (hγ : ContinuousOn γ I)
    (hf : ContinuousOn f I) (hu : ContinuousOn u I) (hu' : ContinuousOn u' I) :
    ContinuousOn (secondDeriv β γ k σ u u' f) I := by
  have hne : ∀ r ∈ I, r ≠ 0 := fun r hr ↦ (hI₀ hr).ne'
  have hinv : ContinuousOn (fun r : ℝ ↦ r⁻¹) I := continuousOn_inv₀.mono hne
  have hinv2 : ContinuousOn (fun r : ℝ ↦ (r ^ 2)⁻¹) I :=
    (continuousOn_pow 2).inv₀ fun r hr ↦ pow_ne_zero 2 (hne r hr)
  have hM : ContinuousOn (fun r ↦ modeCoupling k σ (γ r * r ^ 2)) I := by
    have he : (fun r ↦ modeCoupling k σ (γ r * r ^ 2)) =
        fun r ↦ modeCoupling k σ 0 + (γ r * r ^ 2) • modeCoupling 0 0 1 :=
      funext fun r ↦ modeCoupling_eq_add_smul k σ _
    rw [he]
    exact continuousOn_const.add ((hγ.mul (continuousOn_pow 2)).smul continuousOn_const)
  exact (hf.sub ((hinv.add (continuousOn_const.mul hβ)).smul hu')).add
    (hinv2.smul (hM.clm_apply hu))

private theorem contDiffOn_of_modeSystem {β γ : ℝ → ℝ} (k : ℕ) (σ : ℝ) {I : Set ℝ} (hI : IsOpen I)
    (hI₀ : I ⊆ Ioi 0) {u u' f : ℝ → ℝ²} (hβ : ContinuousOn β I) (hγ : ContinuousOn γ I)
    (hf : ContinuousOn f I)
    (hu : ∀ r ∈ I, HasDerivAt u (u' r) r ∧ HasDerivAt u' (f r - (r⁻¹ + 2 * β r) • u' r +
      (r ^ 2)⁻¹ • modeCoupling k σ (γ r * r ^ 2) (u r)) r) :
    ContDiffOn ℝ 2 u I := by
  refine contDiffOn_two_of_hasDerivAt (u'' := secondDeriv β γ k σ u u' f) hI
    (fun r hr ↦ (hu r hr).1) (fun r hr ↦ (hu r hr).2) ?_
  exact continuousOn_secondDeriv k σ hI₀ hβ hγ hf
    (fun r hr ↦ (hu r hr).1.continuousAt.continuousWithinAt)
    (fun r hr ↦ (hu r hr).2.continuousAt.continuousWithinAt)

private theorem contDiffAt_comp_norm {u : ℝ → ℝ²} {x : ℝ²} (hx : x ≠ 0)
    (hu : ContDiffAt ℝ 2 u ‖x‖) (i : Fin 2) : ContDiffAt ℝ 2 (fun y : ℝ² ↦ u ‖y‖ i) x := by
  have h := (contDiffAt_euclidean.mp hu) i
  exact h.comp x (contDiffAt_norm ℝ hx)

private theorem contDiffAt_angularPower (k : ℕ) {x : ℝ²} (hx : x ≠ 0) :
    ContDiffAt ℝ 2 (angularPower k) x := by
  have h0 : ContDiff ℝ 2 (fun y : ℝ² ↦ (y 0 : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp (by fun_prop : ContDiff ℝ 2 (fun y : ℝ² ↦ y 0))
  have h1 : ContDiff ℝ 2 (fun y : ℝ² ↦ (y 1 : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp (by fun_prop : ContDiff ℝ 2 (fun y : ℝ² ↦ y 1))
  have hn : ContDiffAt ℝ 2 (fun y : ℝ² ↦ (‖y‖ : ℂ)) x :=
    Complex.ofRealCLM.contDiff.contDiffAt.comp x (contDiffAt_norm ℝ hx)
  have hne : (‖x‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hx)
  have h := ((h0.contDiffAt.add (h1.contDiffAt.mul (contDiffAt_const (c := Complex.I)))).mul
    (hn.fun_inv hne)).pow k
  unfold angularPower
  simp only [div_eq_mul_inv]
  exact h

private theorem contDiffAt_modeLift (k : ℕ) (l : ModeType) {u : ℝ → ℝ²} {x : ℝ²} (hx : x ≠ 0)
    (hu : ContDiffAt ℝ 2 u ‖x‖) : ContDiffAt ℝ 2 (modeLift k l u) x := by
  have hA := contDiffAt_angularPower k hx
  have hre : ContDiffAt ℝ 2 (fun y ↦ (angularPower k y).re) x :=
    Complex.reCLM.contDiff.contDiffAt.comp x hA
  have him : ContDiffAt ℝ 2 (fun y ↦ (angularPower k y).im) x :=
    Complex.imCLM.contDiff.contDiffAt.comp x hA
  have hc {g : ℝ² → ℝ} (hg : ContDiffAt ℝ 2 g x) : ContDiffAt ℝ 2 (fun y ↦ (g y : ℂ)) x :=
    Complex.ofRealCLM.contDiff.contDiffAt.comp x hg
  have hu0 := contDiffAt_comp_norm hx hu 0
  have hu1 := contDiffAt_comp_norm hx hu 1
  cases l
  · exact (hc (hu0.mul hre)).add ((hc (hu1.mul him)).mul contDiffAt_const)
  · exact (hc (hu0.mul him)).add ((hc (hu1.mul hre)).mul contDiffAt_const)

private theorem contDiffAt_modeZeroLift {u : ℝ → ℝ²} {x : ℝ²} (hx : x ≠ 0)
    (hu : ContDiffAt ℝ 2 u ‖x‖) : ContDiffAt ℝ 2 (modeZeroLift u) x := by
  have hc {g : ℝ² → ℝ} (hg : ContDiffAt ℝ 2 g x) : ContDiffAt ℝ 2 (fun y ↦ (g y : ℂ)) x :=
    Complex.ofRealCLM.contDiff.contDiffAt.comp x hg
  exact (hc (contDiffAt_comp_norm hx hu 0)).add
    ((hc (contDiffAt_comp_norm hx hu 1)).mul contDiffAt_const)

private theorem exists_polar_representation {x : ℝ²} (hx : x ≠ 0) :
    ∃ r θ : ℝ, 0 < r ∧ polar r θ = x := by
  let z : ℂ := (x 0 : ℂ) + (x 1 : ℂ) * Complex.I
  have hz : ‖z‖ = ‖x‖ := by
    rw [Complex.norm_add_mul_I, EuclideanSpace.norm_eq, Fin.sum_univ_two]
    simp only [Real.norm_eq_abs, sq_abs]
  refine ⟨‖x‖, Complex.arg z, norm_pos_iff.mpr hx, ?_⟩
  ext i
  fin_cases i
  · change ‖x‖ * Real.cos (Complex.arg z) = x 0
    rw [← hz, Complex.norm_mul_cos_arg]
    simp [z]
  · change ‖x‖ * Real.sin (Complex.arg z) = x 1
    rw [← hz, Complex.norm_mul_sin_arg]
    simp [z]

private theorem hasDerivAt_apply {u : ℝ → ℝ²} {u' : ℝ²} {r : ℝ} (h : HasDerivAt u u' r)
    (i : Fin 2) : HasDerivAt (fun s ↦ u s i) (u' i) r :=
  (EuclideanSpace.proj i : ℝ² →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt r h

private theorem hasDerivAt_reIm {p q : ℝ → ℝ} {p' q' φ : ℝ} (a b : ℝ) (hp : HasDerivAt p p' φ)
    (hq : HasDerivAt q q' φ) :
    HasDerivAt (fun φ ↦ ((a * p φ : ℝ) : ℂ) + ((b * q φ : ℝ) : ℂ) * Complex.I)
      (((a * p' : ℝ) : ℂ) + ((b * q' : ℝ) : ℂ) * Complex.I) φ :=
  ((hp.const_mul a).ofReal_comp).add (((hq.const_mul b).ofReal_comp).mul_const Complex.I)

private theorem hasDerivAt_reIm_radial {p q : ℝ → ℝ} {p' q' r : ℝ} (c d : ℝ)
    (hp : HasDerivAt p p' r) (hq : HasDerivAt q q' r) :
    HasDerivAt (fun s ↦ ((p s * c : ℝ) : ℂ) + ((q s * d : ℝ) : ℂ) * Complex.I)
      (((p' * c : ℝ) : ℂ) + ((q' * d : ℝ) : ℂ) * Complex.I) r :=
  ((hp.mul_const c).ofReal_comp).add (((hq.mul_const d).ofReal_comp).mul_const Complex.I)

private theorem hasDerivAt_modeProfile_radial {u : ℝ → ℝ²} {u' : ℝ²} {r : ℝ} (h : HasDerivAt u u' r)
    (k : ℕ) (l : ModeType) (θ : ℝ) :
    HasDerivAt (fun s ↦ modeProfile k l (u s) θ) (modeProfile k l u' θ) r := by
  cases l
  · exact hasDerivAt_reIm_radial _ _ (hasDerivAt_apply h 0) (hasDerivAt_apply h 1)
  · exact hasDerivAt_reIm_radial _ _ (hasDerivAt_apply h 0) (hasDerivAt_apply h 1)

private theorem hasDerivAt_modeZeroProfile {u : ℝ → ℝ²} {u' : ℝ²} {r : ℝ} (h : HasDerivAt u u' r) :
    HasDerivAt (fun s ↦ modeZeroProfile (u s)) (modeZeroProfile u') r :=
  ((hasDerivAt_apply h 0).ofReal_comp).add
    (((hasDerivAt_apply h 1).ofReal_comp).mul_const Complex.I)

private theorem hasDerivAt_cos_mul (k φ : ℝ) :
    HasDerivAt (fun φ ↦ cos (k * φ)) (-k * sin (k * φ)) φ := by
  convert ((hasDerivAt_id' φ).const_mul k).cos using 1
  ring

private theorem hasDerivAt_sin_mul (k φ : ℝ) :
    HasDerivAt (fun φ ↦ sin (k * φ)) (k * cos (k * φ)) φ := by
  convert ((hasDerivAt_id' φ).const_mul k).sin using 1
  ring

private theorem deriv_reIm {p q p' q' p'' q'' : ℝ → ℝ} (a b : ℝ)
    (hp : ∀ φ, HasDerivAt p (p' φ) φ) (hq : ∀ φ, HasDerivAt q (q' φ) φ)
    (hp' : ∀ φ, HasDerivAt p' (p'' φ) φ) (hq' : ∀ φ, HasDerivAt q' (q'' φ) φ) (θ : ℝ) :
    deriv (fun φ ↦ ((a * p φ : ℝ) : ℂ) + ((b * q φ : ℝ) : ℂ) * Complex.I) θ =
        ((a * p' θ : ℝ) : ℂ) + ((b * q' θ : ℝ) : ℂ) * Complex.I ∧
      deriv (deriv fun φ ↦ ((a * p φ : ℝ) : ℂ) + ((b * q φ : ℝ) : ℂ) * Complex.I) θ =
        ((a * p'' θ : ℝ) : ℂ) + ((b * q'' θ : ℝ) : ℂ) * Complex.I := by
  have h1 : deriv (fun φ ↦ ((a * p φ : ℝ) : ℂ) + ((b * q φ : ℝ) : ℂ) * Complex.I) =
      fun φ ↦ ((a * p' φ : ℝ) : ℂ) + ((b * q' φ : ℝ) : ℂ) * Complex.I :=
    funext fun φ ↦ (hasDerivAt_reIm a b (hp φ) (hq φ)).deriv
  rw [h1]
  exact ⟨rfl, (hasDerivAt_reIm a b (hp' θ) (hq' θ)).deriv⟩

private theorem modeSystem_apply_zero (β γ : ℝ → ℝ) (k : ℕ) (σ : ℝ) (u u' f : ℝ → ℝ²) (r : ℝ) :
    secondDeriv β γ k σ u u' f r 0 = f r 0 - (r⁻¹ + 2 * β r) * u' r 0 +
      (r ^ 2)⁻¹ * ((k : ℝ) ^ 2 * u r 0 + 2 * σ * k * u r 1) := by
  simp [secondDeriv, modeCoupling_apply]

private theorem modeSystem_apply_one (β γ : ℝ → ℝ) (k : ℕ) (σ : ℝ) (u u' f : ℝ → ℝ²) (r : ℝ) :
    secondDeriv β γ k σ u u' f r 1 = f r 1 - (r⁻¹ + 2 * β r) * u' r 1 +
      (r ^ 2)⁻¹ * (2 * σ * k * u r 0 + ((k : ℝ) ^ 2 + 2 * (γ r * r ^ 2)) * u r 1) := by
  simp [secondDeriv, modeCoupling_apply]

/-- **Lifting radial solutions** (blueprint F4, (1.20)–(1.23) of the paper). Let `I ⊆ (0, ∞)` be
open, `β`, `γ`, `f` continuous on `I`, and `u` a solution on `I` of
`u'' + (1/r + 2β) u' − r⁻² M u = f` with `M = modeCoupling k σ (γ r²)` and `σ` the sign of type
`l`. Then at each `x` with `|x| ∈ I` the lift `modeLift k l u` is `C²` and
`reducedOp β γ (modeLift k l u) = modeLift k l f`. -/
theorem reducedOp_modeLift {β γ : ℝ → ℝ} (k : ℕ) (l : ModeType) {I : Set ℝ} (hI : IsOpen I)
    (hI₀ : I ⊆ Ioi 0) {u u' f : ℝ → ℝ²} (hβ : ContinuousOn β I) (hγ : ContinuousOn γ I)
    (hf : ContinuousOn f I)
    (hu : ∀ r ∈ I, HasDerivAt u (u' r) r ∧ HasDerivAt u' (f r - (r⁻¹ + 2 * β r) • u' r +
      (r ^ 2)⁻¹ • modeCoupling k l.sign (γ r * r ^ 2) (u r)) r)
    {x : ℝ²} (hx : ‖x‖ ∈ I) :
    ContDiffAt ℝ 2 (modeLift k l u) x ∧ reducedOp β γ (modeLift k l u) x = modeLift k l f x := by
  have hx0 : x ≠ 0 := norm_pos_iff.mp (hI₀ hx)
  have hC2 := contDiffOn_of_modeSystem k l.sign hI hI₀ hβ hγ hf hu
  have hψ : ContDiffAt ℝ 2 (modeLift k l u) x :=
    contDiffAt_modeLift k l hx0 (hC2.contDiffAt (hI.mem_nhds hx))
  refine ⟨hψ, ?_⟩
  obtain ⟨r, θ, hr, rfl⟩ := exists_polar_representation hx0
  rw [EuclideanSpace.norm_polar_of_pos hr] at hx
  rw [reducedOp_polar β γ hr hψ]
  have hd1 : ∀ s ∈ I, deriv (fun s ↦ modeLift k l u (polar s θ)) s =
      modeProfile k l (u' s) θ := fun s hs ↦
    ((hasDerivAt_modeProfile_radial (hu s hs).1 k l θ).congr_of_eventuallyEq
      (eventually_of_mem (Ioi_mem_nhds (hI₀ hs)) fun t ht ↦ modeLift_polar k l u ht θ)).deriv
  have hd2 : deriv (deriv fun s ↦ modeLift k l u (polar s θ)) r =
      modeProfile k l (secondDeriv β γ k l.sign u u' f r) θ := by
    have hev : deriv (fun s ↦ modeLift k l u (polar s θ)) =ᶠ[𝓝 r]
        fun s ↦ modeProfile k l (u' s) θ :=
      eventually_of_mem (hI.mem_nhds hx) hd1
    rw [hev.deriv_eq]
    exact (hasDerivAt_modeProfile_radial (hu r hx).2 k l θ).deriv
  have hang : (fun φ ↦ modeLift k l u (polar r φ)) = fun φ ↦ modeProfile k l (u r) φ :=
    funext fun φ ↦ modeLift_polar k l u hr φ
  rw [hd2, hd1 r hx, hang, modeLift_polar k l u hr θ, modeLift_polar k l f hr θ]
  have hr0 : r ≠ 0 := hr.ne'
  have e0 := modeSystem_apply_zero β γ k l.sign u u' f r
  have e1 := modeSystem_apply_one β γ k l.sign u u' f r
  cases l
  · obtain ⟨h1, h2⟩ := deriv_reIm (u r 0) (u r 1) (hasDerivAt_cos_mul k) (hasDerivAt_sin_mul k)
      (fun φ ↦ (hasDerivAt_sin_mul k φ).const_mul (-(k : ℝ)))
      (fun φ ↦ (hasDerivAt_cos_mul k φ).const_mul (k : ℝ)) θ
    simp only [modeProfile] at h1 h2 ⊢
    rw [h1, h2, e0, e1]
    simp only [ModeType.sign]
    apply Complex.ext <;>
      simp only [Complex.add_re, Complex.sub_re, Complex.mul_re, Complex.mul_im, Complex.add_im,
        Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
        Complex.re_ofNat, Complex.im_ofNat] <;> field_simp <;> ring
  · obtain ⟨h1, h2⟩ := deriv_reIm (u r 0) (u r 1) (hasDerivAt_sin_mul k) (hasDerivAt_cos_mul k)
      (fun φ ↦ (hasDerivAt_cos_mul k φ).const_mul (k : ℝ))
      (fun φ ↦ (hasDerivAt_sin_mul k φ).const_mul (-(k : ℝ))) θ
    simp only [modeProfile] at h1 h2 ⊢
    rw [h1, h2, e0, e1]
    simp only [ModeType.sign]
    apply Complex.ext <;>
      simp only [Complex.add_re, Complex.sub_re, Complex.mul_re, Complex.mul_im, Complex.add_im,
        Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
        Complex.re_ofNat, Complex.im_ofNat] <;> field_simp <;> ring

/-- **Lifting radial solutions, mode `0`** (blueprint F4, (1.20)–(1.21) of the paper). As
`reducedOp_modeLift`, for the system with `k = 0` (where `σ` plays no role) and the lift
`u₁ + i u₂`. -/
theorem reducedOp_modeZeroLift {β γ : ℝ → ℝ} {I : Set ℝ} (hI : IsOpen I) (hI₀ : I ⊆ Ioi 0)
    {u u' f : ℝ → ℝ²} (hβ : ContinuousOn β I) (hγ : ContinuousOn γ I) (hf : ContinuousOn f I)
    (hu : ∀ r ∈ I, HasDerivAt u (u' r) r ∧ HasDerivAt u' (f r - (r⁻¹ + 2 * β r) • u' r +
      (r ^ 2)⁻¹ • modeCoupling 0 1 (γ r * r ^ 2) (u r)) r)
    {x : ℝ²} (hx : ‖x‖ ∈ I) :
    ContDiffAt ℝ 2 (modeZeroLift u) x ∧ reducedOp β γ (modeZeroLift u) x = modeZeroLift f x := by
  have hx0 : x ≠ 0 := norm_pos_iff.mp (hI₀ hx)
  have hC2 := contDiffOn_of_modeSystem 0 1 hI hI₀ hβ hγ hf hu
  have hψ : ContDiffAt ℝ 2 (modeZeroLift u) x :=
    contDiffAt_modeZeroLift hx0 (hC2.contDiffAt (hI.mem_nhds hx))
  refine ⟨hψ, ?_⟩
  obtain ⟨r, θ, hr, rfl⟩ := exists_polar_representation hx0
  rw [EuclideanSpace.norm_polar_of_pos hr] at hx
  rw [reducedOp_polar β γ hr hψ]
  have hd1 : ∀ s ∈ I, deriv (fun s ↦ modeZeroLift u (polar s θ)) s =
      modeZeroProfile (u' s) := fun s hs ↦
    ((hasDerivAt_modeZeroProfile (hu s hs).1).congr_of_eventuallyEq
      (eventually_of_mem (Ioi_mem_nhds (hI₀ hs)) fun t ht ↦ modeZeroLift_polar u ht θ)).deriv
  have hd2 : deriv (deriv fun s ↦ modeZeroLift u (polar s θ)) r =
      modeZeroProfile (secondDeriv β γ 0 1 u u' f r) := by
    have hev : deriv (fun s ↦ modeZeroLift u (polar s θ)) =ᶠ[𝓝 r]
        fun s ↦ modeZeroProfile (u' s) :=
      eventually_of_mem (hI.mem_nhds hx) hd1
    rw [hev.deriv_eq]
    exact (hasDerivAt_modeZeroProfile (hu r hx).2).deriv
  have hang : (fun φ ↦ modeZeroLift u (polar r φ)) = fun _ ↦ modeZeroProfile (u r) :=
    funext fun φ ↦ modeZeroLift_polar u hr φ
  rw [hd2, hd1 r hx, hang, modeZeroLift_polar u hr θ, modeZeroLift_polar f hr θ, deriv_const',
    deriv_const]
  have hr0 : r ≠ 0 := hr.ne'
  have e0 := modeSystem_apply_zero β γ 0 1 u u' f r
  have e1 := modeSystem_apply_one β γ 0 1 u u' f r
  simp only [modeZeroProfile]
  rw [e0, e1]
  apply Complex.ext <;>
    simp only [Complex.add_re, Complex.sub_re, Complex.mul_re, Complex.mul_im, Complex.add_im,
      Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
      Complex.re_ofNat, Complex.im_ofNat, Complex.zero_re, Complex.zero_im, Nat.cast_zero] <;>
    field_simp <;> ring

private theorem continuousOn_coeffs {w : ℝ → ℝ} (hw : IsVortexProfile w) {I : Set ℝ}
    (hI₀ : I ⊆ Ioi 0) :
    ContinuousOn (fun r ↦ deriv w r / w r) I ∧ ContinuousOn (fun r ↦ w r ^ 2) I := by
  have hwI : ContinuousOn w I := hw.contDiffOn.continuousOn.mono hI₀
  exact ⟨(hw.continuousOn_deriv.mono hI₀).div hwI fun r hr ↦ (hw.pos (hI₀ hr)).ne', hwI.pow 2⟩

/-- **Lifting radial solutions for `L`** (blueprint F4). If `u` solves the mode-`k` type-`l`
system (1.23) of the paper on an open `I ⊆ (0, ∞)` with right-hand side `f` continuous on `I`,
then `φ = iW · modeLift k l u` is `C²` near each `x` with `|x| ∈ I` and
`Lφ = iW · modeLift k l f` there. -/
theorem linearizedOp_iW_modeLift {w : ℝ → ℝ} (hw : IsVortexProfile w) (k : ℕ) (l : ModeType)
    {I : Set ℝ} (hI : IsOpen I) (hI₀ : I ⊆ Ioi 0) {u u' f : ℝ → ℝ²} (hf : ContinuousOn f I)
    (hu : ∀ r ∈ I, HasDerivAt u (u' r) r ∧ HasDerivAt u' (f r - (r⁻¹ + 2 * (deriv w r / w r)) •
      u' r + (r ^ 2)⁻¹ • modeCoupling k l.sign (w r ^ 2 * r ^ 2) (u r)) r)
    {x : ℝ²} (hx : ‖x‖ ∈ I) :
    ContDiffAt ℝ 2 (fun y ↦ Complex.I * vortex w y * modeLift k l u y) x ∧
      linearizedOp w (fun y ↦ Complex.I * vortex w y * modeLift k l u y) x =
        Complex.I * vortex w x * modeLift k l f x := by
  have hx0 : x ≠ 0 := norm_pos_iff.mp (hI₀ hx)
  obtain ⟨hβ, hγ⟩ := continuousOn_coeffs hw hI₀
  obtain ⟨hψ, heq⟩ := reducedOp_modeLift (β := fun r ↦ deriv w r / w r)
    (γ := fun r ↦ w r ^ 2) k l hI hI₀ hβ hγ hf hu hx
  have hW : ContDiffAt ℝ 2 (vortex w) x :=
    hw.contDiff_vortex.contDiffAt.of_le (WithTop.coe_le_coe.mpr le_top)
  exact ⟨(contDiffAt_const.mul hW).mul hψ, by rw [linearizedOp_iW_mul hw hx0 hψ, heq]⟩

/-- **Lifting radial solutions for `L`, mode `0`** (blueprint F4). As `linearizedOp_iW_modeLift`
for the mode-`0` system and the lift `u₁ + i u₂`. -/
theorem linearizedOp_iW_modeZeroLift {w : ℝ → ℝ} (hw : IsVortexProfile w) {I : Set ℝ}
    (hI : IsOpen I) (hI₀ : I ⊆ Ioi 0) {u u' f : ℝ → ℝ²} (hf : ContinuousOn f I)
    (hu : ∀ r ∈ I, HasDerivAt u (u' r) r ∧ HasDerivAt u' (f r - (r⁻¹ + 2 * (deriv w r / w r)) •
      u' r + (r ^ 2)⁻¹ • modeCoupling 0 1 (w r ^ 2 * r ^ 2) (u r)) r)
    {x : ℝ²} (hx : ‖x‖ ∈ I) :
    ContDiffAt ℝ 2 (fun y ↦ Complex.I * vortex w y * modeZeroLift u y) x ∧
      linearizedOp w (fun y ↦ Complex.I * vortex w y * modeZeroLift u y) x =
        Complex.I * vortex w x * modeZeroLift f x := by
  have hx0 : x ≠ 0 := norm_pos_iff.mp (hI₀ hx)
  obtain ⟨hβ, hγ⟩ := continuousOn_coeffs hw hI₀
  obtain ⟨hψ, heq⟩ := reducedOp_modeZeroLift (β := fun r ↦ deriv w r / w r)
    (γ := fun r ↦ w r ^ 2) hI hI₀ hβ hγ hf hu hx
  have hW : ContDiffAt ℝ 2 (vortex w) x :=
    hw.contDiff_vortex.contDiffAt.of_le (WithTop.coe_le_coe.mpr le_top)
  exact ⟨(contDiffAt_const.mul hW).mul hψ, by rw [linearizedOp_iW_mul hw hx0 hψ, heq]⟩

/-- `|e^{ikθ}| ≤ 1`: the angular factor of the lifts has modulus at most `1`. -/
theorem norm_angularPower_le_one (k : ℕ) (x : ℝ²) : ‖angularPower k x‖ ≤ 1 := by
  rcases eq_or_ne x 0 with rfl | hx
  · rcases k with _ | k <;> simp [angularPower]
  · obtain ⟨r, θ, hr, rfl⟩ := exists_polar_representation hx
    rw [angularPower_polar k hr, Complex.norm_exp_ofReal_mul_I]

/-- The real part of the lift is bounded by the first radial coefficient. -/
theorem abs_re_modeLift_le (k : ℕ) (l : ModeType) (u : ℝ → ℝ²) (x : ℝ²) :
    |(modeLift k l u x).re| ≤ |u ‖x‖ 0| := by
  have hre := (Complex.abs_re_le_norm (angularPower k x)).trans (norm_angularPower_le_one k x)
  have him := (Complex.abs_im_le_norm (angularPower k x)).trans (norm_angularPower_le_one k x)
  cases l <;> simp [modeLift, abs_mul] <;>
    exact mul_le_of_le_one_right (abs_nonneg _) (by assumption)

/-- The imaginary part of the lift is bounded by the second radial coefficient. -/
theorem abs_im_modeLift_le (k : ℕ) (l : ModeType) (u : ℝ → ℝ²) (x : ℝ²) :
    |(modeLift k l u x).im| ≤ |u ‖x‖ 1| := by
  have hre := (Complex.abs_re_le_norm (angularPower k x)).trans (norm_angularPower_le_one k x)
  have him := (Complex.abs_im_le_norm (angularPower k x)).trans (norm_angularPower_le_one k x)
  cases l <;> simp [modeLift, abs_mul] <;>
    exact mul_le_of_le_one_right (abs_nonneg _) (by assumption)

/-- `|modeLift k l u x| ≤ |u(|x|)|`. -/
theorem norm_modeLift_le (k : ℕ) (l : ModeType) (u : ℝ → ℝ²) (x : ℝ²) :
    ‖modeLift k l u x‖ ≤ ‖u ‖x‖‖ := by
  have h0 := abs_re_modeLift_le k l u x
  have h1 := abs_im_modeLift_le k l u x
  rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), Complex.sq_norm, Complex.normSq_apply,
    EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  simp only [Real.norm_eq_abs, sq_abs]
  nlinarith [sq_abs (modeLift k l u x).re, sq_abs (modeLift k l u x).im,
    abs_nonneg (modeLift k l u x).re, abs_nonneg (modeLift k l u x).im,
    mul_self_le_mul_self (abs_nonneg _) h0, mul_self_le_mul_self (abs_nonneg _) h1,
    sq_abs (u ‖x‖ 0), sq_abs (u ‖x‖ 1)]

/-- `|modeZeroLift u x| ≤ |u(|x|)|`. -/
theorem norm_modeZeroLift_le (u : ℝ → ℝ²) (x : ℝ²) : ‖modeZeroLift u x‖ ≤ ‖u ‖x‖‖ := by
  rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), Complex.sq_norm, Complex.normSq_apply,
    EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  simp [modeZeroLift, modeZeroProfile, Real.norm_eq_abs, pow_two]

/-- A function that is a single mode `k` of type `l` with coefficients `v` on the radii `s` is
the lift of `v` there. -/
theorem modeLift_eq_of_polar {q : ℝ² → ℂ} {k : ℕ} {l : ModeType} {v : ℝ → ℝ²} {s : Set ℝ}
    (hq : ∀ r ∈ s, ∀ θ, q (polar r θ) = modeProfile k l (v r) θ) {x : ℝ²} (hx : x ≠ 0)
    (hxs : ‖x‖ ∈ s) : modeLift k l v x = q x := by
  obtain ⟨r, θ, hr, rfl⟩ := exists_polar_representation hx
  rw [EuclideanSpace.norm_polar_of_pos hr] at hxs
  rw [modeLift_polar k l v hr, hq r hxs θ]

/-- The lift of coefficients continuous on `s ⊆ (0, ∞)` is continuous on `{x | |x| ∈ s}`. -/
theorem continuousOn_modeLift (k : ℕ) (l : ModeType) {u : ℝ → ℝ²} {s : Set ℝ}
    (hs : s ⊆ Ioi 0) (hu : ContinuousOn u s) :
    ContinuousOn (modeLift k l u) {x | ‖x‖ ∈ s} := by
  intro x hx
  have hx0 : x ≠ 0 := norm_pos_iff.mp (hs hx)
  have hA : ContinuousAt (angularPower k) x := (contDiffAt_angularPower k hx0).continuousAt
  have hU : ContinuousWithinAt (fun y : ℝ² ↦ u ‖y‖) {x | ‖x‖ ∈ s} x :=
    (hu ‖x‖ hx).comp continuous_norm.continuousWithinAt fun y hy ↦ hy
  have hU0 : ContinuousWithinAt (fun y : ℝ² ↦ u ‖y‖ 0) {x | ‖x‖ ∈ s} x :=
    ((EuclideanSpace.proj (0 : Fin 2) : ℝ² →L[ℝ] ℝ).continuous.continuousAt).comp_continuousWithinAt
      hU
  have hU1 : ContinuousWithinAt (fun y : ℝ² ↦ u ‖y‖ 1) {x | ‖x‖ ∈ s} x :=
    ((EuclideanSpace.proj (1 : Fin 2) : ℝ² →L[ℝ] ℝ).continuous.continuousAt).comp_continuousWithinAt
      hU
  have hre := (Complex.continuous_re.continuousAt.comp hA).continuousWithinAt (s := {x | ‖x‖ ∈ s})
  have him := (Complex.continuous_im.continuousAt.comp hA).continuousWithinAt (s := {x | ‖x‖ ∈ s})
  cases l
  · exact (Complex.continuous_ofReal.continuousAt.comp_continuousWithinAt (hU0.mul hre)).add
      ((Complex.continuous_ofReal.continuousAt.comp_continuousWithinAt (hU1.mul him)).mul
        continuousWithinAt_const)
  · exact (Complex.continuous_ofReal.continuousAt.comp_continuousWithinAt (hU0.mul him)).add
      ((Complex.continuous_ofReal.continuousAt.comp_continuousWithinAt (hU1.mul hre)).mul
        continuousWithinAt_const)

/-- `psi w (iW ψ) = ψ` off the origin. -/
theorem psi_iW_mul {w : ℝ → ℝ} (hw : IsVortexProfile w) (ψ : ℝ² → ℂ) {x : ℝ²} (hx : x ≠ 0) :
    psi w (fun y ↦ Complex.I * vortex w y * ψ y) x = ψ x := by
  rw [psi, mul_div_cancel_left₀ _ (mul_ne_zero Complex.I_ne_zero (hw.vortex_ne_zero hx))]

/-- The derivative of a pair of scalar functions, as a function into `ℝ²`. -/
theorem hasDerivAt_euclidean_pair {a b : ℝ → ℝ} {a' b' r : ℝ} (ha : HasDerivAt a a' r)
    (hb : HasDerivAt b b' r) :
    HasDerivAt (fun s ↦ (!₂[a s, b s] : ℝ²)) !₂[a', b'] r := by
  have h : HasDerivAt (fun s ↦ ![a s, b s]) ![a', b'] r := by
    refine hasDerivAt_pi.mpr fun i ↦ ?_
    fin_cases i
    · exact ha
    · exact hb
  exact (EuclideanSpace.equiv (Fin 2) ℝ).symm.hasFDerivAt.comp_hasDerivAt r h

/-- A pair of continuous scalar functions is continuous as a function into `ℝ²`. -/
theorem continuousOn_euclidean_pair {f g : ℝ → ℝ} {s : Set ℝ} (hf : ContinuousOn f s)
    (hg : ContinuousOn g s) : ContinuousOn (fun r ↦ (!₂[f r, g r] : ℝ²)) s := by
  refine (PiLp.continuous_toLp 2 _).comp_continuousOn (continuousOn_pi.mpr fun i ↦ ?_)
  fin_cases i
  · simpa using hf
  · simpa using hg

end GLSolvability
