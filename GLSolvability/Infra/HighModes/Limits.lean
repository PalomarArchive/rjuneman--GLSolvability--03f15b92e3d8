/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
import GLSolvability.Infra.Elliptic.Compactness
import GLSolvability.Infra.Fourier.Modes
import GLSolvability.Infra.Profile.Smooth
import GLSolvability.Infra.Profile.TheoremV
import GLSolvability.Statements.LocallyHolder
import GLSolvability.Statements.LinearizedOp
import GLSolvability.Statements.Psi

/-!
# Compactness for the linearized operator and limits of modes

Node D11 of `BLUEPRINT.md`: the glue between E6 and the D-chapter. `L` is E6's operator with
`B = 0` and the zeroth-order term `Q x z = (1 − |W|²) z − 2⟪W, z⟫ W`, which is smooth, so E6 gives
compactness for sequences of solutions of `Lφₙ = Gₙ` (D5, D7, D10). Quotients by `iW` converge
locally uniformly off the origin, and "modes `≥ m`" passes to locally uniform limits of continuous
functions (D5, D7, D10).

## Main results

* `GLSolvability.IsVortexProfile.linearizedOp_compactness`
* `GLSolvability.IsVortexProfile.tendstoLocallyUniformlyOn_psi`
* `GLSolvability.hasModesAtLeast_of_tendstoLocallyUniformlyOn`, from `tendsto_angularMode`
* `GLSolvability.angularMode_comp_smul` (for D8's rescaling)
* `GLSolvability.LocallyHolder.holder_nhds` (E6's Hölder hypothesis from `LocallyHolder`, for D10)
-/

open Set Filter Topology Metric Real
open scoped NNReal InnerProductSpace Laplacian
open MeasureTheory (volume)
open EuclideanSpace (polar)

namespace GLSolvability

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

variable {w : ℝ → ℝ}

/-! ### Helpers -/

/-- A constant sequence converges locally uniformly. -/
private theorem tendstoLocallyUniformlyOn_const_seq {α β ι : Type*} [TopologicalSpace α]
    [UniformSpace β] (f : α → β) (l : Filter ι) (s : Set α) :
    TendstoLocallyUniformlyOn (fun _ : ι ↦ f) f l s :=
  fun _ hu _ _ ↦ ⟨univ, univ_mem, Eventually.of_forall fun _ _ _ ↦ refl_mem_uniformity hu⟩

/-- The zeroth-order coefficient of `L` as an `ℝ`-linear map of `ℂ`:
`Q x z = (1 − |W x|²) z − 2⟪W x, z⟫ W x`. -/
private noncomputable def zerothOrder (w : ℝ → ℝ) (x : ℝ²) : ℂ →L[ℝ] ℂ :=
  (1 - ‖vortex w x‖ ^ 2) • ContinuousLinearMap.id ℝ ℂ
    - (2 : ℝ) • (innerSL ℝ (vortex w x)).smulRight (vortex w x)

private theorem zerothOrder_apply (w : ℝ → ℝ) (x : ℝ²) (z : ℂ) :
    zerothOrder w x z = ((1 - ‖vortex w x‖ ^ 2 : ℝ) : ℂ) * z
      - 2 * (⟪vortex w x, z⟫_ℝ : ℂ) * vortex w x := by
  simp only [zerothOrder, _root_.sub_apply, _root_.smul_apply,
    ContinuousLinearMap.id_apply, ContinuousLinearMap.smulRight_apply, innerSL_apply_apply,
    Complex.real_smul]
  push_cast
  ring

private theorem contDiff_zerothOrder (hw : IsVortexProfile w) :
    ContDiff ℝ 1 (zerothOrder w) := by
  have hW : ContDiff ℝ 1 (vortex w) := hw.contDiff_vortex.of_le (by exact_mod_cast le_top)
  have h1 : ContDiff ℝ 1 fun x ↦ (1 - ‖vortex w x‖ ^ 2 : ℝ) :=
    contDiff_const.sub ((contDiff_norm_sq ℝ).comp hW)
  have h2 : ContDiff ℝ 1 fun x ↦ innerSL ℝ (vortex w x) := (innerSL ℝ).contDiff.comp hW
  exact (h1.smul contDiff_const).sub ((h2.smulRight hW).const_smul (2 : ℝ))

private theorem holder_zerothOrder (hw : IsVortexProfile w) (x : ℝ²) :
    ∃ U ∈ 𝓝 x, ∃ C β : ℝ≥0, 0 < β ∧ HolderOnWith C β (zerothOrder w) U := by
  obtain ⟨K, t, ht, hK⟩ := (contDiff_zerothOrder hw).contDiffAt.exists_lipschitzOnWith
  exact ⟨t, ht, K, 1, one_pos, hK.holderOnWith⟩

private theorem linearizedOp_eq (w : ℝ → ℝ) (φ : ℝ² → ℂ) (x : ℝ²) :
    linearizedOp w φ x = Δ φ x +
      ∑ j : Fin 2, (fun _ _ ↦ (0 : ℂ →L[ℝ] ℂ) : Fin 2 → ℝ² → ℂ →L[ℝ] ℂ) j x
        (fderiv ℝ φ x (EuclideanSpace.single j 1)) + zerothOrder w x (φ x) := by
  simp only [_root_.zero_apply, Finset.sum_const_zero, add_zero, zerothOrder_apply,
    linearizedOp]
  ring

/-! ### Compactness for `L` -/

/-- Blueprint D11 (E6 for `L`): let `Ωₙ` be open sets exhausting the open set `Ω` (every compact
subset of `Ω` lies in `Ωₙ` for all large `n`), `φₙ` be `C²` on `Ωₙ` with `Lφₙ = Gₙ` there, `Gₙ`
continuous on `Ωₙ`, `φₙ` bounded on each compact subset of `Ω` for all large `n`, and `Gₙ → g`
locally uniformly on `Ω` with `g` Hölder near each point of `Ω`. Then a subsequence of `φₙ`
converges locally uniformly on `Ω` to a `C²` solution of `Lφ = g` on `Ω`. -/
theorem IsVortexProfile.linearizedOp_compactness (hw : IsVortexProfile w) {Ω : Set ℝ²}
    (hΩ : IsOpen Ω) {Ωₙ : ℕ → Set ℝ²} (hΩₙ : ∀ n, IsOpen (Ωₙ n))
    (hexh : ∀ K ⊆ Ω, IsCompact K → ∀ᶠ n in atTop, K ⊆ Ωₙ n) {φ G : ℕ → ℝ² → ℂ} {g : ℝ² → ℂ}
    (hφ : ∀ n, ∀ x ∈ Ωₙ n, ContDiffAt ℝ 2 (φ n) x) (hGc : ∀ n, ContinuousOn (G n) (Ωₙ n))
    (hL : ∀ n, ∀ x ∈ Ωₙ n, linearizedOp w (φ n) x = G n x)
    (hbdd : ∀ K ⊆ Ω, IsCompact K → ∃ C : ℝ, ∀ᶠ n in atTop, ∀ x ∈ K, ‖φ n x‖ ≤ C)
    (hlim : TendstoLocallyUniformlyOn G g atTop Ω)
    (hg : ∀ x ∈ Ω, ∃ U ∈ 𝓝 x, ∃ C β : ℝ≥0, 0 < β ∧ HolderOnWith C β g U) :
    ∃ (σ : ℕ → ℕ) (φ' : ℝ² → ℂ), StrictMono σ ∧
      TendstoLocallyUniformlyOn (fun n ↦ φ (σ n)) φ' atTop Ω ∧ ContDiffOn ℝ 2 φ' Ω ∧
      ∀ x ∈ Ω, linearizedOp w φ' x = g x := by
  have hB : ∀ j : Fin 2, ∀ x ∈ Ω, ∃ U ∈ 𝓝 x, ∃ C β : ℝ≥0, 0 < β ∧
      HolderOnWith C β ((fun _ _ ↦ 0 : Fin 2 → ℝ² → ℂ →L[ℝ] ℂ) j) U := fun _ x _ ↦
    ⟨univ, univ_mem, 0, 1, one_pos,
      (LipschitzWith.const (α := ℝ²) (0 : ℂ →L[ℝ] ℂ)).lipschitzOnWith.holderOnWith⟩
  obtain ⟨σ, v, hσ, hconv, hv, heq⟩ := elliptic_compactness (F := ℂ) hΩ hΩₙ hexh (u := φ)
    (fₙ := G) (Bₙ := fun _ _ _ ↦ 0) (Qₙ := fun _ ↦ zerothOrder w) (B := fun _ _ ↦ 0)
    (Q := zerothOrder w) (f := g) hφ (fun _ _ ↦ continuousOn_const)
    (fun _ ↦ (contDiff_zerothOrder hw).continuous.continuousOn) hGc
    (fun n x hx ↦ (linearizedOp_eq w (φ n) x).symm.trans (hL n x hx)) hbdd
    (fun _ ↦ tendstoLocallyUniformlyOn_const_seq _ _ _) (tendstoLocallyUniformlyOn_const_seq _ _ _)
    hlim hB (fun x _ ↦ holder_zerothOrder hw x) hg
  exact ⟨σ, v, hσ, hconv, hv, fun x hx ↦ (linearizedOp_eq w v x).trans (heq x hx)⟩

/-! ### Quotients by `iW` -/

/-- Blueprint D11: if `φᵢ → φ` locally uniformly on an open set `Ω`, then `φᵢ/(iW) → φ/(iW)`
locally uniformly on `Ω \ {0}`. -/
theorem IsVortexProfile.tendstoLocallyUniformlyOn_psi (hw : IsVortexProfile w) {ι : Type*}
    {l : Filter ι} {Ω : Set ℝ²} (hΩ : IsOpen Ω) {φ : ι → ℝ² → ℂ} {φ' : ℝ² → ℂ}
    (h : TendstoLocallyUniformlyOn φ φ' l Ω) :
    TendstoLocallyUniformlyOn (fun i ↦ psi w (φ i)) (psi w φ') l (Ω \ {0}) := by
  have hc : ContinuousOn (fun x ↦ (Complex.I * vortex w x)⁻¹) {0}ᶜ :=
    (continuous_const.mul hw.contDiff_vortex.continuous).continuousOn.inv₀
      fun x hx ↦ mul_ne_zero Complex.I_ne_zero (hw.vortex_ne_zero hx)
  rw [tendstoLocallyUniformlyOn_iff_forall_isCompact (hΩ.sdiff isClosed_singleton)]
  intro K hK hKc
  have hKΩ : K ⊆ Ω := hK.trans sdiff_subset
  have hK0 : K ⊆ {0}ᶜ := fun x hx ↦ (hK hx).2
  obtain ⟨M, hM⟩ := hKc.exists_bound_of_continuousOn (hc.mono hK0)
  have hu := (tendstoLocallyUniformlyOn_iff_forall_isCompact hΩ).mp h K hKΩ hKc
  rw [Metric.tendstoUniformlyOn_iff] at hu ⊢
  intro ε hε
  have hM1 : 0 < max M 1 := lt_max_of_lt_right one_pos
  filter_upwards [hu (ε / max M 1) (div_pos hε hM1)] with i hi x hx
  have h1 := hi x hx
  have h2 : ‖(Complex.I * vortex w x)⁻¹‖ ≤ max M 1 := (hM x hx).trans (le_max_left _ _)
  rw [dist_eq_norm] at h1 ⊢
  simp only [psi, div_eq_mul_inv]
  rw [← sub_mul, norm_mul]
  calc ‖φ' x - φ i x‖ * ‖(Complex.I * vortex w x)⁻¹‖ ≤ ‖φ' x - φ i x‖ * max M 1 := by gcongr
    _ < ε / max M 1 * max M 1 := by gcongr
    _ = ε := div_mul_cancel₀ _ hM1.ne'

/-! ### Modes under limits -/

/-- Joint continuity of polar coordinates, copied from `Modes.lean`. -/
private theorem continuous_polar : Continuous (Function.uncurry polar) := by
  change Continuous (fun p : ℝ × ℝ ↦ (!₂[p.1 * cos p.2, p.1 * sin p.2] : ℝ²))
  fun_prop

/-- Copied from `Modes.lean`, where it is private. -/
private theorem continuous_slice {q : ℝ² → ℂ} {r : ℝ} (hr : 0 < r)
    (hq : ContinuousOn q (sphere 0 r)) : Continuous (fun θ ↦ q (polar r θ)) := by
  rw [← continuousOn_univ]
  exact hq.comp (continuous_polar.comp (continuous_const.prodMk continuous_id)).continuousOn
    (fun θ _ ↦ by simp [EuclideanSpace.norm_polar, abs_of_pos hr])

/-- An exponential at integer frequency (copied from `Modes.lean`, where it is private). -/
private noncomputable def frequency (j : ℤ) (θ : ℝ) : ℂ := Complex.exp (j * θ * Complex.I)

/-- Copied from `Modes.lean`, where it is private. -/
private theorem continuous_frequency (j : ℤ) : Continuous (frequency j) := by
  unfold frequency
  fun_prop

/-- Copied from `Modes.lean`, where it is private. -/
private theorem frequency_eq_fourier (j : ℤ) (θ : ℝ) :
    frequency j θ = @fourier (2 * π) j (θ : AddCircle (2 * π)) := by
  rw [fourier_coe_apply, frequency, Complex.ofReal_mul, Complex.ofReal_ofNat]
  congr 1
  field_simp [Real.pi_ne_zero]

/-- Copied from `Modes.lean`, where it is private. -/
private theorem coeff_eq_integral (g : ℝ → ℂ) (j : ℤ) :
    fourierCoeffOn (neg_lt_self pi_pos) g j =
      (2 * π)⁻¹ • ∫ θ in -π..π, frequency (-j) θ * g θ := by
  rw [fourierCoeffOn_eq_integral, show π - -π = 2 * π by ring, one_div]
  simp only [← frequency_eq_fourier, smul_eq_mul]

private theorem norm_frequency (j : ℤ) (θ : ℝ) : ‖frequency j θ‖ = 1 := by
  rw [frequency, show (j : ℂ) * (θ : ℂ) = ((j * θ : ℝ) : ℂ) by push_cast; rfl]
  exact Complex.norm_exp_ofReal_mul_I _

/-- The angular modes converge under uniform convergence on the circle, for functions eventually
continuous on it. -/
theorem tendsto_angularMode {ι : Type*} {l : Filter ι} [l.NeBot] {q : ι → ℝ² → ℂ}
    {q' : ℝ² → ℂ} {r : ℝ} (hr : 0 < r) (h : TendstoUniformlyOn q q' l (sphere 0 r))
    (hc : ∀ᶠ i in l, ContinuousOn (q i) (sphere 0 r)) (j : ℤ) :
    Tendsto (fun i ↦ angularMode (q i) j r) l (𝓝 (angularMode q' j r)) := by
  have hg' : Continuous fun θ ↦ q' (polar r θ) :=
    continuous_slice hr (h.continuousOn hc.frequently)
  rw [Metric.tendsto_nhds]
  intro ε hε
  rw [Metric.tendstoUniformlyOn_iff] at h
  filter_upwards [h (ε / 2) (half_pos hε), hc] with i hi hci
  have hg := continuous_slice hr hci
  have hi₁ : IntervalIntegrable (fun θ ↦ frequency (-j) θ * q i (polar r θ)) volume (-π) π :=
    ((continuous_frequency _).mul hg).intervalIntegrable _ _
  have hi₂ : IntervalIntegrable (fun θ ↦ frequency (-j) θ * q' (polar r θ)) volume (-π) π :=
    ((continuous_frequency _).mul hg').intervalIntegrable _ _
  rw [dist_eq_norm, angularMode, angularMode, coeff_eq_integral, coeff_eq_integral, ← smul_sub,
    ← intervalIntegral.integral_sub hi₁ hi₂]
  have hb : ∀ θ ∈ uIoc (-π) π, ‖frequency (-j) θ * q i (polar r θ) -
      frequency (-j) θ * q' (polar r θ)‖ ≤ ε / 2 := by
    intro θ _
    rw [← mul_sub, norm_mul, norm_frequency, one_mul, ← dist_eq_norm, dist_comm]
    refine (hi _ ?_).le
    rw [mem_sphere_zero_iff_norm, EuclideanSpace.norm_polar, abs_of_pos hr]
  have hI := intervalIntegral.norm_integral_le_of_norm_le_const hb
  rw [show π - -π = 2 * π by ring, abs_of_pos two_pi_pos] at hI
  rw [norm_smul, norm_inv, Real.norm_of_nonneg two_pi_pos.le]
  calc (2 * π)⁻¹ * ‖∫ θ in -π..π, (frequency (-j) θ * q i (polar r θ) -
        frequency (-j) θ * q' (polar r θ))‖ ≤ (2 * π)⁻¹ * (ε / 2 * (2 * π)) := by gcongr
    _ = ε / 2 := by field_simp
    _ < ε := half_lt_self hε

/-- Blueprint D11: modes `≥ m` pass to locally uniform limits. If `qᵢ → q` locally uniformly on an
open set `Ω` containing the circles of radii `r ∈ s` (`r > 0`), and for each such `r`, eventually
`qᵢ` is continuous on the circle of radius `r` with modes `≥ m` there, then `q'` has modes `≥ m`
on `s`. -/
theorem hasModesAtLeast_of_tendstoLocallyUniformlyOn {ι : Type*} {l : Filter ι} [l.NeBot]
    {Ω : Set ℝ²} (_hΩ : IsOpen Ω) {q : ι → ℝ² → ℂ} {q' : ℝ² → ℂ} {m : ℕ} {s : Set ℝ}
    (hs : ∀ r ∈ s, 0 < r ∧ sphere (0 : ℝ²) r ⊆ Ω) (h : TendstoLocallyUniformlyOn q q' l Ω)
    (hc : ∀ r ∈ s, ∀ᶠ i in l, ContinuousOn (q i) (sphere 0 r))
    (hm : ∀ r ∈ s, ∀ᶠ i in l, HasModesAtLeast (q i) m {r}) :
    HasModesAtLeast q' m s := by
  intro r hr j hj
  obtain ⟨hr0, hsub⟩ := hs r hr
  have hu : TendstoUniformlyOn q q' l (sphere 0 r) :=
    (tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact (isCompact_sphere 0 r)).mp
      (h.mono hsub)
  have hz : ∀ᶠ i in l, angularMode (q i) j r = 0 :=
    (hm r hr).mono fun i hi ↦ hi r (mem_singleton r) j hj
  exact tendsto_nhds_unique (tendsto_angularMode hr0 hu (hc r hr) j)
    (tendsto_const_nhds.congr' (hz.mono fun i hi ↦ hi.symm))

/-! ### Rescaling and local Hölder bounds -/

/-- Dilations act on the angular modes by scaling the radius (for D8's rescaling). -/
theorem angularMode_comp_smul (q : ℝ² → ℂ) (c r : ℝ) (j : ℤ) :
    angularMode (fun y ↦ q (c • y)) j r = angularMode q j (c * r) := by
  have h (θ : ℝ) : c • polar r θ = polar (c * r) θ := by
    ext i
    fin_cases i <;> simp [polar, mul_assoc]
  simp only [angularMode, h]

/-- E6's local Hölder hypothesis from `LocallyHolder` (for D10, `g = H`). -/
theorem LocallyHolder.holder_nhds {h : ℝ² → ℂ} (hh : LocallyHolder h) (x : ℝ²) :
    ∃ U ∈ 𝓝 x, ∃ C β : ℝ≥0, 0 < β ∧ HolderOnWith C β h U := by
  obtain ⟨β, hβ, -, hK⟩ := hh
  obtain ⟨C, hC⟩ := hK _ (isCompact_closedBall x 1)
  exact ⟨closedBall x 1, closedBall_mem_nhds x one_pos, C, β, hβ, hC⟩

end GLSolvability
