/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GLSolvability.Proof.ModeZero.Solvability
public import GLSolvability.Proof.ModeOne.TypeOne
public import GLSolvability.Proof.ModeOne.TypeTwo
public import GLSolvability.Proof.ModeOne.NoOrthogonality
public import GLSolvability.Proof.HigherModes.ModeTwo
public import GLSolvability.Proof.ModeRemainder.PlaneLimit
public import GLSolvability.Proof.Fourier.LowModesBounds
public import GLSolvability.Proof.Fourier.Pairing
public import GLSolvability.Statements.SatisfiesOrthogonality
public import GLSolvability.Statements.NormStar

/-!
# Assembly of the modes

Node X1 of `BLUEPRINT.md`. For locally Hölder `h` with `‖h‖_** < ∞`, F6 writes
`h = h⁰ + h¹₁ + h²₁ + h¹₂ + h²₂ + H` (mode `0`, the two types of modes `1` and `2`, and the
remainder `H` with modes `≥ 3`), each piece locally Hölder with `‖·‖_** ≤ C₀ ‖h‖_**`. The solutions
of Z7 (mode `0`), T9/T10 or T11 (mode `1`), H8 (mode `2`) and D10 (modes `≥ 3`) add up (`L` is
additive) to a solution of `Lφ = h`. Under the orthogonality conditions (which pass to the mode-one
pieces, F7) the sum satisfies `‖φ‖_* ≤ C ‖h‖_**` (Theorem A); in general it satisfies the bounds
of Theorem B, using `log² r ≤ C r` for `r ≥ 2`.

## Main results

* `GLSolvability.IsVortexProfile.exists_solution_of_orthogonal`: Theorem A for one profile.
* `GLSolvability.IsVortexProfile.exists_solution`: Theorem B for one profile.
-/

@[expose] public section

open Set Real MeasureTheory
open scoped NNReal ENNReal InnerProductSpace

namespace GLSolvability

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

variable {w : ℝ → ℝ}

/-! ### Sums of solutions -/

/-- `L` is additive on `C²` functions. -/
private theorem linearizedOp_add {φ χ : ℝ² → ℂ} (hφ : ContDiff ℝ 2 φ) (hχ : ContDiff ℝ 2 χ)
    (x : ℝ²) : linearizedOp w (φ + χ) x = linearizedOp w φ x + linearizedOp w χ x := by
  simp only [linearizedOp, hφ.contDiffAt.laplacian_add hχ.contDiffAt, Pi.add_apply,
    inner_add_right]
  push_cast
  ring

/-- The sum of two solutions solves the equation with the sum of the data. -/
private theorem solution_add {φ χ g k : ℝ² → ℂ} (hφ : ContDiff ℝ 2 φ) (hχ : ContDiff ℝ 2 χ)
    (hg : ∀ x, linearizedOp w φ x = g x) (hk : ∀ x, linearizedOp w χ x = k x) :
    ContDiff ℝ 2 (φ + χ) ∧ ∀ x, linearizedOp w (φ + χ) x = g x + k x :=
  ⟨hφ.add hχ, fun x ↦ by rw [linearizedOp_add hφ hχ, hg, hk]⟩

/-! ### The bounds of Theorem B -/

/-- The bounds (1.18) of Theorem B with constant `K` and datum norm `N`. -/
private def BBounds (w : ℝ → ℝ) (φ : ℝ² → ℂ) (K N : ℝ≥0∞) : Prop :=
  (⨆ (x : ℝ²) (_ : 0 < ‖x‖ ∧ ‖x‖ ≤ 2), ‖psi w φ x‖ₑ) ≤ K * N ∧
    ∀ x : ℝ², 2 ≤ ‖x‖ → ‖(psi w φ x).re‖ₑ ≤ K * ‖x‖ₑ * N ∧ ‖(psi w φ x).im‖ₑ ≤ K * N

private theorem BBounds.add {φ χ : ℝ² → ℂ} {K K' N : ℝ≥0∞} (h₁ : BBounds w φ K N)
    (h₂ : BBounds w χ K' N) : BBounds w (φ + χ) (K + K') N := by
  rw [BBounds, psi_add]
  refine ⟨iSup₂_le fun x hx ↦ ?_, fun x hx ↦ ⟨?_, ?_⟩⟩
  · refine (eNorm_add_le _ _).trans ((add_le_add ?_ ?_).trans (add_mul K K' N).ge)
    · exact (le_iSup₂ (f := fun x (_ : 0 < ‖x‖ ∧ ‖x‖ ≤ 2) ↦ ‖psi w φ x‖ₑ) x hx).trans h₁.1
    · exact (le_iSup₂ (f := fun x (_ : 0 < ‖x‖ ∧ ‖x‖ ≤ 2) ↦ ‖psi w χ x‖ₑ) x hx).trans h₂.1
  · rw [Pi.add_apply, Complex.add_re, add_mul, add_mul]
    exact (eNorm_add_le _ _).trans (add_le_add (h₁.2 x hx).1 (h₂.2 x hx).1)
  · rw [Pi.add_apply, Complex.add_im, add_mul]
    exact (eNorm_add_le _ _).trans (add_le_add (h₁.2 x hx).2 (h₂.2 x hx).2)

private theorem BBounds.mono {φ : ℝ² → ℂ} {K K' M N : ℝ≥0∞} (h : BBounds w φ K M)
    (hK : K ≤ K') (hM : M ≤ N) : BBounds w φ K' N := by
  refine ⟨h.1.trans (mul_le_mul' hK hM), fun x hx ↦ ⟨?_, ?_⟩⟩
  · exact (h.2 x hx).1.trans (mul_le_mul' (mul_le_mul' hK le_rfl) hM)
  · exact (h.2 x hx).2.trans (mul_le_mul' hK hM)

/-- `log² r ≤ 4r` for `r ≥ 1`. -/
private theorem log_sq_le {r : ℝ} (hr : 1 ≤ r) : Real.log r ^ 2 ≤ 4 * r := by
  have h0 : 0 ≤ Real.log r := Real.log_nonneg hr
  have hs : 0 < √r := Real.sqrt_pos.mpr (by linarith)
  have h1 : Real.log r ≤ 2 * √r := by
    have := Real.log_le_sub_one_of_pos hs
    rw [Real.log_sqrt (by linarith)] at this
    linarith
  calc Real.log r ^ 2 ≤ (2 * √r) ^ 2 := pow_le_pow_left₀ h0 h1 2
    _ = 4 * r := by rw [mul_pow, Real.sq_sqrt (by linarith)]; norm_num

/-- A bound on `‖φ‖_*` gives the bounds of Theorem B, by `log² r ≤ 4r`. -/
private theorem bBounds_of_normStar {φ : ℝ² → ℂ} {K N : ℝ≥0∞} (h : normStar w φ ≤ K * N) :
    BBounds w φ (4 * K) N := by
  have hle : K * N ≤ 4 * K * N := mul_le_mul' (le_mul_of_one_le_left' (by norm_num)) le_rfl
  have h₁ : (⨆ (x : ℝ²) (_ : 0 < ‖x‖ ∧ ‖x‖ ≤ 2), ‖psi w φ x‖ₑ) ≤ normStar w φ := by
    unfold normStar
    exact le_add_right (le_add_right le_rfl)
  have h₂ : ∀ x : ℝ², 2 ≤ ‖x‖ →
      ENNReal.ofReal (|(psi w φ x).re| / Real.log ‖x‖ ^ 2) ≤ normStar w φ := fun x hx ↦ by
    unfold normStar
    exact le_add_right (le_add_left (le_iSup₂ (f := fun x (_ : 2 ≤ ‖x‖) ↦
      ENNReal.ofReal (|(psi w φ x).re| / Real.log ‖x‖ ^ 2)) x hx))
  have h₃ : ∀ x : ℝ², 2 ≤ ‖x‖ → ‖(psi w φ x).im‖ₑ ≤ normStar w φ := fun x hx ↦ by
    unfold normStar
    exact le_add_left (le_iSup₂ (f := fun x (_ : 2 ≤ ‖x‖) ↦ ‖(psi w φ x).im‖ₑ) x hx)
  refine ⟨(h₁.trans h).trans hle, fun x hx ↦ ⟨?_, (h₃ x hx).trans (h.trans hle)⟩⟩
  have hL : 0 < Real.log ‖x‖ ^ 2 := pow_pos (Real.log_pos (by linarith)) 2
  have e : ‖(psi w φ x).re‖ₑ = ENNReal.ofReal (Real.log ‖x‖ ^ 2) *
      ENNReal.ofReal (|(psi w φ x).re| / Real.log ‖x‖ ^ 2) := by
    rw [← ENNReal.ofReal_mul hL.le, mul_div_cancel₀ _ hL.ne', Real.eNorm_eq_ofReal_abs]
  have hl : ENNReal.ofReal (Real.log ‖x‖ ^ 2) ≤ 4 * ‖x‖ₑ := by
    rw [← ofReal_norm, ← ENNReal.ofReal_ofNat 4, ← ENNReal.ofReal_mul (by norm_num)]
    exact ENNReal.ofReal_le_ofReal (log_sq_le (by linarith))
  rw [e]
  calc _ ≤ 4 * ‖x‖ₑ * (K * N) := mul_le_mul' hl ((h₂ x hx).trans h)
    _ = 4 * K * ‖x‖ₑ * N := by ring

/-! ### The pieces other than mode one -/

/-- The bound `‖φ‖_* ≤ C ‖g‖_** ≤ C c ‖h‖_**` for a piece `g` with `‖g‖_** ≤ c ‖h‖_**`. -/
private theorem normStar_le_of_piece {φ g h : ℝ² → ℂ} {C : ℝ≥0∞} {c : ℝ≥0∞}
    (hφ : normStar w φ ≤ C * normStarStar w g) (hg : normStarStar w g ≤ c * normStarStar w h) :
    normStar w φ ≤ C * c * normStarStar w h :=
  hφ.trans ((mul_le_mul' le_rfl hg).trans (mul_assoc C c _).ge)

/-- Mode two, with `‖·‖_*` (H8 and T9's `normStar_le_of_norm_psi_le`). -/
private theorem exists_modeTwo (hw : IsVortexProfile w) :
    ∃ K : ℝ≥0, ∀ (l : ModeType) (h : ℝ² → ℂ), LocallyHolder h → normStarStar w h < ⊤ →
      ∃ φ : ℝ² → ℂ, ContDiff ℝ 2 φ ∧
        (∀ x, linearizedOp w φ x = lowModeProjection 2 l h x) ∧
        normStar w φ ≤ K * 2 * normStarStar w h := by
  obtain ⟨C, hC, H⟩ := mode_two_solvability hw
  refine ⟨(C * (2 + (Real.log 2 ^ 2)⁻¹)).toNNReal, fun l h hh hfin ↦ ?_⟩
  have hg := hw.normStarStar_lowModeProjection_le hh.continuous 2 l
  have hne : normStarStar w (lowModeProjection 2 l h) ≠ ⊤ :=
    ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofNat_ne_top hfin.ne) hg
  obtain ⟨φ, hφ, hL, hb⟩ := H l _ (locallyHolder_lowModeProjection hh 2 l) hne
    ⟨modeCoeff (psi w h) 2 l, fun r hr θ ↦
      hw.psi_lowModeProjection_polar hh.continuous (by norm_num) l hr θ⟩
  exact ⟨φ, hφ, hL, normStar_le_of_piece (normStar_le_of_norm_psi_le hC hne hb) hg⟩

/-- **The pieces other than mode one**: `L φ = h − h¹₁ − h²₁` with `‖φ‖_* ≤ C ‖h‖_**`, from Z7
(mode `0`), H8 (mode `2`) and D10 (modes `≥ 3`). -/
private theorem exists_rest (hw : IsVortexProfile w) :
    ∃ C : ℝ≥0, ∀ h : ℝ² → ℂ, LocallyHolder h → normStarStar w h < ⊤ →
      ∃ φ : ℝ² → ℂ, ContDiff ℝ 2 φ ∧
        (∀ x, linearizedOp w φ x =
          h x - (lowModeProjection 1 .one h x + lowModeProjection 1 .two h x)) ∧
        normStar w φ ≤ C * normStarStar w h := by
  obtain ⟨C₀, H₀⟩ := mode_zero_solvability hw
  obtain ⟨K₂, H₂⟩ := exists_modeTwo hw
  obtain ⟨C₃, hC₃, H₃⟩ := IsVortexProfile.high_mode_solvability hw
  set K₃ : ℝ≥0 := (C₃ * (2 + (Real.log 2 ^ 2)⁻¹)).toNNReal
  refine ⟨C₀ + K₂ * 2 + K₂ * 2 + K₃ * 10, fun h hh hfin ↦ ?_⟩
  have hc := hh.continuous
  -- mode `0` (Z7)
  have g₀ := hw.normStarStar_modeZeroProjection_le hc
  obtain ⟨φ₀, hφ₀, hL₀, hb₀⟩ := H₀ _ (locallyHolder_modeZeroProjection hh) (g₀.trans_lt hfin)
    ⟨modeZeroCoeff (psi w h), fun r hr θ ↦ hw.psi_modeZeroProjection_polar hc hr θ⟩
  -- mode `2` (H8)
  obtain ⟨φ₁, hφ₁, hL₁, hb₁⟩ := H₂ .one h hh hfin
  obtain ⟨φ₂, hφ₂, hL₂, hb₂⟩ := H₂ .two h hh hfin
  -- modes `≥ 3` (D10)
  have g₃ := hw.normStarStar_highModeRemainder_le hc
  have hne₃ : normStarStar w (highModeRemainder h) ≠ ⊤ :=
    ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofNat_ne_top hfin.ne) g₃
  obtain ⟨φ₃, hφ₃, hL₃, hb₃⟩ := H₃ _ (locallyHolder_highModeRemainder hh) hne₃
    (hw.hasModesAtLeast_highModeRemainder hc)
  have hb₃' := normStar_le_of_piece (normStar_le_of_norm_psi_le hC₃ hne₃ hb₃) g₃
  -- the sum
  obtain ⟨s₁, L₁⟩ := solution_add hφ₀ hφ₁ hL₀ hL₁
  obtain ⟨s₂, L₂⟩ := solution_add s₁ hφ₂ L₁ hL₂
  obtain ⟨s₃, L₃⟩ := solution_add s₂ hφ₃ L₂ hL₃
  refine ⟨φ₀ + φ₁ + φ₂ + φ₃, s₃, fun x ↦ ?_, ?_⟩
  · rw [L₃, highModeRemainder_eq_sub]
    ring
  · refine (normStar_add_le w _ _).trans (add_le_add ((normStar_add_le w _ _).trans
      (add_le_add (normStar_add_le w _ _) le_rfl)) le_rfl) |>.trans ?_
    refine (add_le_add (add_le_add (add_le_add (hb₀.trans (mul_le_mul' le_rfl g₀)) hb₁) hb₂)
      hb₃').trans (le_of_eq ?_)
    push_cast
    ring

/-! ### Theorems A and B -/

/-- **Theorem A for one profile** (blueprint X1; Theorem 1.1 of the paper): there is `C > 0` such
that for every locally Hölder `h` with `‖h‖_** < ∞` satisfying the orthogonality conditions,
`Lφ = h` has a solution `φ ∈ C²(ℝ²)` with `‖φ‖_* ≤ C ‖h‖_**`. -/
theorem IsVortexProfile.exists_solution_of_orthogonal (hw : IsVortexProfile w) :
    ∃ C : ℝ≥0, 0 < C ∧ ∀ h : ℝ² → ℂ, LocallyHolder h → normStarStar w h < ⊤ →
      SatisfiesOrthogonality w h →
      ∃ φ : ℝ² → ℂ, ContDiff ℝ 2 φ ∧ (∀ x, linearizedOp w φ x = h x) ∧
        normStar w φ ≤ C * normStarStar w h := by
  obtain ⟨C₀, H₀⟩ := exists_rest hw
  obtain ⟨C₁, H₁⟩ := mode_one_type_one_solvability hw
  obtain ⟨C₂, H₂⟩ := mode_one_type_two_solvability hw
  refine ⟨C₀ + C₁ * 2 + C₂ * 2 + 1, by positivity,
    fun h hh hfin hor ↦ ?_⟩
  have hc := hh.continuous
  have hne := hfin.ne
  obtain ⟨φ₀, hφ₀, hL₀, hb₀⟩ := H₀ h hh hfin
  -- mode `1`, type `1` (T9), orthogonal to `∂₂W` (F7, `j = 1`)
  have g₁ := hw.normStarStar_lowModeProjection_le hc 1 .one
  obtain ⟨φ₁, hφ₁, hL₁, hb₁⟩ := H₁ _ (locallyHolder_lowModeProjection hh 1 .one)
    (g₁.trans_lt (ENNReal.mul_lt_top ENNReal.ofNat_lt_top hfin))
    ⟨modeCoeff (psi w h) 1 .one, fun r hr θ ↦
      hw.psi_lowModeProjection_polar hc le_rfl .one hr θ⟩
    ((hw.integral_inner_lowModeProjection_one hh hne).trans (hor 1).2)
  -- mode `1`, type `2` (T10), orthogonal to `∂₁W` (F7, `j = 0`)
  have g₂ := hw.normStarStar_lowModeProjection_le hc 1 .two
  obtain ⟨φ₂, hφ₂, hL₂, hb₂⟩ := H₂ _ (locallyHolder_lowModeProjection hh 1 .two)
    (g₂.trans_lt (ENNReal.mul_lt_top ENNReal.ofNat_lt_top hfin))
    ⟨modeCoeff (psi w h) 1 .two, fun r hr θ ↦
      hw.psi_lowModeProjection_polar hc le_rfl .two hr θ⟩
    ((hw.integral_inner_lowModeProjection_two hh hne).trans (hor 0).2)
  obtain ⟨s₁, L₁⟩ := solution_add hφ₀ hφ₁ hL₀ hL₁
  obtain ⟨s₂, L₂⟩ := solution_add s₁ hφ₂ L₁ hL₂
  refine ⟨φ₀ + φ₁ + φ₂, s₂, fun x ↦ by rw [L₂]; ring, ?_⟩
  refine (normStar_add_le w _ _).trans (add_le_add (normStar_add_le w _ _) le_rfl) |>.trans ?_
  refine (add_le_add (add_le_add hb₀ (normStar_le_of_piece hb₁ g₁))
    (normStar_le_of_piece hb₂ g₂)).trans ?_
  calc _ = ((C₀ + C₁ * 2 + C₂ * 2 : ℝ≥0) : ℝ≥0∞) * normStarStar w h := by push_cast; ring
    _ ≤ _ := mul_le_mul' (by exact_mod_cast le_self_add) le_rfl

/-- **Theorem B for one profile** (blueprint X1; Remark 1.2 of the paper, with a bound near the
origin): there is `C > 0` such that for every locally Hölder `h` with `‖h‖_** < ∞`, `Lφ = h` has a
solution `φ ∈ C²(ℝ²)` with `|ψ| ≤ C ‖h‖_**` on `0 < |x| ≤ 2`, and `|ψ₁| ≤ C |x| ‖h‖_**`,
`|ψ₂| ≤ C ‖h‖_**` on `|x| ≥ 2`. -/
theorem IsVortexProfile.exists_solution (hw : IsVortexProfile w) :
    ∃ C : ℝ≥0, 0 < C ∧ ∀ h : ℝ² → ℂ, LocallyHolder h → normStarStar w h < ⊤ →
      ∃ φ : ℝ² → ℂ, ContDiff ℝ 2 φ ∧ (∀ x, linearizedOp w φ x = h x) ∧
        (⨆ (x : ℝ²) (_ : 0 < ‖x‖ ∧ ‖x‖ ≤ 2), ‖psi w φ x‖ₑ) ≤ C * normStarStar w h ∧
        ∀ x : ℝ², 2 ≤ ‖x‖ →
          ‖(psi w φ x).re‖ₑ ≤ C * ‖x‖ₑ * normStarStar w h ∧
          ‖(psi w φ x).im‖ₑ ≤ C * normStarStar w h := by
  obtain ⟨C₀, H₀⟩ := exists_rest hw
  obtain ⟨C₁, H₁⟩ := mode_one_without_orthogonality hw
  refine ⟨4 * C₀ + C₁ * 2 + C₁ * 2 + 1, by positivity,
    fun h hh hfin ↦ ?_⟩
  have hc := hh.continuous
  obtain ⟨φ₀, hφ₀, hL₀, hb₀⟩ := H₀ h hh hfin
  -- mode `1`, both types (T11)
  have piece : ∀ l : ModeType, ∃ φ : ℝ² → ℂ, ContDiff ℝ 2 φ ∧
      (∀ x, linearizedOp w φ x = lowModeProjection 1 l h x) ∧
      BBounds w φ (C₁ * 2) (normStarStar w h) := fun l ↦ by
    have g := hw.normStarStar_lowModeProjection_le hc 1 l
    obtain ⟨φ, hφ, hL, hA, hB⟩ := H₁ l _ (locallyHolder_lowModeProjection hh 1 l)
      (g.trans_lt (ENNReal.mul_lt_top ENNReal.ofNat_lt_top hfin))
      ⟨modeCoeff (psi w h) 1 l, fun r hr θ ↦ hw.psi_lowModeProjection_polar hc le_rfl l hr θ⟩
    refine ⟨φ, hφ, hL, ?_⟩
    have hbb : BBounds w φ C₁ (normStarStar w (lowModeProjection 1 l h)) := ⟨hA, hB⟩
    refine ⟨hbb.1.trans ?_, fun x hx ↦ ⟨(hbb.2 x hx).1.trans ?_, (hbb.2 x hx).2.trans ?_⟩⟩
    · exact (mul_le_mul' le_rfl g).trans (mul_assoc _ _ _).ge
    · exact (mul_le_mul' le_rfl g).trans (le_of_eq (by ring))
    · exact (mul_le_mul' le_rfl g).trans (mul_assoc _ _ _).ge
  obtain ⟨φ₁, hφ₁, hL₁, hb₁⟩ := piece .one
  obtain ⟨φ₂, hφ₂, hL₂, hb₂⟩ := piece .two
  obtain ⟨s₁, L₁⟩ := solution_add hφ₀ hφ₁ hL₀ hL₁
  obtain ⟨s₂, L₂⟩ := solution_add s₁ hφ₂ L₁ hL₂
  have hB := ((bBounds_of_normStar hb₀).add hb₁).add hb₂
  have hK : 4 * (C₀ : ℝ≥0∞) + C₁ * 2 + C₁ * 2 ≤ ((4 * C₀ + C₁ * 2 + C₁ * 2 + 1 : ℝ≥0) : ℝ≥0∞) := by
    exact_mod_cast le_self_add
  exact ⟨φ₀ + φ₁ + φ₂, s₂, fun x ↦ by rw [L₂]; ring, hB.mono hK le_rfl⟩

end GLSolvability
