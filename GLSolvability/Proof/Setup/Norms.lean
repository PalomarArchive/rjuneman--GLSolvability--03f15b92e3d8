/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GLSolvability.Proof.Profile.Estimates
public import GLSolvability.Proof.Profile.TheoremV
public import GLSolvability.Statements.NormStar
public import GLSolvability.Statements.NormStarStar

/-!
# Norm calculus

Node G4 of `BLUEPRINT.md`. For the norms `‖φ‖_*` (`normStar`, (1.15) of the paper) and `‖h‖_**`
(`normStarStar`, (1.16)), both `[0, ∞]`-valued:

* `psi w` is linear; both norms are subadditive and homogeneous under real scalars;
* *bounds into the norms*: pointwise bounds on `ψ = φ/(iW)` (respectively on `h` and
  `h/(iW)`) bound the norm (`normStar_le_of_bounds`, `normStarStar_le_of_bounds`); this is how
  every solvability result proves `‖φ‖_* ≤ C‖h‖_**`;
* *bounds from the norm*: with `H = ‖h‖_** < ∞`, `|h| ≤ H` on `B̄₂`, `|h₁| ≤ H r⁻²` and
  `|h₂| ≤ H` on `r ≥ 2` (here `h₁ + i h₂ = h/(iW)`), and, for a profile `w`, `|h| ≤ H` on `ℝ²` and
  `|h/(iW)| ≤ C H / r` on `0 < r ≤ 2` with `C` depending only on `w`.

## Main results

* `GLSolvability.psi_add`, `GLSolvability.psi_smul`, `GLSolvability.psi_sub`
* `GLSolvability.normStar_add_le`, `GLSolvability.normStar_smul`
* `GLSolvability.normStarStar_add_le`, `GLSolvability.normStarStar_smul`
* `GLSolvability.normStar_le_of_bounds`, `GLSolvability.normStarStar_le_of_bounds`,
  `GLSolvability.normStar_le_mul_of_bounds`, `GLSolvability.normStarStar_le_mul_of_bounds`
* `GLSolvability.normStar_sub_le`, `GLSolvability.normStarStar_sub_le`,
  `GLSolvability.IsVortexProfile.enorm_le_normStarStar`
* `GLSolvability.norm_le_of_normStarStar`, `GLSolvability.abs_re_psi_le_of_normStarStar`,
  `GLSolvability.abs_im_psi_le_of_normStarStar`
* `GLSolvability.IsVortexProfile.norm_le_of_normStarStar`
* `GLSolvability.IsVortexProfile.exists_norm_psi_le_of_normStarStar`
-/

@[expose] public section

open Set
open scoped ENNReal

namespace GLSolvability

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

variable {w : ℝ → ℝ}

/-- `psi w` is additive. -/
theorem psi_add (w : ℝ → ℝ) (φ χ : ℝ² → ℂ) : psi w (φ + χ) = psi w φ + psi w χ := by
  funext x
  simp only [psi, Pi.add_apply, add_div]

/-- `psi w` commutes with subtraction. -/
theorem psi_sub (w : ℝ → ℝ) (φ χ : ℝ² → ℂ) : psi w (φ - χ) = psi w φ - psi w χ := by
  funext x
  simp only [psi, Pi.sub_apply, sub_div]

/-- `psi w` is complex-homogeneous. -/
theorem psi_smul (w : ℝ → ℝ) (c : ℂ) (φ : ℝ² → ℂ) : psi w (c • φ) = c • psi w φ := by
  funext x
  simp only [psi, Pi.smul_apply, smul_eq_mul, mul_div_assoc]

/-- A bounded supremum of a pointwise sum is at most the sum of the suprema. -/
private theorem biSup_le_add {P : ℝ² → Prop} {f g k : ℝ² → ℝ≥0∞}
    (h : ∀ x, P x → f x ≤ g x + k x) :
    (⨆ (x : ℝ²) (_ : P x), f x) ≤ (⨆ (x : ℝ²) (_ : P x), g x) + ⨆ (x : ℝ²) (_ : P x), k x :=
  iSup₂_le fun x hx ↦ (h x hx).trans
    (add_le_add (le_iSup₂ (f := fun x (_ : P x) ↦ g x) x hx)
      (le_iSup₂ (f := fun x (_ : P x) ↦ k x) x hx))

/-- A constant factor comes out of a bounded supremum. -/
private theorem biSup_const_mul {P : ℝ² → Prop} (a : ℝ≥0∞) (f : ℝ² → ℝ≥0∞) :
    (⨆ (x : ℝ²) (_ : P x), a * f x) = a * ⨆ (x : ℝ²) (_ : P x), f x := by
  simp only [ENNReal.mul_iSup]

/-- `‖φ + χ‖_* ≤ ‖φ‖_* + ‖χ‖_*` (blueprint G4). -/
theorem normStar_add_le (w : ℝ → ℝ) (φ χ : ℝ² → ℂ) :
    normStar w (φ + χ) ≤ normStar w φ + normStar w χ := by
  unfold normStar
  rw [psi_add]
  have h1 := biSup_le_add (P := fun x : ℝ² ↦ 0 < ‖x‖ ∧ ‖x‖ ≤ 2)
    (f := fun x ↦ ‖(psi w φ + psi w χ) x‖ₑ) (g := fun x ↦ ‖psi w φ x‖ₑ)
    (k := fun x ↦ ‖psi w χ x‖ₑ) (fun x _ ↦ enorm_add_le _ _)
  have h2 := biSup_le_add (P := fun x : ℝ² ↦ 2 ≤ ‖x‖)
    (f := fun x ↦ ENNReal.ofReal (|((psi w φ + psi w χ) x).re| / Real.log ‖x‖ ^ 2))
    (g := fun x ↦ ENNReal.ofReal (|(psi w φ x).re| / Real.log ‖x‖ ^ 2))
    (k := fun x ↦ ENNReal.ofReal (|(psi w χ x).re| / Real.log ‖x‖ ^ 2)) (fun x _ ↦ by
      refine le_trans (ENNReal.ofReal_le_ofReal ?_) ENNReal.ofReal_add_le
      rw [← add_div, Pi.add_apply, Complex.add_re]
      exact div_le_div_of_nonneg_right (abs_add_le _ _) (sq_nonneg _))
  have h3 := biSup_le_add (P := fun x : ℝ² ↦ 2 ≤ ‖x‖)
    (f := fun x ↦ ‖((psi w φ + psi w χ) x).im‖ₑ) (g := fun x ↦ ‖(psi w φ x).im‖ₑ)
    (k := fun x ↦ ‖(psi w χ x).im‖ₑ) (fun x _ ↦ by
      rw [Pi.add_apply, Complex.add_im]
      exact enorm_add_le _ _)
  refine (add_le_add (add_le_add h1 h2) h3).trans (le_of_eq ?_)
  ring

/-- Pointwise form of real homogeneity for `psi`. -/
theorem psi_real_smul_apply (w : ℝ → ℝ) (c : ℝ) (φ : ℝ² → ℂ) (x : ℝ²) :
    psi w (c • φ) x = (c : ℂ) * psi w φ x := by
  simp only [psi, Pi.smul_apply, Complex.real_smul, mul_div_assoc]

/-- `‖c φ‖_* = |c| ‖φ‖_*` for real `c` (blueprint G4). -/
theorem normStar_smul (w : ℝ → ℝ) (c : ℝ) (φ : ℝ² → ℂ) :
    normStar w (c • φ) = ENNReal.ofReal |c| * normStar w φ := by
  have e1 : ∀ z : ℂ, ‖(c : ℂ) * z‖ₑ = ENNReal.ofReal |c| * ‖z‖ₑ := fun z ↦ by
    rw [← ofReal_norm, ← ofReal_norm, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      ENNReal.ofReal_mul (abs_nonneg c)]
  have e2 : ∀ (z : ℂ) (L : ℝ), ENNReal.ofReal (|((c : ℂ) * z).re| / L)
      = ENNReal.ofReal |c| * ENNReal.ofReal (|z.re| / L) := fun z L ↦ by
    rw [Complex.re_ofReal_mul, abs_mul, mul_div_assoc, ENNReal.ofReal_mul (abs_nonneg c)]
  have e3 : ∀ z : ℂ, ‖((c : ℂ) * z).im‖ₑ = ENNReal.ofReal |c| * ‖z.im‖ₑ := fun z ↦ by
    rw [Complex.im_ofReal_mul, Real.enorm_eq_ofReal_abs, Real.enorm_eq_ofReal_abs, abs_mul,
      ENNReal.ofReal_mul (abs_nonneg c)]
  unfold normStar
  simp only [psi_real_smul_apply, e1, e2, e3, biSup_const_mul]
  ring

/-- `‖h + k‖_** ≤ ‖h‖_** + ‖k‖_**` (blueprint G4). -/
theorem normStarStar_add_le (w : ℝ → ℝ) (h k : ℝ² → ℂ) :
    normStarStar w (h + k) ≤ normStarStar w h + normStarStar w k := by
  unfold normStarStar
  rw [psi_add]
  have h1 := biSup_le_add (P := fun x : ℝ² ↦ ‖x‖ ≤ 2)
    (f := fun x ↦ ‖(h + k) x‖ₑ) (g := fun x ↦ ‖h x‖ₑ)
    (k := fun x ↦ ‖k x‖ₑ) (fun x _ ↦ enorm_add_le _ _)
  have h2 := biSup_le_add (P := fun x : ℝ² ↦ 2 ≤ ‖x‖)
    (f := fun x ↦ ENNReal.ofReal (‖x‖ ^ 2 * |((psi w h + psi w k) x).re|))
    (g := fun x ↦ ENNReal.ofReal (‖x‖ ^ 2 * |(psi w h x).re|))
    (k := fun x ↦ ENNReal.ofReal (‖x‖ ^ 2 * |(psi w k x).re|)) (fun x _ ↦ by
      refine le_trans (ENNReal.ofReal_le_ofReal ?_) ENNReal.ofReal_add_le
      rw [← mul_add, Pi.add_apply, Complex.add_re]
      exact mul_le_mul_of_nonneg_left (abs_add_le _ _) (sq_nonneg _))
  have h3 := biSup_le_add (P := fun x : ℝ² ↦ 2 ≤ ‖x‖)
    (f := fun x ↦ ‖((psi w h + psi w k) x).im‖ₑ) (g := fun x ↦ ‖(psi w h x).im‖ₑ)
    (k := fun x ↦ ‖(psi w k x).im‖ₑ) (fun x _ ↦ by
      rw [Pi.add_apply, Complex.add_im]
      exact enorm_add_le _ _)
  refine (add_le_add (add_le_add h1 h2) h3).trans (le_of_eq ?_)
  ring

/-- `‖c h‖_** = |c| ‖h‖_**` for real `c` (blueprint G4). -/
theorem normStarStar_smul (w : ℝ → ℝ) (c : ℝ) (h : ℝ² → ℂ) :
    normStarStar w (c • h) = ENNReal.ofReal |c| * normStarStar w h := by
  have e1 : ∀ z : ℂ, ‖c • z‖ₑ = ENNReal.ofReal |c| * ‖z‖ₑ := fun z ↦ by
    rw [Complex.real_smul, ← ofReal_norm, ← ofReal_norm, norm_mul, Complex.norm_real,
      Real.norm_eq_abs, ENNReal.ofReal_mul (abs_nonneg c)]
  have e2 : ∀ (z : ℂ) (L : ℝ), ENNReal.ofReal (L * |((c : ℂ) * z).re|)
      = ENNReal.ofReal |c| * ENNReal.ofReal (L * |z.re|) := fun z L ↦ by
    rw [Complex.re_ofReal_mul, abs_mul, mul_left_comm, ENNReal.ofReal_mul (abs_nonneg c)]
  have e3 : ∀ z : ℂ, ‖((c : ℂ) * z).im‖ₑ = ENNReal.ofReal |c| * ‖z.im‖ₑ := fun z ↦ by
    rw [Complex.im_ofReal_mul, Real.enorm_eq_ofReal_abs, Real.enorm_eq_ofReal_abs, abs_mul,
      ENNReal.ofReal_mul (abs_nonneg c)]
  unfold normStarStar
  simp only [psi_real_smul_apply, Pi.smul_apply, e1, e2, e3, biSup_const_mul]
  ring

/-- **Bounds into `‖·‖_*`** (blueprint G4): if `|ψ| ≤ A` on `0 < r ≤ 2`, `|ψ₁| ≤ B log² r` and
`|ψ₂| ≤ D` on `r ≥ 2` (`ψ = φ/(iW)`), then `‖φ‖_* ≤ A + B + D`. -/
theorem normStar_le_of_bounds {φ : ℝ² → ℂ} {A B D : ℝ}
    (hA : ∀ x : ℝ², 0 < ‖x‖ → ‖x‖ ≤ 2 → ‖psi w φ x‖ ≤ A)
    (hB : ∀ x : ℝ², 2 ≤ ‖x‖ → |(psi w φ x).re| ≤ B * Real.log ‖x‖ ^ 2)
    (hD : ∀ x : ℝ², 2 ≤ ‖x‖ → |(psi w φ x).im| ≤ D) :
    normStar w φ ≤ ENNReal.ofReal A + ENNReal.ofReal B + ENNReal.ofReal D := by
  unfold normStar
  refine add_le_add (add_le_add ?_ ?_) ?_
  · refine iSup₂_le fun x hx ↦ ?_
    rw [← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal (hA x hx.1 hx.2)
  · refine iSup₂_le fun x hx ↦ ENNReal.ofReal_le_ofReal ?_
    have hL : 0 < Real.log ‖x‖ ^ 2 := pow_pos (Real.log_pos (by linarith)) 2
    rw [div_le_iff₀ hL]
    exact hB x hx
  · refine iSup₂_le fun x hx ↦ ?_
    rw [Real.enorm_eq_ofReal_abs]
    exact ENNReal.ofReal_le_ofReal (hD x hx)

/-- **Bounds into `‖·‖_**`** (blueprint G4): if `|h| ≤ A` on `r ≤ 2`, `|h₁| ≤ B r⁻²` and
`|h₂| ≤ D` on `r ≥ 2` (`h₁ + i h₂ = h/(iW)`), then `‖h‖_** ≤ A + B + D`. -/
theorem normStarStar_le_of_bounds {h : ℝ² → ℂ} {A B D : ℝ}
    (hA : ∀ x : ℝ², ‖x‖ ≤ 2 → ‖h x‖ ≤ A)
    (hB : ∀ x : ℝ², 2 ≤ ‖x‖ → |(psi w h x).re| ≤ B / ‖x‖ ^ 2)
    (hD : ∀ x : ℝ², 2 ≤ ‖x‖ → |(psi w h x).im| ≤ D) :
    normStarStar w h ≤ ENNReal.ofReal A + ENNReal.ofReal B + ENNReal.ofReal D := by
  unfold normStarStar
  refine add_le_add (add_le_add ?_ ?_) ?_
  · refine iSup₂_le fun x hx ↦ ?_
    rw [← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal (hA x hx)
  · refine iSup₂_le fun x hx ↦ ENNReal.ofReal_le_ofReal ?_
    have hr : 0 < ‖x‖ ^ 2 := pow_pos (by linarith) 2
    rw [← le_div_iff₀' hr]
    exact hB x hx
  · refine iSup₂_le fun x hx ↦ ?_
    rw [Real.enorm_eq_ofReal_abs]
    exact ENNReal.ofReal_le_ofReal (hD x hx)

/-- The first supremum of `‖h‖_**` is at most the norm. -/
private theorem enorm_le_normStarStar_of_le_two (w : ℝ → ℝ) (h : ℝ² → ℂ) {x : ℝ²}
    (hx : ‖x‖ ≤ 2) : ‖h x‖ₑ ≤ normStarStar w h := by
  unfold normStarStar
  exact (le_iSup₂ (f := fun (x : ℝ²) (_ : ‖x‖ ≤ 2) ↦ ‖h x‖ₑ) x hx).trans
    (le_add_right (le_add_right le_rfl))

/-- The second supremum of `‖h‖_**` is at most the norm. -/
private theorem ofReal_re_le_normStarStar (w : ℝ → ℝ) (h : ℝ² → ℂ) {x : ℝ²} (hx : 2 ≤ ‖x‖) :
    ENNReal.ofReal (‖x‖ ^ 2 * |(psi w h x).re|) ≤ normStarStar w h := by
  unfold normStarStar
  exact (le_iSup₂ (f := fun (x : ℝ²) (_ : 2 ≤ ‖x‖) ↦
      ENNReal.ofReal (‖x‖ ^ 2 * |(psi w h x).re|)) x hx).trans
    (le_add_right (le_add_left le_rfl))

/-- The third supremum of `‖h‖_**` is at most the norm. -/
private theorem enorm_im_le_normStarStar (w : ℝ → ℝ) (h : ℝ² → ℂ) {x : ℝ²} (hx : 2 ≤ ‖x‖) :
    ‖(psi w h x).im‖ₑ ≤ normStarStar w h := by
  unfold normStarStar
  exact (le_iSup₂ (f := fun (x : ℝ²) (_ : 2 ≤ ‖x‖) ↦ ‖(psi w h x).im‖ₑ) x hx).trans
    (le_add_left le_rfl)

/-- `|h| ≤ ‖h‖_**` on `B̄₂` (blueprint G4). -/
theorem norm_le_of_normStarStar {h : ℝ² → ℂ} (hh : normStarStar w h ≠ ∞) {x : ℝ²}
    (hx : ‖x‖ ≤ 2) : ‖h x‖ ≤ (normStarStar w h).toReal := by
  simpa using ENNReal.toReal_mono hh (enorm_le_normStarStar_of_le_two w h hx)

/-- `|h₁| ≤ ‖h‖_** r⁻²` on `r ≥ 2`, where `h₁ = Re(h/(iW))` (blueprint G4). -/
theorem abs_re_psi_le_of_normStarStar {h : ℝ² → ℂ} (hh : normStarStar w h ≠ ∞) {x : ℝ²}
    (hx : 2 ≤ ‖x‖) : |(psi w h x).re| ≤ (normStarStar w h).toReal / ‖x‖ ^ 2 := by
  have h2 := ENNReal.toReal_mono hh (ofReal_re_le_normStarStar w h hx)
  rw [ENNReal.toReal_ofReal (by positivity)] at h2
  rw [le_div_iff₀' (pow_pos (by linarith) 2)]
  exact h2

/-- `|h₂| ≤ ‖h‖_**` on `r ≥ 2`, where `h₂ = Im(h/(iW))` (blueprint G4). -/
theorem abs_im_psi_le_of_normStarStar {h : ℝ² → ℂ} (hh : normStarStar w h ≠ ∞) {x : ℝ²}
    (hx : 2 ≤ ‖x‖) : |(psi w h x).im| ≤ (normStarStar w h).toReal := by
  simpa using ENNReal.toReal_mono hh (enorm_im_le_normStarStar w h hx)

/-- `|h(x)| ≤ ‖h‖_**` in `[0, ∞]`, for a profile `w` and every `x` (blueprint G4). -/
theorem IsVortexProfile.enorm_le_normStarStar (hw : IsVortexProfile w) (h : ℝ² → ℂ)
    (x : ℝ²) : ‖h x‖ₑ ≤ normStarStar w h := by
  rcases le_or_gt ‖x‖ 2 with hx | hx
  · exact enorm_le_normStarStar_of_le_two w h hx
  have hx2 : 2 ≤ ‖x‖ := hx.le
  have hxpos : 0 < ‖x‖ := by linarith
  have hx0 : x ≠ 0 := norm_pos_iff.mp hxpos
  have hIW : Complex.I * vortex w x ≠ 0 := mul_ne_zero Complex.I_ne_zero (hw.vortex_ne_zero hx0)
  have hnorm : ‖h x‖ ≤ ‖psi w h x‖ := by
    have he : h x = (Complex.I * vortex w x) * psi w h x := by
      rw [psi, mul_div_cancel₀ _ hIW]
    rw [he, norm_mul, norm_mul, Complex.norm_I, one_mul, hw.norm_vortex_eq hx0]
    have h1 := hw.lt_one hxpos
    have h0 := hw.pos hxpos
    nlinarith [norm_nonneg (psi w h x)]
  have hre : ENNReal.ofReal |(psi w h x).re| ≤ ENNReal.ofReal (‖x‖ ^ 2 * |(psi w h x).re|) := by
    apply ENNReal.ofReal_le_ofReal
    have : 1 ≤ ‖x‖ ^ 2 := by nlinarith
    nlinarith [abs_nonneg (psi w h x).re]
  have key : ‖h x‖ₑ ≤ ENNReal.ofReal (‖x‖ ^ 2 * |(psi w h x).re|) + ‖(psi w h x).im‖ₑ := by
    calc ‖h x‖ₑ = ENNReal.ofReal ‖h x‖ := (ofReal_norm _).symm
      _ ≤ ENNReal.ofReal (|(psi w h x).re| + |(psi w h x).im|) :=
          ENNReal.ofReal_le_ofReal (hnorm.trans (Complex.norm_le_abs_re_add_abs_im _))
      _ ≤ ENNReal.ofReal |(psi w h x).re| + ‖(psi w h x).im‖ₑ := by
          rw [Real.enorm_eq_ofReal_abs]; exact ENNReal.ofReal_add_le
      _ ≤ _ := add_le_add hre le_rfl
  refine key.trans ?_
  unfold normStarStar
  rw [add_assoc]
  exact le_add_left (add_le_add
    (le_iSup₂ (f := fun (x : ℝ²) (_ : 2 ≤ ‖x‖) ↦
      ENNReal.ofReal (‖x‖ ^ 2 * |(psi w h x).re|)) x hx2)
    (le_iSup₂ (f := fun (x : ℝ²) (_ : 2 ≤ ‖x‖) ↦ ‖(psi w h x).im‖ₑ) x hx2))

/-- `|h| ≤ ‖h‖_**` on all of `ℝ²` for a profile `w` (blueprint G4). -/
theorem IsVortexProfile.norm_le_of_normStarStar (hw : IsVortexProfile w) {h : ℝ² → ℂ}
    (hh : normStarStar w h ≠ ∞) (x : ℝ²) : ‖h x‖ ≤ (normStarStar w h).toReal := by
  simpa using ENNReal.toReal_mono hh (IsVortexProfile.enorm_le_normStarStar hw h x)

/-- `|h/(iW)| ≤ C ‖h‖_** / r` on `0 < r ≤ 2`, with `C` depending only on the profile `w`
(blueprint G4). -/
theorem IsVortexProfile.exists_norm_psi_le_of_normStarStar (hw : IsVortexProfile w) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ h : ℝ² → ℂ, normStarStar w h ≠ ∞ → ∀ x : ℝ², 0 < ‖x‖ → ‖x‖ ≤ 2 →
      ‖psi w h x‖ ≤ C * (normStarStar w h).toReal / ‖x‖ := by
  obtain ⟨c, _C, hc, hb⟩ := hw.exists_bound_min
  refine ⟨2 / c, by positivity, fun h hh x hx0 hx2 ↦ ?_⟩
  have hx : x ≠ 0 := norm_pos_iff.mp hx0
  have hwlow : c * ‖x‖ / 2 ≤ w ‖x‖ := by
    have hmin : ‖x‖ / 2 ≤ min ‖x‖ 1 := le_min (by linarith) (by linarith)
    calc c * ‖x‖ / 2 = c * (‖x‖ / 2) := by ring
      _ ≤ c * min ‖x‖ 1 := mul_le_mul_of_nonneg_left hmin hc.le
      _ ≤ w ‖x‖ := (hb ‖x‖ hx0).1
  have hpos : 0 < c * ‖x‖ / 2 := by positivity
  have hH := _root_.GLSolvability.norm_le_of_normStarStar hh hx2
  rw [psi, norm_div, norm_mul, Complex.norm_I, one_mul, hw.norm_vortex_eq hx]
  calc ‖h x‖ / w ‖x‖ ≤ (normStarStar w h).toReal / (c * ‖x‖ / 2) :=
        div_le_div₀ ENNReal.toReal_nonneg hH hpos hwlow
    _ = 2 / c * (normStarStar w h).toReal / ‖x‖ := by
        field_simp

/-- `‖φ − χ‖_* ≤ ‖φ‖_* + ‖χ‖_*` (blueprint G4). -/
theorem normStar_sub_le (w : ℝ → ℝ) (φ χ : ℝ² → ℂ) :
    normStar w (φ - χ) ≤ normStar w φ + normStar w χ := by
  have : φ - χ = φ + (-1 : ℝ) • χ := by
    funext x; simp [sub_eq_add_neg]
  rw [this]
  refine (normStar_add_le w φ _).trans ?_
  rw [normStar_smul]
  simp

/-- `‖h − k‖_** ≤ ‖h‖_** + ‖k‖_**` (blueprint G4; F6's remainder). -/
theorem normStarStar_sub_le (w : ℝ → ℝ) (h k : ℝ² → ℂ) :
    normStarStar w (h - k) ≤ normStarStar w h + normStarStar w k := by
  have : h - k = h + (-1 : ℝ) • k := by
    funext x; simp [sub_eq_add_neg]
  rw [this]
  refine (normStarStar_add_le w h _).trans ?_
  rw [normStarStar_smul]
  simp

/-- **Bounds into `‖·‖_*` relative to `‖h‖_**`** (blueprint G4): pointwise bounds by `K ‖h‖_**`
give `‖φ‖_* ≤ 3K ‖h‖_**`. -/
theorem normStar_le_mul_of_bounds {φ h : ℝ² → ℂ} {K : ℝ} (hh : normStarStar w h ≠ ∞)
    (hA : ∀ x : ℝ², 0 < ‖x‖ → ‖x‖ ≤ 2 → ‖psi w φ x‖ ≤ K * (normStarStar w h).toReal)
    (hB : ∀ x : ℝ², 2 ≤ ‖x‖ →
      |(psi w φ x).re| ≤ K * (normStarStar w h).toReal * Real.log ‖x‖ ^ 2)
    (hD : ∀ x : ℝ², 2 ≤ ‖x‖ → |(psi w φ x).im| ≤ K * (normStarStar w h).toReal) :
    normStar w φ ≤ ENNReal.ofReal (3 * K) * normStarStar w h := by
  refine (normStar_le_of_bounds hA hB hD).trans (le_of_eq ?_)
  rcases le_or_gt 0 K with hK | hK
  · rw [ENNReal.ofReal_mul hK, ENNReal.ofReal_toReal hh, ENNReal.ofReal_mul (by positivity)]
    rw [show ENNReal.ofReal 3 = 3 by simp]
    ring
  · have h0 : K * (normStarStar w h).toReal ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg hK.le ENNReal.toReal_nonneg
    rw [ENNReal.ofReal_of_nonpos h0, ENNReal.ofReal_of_nonpos (by linarith)]
    simp

/-- **Bounds into `‖·‖_**` relative to `‖g‖_**`** (blueprint G4): pointwise bounds by
`K ‖g‖_**` give `‖h‖_** ≤ 3K ‖g‖_**`. -/
theorem normStarStar_le_mul_of_bounds {h g : ℝ² → ℂ} {K : ℝ} (hg : normStarStar w g ≠ ∞)
    (hA : ∀ x : ℝ², ‖x‖ ≤ 2 → ‖h x‖ ≤ K * (normStarStar w g).toReal)
    (hB : ∀ x : ℝ², 2 ≤ ‖x‖ → |(psi w h x).re| ≤ K * (normStarStar w g).toReal / ‖x‖ ^ 2)
    (hD : ∀ x : ℝ², 2 ≤ ‖x‖ → |(psi w h x).im| ≤ K * (normStarStar w g).toReal) :
    normStarStar w h ≤ ENNReal.ofReal (3 * K) * normStarStar w g := by
  refine (normStarStar_le_of_bounds hA hB hD).trans (le_of_eq ?_)
  rcases le_or_gt 0 K with hK | hK
  · rw [ENNReal.ofReal_mul hK, ENNReal.ofReal_toReal hg, ENNReal.ofReal_mul (by positivity)]
    rw [show ENNReal.ofReal 3 = 3 by simp]
    ring
  · have h0 : K * (normStarStar w g).toReal ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg hK.le ENNReal.toReal_nonneg
    rw [ENNReal.ofReal_of_nonpos h0, ENNReal.ofReal_of_nonpos (by linarith)]
    simp

end GLSolvability
