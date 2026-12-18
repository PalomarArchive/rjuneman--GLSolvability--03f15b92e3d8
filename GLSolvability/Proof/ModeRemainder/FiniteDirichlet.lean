/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GLSolvability.Proof.ModeRemainder.BoundaryMap
public import GLSolvability.Proof.ModeRemainder.LiftSum
public import GLSolvability.Proof.HigherModes.ModeTwo

/-!
# The finite-mode Dirichlet problem on discs

Node D2 of `BLUEPRINT.md` (Section 7(e) of the note). For `R > 0`, `N ≥ 3` and locally Hölder `G`
with `‖G‖_** < ∞` whose quotient `G/(iW)` is a finite sum of modes `3..N`, there is `φ`, continuous
on `B̄_R` and `C²` in `B_R`, with `Lφ = G` in `B_R`, `φ = 0` on `∂B_R`, and `φ/(iW)` a bounded
finite sum of modes `3..N`. Mode by mode (each `3 ≤ k ≤ N`, both types), the particular solution
(4.16) of H6 is bounded near `0` by H7 (`k ≥ 3`), and a regular homogeneous solution (D1) corrects
its value at `R`; the lifts are summed (F4) and the origin is removable (E5).

`IsDiscSolution w R N G φ` packages the conclusions together with the finite-sum form of `G/(iW)`;
nodes D5–D10 use it.

## Main results

* `GLSolvability.IsDiscSolution`
* `GLSolvability.IsVortexProfile.finite_mode_dirichlet`
* `GLSolvability.linearizedOp_smul`, `GLSolvability.IsDiscSolution.smul`: real scaling, for D9.
-/

@[expose] public section

open Set Metric Filter Topology Asymptotics

namespace GLSolvability

open ModeSum

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

variable {w : ℝ → ℝ}

/-- `φ` solves the finite-mode Dirichlet problem on `B_R` for `G` (blueprint D2): `φ` is continuous
on `B̄_R`, `C²` with `Lφ = G` in `B_R`, zero on `∂B_R`; `ψ = φ/(iW)` is bounded in `B_R` and a
finite angular sum of modes `3..N` on the radii `(0, R]`; and `G/(iW)` is a finite angular sum of
modes `3..N` on `(0, ∞)`. -/
def IsDiscSolution (w : ℝ → ℝ) (R : ℝ) (N : ℕ) (G φ : ℝ² → ℂ) : Prop :=
  ContinuousOn φ (closedBall 0 R) ∧ (∀ x ∈ ball (0 : ℝ²) R, ContDiffAt ℝ 2 φ x) ∧
    (∀ x ∈ ball (0 : ℝ²) R, linearizedOp w φ x = G x) ∧ (∀ x : ℝ², ‖x‖ = R → φ x = 0) ∧
    (∃ M : ℝ, ∀ x ∈ ball (0 : ℝ²) R, ‖psi w φ x‖ ≤ M) ∧
    IsFiniteAngularSum (psi w φ) N (Ioc 0 R) ∧ HasModesAtLeast (psi w φ) 3 (Ioc 0 R) ∧
    IsFiniteAngularSum (psi w G) N (Ioi 0) ∧ HasModesAtLeast (psi w G) 3 (Ioi 0)

/-- `ψ = h/(iW)` is continuous off the origin for continuous `h`. -/
private theorem continuousAt_psi (hw : IsVortexProfile w) {h : ℝ² → ℂ} (hh : Continuous h) {x : ℝ²}
    (hx : x ≠ 0) : ContinuousAt (psi w h) x :=
  hh.continuousAt.div (continuousAt_const.mul hw.contDiff_vortex.continuous.continuousAt)
    (mul_ne_zero Complex.I_ne_zero (hw.vortex_ne_zero hx))

/-- A function continuous on `(0, ∞)` and bounded near `0⁺` is bounded on `(0, R]`. -/
private theorem exists_bound_Ioc {v : ℝ → ℝ²} (hc : ContinuousOn v (Ioi 0))
    (h0 : v =O[𝓝[>] 0] fun _ ↦ (1 : ℝ)) (R : ℝ) : ∃ B, 0 ≤ B ∧ ∀ r ∈ Ioc 0 R, ‖v r‖ ≤ B := by
  obtain ⟨c, hc0⟩ := h0.bound
  obtain ⟨δ, hδ, hδs⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hc0
  have hδ0 : (0 : ℝ) < δ := hδ
  obtain ⟨B₂, hB₂⟩ := (isCompact_Icc (a := δ / 2) (b := R)).exists_bound_of_continuousOn
    (hc.mono fun r hr ↦ mem_Ioi.mpr (by linarith [hr.1]))
  refine ⟨|c| + |B₂|, by positivity, fun r hr ↦ ?_⟩
  rcases lt_or_ge r δ with h | h
  · have := hδs ⟨hr.1, h⟩
    simp only [mem_ofPred_eq, norm_one, mul_one] at this
    linarith [le_abs_self c, abs_nonneg B₂]
  · have := hB₂ r ⟨by linarith, hr.2⟩
    linarith [le_abs_self B₂, abs_nonneg c]

/-- `σ = ±1` for the sign of a type. -/
private theorem sign_sq (l : ModeType) : l.sign ^ 2 = 1 := by
  cases l <;> norm_num [ModeType.sign]

/-- **Mode solutions vanishing at `R`** (D2 step 3): for `k ≥ 2`, `R > 0` and a forcing with
G4's bounds, the mode-`k` system of type `l` has a solution on `(0, ∞)`, bounded near `0`, with
`u(R) = 0` (H8's particular solution plus a regular homogeneous solution from D1). -/
private theorem exists_highMode_dirichlet_O1 (hw : IsVortexProfile w) {k : ℕ} (hk : 2 ≤ k)
    (l : ModeType)
    {f : ℝ → ℝ²} {A : ℝ} (hfc : ContinuousOn f (Ioi 0))
    (hf₀ : ∀ r ∈ Ioc (0 : ℝ) 2, ‖f r‖ ≤ A / r)
    (hf₁ : ∀ r, 2 ≤ r → |f r 0| ≤ A / r ^ 2 ∧ |f r 1| ≤ A) {R : ℝ} (hR : 0 < R) :
    ∃ u u' : ℝ → ℝ², IsModeSolution w k l.sign (Ioi 0) f u u' ∧ u R = 0 ∧
      u =O[𝓝[>] 0] fun _ ↦ (1 : ℝ) := by
  obtain ⟨C, -, hP⟩ := hw.exists_highMode_particular hk
  obtain ⟨p, p', hp, hpb⟩ := hP l f A hfc hf₀ hf₁
  obtain ⟨v, v', hv, hv0, hvR⟩ :=
    hw.exists_regular_highMode_solution hk (sign_sq l) hR (-p R)
  have hsol := hp.add hv
  rw [add_zero] at hsol
  have hp0 : p =O[𝓝[>] 0] fun _ ↦ (1 : ℝ) := IsBigO.of_bound (C * A) (by
    filter_upwards [self_mem_nhdsWithin] with r hr
    rw [norm_one, mul_one]
    exact hpb r hr)
  exact ⟨p + v, p' + v', hsol, by simp [hvR], hp0.add hv0⟩

/-- The sum over `Icc m N ×ˢ {1, 2}` is `liftSum`. -/
private theorem sum_product_eq_liftSum (U : ℕ → ModeType → ℝ → ℝ²) (m N : ℕ) (x : ℝ²) :
    ∑ i ∈ Finset.Icc m N ×ˢ ({.one, .two} : Finset ModeType), modeLift i.1 i.2 (U i.1 i.2) x =
      liftSum U m N x := by
  rw [Finset.sum_product, liftSum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Finset.sum_pair (by decide)]

/-- **The finite-mode Dirichlet problem on discs** (blueprint D2, Section 7(e) of the note): for
`R > 0`, `N` (`N ≥ 3` in the paper; for smaller `N` the data vanish off `0`) and locally Hölder `G`
with `‖G‖_** < ∞` and `G/(iW)` a finite angular sum of modes `3..N`, there is `φ` with
`IsDiscSolution w R N G φ`. -/
theorem IsVortexProfile.finite_mode_dirichlet (hw : IsVortexProfile w) {R : ℝ} (hR : 0 < R)
    {N : ℕ} {G : ℝ² → ℂ} (hG : LocallyHolder G) (hGn : normStarStar w G ≠ ⊤)
    (hGf : IsFiniteAngularSum (psi w G) N (Ioi 0)) (hGm : HasModesAtLeast (psi w G) 3 (Ioi 0)) :
    ∃ φ : ℝ² → ℂ, IsDiscSolution w R N G φ := by
  have hGc : Continuous G := hG.continuous
  obtain ⟨C₁, -, hF⟩ := hw.exists_modeCoeff_psi_bounds
  set f : ℕ → ModeType → ℝ → ℝ² := fun k l ↦ modeCoeff (psi w G) k l with hfdef
  -- the mode solutions, vanishing at `R`
  have hex : ∀ (k : ℕ) (l : ModeType), ∃ u u' : ℝ → ℝ², 3 ≤ k →
      IsModeSolution w k l.sign (Ioi 0) (f k l) u u' ∧ u R = 0 ∧
        u =O[𝓝[>] 0] fun _ ↦ (1 : ℝ) := by
    intro k l
    by_cases hk : 3 ≤ k
    · obtain ⟨hfc, hf₀, hf₁⟩ := hF G hGc hGn k l
      obtain ⟨u, u', h⟩ := exists_highMode_dirichlet_O1 hw (k := k) (by omega) l hfc hf₀ hf₁ hR
      exact ⟨u, u', fun _ ↦ h⟩
    · exact ⟨0, 0, fun h ↦ absurd h hk⟩
  choose U U' hU using hex
  have hUc : ∀ k ∈ Finset.Icc 3 N, ∀ l, ContinuousOn (U k l) (Ioi 0) := fun k hk l r hr ↦
    ((hU k l (Finset.mem_Icc.mp hk).1).1 r hr).1.continuousAt.continuousWithinAt
  set s := Finset.Icc 3 N ×ˢ ({.one, .two} : Finset ModeType) with hs
  have hmem : ∀ i ∈ s, 3 ≤ i.1 := fun i hi ↦ (Finset.mem_Icc.mp (Finset.mem_product.mp hi).1).1
  -- the lift and the origin (H8's helper)
  obtain ⟨φ, hφC2, hφeq, hψ'⟩ := hw.exists_solution_of_isModeSolution_sum s
    (fun i ↦ i.1) (fun i ↦ i.2) hG (f := fun i ↦ f i.1 i.2) (u := fun i ↦ U i.1 i.2)
    (u' := fun i ↦ U' i.1 i.2) (fun i _ ↦ (hF G hGc hGn i.1 i.2).1)
    (fun r hr θ ↦ by
      rw [eq_liftSum_modeCoeff (by norm_num) subset_rfl
          (fun y hy ↦ continuousAt_psi hw hGc hy) hGf hGm
          (by rwa [EuclideanSpace.norm_polar_of_pos hr]),
        ← sum_product_eq_liftSum]
      exact Finset.sum_congr rfl fun i _ ↦ modeLift_polar _ _ _ hr θ)
    (fun i hi ↦ (hU i.1 i.2 (hmem i hi)).1) (fun i hi ↦ (hU i.1 i.2 (hmem i hi)).2.2)
  set Q : ℝ² → ℂ := liftSum U 3 N with hQ
  have hψ : ∀ x : ℝ², x ≠ 0 → psi w φ x = Q x := fun x hx ↦
    (hψ' x hx).trans (sum_product_eq_liftSum U 3 N x)
  -- bounds on `(0, R]`
  have hB : ∀ k l, ∃ B, 0 ≤ B ∧ (3 ≤ k → ∀ r ∈ Ioc 0 R, ‖U k l r‖ ≤ B) := by
    intro k l
    by_cases hk : 3 ≤ k
    · obtain ⟨B, hB, hb⟩ := exists_bound_Ioc (fun r hr ↦
        ((hU k l hk).1 r hr).1.continuousAt.continuousWithinAt) (hU k l hk).2.2 R
      exact ⟨B, hB, fun _ ↦ hb⟩
    · exact ⟨0, le_rfl, fun h ↦ absurd h hk⟩
  choose B hB0 hBb using hB
  set M : ℝ := ∑ k ∈ Finset.Icc 3 N, (B k .one + B k .two) with hM
  have hM0 : 0 ≤ M := Finset.sum_nonneg fun k _ ↦ add_nonneg (hB0 k .one) (hB0 k .two)
  have hpolar : ∀ r : ℝ, 0 < r → ∀ θ, psi w φ (EuclideanSpace.polar r θ) =
      Q (EuclideanSpace.polar r θ) := fun r hr θ ↦ hψ _ fun h ↦ by
    have := EuclideanSpace.norm_polar_of_pos hr θ
    rw [h, norm_zero] at this
    exact hr.ne' this.symm
  have hIoc : Ioc (0 : ℝ) R ⊆ Ioi 0 := fun r hr ↦ hr.1
  refine ⟨φ, hφC2.continuous.continuousOn, fun x _ ↦ hφC2.contDiffAt, fun x _ ↦ hφeq x,
    fun x hx ↦ ?_, ⟨M, fun x hx ↦ ?_⟩, ?_, ?_, hGf, hGm⟩
  · -- the boundary condition, from `ψ = 0` on `|x| = R`
    have hx0 : x ≠ 0 := by
      rintro rfl
      rw [norm_zero] at hx
      exact hR.ne hx
    have hQ0 : Q x = 0 :=
      liftSum_eq_zero (fun k hk l ↦ (hU k l (Finset.mem_Icc.mp hk).1).2.1) hx
    have h0 : φ x / (Complex.I * vortex w x) = 0 := by
      rw [← psi, hψ x hx0, hQ0]
    rcases div_eq_zero_iff.mp h0 with h | h
    · exact h
    · exact absurd h (mul_ne_zero Complex.I_ne_zero (hw.vortex_ne_zero hx0))
  · by_cases hx0 : x = 0
    · subst hx0
      simp [psi, vortex, hM0]
    · rw [hψ x hx0]
      refine norm_liftSum_le x |>.trans (Finset.sum_le_sum fun k hk ↦ ?_)
      have hk3 := (Finset.mem_Icc.mp hk).1
      have hxI : ‖x‖ ∈ Ioc 0 R := ⟨norm_pos_iff.mpr hx0, (mem_ball_zero_iff.mp hx).le⟩
      exact add_le_add (hBb k .one hk3 _ hxI) (hBb k .two hk3 _ hxI)
  · obtain ⟨a, ha, hsum⟩ := isFiniteAngularSum_liftSum (U := U) (m := 3) (N := N) (by norm_num)
      hIoc fun k hk l ↦ (hUc k hk l).mono hIoc
    exact ⟨a, ha, fun r hr θ ↦ (hpolar r hr.1 θ).trans (hsum r hr θ)⟩
  · intro r hr j hj
    have he : angularMode (psi w φ) j r = angularMode Q j r := by
      simp only [angularMode, hpolar r hr.1]
    rw [he]
    exact hasModesAtLeast_liftSum (U := U) (N := N) (by norm_num) hIoc r hr j hj

/-- `L` commutes with real scalars at points where `φ` is `C²`. -/
theorem linearizedOp_smul {φ : ℝ² → ℂ} {x : ℝ²} (hφ : ContDiffAt ℝ 2 φ x) (c : ℝ) :
    linearizedOp w (c • φ) x = c • linearizedOp w φ x := by
  simp only [linearizedOp, InnerProductSpace.laplacian_smul c hφ, Pi.smul_apply,
    real_inner_smul_right]
  simp only [Complex.real_smul]
  push_cast
  ring

private theorem psi_real_smul (c : ℝ) (q : ℝ² → ℂ) :
    psi w (c • q) = fun x ↦ (c : ℂ) * psi w q x :=
  funext (psi_real_smul_apply w c q)

private theorem isFiniteAngularSum_const_mul {q : ℝ² → ℂ} {N : ℕ} {s : Set ℝ}
    (h : IsFiniteAngularSum q N s) (c : ℂ) : IsFiniteAngularSum (fun x ↦ c * q x) N s := by
  obtain ⟨a, ha, hq⟩ := h
  refine ⟨fun j r ↦ c * a j r, fun j ↦ continuousOn_const.mul (ha j), fun r hr θ ↦ ?_⟩
  simp only [hq r hr θ, Finset.mul_sum, mul_assoc]

private theorem hasModesAtLeast_const_mul {q : ℝ² → ℂ} {m : ℕ} {s : Set ℝ}
    (h : HasModesAtLeast q m s) (c : ℂ) : HasModesAtLeast (fun x ↦ c * q x) m s := by
  intro r hr j hj
  have he : angularMode (fun x ↦ c * q x) j r = c * angularMode q j r :=
    AddCircle.fourierCoeffOn_const_mul _ _ _ _
  rw [he, h r hr j hj, mul_zero]

/-- Real multiples of disc solutions are disc solutions (for D9's normalization). -/
theorem IsDiscSolution.smul {R : ℝ} {N : ℕ} {G φ : ℝ² → ℂ} (h : IsDiscSolution w R N G φ)
    (c : ℝ) : IsDiscSolution w R N (c • G) (c • φ) := by
  obtain ⟨h1, h2, h3, h4, ⟨M, hM⟩, h6, h7, h8, h9⟩ := h
  rw [IsDiscSolution, psi_real_smul, psi_real_smul]
  refine ⟨h1.const_smul c, fun x hx ↦ (h2 x hx).const_smul c, fun x hx ↦ ?_, fun x hx ↦ ?_,
    ⟨|c| * M, fun x hx ↦ ?_⟩, isFiniteAngularSum_const_mul h6 _,
    hasModesAtLeast_const_mul h7 _, isFiniteAngularSum_const_mul h8 _,
    hasModesAtLeast_const_mul h9 _⟩
  · rw [linearizedOp_smul (h2 x hx), h3 x hx, Pi.smul_apply]
  · rw [Pi.smul_apply, h4 x hx, smul_zero]
  · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (hM x hx) (abs_nonneg c)

end GLSolvability
