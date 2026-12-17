/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GLSolvability.Proof.HigherModes.Nondegeneracy

/-!
# The regular boundary map

Node D1 of `BLUEPRINT.md` (Section 7(e) of the note): for `k ≥ 2`, `σ = ±1` and `R > 0`, the map
`v ↦ v(R)` from the regular homogeneous solutions of the mode-`k` system to `ℝ²` is injective
(energy identity K6, with the vanishing flux at `0` from H3) and onto (the regular solutions form
a 2-dimensional space by H1). Type 2 reduces to type 1 by the isometry `J(v₁, v₂) = (v₁, −v₂)`
(K2). D2 uses it for `k ≥ 3` to impose the Dirichlet condition mode by mode.

## Main results

* `GLSolvability.IsVortexProfile.eqOn_zero_of_regular_of_eq_zero`: injectivity.
* `GLSolvability.IsVortexProfile.exists_regular_highMode_solution`: surjectivity, with a solution
  bounded near `0`.
-/

@[expose] public section

open Set Filter Topology Asymptotics

namespace GLSolvability

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

variable {w : ℝ → ℝ} {k : ℕ} {v v' : ℝ → ℝ²}

/-- `σ² = 1` means `σ = 1` or `σ = −1`. -/
private theorem eq_one_or_eq_neg_one {σ : ℝ} (hσ : σ ^ 2 = 1) : σ = 1 ∨ σ = -1 := by
  have : (σ - 1) * (σ + 1) = 0 := by ring_nf; linarith
  rcases mul_eq_zero.1 this with h | h
  · left; linarith
  · right; linarith

/-- A function vanishing on `Ioi 0` has derivative `0` there. -/
private theorem eqOn_deriv_zero {σ : ℝ} (hv : IsModeSolution w k σ (Ioi 0) 0 v v')
    (hz : EqOn v 0 (Ioi 0)) : EqOn v' 0 (Ioi 0) := fun r hr ↦ by
  have hev : v =ᶠ[𝓝 r] fun _ ↦ (0 : ℝ²) := by
    filter_upwards [Ioi_mem_nhds hr] with x hx using hz hx
  exact (hv r hr).1.unique ((hasDerivAt_const r (0 : ℝ²)).congr_of_eventuallyEq hev)

/-- `J` transported along functions: `J u = 0` on a set iff `u = 0` there. -/
private theorem eqOn_zero_of_signFlip {s : Set ℝ} {u : ℝ → ℝ²}
    (h : EqOn (fun r ↦ signFlip (u r)) 0 s) : EqOn u 0 s := fun r hr ↦ by
  have := h hr
  simp only [Pi.zero_apply] at this ⊢
  rw [← norm_eq_zero, ← norm_signFlip, this, norm_zero]

/-- The homogeneous type-2 system for `u` is the homogeneous type-1 system for `J u`. -/
private theorem isModeSolution_signFlip_iff {I : Set ℝ} {u u' : ℝ → ℝ²} :
    IsModeSolution w k (-1) I 0 u u' ↔
      IsModeSolution w k 1 I 0 (fun r ↦ signFlip (u r)) (fun r ↦ signFlip (u' r)) := by
  have hf : (fun r ↦ signFlip ((0 : ℝ → ℝ²) r)) = 0 := by funext r; simp
  rw [isModeSolution_neg_iff, hf]

/-- Injectivity, type 1. -/
private theorem eqOn_zero_one (hw : IsVortexProfile w) (hk : 2 ≤ k)
    (hv : IsModeSolution w k 1 (Ioi 0) 0 v v') (h0 : v =O[𝓝[>] 0] fun r ↦ r⁻¹) {R : ℝ}
    (hR : 0 < R) (hvR : v R = 0) : EqOn v 0 (Ioi 0) ∧ EqOn v' 0 (Ioi 0) := by
  have hz : EqOn v 0 (Ioi 0) :=
    hw.eqOn_zero_of_isModeSolution_dirichlet hk (by norm_num : (1 : ℝ) ^ 2 = 1) hv
      (IsVortexProfile.tendsto_highMode_flux_nhdsGT_zero hw hk hv h0) hR hvR
  exact ⟨hz, eqOn_deriv_zero hv hz⟩

/-- Blueprint D1 (injectivity): for `k ≥ 2` and `σ² = 1`, a homogeneous solution of the mode-`k`
system with sign `σ` that is `O(r⁻¹)` at `0` and vanishes at some `R > 0` is zero. -/
theorem IsVortexProfile.eqOn_zero_of_regular_of_eq_zero (hw : IsVortexProfile w) (hk : 2 ≤ k)
    {σ : ℝ} (hσ : σ ^ 2 = 1) (hv : IsModeSolution w k σ (Ioi 0) 0 v v')
    (h0 : v =O[𝓝[>] 0] fun r ↦ r⁻¹) {R : ℝ} (hR : 0 < R) (hvR : v R = 0) :
    EqOn v 0 (Ioi 0) ∧ EqOn v' 0 (Ioi 0) := by
  rcases eq_one_or_eq_neg_one hσ with rfl | rfl
  · exact eqOn_zero_one hw hk hv h0 hR hvR
  obtain ⟨h1, h2⟩ := eqOn_zero_one hw hk (isModeSolution_signFlip_iff.1 hv)
    ((isBigO_of_le _ fun r ↦ by rw [norm_signFlip]).trans h0) hR (by simp [hvR])
  exact ⟨eqOn_zero_of_signFlip h1, eqOn_zero_of_signFlip h2⟩

/-- The regular columns of H1 are bounded near `0`. -/
private theorem isBigO_one_of_le {u : ℝ → ℝ²} {E : ℝ → ℝ²} {δ C : ℝ} {p q : ℤ} (hδ : 0 < δ)
    (hδ1 : δ ≤ 1) (hp : 0 ≤ p) (hq : 0 ≤ q) {e : ℝ²} (hE : ∀ r, 0 < r → E r = r ^ p • e)
    (hb : ∀ r ∈ Ioc 0 δ, ‖u r - E r‖ ≤ C * r ^ q) :
    u =O[𝓝[>] 0] fun _ ↦ (1 : ℝ) := by
  refine IsBigO.of_bound (|C| + ‖e‖) ?_
  filter_upwards [Ioc_mem_nhdsGT hδ] with r hr
  have hr0 := hr.1
  have hr1 : r ≤ 1 := hr.2.trans hδ1
  have hpow : ∀ j : ℤ, 0 ≤ j → r ^ j ≤ 1 := fun j hj ↦ by
    have := zpow_le_zpow_right_of_le_one₀ hr0 hr1 hj
    rwa [zpow_zero] at this
  have h1 : ‖E r‖ ≤ ‖e‖ := by
    rw [hE r hr0, norm_smul, Real.norm_eq_abs, abs_of_pos (zpow_pos hr0 p)]
    exact mul_le_of_le_one_left (norm_nonneg _) (hpow p hp)
  have h2 : C * r ^ q ≤ |C| := by
    calc C * r ^ q ≤ |C| * r ^ q :=
          mul_le_mul_of_nonneg_right (le_abs_self C) (zpow_pos hr0 q).le
      _ ≤ |C| * 1 := mul_le_mul_of_nonneg_left (hpow q hq) (abs_nonneg C)
      _ = |C| := mul_one _
  have h3 := norm_le_insert' (u r) (E r)
  rw [norm_one, mul_one]
  linarith [hb r hr]

/-- A function bounded near `0⁺` is `O(r⁻¹)` there. -/
private theorem isBigO_inv_of_isBigO_one {u : ℝ → ℝ²} (h : u =O[𝓝[>] 0] fun _ ↦ (1 : ℝ)) :
    u =O[𝓝[>] 0] fun r ↦ r⁻¹ := by
  refine h.trans (IsBigO.of_bound 1 ?_)
  filter_upwards [Ioc_mem_nhdsGT one_pos] with r hr
  rw [norm_one, one_mul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hr.1)]
  exact one_le_inv₀ hr.1 |>.2 hr.2

/-- Surjectivity, type 1. -/
private theorem exists_one (hw : IsVortexProfile w) (hk : 2 ≤ k) {R : ℝ} (hR : 0 < R) (a : ℝ²) :
    ∃ v v' : ℝ → ℝ², IsModeSolution w k 1 (Ioi 0) 0 v v' ∧
      (v =O[𝓝[>] 0] fun _ ↦ (1 : ℝ)) ∧ v R = a := by
  obtain ⟨u, u', hu, ⟨δ, hδ, C, hb⟩, hind, -⟩ := hw.exists_highMode_origin_basis hk
  have hk1 : k ≠ 1 := by omega
  have hδ1 : δ ≤ 1 := hδ.2.trans (by norm_num)
  have hb1 : u 1 =O[𝓝[>] 0] fun _ ↦ (1 : ℝ) :=
    isBigO_one_of_le (E := eulerBasis k 1) (e := !₂[1, -1]) (p := (k : ℤ) - 2) (q := k)
      hδ.1 hδ1 (by omega) (by omega) (fun r _ ↦ by simp [eulerBasis, hk1])
      fun r hr ↦ (hb r hr).2.1.1
  have hb2 : u 2 =O[𝓝[>] 0] fun _ ↦ (1 : ℝ) :=
    isBigO_one_of_le (E := eulerBasis k 2) (e := !₂[1, 1]) (p := k) (q := (k : ℤ) + 2)
      hδ.1 hδ1 (by omega) (by omega) (fun r _ ↦ by simp [eulerBasis])
      fun r hr ↦ (hb r hr).2.2.1.1
  -- the boundary map on the regular columns
  let T : ℝ² →ₗ[ℝ] ℝ² :=
    { toFun := fun c ↦ c 0 • u 1 R + c 1 • u 2 R
      map_add' := fun x y ↦ by simp only [PiLp.add_apply, add_smul]; abel
      map_smul' := fun m x ↦ by
        simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply, smul_add, mul_smul] }
  have hsol : ∀ c : ℝ², IsModeSolution w k 1 (Ioi 0) 0 (c 0 • u 1 + c 1 • u 2)
      (c 0 • u' 1 + c 1 • u' 2) := fun c ↦ by
    simpa using ((hu 1).smul (c 0)).add ((hu 2).smul (c 1))
  have hbd : ∀ c : ℝ², (c 0 • u 1 + c 1 • u 2) =O[𝓝[>] 0] fun _ ↦ (1 : ℝ) := fun c ↦
    (hb1.const_smul_left (c 0)).add (hb2.const_smul_left (c 1))
  have hinj : Function.Injective T := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro c hc
    have hc' : (c 0 • u 1 + c 1 • u 2) R = 0 := by simpa [T] using hc
    obtain ⟨hz, -⟩ := eqOn_zero_one hw hk (hsol c) (isBigO_inv_of_isBigO_one (hbd c)) hR hc'
    have h4 := hind ![0, c 0, c 1, 0] fun r hr ↦ by
      have := hz hr
      simp only [Pi.add_apply, Pi.smul_apply, Pi.zero_apply] at this
      simp [Fin.sum_univ_four, this]
    have e0 := congrFun h4 1
    have e1 := congrFun h4 2
    simp only [Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons,
      Pi.zero_apply] at e0 e1
    ext i
    fin_cases i
    · simpa using e0
    · simpa using e1
  obtain ⟨c, hc⟩ := LinearMap.injective_iff_surjective.1 hinj a
  refine ⟨_, _, hsol c, hbd c, ?_⟩
  simpa [T] using hc

/-- Blueprint D1 (surjectivity): for `k ≥ 2`, `σ² = 1`, `R > 0` and any `a ∈ ℝ²`, there is a
homogeneous solution of the mode-`k` system with sign `σ`, bounded near `0`, with `v(R) = a`. -/
theorem IsVortexProfile.exists_regular_highMode_solution (hw : IsVortexProfile w) (hk : 2 ≤ k)
    {σ : ℝ} (hσ : σ ^ 2 = 1) {R : ℝ} (hR : 0 < R) (a : ℝ²) :
    ∃ v v' : ℝ → ℝ², IsModeSolution w k σ (Ioi 0) 0 v v' ∧
      (v =O[𝓝[>] 0] fun _ ↦ (1 : ℝ)) ∧ v R = a := by
  rcases eq_one_or_eq_neg_one hσ with rfl | rfl
  · exact exists_one hw hk hR a
  obtain ⟨v, v', hv, hb, hvR⟩ := exists_one hw hk hR (signFlip a)
  refine ⟨fun r ↦ signFlip (v r), fun r ↦ signFlip (v' r), ?_,
    (isBigO_of_le _ fun r ↦ by rw [norm_signFlip]).trans hb, by simp [hvR, signFlip_signFlip]⟩
  rw [isModeSolution_signFlip_iff]
  simpa only [signFlip_signFlip] using hv

end GLSolvability
