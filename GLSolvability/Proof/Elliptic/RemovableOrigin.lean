/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GLSolvability.Proof.Elliptic.Regularity
public import GLSolvability.Proof.Profile.Smooth
public import GLSolvability.Preliminaries.Analysis.InnerProductSpace.RemovablePoisson
public import GLSolvability.Statements.LinearizedOp
public import GLSolvability.Statements.LocallyHolder

/-!
# Removable origin for the linearised operator

Node E5 of `BLUEPRINT.md`. If `φ` is `C²` and bounded on the punctured disc `0 < |x| < a`, and
`Lφ = h` there with `h` Hölder near each point of the disc, then giving `φ` a suitable value at
`0` makes it `C²` on the disc with `Lφ = h` on the whole disc. (The value is unique, since it is
the limit of `φ` at `0`.)

Write `Lφ = Δφ + Qφ`, with `Q(x)z = (1 − |W(x)|²) z − 2 Re(W(x)‾ z) W(x)` real-linear and smooth in
`x` (V10). On a smaller disc, `Δφ = h − Qφ` is bounded and continuous off `0`, so the real and
imaginary parts of `φ` extend to `C¹` functions solving the equation weakly across `0`
(`exists_contDiffOn_eqOn_of_laplacian_bounded`). The extension is a Lipschitz weak solution of
`Δφ + Qφ = h` with Hölder `Q` and `h`, so E4 makes it `C²` with `Lφ = h` classically.

## Main results

* `GLSolvability.linearizedOp_removable_origin`
* `GLSolvability.linearizedOp_removable_origin_of_locallyHolder`: the global form used downstream.
-/

@[expose] public section

open MeasureTheory Metric Set Filter Topology
open scoped ContDiff Laplacian NNReal InnerProductSpace

namespace GLSolvability

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

private noncomputable def zerothOrderOp (W : ℝ² → ℂ) (x : ℝ²) : ℂ →L[ℝ] ℂ :=
  (1 - ‖W x‖ ^ 2) • ContinuousLinearMap.id ℝ ℂ - (2 : ℝ) • (innerSL ℝ (W x)).smulRight (W x)

private theorem zerothOrderOp_apply (W : ℝ² → ℂ) (x : ℝ²) (z : ℂ) :
    zerothOrderOp W x z = ((1 - ‖W x‖ ^ 2 : ℝ) : ℂ) * z - 2 * (⟪W x, z⟫_ℝ : ℂ) * W x := by
  simp [zerothOrderOp, Complex.real_smul]
  ring

private theorem linearizedOp_eq_laplacian_add_zerothOrder (w : ℝ → ℝ) (φ : ℝ² → ℂ) (x : ℝ²) :
    linearizedOp w φ x = Δ φ x + zerothOrderOp (vortex w) x (φ x) := by
  rw [linearizedOp, zerothOrderOp_apply]
  ring

private theorem contDiff_zerothOrderOp {W : ℝ² → ℂ} (hW : ContDiff ℝ ∞ W) :
    ContDiff ℝ ∞ (zerothOrderOp W) := by
  unfold zerothOrderOp
  apply ContDiff.sub
  · exact (contDiff_const.sub (hW.norm_sq ℝ)).smul
      (contDiff_const (c := ContinuousLinearMap.id ℝ ℂ))
  · exact (contDiff_const (c := (2 : ℝ))).smul (((innerSL ℝ).contDiff.comp hW).smulRight hW)


/-- A function continuous on a compact `K` and supported in `K` is integrable. -/
private theorem integrable_of_continuousOn_of_support {E : Type*} [NormedAddCommGroup E]
    {f : ℝ² → E} {K : Set ℝ²} (hK : IsCompact K) (hf : ContinuousOn f K)
    (hs : Function.support f ⊆ K) : Integrable f :=
  (integrableOn_iff_integrable_of_support_subset hs).mp (hf.integrableOn_compact hK)

/-- **Removable origin for `L`** (blueprint E5). If `φ` is `C²` and bounded on `ball 0 a \ {0}`,
`h` is Hölder near each point of `ball 0 a`, and `L_W φ = h` on `ball 0 a \ {0}`, then for some
value `c`, `φ` updated to `c` at `0` is `C²` on `ball 0 a` and satisfies `L_W φ = h` there. -/
theorem linearizedOp_removable_origin {w : ℝ → ℝ} (hw : IsVortexProfile w) {a : ℝ}
    {φ h : ℝ² → ℂ} (hφ : ∀ x ∈ ball (0 : ℝ²) a \ {0}, ContDiffAt ℝ 2 φ x)
    (hbdd : ∃ M : ℝ, ∀ x ∈ ball (0 : ℝ²) a \ {0}, ‖φ x‖ ≤ M)
    (hh : ∀ x ∈ ball (0 : ℝ²) a, ∃ U ∈ 𝓝 x, ∃ C β : ℝ≥0, 0 < β ∧ HolderOnWith C β h U)
    (heq : ∀ x ∈ ball (0 : ℝ²) a \ {0}, linearizedOp w φ x = h x) :
    ∃ c : ℂ, ContDiffOn ℝ 2 (Function.update φ 0 c) (ball 0 a) ∧
      ∀ x ∈ ball (0 : ℝ²) a, linearizedOp w (Function.update φ 0 c) x = h x := by
  rcases le_or_gt a 0 with ha | ha
  · refine ⟨0, ?_, ?_⟩ <;> simp [ball_eq_empty.mpr ha]
  obtain ⟨M, hM⟩ := hbdd
  set Q := zerothOrderOp (vortex w) with hQdef
  have hQ : ContDiff ℝ ∞ Q := contDiff_zerothOrderOp hw.contDiff_vortex
  set B' := ball (0 : ℝ²) (a / 2) with hB'def
  have hB'B : B' ⊆ ball 0 a := ball_subset_ball (half_le_self ha.le)
  have hKB : closedBall (0 : ℝ²) (a / 2) ⊆ ball 0 a := closedBall_subset_ball (half_lt_self ha)
  have h0B' : (0 : ℝ²) ∈ B' := mem_ball_self (half_pos ha)
  -- `h` is continuous on `ball 0 a`.
  have hhc : ∀ x ∈ ball (0 : ℝ²) a, ContinuousAt h x := by
    intro x hx
    obtain ⟨U, hU, C, β, hβ, hH⟩ := hh x hx
    exact (hH.continuousOn hβ).continuousAt hU
  obtain ⟨Ch, hCh⟩ := (isCompact_closedBall (0 : ℝ²) (a / 2)).exists_bound_of_continuousOn
    (fun x hx ↦ (hhc x (hKB hx)).continuousWithinAt)
  obtain ⟨CQ, hCQ⟩ := (isCompact_closedBall (0 : ℝ²) (a / 2)).exists_bound_of_continuousOn
    hQ.continuous.continuousOn
  have hCQ0 : 0 ≤ CQ := (norm_nonneg _).trans (hCQ 0 (mem_closedBall_self (half_pos ha).le))
  -- `Δφ = G := h − Qφ` on the smaller punctured disc.
  set G : ℝ² → ℂ := fun x ↦ h x - Q x (φ x) with hGdef
  have hsub : B' \ {0} ⊆ ball (0 : ℝ²) a \ {0} := sdiff_subset_sdiff_left hB'B
  have hφc : ContinuousOn φ (B' \ {0}) :=
    fun x hx ↦ (hφ x (hsub hx)).continuousAt.continuousWithinAt
  have hGc : ContinuousOn G (B' \ {0}) := by
    refine ContinuousOn.sub (fun x hx ↦ (hhc x (hB'B hx.1)).continuousWithinAt) ?_
    exact (hQ.continuous.continuousOn.clm_apply hφc)
  have hGb : ∀ x ∈ B' \ {0}, ‖G x‖ ≤ Ch + CQ * M := by
    intro x hx
    have hxK : x ∈ closedBall (0 : ℝ²) (a / 2) := ball_subset_closedBall hx.1
    calc ‖G x‖ ≤ ‖h x‖ + ‖Q x (φ x)‖ := norm_sub_le _ _
      _ ≤ Ch + CQ * M := by
        refine add_le_add (hCh x hxK) ?_
        exact ((Q x).le_opNorm _).trans
          (mul_le_mul (hCQ x hxK) (hM x (hsub hx)) (norm_nonneg _) hCQ0)
  have hΔφ : ∀ x ∈ B' \ {0}, Δ φ x = G x := by
    intro x hx
    have := heq x (hsub hx)
    rw [linearizedOp_eq_laplacian_add_zerothOrder] at this
    simp only [hGdef, ← this, hQdef, add_sub_cancel_right]
  -- Real and imaginary parts (part 1).
  have hre : ∀ x ∈ B' \ {0}, ContDiffAt ℝ 2 (fun y ↦ (φ y).re) x := fun x hx ↦
    Complex.reCLM.contDiff.contDiffAt.comp x (hφ x (hsub hx))
  have him : ∀ x ∈ B' \ {0}, ContDiffAt ℝ 2 (fun y ↦ (φ y).im) x := fun x hx ↦
    Complex.imCLM.contDiff.contDiffAt.comp x (hφ x (hsub hx))
  obtain ⟨v₁, hv₁, hv₁φ, hv₁w⟩ := exists_contDiffOn_eqOn_of_laplacian_bounded
    (u := fun y ↦ (φ y).re) (g := fun y ↦ (G y).re) (a := a / 2) (M := M) (G := Ch + CQ * M)
    hre (fun x hx ↦ (Complex.abs_re_le_norm _).trans (hM x (hsub hx)))
    (Complex.continuous_re.comp_continuousOn hGc)
    (fun x hx ↦ (Complex.abs_re_le_norm _).trans (hGb x hx))
    (fun x hx ↦ by
      have := (hφ x (hsub hx)).laplacian_CLM_comp_left (l := Complex.reCLM)
      simp only [Function.comp_def, Complex.reCLM_apply] at this
      rw [this, hΔφ x hx])
  obtain ⟨v₂, hv₂, hv₂φ, hv₂w⟩ := exists_contDiffOn_eqOn_of_laplacian_bounded
    (u := fun y ↦ (φ y).im) (g := fun y ↦ (G y).im) (a := a / 2) (M := M) (G := Ch + CQ * M)
    him (fun x hx ↦ (Complex.abs_im_le_norm _).trans (hM x (hsub hx)))
    (Complex.continuous_im.comp_continuousOn hGc)
    (fun x hx ↦ (Complex.abs_im_le_norm _).trans (hGb x hx))
    (fun x hx ↦ by
      have := (hφ x (hsub hx)).laplacian_CLM_comp_left (l := Complex.imCLM)
      simp only [Function.comp_def, Complex.imCLM_apply] at this
      rw [this, hΔφ x hx])
  set φt : ℝ² → ℂ := fun x ↦ (v₁ x : ℂ) + (v₂ x : ℂ) * Complex.I with hφtdef
  have hφt : ContDiffOn ℝ 1 φt B' :=
    (Complex.ofRealCLM.contDiff.comp_contDiffOn hv₁).add
      ((Complex.ofRealCLM.contDiff.comp_contDiffOn hv₂).mul contDiffOn_const)
  have hφtφ : EqOn φt φ (B' \ {0}) := by
    intro x hx
    apply Complex.ext <;> simp [hφtdef, hv₁φ hx, hv₂φ hx]
  -- The weak form for E4.
  have hweak : ∀ η : ℝ² → ℝ, ContDiff ℝ ∞ η → HasCompactSupport η → tsupport η ⊆ B' →
      ∫ x, (Δ η x • φt x + η x • (∑ j, (0 : Fin 2 → ℝ² → ℂ →L[ℝ] ℂ) j x
        (fderiv ℝ φt x (EuclideanSpace.single j 1)) + Q x (φt x))) = ∫ x, η x • h x := by
    intro η hη hηc hηB
    have hη2 : ContDiff ℝ 2 η := hη.of_le (WithTop.coe_le_coe.mpr le_top)
    have hK : IsCompact (tsupport η) := hηc
    have hΔη : Continuous (Δ η) := hη2.continuous_laplacian
    have hsΔ : Function.support (Δ η) ⊆ tsupport η := support_laplacian_subset_tsupport η
    have hsη : Function.support η ⊆ tsupport η := subset_tsupport η
    have hφtc : ContinuousOn φt (tsupport η) := hφt.continuousOn.mono hηB
    have hhK : ContinuousOn h (tsupport η) :=
      fun x hx ↦ (hhc x (hB'B (hηB hx))).continuousWithinAt
    set Gt : ℝ² → ℂ := fun x ↦ h x - Q x (φt x) with hGtdef
    have hGtc : ContinuousOn Gt (tsupport η) :=
      hhK.sub (hQ.continuous.continuousOn.clm_apply hφtc)
    have I1 : Integrable (fun x ↦ Δ η x • φt x) :=
      integrable_of_continuousOn_of_support hK (hΔη.continuousOn.smul hφtc)
        ((Function.support_smul_subset_left _ _).trans hsΔ)
    have I2 : Integrable (fun x ↦ η x • Q x (φt x)) :=
      integrable_of_continuousOn_of_support hK
        (hη.continuous.continuousOn.smul (hQ.continuous.continuousOn.clm_apply hφtc))
        ((Function.support_smul_subset_left _ _).trans hsη)
    have I3 : Integrable (fun x ↦ η x • Gt x) :=
      integrable_of_continuousOn_of_support hK (hη.continuous.continuousOn.smul hGtc)
        ((Function.support_smul_subset_left _ _).trans hsη)
    -- a.e. (off `0`), `G = Gt` on the support of `η`.
    have hne : ∀ᵐ x ∂(volume : Measure ℝ²), x ∉ ({0} : Set ℝ²) :=
      measure_eq_zero_iff_ae_notMem.mp (measure_singleton 0)
    have hGGt : ∀ᵐ x ∂(volume : Measure ℝ²), η x • G x = η x • Gt x := by
      refine hne.mono fun x hx ↦ ?_
      by_cases hxB : x ∈ tsupport η
      · simp only [hGdef, hGtdef, hφtφ ⟨hηB hxB, hx⟩]
      · simp [image_eq_zero_of_notMem_tsupport hxB]
    have hre_int {f : ℝ² → ℂ} (hf : Integrable f) : (∫ x, f x).re = ∫ x, (f x).re := by
      simpa using (integral_re hf).symm
    have him_int {f : ℝ² → ℂ} (hf : Integrable f) : (∫ x, f x).im = ∫ x, (f x).im := by
      simpa using (integral_im hf).symm
    have e1 : ∫ x, Δ η x • φt x = ∫ x, η x • Gt x := by
      apply Complex.ext
      · calc (∫ x, Δ η x • φt x).re = ∫ x, (Δ η x • φt x).re := hre_int I1
          _ = ∫ x, v₁ x * Δ η x := integral_congr_ae (Eventually.of_forall fun x ↦ by
              simp [hφtdef, mul_comm])
          _ = ∫ x, (G x).re * η x := hv₁w η hη hηc hηB
          _ = ∫ x, (η x • Gt x).re := integral_congr_ae (hGGt.mono fun x hx ↦ by
              simp only [← hx, Complex.smul_re, smul_eq_mul, mul_comm])
          _ = (∫ x, η x • Gt x).re := (hre_int I3).symm
      · calc (∫ x, Δ η x • φt x).im = ∫ x, (Δ η x • φt x).im := him_int I1
          _ = ∫ x, v₂ x * Δ η x := integral_congr_ae (Eventually.of_forall fun x ↦ by
              simp [hφtdef, mul_comm])
          _ = ∫ x, (G x).im * η x := hv₂w η hη hηc hηB
          _ = ∫ x, (η x • Gt x).im := integral_congr_ae (hGGt.mono fun x hx ↦ by
              simp only [← hx, Complex.smul_im, smul_eq_mul, mul_comm])
          _ = (∫ x, η x • Gt x).im := (him_int I3).symm
    simp only [Pi.zero_apply, zero_apply, Finset.sum_const_zero, zero_add]
    rw [integral_add I1 I2, e1, ← integral_add I3 I2]
    congr 1
    funext x
    simp only [hGtdef, smul_sub, sub_add_cancel]
  -- E4 on the smaller disc.
  have hE4 := contDiffOn_of_weak_solution (F := ℂ) (Ω := B') isOpen_ball (u := φt) (f := h)
    (B := 0) (Q := Q)
    (fun x hx ↦ by
      have hx' := (hφt x hx).contDiffAt (isOpen_ball.mem_nhds hx)
      obtain ⟨K, t, ht, hL⟩ := hx'.exists_lipschitzOnWith
      exact ⟨t, ht, K, hL⟩)
    (fun j x _ ↦ ⟨univ, univ_mem, 0, 1, one_pos, fun y _ z _ ↦ by simp⟩)
    (fun x _ ↦ by
      obtain ⟨K, t, ht, hL⟩ :=
        (hQ.contDiffAt.of_le (by norm_num) : ContDiffAt ℝ 1 Q x).exists_lipschitzOnWith
      exact ⟨t, ht, K, 1, one_pos, hL.holderOnWith⟩)
    (fun x hx ↦ hh x (hB'B hx)) hweak
  obtain ⟨hφt2, hφteq⟩ := hE4
  -- Assemble.
  have hupd : ∀ x ∈ B', Function.update φ 0 (φt 0) x = φt x := by
    intro x hx
    by_cases hx0 : x = 0
    · subst hx0; simp
    · rw [Function.update_of_ne hx0]; exact (hφtφ ⟨hx, hx0⟩).symm
  have hev0 : Function.update φ 0 (φt 0) =ᶠ[𝓝 0] φt :=
    Filter.eventually_of_mem (isOpen_ball.mem_nhds h0B') hupd
  have hevx : ∀ x : ℝ², x ≠ 0 → Function.update φ 0 (φt 0) =ᶠ[𝓝 x] φ := fun x hx ↦
    Filter.eventually_of_mem (isOpen_compl_singleton.mem_nhds hx)
      (fun y hy ↦ Function.update_of_ne hy _ _)
  refine ⟨φt 0, fun x hx ↦ ?_, fun x hx ↦ ?_⟩
  · by_cases hx0 : x = 0
    · subst hx0
      exact ((hφt2.contDiffAt (isOpen_ball.mem_nhds h0B')).congr_of_eventuallyEq
        hev0).contDiffWithinAt
    · exact ((hφ x ⟨hx, hx0⟩).congr_of_eventuallyEq (hevx x hx0)).contDiffWithinAt
  · by_cases hx0 : x = 0
    · subst hx0
      have := hφteq 0 h0B'
      simp only [Pi.zero_apply, zero_apply, Finset.sum_const_zero, add_zero] at this
      rw [linearizedOp_eq_laplacian_add_zerothOrder,
        (InnerProductSpace.laplacian_congr_nhds hev0).self_of_nhds, hupd 0 h0B']
      exact this
    · have := heq x ⟨hx, hx0⟩
      rw [linearizedOp_eq_laplacian_add_zerothOrder] at this ⊢
      rw [(InnerProductSpace.laplacian_congr_nhds (hevx x hx0)).self_of_nhds,
        Function.update_of_ne hx0]
      exact this

/-- **Removable origin for `L`, global form** (blueprint E5). If `φ` is `C²` on `ℝ² \ {0}` and
bounded near `0`, `h` is locally Hölder, and `L_W φ = h` on `ℝ² \ {0}`, then for some value `c`,
`φ` updated to `c` at `0` is `C²` on `ℝ²` and satisfies `L_W φ = h` everywhere. -/
theorem linearizedOp_removable_origin_of_locallyHolder {w : ℝ → ℝ} (hw : IsVortexProfile w)
    {φ h : ℝ² → ℂ} (hφ : ∀ x : ℝ², x ≠ 0 → ContDiffAt ℝ 2 φ x)
    (hbdd : ∃ a > 0, ∃ M : ℝ, ∀ x ∈ ball (0 : ℝ²) a \ {0}, ‖φ x‖ ≤ M)
    (hh : LocallyHolder h) (heq : ∀ x : ℝ², x ≠ 0 → linearizedOp w φ x = h x) :
    ∃ c : ℂ, ContDiff ℝ 2 (Function.update φ 0 c) ∧
      ∀ x, linearizedOp w (Function.update φ 0 c) x = h x := by
  obtain ⟨a, ha, M, hM⟩ := hbdd
  obtain ⟨β, hβ, _, hH⟩ := hh
  have hhBall (x : ℝ²) (_ : x ∈ ball (0 : ℝ²) a) :
      ∃ U ∈ 𝓝 x, ∃ C γ : ℝ≥0, 0 < γ ∧ HolderOnWith C γ h U := by
    obtain ⟨C, hC⟩ := hH (closedBall x 1) (isCompact_closedBall _ _)
    exact ⟨closedBall x 1, closedBall_mem_nhds x one_pos, C, β, hβ, hC⟩
  obtain ⟨c, hc, hceq⟩ := linearizedOp_removable_origin hw
    (fun x hx ↦ hφ x hx.2) ⟨M, hM⟩ hhBall (fun x hx ↦ heq x hx.2)
  have he (x : ℝ²) (hx : x ≠ 0) : Function.update φ 0 c =ᶠ[𝓝 x] φ :=
    Filter.eventually_of_mem (isOpen_compl_singleton.mem_nhds hx)
      (fun y hy ↦ Function.update_of_ne hy _ _)
  have h0 : (0 : ℝ²) ∈ ball 0 a := mem_ball_self ha
  refine ⟨c, contDiff_iff_contDiffAt.mpr fun x ↦ ?_, fun x ↦ ?_⟩
  · rcases eq_or_ne x 0 with rfl | hx
    · exact hc.contDiffAt (isOpen_ball.mem_nhds h0)
    · exact (hφ x hx).congr_of_eventuallyEq (he x hx)
  · rcases eq_or_ne x 0 with rfl | hx
    · exact hceq 0 h0
    · have h := heq x hx
      rw [linearizedOp_eq_laplacian_add_zerothOrder] at h ⊢
      rw [(InnerProductSpace.laplacian_congr_nhds (he x hx)).self_of_nhds,
        Function.update_of_ne hx]
      exact h

end GLSolvability
