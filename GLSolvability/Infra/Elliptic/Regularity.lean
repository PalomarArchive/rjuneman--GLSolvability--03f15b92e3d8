/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GLSolvability.Preliminaries.Analysis.InnerProductSpace.WeakPoisson
public import GLSolvability.Preliminaries.Analysis.InnerProductSpace.LogPotentialGradHolder
public import GLSolvability.Preliminaries.Analysis.InnerProductSpace.LogPotentialHolder
public import GLSolvability.Preliminaries.Topology.MetricSpace.Holder

/-!
# Regularity of Lipschitz weak solutions

Node E4 of `BLUEPRINT.md` (Note §5 (A4)). Let `u` be locally Lipschitz on an open set `Ω ⊆ ℝ²`,
valued in a finite-dimensional real inner product space `F` (in the paper `ℝ` or `ℂ ≅ ℝ²`), and
let it solve `Δu + ∑ⱼ Bⱼ ∂ⱼu + Q u = f` weakly, with the almost-everywhere derivatives of `u` in the
drift term and locally Hölder coefficients. Then `u` is `C²` on `Ω` and solves the equation
pointwise.

Locally, `Δu = G := f − ∑ⱼ Bⱼ ∂ⱼu − Q u` weakly, with `G` bounded. On a disc, `u` minus the
logarithmic potential of `G` (cut off to a slightly larger disc) is weakly harmonic, hence harmonic
(M11), so `u` is `C¹` with Hölder gradient (M9). Then `G` is Hölder, and M10 gives `u ∈ C²` with
`Δu = G`.

E6 (elliptic compactness) produces exactly these hypotheses: a locally Lipschitz limit (M15), with
the a.e. derivative in the drift term.

## Main results

* `GLSolvability.contDiffOn_of_weak_solution`
-/

@[expose] public section

open Filter InnerProductSpace MeasureTheory Metric Set
open scoped ContDiff ENNReal Laplacian NNReal Topology

noncomputable section

namespace GLSolvability

private abbrev Plane := EuclideanSpace ℝ (Fin 2)

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]

private theorem edist_le_closedBall_diameter {x₀ : Plane} {r : ℝ≥0}
    {x y : Plane} (hx : x ∈ closedBall x₀ r) (hy : y ∈ closedBall x₀ r) :
    edist x y ≤ ((2 * r : ℝ≥0) : ℝ≥0∞) := by
  rw [edist_dist, ← ENNReal.ofReal_coe_nnreal]
  apply ENNReal.ofReal_le_ofReal
  push_cast
  linarith [dist_triangle_right x y x₀, mem_closedBall.mp hx, mem_closedBall.mp hy]

private theorem exists_nnnorm_bound {E : Type*} [NormedAddCommGroup E]
    {s : Set Plane} {g : Plane → E} (hs : IsCompact s) (hg : ContinuousOn g s) :
    ∃ M : ℝ≥0, ∀ x ∈ s, ‖g x‖ ≤ M := by
  obtain ⟨M, hM⟩ := hs.exists_bound_of_continuousOn hg
  exact ⟨M.toNNReal, fun x hx ↦ (hM x hx).trans (Real.le_coe_toNNReal _)⟩

omit [FiniteDimensional ℝ F] in
private theorem integrable_test_smul {S : Set Plane} (hS : MeasurableSet S)
    {w : Plane → F} (hw : AEStronglyMeasurable w (volume.restrict S))
    {M : ℝ} (hM : ∀ x ∈ S, ‖w x‖ ≤ M) {η : Plane → ℝ} (hη : Integrable η)
    (hηS : Function.support η ⊆ S) : Integrable (fun x ↦ η x • w x) := by
  have he (x : Plane) : η x • w x = η x • S.indicator w x := by
    by_cases hx : x ∈ S
    · rw [indicator_of_mem hx]
    · have hzero : η x = 0 := Function.notMem_support.mp fun h ↦ hx (hηS h)
      simp [hzero]
  have hw' := (aestronglyMeasurable_indicator_iff hS).mpr hw
  refine (hη.norm.mul_const (max M 0)).mono' ?_ (Eventually.of_forall fun x ↦ ?_)
  · simp_rw [he]
    exact hη.aestronglyMeasurable.smul hw'
  · rw [he, norm_smul]
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    by_cases hx : x ∈ S
    · rw [indicator_of_mem hx]
      exact (hM x hx).trans (le_max_left ..)
    · rw [indicator_of_notMem hx, norm_zero]
      exact le_max_right ..

omit [FiniteDimensional ℝ F] in
private theorem component_contDiffAt {u : Plane → F} {x : Plane} {n : ℕ∞ω}
    (b : OrthonormalBasis (Fin (Module.finrank ℝ F)) ℝ F)
    (h : ∀ i, ContDiffAt ℝ n (fun y ↦ inner ℝ (b i) (u y)) x) : ContDiffAt ℝ n u x := by
  have hr : ContDiffAt ℝ n (fun y ↦ b.repr (u y)) x := by
    rw [contDiffAt_euclidean]
    intro i
    simpa [OrthonormalBasis.repr_apply_apply] using h i
  have hd := (b.repr.symm.toContinuousLinearEquiv.contDiff.contDiffAt
    (x := b.repr (u x)) (n := n)).comp x hr
  convert hd using 1
  ext y
  simp

omit [FiniteDimensional ℝ F] in
private theorem component_fderiv {u : Plane → F} {x : Plane} {v : F}
    (hu : DifferentiableAt ℝ u x) :
    fderiv ℝ (fun y ↦ inner ℝ v (u y)) x = (innerSL ℝ v).comp (fderiv ℝ u x) :=
  (((innerSL ℝ v).hasFDerivAt).comp x hu.hasFDerivAt).fderiv

omit [FiniteDimensional ℝ F] in
private theorem holderOnWith_fderiv_of_components {u : Plane → F} {S : Set Plane}
    (b : OrthonormalBasis (Fin (Module.finrank ℝ F)) ℝ F)
    (hu : ∀ x ∈ S, DifferentiableAt ℝ u x) {β : ℝ≥0}
    (h : ∀ i, ∃ C, HolderOnWith C β (fderiv ℝ (fun y ↦ inner ℝ (b i) (u y))) S) :
    ∃ C, HolderOnWith C β (fderiv ℝ u) S := by
  choose C hC using h
  refine ⟨∑ i, C i, holderOnWith_of_dist_le fun x hx y hy ↦ ?_⟩
  rw [dist_eq_norm]
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro w
  let L := fderiv ℝ u x - fderiv ℝ u y
  let D (i : Fin (Module.finrank ℝ F)) := fderiv ℝ (fun z ↦ inner ℝ (b i) (u z))
  change ‖L w‖ ≤ _
  have he (i : Fin (Module.finrank ℝ F)) : inner ℝ (b i) (L w) = (D i x - D i y) w := by
    simp only [L, D, component_fderiv (hu x hx), component_fderiv (hu y hy),
      sub_apply, ContinuousLinearMap.comp_apply, innerSL_apply_apply,
      inner_sub_right]
  calc
    ‖L w‖ = ‖∑ i, (D i x - D i y) w • b i‖ := by simp_rw [← he, b.sum_repr' (L w)]
    _ ≤ ∑ i, ‖(D i x - D i y) w‖ := by
      simpa only [norm_smul, b.orthonormal.1, mul_one] using
        (norm_sum_le Finset.univ (fun i ↦ (D i x - D i y) w • b i))
    _ ≤ ∑ i, ((C i : ℝ) * dist x y ^ (β : ℝ)) * ‖w‖ := by
      apply Finset.sum_le_sum
      intro i _
      exact ((D i x - D i y).le_opNorm w).trans (mul_le_mul_of_nonneg_right
        (by simpa only [dist_eq_norm, D] using (hC i).dist_le hx hy) (norm_nonneg w))
    _ = _ := by
      push_cast
      rw [← Finset.sum_mul, ← Finset.sum_mul]

private theorem holderOnWith_harmonic_fderiv {H : Plane → ℝ} {x₀ : Plane}
    {r β : ℝ≥0} (hr : 0 < r) (hβ : β ≤ 1) (hH : ContDiffOn ℝ ∞ H (ball x₀ r)) :
    ∃ C, HolderOnWith C β (fderiv ℝ H) (ball x₀ ((r : ℝ) / 2)) := by
  let K := closedBall x₀ ((r : ℝ) / 2)
  have hK : K ⊆ ball x₀ r := closedBall_subset_ball (by linarith [show 0 < (r : ℝ) from hr])
  have hH₂ : ContDiffOn ℝ 2 H (ball x₀ r) := hH.of_le (WithTop.coe_le_coe.mpr le_top)
  have hd : ContDiffOn ℝ 1 (fderiv ℝ H) (ball x₀ r) :=
    hH₂.fderiv_of_isOpen isOpen_ball (by norm_num)
  have hc : ContinuousOn (fderiv ℝ (fderiv ℝ H)) K :=
    (hd.continuousOn_fderiv_of_isOpen isOpen_ball le_rfl).mono hK
  obtain ⟨M, hM⟩ := exists_nnnorm_bound (E := Plane →L[ℝ] Plane →L[ℝ] ℝ)
    (isCompact_closedBall x₀ ((r : ℝ) / 2)) hc
  have hLip : LipschitzOnWith M (fderiv ℝ H) K :=
    (convex_closedBall _ _).lipschitzOnWith_of_nnnorm_fderiv_le
      (fun x hx ↦ (hd.contDiffAt (isOpen_ball.mem_nhds (hK hx))).differentiableAt one_ne_zero)
      (fun x hx ↦ hM x hx)
  exact (hLip.mono ball_subset_closedBall).holderOnWith_of_edist_le
    (fun x hx y hy ↦ edist_le_closedBall_diameter
      (ball_subset_closedBall (ball_subset_ball (half_le_self r.coe_nonneg) hx))
      (ball_subset_closedBall (ball_subset_ball (half_le_self r.coe_nonneg) hy))) hβ

private def lowerOrder (B : Fin 2 → Plane → F →L[ℝ] F) (Q : Plane → F →L[ℝ] F)
    (u : Plane → F) (x : Plane) : F :=
  (∑ j, B j x (fderiv ℝ u x (EuclideanSpace.single j 1))) + Q x (u x)

private theorem component_weak_poisson {Ω S : Set Plane} (hS : MeasurableSet S) (hSΩ : S ⊆ Ω)
    {u f d : Plane → F}
    (hweak : ∀ η : Plane → ℝ, ContDiff ℝ ∞ η → HasCompactSupport η → tsupport η ⊆ Ω →
      ∫ x, (Δ η x • u x + η x • d x) = ∫ x, η x • f x)
    (hum : AEStronglyMeasurable u (volume.restrict S))
    (hfm : AEStronglyMeasurable f (volume.restrict S))
    (hdm : AEStronglyMeasurable d (volume.restrict S))
    {Mu Mf Md : ℝ} (hub : ∀ x ∈ S, ‖u x‖ ≤ Mu)
    (hfb : ∀ x ∈ S, ‖f x‖ ≤ Mf) (hdb : ∀ x ∈ S, ‖d x‖ ≤ Md)
    (v : F) (η : Plane → ℝ) (hη : ContDiff ℝ ∞ η) (hηc : HasCompactSupport η)
    (hηS : tsupport η ⊆ S) :
    ∫ x, inner ℝ v (u x) * Δ η x = ∫ x, inner ℝ v (f x - d x) * η x := by
  have hη₂ : ContDiff ℝ 2 η := hη.of_le (WithTop.coe_le_coe.mpr le_top)
  have hηi : Integrable η volume := hη.continuous.integrable_of_hasCompactSupport hηc
  have hΔi : Integrable (Δ η) volume := hη₂.continuous_laplacian.integrable_of_hasCompactSupport
    (HasCompactSupport.of_support_subset_isCompact hηc.isCompact
      (support_laplacian_subset_tsupport η))
  have hiu := integrable_test_smul hS hum hub hΔi ((support_laplacian_subset_tsupport η).trans hηS)
  have hid := integrable_test_smul hS hdm hdb hηi ((subset_tsupport η).trans hηS)
  have hif := integrable_test_smul hS hfm hfb hηi ((subset_tsupport η).trans hηS)
  let T := innerSL ℝ v
  have he := congrArg T (hweak η hη hηc (hηS.trans hSΩ))
  rw [integral_add hiu hid, map_add, ← T.integral_comp_comm hiu, ← T.integral_comp_comm hid,
    ← T.integral_comp_comm hif] at he
  have hsub := integral_sub (T.integrable_comp hif) (T.integrable_comp hid)
  have hh : (∫ x, T (Δ η x • u x)) =
      ∫ x, T (η x • f x) - T (η x • d x) := (eq_sub_of_add_eq he).trans hsub.symm
  simp only [inner_sub_right, sub_mul]
  simpa only [T, map_smul, smul_eq_mul, innerSL_apply_apply, mul_sub,
    mul_comm (η _), mul_comm (Δ η _)] using hh

private theorem regularity_at_of_ball {Ω : Set Plane} {x₀ : Plane} {r : ℝ≥0}
    (hr : 0 < r) (hSΩ : ball x₀ r ⊆ Ω) {u f : Plane → F}
    {B : Fin 2 → Plane → F →L[ℝ] F} {Q : Plane → F →L[ℝ] F} {L β : ℝ≥0}
    (hβ : 0 < β) (hβ₁ : β < 1) (hu : LipschitzOnWith L u (closedBall x₀ r))
    {CB : Fin 2 → ℝ≥0} {CQ Cf : ℝ≥0}
    (hB : ∀ j, HolderOnWith (CB j) β (B j) (closedBall x₀ r))
    (hQ : HolderOnWith CQ β Q (closedBall x₀ r))
    (hf : HolderOnWith Cf β f (closedBall x₀ r))
    (hweak : ∀ η : Plane → ℝ, ContDiff ℝ ∞ η → HasCompactSupport η → tsupport η ⊆ Ω →
      ∫ x, (Δ η x • u x + η x • lowerOrder B Q u x) = ∫ x, η x • f x) :
    ContDiffAt ℝ 2 u x₀ ∧ Δ u x₀ = f x₀ - lowerOrder B Q u x₀ := by
  let S := ball x₀ (r : ℝ)
  let U := ball x₀ ((r : ℝ) / 2)
  let G (x : Plane) := f x - lowerOrder B Q u x
  have hU : U ⊆ S := ball_subset_ball (half_le_self r.coe_nonneg)
  have hcU : ContinuousOn u S := (hu.mono ball_subset_closedBall).continuousOn
  have hcF : ContinuousOn f (closedBall x₀ r) := hf.continuousOn hβ
  have hcQ : ContinuousOn Q (closedBall x₀ r) := hQ.continuousOn hβ
  have hcB (j : Fin 2) : ContinuousOn (B j) (closedBall x₀ r) := (hB j).continuousOn hβ
  obtain ⟨Mu, hMu⟩ := exists_nnnorm_bound (isCompact_closedBall _ _) hu.continuousOn
  obtain ⟨Mf, hMf⟩ := exists_nnnorm_bound (isCompact_closedBall _ _) hcF
  obtain ⟨Mq, hMq⟩ := exists_nnnorm_bound (isCompact_closedBall _ _) hcQ
  choose Mb hMb using fun j ↦ exists_nnnorm_bound (isCompact_closedBall _ _) (hcB j)
  let Md : ℝ≥0 := (∑ j, Mb j * L) + Mq * Mu
  let M : ℝ≥0 := Mf + Md
  have hD (j : Fin 2) (x : Plane) (hx : x ∈ S) :
      ‖fderiv ℝ u x (EuclideanSpace.single j 1)‖ ≤ L := by
    have hh := norm_fderiv_le_of_lipschitzOn ℝ (isOpen_ball.mem_nhds hx)
      (hu.mono ball_subset_closedBall)
    exact ((fderiv ℝ u x).le_opNorm _).trans
      (by simpa [EuclideanSpace.single, PiLp.norm_single] using hh)
  have hMd (x : Plane) (hx : x ∈ S) : ‖lowerOrder B Q u x‖ ≤ Md := by
    have hxc := ball_subset_closedBall hx
    unfold lowerOrder Md
    push_cast
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
      exact ((B j x).le_opNorm _).trans
        (mul_le_mul (hMb j x hxc) (hD j x hx) (norm_nonneg _) (by positivity))
    · exact ((Q x).le_opNorm _).trans
        (mul_le_mul (hMq x hxc) (hMu x hxc) (norm_nonneg _) (by positivity))
  have hMG (x : Plane) (hx : x ∈ S) : ‖G x‖ ≤ M :=
    (norm_sub_le _ _).trans (add_le_add (hMf x (ball_subset_closedBall hx)) (hMd x hx))
  have hum : AEStronglyMeasurable u (volume.restrict S) :=
    hcU.aestronglyMeasurable measurableSet_ball
  have hfm : AEStronglyMeasurable f (volume.restrict S) :=
    (hcF.mono ball_subset_closedBall).aestronglyMeasurable measurableSet_ball
  have hdm : AEStronglyMeasurable (lowerOrder B Q u) (volume.restrict S) := by
    have hbm (j : Fin 2) :
        AEStronglyMeasurable (fun x ↦ B j x (fderiv ℝ u x (EuclideanSpace.single j 1)))
          (volume.restrict S) :=
      (ContinuousLinearMap.id ℝ (F →L[ℝ] F)).aestronglyMeasurable_comp₂
        (((hcB j).mono ball_subset_closedBall).aestronglyMeasurable measurableSet_ball)
        ((measurable_fderiv ℝ u).aestronglyMeasurable.apply_continuousLinearMap _)
    have hqm : AEStronglyMeasurable (fun x ↦ Q x (u x)) (volume.restrict S) :=
      (ContinuousLinearMap.id ℝ (F →L[ℝ] F)).aestronglyMeasurable_comp₂
        ((hcQ.mono ball_subset_closedBall).aestronglyMeasurable measurableSet_ball) hum
    refine (((hbm 0).add (hbm 1)).add hqm).congr (Eventually.of_forall fun x ↦ ?_)
    simp only [lowerOrder, Fin.sum_univ_two, Pi.add_apply]
  have hGm : AEStronglyMeasurable G (volume.restrict S) := hfm.sub hdm
  let b := stdOrthonormalBasis ℝ F
  let v (i : Fin (Module.finrank ℝ F)) (x : Plane) := inner ℝ (b i) (u x)
  let g (i : Fin (Module.finrank ℝ F)) (x : Plane) := inner ℝ (b i) (G x)
  have hgm (i : Fin (Module.finrank ℝ F)) : AEStronglyMeasurable (g i) (volume.restrict S) :=
    (innerSL ℝ (b i)).continuous.comp_aestronglyMeasurable hGm
  have hgb (i : Fin (Module.finrank ℝ F)) (x : Plane) (hx : x ∈ S) : |g i x| ≤ M := by
    exact (abs_real_inner_le_norm (b i) (G x)).trans (by
      simpa only [b.orthonormal.1, one_mul] using hMG x hx)
  choose H hHs hHh he using fun i ↦ exists_harmonicOnNhd_eqOn_add_logPotential
    (U := S) (S := S) isOpen_ball Subset.rfl measurableSet_ball isBounded_ball
    ((innerSL ℝ (b i)).continuous.comp_continuousOn hcU) (hgm i) (hgb i)
    (component_weak_poisson measurableSet_ball hSΩ hweak hum hfm hdm
      (fun x hx ↦ hMu x (ball_subset_closedBall hx))
      (fun x hx ↦ hMf x (ball_subset_closedBall hx)) hMd (b i))
  let k (i : Fin (Module.finrank ℝ F)) := S.indicator (g i)
  have hkm (i : Fin (Module.finrank ℝ F)) : AEStronglyMeasurable (k i) volume :=
    (aestronglyMeasurable_indicator_iff measurableSet_ball).mpr (hgm i)
  have hkb (i : Fin (Module.finrank ℝ F)) (x : Plane) : |k i x| ≤ M := by
    by_cases hx : x ∈ S
    · simpa only [k, indicator_of_mem hx] using hgb i x hx
    · simp [k, indicator_of_notMem hx]
  obtain ⟨a, ha⟩ := (isBounded_ball : Bornology.IsBounded S).subset_closedBall 0
  have hks (i : Fin (Module.finrank ℝ F)) : Function.support (k i) ⊆ closedBall 0 a :=
    (support_indicator_subset (s := S) (f := g i)).trans ha
  have hN (i : Fin (Module.finrank ℝ F)) : ContDiff ℝ 1 (logPotential (k i)) :=
    contDiff_logPotential (hkm i) (hkb i) (hks i)
  have hHi (i : Fin (Module.finrank ℝ F)) (x : Plane) (hx : x ∈ S) :
      ContDiffAt ℝ 1 (H i) x :=
    ((hHs i).contDiffAt (isOpen_ball.mem_nhds hx)).of_le (WithTop.coe_le_coe.mpr le_top)
  have he' (i : Fin (Module.finrank ℝ F)) (x : Plane) (hx : x ∈ S) :
      v i =ᶠ[𝓝 x] fun y ↦ H i y + logPotential (k i) y :=
    (he i).eventuallyEq_of_mem (isOpen_ball.mem_nhds hx)
  have hc (i : Fin (Module.finrank ℝ F)) (x : Plane) (hx : x ∈ S) : ContDiffAt ℝ 1 (v i) x :=
    ((hHi i x hx).add (hN i).contDiffAt).congr_of_eventuallyEq (he' i x hx)
  have hud (x : Plane) (hx : x ∈ S) : DifferentiableAt ℝ u x :=
    (component_contDiffAt b (fun i ↦ hc i x hx)).differentiableAt one_ne_zero
  obtain ⟨CN, hCN⟩ := exists_holderWith_logPotentialGrad a hβ₁
  have hC (i : Fin (Module.finrank ℝ F)) : ∃ C, HolderOnWith C β (fderiv ℝ (v i)) U := by
    obtain ⟨CH, hCH⟩ := holderOnWith_harmonic_fderiv hr hβ₁.le (hHs i)
    let T := (innerSL ℝ : Plane →L[ℝ] (Plane →L[ℝ] ℝ))
    have hgN := (hCN (k i) M (hkm i) (hkb i) (hks i)).holderOnWith U
    refine ⟨_, (hCH.add (hgN.continuousLinearMap_comp T)).congr ?_⟩
    intro x hx
    have heq : fderiv ℝ (v i) x = fderiv ℝ (fun y ↦ H i y + logPotential (k i) y) x :=
      (he' i x (hU hx)).fderiv_eq
    rw [heq, fderiv_fun_add ((hHi i x (hU hx)).differentiableAt one_ne_zero)
      ((hN i).differentiable one_ne_zero x)]
    have hd := (hasGradientAt_logPotential (hkm i) (hkb i) (hks i) x).hasFDerivAt.fderiv
    rw [hd]
    rfl
  obtain ⟨CD, hCD⟩ := holderOnWith_fderiv_of_components b (fun x hx ↦ hud x (hU hx)) hC
  have hUi : U ⊆ closedBall x₀ r := hU.trans ball_subset_closedBall
  obtain ⟨Cu, hCu⟩ := (hu.mono hUi).holderOnWith_of_edist_le
    (fun _ hx _ hy ↦ edist_le_closedBall_diameter (hUi hx) (hUi hy)) hβ₁.le
  have hprod (j : Fin 2) : ∃ C, HolderOnWith C β
      (fun x ↦ B j x (fderiv ℝ u x (EuclideanSpace.single j 1))) U :=
    ⟨_, ((hB j).mono hUi).clm_apply
      (hCD.continuousLinearMap_comp (ContinuousLinearMap.apply ℝ F (EuclideanSpace.single j 1)))
      (fun x hx ↦ hMb j x (hUi hx)) (fun x hx ↦ hD j x (hU hx))⟩
  obtain ⟨_, hP₀⟩ := hprod 0
  obtain ⟨_, hP₁⟩ := hprod 1
  have hqu := (hQ.mono hUi).clm_apply hCu
    (fun x hx ↦ hMq x (hUi hx)) (fun x hx ↦ hMu x (hUi hx))
  have hLower := ((hP₀.add hP₁).add hqu).congr (g := lowerOrder B Q u)
    (fun x _ ↦ by simp only [lowerOrder, Pi.add_apply, Fin.sum_univ_two])
  have hGH := (hf.mono hUi).sub hLower
  have hx₀ : x₀ ∈ U := mem_ball_self (by positivity)
  have hC₂ (i : Fin (Module.finrank ℝ F)) :
      ContDiffAt ℝ 2 (v i) x₀ ∧ Δ (v i) x₀ = g i x₀ := by
    have hgH := hGH.continuousLinearMap_comp (innerSL ℝ (b i))
    have hkH := hgH.congr (g := k i) (fun x hx ↦ (indicator_of_mem (hU hx) _).symm)
    obtain ⟨hcd, hlap⟩ := contDiffAt_logPotential_of_holderOnWith
      (hkm i) (hkb i) (hks i) hβ hkH x₀ hx₀
    obtain ⟨hhd, hhl⟩ := hHh i x₀ (hU hx₀)
    have he₀ := he' i x₀ (hU hx₀)
    refine ⟨(hhd.add hcd).congr_of_eventuallyEq he₀, ?_⟩
    rw [(laplacian_congr_nhds he₀).eq_of_nhds]
    change Δ (H i + logPotential (k i)) x₀ = g i x₀
    rw [hhd.laplacian_add hcd, hhl.eq_of_nhds, Pi.zero_apply, zero_add, hlap]
    exact indicator_of_mem (hU hx₀) _
  have hu₂ := component_contDiffAt b (fun i ↦ (hC₂ i).1)
  refine ⟨hu₂, b.repr.injective ?_⟩
  ext i
  simp only [OrthonormalBasis.repr_apply_apply]
  exact (hu₂.laplacian_CLM_comp_left (l := innerSL ℝ (b i))).symm.trans (hC₂ i).2

/-- **Regularity of Lipschitz weak solutions** (blueprint E4, Note §5 (A4)). Let `Ω ⊆ ℝ²` be open,
`u` locally Lipschitz on `Ω`, and `Bⱼ, Q, f` Hölder near each point of `Ω` (exponents may differ).
If for every smooth compactly supported test function `η` with `tsupport η ⊆ Ω`
`∫ (Δη • u + η • (∑ⱼ Bⱼ ∂ⱼu + Q u)) = ∫ η • f`, where `∂ⱼu = fderiv ℝ u x eⱼ` (an a.e.
derivative), then `u` is `C²` on `Ω` and `Δu + ∑ⱼ Bⱼ ∂ⱼu + Q u = f` at every point of `Ω`. -/
theorem contDiffOn_of_weak_solution {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [FiniteDimensional ℝ F] {Ω : Set (EuclideanSpace ℝ (Fin 2))} (hΩ : IsOpen Ω)
    {u f : EuclideanSpace ℝ (Fin 2) → F} {B : Fin 2 → EuclideanSpace ℝ (Fin 2) → F →L[ℝ] F}
    {Q : EuclideanSpace ℝ (Fin 2) → F →L[ℝ] F}
    (hu : ∀ x ∈ Ω, ∃ U ∈ 𝓝 x, ∃ L : ℝ≥0, LipschitzOnWith L u U)
    (hB : ∀ j, ∀ x ∈ Ω, ∃ U ∈ 𝓝 x, ∃ C β : ℝ≥0, 0 < β ∧ HolderOnWith C β (B j) U)
    (hQ : ∀ x ∈ Ω, ∃ U ∈ 𝓝 x, ∃ C β : ℝ≥0, 0 < β ∧ HolderOnWith C β Q U)
    (hf : ∀ x ∈ Ω, ∃ U ∈ 𝓝 x, ∃ C β : ℝ≥0, 0 < β ∧ HolderOnWith C β f U)
    (hweak : ∀ η : EuclideanSpace ℝ (Fin 2) → ℝ, ContDiff ℝ ∞ η → HasCompactSupport η →
      tsupport η ⊆ Ω →
      ∫ x, (Δ η x • u x + η x • (∑ j, B j x (fderiv ℝ u x (EuclideanSpace.single j 1)) +
        Q x (u x))) = ∫ x, η x • f x) :
    ContDiffOn ℝ 2 u Ω ∧ ∀ x ∈ Ω,
      Δ u x + ∑ j, B j x (fderiv ℝ u x (EuclideanSpace.single j 1)) + Q x (u x) = f x := by
  have hlocal (x₀ : Plane) (hx₀ : x₀ ∈ Ω) :
      ContDiffAt ℝ 2 u x₀ ∧ Δ u x₀ = f x₀ - lowerOrder B Q u x₀ := by
    obtain ⟨Su, hSu, L, hu'⟩ := hu x₀ hx₀
    obtain ⟨Sq, hSq, Cq, βq, hβq, hQ'⟩ := hQ x₀ hx₀
    obtain ⟨Sf, hSf, Cf, βf, hβf, hf'⟩ := hf x₀ hx₀
    choose Sb hSb Cb βb hβb hB' using fun j ↦ hB j x₀ hx₀
    have hnb : Ω ∩ Su ∩ Sq ∩ Sf ∩ (⋂ j, Sb j) ∈ 𝓝 x₀ :=
      inter_mem (inter_mem (inter_mem (inter_mem (hΩ.mem_nhds hx₀) hSu) hSq) hSf)
        (iInter_mem.mpr hSb)
    obtain ⟨R, hR, hsub⟩ := Metric.mem_nhds_iff.mp hnb
    let r : ℝ≥0 := ⟨R / 2, (half_pos hR).le⟩
    have hr : 0 < r := half_pos hR
    have hS : closedBall x₀ r ⊆ Ω ∩ Su ∩ Sq ∩ Sf ∩ (⋂ j, Sb j) :=
      (closedBall_subset_ball (half_lt_self hR)).trans hsub
    let β := min (1 / 2 : ℝ≥0) (min (min (βb 0) (βb 1)) (min βq βf))
    have hβ : 0 < β := lt_min (by norm_num) (lt_min (lt_min (hβb 0) (hβb 1)) (lt_min hβq hβf))
    have hβ₁ : β < 1 := (min_le_left ..).trans_lt (by norm_num)
    have hβB (j : Fin 2) : β ≤ βb j := by
      have hh : β ≤ min (βb 0) (βb 1) := (min_le_right ..).trans (min_le_left ..)
      fin_cases j
      · exact hh.trans (min_le_left ..)
      · exact hh.trans (min_le_right ..)
    have hβQF : β ≤ min βq βf := (min_le_right ..).trans (min_le_right ..)
    have hdiam : ∀ x ∈ closedBall x₀ r, ∀ y ∈ closedBall x₀ r,
        edist x y ≤ ((2 * r : ℝ≥0) : ℝ≥0∞) := fun _ hx _ hy ↦ edist_le_closedBall_diameter hx hy
    have hex j : ∃ C, HolderOnWith C β (B j) (closedBall x₀ r) :=
      ⟨_, ((hB' j).mono (fun x hx ↦ mem_iInter.mp (hS hx).2 j)).of_le hdiam (hβB j)⟩
    choose Cb' hb using hex
    have hq := (hQ'.mono (fun x hx ↦ (hS hx).1.1.2)).of_le hdiam
      (hβQF.trans (min_le_left ..))
    have hfc := (hf'.mono (fun x hx ↦ (hS hx).1.2)).of_le hdiam
      (hβQF.trans (min_le_right ..))
    exact regularity_at_of_ball hr (fun x hx ↦ (hS (ball_subset_closedBall hx)).1.1.1.1)
      hβ hβ₁ (hu'.mono fun x hx ↦ (hS hx).1.1.1.2) hb hq hfc
      (fun η hη hηc hηU ↦ hweak η hη hηc hηU)
  refine ⟨fun x hx ↦ (hlocal x hx).1.contDiffWithinAt, fun x hx ↦ ?_⟩
  have he := (hlocal x hx).2
  rw [add_assoc, ← lowerOrder, he, sub_add_cancel]

end GLSolvability
