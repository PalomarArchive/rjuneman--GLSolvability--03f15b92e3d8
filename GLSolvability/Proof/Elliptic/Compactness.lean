/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GLSolvability.Proof.Elliptic.CompactnessAux
public import GLSolvability.Proof.Elliptic.Regularity
public import GLSolvability.Preliminaries.Analysis.Calculus.Rademacher.WeakLimitOperator
public import GLSolvability.Preliminaries.Topology.UniformSpace.AscoliExhaustion
public import GLSolvability.Preliminaries.Topology.UniformSpace.LocallyUniformConvergence

/-!
# Elliptic compactness

Node E6 of `BLUEPRINT.md` (Note §6(c)). Let `u n` be classical `C²` solutions of
`Δu + ∑ⱼ Bⱼ ∂ⱼu + Q u = f` with coefficients `B n`, `Q n`, `f n` continuous on open sets `Ωₙ n`
that eventually contain each compact subset of an open `Ω` (no monotonicity), the `u n` eventually
bounded on compacts, and the coefficients converging locally uniformly on `Ω` to locally Hölder
limits. Then a subsequence converges locally uniformly on `Ω` to a `C²` solution of the limit
equation.

The proof: the coefficients are eventually bounded on compacts (uniform convergence to continuous
limits); E3 makes the `u n` eventually equi-Lipschitz on compacts (`eventually_lipschitzOnWith`);
M14 extracts a locally uniformly convergent subsequence with a limit `v` that is Lipschitz on
compacts. Each `u n` satisfies the weak form (`integral_weak_form_of_contDiffAt`) for test functions
supported in `Ω` (eventually inside `Ωₙ n`); every term passes to the limit (uniform convergence on
the support, and `tendsto_integral_smul_fderiv_of_tendstoLocallyUniformlyOn` for the first-order
terms, after splitting `Bₙ = B + (Bₙ − B)`). So `v` is a locally Lipschitz weak solution of the
limit equation, and E4 makes it a `C²` classical solution.

## Main results

* `GLSolvability.elliptic_compactness`
-/

@[expose] public section

open Filter InnerProductSpace MeasureTheory Metric Set
open scoped ContDiff Laplacian NNReal Topology

namespace GLSolvability

private abbrev Plane := EuclideanSpace ℝ (Fin 2)

private theorem continuousOn_of_holder {X : Type*} [NormedAddCommGroup X]
    {Ω : Set Plane} {g : Plane → X}
    (h : ∀ x ∈ Ω, ∃ U ∈ 𝓝 x, ∃ C β : ℝ≥0, 0 < β ∧ HolderOnWith C β g U) : ContinuousOn g Ω :=
  fun x hx ↦
    let ⟨_, hU, _, _, hβ, hH⟩ := h x hx
    ((hH.continuousOn hβ).continuousAt hU).continuousWithinAt

private theorem eventually_norm_le_of_locallyUniform {X : Type*} [NormedAddCommGroup X]
    {Ω : Set Plane} (hΩ : IsOpen Ω)
    {g : ℕ → Plane → X} {g₀ : Plane → X} (hlim : TendstoLocallyUniformlyOn g g₀ atTop Ω)
    (hc : ContinuousOn g₀ Ω) {K : Set Plane} (hKΩ : K ⊆ Ω) (hK : IsCompact K) :
    ∃ M : ℝ, ∀ᶠ n in atTop, ∀ x ∈ K, ‖g n x‖ ≤ M := by
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn (hc.mono hKΩ)
  have hu := (tendstoLocallyUniformlyOn_iff_forall_isCompact hΩ).mp hlim K hKΩ hK
  refine ⟨M + 1, ?_⟩
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp hu 1 one_pos] with n hn x hx
  have h1 := hn x hx
  rw [dist_eq_norm] at h1
  have h2 := norm_sub_norm_le (g n x) (g₀ x)
  rw [norm_sub_rev] at h2
  linarith [hM x hx]

private theorem integrable_of_continuousOn_of_compact_support {X : Type*} [NormedAddCommGroup X]
    {S : Set Plane} (hS : IsCompact S) {G : Plane → X} (hc : ContinuousOn G S)
    (hs : ∀ x, x ∉ S → G x = 0) : Integrable G :=
  (integrableOn_iff_integrable_of_support_subset
    (fun x hx ↦ by_contra fun h ↦ hx (hs x h))).mp (hc.integrableOn_compact hS)

private theorem integrable_of_compact_support_and_norm_bound {X : Type*} [NormedAddCommGroup X]
    {f : Plane → X}
    {K : Set Plane} (hK : IsCompact K) (hf : AEStronglyMeasurable f)
    (hs : ∀ x, x ∉ K → f x = 0) {M : ℝ} (hM : ∀ x ∈ K, ‖f x‖ ≤ M) : Integrable f :=
  (integrableOn_iff_integrable_of_support_subset
    (fun x hx ↦ by_contra fun h ↦ hx (hs x h))).mp
    (Measure.integrableOn_of_bounded hK.measure_lt_top.ne hf
      (by filter_upwards [ae_restrict_mem hK.measurableSet] with x hx using hM x hx))

private theorem tendsto_integral_of_compact {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {S : Set Plane} (hS : IsCompact S) {G : ℕ → Plane → X} {g : Plane → X}
    (hGc : ∀ᶠ n in atTop, ContinuousOn (G n) S)
    (hGs : ∀ n, ∀ x, x ∉ S → G n x = 0) (hgs : ∀ x, x ∉ S → g x = 0)
    {M : ℝ} (hM : ∀ᶠ n in atTop, ∀ x ∈ S, ‖G n x‖ ≤ M)
    (hconv : ∀ x ∈ S, Tendsto (fun n ↦ G n x) atTop (𝓝 (g x))) :
    Tendsto (fun n ↦ ∫ x, G n x) atTop (𝓝 (∫ x, g x)) := by
  refine tendsto_integral_filter_of_dominated_convergence (S.indicator fun _ ↦ M) ?_ ?_ ?_ ?_
  · filter_upwards [hGc] with n hn
    have h1 := (aestronglyMeasurable_indicator_iff (μ := volume) hS.measurableSet).mpr
      (hn.aestronglyMeasurable hS.measurableSet)
    refine h1.congr (Eventually.of_forall fun x ↦ ?_)
    by_cases hx : x ∈ S
    · simp [indicator_of_mem hx]
    · simp [indicator_of_notMem hx, hGs n x hx]
  · filter_upwards [hM] with n hn
    refine Eventually.of_forall fun x ↦ ?_
    by_cases hx : x ∈ S
    · simpa [indicator_of_mem hx] using hn x hx
    · simp [indicator_of_notMem hx, hGs n x hx]
  · exact (integrableOn_const hS.measure_lt_top.ne).integrable_indicator hS.measurableSet
  · refine Eventually.of_forall fun x ↦ ?_
    by_cases hx : x ∈ S
    · exact hconv x hx
    · simp only [hGs _ x hx, hgs x hx]
      exact tendsto_const_nhds

private theorem continuous_test_smul_operator {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] {Ω : Set Plane} (hΩ : IsOpen Ω)
    {T : Plane → X →L[ℝ] X} (hT : ContinuousOn T Ω) {η : Plane → ℝ} (hη : Continuous η)
    (hηΩ : tsupport η ⊆ Ω) : Continuous (fun x ↦ η x • T x) :=
  ContinuousOn.continuous_of_tsupport_subset (hη.continuousOn.smul hT) hΩ
    ((tsupport_smul_subset_left _ _).trans hηΩ)

/-- **Elliptic compactness** (blueprint E6, Note §6(c)). Classical solutions `u n` of
`Δu + ∑ⱼ Bₙⱼ ∂ⱼu + Qₙ u = fₙ` on open sets `Ωₙ n` exhausting `Ω` (each compact subset of `Ω` lies
in `Ωₙ n` for all large `n`), eventually bounded on each compact subset of `Ω`, with continuous
coefficients converging locally uniformly on `Ω` to locally Hölder limits `B, Q, f`, have a
subsequence converging locally uniformly on `Ω` to a `C²` solution of
`Δv + ∑ⱼ Bⱼ ∂ⱼv + Q v = f` on `Ω`. -/
theorem elliptic_compactness {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [FiniteDimensional ℝ F] {Ω : Set (EuclideanSpace ℝ (Fin 2))} (hΩ : IsOpen Ω)
    {Ωₙ : ℕ → Set (EuclideanSpace ℝ (Fin 2))} (hΩₙ : ∀ n, IsOpen (Ωₙ n))
    (hexh : ∀ K ⊆ Ω, IsCompact K → ∀ᶠ n in atTop, K ⊆ Ωₙ n)
    {u fₙ : ℕ → EuclideanSpace ℝ (Fin 2) → F}
    {Bₙ : ℕ → Fin 2 → EuclideanSpace ℝ (Fin 2) → F →L[ℝ] F}
    {Qₙ : ℕ → EuclideanSpace ℝ (Fin 2) → F →L[ℝ] F}
    {B : Fin 2 → EuclideanSpace ℝ (Fin 2) → F →L[ℝ] F}
    {Q : EuclideanSpace ℝ (Fin 2) → F →L[ℝ] F} {f : EuclideanSpace ℝ (Fin 2) → F}
    (hu : ∀ n, ∀ x ∈ Ωₙ n, ContDiffAt ℝ 2 (u n) x)
    (hBc : ∀ n j, ContinuousOn (Bₙ n j) (Ωₙ n)) (hQc : ∀ n, ContinuousOn (Qₙ n) (Ωₙ n))
    (hfc : ∀ n, ContinuousOn (fₙ n) (Ωₙ n))
    (heq : ∀ n, ∀ x ∈ Ωₙ n, Δ (u n) x +
      ∑ j, Bₙ n j x (fderiv ℝ (u n) x (EuclideanSpace.single j 1)) + Qₙ n x (u n x) = fₙ n x)
    (hbdd : ∀ K ⊆ Ω, IsCompact K → ∃ C : ℝ, ∀ᶠ n in atTop, ∀ x ∈ K, ‖u n x‖ ≤ C)
    (hBlim : ∀ j, TendstoLocallyUniformlyOn (fun n ↦ Bₙ n j) (B j) atTop Ω)
    (hQlim : TendstoLocallyUniformlyOn Qₙ Q atTop Ω)
    (hflim : TendstoLocallyUniformlyOn fₙ f atTop Ω)
    (hB : ∀ j, ∀ x ∈ Ω, ∃ U ∈ 𝓝 x, ∃ C β : ℝ≥0, 0 < β ∧ HolderOnWith C β (B j) U)
    (hQ : ∀ x ∈ Ω, ∃ U ∈ 𝓝 x, ∃ C β : ℝ≥0, 0 < β ∧ HolderOnWith C β Q U)
    (hf : ∀ x ∈ Ω, ∃ U ∈ 𝓝 x, ∃ C β : ℝ≥0, 0 < β ∧ HolderOnWith C β f U) :
    ∃ (φ : ℕ → ℕ) (v : EuclideanSpace ℝ (Fin 2) → F), StrictMono φ ∧
      TendstoLocallyUniformlyOn (fun n ↦ u (φ n)) v atTop Ω ∧ ContDiffOn ℝ 2 v Ω ∧
      ∀ x ∈ Ω, Δ v x + ∑ j, B j x (fderiv ℝ v x (EuclideanSpace.single j 1)) + Q x (v x) = f x := by
  classical
  have hBc' (j : Fin 2) : ContinuousOn (B j) Ω := continuousOn_of_holder (hB j)
  have hQc' : ContinuousOn Q Ω := continuousOn_of_holder hQ
  have hfc' : ContinuousOn f Ω := continuousOn_of_holder hf
  -- Locally uniform coefficient convergence gives bounds on each compact set.
  have hcoef : ∀ K ⊆ Ω, IsCompact K → ∃ M : ℝ, ∀ᶠ n in atTop, ∀ x ∈ K,
      (∀ j, ‖Bₙ n j x‖ ≤ M) ∧ ‖Qₙ n x‖ ≤ M ∧ ‖fₙ n x‖ ≤ M := by
    intro K hKΩ hK
    obtain ⟨M0, h0⟩ := eventually_norm_le_of_locallyUniform hΩ (hBlim 0) (hBc' 0) hKΩ hK
    obtain ⟨M1, h1⟩ := eventually_norm_le_of_locallyUniform hΩ (hBlim 1) (hBc' 1) hKΩ hK
    obtain ⟨MQ, hq⟩ := eventually_norm_le_of_locallyUniform hΩ hQlim hQc' hKΩ hK
    obtain ⟨Mf, hf'⟩ := eventually_norm_le_of_locallyUniform hΩ hflim hfc' hKΩ hK
    refine ⟨max (max M0 M1) (max MQ Mf), ?_⟩
    filter_upwards [h0, h1, hq, hf'] with n h0 h1 hq hf' x hx
    refine ⟨fun j ↦ ?_, (hq x hx).trans (by simp), (hf' x hx).trans (by simp)⟩
    fin_cases j
    · exact (h0 x hx).trans (by simp)
    · exact (h1 x hx).trans (by simp)
  -- The interior estimate supplies equicontinuity for the subsequence extraction.
  have hgrad := GLSolvability.eventually_norm_fderiv_le hΩ hexh hu heq hbdd hcoef
  have hlip := GLSolvability.eventually_lipschitzOnWith hΩ hexh hu heq hbdd hcoef
  obtain ⟨φ, v, hφ, hlim, hvlip⟩ := exists_tendstoLocallyUniformlyOn_subseq hΩ hbdd hlip
  refine ⟨φ, v, hφ, hlim, ?_⟩
  have hφt := hφ.tendsto_atTop
  have hvloc : ∀ x ∈ Ω, ∃ U ∈ 𝓝 x, ∃ L : ℝ≥0, LipschitzOnWith L v U := by
    intro x hx
    obtain ⟨r, hr, hsub⟩ := Metric.isOpen_iff.mp hΩ x hx
    have hs : closedBall x (r / 2) ⊆ Ω := (closedBall_subset_ball (half_lt_self hr)).trans hsub
    obtain ⟨L, hL⟩ := hvlip _ hs (isCompact_closedBall _ _)
    exact ⟨_, closedBall_mem_nhds x (half_pos hr), L, hL⟩
  have hvc : ContinuousOn v Ω := fun x hx ↦
    let ⟨_, hU, _, hL⟩ := hvloc x hx
    (hL.continuousOn.continuousAt hU).continuousWithinAt
  have hgradφ : ∀ K ⊆ Ω, IsCompact K → ∃ C : ℝ, ∀ᶠ n in atTop, ∀ x ∈ K,
      DifferentiableAt ℝ (u (φ n)) x ∧ ‖fderiv ℝ (u (φ n)) x‖ ≤ C := fun K hKΩ hK ↦
    let ⟨G, hG⟩ := hgrad K hKΩ hK
    ⟨G, hφt.eventually hG⟩
  -- Pass each term of the weak identity to the limit.
  have hweak : ∀ η : EuclideanSpace ℝ (Fin 2) → ℝ, ContDiff ℝ ∞ η → HasCompactSupport η →
      tsupport η ⊆ Ω →
      ∫ x, (Δ η x • v x + η x • (∑ j, B j x (fderiv ℝ v x (EuclideanSpace.single j 1)) +
        Q x (v x))) = ∫ x, η x • f x := by
    intro η hη hηc hηΩ
    set S := tsupport η with hSdef
    have hS : IsCompact S := hηc
    have hη2 : ContDiff ℝ 2 η := hη.of_le (WithTop.coe_le_coe.mpr le_top)
    have hη0 : ∀ x, x ∉ S → η x = 0 := fun x hx ↦ image_eq_zero_of_notMem_tsupport hx
    have hΔη0 : ∀ x, x ∉ S → Δ η x = 0 := fun x hx ↦ laplacian_eq_zero_of_notMem_tsupport hx
    have hΔηc : Continuous (Δ η) := hη2.continuous_laplacian
    obtain ⟨Mη, hMη⟩ := hS.exists_bound_of_continuousOn hη.continuous.continuousOn
    obtain ⟨MΔ, hMΔ⟩ := hS.exists_bound_of_continuousOn hΔηc.continuousOn
    obtain ⟨C, hC⟩ := hbdd S hηΩ hS
    obtain ⟨M, hM⟩ := hcoef S hηΩ hS
    obtain ⟨G, hG⟩ := hgradφ S hηΩ hS
    have hin : ∀ᶠ n in atTop, S ⊆ Ωₙ (φ n) := hφt.eventually (hexh S hηΩ hS)
    have hCφ := hφt.eventually hC
    have hMφ := hφt.eventually hM
    have hDc (n : ℕ) (hn : S ⊆ Ωₙ (φ n)) (j : Fin 2) :
        ContinuousOn (fun x ↦ fderiv ℝ (u (φ n)) x (EuclideanSpace.single j 1)) S :=
      fun x hx ↦ (((hu (φ n) x (hn hx)).continuousAt_fderiv (by norm_num)).clm_apply
        continuousAt_const).continuousWithinAt
    have huc (n : ℕ) (hn : S ⊆ Ωₙ (φ n)) : ContinuousOn (u (φ n)) S :=
      fun x hx ↦ (hu (φ n) x (hn hx)).continuousAt.continuousWithinAt
    have hDb (n : ℕ) (hn : ∀ x ∈ S, DifferentiableAt ℝ (u (φ n)) x ∧ ‖fderiv ℝ (u (φ n)) x‖ ≤ G)
        (j : Fin 2) (x : Plane) (hx : x ∈ S) :
        ‖fderiv ℝ (u (φ n)) x (EuclideanSpace.single j 1)‖ ≤ G :=
      ((fderiv ℝ (u (φ n)) x).le_opNorm _).trans (by simpa using (hn x hx).2)
    let A : ℕ → Plane → F := fun n x ↦ Δ η x • u (φ n) x
    let Bt : ℕ → Fin 2 → Plane → F := fun n j x ↦
      η x • B j x (fderiv ℝ (u (φ n)) x (EuclideanSpace.single j 1))
    let Dt : ℕ → Fin 2 → Plane → F := fun n j x ↦
      η x • (Bₙ (φ n) j x - B j x) (fderiv ℝ (u (φ n)) x (EuclideanSpace.single j 1))
    let Ct : ℕ → Plane → F := fun n x ↦ η x • Qₙ (φ n) x (u (φ n) x)
    have hsplit (n : ℕ) (x : Plane) : Δ η x • u (φ n) x + η x • (∑ j, Bₙ (φ n) j x
        (fderiv ℝ (u (φ n)) x (EuclideanSpace.single j 1)) + Qₙ (φ n) x (u (φ n) x)) =
        A n x + ((Bt n 0 x + Dt n 0 x) + (Bt n 1 x + Dt n 1 x) + Ct n x) := by
      simp only [A, Bt, Dt, Ct, Fin.sum_univ_two, sub_apply, smul_sub,
        smul_add]
      abel
    have hIA (n : ℕ) (hn : S ⊆ Ωₙ (φ n)) : Integrable (A n) :=
      integrable_of_continuousOn_of_compact_support hS (hΔηc.continuousOn.smul (huc n hn))
        (fun x hx ↦ by simp [A, hΔη0 x hx])
    have hIBt (n : ℕ) (hn : S ⊆ Ωₙ (φ n)) (j : Fin 2) : Integrable (Bt n j) :=
      integrable_of_continuousOn_of_compact_support hS
        (hη.continuous.continuousOn.smul (((hBc' j).mono hηΩ).clm_apply (hDc n hn j)))
        (fun x hx ↦ by simp [Bt, hη0 x hx])
    have hIDt (n : ℕ) (hn : S ⊆ Ωₙ (φ n)) (j : Fin 2) : Integrable (Dt n j) :=
      integrable_of_continuousOn_of_compact_support hS
        (hη.continuous.continuousOn.smul
          ((((hBc (φ n) j).mono hn).sub ((hBc' j).mono hηΩ)).clm_apply (hDc n hn j)))
        (fun x hx ↦ by simp [Dt, hη0 x hx])
    have hICt (n : ℕ) (hn : S ⊆ Ωₙ (φ n)) : Integrable (Ct n) :=
      integrable_of_continuousOn_of_compact_support hS
        (hη.continuous.continuousOn.smul (((hQc (φ n)).mono hn).clm_apply (huc n hn)))
        (fun x hx ↦ by simp [Ct, hη0 x hx])
    -- the weak identity for `u (φ n)`, decomposed
    have hLn : ∀ᶠ n in atTop, (∫ x, A n x) + (((∫ x, Bt n 0 x) + ∫ x, Dt n 0 x) +
        ((∫ x, Bt n 1 x) + ∫ x, Dt n 1 x) + ∫ x, Ct n x) = ∫ x, η x • fₙ (φ n) x := by
      filter_upwards [hin] with n hn
      rw [← GLSolvability.integral_weak_form_of_contDiffAt (hΩₙ (φ n)) (hu (φ n)) (hfc (φ n))
        (heq (φ n)) hη hηc hn]
      simp only [hsplit n]
      have i0 : Integrable (fun x ↦ Bt n 0 x + Dt n 0 x) := (hIBt n hn 0).add (hIDt n hn 0)
      have i1 : Integrable (fun x ↦ Bt n 1 x + Dt n 1 x) := (hIBt n hn 1).add (hIDt n hn 1)
      have i01 : Integrable (fun x ↦ (Bt n 0 x + Dt n 0 x) + (Bt n 1 x + Dt n 1 x)) :=
        i0.add i1
      have i012 : Integrable
          (fun x ↦ (Bt n 0 x + Dt n 0 x) + (Bt n 1 x + Dt n 1 x) + Ct n x) :=
        i01.add (hICt n hn)
      rw [integral_add (hIA n hn) i012, integral_add i01 (hICt n hn), integral_add i0 i1,
        integral_add (hIBt n hn 0) (hIDt n hn 0), integral_add (hIBt n hn 1) (hIDt n hn 1)]
    -- limits of the pieces
    have hAlim : Tendsto (fun n ↦ ∫ x, A n x) atTop (𝓝 (∫ x, Δ η x • v x)) :=
      tendsto_integral_of_compact hS (hin.mono fun n hn ↦ hΔηc.continuousOn.smul (huc n hn))
        (fun n x hx ↦ by simp [A, hΔη0 x hx]) (fun x hx ↦ by simp [hΔη0 x hx]) (M := MΔ * C)
        (hCφ.mono fun n hn x hx ↦ by
          rw [norm_smul]
          exact mul_le_mul (hMΔ x hx) (hn x hx) (norm_nonneg _) ((norm_nonneg _).trans (hMΔ x hx)))
        (fun x hx ↦ tendsto_const_nhds.smul (hlim.tendsto_at (hηΩ hx)))
    have hBtlim (j : Fin 2) : Tendsto (fun n ↦ ∫ x, Bt n j x) atTop
        (𝓝 (∫ x, η x • B j x (fderiv ℝ v x (EuclideanSpace.single j 1)))) :=
      tendsto_integral_smul_fderiv_of_tendstoLocallyUniformlyOn (μ := volume) hΩ hgradφ hlim
        (hBc' j) hη.continuous hηc hηΩ _
    have hDtlim (j : Fin 2) : Tendsto (fun n ↦ ∫ x, Dt n j x) atTop (𝓝 0) := by
      have hBj := (hBlim j).comp_strictMono hφ
      obtain ⟨MB, hMB⟩ := hS.exists_bound_of_continuousOn ((hBc' j).mono hηΩ)
      have h := tendsto_integral_of_compact hS (G := fun n ↦ Dt n j) (g := fun _ ↦ (0 : F))
        (hin.mono fun n hn ↦ hη.continuous.continuousOn.smul
          ((((hBc (φ n) j).mono hn).sub ((hBc' j).mono hηΩ)).clm_apply (hDc n hn j)))
        (fun n x hx ↦ by simp [Dt, hη0 x hx]) (fun _ _ ↦ rfl) (M := Mη * ((M + MB) * G))
        (by
          filter_upwards [hMφ, hG] with n hMn hGn x hx
          simp only [Dt, norm_smul]
          refine mul_le_mul (hMη x hx) (((Bₙ (φ n) j x - B j x).le_opNorm _).trans
            (mul_le_mul ((norm_sub_le _ _).trans (add_le_add ((hMn x hx).1 j) (hMB x hx)))
              (hDb n hGn j x hx) (norm_nonneg _) ?_)) (norm_nonneg _)
            ((norm_nonneg _).trans (hMη x hx))
          exact add_nonneg ((norm_nonneg _).trans ((hMn x hx).1 j))
            ((norm_nonneg _).trans (hMB x hx)))
        (fun x hx ↦ by
          have h1 := tendsto_iff_norm_sub_tendsto_zero.mp (hBj.tendsto_at (hηΩ hx))
          have h2 : Tendsto (fun n ↦ ‖η x‖ * (‖Bₙ (φ n) j x - B j x‖ * G)) atTop (𝓝 0) := by
            simpa using tendsto_const_nhds.mul (h1.mul_const G)
          refine squeeze_zero_norm' ?_ h2
          filter_upwards [hG] with n hGn
          simp only [Dt, norm_smul]
          exact mul_le_mul_of_nonneg_left (((Bₙ (φ n) j x - B j x).le_opNorm _).trans
            (mul_le_mul_of_nonneg_left (hDb n hGn j x hx) (norm_nonneg _))) (norm_nonneg _))
      simpa using h
    have hCtlim : Tendsto (fun n ↦ ∫ x, Ct n x) atTop (𝓝 (∫ x, η x • Q x (v x))) :=
      tendsto_integral_of_compact hS
        (hin.mono fun n hn ↦ hη.continuous.continuousOn.smul
          (((hQc (φ n)).mono hn).clm_apply (huc n hn)))
        (fun n x hx ↦ by simp [Ct, hη0 x hx]) (fun x hx ↦ by simp [hη0 x hx]) (M := Mη * (M * C))
        (by
          filter_upwards [hMφ, hCφ] with n hMn hCn x hx
          simp only [Ct, norm_smul]
          exact mul_le_mul (hMη x hx) (((Qₙ (φ n) x).le_opNorm _).trans
            (mul_le_mul (hMn x hx).2.1 (hCn x hx) (norm_nonneg _)
              ((norm_nonneg _).trans (hMn x hx).2.1))) (norm_nonneg _)
            ((norm_nonneg _).trans (hMη x hx)))
        (fun x hx ↦ tendsto_const_nhds.smul
          (((continuous_fst.clm_apply continuous_snd).tendsto (Q x, v x)).comp
            (((hQlim.comp_strictMono hφ).tendsto_at (hηΩ hx)).prodMk_nhds
              (hlim.tendsto_at (hηΩ hx)))))
    have hflim' : Tendsto (fun n ↦ ∫ x, η x • fₙ (φ n) x) atTop (𝓝 (∫ x, η x • f x)) :=
      tendsto_integral_of_compact hS
        (hin.mono fun n hn ↦ hη.continuous.continuousOn.smul ((hfc (φ n)).mono hn))
        (fun n x hx ↦ by simp [hη0 x hx]) (fun x hx ↦ by simp [hη0 x hx]) (M := Mη * M)
        (hMφ.mono fun n hn x hx ↦ by
          rw [norm_smul]
          exact mul_le_mul (hMη x hx) (hn x hx).2.2 (norm_nonneg _)
            ((norm_nonneg _).trans (hMη x hx)))
        (fun x hx ↦ tendsto_const_nhds.smul ((hflim.comp_strictMono hφ).tendsto_at (hηΩ hx)))
    -- the limit integrand is integrable piecewise
    obtain ⟨J, hJ, hSJ, hJΩ⟩ := exists_compact_between hS hΩ hηΩ
    obtain ⟨L, hL⟩ := hvlip J hJΩ hJ
    have hvD (x : Plane) (hx : x ∈ S) : ‖fderiv ℝ v x‖ ≤ L :=
      norm_fderiv_le_of_lipschitzOn ℝ (mem_interior_iff_mem_nhds.mp (hSJ hx)) hL
    have hIvA : Integrable (fun x ↦ Δ η x • v x) :=
      integrable_of_continuousOn_of_compact_support hS (hΔηc.continuousOn.smul (hvc.mono hηΩ))
        (fun x hx ↦ by simp [hΔη0 x hx])
    have hIvB (j : Fin 2) :
        Integrable (fun x ↦ η x • B j x (fderiv ℝ v x (EuclideanSpace.single j 1))) := by
      have hBS := continuous_test_smul_operator hΩ (hBc' j) hη.continuous hηΩ
      obtain ⟨MB, hMB⟩ := hS.exists_bound_of_continuousOn hBS.continuousOn
      have hm := (ContinuousLinearMap.id ℝ (F →L[ℝ] F)).aestronglyMeasurable_comp₂ (μ := volume)
        hBS.aestronglyMeasurable
        ((measurable_fderiv ℝ v).aestronglyMeasurable.apply_continuousLinearMap
          (EuclideanSpace.single j (1 : ℝ)))
      refine integrable_of_compact_support_and_norm_bound hS (by simpa using hm)
        (fun x hx ↦ by simp [hη0 x hx]) (M := MB * L) fun x hx ↦ ?_
      have h1 := (η x • B j x).le_opNorm (fderiv ℝ v x (EuclideanSpace.single j 1))
      have h2 : ‖fderiv ℝ v x (EuclideanSpace.single j 1)‖ ≤ L :=
        ((fderiv ℝ v x).le_opNorm _).trans (by simpa using hvD x hx)
      simp only [smul_apply] at h1
      exact h1.trans (mul_le_mul (hMB x hx) h2 (norm_nonneg _) ((norm_nonneg _).trans (hMB x hx)))
    have hIvC : Integrable (fun x ↦ η x • Q x (v x)) :=
      integrable_of_continuousOn_of_compact_support hS
        (hη.continuous.continuousOn.smul ((hQc'.mono hηΩ).clm_apply (hvc.mono hηΩ)))
        (fun x hx ↦ by simp [hη0 x hx])
    have hLim : (∫ x, (Δ η x • v x + η x • (∑ j, B j x (fderiv ℝ v x (EuclideanSpace.single j 1)) +
        Q x (v x)))) = (∫ x, Δ η x • v x) +
          (((∫ x, η x • B 0 x (fderiv ℝ v x (EuclideanSpace.single 0 1))) + 0) +
          ((∫ x, η x • B 1 x (fderiv ℝ v x (EuclideanSpace.single 1 1))) + 0) +
          ∫ x, η x • Q x (v x)) := by
      simp only [Fin.sum_univ_two, smul_add, add_zero]
      have i01 : Integrable (fun x ↦ η x • B 0 x (fderiv ℝ v x (EuclideanSpace.single 0 1)) +
          η x • B 1 x (fderiv ℝ v x (EuclideanSpace.single 1 1))) := (hIvB 0).add (hIvB 1)
      have i012 : Integrable (fun x ↦ η x • B 0 x (fderiv ℝ v x (EuclideanSpace.single 0 1)) +
          η x • B 1 x (fderiv ℝ v x (EuclideanSpace.single 1 1)) + η x • Q x (v x)) :=
        i01.add hIvC
      rw [integral_add hIvA i012, integral_add i01 hIvC, integral_add (hIvB 0) (hIvB 1)]
    have hT := hAlim.add ((((hBtlim 0).add (hDtlim 0)).add ((hBtlim 1).add (hDtlim 1))).add
      hCtlim)
    rw [← hLim] at hT
    exact tendsto_nhds_unique (hT.congr' hLn) hflim'
  exact GLSolvability.contDiffOn_of_weak_solution hΩ hvloc hB hQ hf hweak

end GLSolvability
