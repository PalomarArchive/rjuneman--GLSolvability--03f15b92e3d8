/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
import GLSolvability.Mathlib.Analysis.Calculus.Rademacher.WeakLimit

/-!
# Derivatives of locally uniform limits against operator weights

A vector-valued form of `tendsto_integral_fderiv_mul_of_tendstoLocallyUniformlyOn` (blueprint M15),
for blueprint E6. Let `u n → v` locally uniformly on an open `Ω` in a finite-dimensional real normed
space, with values in a finite-dimensional real inner product space `F`, the `u n` being, on each
compact `K ⊆ Ω` and for all large `n`, differentiable with uniformly bounded derivatives. If `T` is
continuous on `Ω` with values in `F →L[ℝ] F` and `η` is continuous with compact support in `Ω`, then
`∫ η • T (∂_e u n) → ∫ η • T (∂_e v)`, where `∂_e v = fderiv ℝ v · e` is the a.e. derivative.

The proof expands in an orthonormal basis `b` of `F`:
`⟪b k, η x • T x y⟫ = ∑ i, (η x * ⟪b k, T x (b i)⟫) * ⟪b i, y⟫`, where the weights
`η x * ⟪b k, T x (b i)⟫` are continuous on all of `E` (`T` is continuous on `Ω ⊇ tsupport η`), and
`⟪b i, fderiv ℝ (u n) x e⟫ = fderiv ℝ (fun y ↦ ⟪b i, u n y⟫) x e` wherever `u n` is differentiable
(for `v`: almost everywhere on `Ω`). M15 applies to the real functions `⟪b i, u n ·⟫`.

## Main results

* `tendsto_integral_smul_fderiv_of_tendstoLocallyUniformlyOn`
-/

open Filter MeasureTheory Topology Set Metric
open scoped NNReal InnerProductSpace

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  {Ω : Set E} {u : ℕ → E → F} {v : E → F}

omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ F] in
private theorem locally_lipschitz_of_uniform_derivative_bound (hΩ : IsOpen Ω)
    (hdiff : ∀ K ⊆ Ω, IsCompact K → ∃ C : ℝ,
      ∀ᶠ n in atTop, ∀ x ∈ K, DifferentiableAt ℝ (u n) x ∧ ‖fderiv ℝ (u n) x‖ ≤ C)
    (hlim : TendstoLocallyUniformlyOn u v atTop Ω) :
    ∀ x ∈ Ω, ∃ U ∈ 𝓝 x, ∃ L : ℝ≥0, LipschitzOnWith L v U := by
  intro x hx
  obtain ⟨R, hR, hsub⟩ := Metric.isOpen_iff.mp hΩ x hx
  let r := R / 2
  have hr : 0 < r := half_pos hR
  have hs : closedBall x r ⊆ Ω := (closedBall_subset_ball (half_lt_self hR)).trans hsub
  obtain ⟨C, hC⟩ := hdiff _ hs (isCompact_closedBall _ _)
  let L : ℝ≥0 := ⟨max C 0, le_max_right _ _⟩
  refine ⟨ball x r, ball_mem_nhds x hr, L, LipschitzOnWith.of_dist_le_mul ?_⟩
  intro y hy z hz
  have hy' := ball_subset_closedBall hy
  have hz' := ball_subset_closedBall hz
  apply le_of_tendsto ((hlim.tendsto_at (hs hy')).dist (hlim.tendsto_at (hs hz')))
  filter_upwards [hC] with n hn
  have hl : LipschitzOnWith L (u n) (closedBall x r) :=
    (convex_closedBall x r).lipschitzOnWith_of_nnnorm_fderiv_le (fun p hp => (hn p hp).1)
      (fun p hp => NNReal.coe_le_coe.mp ((hn p hp).2.trans (le_max_left _ _)))
  exact hl.dist_le_mul y hy' z hz'

private theorem ae_differentiableAt_of_uniform_derivative_bound (hΩ : IsOpen Ω)
    (hdiff : ∀ K ⊆ Ω, IsCompact K → ∃ C : ℝ,
      ∀ᶠ n in atTop, ∀ x ∈ K, DifferentiableAt ℝ (u n) x ∧ ‖fderiv ℝ (u n) x‖ ≤ C)
    (hlim : TendstoLocallyUniformlyOn u v atTop Ω) :
    ∀ᵐ x ∂μ, x ∈ Ω → DifferentiableAt ℝ v x := by
  choose U hU L hL using fun x : Ω =>
    locally_lipschitz_of_uniform_derivative_bound hΩ hdiff hlim x x.property
  obtain ⟨T, hT, hcover⟩ :=
    TopologicalSpace.isOpen_iUnion_countable (fun x => interior (U x)) fun _ => isOpen_interior
  have hAE : ∀ᵐ x ∂μ, ∀ i : T, x ∈ interior (U i) → DifferentiableAt ℝ v x := by
    let : Countable T := hT.to_subtype
    apply ae_all_iff.mpr
    intro i
    filter_upwards [(hL i).mono interior_subset |>.ae_differentiableWithinAt_of_mem (μ := μ)]
      with x hx hxi
    exact (hx hxi).differentiableAt (isOpen_interior.mem_nhds hxi)
  filter_upwards [hAE] with x hx hxΩ
  have hm : x ∈ ⋃ i, interior (U i) :=
    mem_iUnion.mpr ⟨⟨x, hxΩ⟩, mem_interior_iff_mem_nhds.mpr (hU ⟨x, hxΩ⟩)⟩
  rw [← hcover] at hm
  obtain ⟨i, hi, hxi⟩ := mem_iUnion₂.mp hm
  exact hx ⟨i, hi⟩ hxi

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] in
private theorem integrable_of_compact_support_of_bound {X : Type*} [NormedAddCommGroup X]
    {f : E → X} {K : Set E} (hK : IsCompact K) (hf : AEStronglyMeasurable f μ)
    (hs : Function.support f ⊆ K) {M : ℝ} (hM : ∀ x ∈ K, ‖f x‖ ≤ M) : Integrable f μ :=
  (integrableOn_iff_integrable_of_support_subset hs).mp
    (Measure.integrableOn_of_bounded hK.measure_lt_top.ne hf
      (by filter_upwards [ae_restrict_mem hK.measurableSet] with x hx using hM x hx))

/-- **Weak convergence of derivatives against operator weights.** If `u n → v` locally uniformly
on `Ω` with derivatives eventually bounded on compacts, `T` is continuous on `Ω`, and `η` is
continuous with compact support in `Ω`, then `∫ η • T (∂_e u n) dμ → ∫ η • T (∂_e v) dμ`. -/
theorem tendsto_integral_smul_fderiv_of_tendstoLocallyUniformlyOn (hΩ : IsOpen Ω)
    (hdiff : ∀ K ⊆ Ω, IsCompact K → ∃ C : ℝ,
      ∀ᶠ n in atTop, ∀ x ∈ K, DifferentiableAt ℝ (u n) x ∧ ‖fderiv ℝ (u n) x‖ ≤ C)
    (hlim : TendstoLocallyUniformlyOn u v atTop Ω) {T : E → F →L[ℝ] F} (hT : ContinuousOn T Ω)
    {η : E → ℝ} (hη : Continuous η) (hηc : HasCompactSupport η) (hηΩ : tsupport η ⊆ Ω) (e : E) :
    Tendsto (fun n ↦ ∫ x, η x • T x (fderiv ℝ (u n) x e) ∂μ) atTop
      (𝓝 (∫ x, η x • T x (fderiv ℝ v x e) ∂μ)) := by
  classical
  set K := tsupport η with hKdef
  have hK : IsCompact K := hηc
  have hη0 : ∀ x, x ∉ K → η x = 0 := fun x hx ↦ image_eq_zero_of_notMem_tsupport hx
  -- the operator weight `η • T` is continuous on all of `E`
  let S : E → F →L[ℝ] F := fun x ↦ η x • T x
  have hS : Continuous S := ContinuousOn.continuous_of_tsupport_subset
    (hη.continuousOn.smul hT) hΩ ((tsupport_smul_subset_left _ _).trans hηΩ)
  obtain ⟨MS, hMS⟩ := hK.exists_bound_of_continuousOn hS.continuousOn
  -- orthonormal basis, components, scalar weights
  let b := stdOrthonormalBasis ℝ F
  let w : ℕ → Fin (Module.finrank ℝ F) → E → ℝ := fun n i x ↦ inner ℝ (b i) (u n x)
  let w₀ : Fin (Module.finrank ℝ F) → E → ℝ := fun i x ↦ inner ℝ (b i) (v x)
  let g : F → Fin (Module.finrank ℝ F) → E → ℝ := fun c i x ↦ η x * inner ℝ c (T x (b i))
  have hg (c : F) (i) : Continuous (g c i) := ContinuousOn.continuous_of_tsupport_subset
    (hη.continuousOn.mul (continuousOn_const.inner (hT.clm_apply continuousOn_const))) hΩ
    (tsupport_mul_subset_left.trans hηΩ)
  have hgK (c : F) (i) : tsupport (g c i) ⊆ K := tsupport_mul_subset_left
  have hgc (c : F) (i) : HasCompactSupport (g c i) := hηc.mul_right
  have hfd : ∀ {f : E → F} {x : E}, DifferentiableAt ℝ f x → ∀ i,
      fderiv ℝ (fun y ↦ inner ℝ (b i) (f y)) x = (innerSL ℝ (b i)).comp (fderiv ℝ f x) :=
    fun hf _ ↦ (((innerSL ℝ _).hasFDerivAt).comp _ hf.hasFDerivAt).fderiv
  have hnorm : ∀ {f : E → F} {x : E}, DifferentiableAt ℝ f x → ∀ i,
      ‖fderiv ℝ (fun y ↦ inner ℝ (b i) (f y)) x‖ ≤ ‖fderiv ℝ f x‖ := by
    intro f x hf i
    rw [hfd hf i]
    refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
    rw [innerSL_apply_norm, b.orthonormal.1 i, one_mul]
  -- the real M15 for each component and each weight
  have hdiffw (i) : ∀ K ⊆ Ω, IsCompact K → ∃ C : ℝ, ∀ᶠ n in atTop, ∀ x ∈ K,
      DifferentiableAt ℝ (w n i) x ∧ ‖fderiv ℝ (w n i) x‖ ≤ C := by
    intro K' hK'Ω hK'
    obtain ⟨C, hC⟩ := hdiff K' hK'Ω hK'
    refine ⟨C, ?_⟩
    filter_upwards [hC] with n hn x hx
    exact ⟨((innerSL ℝ (b i)).differentiableAt).comp x (hn x hx).1,
      (hnorm (hn x hx).1 i).trans (hn x hx).2⟩
  have hlimw (i) : TendstoLocallyUniformlyOn (fun n ↦ w n i) (w₀ i) atTop Ω :=
    (innerSL ℝ (b i)).uniformContinuous.comp_tendstoLocallyUniformlyOn hlim
  have hM15 (c : F) (i) : Tendsto (fun n ↦ ∫ x, fderiv ℝ (w n i) x e * g c i x ∂μ) atTop
      (𝓝 (∫ x, fderiv ℝ (w₀ i) x e * g c i x ∂μ)) :=
    tendsto_integral_fderiv_mul_of_tendstoLocallyUniformlyOn hΩ (hdiffw i) (hlimw i) (hg c i)
      (hgc c i) ((hgK c i).trans hηΩ) e
  -- pointwise expansion in the basis
  have hexpand (c : F) (x : E) (D : F) :
      inner ℝ c (η x • T x D) = ∑ i, inner ℝ (b i) D * g c i x := by
    conv_lhs => rw [← b.sum_repr' D]
    simp only [map_sum, map_smul, inner_smul_right, inner_sum, Finset.mul_sum, g]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  -- componentwise identity for an integrand bounded on `K`
  have hcomp (D : E → F) (hD : AEStronglyMeasurable D μ) (M : ℝ) (hM : ∀ x ∈ K, ‖D x‖ ≤ M)
      (c : F) : inner ℝ c (∫ x, η x • T x (D x) ∂μ) =
        ∑ i, ∫ x, inner ℝ (b i) (D x) * g c i x ∂μ := by
    have hI : Integrable (fun x ↦ η x • T x (D x)) μ := by
      have hm : AEStronglyMeasurable (fun x ↦ S x (D x)) μ :=
        (ContinuousLinearMap.id ℝ (F →L[ℝ] F)).aestronglyMeasurable_comp₂
          hS.aestronglyMeasurable hD
      refine integrable_of_compact_support_of_bound hK (M := MS * M) (by simpa [S] using hm)
        ?_ ?_
      · intro x hx
        by_contra hxK
        exact hx (by simp [hη0 x hxK])
      · intro x hx
        have h1 := (S x).le_opNorm (D x)
        simp only [S, smul_apply] at h1
        exact h1.trans (mul_le_mul (hMS x hx) (hM x hx) (norm_nonneg _)
          ((norm_nonneg _).trans (hMS x hx)))
    have hcomm := (innerSL ℝ c).integral_comp_comm hI
    simp only [innerSL_apply_apply] at hcomm
    rw [← hcomm, ← integral_finsetSum]
    · simp only [hexpand]
    · intro i _
      obtain ⟨Mg, hMg⟩ := hK.exists_bound_of_continuousOn (hg c i).continuousOn
      refine integrable_of_compact_support_of_bound hK (M := M * Mg)
        (((innerSL ℝ (b i)).continuous.comp_aestronglyMeasurable hD).mul
          (hg c i).aestronglyMeasurable) ?_ ?_
      · intro x hx
        by_contra hxK
        exact hx (by simp [g, hη0 x hxK])
      · intro x hx
        rw [norm_mul]
        refine mul_le_mul ?_ (hMg x hx) (norm_nonneg _) ((norm_nonneg _).trans (hM x hx))
        refine (norm_inner_le_norm _ _).trans ?_
        rw [b.orthonormal.1 i, one_mul]
        exact hM x hx
  -- the sequence
  obtain ⟨C, hC⟩ := hdiff K hηΩ hK
  have hId (c : F) : ∀ᶠ n in atTop, inner ℝ c (∫ x, η x • T x (fderiv ℝ (u n) x e) ∂μ) =
      ∑ i, ∫ x, fderiv ℝ (w n i) x e * g c i x ∂μ := by
    filter_upwards [hC] with n hn
    rw [hcomp (fun x ↦ fderiv ℝ (u n) x e)
      ((measurable_fderiv ℝ (u n)).aestronglyMeasurable.apply_continuousLinearMap e) (C * ‖e‖)
      (fun x hx ↦ ((fderiv ℝ (u n) x).le_opNorm e).trans
        (mul_le_mul_of_nonneg_right (hn x hx).2 (norm_nonneg e))) c]
    refine Finset.sum_congr rfl fun i _ ↦ integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    by_cases hxK : x ∈ K
    · simp only [w, hfd (hn x hxK).1 i]
      rfl
    · simp [g, hη0 x hxK]
  -- the limit
  obtain ⟨J, hJ, hKJ, hJΩ⟩ := exists_compact_between hK hΩ hηΩ
  have hvloc : LocallyLipschitzOn J v := fun x hx ↦
    let ⟨U, hU, L, hL⟩ :=
      locally_lipschitz_of_uniform_derivative_bound hΩ hdiff hlim x (hJΩ hx)
    ⟨L, U, nhdsWithin_le_nhds hU, hL⟩
  obtain ⟨L, hL⟩ := hvloc.exists_lipschitzOnWith_of_compact hJ
  have hvD (x : E) (hx : x ∈ K) : ‖fderiv ℝ v x‖ ≤ L :=
    norm_fderiv_le_of_lipschitzOn ℝ (mem_interior_iff_mem_nhds.mp (hKJ hx)) hL
  have hvae := ae_differentiableAt_of_uniform_derivative_bound (μ := μ) hΩ hdiff hlim
  have hIdv (c : F) : inner ℝ c (∫ x, η x • T x (fderiv ℝ v x e) ∂μ) =
      ∑ i, ∫ x, fderiv ℝ (w₀ i) x e * g c i x ∂μ := by
    rw [hcomp (fun x ↦ fderiv ℝ v x e)
      ((measurable_fderiv ℝ v).aestronglyMeasurable.apply_continuousLinearMap e) (L * ‖e‖)
      (fun x hx ↦ ((fderiv ℝ v x).le_opNorm e).trans
        (mul_le_mul_of_nonneg_right (hvD x hx) (norm_nonneg e))) c]
    refine Finset.sum_congr rfl fun i _ ↦ integral_congr_ae ?_
    filter_upwards [hvae] with x hx
    by_cases hxK : x ∈ K
    · simp only [w₀, hfd (hx (hηΩ hxK)) i]
      rfl
    · simp [g, hη0 x hxK]
  -- reassemble
  have hkey (k) : Tendsto (fun n ↦ inner ℝ (b k) (∫ x, η x • T x (fderiv ℝ (u n) x e) ∂μ))
      atTop (𝓝 (inner ℝ (b k) (∫ x, η x • T x (fderiv ℝ v x e) ∂μ))) := by
    rw [hIdv (b k)]
    refine (tendsto_finsetSum _ fun i _ ↦ hM15 (b k) i).congr' ?_
    filter_upwards [hId (b k)] with n hn using hn.symm
  have hsum := tendsto_finsetSum Finset.univ fun k _ ↦ (hkey k).smul_const (b k)
  simpa only [b.sum_repr'] using hsum
