/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
public import Mathlib.Topology.ContinuousMap.Bounded.Normed
public import Mathlib.Topology.MetricSpace.UniformConvergence
public import Mathlib.Topology.UniformSpace.LocallyUniformConvergence

/-!
# A diagonal Arzelà–Ascoli theorem on an open set

Node M14 of `BLUEPRINT.md`. Let `Ω` be an open subset of a finite-dimensional real normed space
and `u n : E → F` functions into a finite-dimensional real normed space. Suppose that on each
compact `K ⊆ Ω` the `u n` are, for all large `n`, uniformly bounded and Lipschitz with a common
constant. Then a subsequence converges locally uniformly on `Ω`, and the limit is Lipschitz on each
compact `K ⊆ Ω`.

The functions need only be controlled on each compact eventually, so this covers sequences `u n`
defined on open sets `Ω n` such that every compact `K ⊆ Ω` lies in `Ω n` for all large `n`
(blueprint E6), with no monotonicity of the `Ω n`.

## Main results

* `exists_tendstoLocallyUniformlyOn_subseq`
-/

@[expose] public section

open Filter Topology Set
open scoped NNReal BoundedContinuousFunction

variable {E F : Type*} [NormedAddCommGroup E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

private theorem compact_restrictions {K : Set E} {u : ℕ → E → F} {C : ℝ} {L : ℝ≥0}
    (hK : IsCompact K) (hb : ∀ᶠ n in atTop, ∀ x ∈ K, ‖u n x‖ ≤ C)
    (hl : ∀ᶠ n in atTop, LipschitzOnWith L (u n) K) :
    ∃ (w : ℕ → K →ᵇ F) (S : Set (K →ᵇ F)), IsCompact S ∧ (∀ n, w n ∈ S) ∧
      ∀ᶠ n in atTop, ∀ x : K, w n x = u n x := by
  classical
  let : CompactSpace K := isCompact_iff_compactSpace.mp hK
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hb.and hl)
  -- The initial terms may lack either bound. Replace them by zero on this compact set.
  let w (n : ℕ) : K →ᵇ F :=
    if hn : N ≤ n then
      BoundedContinuousFunction.ofNormedAddCommGroup (fun x : K => u n x)
        ((hN n hn).2.to_restrict.continuous) C (fun x => (hN n hn).1 x x.property)
    else 0
  have hw (n : ℕ) (hn : N ≤ n) (x : K) : w n x = u n x := by
    dsimp only [w]
    rw [dif_pos hn]
    rfl
  have hw₀ (n : ℕ) (hn : ¬ N ≤ n) : w n = 0 := dif_neg hn
  refine ⟨w, closure (range w), ?_, fun n => subset_closure (mem_range_self n),
    eventually_atTop.mpr ⟨N, hw⟩⟩
  apply BoundedContinuousFunction.arzela_ascoli (Metric.closedBall 0 (max C 0))
    (isCompact_closedBall _ _)
  · intro j x hj
    obtain ⟨n, rfl⟩ := hj
    rw [Metric.mem_closedBall, dist_zero_right]
    by_cases hn : N ≤ n
    · exact (hw n hn x).symm ▸ ((hN n hn).1 x x.property).trans (le_max_left _ _)
    · simp [hw₀ n hn]
  · apply UniformEquicontinuous.equicontinuous
    apply LipschitzWith.uniformEquicontinuous _ L
    rintro ⟨j, ⟨n, rfl⟩⟩
    by_cases hn : N ≤ n
    · apply LipschitzWith.of_dist_le_mul
      intro x y
      rw [hw n hn x, hw n hn y]
      exact (hN n hn).2.dist_le_mul x x.property y y.property
    · apply LipschitzWith.of_dist_le_mul
      intro x y
      simpa only [hw₀ n hn, BoundedContinuousFunction.coe_zero, Pi.zero_apply, dist_self] using
        (mul_nonneg L.coe_nonneg (dist_nonneg : 0 ≤ dist x y))

variable [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- **Diagonal Arzelà–Ascoli on an open set** (blueprint M14). If on every compact `K ⊆ Ω` the
functions `u n` are eventually uniformly bounded and eventually Lipschitz with a common constant,
then some subsequence converges locally uniformly on `Ω` to a function that is Lipschitz on every
compact `K ⊆ Ω`. -/
theorem exists_tendstoLocallyUniformlyOn_subseq {Ω : Set E} (hΩ : IsOpen Ω) {u : ℕ → E → F}
    (hbdd : ∀ K ⊆ Ω, IsCompact K → ∃ C : ℝ, ∀ᶠ n in atTop, ∀ x ∈ K, ‖u n x‖ ≤ C)
    (hlip : ∀ K ⊆ Ω, IsCompact K → ∃ L : ℝ≥0, ∀ᶠ n in atTop, LipschitzOnWith L (u n) K) :
    ∃ (φ : ℕ → ℕ) (v : E → F), StrictMono φ ∧
      TendstoLocallyUniformlyOn (fun n ↦ u (φ n)) v atTop Ω ∧
      ∀ K ⊆ Ω, IsCompact K → ∃ L : ℝ≥0, LipschitzOnWith L v K := by
  classical
  let : LocallyCompactSpace Ω := hΩ.locallyCompactSpace
  let K := CompactExhaustion.choice Ω
  let A (m : ℕ) : Set E := Subtype.val '' K m
  have hA (m : ℕ) : A m ⊆ Ω := by
    rintro _ ⟨y, _, rfl⟩
    exact y.property
  have hcA (m : ℕ) : IsCompact (A m) := (K.isCompact m).image continuous_subtype_val
  have hex (m : ℕ) :
      ∃ (w : ℕ → A m →ᵇ F) (S : Set (A m →ᵇ F)), IsCompact S ∧ (∀ n, w n ∈ S) ∧
        ∀ᶠ n in atTop, ∀ x : A m, w n x = u n x := by
    obtain ⟨C, hC⟩ := hbdd (A m) (hA m) (hcA m)
    obtain ⟨L, hL⟩ := hlip (A m) (hA m) (hcA m)
    exact compact_restrictions (hcA m) hC hL
  choose w S hS hw hagree using hex
  let (m : ℕ) : CompactSpace (S m) := isCompact_iff_compactSpace.mp (hS m)
  let U (n : ℕ) (m : ℕ) : S m := ⟨w m n, hw m n⟩
  obtain ⟨V, φ, hφ, hV⟩ := CompactSpace.tendsto_subseq U
  have hconv (m : ℕ) :
      TendstoUniformly (fun n (y : A m) => u (φ n) y) (V m).val atTop := by
    have ht : Tendsto (fun n => w m (φ n)) atTop (𝓝 (V m).val) :=
      continuous_subtype_val.continuousAt.tendsto.comp ((tendsto_pi_nhds.mp hV) m)
    rw [Metric.tendstoUniformly_iff]
    intro ε hε
    filter_upwards [Metric.tendstoUniformly_iff.mp
      (BoundedContinuousFunction.tendsto_iff_tendstoUniformly.mp ht) ε hε,
      hφ.tendsto_atTop.eventually (hagree m)] with n hn he y
    simpa only [he y] using hn y
  have hmem (x : E) (hx : x ∈ Ω) : x ∈ A (K.find ⟨x, hx⟩) :=
    ⟨⟨x, hx⟩, K.mem_find _, rfl⟩
  let v (x : E) : F :=
    if hx : x ∈ Ω then (V (K.find ⟨x, hx⟩)).val ⟨x, hmem x hx⟩ else 0
  have hv (x : E) (hx : x ∈ Ω) : Tendsto (fun n => u (φ n) x) atTop (𝓝 (v x)) := by
    rw [show v x = _ from dif_pos hx]
    exact (hconv (K.find ⟨x, hx⟩)).tendsto_at ⟨x, hmem x hx⟩
  refine ⟨φ, v, hφ, ?_, ?_⟩
  · rw [tendstoLocallyUniformlyOn_iff_forall_isCompact hΩ]
    intro J hJ hcJ
    have hcJ' : IsCompact (Subtype.val ⁻¹' J : Set Ω) := by
      apply IsEmbedding.subtypeVal.isCompact_iff.mpr
      rwa [image_preimage_eq_of_subset (by simpa using hJ)]
    obtain ⟨m, hm⟩ := K.exists_superset_of_isCompact hcJ'
    have hJA : J ⊆ A m := fun x hx => ⟨⟨x, hJ hx⟩, hm hx, rfl⟩
    have hval (y : A m) : (V m).val y = v y :=
      tendsto_nhds_unique ((hconv m).tendsto_at y) (hv y (hA m y.property))
    apply (tendstoUniformlyOn_iff_restrict.mpr ?_).mono hJA
    rw [show (A m).domRestrict v = ⇑(V m).val from funext fun y => (hval y).symm]
    exact hconv m
  · intro J hJ hcJ
    obtain ⟨L, hL⟩ := hlip J hJ hcJ
    refine ⟨L, LipschitzOnWith.of_dist_le_mul fun x hx y hy => ?_⟩
    apply le_of_tendsto ((hv x (hJ hx)).dist (hv y (hJ hy)))
    filter_upwards [hφ.tendsto_atTop.eventually hL] with n hn
    exact hn.dist_le_mul x hx y hy
