/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
import GLSolvability.Infra.ModeSystem.Basic

/-!
# Positivity propagation for the type-1 mode systems

Node K5 of `BLUEPRINT.md` (Lemmas 3.7 and 4.7 of the paper). For `k ≥ 1` and `σ = +1` the coupling
`M_{k,1}(m) = [[k², 2k], [2k, k² + 2m]]` (`m ≥ 0`) has nonnegative entries and positive diagonal,
so at an interior positive maximum of one component of a homogeneous solution, where the other
component is positive, the equation forces a positive second derivative: a contradiction.
Hence:

* if both components tend to `0` at one endpoint (`0` or `∞`) and are positive near it, they are
  positive on all of `(0, ∞)`;
* no solution has both components tending to `0` at both endpoints while being positive near one of
  them.

## Main results

* `GLSolvability.IsModeSolution.pos_of_tendsto_nhdsGT_zero`
* `GLSolvability.IsModeSolution.pos_of_tendsto_atTop`
* `GLSolvability.IsModeSolution.false_of_tendsto_zero_of_pos`
-/

open Set Filter Topology

namespace GLSolvability

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

variable {w : ℝ → ℝ} {k : ℕ} {u u' : ℝ → ℝ²}

/-- Components of a vector-valued derivative. -/
private theorem hasDerivAt_apply {v : ℝ → ℝ²} {v' : ℝ²} {r : ℝ} (h : HasDerivAt v v' r)
    (i : Fin 2) : HasDerivAt (fun s ↦ v s i) (v' i) r :=
  (EuclideanSpace.proj i : ℝ² →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt r h

private theorem continuousOn_component (hu : IsModeSolution w k 1 (Ioi 0) 0 u u') (i : Fin 2) :
    ContinuousOn (fun s ↦ u s i) (Ioi 0) := fun _ hr ↦
  (hasDerivAt_apply (hu _ hr).1 i).continuousAt.continuousWithinAt

private theorem tendsto_component {l : Filter ℝ} (h : Tendsto u l (𝓝 0)) (i : Fin 2) :
    Tendsto (fun s ↦ u s i) l (𝓝 0) := by
  have h' := ((EuclideanSpace.proj i : ℝ² →L[ℝ] ℝ).continuous.tendsto 0).comp h
  rw [map_zero] at h'
  exact h'

/-- **Key lemma.** A component of a homogeneous type-1 solution (`k ≥ 1`) has no local maximum at
a point where both components are positive. -/
private theorem not_isLocalMax (hk : 1 ≤ k) (hu : IsModeSolution w k 1 (Ioi 0) 0 u u') {r₀ : ℝ}
    (hr₀ : 0 < r₀) (i : Fin 2) (hmax : IsLocalMax (fun s ↦ u s i) r₀)
    (hpos : 0 < u r₀ 0 ∧ 0 < u r₀ 1) : False := by
  have hd := hasDerivAt_apply (hu r₀ hr₀).1 i
  have hz : u' r₀ i = 0 := hmax.hasDerivAt_eq_zero hd
  have hev : deriv (fun s ↦ u s i) =ᶠ[𝓝 r₀] fun s ↦ u' s i := by
    filter_upwards [Ioi_mem_nhds hr₀] with s hs using (hasDerivAt_apply (hu s hs).1 i).deriv
  have hle := hmax.deriv_deriv_nonpos hd.continuousAt
  rw [hev.deriv_eq, (hasDerivAt_apply (hu r₀ hr₀).2 i).deriv] at hle
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have hm : 0 ≤ w r₀ ^ 2 * r₀ ^ 2 := by positivity
  have hr2 : 0 < (r₀ ^ 2)⁻¹ := by positivity
  obtain ⟨h0, h1⟩ := hpos
  fin_cases i
  · simp [modeCoupling_apply] at hz hle
    simp only [hz, mul_zero] at hle
    have : 0 < (k : ℝ) ^ 2 * u r₀ 0 + 2 * k * u r₀ 1 := by positivity
    linarith [mul_pos hr2 this]
  · simp [modeCoupling_apply] at hz hle
    simp only [hz, mul_zero] at hle
    have : 0 < 2 * k * u r₀ 0 + ((k : ℝ) ^ 2 + 2 * (w r₀ ^ 2 * r₀ ^ 2)) * u r₀ 1 := by
      positivity
    linarith [mul_pos hr2 this]

/-- A function continuous on `[a, b]` that is larger at an interior point `t` than at both ends
has a local maximum in `(a, b)`. -/
private theorem exists_isLocalMax {g : ℝ → ℝ} {a b t : ℝ} (hg : ContinuousOn g (Icc a b))
    (hat : a < t) (htb : t < b) (ha : g a < g t) (hb : g b < g t) :
    ∃ c ∈ Ioo a b, IsLocalMax g c := by
  obtain ⟨c, hc, hmax⟩ := isCompact_Icc.exists_isMaxOn ⟨t, hat.le, htb.le⟩ hg
  have hct : g t ≤ g c := hmax ⟨hat.le, htb.le⟩
  have hca : c ≠ a := by rintro rfl; linarith
  have hcb : c ≠ b := by rintro rfl; linarith
  have hc' : c ∈ Ioo a b := ⟨lt_of_le_of_ne hc.1 (Ne.symm hca), lt_of_le_of_ne hc.2 hcb⟩
  exact ⟨c, hc', hmax.isLocalMax (Icc_mem_nhds hc'.1 hc'.2)⟩

/-- The set where one of the components is `≤ 0`, inside a compact interval in `(0, ∞)`, is
closed. -/
private theorem isClosed_bad (hu : IsModeSolution w k 1 (Ioi 0) 0 u u') {a b : ℝ} (ha : 0 < a) :
    IsClosed (Icc a b ∩ ((fun s ↦ u s 0) ⁻¹' Iic 0 ∪ (fun s ↦ u s 1) ⁻¹' Iic 0)) := by
  have hsub : Icc a b ⊆ Ioi 0 := fun s hs ↦ ha.trans_le hs.1
  rw [inter_union_distrib_left]
  exact (((continuousOn_component hu 0).mono hsub).preimage_isClosed_of_isClosed isClosed_Icc
    isClosed_Iic).union (((continuousOn_component hu 1).mono hsub).preimage_isClosed_of_isClosed
    isClosed_Icc isClosed_Iic)

/-- **Positivity propagates from the origin** (blueprint K5 (i)): for `k ≥ 1`, a homogeneous
type-1 solution whose components tend to `0` at `0⁺` and are positive near `0` has both components
positive on `(0, ∞)`. -/
theorem IsModeSolution.pos_of_tendsto_nhdsGT_zero (hu : IsModeSolution w k 1 (Ioi 0) 0 u u')
    (hk : 1 ≤ k) (h0 : Tendsto u (𝓝[>] 0) (𝓝 0))
    (hpos : ∀ᶠ r in 𝓝[>] 0, 0 < u r 0 ∧ 0 < u r 1) {r : ℝ} (hr : 0 < r) :
    0 < u r 0 ∧ 0 < u r 1 := by
  by_contra hbad
  obtain ⟨δ, hδ, hδpos⟩ := (mem_nhdsGT_iff_exists_Ioo_subset' (zero_lt_one' ℝ)).mp hpos
  have hδ0 : 0 < δ := hδ
  set S := Icc (δ / 2) r ∩ ((fun s ↦ u s 0) ⁻¹' Iic 0 ∪ (fun s ↦ u s 1) ⁻¹' Iic 0) with hS
  have hδr : δ ≤ r := by
    by_contra! h
    exact hbad (hδpos ⟨hr, h⟩)
  have hrS : r ∈ S := ⟨⟨by linarith, le_rfl⟩, by
    simp only [mem_union, mem_preimage, mem_Iic]
    by_contra! h
    exact hbad h⟩
  have hSc : IsClosed S := isClosed_bad hu (by linarith)
  have hSb : BddBelow S := ⟨δ / 2, fun s hs ↦ hs.1.1⟩
  set r₁ := sInf S
  have hr₁S : r₁ ∈ S := hSc.csInf_mem ⟨r, hrS⟩ hSb
  have hr₁ : 0 < r₁ := by linarith [hr₁S.1.1]
  -- both components are positive on `(0, r₁)`
  have hgood : ∀ s, 0 < s → s < r₁ → 0 < u s 0 ∧ 0 < u s 1 := by
    intro s hs hsr
    rcases lt_or_ge s δ with h | h
    · exact hδpos ⟨hs, h⟩
    · by_contra hns
      have hsS : s ∈ S := ⟨⟨by linarith, by linarith [hr₁S.1.2]⟩, by
        simp only [mem_union, mem_preimage, mem_Iic]
        by_contra! h
        exact hns h⟩
      exact absurd (csInf_le hSb hsS) (not_le.mpr hsr)
  -- a component that is `≤ 0` at `r₁`
  obtain ⟨i, hi⟩ : ∃ i : Fin 2, u r₁ i ≤ 0 := by
    have := hr₁S.2
    simp only [mem_union, mem_preimage, mem_Iic] at this
    rcases this with h | h
    · exact ⟨0, h⟩
    · exact ⟨1, h⟩
  set t := r₁ / 2
  have ht : 0 < t := by positivity
  have htr : t < r₁ := half_lt_self hr₁
  have hgt : 0 < u t i := by
    obtain ⟨h0', h1'⟩ := hgood t ht htr
    fin_cases i
    · exact h0'
    · exact h1'
  have hev : ∀ᶠ s in 𝓝[>] 0, u s i < u t i ∧ s < t :=
    ((tendsto_component h0 i).eventually (Iio_mem_nhds hgt)).and
      (eventually_of_mem (Ioo_mem_nhdsGT ht) fun _ hs ↦ hs.2)
  obtain ⟨a, ha, hat⟩ := (hev.and self_mem_nhdsWithin).exists
  obtain ⟨c, hc, hmax⟩ := exists_isLocalMax (g := fun s ↦ u s i)
    ((continuousOn_component hu i).mono fun s hs ↦ (mem_Ioi.mp hat).trans_le hs.1)
    ha.2 htr ha.1 (hi.trans_lt hgt)
  have hc0 : 0 < c := (mem_Ioi.mp hat).trans hc.1
  exact not_isLocalMax hk hu hc0 i hmax (hgood c hc0 hc.2)

/-- **Positivity propagates from infinity** (blueprint K5 (i)): for `k ≥ 1`, a homogeneous type-1
solution whose components tend to `0` at `∞` and are positive near `∞` has both components positive
on `(0, ∞)`. -/
theorem IsModeSolution.pos_of_tendsto_atTop (hu : IsModeSolution w k 1 (Ioi 0) 0 u u')
    (hk : 1 ≤ k) (hinf : Tendsto u atTop (𝓝 0))
    (hpos : ∀ᶠ r in atTop, 0 < u r 0 ∧ 0 < u r 1) {r : ℝ} (hr : 0 < r) :
    0 < u r 0 ∧ 0 < u r 1 := by
  by_contra hbad
  obtain ⟨R, hR⟩ := eventually_atTop.mp hpos
  set S := Icc r R ∩ ((fun s ↦ u s 0) ⁻¹' Iic 0 ∪ (fun s ↦ u s 1) ⁻¹' Iic 0) with hS
  have hrR : r ≤ R := by
    by_contra! h
    exact hbad (hR r h.le)
  have hrS : r ∈ S := ⟨⟨le_rfl, hrR⟩, by
    simp only [mem_union, mem_preimage, mem_Iic]
    by_contra! h
    exact hbad h⟩
  have hSc : IsClosed S := isClosed_bad hu hr
  have hSb : BddAbove S := ⟨R, fun s hs ↦ hs.1.2⟩
  set r₁ := sSup S
  have hr₁S : r₁ ∈ S := hSc.csSup_mem ⟨r, hrS⟩ hSb
  have hr₁ : 0 < r₁ := hr.trans_le hr₁S.1.1
  -- both components are positive on `(r₁, ∞)`
  have hgood : ∀ s, r₁ < s → 0 < u s 0 ∧ 0 < u s 1 := by
    intro s hsr
    rcases le_or_gt R s with h | h
    · exact hR s h
    · by_contra hns
      have hsS : s ∈ S := ⟨⟨by linarith [hr₁S.1.1], h.le⟩, by
        simp only [mem_union, mem_preimage, mem_Iic]
        by_contra! h
        exact hns h⟩
      exact absurd (le_csSup hSb hsS) (not_le.mpr hsr)
  obtain ⟨i, hi⟩ : ∃ i : Fin 2, u r₁ i ≤ 0 := by
    have := hr₁S.2
    simp only [mem_union, mem_preimage, mem_Iic] at this
    rcases this with h | h
    · exact ⟨0, h⟩
    · exact ⟨1, h⟩
  set t := r₁ + 1
  have htr : r₁ < t := by linarith
  have hgt : 0 < u t i := by
    obtain ⟨h0', h1'⟩ := hgood t htr
    fin_cases i
    · exact h0'
    · exact h1'
  have hev : ∀ᶠ s in atTop, u s i < u t i ∧ t < s :=
    ((tendsto_component hinf i).eventually (Iio_mem_nhds hgt)).and (eventually_gt_atTop t)
  obtain ⟨b, hb, htb⟩ := hev.exists
  obtain ⟨c, hc, hmax⟩ := exists_isLocalMax (g := fun s ↦ u s i)
    ((continuousOn_component hu i).mono fun s hs ↦ hr₁.trans_le hs.1)
    htr htb (hi.trans_lt hgt) hb
  exact not_isLocalMax hk hu (hr₁.trans hc.1) i hmax (hgood c hc.1)

/-- **No positive solution decays at both ends** (blueprint K5 (ii)): for `k ≥ 1`, no homogeneous
type-1 solution tends to `0` at both `0⁺` and `∞` while both components are positive near `0` or
near `∞`. -/
theorem IsModeSolution.false_of_tendsto_zero_of_pos (hu : IsModeSolution w k 1 (Ioi 0) 0 u u')
    (hk : 1 ≤ k) (h0 : Tendsto u (𝓝[>] 0) (𝓝 0)) (hinf : Tendsto u atTop (𝓝 0))
    (hpos : (∀ᶠ r in 𝓝[>] 0, 0 < u r 0 ∧ 0 < u r 1) ∨ ∀ᶠ r in atTop, 0 < u r 0 ∧ 0 < u r 1) :
    False := by
  have hgood : ∀ s, 0 < s → 0 < u s 0 ∧ 0 < u s 1 := by
    rcases hpos with h | h
    · exact fun s hs ↦ IsModeSolution.pos_of_tendsto_nhdsGT_zero hu hk h0 h hs
    · exact fun s hs ↦ IsModeSolution.pos_of_tendsto_atTop hu hk hinf h hs
  have hgt : 0 < u 1 0 := (hgood 1 one_pos).1
  have hev0 : ∀ᶠ s in 𝓝[>] 0, u s 0 < u 1 0 ∧ s < 1 :=
    ((tendsto_component h0 0).eventually (Iio_mem_nhds hgt)).and
      (eventually_of_mem (Ioo_mem_nhdsGT one_pos) fun _ hs ↦ hs.2)
  obtain ⟨a, ha, hat⟩ := (hev0.and self_mem_nhdsWithin).exists
  have hev1 : ∀ᶠ s in atTop, u s 0 < u 1 0 ∧ 1 < s :=
    ((tendsto_component hinf 0).eventually (Iio_mem_nhds hgt)).and (eventually_gt_atTop 1)
  obtain ⟨b, hb, h1b⟩ := hev1.exists
  obtain ⟨c, hc, hmax⟩ := exists_isLocalMax (g := fun s ↦ u s 0)
    ((continuousOn_component hu 0).mono fun s hs ↦ (mem_Ioi.mp hat).trans_le hs.1)
    ha.2 h1b ha.1 hb
  have hc0 : 0 < c := (mem_Ioi.mp hat).trans hc.1
  exact not_isLocalMax hk hu hc0 0 hmax (hgood c hc0)

end GLSolvability
