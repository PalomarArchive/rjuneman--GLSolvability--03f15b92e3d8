/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GLSolvability.Proof.ModeSystem.GreenLayers
public import GLSolvability.Preliminaries.Analysis.ODE.Volterra
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Green operators for Euler equations near the origin

Node T2 of `BLUEPRINT.md` (Lemma 3.5 of the paper).
This module also serves node H1 for every mode number.

Green operators for the Euler operators
`∂² + (3/r)∂ − c/r²` on `(0, δ)`, written as two nested integrals ("layers", from `0` or to `δ`),
and one column of the perturbed Euler system
`p'' + (3/r)p' − c₁p/r² = a₁₁p + a₁₂q`, `q'' + (3/r)q' − c₂q/r² = a₂₁p + a₂₂q` near `0`.
Modelled on `Proof/ModeOne/InfinityGreen.lean` and `InfinityColumn.lean` (T3); the layer sign
and the fixed point `exists_fixed_pair` are those of `Proof/ModeSystem/GreenLayers.lean`. Nothing
here depends on `w` or on `k`.

## Main results

* `OriginGreen`
* `originGreen_of`
* `IsPerturbedEuler`
* `exists_perturbedEuler_column`
-/

@[expose] public section

open Set Filter Topology Real MeasureTheory

namespace GLSolvability.OriginEuler

open GreenLayers (layerSign abs_layerSign layerSign_mul_self IsWeightedGreen exists_fixed_pair)

/-! ### Layers on `(0, δ)` -/

/-- The domain of a layer at `t` on `(0, δ)`: `(t, δ)` (tail, `b = true`) or `(0, t]` (head). -/
def originLayerSet (b : Bool) (δ t : ℝ) : Set ℝ := bif b then Ioo t δ else Ioc 0 t

/-- A layer on `(0, δ)`: `∫_t^δ f` (tail, `b = true`) or `∫_0^t f` (head). -/
noncomputable def originLayer (b : Bool) (δ : ℝ) (f : ℝ → ℝ) (t : ℝ) : ℝ :=
  ∫ s in originLayerSet b δ t, f s

private theorem originLayerSet_subset {b : Bool} {δ t : ℝ} (ht : t ∈ Ioo 0 δ) :
    originLayerSet b δ t ⊆ Ioo 0 δ := by
  intro s hs
  cases b
  · simp only [originLayerSet, Bool.cond_false, mem_Ioc] at hs
    exact ⟨hs.1, hs.2.trans_lt ht.2⟩
  · simp only [originLayerSet, Bool.cond_true, mem_Ioo] at hs
    exact ⟨ht.1.trans hs.1, hs.2⟩

private theorem measurableSet_originLayerSet (b : Bool) (δ t : ℝ) :
    MeasurableSet (originLayerSet b δ t) := by
  cases b
  · exact measurableSet_Ioc
  · exact measurableSet_Ioo

/-- The head integral `ρ ↦ ∫_0^ρ f` has derivative `f(r)` at a point of continuity. -/
private theorem hasDerivAt_integral_Ioc_zero {f : ℝ → ℝ} {δ r : ℝ} (hr : r ∈ Ioo 0 δ)
    (hf : IntegrableOn f (Ioc 0 r)) (hc : ContinuousOn f (Ioo 0 δ)) :
    HasDerivAt (fun ρ ↦ ∫ s in Ioc 0 ρ, f s) (f r) r := by
  have hii : IntervalIntegrable f volume 0 r :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hr.1.le).2 hf
  have hd := intervalIntegral.integral_hasDerivAt_right hii
    (hc.stronglyMeasurableAtFilter isOpen_Ioo r hr) (hc.continuousAt (Ioo_mem_nhds hr.1 hr.2))
  refine hd.congr_of_eventuallyEq ?_
  filter_upwards [Ioi_mem_nhds hr.1] with ρ hρ
  rw [intervalIntegral.integral_of_le (le_of_lt (mem_Ioi.mp hρ))]

/-- The tail integral `ρ ↦ ∫_ρ^δ f` has derivative `−f(r)` at a point of continuity. -/
private theorem hasDerivAt_integral_Ioo_tail {f : ℝ → ℝ} {δ r : ℝ} (hr : r ∈ Ioo 0 δ)
    (hf : IntegrableOn f (Ioo (r / 2) δ)) (hc : ContinuousOn f (Ioo 0 δ)) :
    HasDerivAt (fun ρ ↦ ∫ s in Ioo ρ δ, f s) (-f r) r := by
  have ha : r / 2 < r := by linarith [hr.1]
  have hii : IntervalIntegrable f volume (r / 2) r :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le ha.le).2
      (hf.mono_set (Ioc_subset_Ioo_right hr.2))
  have hd := (intervalIntegral.integral_hasDerivAt_right hii
    (hc.stronglyMeasurableAtFilter isOpen_Ioo r hr)
    (hc.continuousAt (Ioo_mem_nhds hr.1 hr.2))).const_sub (∫ s in Ioo (r / 2) δ, f s)
  refine hd.congr_of_eventuallyEq ?_
  filter_upwards [Ioo_mem_nhds ha hr.2] with ρ hρ
  rw [intervalIntegral.integral_of_le hρ.1.le, ← Ioc_union_Ioo_eq_Ioo hρ.1.le hρ.2,
    setIntegral_union (Ioc_disjoint_Ioi_same.mono_right Ioo_subset_Ioi_self) measurableSet_Ioo
      (hf.mono_set (Ioc_subset_Ioo_right hρ.2)) (hf.mono_set (Ioo_subset_Ioo_left hρ.1.le))]
  ring

/-- **A layer** of weight `p` on `(0, δ)`: if `|f| ≤ M p` and `∫ p ≤ σ(t)` over each layer domain,
then `f` is integrable there, the layer has derivative `± f`, and it is bounded by `M σ`. -/
private theorem originLayer_spec {b : Bool} {δ M : ℝ} (hM : 0 ≤ M) {f p σ : ℝ → ℝ}
    (hf : ContinuousOn f (Ioo 0 δ)) (hfp : ∀ s ∈ Ioo 0 δ, |f s| ≤ M * p s)
    (hp : ∀ t ∈ Ioo 0 δ, IntegrableOn p (originLayerSet b δ t) ∧
      ∫ s in originLayerSet b δ t, p s ≤ σ t) :
    ∀ t ∈ Ioo 0 δ, IntegrableOn f (originLayerSet b δ t) ∧
      HasDerivAt (originLayer b δ f) (layerSign b * f t) t ∧
      |originLayer b δ f t| ≤ M * σ t := by
  have hint : ∀ t ∈ Ioo 0 δ, IntegrableOn f (originLayerSet b δ t) := by
    intro t ht
    refine Integrable.mono' ((hp t ht).1.const_mul M)
      ((hf.mono (originLayerSet_subset ht)).aestronglyMeasurable
        (measurableSet_originLayerSet b δ t)) ?_
    filter_upwards [ae_restrict_mem (measurableSet_originLayerSet b δ t)] with s hs
    rw [Real.norm_eq_abs]
    exact hfp s (originLayerSet_subset ht hs)
  refine fun t ht ↦ ⟨hint t ht, ?_, ?_⟩
  · cases b
    · have e : originLayer false δ f = fun ρ ↦ ∫ s in Ioc 0 ρ, f s := rfl
      rw [e, layerSign, Bool.cond_false, one_mul]
      exact hasDerivAt_integral_Ioc_zero ht (hint t ht) hf
    · have ht2 : t / 2 ∈ Ioo 0 δ := ⟨by linarith [ht.1], by linarith [ht.1, ht.2]⟩
      have e : originLayer true δ f = fun ρ ↦ ∫ s in Ioo ρ δ, f s := rfl
      rw [e, layerSign, Bool.cond_true, neg_one_mul]
      exact hasDerivAt_integral_Ioo_tail ht (hint _ ht2) hf
  · calc |originLayer b δ f t| ≤ ∫ s in originLayerSet b δ t, M * p s := by
          rw [← Real.norm_eq_abs]
          refine norm_integral_le_of_norm_le ((hp t ht).1.const_mul M) ?_
          filter_upwards [ae_restrict_mem (measurableSet_originLayerSet b δ t)] with s hs
          rw [Real.norm_eq_abs]
          exact hfp s (originLayerSet_subset ht hs)
      _ = M * ∫ s in originLayerSet b δ t, p s := integral_const_mul _ _
      _ ≤ M * σ t := mul_le_mul_of_nonneg_left (hp t ht).2 hM

/-- Layers are additive on integrable functions. -/
private theorem originLayer_sub {b : Bool} {δ t : ℝ} {f g : ℝ → ℝ}
    (hf : IntegrableOn f (originLayerSet b δ t)) (hg : IntegrableOn g (originLayerSet b δ t)) :
    originLayer b δ (fun s ↦ f s - g s) t = originLayer b δ f t - originLayer b δ g t :=
  integral_sub hf hg

/-! ### Two nested layers -/

/-- Two nested layers: `A(r) · layer₂(B · layer₁(C · h))(r)`. -/
noncomputable def originGreen (b₁ b₂ : Bool) (δ : ℝ) (A B C h : ℝ → ℝ) (r : ℝ) : ℝ :=
  A r * originLayer b₂ δ (fun t ↦ B t * originLayer b₁ δ (fun s ↦ C s * h s) t) r

/-- The derivative of `originGreen`. -/
noncomputable def originGreenDeriv (b₁ b₂ : Bool) (δ : ℝ) (A A' B C h : ℝ → ℝ)
    (r : ℝ) : ℝ :=
  A' r * originLayer b₂ δ (fun t ↦ B t * originLayer b₁ δ (fun s ↦ C s * h s) t) r +
    layerSign b₂ * (A r * B r) * originLayer b₁ δ (fun s ↦ C s * h s) r

private theorem originGreen_layers {b₁ b₂ : Bool} {δ M : ℝ} (hM : 0 ≤ M)
    {B B' C h ν p₁ σ₁ p₂ σ₂ : ℝ → ℝ}
    (hB : ∀ r ∈ Ioo 0 δ, HasDerivAt B (B' r) r) (hC : ContinuousOn C (Ioo 0 δ))
    (hh : ContinuousOn h (Ioo 0 δ)) (hhν : ∀ s ∈ Ioo 0 δ, |h s| ≤ M * ν s)
    (h₁ : ∀ s ∈ Ioo 0 δ, |C s| * ν s ≤ p₁ s)
    (hp₁ : ∀ t ∈ Ioo 0 δ, IntegrableOn p₁ (originLayerSet b₁ δ t) ∧
      ∫ s in originLayerSet b₁ δ t, p₁ s ≤ σ₁ t)
    (h₂ : ∀ s ∈ Ioo 0 δ, |B s| * σ₁ s ≤ p₂ s)
    (hp₂ : ∀ t ∈ Ioo 0 δ, IntegrableOn p₂ (originLayerSet b₂ δ t) ∧
      ∫ s in originLayerSet b₂ δ t, p₂ s ≤ σ₂ t) :
    ∀ t ∈ Ioo 0 δ,
      (IntegrableOn (fun s ↦ C s * h s) (originLayerSet b₁ δ t) ∧
        HasDerivAt (originLayer b₁ δ (fun s ↦ C s * h s)) (layerSign b₁ * (C t * h t)) t ∧
        |originLayer b₁ δ (fun s ↦ C s * h s) t| ≤ M * σ₁ t) ∧
      (IntegrableOn (fun s ↦ B s * originLayer b₁ δ (fun s ↦ C s * h s) s)
          (originLayerSet b₂ δ t) ∧
        HasDerivAt (originLayer b₂ δ (fun s ↦ B s * originLayer b₁ δ (fun s ↦ C s * h s) s))
          (layerSign b₂ * (B t * originLayer b₁ δ (fun s ↦ C s * h s) t)) t ∧
        |originLayer b₂ δ (fun s ↦ B s * originLayer b₁ δ (fun s ↦ C s * h s) s) t| ≤
          M * σ₂ t) := by
  have L₁ := originLayer_spec (b := b₁) (δ := δ) hM (f := fun s ↦ C s * h s) (hC.mul hh)
    (fun s hs ↦ by
      rw [abs_mul]
      calc |C s| * |h s| ≤ |C s| * (M * ν s) := mul_le_mul_of_nonneg_left (hhν s hs)
            (abs_nonneg _)
        _ = M * (|C s| * ν s) := by ring
        _ ≤ M * p₁ s := mul_le_mul_of_nonneg_left (h₁ s hs) hM) hp₁
  have hPc : ContinuousOn (originLayer b₁ δ (fun s ↦ C s * h s)) (Ioo 0 δ) := fun t ht ↦
    (L₁ t ht).2.1.continuousAt.continuousWithinAt
  have hBc : ContinuousOn B (Ioo 0 δ) := fun t ht ↦ (hB t ht).continuousAt.continuousWithinAt
  have L₂ := originLayer_spec (b := b₂) (δ := δ) hM
    (f := fun s ↦ B s * originLayer b₁ δ (fun s ↦ C s * h s) s) (hBc.mul hPc)
    (fun s hs ↦ by
      rw [abs_mul]
      calc |B s| * |originLayer b₁ δ (fun s ↦ C s * h s) s| ≤ |B s| * (M * σ₁ s) :=
            mul_le_mul_of_nonneg_left (L₁ s hs).2.2 (abs_nonneg _)
        _ = M * (|B s| * σ₁ s) := by ring
        _ ≤ M * p₂ s := mul_le_mul_of_nonneg_left (h₂ s hs) hM) hp₂
  exact fun t ht ↦ ⟨L₁ t ht, L₂ t ht⟩

private theorem originGreen_spec {b₁ b₂ : Bool} {δ M : ℝ} (hM : 0 ≤ M)
    {A A' A'' B B' C h ν p₁ σ₁ p₂ σ₂ : ℝ → ℝ}
    (hA : ∀ r ∈ Ioo 0 δ, HasDerivAt A (A' r) r ∧ HasDerivAt A' (A'' r) r)
    (hB : ∀ r ∈ Ioo 0 δ, HasDerivAt B (B' r) r) (hC : ContinuousOn C (Ioo 0 δ))
    (hh : ContinuousOn h (Ioo 0 δ)) (hhν : ∀ s ∈ Ioo 0 δ, |h s| ≤ M * ν s)
    (h₁ : ∀ s ∈ Ioo 0 δ, |C s| * ν s ≤ p₁ s)
    (hp₁ : ∀ t ∈ Ioo 0 δ, IntegrableOn p₁ (originLayerSet b₁ δ t) ∧
      ∫ s in originLayerSet b₁ δ t, p₁ s ≤ σ₁ t)
    (h₂ : ∀ s ∈ Ioo 0 δ, |B s| * σ₁ s ≤ p₂ s)
    (hp₂ : ∀ t ∈ Ioo 0 δ, IntegrableOn p₂ (originLayerSet b₂ δ t) ∧
      ∫ s in originLayerSet b₂ δ t, p₂ s ≤ σ₂ t) :
    ∀ r ∈ Ioo 0 δ,
      HasDerivAt (originGreen b₁ b₂ δ A B C h) (originGreenDeriv b₁ b₂ δ A A' B C h r) r ∧
      HasDerivAt (originGreenDeriv b₁ b₂ δ A A' B C h)
        (A'' r * originLayer b₂ δ (fun t ↦ B t * originLayer b₁ δ (fun s ↦ C s * h s) t) r +
          layerSign b₂ * (2 * A' r * B r + A r * B' r) *
            originLayer b₁ δ (fun s ↦ C s * h s) r +
          layerSign b₂ * layerSign b₁ * (A r * B r * C r) * h r) r ∧
      |originLayer b₂ δ (fun t ↦ B t * originLayer b₁ δ (fun s ↦ C s * h s) t) r| ≤ M * σ₂ r ∧
      |originLayer b₁ δ (fun s ↦ C s * h s) r| ≤ M * σ₁ r := by
  have L := originGreen_layers hM hB hC hh hhν h₁ hp₁ h₂ hp₂
  intro r hr
  obtain ⟨⟨-, hP, hPb⟩, ⟨-, hY, hYb⟩⟩ := L r hr
  obtain ⟨hA1, hA2⟩ := hA r hr
  refine ⟨?_, ?_, hYb, hPb⟩
  · exact (hA1.mul hY).congr_deriv (by simp only [originGreenDeriv]; ring)
  · have := (hA2.mul hY).add (((hA1.mul (hB r hr)).const_mul (layerSign b₂)).mul hP)
    refine (this.congr_of_eventuallyEq (Eventually.of_forall fun x ↦ ?_)).congr_deriv ?_
    · simp only [originGreenDeriv, Pi.add_apply, Pi.mul_apply]
    · simp only [Pi.mul_apply]; ring

private theorem originGreen_sub {b₁ b₂ : Bool} {δ M M' : ℝ} (hM : 0 ≤ M) (hM' : 0 ≤ M')
    {A B B' C h g ν p₁ σ₁ p₂ σ₂ : ℝ → ℝ}
    (hB : ∀ r ∈ Ioo 0 δ, HasDerivAt B (B' r) r) (hC : ContinuousOn C (Ioo 0 δ))
    (hh : ContinuousOn h (Ioo 0 δ)) (hhν : ∀ s ∈ Ioo 0 δ, |h s| ≤ M * ν s)
    (hg : ContinuousOn g (Ioo 0 δ)) (hgν : ∀ s ∈ Ioo 0 δ, |g s| ≤ M' * ν s)
    (h₁ : ∀ s ∈ Ioo 0 δ, |C s| * ν s ≤ p₁ s)
    (hp₁ : ∀ t ∈ Ioo 0 δ, IntegrableOn p₁ (originLayerSet b₁ δ t) ∧
      ∫ s in originLayerSet b₁ δ t, p₁ s ≤ σ₁ t)
    (h₂ : ∀ s ∈ Ioo 0 δ, |B s| * σ₁ s ≤ p₂ s)
    (hp₂ : ∀ t ∈ Ioo 0 δ, IntegrableOn p₂ (originLayerSet b₂ δ t) ∧
      ∫ s in originLayerSet b₂ δ t, p₂ s ≤ σ₂ t) :
    ∀ r ∈ Ioo 0 δ, originGreen b₁ b₂ δ A B C (fun s ↦ h s - g s) r =
      originGreen b₁ b₂ δ A B C h r - originGreen b₁ b₂ δ A B C g r := by
  have Lh := originGreen_layers hM hB hC hh hhν h₁ hp₁ h₂ hp₂
  have Lg := originGreen_layers hM' hB hC hg hgν h₁ hp₁ h₂ hp₂
  intro r hr
  have hin : ∀ t ∈ Ioo 0 δ, originLayer b₁ δ (fun s ↦ C s * (h s - g s)) t =
      originLayer b₁ δ (fun s ↦ C s * h s) t - originLayer b₁ δ (fun s ↦ C s * g s) t := by
    intro t ht
    rw [← originLayer_sub (Lh t ht).1.1 (Lg t ht).1.1]
    simp only [mul_sub]
  have hout : originLayer b₂ δ (fun t ↦ B t * originLayer b₁ δ (fun s ↦ C s * (h s - g s)) t) r =
      originLayer b₂ δ (fun t ↦ B t * originLayer b₁ δ (fun s ↦ C s * h s) t -
        B t * originLayer b₁ δ (fun s ↦ C s * g s) t) r := by
    refine setIntegral_congr_fun (measurableSet_originLayerSet b₂ δ r) fun t ht ↦ ?_
    rw [hin t (originLayerSet_subset hr ht), mul_sub]
  simp only [originGreen]
  rw [hout, originLayer_sub (Lh r hr).2.1 (Lg r hr).2.1]
  ring

/-! ### Inverses of the Euler operators near `0` -/

/-- `T` inverts `∂² + (3/r)∂ − c/r²` on `(0, δ)` with weights: for `h` continuous on `(0, δ)` with
`|h| ≤ M ν`, `T h` has derivative `T' h`, `(T h)'' + (3/r)(T h)' − c (T h)/r² = h`,
`|T h| ≤ M ω`, `|(T h)'| ≤ M ω'`, and `T` is additive on such `h`. -/
def OriginGreen (δ c : ℝ) (T T' : (ℝ → ℝ) → ℝ → ℝ) (ν ω ω' : ℝ → ℝ) : Prop :=
  ∀ h M, 0 ≤ M → ContinuousOn h (Ioo 0 δ) → (∀ s ∈ Ioo 0 δ, |h s| ≤ M * ν s) →
    (∀ r ∈ Ioo 0 δ, HasDerivAt (T h) (T' h r) r ∧
      HasDerivAt (T' h) (h r - 3 / r * T' h r + c / r ^ 2 * T h r) r ∧
      |T h r| ≤ M * ω r ∧ |T' h r| ≤ M * ω' r) ∧
    ∀ g M', 0 ≤ M' → ContinuousOn g (Ioo 0 δ) → (∀ s ∈ Ioo 0 δ, |g s| ≤ M' * ν s) →
      ∀ r ∈ Ioo 0 δ, T (fun s ↦ h s - g s) r = T h r - T g r

/-- Enlarging the output weights preserves the bounds. -/
theorem OriginGreen.mono {δ c : ℝ} {T T' : (ℝ → ℝ) → ℝ → ℝ} {ν ω ω' ω₂ ω₂' : ℝ → ℝ}
    (hT : OriginGreen δ c T T' ν ω ω') (hω : ∀ r ∈ Ioo 0 δ, ω r ≤ ω₂ r)
    (hω' : ∀ r ∈ Ioo 0 δ, ω' r ≤ ω₂' r) : OriginGreen δ c T T' ν ω₂ ω₂' := by
  intro h M hM hh hhν
  obtain ⟨h1, h2⟩ := hT h M hM hh hhν
  refine ⟨fun r hr ↦ ?_, h2⟩
  obtain ⟨a, b, c, d⟩ := h1 r hr
  exact ⟨a, b, c.trans (mul_le_mul_of_nonneg_left (hω r hr) hM),
    d.trans (mul_le_mul_of_nonneg_left (hω' r hr) hM)⟩

/-- Shrinking the input weight preserves the bounds. -/
private theorem OriginGreen.anti {δ c : ℝ} {T T' : (ℝ → ℝ) → ℝ → ℝ} {ν ν₂ ω ω' : ℝ → ℝ}
    (hT : OriginGreen δ c T T' ν ω ω') (hν : ∀ s ∈ Ioo 0 δ, ν₂ s ≤ ν s) :
    OriginGreen δ c T T' ν₂ ω ω' := by
  intro h M hM hh hhν
  refine ⟨(hT h M hM hh fun s hs ↦ (hhν s hs).trans
    (mul_le_mul_of_nonneg_left (hν s hs) hM)).1, fun g M' hM' hg hgν ↦ ?_⟩
  exact (hT h M hM hh fun s hs ↦ (hhν s hs).trans (mul_le_mul_of_nonneg_left (hν s hs) hM)).2
    g M' hM' hg fun s hs ↦ (hgν s hs).trans (mul_le_mul_of_nonneg_left (hν s hs) hM')

/-- Reduction of order: for a solution `A ≠ 0` of `A'' + (3/r)A' − cA/r² = 0`, the operator
`σ A(r) · layer₂((A² t³)⁻¹ · layer₁(A s³ · h))(r)`, `σ = ± 1` the product of the layer signs. -/
noncomputable def eulerOp₀ (b₁ b₂ : Bool) (δ : ℝ) (A : ℝ → ℝ) : (ℝ → ℝ) → ℝ → ℝ :=
  originGreen b₁ b₂ δ (fun r ↦ layerSign b₁ * layerSign b₂ * A r) (fun t ↦ (A t ^ 2 * t ^ 3)⁻¹)
    (fun s ↦ A s * s ^ 3)

/-- The derivative of `eulerOp₀`. -/
noncomputable def eulerOp₀' (b₁ b₂ : Bool) (δ : ℝ) (A A' : ℝ → ℝ) : (ℝ → ℝ) → ℝ → ℝ :=
  originGreenDeriv b₁ b₂ δ (fun r ↦ layerSign b₁ * layerSign b₂ * A r)
    (fun r ↦ layerSign b₁ * layerSign b₂ * A' r) (fun t ↦ (A t ^ 2 * t ^ 3)⁻¹)
    (fun s ↦ A s * s ^ 3)

/-- **The Euler inverse near `0`** (reduction of order), with weight hypotheses on its two
layers. -/
theorem originGreen_of {b₁ b₂ : Bool} {δ c : ℝ} {A A' : ℝ → ℝ}
    (hA : ∀ r ∈ Ioo 0 δ, A r ≠ 0 ∧ HasDerivAt A (A' r) r ∧
      HasDerivAt A' (-(3 / r) * A' r + c / r ^ 2 * A r) r)
    {ν p₁ σ₁ p₂ σ₂ : ℝ → ℝ}
    (h₁ : ∀ s ∈ Ioo 0 δ, |A s * s ^ 3| * ν s ≤ p₁ s)
    (hp₁ : ∀ t ∈ Ioo 0 δ, IntegrableOn p₁ (originLayerSet b₁ δ t) ∧
      ∫ s in originLayerSet b₁ δ t, p₁ s ≤ σ₁ t)
    (h₂ : ∀ s ∈ Ioo 0 δ, (A s ^ 2 * s ^ 3)⁻¹ * σ₁ s ≤ p₂ s)
    (hp₂ : ∀ t ∈ Ioo 0 δ, IntegrableOn p₂ (originLayerSet b₂ δ t) ∧
      ∫ s in originLayerSet b₂ δ t, p₂ s ≤ σ₂ t) :
    OriginGreen δ c (eulerOp₀ b₁ b₂ δ A) (eulerOp₀' b₁ b₂ δ A A') ν (fun r ↦ |A r| * σ₂ r)
      (fun r ↦ |A' r| * σ₂ r + |A r * r ^ 3|⁻¹ * σ₁ r) := by
  set σ := layerSign b₁ * layerSign b₂ with hσ
  have hσ2 : σ * σ = 1 := by
    rw [hσ]; cases b₁ <;> cases b₂ <;> simp [layerSign]
  have hσa : |σ| = 1 := by rw [hσ, abs_mul, abs_layerSign, abs_layerSign, one_mul]
  have hB : ∀ r ∈ Ioo 0 δ, HasDerivAt (fun t ↦ (A t ^ 2 * t ^ 3)⁻¹)
      (-(2 * A r * A' r * r ^ 3 + A r ^ 2 * (3 * r ^ 2)) / (A r ^ 2 * r ^ 3) ^ 2) r := by
    intro r hr
    obtain ⟨hA0, hA1, -⟩ := hA r hr
    have hne : A r ^ 2 * r ^ 3 ≠ 0 := mul_ne_zero (pow_ne_zero 2 hA0) (pow_ne_zero 3 hr.1.ne')
    refine (((hA1.pow 2).mul (hasDerivAt_pow 3 r)).inv hne).congr_deriv ?_
    have hr0 : r ≠ 0 := hr.1.ne'
    simp only [Pi.mul_apply, Pi.pow_apply, Nat.cast_ofNat]
    field_simp
    ring
  have hAg : ∀ r ∈ Ioo 0 δ, HasDerivAt (fun r ↦ σ * A r) (σ * A' r) r ∧
      HasDerivAt (fun r ↦ σ * A' r) (σ * (-(3 / r) * A' r + c / r ^ 2 * A r)) r :=
    fun r hr ↦ ⟨((hA r hr).2.1.const_mul σ), ((hA r hr).2.2.const_mul σ)⟩
  have hCc : ContinuousOn (fun s ↦ A s * s ^ 3) (Ioo 0 δ) := fun s hs ↦
    ((hA s hs).2.1.continuousAt.mul (continuous_pow 3).continuousAt).continuousWithinAt
  have h₂' : ∀ s ∈ Ioo 0 δ, |(A s ^ 2 * s ^ 3)⁻¹| * σ₁ s ≤ p₂ s := by
    intro s hs
    rw [abs_of_nonneg (inv_nonneg.mpr (mul_nonneg (sq_nonneg _) (pow_nonneg hs.1.le 3)))]
    exact h₂ s hs
  intro h M hM hh hhν
  refine ⟨fun r hr ↦ ?_, fun g M' hM' hg hgν r hr ↦
    originGreen_sub hM hM' hB hCc hh hhν hg hgν h₁ hp₁ h₂' hp₂ r hr⟩
  obtain ⟨d1, d2, bY, bP⟩ := originGreen_spec hM hAg hB hCc hh hhν h₁ hp₁ h₂' hp₂ r hr
  obtain ⟨hA0, -, -⟩ := hA r hr
  have hr0 := hr.1
  refine ⟨d1, d2.congr_deriv ?_, ?_, ?_⟩
  · simp only [eulerOp₀, eulerOp₀', originGreen, originGreenDeriv]
    have e1 : layerSign b₂ * layerSign b₁ * σ = 1 := by rw [hσ]; linear_combination hσ2
    have e3 : layerSign b₂ * layerSign b₁ * (σ * A r * (A r ^ 2 * r ^ 3)⁻¹ * (A r * r ^ 3)) =
        1 := by
      have : σ * A r * (A r ^ 2 * r ^ 3)⁻¹ * (A r * r ^ 3) = σ := by
        field_simp
      rw [this, e1]
    rw [e3, one_mul]
    have hr0' : r ≠ 0 := hr0.ne'
    field_simp
    ring
  · simp only [eulerOp₀, originGreen]
    rw [abs_mul, abs_mul, hσa, one_mul]
    calc |A r| * |_| ≤ |A r| * (M * σ₂ r) := mul_le_mul_of_nonneg_left bY (abs_nonneg _)
      _ = M * (|A r| * σ₂ r) := by ring
  · simp only [eulerOp₀', originGreenDeriv]
    have hrr : σ * A r * (A r ^ 2 * r ^ 3)⁻¹ = σ * (A r * r ^ 3)⁻¹ := by
      field_simp
    rw [hrr]
    calc |σ * A' r * _ + layerSign b₂ * (σ * (A r * r ^ 3)⁻¹) * _|
        ≤ |σ * A' r * originLayer b₂ δ (fun t ↦ (A t ^ 2 * t ^ 3)⁻¹ *
            originLayer b₁ δ (fun s ↦ A s * s ^ 3 * h s) t) r| +
          |layerSign b₂ * (σ * (A r * r ^ 3)⁻¹) *
            originLayer b₁ δ (fun s ↦ A s * s ^ 3 * h s) r| := abs_add_le _ _
      _ ≤ |A' r| * (M * σ₂ r) + |A r * r ^ 3|⁻¹ * (M * σ₁ r) := by
          gcongr
          · rw [abs_mul, abs_mul, hσa, one_mul]
            exact mul_le_mul_of_nonneg_left bY (abs_nonneg _)
          · rw [abs_mul, abs_mul, abs_mul, abs_layerSign, hσa, one_mul, one_mul, abs_inv]
            exact mul_le_mul_of_nonneg_left bP (inv_nonneg.mpr (abs_nonneg _))
      _ = M * (|A' r| * σ₂ r + |A r * r ^ 3|⁻¹ * σ₁ r) := by ring

/-! ### One column of the perturbed Euler system -/

/-- `(p, q)`, with derivatives `(p', q')`, solves the perturbed Euler system on `(0, δ)`:
`p'' + (3/r)p' − c₁p/r² = a₁₁p + a₁₂q` and `q'' + (3/r)q' − c₂q/r² = a₂₁p + a₂₂q`. -/
def IsPerturbedEuler (δ c₁ c₂ : ℝ) (a₁₁ a₁₂ a₂₁ a₂₂ p p' q q' : ℝ → ℝ) : Prop :=
  ∀ r ∈ Ioo 0 δ, HasDerivAt p (p' r) r ∧
    HasDerivAt p' (a₁₁ r * p r + a₁₂ r * q r - 3 / r * p' r + c₁ / r ^ 2 * p r) r ∧
    HasDerivAt q (q' r) r ∧
    HasDerivAt q' (a₂₁ r * p r + a₂₂ r * q r - 3 / r * q' r + c₂ / r ^ 2 * q r) r

/-- **One column of the perturbed Euler system near `0`** (Levinson): given Green operators `T₁`,
`T₂` of the two Euler operators with weights `ν → (ω, ω')`, a leading term `(Y₁, Y₂)` solving the
unperturbed system, a coupling that is `ε ≤ 1/2`-small in the weights, and a residual
`|a Y| ≤ G ν`, there is a solution `(p, q) = (Y₁, Y₂) + O(2G ω)`, with derivatives
`(Y₁', Y₂') + O(2G ω')`. -/
theorem exists_perturbedEuler_column {δ c₁ c₂ : ℝ} {T₁ T₁' T₂ T₂' : (ℝ → ℝ) → ℝ → ℝ}
    {ν₁ ω₁ ω₁' ν₂ ω₂ ω₂' : ℝ → ℝ}
    (hT₁ : OriginGreen δ c₁ T₁ T₁' ν₁ ω₁ ω₁') (hT₂ : OriginGreen δ c₂ T₂ T₂' ν₂ ω₂ ω₂')
    (hω₁ : ∀ r ∈ Ioo 0 δ, 0 < ω₁ r) (hω₂ : ∀ r ∈ Ioo 0 δ, 0 < ω₂ r)
    (hω₁c : ContinuousOn ω₁ (Ioo 0 δ)) (hω₂c : ContinuousOn ω₂ (Ioo 0 δ))
    {a₁₁ a₁₂ a₂₁ a₂₂ : ℝ → ℝ} (ha₁₁ : ContinuousOn a₁₁ (Ioo 0 δ))
    (ha₁₂ : ContinuousOn a₁₂ (Ioo 0 δ)) (ha₂₁ : ContinuousOn a₂₁ (Ioo 0 δ))
    (ha₂₂ : ContinuousOn a₂₂ (Ioo 0 δ)) {Y₁ Y₁' Y₂ Y₂' : ℝ → ℝ}
    (hY₁ : ∀ r ∈ Ioo 0 δ, HasDerivAt Y₁ (Y₁' r) r ∧
      HasDerivAt Y₁' (-(3 / r) * Y₁' r + c₁ / r ^ 2 * Y₁ r) r)
    (hY₂ : ∀ r ∈ Ioo 0 δ, HasDerivAt Y₂ (Y₂' r) r ∧
      HasDerivAt Y₂' (-(3 / r) * Y₂' r + c₂ / r ^ 2 * Y₂ r) r)
    {ε G : ℝ} (hε0 : 0 ≤ ε) (hε : ε ≤ 1 / 2) (hG : 0 ≤ G)
    (hQ₁ : ∀ s ∈ Ioo 0 δ, |a₁₁ s| * ω₁ s + |a₁₂ s| * ω₂ s ≤ ε * ν₁ s)
    (hQ₂ : ∀ s ∈ Ioo 0 δ, |a₂₁ s| * ω₁ s + |a₂₂ s| * ω₂ s ≤ ε * ν₂ s)
    (hF₁ : ∀ s ∈ Ioo 0 δ, |a₁₁ s * Y₁ s + a₁₂ s * Y₂ s| ≤ G * ν₁ s)
    (hF₂ : ∀ s ∈ Ioo 0 δ, |a₂₁ s * Y₁ s + a₂₂ s * Y₂ s| ≤ G * ν₂ s) :
    ∃ p p' q q' : ℝ → ℝ, IsPerturbedEuler δ c₁ c₂ a₁₁ a₁₂ a₂₁ a₂₂ p p' q q' ∧
      ∀ r ∈ Ioo 0 δ, |p r - Y₁ r| ≤ 2 * G * ω₁ r ∧ |p' r - Y₁' r| ≤ 2 * G * ω₁' r ∧
        |q r - Y₂ r| ≤ 2 * G * ω₂ r ∧ |q' r - Y₂' r| ≤ 2 * G * ω₂' r := by
  have hY₁c : ContinuousOn Y₁ (Ioo 0 δ) := fun r hr ↦
    (hY₁ r hr).1.continuousAt.continuousWithinAt
  have hY₂c : ContinuousOn Y₂ (Ioo 0 δ) := fun r hr ↦
    (hY₂ r hr).1.continuousAt.continuousWithinAt
  have hF₁c : ContinuousOn (fun s ↦ a₁₁ s * Y₁ s + a₁₂ s * Y₂ s) (Ioo 0 δ) :=
    (ha₁₁.mul hY₁c).add (ha₁₂.mul hY₂c)
  have hF₂c : ContinuousOn (fun s ↦ a₂₁ s * Y₁ s + a₂₂ s * Y₂ s) (Ioo 0 δ) :=
    (ha₂₁.mul hY₁c).add (ha₂₂.mul hY₂c)
  have hT₁' : IsWeightedGreen (Ioo 0 δ) T₁ ν₁ ω₁ := by
    intro h M hM hh hhν
    obtain ⟨h1, h2⟩ := hT₁ h M hM hh hhν
    exact ⟨fun r hr ↦ (h1 r hr).1.continuousAt.continuousWithinAt,
      fun r hr ↦ (h1 r hr).2.2.1, h2⟩
  have hT₂' : IsWeightedGreen (Ioo 0 δ) T₂ ν₂ ω₂ := by
    intro h M hM hh hhν
    obtain ⟨h1, h2⟩ := hT₂ h M hM hh hhν
    exact ⟨fun r hr ↦ (h1 r hr).1.continuousAt.continuousWithinAt,
      fun r hr ↦ (h1 r hr).2.2.1, h2⟩
  obtain ⟨ρ₁, ρ₂, hρ₁c, hρ₂c, hρb, hρfix⟩ := exists_fixed_pair hω₁ hω₂ hω₁c hω₂c hT₁' hT₂'
    ha₁₁ ha₁₂ ha₂₁ ha₂₂ hF₁c hF₂c hε0 hε hG hQ₁ hQ₂ hF₁ hF₂
  set h₁ : ℝ → ℝ := fun s ↦ a₁₁ s * ρ₁ s + a₁₂ s * ρ₂ s + (a₁₁ s * Y₁ s + a₁₂ s * Y₂ s)
    with hh₁
  set h₂ : ℝ → ℝ := fun s ↦ a₂₁ s * ρ₁ s + a₂₂ s * ρ₂ s + (a₂₁ s * Y₁ s + a₂₂ s * Y₂ s)
    with hh₂
  have hh₁c : ContinuousOn h₁ (Ioo 0 δ) := ((ha₁₁.mul hρ₁c).add (ha₁₂.mul hρ₂c)).add hF₁c
  have hh₂c : ContinuousOn h₂ (Ioo 0 δ) := ((ha₂₁.mul hρ₁c).add (ha₂₂.mul hρ₂c)).add hF₂c
  have key : ∀ (x y z ρa ρb F ω ω₂' ν : ℝ), |ρa| ≤ 2 * G * ω → |ρb| ≤ 2 * G * ω₂' →
      |x| * ω + |y| * ω₂' ≤ ε * ν → |F| ≤ G * ν → z = x * ρa + y * ρb + F →
      |z| ≤ 2 * G * ν := by
    intro x y z ρa ρb F ω ω₂' ν h1 h2 hq hf hz
    have hGν : 0 ≤ G * ν := (abs_nonneg _).trans hf
    rw [hz]
    calc |x * ρa + y * ρb + F| ≤ |x| * |ρa| + |y| * |ρb| + |F| := by
          refine (abs_add_le _ _).trans ?_
          gcongr
          rw [← abs_mul, ← abs_mul]
          exact abs_add_le _ _
      _ ≤ |x| * (2 * G * ω) + |y| * (2 * G * ω₂') + G * ν := by gcongr
      _ = 2 * G * (|x| * ω + |y| * ω₂') + G * ν := by ring
      _ ≤ 2 * G * (ε * ν) + G * ν := by gcongr
      _ ≤ 2 * G * ν := by nlinarith [mul_le_mul_of_nonneg_right hε hGν]
  have hh₁b : ∀ s ∈ Ioo 0 δ, |h₁ s| ≤ (2 * G) * ν₁ s := fun s hs ↦
    key _ _ _ _ _ _ _ _ _ (hρb s hs).1 (hρb s hs).2 (hQ₁ s hs) (hF₁ s hs) rfl
  have hh₂b : ∀ s ∈ Ioo 0 δ, |h₂ s| ≤ (2 * G) * ν₂ s := fun s hs ↦
    key _ _ _ _ _ _ _ _ _ (hρb s hs).1 (hρb s hs).2 (hQ₂ s hs) (hF₂ s hs) rfl
  have hM : (0 : ℝ) ≤ 2 * G := by positivity
  refine ⟨fun r ↦ Y₁ r + T₁ h₁ r, fun r ↦ Y₁' r + T₁' h₁ r, fun r ↦ Y₂ r + T₂ h₂ r,
    fun r ↦ Y₂' r + T₂' h₂ r, fun r hr ↦ ?_, fun r hr ↦ ?_⟩
  · obtain ⟨d1, d2, -, -⟩ := (hT₁ h₁ _ hM hh₁c hh₁b).1 r hr
    obtain ⟨e1, e2, -, -⟩ := (hT₂ h₂ _ hM hh₂c hh₂b).1 r hr
    obtain ⟨y1, y2⟩ := hY₁ r hr
    obtain ⟨z1, z2⟩ := hY₂ r hr
    obtain ⟨f1, f2⟩ := hρfix r hr
    have eh₁ : h₁ r = a₁₁ r * ρ₁ r + a₁₂ r * ρ₂ r + (a₁₁ r * Y₁ r + a₁₂ r * Y₂ r) := rfl
    have eh₂ : h₂ r = a₂₁ r * ρ₁ r + a₂₂ r * ρ₂ r + (a₂₁ r * Y₁ r + a₂₂ r * Y₂ r) := rfl
    refine ⟨y1.add d1, (y2.add d2).congr_deriv ?_, z1.add e1, (z2.add e2).congr_deriv ?_⟩
    · rw [eh₁, ← f1, ← f2]; ring
    · rw [eh₂, ← f1, ← f2]; ring
  · obtain ⟨-, -, b1, b2⟩ := (hT₁ h₁ _ hM hh₁c hh₁b).1 r hr
    obtain ⟨-, -, c1, c2⟩ := (hT₂ h₂ _ hM hh₂c hh₂b).1 r hr
    simp only [add_sub_cancel_left]
    exact ⟨b1, b2, c1, c2⟩

/-! ### Layers computed by antiderivatives -/

/-- A head layer `∫_0^t p` computed by an antiderivative `P` with `P 0 = 0`. -/
theorem head_layer_le {δ : ℝ} {p P σ : ℝ → ℝ} (hp : Continuous p) (hP : Continuous P)
    (hd : ∀ s, 0 < s → HasDerivAt P (p s) s) (hP0 : P 0 = 0)
    (hσ : ∀ t ∈ Ioo 0 δ, P t ≤ σ t) :
    ∀ t ∈ Ioo 0 δ, IntegrableOn p (originLayerSet false δ t) ∧
      ∫ s in originLayerSet false δ t, p s ≤ σ t := by
  intro t ht
  have hset : originLayerSet false δ t = Ioc 0 t := rfl
  rw [hset]
  refine ⟨hp.integrableOn_Ioc, ?_⟩
  rw [← intervalIntegral.integral_of_le ht.1.le,
    intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.1.le hP.continuousOn
      (fun s hs ↦ hd s hs.1) (hp.intervalIntegrable _ _), hP0, sub_zero]
  exact hσ t ht

/-- A tail layer `∫_t^δ p` computed by an antiderivative `P` on `(0, ∞)`. -/
theorem tail_layer_le {δ : ℝ} {p P σ : ℝ → ℝ} (hp : ContinuousOn p (Ioi 0))
    (hP : ContinuousOn P (Ioi 0)) (hd : ∀ s, 0 < s → HasDerivAt P (p s) s)
    (hσ : ∀ t ∈ Ioo 0 δ, P δ - P t ≤ σ t) :
    ∀ t ∈ Ioo 0 δ, IntegrableOn p (originLayerSet true δ t) ∧
      ∫ s in originLayerSet true δ t, p s ≤ σ t := by
  intro t ht
  have hset : originLayerSet true δ t = Ioo t δ := rfl
  rw [hset]
  have hsub : Icc t δ ⊆ Ioi 0 := fun s hs ↦ ht.1.trans_le hs.1
  have hint : IntegrableOn p (Icc t δ) := (hp.mono hsub).integrableOn_Icc
  refine ⟨hint.mono_set Ioo_subset_Icc_self, ?_⟩
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le ht.2.le,
    intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.2.le (hP.mono hsub)
      (fun s hs ↦ hd s (ht.1.trans hs.1))
      ((intervalIntegrable_iff_integrableOn_Icc_of_le ht.2.le).mpr hint)]
  exact hσ t ht

/-- The zero function solves every Euler equation `y'' + (3/r) y' − (c/r²) y = 0`. -/
theorem zero_euler {δ c : ℝ} : ∀ r ∈ Ioo (0 : ℝ) δ, HasDerivAt (fun _ : ℝ ↦ (0 : ℝ))
    ((fun _ : ℝ ↦ (0 : ℝ)) r) r ∧ HasDerivAt (fun _ : ℝ ↦ (0 : ℝ))
      (-(3 / r) * (fun _ : ℝ ↦ (0 : ℝ)) r + c / r ^ 2 * (fun _ : ℝ ↦ (0 : ℝ)) r) r :=
  fun r _ ↦ ⟨hasDerivAt_const r 0, (hasDerivAt_const r (0 : ℝ)).congr_deriv (by ring)⟩

end GLSolvability.OriginEuler
