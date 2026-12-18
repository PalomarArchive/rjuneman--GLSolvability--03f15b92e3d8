/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GLSolvability.Preliminaries.Analysis.ODE.Volterra
public import GLSolvability.Preliminaries.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# Green operators shared by the mode systems

The Green-operator machinery common to nodes T2, T3, H1 and H2 of `BLUEPRINT.md` (Lemmas 3.5,
3.6, 4.5 and 4.6 of the paper). Nothing here depends on the profile `w` or on the mode number `k`.

* **Layers on `(R, ∞)`** (T3, H2): `layer b R f t` is `∫_t^∞ f` (tail, `b = true`) or `∫_R^t f`
  (head). `layer_spec` gives integrability, the derivative `±f` and the bound `M σ` from a
  weighted bound `|f| ≤ M p` with `∫ p ≤ σ` over each layer domain.
* **Two nested layers** (T3, H2): `green b₁ b₂ R A B C h = A · layer₂(B · layer₁(C · h))`, the
  shape of every Green operator at infinity, with its first two derivatives (`green_spec`) and its
  additivity (`green_sub`).
* **A weighted fixed point for a pair** (T2, T3, H1, H2): `exists_fixed_pair` solves
  `ρᵢ = Tᵢ(aᵢ₁ ρ₁ + aᵢ₂ ρ₂ + Fᵢ)` on any set `I`, for weighted Green operators `Tᵢ`
  (`IsWeightedGreen`) and a coupling small in the weights, by M2.

## Main definitions

* `layerSet`, `layer`, `layerSign`, `green`, `greenDeriv`
* `IsWeightedGreen`

## Main results

* `layer_spec`, `green_spec`, `green_sub`
* `exists_fixed_pair`
-/

@[expose] public section

open Set Filter Topology Real MeasureTheory

namespace GLSolvability.GreenLayers

/-! ### Layers -/

/-- The domain of a layer at `t`: `(t, ∞)` (tail, `b = true`) or `(R, t]` (head). -/
def layerSet (b : Bool) (R t : ℝ) : Set ℝ := bif b then Ioi t else Ioc R t

/-- A tail layer is taken over `(t, ∞)`. -/
theorem layerSet_true (R t : ℝ) : layerSet true R t = Ioi t := rfl

/-- A head layer is taken over `(R, t]`. -/
theorem layerSet_false (R t : ℝ) : layerSet false R t = Ioc R t := rfl

/-- A layer: `∫_t^∞ f` (tail, `b = true`) or `∫_R^t f` (head). -/
noncomputable def layer (b : Bool) (R : ℝ) (f : ℝ → ℝ) (t : ℝ) : ℝ :=
  ∫ s in layerSet b R t, f s

/-- The sign of the derivative of a layer: `−1` for a tail, `1` for a head. -/
def layerSign (b : Bool) : ℝ := bif b then -1 else 1

/-- The domain of a layer at `t > R` lies in `(R, ∞)`. -/
theorem layerSet_subset {b : Bool} {R t : ℝ} (ht : R < t) : layerSet b R t ⊆ Ioi R := by
  cases b
  · exact Ioc_subset_Ioi_self
  · exact Ioi_subset_Ioi ht.le

/-- The domain of a layer is measurable. -/
theorem measurableSet_layerSet (b : Bool) (R t : ℝ) : MeasurableSet (layerSet b R t) := by
  cases b
  · exact measurableSet_Ioc
  · exact measurableSet_Ioi

/-- `|±1| = 1`. -/
theorem abs_layerSign (b : Bool) : |layerSign b| = 1 := by
  cases b <;> simp [layerSign]

/-- `(±1)² = 1`. -/
theorem layerSign_mul_self (b : Bool) : layerSign b * layerSign b = 1 := by
  cases b <;> simp [layerSign]

/-- **A layer** of weight `p`: if `|f| ≤ M p` on `(R, ∞)` and `∫ p ≤ σ(t)` over each layer domain,
then `f` is integrable there, the layer is differentiable with derivative `± f`, and it is bounded
by `M σ`. -/
theorem layer_spec {b : Bool} {R M : ℝ} (hM : 0 ≤ M) {f p σ : ℝ → ℝ}
    (hf : ContinuousOn f (Ioi R)) (hfπ : ∀ s, R < s → |f s| ≤ M * p s)
    (hπ : ∀ t, R < t → IntegrableOn p (layerSet b R t) ∧ ∫ s in layerSet b R t, p s ≤ σ t) :
    ∀ t, R < t → IntegrableOn f (layerSet b R t) ∧
      HasDerivAt (layer b R f) (layerSign b * f t) t ∧ |layer b R f t| ≤ M * σ t := by
  have hint : ∀ t, R < t → IntegrableOn f (layerSet b R t) := by
    intro t ht
    refine Integrable.mono' ((hπ t ht).1.const_mul M)
      ((hf.mono (layerSet_subset ht)).aestronglyMeasurable (measurableSet_layerSet b R t)) ?_
    filter_upwards [ae_restrict_mem (measurableSet_layerSet b R t)] with s hs
    rw [Real.norm_eq_abs]
    exact hfπ s (layerSet_subset ht hs)
  refine fun t ht ↦ ⟨hint t ht, ?_, ?_⟩
  · cases b
    · have e : layer false R f = fun ρ ↦ ∫ s in Ioc R ρ, f s := rfl
      rw [e, layerSign, Bool.cond_false, one_mul]
      exact hasDerivAt_integral_Ioc ht (hint t ht) hf
    · have ha : R < (R + t) / 2 := by linarith
      have := hasDerivAt_integral_Ioi (f := f) (hint _ ha)
        (hf.mono (Ioi_subset_Ioi ha.le)) (by linarith : (R + t) / 2 < t)
      have e : layer true R f = fun ρ ↦ ∫ s in Ioi ρ, f s := rfl
      rw [e, layerSign, Bool.cond_true, neg_one_mul]
      exact this
  · calc |layer b R f t| ≤ ∫ s in layerSet b R t, M * p s := by
          rw [← Real.norm_eq_abs]
          refine norm_integral_le_of_norm_le ((hπ t ht).1.const_mul M) ?_
          filter_upwards [ae_restrict_mem (measurableSet_layerSet b R t)] with s hs
          rw [Real.norm_eq_abs]
          exact hfπ s (layerSet_subset ht hs)
      _ = M * ∫ s in layerSet b R t, p s := integral_const_mul _ _
      _ ≤ M * σ t := mul_le_mul_of_nonneg_left (hπ t ht).2 hM

/-- Layers are additive on integrable functions. -/
theorem layer_sub {b : Bool} {R t : ℝ} {f g : ℝ → ℝ} (hf : IntegrableOn f (layerSet b R t))
    (hg : IntegrableOn g (layerSet b R t)) :
    layer b R (fun s ↦ f s - g s) t = layer b R f t - layer b R g t :=
  integral_sub hf hg

/-! ### Two nested layers -/

/-- Two nested layers: `A(r) · layer₂(B · layer₁(C · h))(r)`. -/
noncomputable def green (b₁ b₂ : Bool) (R : ℝ) (A B C h : ℝ → ℝ) (r : ℝ) : ℝ :=
  A r * layer b₂ R (fun t ↦ B t * layer b₁ R (fun s ↦ C s * h s) t) r

/-- The derivative of `green`: `A' Y + (±) A B P` with `Y`, `P` the outer and inner layers. -/
noncomputable def greenDeriv (b₁ b₂ : Bool) (R : ℝ) (A A' B C h : ℝ → ℝ) (r : ℝ) : ℝ :=
  A' r * layer b₂ R (fun t ↦ B t * layer b₁ R (fun s ↦ C s * h s) t) r +
    layerSign b₂ * (A r * B r) * layer b₁ R (fun s ↦ C s * h s) r

/-- The two layers of `green`: integrability, derivatives and bounds. -/
theorem green_layers {b₁ b₂ : Bool} {R M : ℝ} (hM : 0 ≤ M)
    {B B' C h ν p₁ σ₁ p₂ σ₂ : ℝ → ℝ}
    (hB : ∀ r, R < r → HasDerivAt B (B' r) r) (hC : ContinuousOn C (Ioi R))
    (hh : ContinuousOn h (Ioi R)) (hhν : ∀ s, R < s → |h s| ≤ M * ν s)
    (h₁ : ∀ s, R < s → |C s| * ν s ≤ p₁ s)
    (hp₁ : ∀ t, R < t → IntegrableOn p₁ (layerSet b₁ R t) ∧
      ∫ s in layerSet b₁ R t, p₁ s ≤ σ₁ t)
    (h₂ : ∀ s, R < s → |B s| * σ₁ s ≤ p₂ s)
    (hp₂ : ∀ t, R < t → IntegrableOn p₂ (layerSet b₂ R t) ∧
      ∫ s in layerSet b₂ R t, p₂ s ≤ σ₂ t) :
    ∀ t, R < t →
      (IntegrableOn (fun s ↦ C s * h s) (layerSet b₁ R t) ∧
        HasDerivAt (layer b₁ R (fun s ↦ C s * h s)) (layerSign b₁ * (C t * h t)) t ∧
        |layer b₁ R (fun s ↦ C s * h s) t| ≤ M * σ₁ t) ∧
      (IntegrableOn (fun s ↦ B s * layer b₁ R (fun s ↦ C s * h s) s) (layerSet b₂ R t) ∧
        HasDerivAt (layer b₂ R (fun s ↦ B s * layer b₁ R (fun s ↦ C s * h s) s))
          (layerSign b₂ * (B t * layer b₁ R (fun s ↦ C s * h s) t)) t ∧
        |layer b₂ R (fun s ↦ B s * layer b₁ R (fun s ↦ C s * h s) s) t| ≤ M * σ₂ t) := by
  have L₁ := layer_spec (b := b₁) (R := R) hM (f := fun s ↦ C s * h s) (hC.mul hh)
    (fun s hs ↦ by
      rw [abs_mul]
      calc |C s| * |h s| ≤ |C s| * (M * ν s) := mul_le_mul_of_nonneg_left (hhν s hs)
            (abs_nonneg _)
        _ = M * (|C s| * ν s) := by ring
        _ ≤ M * p₁ s := mul_le_mul_of_nonneg_left (h₁ s hs) hM) hp₁
  have hPc : ContinuousOn (layer b₁ R (fun s ↦ C s * h s)) (Ioi R) := fun t ht ↦
    (L₁ t ht).2.1.continuousAt.continuousWithinAt
  have hBc : ContinuousOn B (Ioi R) := fun t ht ↦ (hB t ht).continuousAt.continuousWithinAt
  have L₂ := layer_spec (b := b₂) (R := R) hM
    (f := fun s ↦ B s * layer b₁ R (fun s ↦ C s * h s) s) (hBc.mul hPc)
    (fun s hs ↦ by
      rw [abs_mul]
      calc |B s| * |layer b₁ R (fun s ↦ C s * h s) s| ≤ |B s| * (M * σ₁ s) :=
            mul_le_mul_of_nonneg_left (L₁ s hs).2.2 (abs_nonneg _)
        _ = M * (|B s| * σ₁ s) := by ring
        _ ≤ M * p₂ s := mul_le_mul_of_nonneg_left (h₂ s hs) hM) hp₂
  exact fun t ht ↦ ⟨L₁ t ht, L₂ t ht⟩

/-- **Two nested layers**: `green` is twice differentiable, with the explicit second derivative,
and its layers are bounded by `M σ₂`, `M σ₁`. -/
theorem green_spec {b₁ b₂ : Bool} {R M : ℝ} (hM : 0 ≤ M)
    {A A' A'' B B' C h ν p₁ σ₁ p₂ σ₂ : ℝ → ℝ}
    (hA : ∀ r, R < r → HasDerivAt A (A' r) r ∧ HasDerivAt A' (A'' r) r)
    (hB : ∀ r, R < r → HasDerivAt B (B' r) r) (hC : ContinuousOn C (Ioi R))
    (hh : ContinuousOn h (Ioi R)) (hhν : ∀ s, R < s → |h s| ≤ M * ν s)
    (h₁ : ∀ s, R < s → |C s| * ν s ≤ p₁ s)
    (hp₁ : ∀ t, R < t → IntegrableOn p₁ (layerSet b₁ R t) ∧
      ∫ s in layerSet b₁ R t, p₁ s ≤ σ₁ t)
    (h₂ : ∀ s, R < s → |B s| * σ₁ s ≤ p₂ s)
    (hp₂ : ∀ t, R < t → IntegrableOn p₂ (layerSet b₂ R t) ∧
      ∫ s in layerSet b₂ R t, p₂ s ≤ σ₂ t) :
    ∀ r, R < r →
      HasDerivAt (green b₁ b₂ R A B C h) (greenDeriv b₁ b₂ R A A' B C h r) r ∧
      HasDerivAt (greenDeriv b₁ b₂ R A A' B C h)
        (A'' r * layer b₂ R (fun t ↦ B t * layer b₁ R (fun s ↦ C s * h s) t) r +
          layerSign b₂ * (2 * A' r * B r + A r * B' r) * layer b₁ R (fun s ↦ C s * h s) r +
          layerSign b₂ * layerSign b₁ * (A r * B r * C r) * h r) r ∧
      |layer b₂ R (fun t ↦ B t * layer b₁ R (fun s ↦ C s * h s) t) r| ≤ M * σ₂ r ∧
      |layer b₁ R (fun s ↦ C s * h s) r| ≤ M * σ₁ r := by
  have L := green_layers hM hB hC hh hhν h₁ hp₁ h₂ hp₂
  intro r hr
  obtain ⟨⟨-, hP, hPb⟩, ⟨-, hY, hYb⟩⟩ := L r hr
  obtain ⟨hA1, hA2⟩ := hA r hr
  refine ⟨?_, ?_, hYb, hPb⟩
  · exact (hA1.mul hY).congr_deriv (by simp only [greenDeriv]; ring)
  · have := (hA2.mul hY).add (((hA1.mul (hB r hr)).const_mul (layerSign b₂)).mul hP)
    refine (this.congr_of_eventuallyEq (Eventually.of_forall fun x ↦ ?_)).congr_deriv ?_
    · simp only [greenDeriv, Pi.add_apply, Pi.mul_apply]
    · simp only [Pi.mul_apply]; ring

/-- **Additivity of `green`** on continuous functions with weighted bounds. -/
theorem green_sub {b₁ b₂ : Bool} {R M M' : ℝ} (hM : 0 ≤ M) (hM' : 0 ≤ M')
    {A B B' C h g ν p₁ σ₁ p₂ σ₂ : ℝ → ℝ}
    (hB : ∀ r, R < r → HasDerivAt B (B' r) r) (hC : ContinuousOn C (Ioi R))
    (hh : ContinuousOn h (Ioi R)) (hhν : ∀ s, R < s → |h s| ≤ M * ν s)
    (hg : ContinuousOn g (Ioi R)) (hgν : ∀ s, R < s → |g s| ≤ M' * ν s)
    (h₁ : ∀ s, R < s → |C s| * ν s ≤ p₁ s)
    (hp₁ : ∀ t, R < t → IntegrableOn p₁ (layerSet b₁ R t) ∧
      ∫ s in layerSet b₁ R t, p₁ s ≤ σ₁ t)
    (h₂ : ∀ s, R < s → |B s| * σ₁ s ≤ p₂ s)
    (hp₂ : ∀ t, R < t → IntegrableOn p₂ (layerSet b₂ R t) ∧
      ∫ s in layerSet b₂ R t, p₂ s ≤ σ₂ t) :
    ∀ r, R < r → green b₁ b₂ R A B C (fun s ↦ h s - g s) r =
      green b₁ b₂ R A B C h r - green b₁ b₂ R A B C g r := by
  have Lh := green_layers hM hB hC hh hhν h₁ hp₁ h₂ hp₂
  have Lg := green_layers hM' hB hC hg hgν h₁ hp₁ h₂ hp₂
  intro r hr
  have hin : ∀ t, R < t → layer b₁ R (fun s ↦ C s * (h s - g s)) t =
      layer b₁ R (fun s ↦ C s * h s) t - layer b₁ R (fun s ↦ C s * g s) t := by
    intro t ht
    rw [← layer_sub (Lh t ht).1.1 (Lg t ht).1.1]
    simp only [mul_sub]
  have hout : layer b₂ R (fun t ↦ B t * layer b₁ R (fun s ↦ C s * (h s - g s)) t) r =
      layer b₂ R (fun t ↦ B t * layer b₁ R (fun s ↦ C s * h s) t -
        B t * layer b₁ R (fun s ↦ C s * g s) t) r := by
    refine setIntegral_congr_fun (measurableSet_layerSet b₂ R r) fun t ht ↦ ?_
    rw [hin t (layerSet_subset hr ht), mul_sub]
  simp only [green]
  rw [hout, layer_sub (Lh r hr).2.1 (Lg r hr).2.1]
  ring

/-! ### A weighted fixed point for a pair -/

/-- `T` is a weighted Green operator on `I`, in the form used by `exists_fixed_pair`: for `h`
continuous on `I` with `|h| ≤ M ν`, `T h` is continuous on `I` with `|T h| ≤ M ω`, and `T` is
additive on such `h`. -/
def IsWeightedGreen (I : Set ℝ) (T : (ℝ → ℝ) → ℝ → ℝ) (ν ω : ℝ → ℝ) : Prop :=
  ∀ h M, 0 ≤ M → ContinuousOn h I → (∀ s ∈ I, |h s| ≤ M * ν s) →
    ContinuousOn (T h) I ∧ (∀ r ∈ I, |T h r| ≤ M * ω r) ∧
    ∀ g M', 0 ≤ M' → ContinuousOn g I → (∀ s ∈ I, |g s| ≤ M' * ν s) →
      ∀ r ∈ I, T (fun s ↦ h s - g s) r = T h r - T g r

/-- **A weighted fixed point for a pair** (M2 with `E = ℝ × ℝ`, normalized by the weights `ω₁`,
`ω₂`): `ρᵢ = Tᵢ(aᵢ₁ ρ₁ + aᵢ₂ ρ₂ + Fᵢ)` on any set `I`, when the coupling is `ε ≤ 1/2`-small in the
weights and `|Fᵢ| ≤ G νᵢ`; then `|ρᵢ| ≤ 2G ωᵢ`. -/
theorem exists_fixed_pair {I : Set ℝ} {T₁ T₂ : (ℝ → ℝ) → ℝ → ℝ} {ν₁ ν₂ ω₁ ω₂ : ℝ → ℝ}
    (hω₁ : ∀ r ∈ I, 0 < ω₁ r) (hω₂ : ∀ r ∈ I, 0 < ω₂ r)
    (hω₁c : ContinuousOn ω₁ I) (hω₂c : ContinuousOn ω₂ I)
    (hT₁ : IsWeightedGreen I T₁ ν₁ ω₁) (hT₂ : IsWeightedGreen I T₂ ν₂ ω₂)
    {a₁₁ a₁₂ a₂₁ a₂₂ F₁ F₂ : ℝ → ℝ}
    (ha₁₁ : ContinuousOn a₁₁ I) (ha₁₂ : ContinuousOn a₁₂ I)
    (ha₂₁ : ContinuousOn a₂₁ I) (ha₂₂ : ContinuousOn a₂₂ I)
    (hF₁c : ContinuousOn F₁ I) (hF₂c : ContinuousOn F₂ I)
    {ε G : ℝ} (hε0 : 0 ≤ ε) (hε : ε ≤ 1 / 2) (hG : 0 ≤ G)
    (hQ₁ : ∀ s ∈ I, |a₁₁ s| * ω₁ s + |a₁₂ s| * ω₂ s ≤ ε * ν₁ s)
    (hQ₂ : ∀ s ∈ I, |a₂₁ s| * ω₁ s + |a₂₂ s| * ω₂ s ≤ ε * ν₂ s)
    (hF₁ : ∀ s ∈ I, |F₁ s| ≤ G * ν₁ s) (hF₂ : ∀ s ∈ I, |F₂ s| ≤ G * ν₂ s) :
    ∃ ρ₁ ρ₂ : ℝ → ℝ, ContinuousOn ρ₁ I ∧ ContinuousOn ρ₂ I ∧
      (∀ r ∈ I, |ρ₁ r| ≤ 2 * G * ω₁ r ∧ |ρ₂ r| ≤ 2 * G * ω₂ r) ∧
      ∀ r ∈ I, T₁ (fun s ↦ a₁₁ s * ρ₁ s + a₁₂ s * ρ₂ s + F₁ s) r = ρ₁ r ∧
        T₂ (fun s ↦ a₂₁ s * ρ₁ s + a₂₂ s * ρ₂ s + F₂ s) r = ρ₂ r := by
  set B : ℝ := 2 * G with hB
  set H₁ : (ℝ → ℝ × ℝ) → ℝ → ℝ := fun u s ↦
    a₁₁ s * (ω₁ s * (u s).1) + a₁₂ s * (ω₂ s * (u s).2) + F₁ s with hH₁
  set H₂ : (ℝ → ℝ × ℝ) → ℝ → ℝ := fun u s ↦
    a₂₁ s * (ω₁ s * (u s).1) + a₂₂ s * (ω₂ s * (u s).2) + F₂ s with hH₂
  set Φ : (ℝ → ℝ × ℝ) → ℝ → ℝ × ℝ := fun u r ↦ (T₁ (H₁ u) r / ω₁ r, T₂ (H₂ u) r / ω₂ r)
    with hΦ
  set C : Set (ℝ → ℝ × ℝ) := {u | ContinuousOn u I} with hC
  -- the linear part of `Hᵢ`
  have hlin : ∀ (a b ω ω' : ℝ → ℝ) (u : ℝ → ℝ × ℝ) (D : ℝ), (∀ r ∈ I, ‖u r‖ ≤ D) → ∀ s ∈ I,
      0 < ω s → 0 < ω' s →
      |a s * (ω s * (u s).1) + b s * (ω' s * (u s).2)| ≤ (|a s| * ω s + |b s| * ω' s) * D := by
    intro a b ω ω' u D hu s hs h1 h2
    have e1 : |(u s).1| ≤ D := (norm_fst_le (u s)).trans (hu s hs)
    have e2 : |(u s).2| ≤ D := (norm_snd_le (u s)).trans (hu s hs)
    calc _ ≤ |a s * (ω s * (u s).1)| + |b s * (ω' s * (u s).2)| := abs_add_le _ _
      _ = |a s| * ω s * |(u s).1| + |b s| * ω' s * |(u s).2| := by
          rw [abs_mul, abs_mul, abs_of_pos h1, abs_mul, abs_mul, abs_of_pos h2]; ring
      _ ≤ |a s| * ω s * D + |b s| * ω' s * D := by gcongr
      _ = _ := by ring
  have hH₁b : ∀ u D, 0 ≤ D → (∀ r ∈ I, ‖u r‖ ≤ D) → ∀ s ∈ I,
      |H₁ u s| ≤ (ε * D + G) * ν₁ s := by
    intro u D hD hu s hs
    have := hlin a₁₁ a₁₂ ω₁ ω₂ u D hu s hs (hω₁ s hs) (hω₂ s hs)
    calc |H₁ u s| ≤ |a₁₁ s * (ω₁ s * (u s).1) + a₁₂ s * (ω₂ s * (u s).2)| + |F₁ s| :=
          abs_add_le _ _
      _ ≤ (ε * ν₁ s) * D + G * ν₁ s := add_le_add (this.trans
          (mul_le_mul_of_nonneg_right (hQ₁ s hs) hD)) (hF₁ s hs)
      _ = _ := by ring
  have hH₂b : ∀ u D, 0 ≤ D → (∀ r ∈ I, ‖u r‖ ≤ D) → ∀ s ∈ I,
      |H₂ u s| ≤ (ε * D + G) * ν₂ s := by
    intro u D hD hu s hs
    have := hlin a₂₁ a₂₂ ω₁ ω₂ u D hu s hs (hω₁ s hs) (hω₂ s hs)
    calc |H₂ u s| ≤ |a₂₁ s * (ω₁ s * (u s).1) + a₂₂ s * (ω₂ s * (u s).2)| + |F₂ s| :=
          abs_add_le _ _
      _ ≤ (ε * ν₂ s) * D + G * ν₂ s := add_le_add (this.trans
          (mul_le_mul_of_nonneg_right (hQ₂ s hs) hD)) (hF₂ s hs)
      _ = _ := by ring
  have hH₁c : ∀ u ∈ C, ContinuousOn (H₁ u) I := fun u hu ↦
    ((ha₁₁.mul (hω₁c.mul hu.fst)).add (ha₁₂.mul (hω₂c.mul hu.snd))).add hF₁c
  have hH₂c : ∀ u ∈ C, ContinuousOn (H₂ u) I := fun u hu ↦
    ((ha₂₁.mul (hω₁c.mul hu.fst)).add (ha₂₂.mul (hω₂c.mul hu.snd))).add hF₂c
  -- differences of `Hᵢ`
  have hH₁d : ∀ u v : ℝ → ℝ × ℝ, (fun s ↦ H₁ u s - H₁ v s) =
      fun s ↦ a₁₁ s * (ω₁ s * ((u - v) s).1) + a₁₂ s * (ω₂ s * ((u - v) s).2) + 0 := by
    intro u v; funext s; simp only [hH₁, Pi.sub_apply, Prod.fst_sub, Prod.snd_sub]; ring
  have hH₂d : ∀ u v : ℝ → ℝ × ℝ, (fun s ↦ H₂ u s - H₂ v s) =
      fun s ↦ a₂₁ s * (ω₁ s * ((u - v) s).1) + a₂₂ s * (ω₂ s * ((u - v) s).2) + 0 := by
    intro u v; funext s; simp only [hH₂, Pi.sub_apply, Prod.fst_sub, Prod.snd_sub]; ring
  -- M2
  have hCl : ∀ (u : ℕ → ℝ → ℝ × ℝ) (v : ℝ → ℝ × ℝ), (∀ n, u n ∈ C) →
      (∀ ε > 0, ∀ᶠ n in atTop, ∀ r ∈ I, ‖u n r - v r‖ ≤ ε * (fun _ ↦ (1 : ℝ)) r) → v ∈ C := by
    intro u v hu h
    refine TendstoUniformlyOn.continuousOn (F := u) (p := atTop) ?_
      (Frequently.of_forall fun n ↦ hu n)
    rw [Metric.tendstoUniformlyOn_iff]
    intro e he
    filter_upwards [h (e / 2) (by positivity)] with n hn r hr
    rw [dist_eq_norm, norm_sub_rev]
    have := hn r hr
    simp only [mul_one] at this
    linarith
  have hBG : ε * B + G ≤ B := by rw [hB]; nlinarith
  have hΦC : ∀ u ∈ C, (∀ r ∈ I, ‖u r‖ ≤ B * (fun _ ↦ (1 : ℝ)) r) →
      Φ u ∈ C ∧ ∀ r ∈ I, ‖Φ u r‖ ≤ B * (fun _ ↦ (1 : ℝ)) r := by
    intro u hu huB
    simp only [mul_one] at huB ⊢
    have hB0 : 0 ≤ B := by rw [hB]; linarith
    have hM : 0 ≤ ε * B + G := by positivity
    obtain ⟨c1, b1, -⟩ := hT₁ (H₁ u) _ hM (hH₁c u hu) (hH₁b u B hB0 huB)
    obtain ⟨c2, b2, -⟩ := hT₂ (H₂ u) _ hM (hH₂c u hu) (hH₂b u B hB0 huB)
    refine ⟨(c1.div hω₁c fun r hr ↦ (hω₁ r hr).ne').prodMk
      (c2.div hω₂c fun r hr ↦ (hω₂ r hr).ne'), fun r hr ↦ ?_⟩
    rw [norm_prod_le_iff]
    have h1 := hω₁ r hr
    have h2 := hω₂ r hr
    constructor
    · simp only [hΦ, Real.norm_eq_abs, abs_div, abs_of_pos h1]
      rw [div_le_iff₀ h1]
      exact (b1 r hr).trans (mul_le_mul_of_nonneg_right hBG h1.le)
    · simp only [hΦ, Real.norm_eq_abs, abs_div, abs_of_pos h2]
      rw [div_le_iff₀ h2]
      exact (b2 r hr).trans (mul_le_mul_of_nonneg_right hBG h2.le)
  have hΦlip : ∀ u ∈ C, ∀ v ∈ C, (∀ r ∈ I, ‖u r‖ ≤ B * (fun _ ↦ (1 : ℝ)) r) →
      (∀ r ∈ I, ‖v r‖ ≤ B * (fun _ ↦ (1 : ℝ)) r) → ∀ D : ℝ,
      (∀ r ∈ I, ‖u r - v r‖ ≤ D * (fun _ ↦ (1 : ℝ)) r) →
      ∀ r ∈ I, ‖Φ u r - Φ v r‖ ≤ 1 / 2 * D * (fun _ ↦ (1 : ℝ)) r := by
    intro u hu v hv huB hvB D hD r hr
    simp only [mul_one] at huB hvB hD ⊢
    have hB0 : 0 ≤ B := by rw [hB]; linarith
    have hD0 : 0 ≤ D := (norm_nonneg _).trans (hD r hr)
    have hM : 0 ≤ ε * B + G := by positivity
    have hεD : 0 ≤ ε * D + 0 := by positivity
    have hd : ∀ r ∈ I, ‖(u - v) r‖ ≤ D := fun r hr ↦ by simpa using hD r hr
    obtain ⟨-, -, l1⟩ := hT₁ (H₁ u) _ hM (hH₁c u hu) (hH₁b u B hB0 huB)
    obtain ⟨-, -, l2⟩ := hT₂ (H₂ u) _ hM (hH₂c u hu) (hH₂b u B hB0 huB)
    have e1 := l1 (H₁ v) _ hM (hH₁c v hv) (hH₁b v B hB0 hvB) r hr
    have e2 := l2 (H₂ v) _ hM (hH₂c v hv) (hH₂b v B hB0 hvB) r hr
    have hdc : (u - v) ∈ C := hu.sub hv
    -- bounds on the differences
    have bd1 : ∀ s ∈ I, |a₁₁ s * (ω₁ s * ((u - v) s).1) + a₁₂ s * (ω₂ s * ((u - v) s).2) + 0|
        ≤ (ε * D + 0) * ν₁ s := by
      intro s hs
      have := hlin a₁₁ a₁₂ ω₁ ω₂ (u - v) D hd s hs (hω₁ s hs) (hω₂ s hs)
      rw [add_zero, add_zero]
      calc _ ≤ _ := this
        _ ≤ (ε * ν₁ s) * D := mul_le_mul_of_nonneg_right (hQ₁ s hs) hD0
        _ = _ := by ring
    have bd2 : ∀ s ∈ I, |a₂₁ s * (ω₁ s * ((u - v) s).1) + a₂₂ s * (ω₂ s * ((u - v) s).2) + 0|
        ≤ (ε * D + 0) * ν₂ s := by
      intro s hs
      have := hlin a₂₁ a₂₂ ω₁ ω₂ (u - v) D hd s hs (hω₁ s hs) (hω₂ s hs)
      rw [add_zero, add_zero]
      calc _ ≤ _ := this
        _ ≤ (ε * ν₂ s) * D := mul_le_mul_of_nonneg_right (hQ₂ s hs) hD0
        _ = _ := by ring
    have cd1 : ContinuousOn (fun s ↦ a₁₁ s * (ω₁ s * ((u - v) s).1) +
        a₁₂ s * (ω₂ s * ((u - v) s).2) + 0) I :=
      ((ha₁₁.mul (hω₁c.mul hdc.fst)).add (ha₁₂.mul (hω₂c.mul hdc.snd))).add continuousOn_const
    have cd2 : ContinuousOn (fun s ↦ a₂₁ s * (ω₁ s * ((u - v) s).1) +
        a₂₂ s * (ω₂ s * ((u - v) s).2) + 0) I :=
      ((ha₂₁.mul (hω₁c.mul hdc.fst)).add (ha₂₂.mul (hω₂c.mul hdc.snd))).add continuousOn_const
    obtain ⟨-, f1, -⟩ := hT₁ _ _ hεD cd1 bd1
    obtain ⟨-, f2, -⟩ := hT₂ _ _ hεD cd2 bd2
    rw [← hH₁d] at f1
    rw [← hH₂d] at f2
    have h1 := hω₁ r hr
    have h2 := hω₂ r hr
    rw [norm_prod_le_iff]
    constructor
    · simp only [hΦ, Prod.fst_sub, Real.norm_eq_abs]
      rw [← sub_div, ← e1, abs_div, abs_of_pos h1, div_le_iff₀ h1]
      calc _ ≤ (ε * D + 0) * ω₁ r := f1 r hr
        _ ≤ 1 / 2 * D * ω₁ r := by
          rw [add_zero]
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hε hD0) h1.le
    · simp only [hΦ, Prod.snd_sub, Real.norm_eq_abs]
      rw [← sub_div, ← e2, abs_div, abs_of_pos h2, div_le_iff₀ h2]
      calc _ ≤ (ε * D + 0) * ω₂ r := f2 r hr
        _ ≤ 1 / 2 * D * ω₂ r := by
          rw [add_zero]
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hε hD0) h2.le
  have h0C : (0 : ℝ → ℝ × ℝ) ∈ C := continuousOn_const
  obtain ⟨u, huC, huB, hfix, -⟩ := exists_fixedPoint_of_weighted_contraction (I := I)
    (ω := fun _ ↦ (1 : ℝ)) (fun _ _ ↦ one_pos) (R := B) (q := 1 / 2) (by norm_num) (by norm_num)
    C hCl Φ hΦC hΦlip h0C
    (fun r _ ↦ by simp only [Pi.zero_apply, norm_zero, mul_one]; rw [hB]; linarith)
  refine ⟨fun r ↦ ω₁ r * (u r).1, fun r ↦ ω₂ r * (u r).2, hω₁c.mul huC.fst, hω₂c.mul huC.snd,
    fun r hr ↦ ?_, fun r hr ↦ ?_⟩
  · have hb := huB r hr
    simp only [mul_one] at hb
    have e1 : |(u r).1| ≤ B := (norm_fst_le (u r)).trans hb
    have e2 : |(u r).2| ≤ B := (norm_snd_le (u r)).trans hb
    rw [abs_mul, abs_mul, abs_of_pos (hω₁ r hr), abs_of_pos (hω₂ r hr)]
    constructor
    · calc ω₁ r * |(u r).1| ≤ ω₁ r * B := mul_le_mul_of_nonneg_left e1 (hω₁ r hr).le
        _ = 2 * G * ω₁ r := by rw [hB]; ring
    · calc ω₂ r * |(u r).2| ≤ ω₂ r * B := mul_le_mul_of_nonneg_left e2 (hω₂ r hr).le
        _ = 2 * G * ω₂ r := by rw [hB]; ring
  · have hf := hfix r hr
    simp only [hΦ, Prod.ext_iff] at hf
    obtain ⟨f1, f2⟩ := hf
    rw [div_eq_iff (hω₁ r hr).ne'] at f1
    rw [div_eq_iff (hω₂ r hr).ne'] at f2
    exact ⟨f1.trans (mul_comm _ _), f2.trans (mul_comm _ _)⟩

end GLSolvability.GreenLayers
