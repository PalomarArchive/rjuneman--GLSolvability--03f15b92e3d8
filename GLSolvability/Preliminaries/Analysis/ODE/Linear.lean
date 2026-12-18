/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import Mathlib.Analysis.ODE.ExistUnique

/-!
# Linear ODEs on an open interval

Node M1 of `BLUEPRINT.md` (first part). Let `I ⊆ ℝ` be an open interval (possibly unbounded),
`E` a Banach space, and `A : ℝ → E →L[ℝ] E`, `f : ℝ → E` continuous on `I`. Then for every
`t₀ ∈ I` and `u₀ : E` the linear equation `u' = A(t) u + f(t)` has a solution on **all** of `I`
with `u(t₀) = u₀`, and any two solutions on `I` that agree at one point agree on `I`.

Mathlib provides local existence (Picard–Lindelöf) and uniqueness for Lipschitz vector fields.
For a linear field the Lipschitz constant on a compact subinterval is `sup ‖A‖`, and the local
existence time does not depend on the initial value, so local solutions extend to all of `I`.

## Main results

* `eqOn_of_hasDerivAt_linearODE`: uniqueness on `I`.
* `exists_hasDerivAt_linearODE`: existence on all of `I`.
-/

@[expose] public section

open Set
open scoped NNReal Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The operator norm bounds the Lipschitz constant of the affine vector field. -/
private theorem affine_lipschitz {A : E →L[ℝ] E} (f : E) {K : ℝ≥0}
    (hA : ‖A‖ ≤ (K : ℝ)) : LipschitzWith K (fun x ↦ A x + f) := by
  refine lipschitzWith_iff_norm_sub_le.mpr fun x y ↦ ?_
  rw [add_sub_add_right_eq_sub, ← map_sub]
  exact (A.le_opNorm _).trans (mul_le_mul_of_nonneg_right hA (norm_nonneg _))

/-- Uniqueness on a compact interval with the initial time anywhere in the interval. -/
private theorem linear_eqOn_Icc {a b t₀ : ℝ} (ht₀ : t₀ ∈ Icc a b)
    {A : ℝ → E →L[ℝ] E} {f u v : ℝ → E} (hA : ContinuousOn A (Icc a b))
    (hu : ∀ t ∈ Icc a b, HasDerivWithinAt u (A t (u t) + f t) (Icc a b) t)
    (hv : ∀ t ∈ Icc a b, HasDerivWithinAt v (A t (v t) + f t) (Icc a b) t)
    (h₀ : u t₀ = v t₀) : EqOn u v (Icc a b) := by
  obtain ⟨K, hK⟩ := isCompact_Icc.exists_bound_of_continuousOn hA
  have hlip (t : ℝ) (ht : t ∈ Icc a b) :
      LipschitzOnWith K.toNNReal (fun x ↦ A t x + f t) univ :=
    (affine_lipschitz (f t) ((hK t ht).trans (le_max_left _ _))).lipschitzOnWith
  have huc : ContinuousOn u (Icc a b) := fun t ht ↦ (hu t ht).continuousWithinAt
  have hvc : ContinuousOn v (Icc a b) := fun t ht ↦ (hv t ht).continuousWithinAt
  rw [← Icc_union_Icc_eq_Icc ht₀.1 ht₀.2]
  apply EqOn.union
  · have hs : Icc a t₀ ⊆ Icc a b := Icc_subset_Icc_right ht₀.2
    exact ODE_solution_unique_of_mem_Icc_left
      (fun t ht ↦ hlip t (hs (Ioc_subset_Icc_self ht))) (huc.mono hs)
      (fun t ht ↦ (hu t (hs (Ioc_subset_Icc_self ht))).mono_of_mem_nhdsWithin
        (Icc_mem_nhdsLE_of_mem ⟨ht.1, ht.2.trans ht₀.2⟩))
      (fun _ _ ↦ mem_univ _) (hvc.mono hs)
      (fun t ht ↦ (hv t (hs (Ioc_subset_Icc_self ht))).mono_of_mem_nhdsWithin
        (Icc_mem_nhdsLE_of_mem ⟨ht.1, ht.2.trans ht₀.2⟩))
      (fun _ _ ↦ mem_univ _) h₀
  · have hs : Icc t₀ b ⊆ Icc a b := Icc_subset_Icc_left ht₀.1
    exact ODE_solution_unique_of_mem_Icc_right
      (fun t ht ↦ hlip t (hs (Ico_subset_Icc_self ht))) (huc.mono hs)
      (fun t ht ↦ (hu t (hs (Ico_subset_Icc_self ht))).mono_of_mem_nhdsWithin
        (Icc_mem_nhdsGE_of_mem ⟨ht₀.1.trans ht.1, ht.2⟩))
      (fun _ _ ↦ mem_univ _) (hvc.mono hs)
      (fun t ht ↦ (hv t (hs (Ico_subset_Icc_self ht))).mono_of_mem_nhdsWithin
        (Icc_mem_nhdsGE_of_mem ⟨ht₀.1.trans ht.1, ht.2⟩))
      (fun _ _ ↦ mem_univ _) h₀

/-- Two points in an open interval lie in the interior of a compact subinterval. -/
private theorem exists_compact_subinterval {I : Set ℝ} (hI : IsOpen I) (hIc : I.OrdConnected)
    {x y : ℝ} (hx : x ∈ I) (hy : y ∈ I) :
    ∃ a b, x ∈ Ioo a b ∧ y ∈ Ioo a b ∧ Icc a b ⊆ I := by
  have hmin : min x y ∈ I := min_rec' (· ∈ I) hx hy
  have hmax : max x y ∈ I := max_rec' (· ∈ I) hx hy
  obtain ⟨l, r, hmin', hlr⟩ := mem_nhds_iff_exists_Ioo_subset.mp (hI.mem_nhds hmin)
  obtain ⟨l', r', hmax', hlr'⟩ := mem_nhds_iff_exists_Ioo_subset.mp (hI.mem_nhds hmax)
  obtain ⟨a, ha, ham⟩ := exists_between hmin'.1
  obtain ⟨b, hmb, hb⟩ := exists_between hmax'.2
  exact ⟨a, b, ⟨ham.trans_le (min_le_left _ _), (le_max_left _ _).trans_lt hmb⟩,
    ⟨ham.trans_le (min_le_right _ _), (le_max_right _ _).trans_lt hmb⟩,
    hIc.out (hlr ⟨ha, ham.trans hmin'.2⟩) (hlr' ⟨hmax'.1.trans hmb, hb⟩)⟩

/-- **Uniqueness for linear ODEs on an open interval** (blueprint M1). If `A` is continuous on
the open interval `I` and `u`, `v` solve `x' = A(t) x + f(t)` on `I` and agree at `t₀ ∈ I`, then
they agree on `I`. -/
theorem eqOn_of_hasDerivAt_linearODE {I : Set ℝ} (hI : IsOpen I) (hIc : I.OrdConnected)
    {A : ℝ → E →L[ℝ] E} {f : ℝ → E} (hA : ContinuousOn A I)
    {u v : ℝ → E} {t₀ : ℝ} (ht₀ : t₀ ∈ I)
    (hu : ∀ t ∈ I, HasDerivAt u (A t (u t) + f t) t)
    (hv : ∀ t ∈ I, HasDerivAt v (A t (v t) + f t) t)
    (h₀ : u t₀ = v t₀) :
    EqOn u v I := by
  intro t ht
  obtain ⟨a, b, h₀', ht', hs⟩ := exists_compact_subinterval hI hIc ht₀ ht
  exact linear_eqOn_Icc (Ioo_subset_Icc_self h₀') (hA.mono hs)
    (fun s h ↦ (hu s (hs h)).hasDerivWithinAt)
    (fun s h ↦ (hv s (hs h)).hasDerivWithinAt) h₀ (Ioo_subset_Icc_self ht')

/-- On a short interval, the Picard–Lindelöf radius can absorb any initial value. -/
private theorem linear_exists_short [CompleteSpace E] {a b t₀ : ℝ} (ht₀ : t₀ ∈ Icc a b)
    {A : ℝ → E →L[ℝ] E} {f : ℝ → E} (hA : ContinuousOn A (Icc a b))
    (hf : ContinuousOn f (Icc a b)) {K F : ℝ≥0}
    (hK : ∀ t ∈ Icc a b, ‖A t‖ ≤ (K : ℝ)) (hF : ∀ t ∈ Icc a b, ‖f t‖ ≤ (F : ℝ))
    (hlen : ((K : ℝ) + 1) * (b - a) ≤ 1) (x : E) :
    ∃ u : ℝ → E, u t₀ = x ∧
      ∀ t ∈ Icc a b, HasDerivWithinAt u (A t (u t) + f t) (Icc a b) t := by
  let R : ℝ≥0 := K * ‖x‖₊ + F
  let L : ℝ≥0 := (K + 1) * R
  have hp : IsPicardLindelof (fun t y ↦ A t y + f t) ⟨t₀, ht₀⟩ x R 0 L K := by
    constructor
    · exact fun t ht ↦ (affine_lipschitz (f t) (hK t ht)).lipschitzOnWith
    · exact fun y _ ↦ (hA.clm_apply continuousOn_const).add hf
    · intro t ht y hy
      have hy' : ‖y‖ ≤ ‖x‖ + (R : ℝ) := by
        calc
          ‖y‖ = ‖(y - x) + x‖ := by rw [sub_add_cancel]
          _ ≤ ‖y - x‖ + ‖x‖ := norm_add_le _ _
          _ ≤ ‖x‖ + (R : ℝ) := by
            rw [add_comm ‖x‖]
            exact add_le_add_left (mem_closedBall_iff_norm.mp hy) _
      calc
        ‖A t y + f t‖ ≤ ‖A t y‖ + ‖f t‖ := norm_add_le _ _
        _ ≤ (K : ℝ) * (‖x‖ + (R : ℝ)) + (F : ℝ) :=
          add_le_add ((A t).le_opNorm y |>.trans
            (mul_le_mul (hK t ht) hy' (norm_nonneg y) K.coe_nonneg)) (hF t ht)
        _ = (L : ℝ) := by
          change (K : ℝ) * (‖x‖ + (R : ℝ)) + (F : ℝ) = ((K : ℝ) + 1) * (R : ℝ)
          dsimp [R]
          ring
    · change (((K : ℝ) + 1) * (R : ℝ)) * max (b - t₀) (t₀ - a) ≤ (R : ℝ) - 0
      rw [sub_zero, mul_right_comm]
      calc
        _ ≤ (((K : ℝ) + 1) * (b - a)) * (R : ℝ) := by
          gcongr
          exact max_le (sub_le_sub_left ht₀.1 _) (sub_le_sub_right ht₀.2 _)
        _ ≤ (R : ℝ) := by simpa using mul_le_mul_of_nonneg_right hlen R.coe_nonneg
  exact hp.exists_eq_forall_mem_Icc_hasDerivWithinAt₀

/-- Solutions on adjacent compact intervals glue when their junction values agree. -/
private theorem linear_glue {a c b : ℝ} (hac : a ≤ c) (hcb : c ≤ b)
    {A : ℝ → E →L[ℝ] E} {f u v : ℝ → E}
    (hu : ∀ t ∈ Icc a c, HasDerivWithinAt u (A t (u t) + f t) (Icc a c) t)
    (hv : ∀ t ∈ Icc c b, HasDerivWithinAt v (A t (v t) + f t) (Icc c b) t)
    (hc : u c = v c) :
    ∃ w, EqOn w u (Icc a c) ∧ EqOn w v (Icc c b) ∧
      ∀ t ∈ Icc a b, HasDerivWithinAt w (A t (w t) + f t) (Icc a b) t := by
  let w (t : ℝ) := if t < c then u t else v t
  have hlu : EqOn w u (Icc a c) := by
    intro t ht
    rcases ht.2.lt_or_eq with h | rfl
    · simp [w, h]
    · simpa [w] using hc.symm
  have hlv : EqOn w v (Icc c b) := fun t ht ↦ ite_eq_right (not_lt_of_ge ht.1)
  have hdu (t : ℝ) (ht : t ∈ Icc a c) :
      HasDerivWithinAt w (A t (w t) + f t) (Icc a c) t :=
    hlu ht ▸ (hu t ht).congr_of_mem (fun _ h ↦ hlu h) ht
  have hdv (t : ℝ) (ht : t ∈ Icc c b) :
      HasDerivWithinAt w (A t (w t) + f t) (Icc c b) t :=
    hlv ht ▸ (hv t ht).congr_of_mem (fun _ h ↦ hlv h) ht
  refine ⟨w, hlu, hlv, fun t ht ↦ ?_⟩
  rcases lt_trichotomy t c with h | rfl | h
  · apply (hdu t ⟨ht.1, h.le⟩).mono_of_mem_nhdsWithin
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds h)]
      with s hs hsc
    exact ⟨hs.1, hsc.le⟩
  · rw [← Icc_union_Icc_eq_Icc hac hcb]
    exact (hdu t ⟨hac, le_rfl⟩).union (hdv t ⟨le_rfl, hcb⟩)
  · apply (hdv t ⟨h.le, ht.2⟩).mono_of_mem_nhdsWithin
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds h)]
      with s hs hcs
    exact ⟨hcs.le, hs.2⟩

/-- Bisecting a compact interval reduces its initial value problem to short intervals. -/
private theorem linear_exists_of_length [CompleteSpace E] {A : ℝ → E →L[ℝ] E}
    {f : ℝ → E} {K F : ℝ≥0} (n : ℕ) {a b t₀ : ℝ} (ht₀ : t₀ ∈ Icc a b)
    (hA : ContinuousOn A (Icc a b)) (hf : ContinuousOn f (Icc a b))
    (hK : ∀ t ∈ Icc a b, ‖A t‖ ≤ (K : ℝ)) (hF : ∀ t ∈ Icc a b, ‖f t‖ ≤ (F : ℝ))
    (hlen : ((K : ℝ) + 1) * (b - a) ≤ (2 : ℝ) ^ n) (x : E) :
    ∃ u : ℝ → E, u t₀ = x ∧
      ∀ t ∈ Icc a b, HasDerivWithinAt u (A t (u t) + f t) (Icc a b) t := by
  induction n generalizing a b t₀ x with
  | zero => exact linear_exists_short ht₀ hA hf hK hF (by simpa using hlen) x
  | succ n ih =>
    let c := (a + b) / 2
    have hab := ht₀.1.trans ht₀.2
    have hac : a ≤ c := by dsimp [c]; linarith
    have hcb : c ≤ b := by dsimp [c]; linarith
    have hleft : Icc a c ⊆ Icc a b := Icc_subset_Icc_right hcb
    have hright : Icc c b ⊆ Icc a b := Icc_subset_Icc_left hac
    have hl : ((K : ℝ) + 1) * (c - a) ≤ (2 : ℝ) ^ n := by
      rw [pow_succ] at hlen
      dsimp [c]
      linarith only [hlen]
    have hr : ((K : ℝ) + 1) * (b - c) ≤ (2 : ℝ) ^ n := by
      rw [pow_succ] at hlen
      dsimp [c]
      linarith only [hlen]
    have exLeft (t : ℝ) (ht : t ∈ Icc a c) (y : E) :=
      ih ht (hA.mono hleft) (hf.mono hleft)
        (fun s hs ↦ hK s (hleft hs)) (fun s hs ↦ hF s (hleft hs)) hl y
    have exRight (t : ℝ) (ht : t ∈ Icc c b) (y : E) :=
      ih ht (hA.mono hright) (hf.mono hright)
        (fun s hs ↦ hK s (hright hs)) (fun s hs ↦ hF s (hright hs)) hr y
    by_cases h : t₀ ≤ c
    · obtain ⟨u, hu₀, hu⟩ := exLeft t₀ ⟨ht₀.1, h⟩ x
      obtain ⟨v, hvc, hv⟩ := exRight c ⟨le_rfl, hcb⟩ (u c)
      obtain ⟨w, hwu, _, hw⟩ := linear_glue hac hcb hu hv hvc.symm
      exact ⟨w, (hwu ⟨ht₀.1, h⟩).trans hu₀, hw⟩
    · have hct := le_of_not_ge h
      obtain ⟨v, hv₀, hv⟩ := exRight t₀ ⟨hct, ht₀.2⟩ x
      obtain ⟨u, huc, hu⟩ := exLeft c ⟨hac, le_rfl⟩ (v c)
      obtain ⟨w, _, hwv, hw⟩ := linear_glue hac hcb hu hv huc
      exact ⟨w, (hwv ⟨hct, ht₀.2⟩).trans hv₀, hw⟩

/-- Boundedness on compact intervals supplies a finite bisection depth. -/
private theorem linear_exists_Icc [CompleteSpace E] {a b t₀ : ℝ} (ht₀ : t₀ ∈ Icc a b)
    {A : ℝ → E →L[ℝ] E} {f : ℝ → E} (hA : ContinuousOn A (Icc a b))
    (hf : ContinuousOn f (Icc a b)) (x : E) :
    ∃ u : ℝ → E, u t₀ = x ∧
      ∀ t ∈ Icc a b, HasDerivWithinAt u (A t (u t) + f t) (Icc a b) t := by
  obtain ⟨K, hK⟩ := isCompact_Icc.exists_bound_of_continuousOn hA
  obtain ⟨F, hF⟩ := isCompact_Icc.exists_bound_of_continuousOn hf
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt
    (((K.toNNReal : ℝ) + 1) * (b - a)) (show (1 : ℝ) < 2 by norm_num)
  exact linear_exists_of_length (K := K.toNNReal) (F := F.toNNReal) n ht₀ hA hf
    (fun t ht ↦ (hK t ht).trans (le_max_left _ _))
    (fun t ht ↦ (hF t ht).trans (le_max_left _ _)) hn.le x

/-- **Global existence for linear ODEs on an open interval** (blueprint M1). If `A` and `f` are
continuous on the open interval `I`, then for every `t₀ ∈ I` and `u₀ : E` there is a solution of
`u' = A(t) u + f(t)` on all of `I` with `u(t₀) = u₀`. -/
theorem exists_hasDerivAt_linearODE [CompleteSpace E] {I : Set ℝ} (hI : IsOpen I)
    (hIc : I.OrdConnected) {A : ℝ → E →L[ℝ] E} {f : ℝ → E} (hA : ContinuousOn A I)
    (hf : ContinuousOn f I) {t₀ : ℝ} (ht₀ : t₀ ∈ I) (u₀ : E) :
    ∃ u : ℝ → E, u t₀ = u₀ ∧ ∀ t ∈ I, HasDerivAt u (A t (u t) + f t) t := by
  classical
  have hex (t : I) := exists_compact_subinterval hI hIc ht₀ t.2
  choose a b ht₀' ht' hs using hex
  have hsol (t : I) := linear_exists_Icc (Ioo_subset_Icc_self (ht₀' t))
    (hA.mono (hs t)) (hf.mono (hs t)) u₀
  choose v hv₀ hv using hsol
  have hagree (s t : I) : EqOn (v s) (v t) (Icc (a s) (b s) ∩ Icc (a t) (b t)) := by
    have hbase : t₀ ∈ Icc (a s) (b s) ∩ Icc (a t) (b t) :=
      ⟨Ioo_subset_Icc_self (ht₀' s), Ioo_subset_Icc_self (ht₀' t)⟩
    have hl : Icc (max (a s) (a t)) (min (b s) (b t)) ⊆ Icc (a s) (b s) := by
      rw [← Icc_inter_Icc]
      exact inter_subset_left
    have hr : Icc (max (a s) (a t)) (min (b s) (b t)) ⊆ Icc (a t) (b t) := by
      rw [← Icc_inter_Icc]
      exact inter_subset_right
    rw [Icc_inter_Icc] at hbase ⊢
    exact linear_eqOn_Icc hbase (hA.mono (hl.trans (hs s)))
      (fun r h ↦ (hv s r (hl h)).mono hl) (fun r h ↦ (hv t r (hr h)).mono hr)
      ((hv₀ s).trans (hv₀ t).symm)
  let u (t : ℝ) := if ht : t ∈ I then v ⟨t, ht⟩ t else u₀
  refine ⟨u, by simpa [u, ht₀] using hv₀ ⟨t₀, ht₀⟩, fun t ht ↦ ?_⟩
  let s : I := ⟨t, ht⟩
  have heq : u =ᶠ[𝓝 t] v s := by
    filter_upwards [Icc_mem_nhds (ht' s).1 (ht' s).2] with r hr
    have hrI := hs s hr
    rw [show u r = v ⟨r, hrI⟩ r from dite_eq_left hrI]
    exact hagree ⟨r, hrI⟩ s ⟨Ioo_subset_Icc_self (ht' ⟨r, hrI⟩), hr⟩
  rw [heq.eq_of_nhds]
  exact ((hv s t (Ioo_subset_Icc_self (ht' s))).hasDerivAt
    (Icc_mem_nhds (ht' s).1 (ht' s).2)).congr_of_eventuallyEq heq
