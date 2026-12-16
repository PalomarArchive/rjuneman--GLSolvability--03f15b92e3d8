/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GLSolvability.Infra.Profile.ProfileODE
public import Mathlib.Analysis.ODE.ExistUnique

/-!
# The truncated profile equation

Node V3 of `BLUEPRINT.md`, first part. The shooting argument (V4) only looks at solutions of the
profile equation (1.3) while `|w| ≤ 2`. Replacing the nonlinearity `(1 − x²) x` by
`g(x) = (1 − c(x)²) x`, where `c(x) = max (−2) (min 2 x)` clamps `x` to `[−2, 2]`, changes
nothing there and makes `g` globally Lipschitz: `g(x) = −3x + 4c(x) − c(x)³`, so `g` is
`11`-Lipschitz. Then solutions of the truncated equation exist on all of `(0, ∞)`
(`Continuation.lean`), with no blow-up alternative to track.

## Main definitions

* `GLSolvability.truncatedNonlinearity`
* `GLSolvability.SolvesTruncatedProfileODE w s`

## Main results

* `GLSolvability.lipschitzWith_truncatedNonlinearity`
* `GLSolvability.SolvesTruncatedProfileODE.solvesProfileODE`,
  `GLSolvability.SolvesProfileODE.solvesTruncatedProfileODE`: the two equations agree where
  `|w| ≤ 2`
* `GLSolvability.truncatedProfileField`: the equation as a first-order system for `(w, w')`,
  globally Lipschitz in the state for `r ≥ a > 0`
* `GLSolvability.eqOn_of_solvesTruncatedProfileODE`: uniqueness for the initial value problem at
  any `r₀ > 0`
-/

@[expose] public section

open Set Filter Topology

namespace GLSolvability

/-- The truncated nonlinearity `g(x) = (1 − c(x)²) x`, with `c(x) = max (−2) (min 2 x)`. It equals
`(1 − x²) x` for `|x| ≤ 2` and `−3x` for `|x| ≥ 2`. -/
noncomputable def truncatedNonlinearity (x : ℝ) : ℝ := (1 - max (-2) (min 2 x) ^ 2) * x

/-- The truncated nonlinearity agrees with `(1 − x²) x` for `|x| ≤ 2`. -/
theorem truncatedNonlinearity_of_abs_le {x : ℝ} (hx : |x| ≤ 2) :
    truncatedNonlinearity x = (1 - x ^ 2) * x := by
  obtain ⟨hl, hu⟩ := abs_le.mp hx
  rw [truncatedNonlinearity, min_eq_right hu, max_eq_right hl]

/-- The truncated nonlinearity is odd. -/
theorem truncatedNonlinearity_neg (x : ℝ) :
    truncatedNonlinearity (-x) = -truncatedNonlinearity x := by
  by_cases hx : |x| ≤ 2
  · rw [truncatedNonlinearity_of_abs_le hx, truncatedNonlinearity_of_abs_le (by simpa using hx)]
    ring
  · have hg (y : ℝ) (hy : ¬ |y| ≤ 2) : truncatedNonlinearity y = -3 * y := by
      rw [abs_le, not_and_or, not_le, not_le] at hy
      rcases hy with hl | hu
      · rw [truncatedNonlinearity, min_eq_right (by linarith), max_eq_left hl.le]
        ring
      · rw [truncatedNonlinearity, min_eq_left hu.le, max_eq_right (by norm_num)]
        ring
    rw [hg x hx, hg (-x) (by simpa using hx)]
    ring

private theorem truncatedNonlinearity_eq (x : ℝ) :
    truncatedNonlinearity x = -3 * x + (4 * max (-2) (min 2 x) - max (-2) (min 2 x) ^ 3) := by
  unfold truncatedNonlinearity
  have h : (4 - max (-2) (min 2 x) ^ 2) * (x - max (-2) (min 2 x)) = 0 := by
    rcases le_total x 2 with h1 | h1 <;> rcases le_total (-2) x with h2 | h2
    · rw [min_eq_right h1, max_eq_right h2]; ring
    · rw [min_eq_right h1, max_eq_left (by linarith)]; ring
    · rw [min_eq_left h1, max_eq_right (by norm_num)]; ring
    · linarith
  linear_combination h

/-- The truncated nonlinearity is `11`-Lipschitz. -/
theorem lipschitzWith_truncatedNonlinearity : LipschitzWith 11 truncatedNonlinearity := by
  set c : ℝ → ℝ := fun x ↦ max (-2) (min 2 x) with hc
  have hcL : LipschitzWith 1 c := (LipschitzWith.id.const_min 2).const_max (-2)
  have hcM : MapsTo c univ (Icc (-2) 2) := fun x _ ↦
    ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩
  have hh : LipschitzOnWith 8 (fun t : ℝ ↦ 4 * t - t ^ 3) (Icc (-2) 2) := by
    apply Convex.lipschitzOnWith_of_nnnorm_deriv_le (fun x _ ↦ by fun_prop) _ (convex_Icc _ _)
    intro x hx
    have hd : deriv (fun t : ℝ ↦ 4 * t - t ^ 3) x = 4 - 3 * x ^ 2 := by
      have := ((hasDerivAt_id x).const_mul 4).sub (hasDerivAt_pow 3 x)
      simp only [id, mul_one, Nat.cast_ofNat] at this
      exact this.deriv
    rw [hd, ← NNReal.coe_le_coe, coe_nnnorm, Real.norm_eq_abs, abs_le]
    obtain ⟨h1, h2⟩ := hx
    constructor <;> push_cast <;> nlinarith
  have hcomp : LipschitzWith 8 (fun x ↦ 4 * c x - c x ^ 3) := by
    have := hh.comp (hcL.lipschitzOnWith (s := univ)) hcM
    rw [lipschitzOnWith_univ] at this
    simpa [Function.comp_def] using this
  have hlin : LipschitzWith 3 (fun x : ℝ ↦ -3 * x) := by
    refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
    rw [Real.dist_eq, Real.dist_eq, ← mul_sub, abs_mul]
    norm_num
  have := hlin.add hcomp
  have h11 : (11 : NNReal) = 3 + 8 := by norm_num
  rw [h11]
  have he : truncatedNonlinearity = fun x ↦ -3 * x + (4 * c x - c x ^ 3) :=
    funext truncatedNonlinearity_eq
  rw [he]; exact this

/-- `w` solves the truncated profile equation on `s`: `w` is `C²` on `s` and
`w'' + w'/r − w/r² + g(w) = 0` at every `r ∈ s`, with `g = truncatedNonlinearity`. Like
`SolvesProfileODE`, it is meant for open sets `s ⊆ (0, ∞)`. -/
def SolvesTruncatedProfileODE (w : ℝ → ℝ) (s : Set ℝ) : Prop :=
  ContDiffOn ℝ 2 w s ∧ ∀ r ∈ s,
    deriv (deriv w) r + (1 / r) * deriv w r - (1 / r ^ 2) * w r + truncatedNonlinearity (w r) = 0

/-- A solution on `s` is a solution on every subset of `s`. -/
theorem SolvesTruncatedProfileODE.mono {w : ℝ → ℝ} {s t : Set ℝ}
    (hw : SolvesTruncatedProfileODE w s) (hts : t ⊆ s) : SolvesTruncatedProfileODE w t :=
  ⟨hw.1.mono hts, fun r hr ↦ hw.2 r (hts hr)⟩

/-- The truncated equation is odd: `−w` solves it whenever `w` does. -/
theorem SolvesTruncatedProfileODE.neg {w : ℝ → ℝ} {s : Set ℝ}
    (hw : SolvesTruncatedProfileODE w s) : SolvesTruncatedProfileODE (fun r ↦ -w r) s := by
  refine ⟨hw.1.neg, fun r hr ↦ ?_⟩
  rw [show deriv (fun r ↦ -w r) = fun r ↦ -deriv w r from deriv.fun_neg',
    deriv.fun_neg, truncatedNonlinearity_neg]
  linear_combination -(hw.2 r hr)

/-- Where `|w| ≤ 2`, a solution of the truncated equation solves the profile equation. -/
theorem SolvesTruncatedProfileODE.solvesProfileODE {w : ℝ → ℝ} {s : Set ℝ}
    (hw : SolvesTruncatedProfileODE w s) (h : ∀ r ∈ s, |w r| ≤ 2) : SolvesProfileODE w s := by
  refine ⟨hw.1, fun r hr ↦ ?_⟩
  simpa only [truncatedNonlinearity_of_abs_le (h r hr)] using hw.2 r hr

/-- Where `|w| ≤ 2`, a solution of the profile equation solves the truncated equation. -/
theorem SolvesProfileODE.solvesTruncatedProfileODE {w : ℝ → ℝ} {s : Set ℝ}
    (hw : SolvesProfileODE w s) (h : ∀ r ∈ s, |w r| ≤ 2) : SolvesTruncatedProfileODE w s := by
  refine ⟨hw.1, fun r hr ↦ ?_⟩
  simpa only [truncatedNonlinearity_of_abs_le (h r hr)] using hw.2 r hr

/-- The zero function solves the truncated equation on every set. -/
theorem solvesTruncatedProfileODE_zero (s : Set ℝ) :
    SolvesTruncatedProfileODE (fun _ ↦ 0) s := by
  refine ⟨contDiffOn_const, fun r _ ↦ ?_⟩
  simp [truncatedNonlinearity]

/-- The truncated equation as a first-order system for `y = (w, w')`:
`F(r, y) = (y₂, −y₂/r + y₁/r² − g(y₁))`. -/
noncomputable def truncatedProfileField (r : ℝ) (y : ℝ × ℝ) : ℝ × ℝ :=
  (y.2, -(1 / r) * y.2 + (1 / r ^ 2) * y.1 - truncatedNonlinearity y.1)

/-- The field vanishes at the origin of the state space. -/
theorem truncatedProfileField_zero (r : ℝ) : truncatedProfileField r 0 = 0 := by
  simp [truncatedProfileField, truncatedNonlinearity]

/-- For `r ≥ a > 0` the field is Lipschitz in the state (sup norm on `ℝ × ℝ`), with constant
`1 + 1/a + 1/a² + 11`. -/
theorem lipschitzWith_truncatedProfileField {a r : ℝ} (ha : 0 < a) (hr : a ≤ r) :
    LipschitzWith (Real.toNNReal (1 + 1 / a + 1 / a ^ 2 + 11)) (truncatedProfileField r) := by
  have hr0 : 0 < r := ha.trans_le hr
  have hInv : 1 / r ≤ 1 / a := one_div_le_one_div_of_le ha hr
  have hSq : 1 / r ^ 2 ≤ 1 / a ^ 2 :=
    one_div_le_one_div_of_le (sq_pos_of_pos ha) (pow_le_pow_left₀ ha.le hr 2)
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  have hfst : |x.1 - y.1| ≤ dist x y := by
    rw [Prod.dist_eq, Real.dist_eq (x.1) (y.1)]
    exact le_max_left _ _
  have hsnd : |x.2 - y.2| ≤ dist x y := by
    rw [Prod.dist_eq, Real.dist_eq (x.2) (y.2)]
    exact le_max_right _ _
  have hg := lipschitzWith_truncatedNonlinearity.dist_le_mul x.1 y.1
  simp only [Real.dist_eq, NNReal.coe_ofNat] at hg
  have hg' := hg.trans (mul_le_mul_of_nonneg_left hfst (by norm_num))
  rw [Real.coe_toNNReal _ (by positivity), Prod.dist_eq]
  refine max_le ?_ ?_
  · change dist x.2 y.2 ≤ _
    rw [Real.dist_eq]
    have hK : 1 ≤ 1 + 1 / a + 1 / a ^ 2 + 11 := by
      linarith [show 0 ≤ 1 / a by positivity, show 0 ≤ 1 / a ^ 2 by positivity]
    exact hsnd.trans (le_mul_of_one_le_left dist_nonneg hK)
  · simp only [truncatedProfileField, Real.dist_eq]
    rw [show -(1 / r) * x.2 + (1 / r ^ 2) * x.1 - truncatedNonlinearity x.1 -
        (-(1 / r) * y.2 + (1 / r ^ 2) * y.1 - truncatedNonlinearity y.1) =
        -(1 / r) * (x.2 - y.2) + (1 / r ^ 2) * (x.1 - y.1) -
          (truncatedNonlinearity x.1 - truncatedNonlinearity y.1) by ring]
    refine (abs_sub _ _).trans ((add_le_add_left (abs_add_le _ _) _).trans ?_)
    rw [abs_mul, abs_mul, abs_neg, abs_of_nonneg (by positivity : 0 ≤ 1 / r),
      abs_of_nonneg (by positivity : 0 ≤ 1 / r ^ 2)]
    have h₁ := mul_le_mul hInv hsnd (abs_nonneg _) (by positivity)
    have h₂ := mul_le_mul hSq hfst (abs_nonneg _) (by positivity)
    nlinarith [dist_nonneg (x := x) (y := y)]

/-- The field is continuous on `(0, ∞) × (ℝ × ℝ)`. -/
theorem continuousOn_truncatedProfileField :
    ContinuousOn (Function.uncurry truncatedProfileField) (Ioi 0 ×ˢ univ) := by
  intro p hp
  have hp0 : 0 < p.1 := hp.1
  have h₁ : ContinuousAt (fun q : ℝ × (ℝ × ℝ) ↦ 1 / q.1) p :=
    continuousAt_const.div continuousAt_fst hp0.ne'
  have h₂ : ContinuousAt (fun q : ℝ × (ℝ × ℝ) ↦ 1 / q.1 ^ 2) p :=
    continuousAt_const.div (continuousAt_fst.pow 2) (pow_ne_zero _ hp0.ne')
  have hf : ContinuousAt (fun q : ℝ × (ℝ × ℝ) ↦ q.2.1) p := by fun_prop
  have hs : ContinuousAt (fun q : ℝ × (ℝ × ℝ) ↦ q.2.2) p := by fun_prop
  have hg := lipschitzWith_truncatedNonlinearity.continuous.continuousAt.comp hf
  exact (hs.prodMk (((h₁.neg.mul hs).add (h₂.mul hf)).sub hg)).continuousWithinAt

/-- A solution of the truncated equation on an open set gives a solution of the first-order
system: `(w, w')' = F(r, (w, w'))`. -/
theorem SolvesTruncatedProfileODE.hasDerivAt_field {w : ℝ → ℝ} {J : Set ℝ} (hJ : IsOpen J)
    (hw : SolvesTruncatedProfileODE w J) {r : ℝ} (hr : r ∈ J) :
    HasDerivAt (fun ρ ↦ (w ρ, deriv w ρ)) (truncatedProfileField r (w r, deriv w r)) r := by
  have hh := hw.1.contDiffAt (hJ.mem_nhds hr)
  have hd : ContDiffAt ℝ 1 (deriv w) r :=
    (hw.1.deriv_of_isOpen hJ (by norm_num)).contDiffAt (hJ.mem_nhds hr)
  have hpair := (hh.differentiableAt (by norm_num)).hasDerivAt.prodMk
    (hd.differentiableAt one_ne_zero).hasDerivAt
  have he : deriv (deriv w) r = (truncatedProfileField r (w r, deriv w r)).2 := by
    dsimp [truncatedProfileField]
    linarith [hw.2 r hr]
  simpa only [he, truncatedProfileField] using hpair

/-- A solution of the first-order system on an open set `J ⊆ (0, ∞)` gives a solution of the
truncated equation, with `w' = y₂`. -/
theorem solvesTruncatedProfileODE_of_hasDerivAt {J : Set ℝ} (hJ : IsOpen J) (hJ0 : J ⊆ Ioi 0)
    {Y : ℝ → ℝ × ℝ} (hY : ∀ r ∈ J, HasDerivAt Y (truncatedProfileField r (Y r)) r) :
    SolvesTruncatedProfileODE (fun r ↦ (Y r).1) J ∧
      EqOn (deriv fun r ↦ (Y r).1) (fun r ↦ (Y r).2) J := by
  have hfst (r) (hr : r ∈ J) : HasDerivAt (fun t ↦ (Y t).1) (Y r).2 r :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt r (hY r hr)
  have hsnd (r) (hr : r ∈ J) :
      HasDerivAt (fun t ↦ (Y t).2) (truncatedProfileField r (Y r)).2 r :=
    (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt r (hY r hr)
  have he : EqOn (deriv fun r ↦ (Y r).1) (fun r ↦ (Y r).2) J :=
    fun r hr ↦ (hfst r hr).deriv
  have hc : ContinuousOn Y J := fun r hr ↦ (hY r hr).continuousAt.continuousWithinAt
  have hfield : ContinuousOn (fun r ↦ truncatedProfileField r (Y r)) J :=
    continuousOn_truncatedProfileField.comp (continuous_id.continuousOn.prodMk hc)
      (fun r hr ↦ ⟨hJ0 hr, mem_univ _⟩)
  have hsmooth : ContDiffOn ℝ 1 (fun r ↦ (Y r).2) J := by
    rw [show (1 : WithTop ℕ∞) = 0 + 1 by rfl, contDiffOn_succ_iff_deriv_of_isOpen hJ]
    refine ⟨fun r hr ↦ (hsnd r hr).differentiableAt.differentiableWithinAt, by simp, ?_⟩
    rw [contDiffOn_zero]
    exact hfield.snd.congr (fun r hr ↦ (hsnd r hr).deriv)
  refine ⟨⟨?_, ?_⟩, he⟩
  · rw [show (2 : WithTop ℕ∞) = 1 + 1 by rfl, contDiffOn_succ_iff_deriv_of_isOpen hJ]
    exact ⟨fun r hr ↦ (hfst r hr).differentiableAt.differentiableWithinAt, by simp,
      hsmooth.congr he⟩
  · intro r hr
    have hev : (deriv fun t ↦ (Y t).1) =ᶠ[𝓝 r] fun t ↦ (Y t).2 :=
      Filter.eventuallyEq_of_mem (hJ.mem_nhds hr) he
    rw [hev.deriv_eq, (hsnd r hr).deriv, he hr]
    simp only [truncatedProfileField]
    ring

/-- **Uniqueness for the truncated equation.** Two solutions on an open interval `J ⊆ (0, ∞)` with
the same value and derivative at one point `r₀ ∈ J` agree on `J`. -/
theorem eqOn_of_solvesTruncatedProfileODE {J : Set ℝ} (hJ : IsOpen J) (hJc : J.OrdConnected)
    (hJ0 : J ⊆ Ioi 0) {w₁ w₂ : ℝ → ℝ} (hw₁ : SolvesTruncatedProfileODE w₁ J)
    (hw₂ : SolvesTruncatedProfileODE w₂ J) {r₀ : ℝ} (hr₀ : r₀ ∈ J) (h0 : w₁ r₀ = w₂ r₀)
    (h1 : deriv w₁ r₀ = deriv w₂ r₀) : EqOn w₁ w₂ J := by
  intro r hr
  have hm : min r₀ r ∈ J := min_rec' (· ∈ J) hr₀ hr
  have hM : max r₀ r ∈ J := max_rec' (· ∈ J) hr₀ hr
  obtain ⟨c, _, hc, hcs⟩ := mem_nhds_iff_exists_Ioo_subset.mp (hJ.mem_nhds hm)
  obtain ⟨_, d, hd, hds⟩ := mem_nhds_iff_exists_Ioo_subset.mp (hJ.mem_nhds hM)
  let a := (max c 0 + min r₀ r) / 2
  let b := (max r₀ r + d) / 2
  have hca : max c 0 < min r₀ r := max_lt hc.1 (hJ0 hm)
  have ha : 0 < a := by
    dsimp [a]
    linarith [le_max_right c (0 : ℝ), show 0 < min r₀ r from hJ0 hm]
  have ham : a < min r₀ r := by dsimp [a]; linarith
  have hMb : max r₀ r < b := by dsimp [b]; linarith [hd.2]
  have haj : a ∈ J := hcs ⟨by dsimp [a]; linarith [le_max_left c (0 : ℝ)], ham.trans hc.2⟩
  have hbj : b ∈ J := hds ⟨hd.1.trans hMb, by dsimp [b]; linarith [hd.2]⟩
  have hs : Ioo a b ⊆ J := Ioo_subset_Icc_self.trans (hJc.out haj hbj)
  have hinit : r₀ ∈ Ioo a b := ⟨ham.trans_le (min_le_left _ _), (le_max_left _ _).trans_lt hMb⟩
  have ht : r ∈ Ioo a b := ⟨ham.trans_le (min_le_right _ _), (le_max_right _ _).trans_lt hMb⟩
  have he := ODE_solution_unique_of_mem_Ioo
    (v := truncatedProfileField) (s := fun _ ↦ univ)
    (fun t ht ↦ (lipschitzWith_truncatedProfileField ha ht.1.le).lipschitzOnWith)
    hinit (fun t ht ↦ ⟨hw₁.hasDerivAt_field hJ (hs ht), mem_univ _⟩)
    (fun t ht ↦ ⟨hw₂.hasDerivAt_field hJ (hs ht), mem_univ _⟩) (Prod.ext h0 h1)
  exact congrArg Prod.fst (he ht)

end GLSolvability
