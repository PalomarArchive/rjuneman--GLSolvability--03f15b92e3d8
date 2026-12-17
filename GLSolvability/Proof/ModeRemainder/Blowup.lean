/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GLSolvability.Proof.ModeRemainder.FiniteDirichlet

/-!
# Blow-up sequences for the uniform estimate

The setting of the contradiction argument for Proposition 5.6 of the paper (blueprint D5–D9): disc
solutions (D2) normalized so that `|φₙ/(iW)| ≤ 1`, with data `‖Gₙ‖_** → 0`. D5–D8 show that such a
sequence cannot keep a point where `|φₙ/(iW)| ≥ 1/2`; D9 derives the uniform estimate.

## Main definitions

* `GLSolvability.IsBlowupSeq`

## Main results

* `GLSolvability.IsBlowupSeq.comp_strictMono`: subsequences of blow-up sequences are blow-up
  sequences.
* `GLSolvability.IsBlowupSeq.norm_le_one`: `|φₙ| ≤ 1` on `B_{Rₙ}` (including the origin, by
  continuity), the bound E6 needs in D5, D7 and D8.
-/

@[expose] public section

open Set Filter Topology Metric

namespace GLSolvability

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

/-- A normalized blow-up sequence (blueprint D5–D9): `φₙ` solves the finite-mode Dirichlet problem
(D2) on `B_{Rₙ}` (`Rₙ > 1`, `Nₙ ≥ 3`) for continuous data `Gₙ` with `‖Gₙ‖_** < ∞`, satisfies
`|φₙ/(iW)| ≤ 1` on `B_{Rₙ}`, and `‖Gₙ‖_** → 0`. -/
structure IsBlowupSeq (w : ℝ → ℝ) (R : ℕ → ℝ) (N : ℕ → ℕ) (G φ : ℕ → ℝ² → ℂ) : Prop where
  /-- The radii exceed `1`. -/
  one_lt : ∀ n, 1 < R n
  /-- At least the modes `3`. -/
  three_le : ∀ n, 3 ≤ N n
  /-- The data are continuous. -/
  continuous : ∀ n, Continuous (G n)
  /-- The data have finite `‖·‖_**`. -/
  ne_top : ∀ n, normStarStar w (G n) ≠ ⊤
  /-- Each `φₙ` solves the finite-mode Dirichlet problem. -/
  disc : ∀ n, IsDiscSolution w (R n) (N n) (G n) (φ n)
  /-- The normalization `|φₙ/(iW)| ≤ 1` on `B_{Rₙ}`. -/
  le_one : ∀ n, ∀ x ∈ ball (0 : ℝ²) (R n), ‖psi w (φ n) x‖ ≤ 1
  /-- The data tend to `0` in `‖·‖_**`. -/
  tendsto : Tendsto (fun n ↦ (normStarStar w (G n)).toReal) atTop (𝓝 0)

variable {w : ℝ → ℝ} {R : ℕ → ℝ} {N : ℕ → ℕ} {G φ : ℕ → ℝ² → ℂ}

/-- A subsequence of a blow-up sequence is a blow-up sequence. -/
theorem IsBlowupSeq.comp_strictMono (h : IsBlowupSeq w R N G φ) {σ : ℕ → ℕ}
    (hσ : StrictMono σ) :
    IsBlowupSeq w (fun n ↦ R (σ n)) (fun n ↦ N (σ n)) (fun n ↦ G (σ n)) (fun n ↦ φ (σ n)) where
  one_lt n := h.one_lt (σ n)
  three_le n := h.three_le (σ n)
  continuous n := h.continuous (σ n)
  ne_top n := h.ne_top (σ n)
  disc n := h.disc (σ n)
  le_one n := h.le_one (σ n)
  tendsto := h.tendsto.comp hσ.tendsto_atTop

/-- In a blow-up sequence, `|φₙ| ≤ 1` on `B_{Rₙ}`: off the origin `|φₙ| = |W| |φₙ/(iW)|` with
`|W| ≤ 1`, and at the origin by continuity. -/
theorem IsBlowupSeq.norm_le_one (hw : IsVortexProfile w) (h : IsBlowupSeq w R N G φ) (n : ℕ) :
    ∀ x ∈ ball (0 : ℝ²) (R n), ‖φ n x‖ ≤ 1 := by
  obtain ⟨-, h2, -⟩ := h.disc n
  have hne : ∀ x ∈ ball (0 : ℝ²) (R n), x ≠ 0 → ‖φ n x‖ ≤ 1 := by
    intro x hx hx0
    have hIW : Complex.I * vortex w x ≠ 0 :=
      mul_ne_zero Complex.I_ne_zero (hw.vortex_ne_zero hx0)
    have he : φ n x = (Complex.I * vortex w x) * psi w (φ n) x := by
      rw [psi, mul_div_cancel₀ _ hIW]
    rw [he, norm_mul, norm_mul, Complex.norm_I, one_mul, hw.norm_vortex_eq hx0]
    have h1 := hw.lt_one (norm_pos_iff.2 hx0)
    have h0 := hw.pos (norm_pos_iff.2 hx0)
    have h3 := h.le_one n x hx
    nlinarith [norm_nonneg (psi w (φ n) x)]
  intro x hx
  by_cases hx0 : x = 0
  · subst hx0
    have hc : ContinuousAt (φ n) 0 := (h2 0 hx).continuousAt
    refine le_of_tendsto (hc.tendsto.mono_left (nhdsWithin_le_nhds (s := {0}ᶜ))).norm ?_
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (isOpen_ball.mem_nhds hx)] with y hy
      hyb
    exact hne y hyb hy
  · exact hne x hx hx0

end GLSolvability
