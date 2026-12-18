/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GLSolvability.Preliminaries.Analysis.InnerProductSpace.MaximumPrinciple
public import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# The exterior-disc boundary barrier

Node E7 of `BLUEPRINT.md` (Note §7(b)). Let `Ω ⊆ ℝ²` be open and let the disc `B(z, a)`, with
`a ≥ c₀ s`, lie outside `Ω` and touch the circle `|x - z| = a` at `y`. Let
`P = Ω ∩ B(z, a + s)` and let `v ∈ C²(P) ∩ C(P̄)` solve `Δv + b·∇v + cv = f` in `P` with `c ≤ 0`,
`v = 0` on `∂Ω ∩ B(z, a + s)`, `|v| ≤ U`, `|f| ≤ F` and `s|b| + s²|c| ≤ Λ`. Then on the inner
normal at `y`, `|v(y + t ν)| ≤ C(Λ, c₀) (U/s + sF) t` for `0 ≤ t < s`, where `ν = (y - z)/a`.

The proof shrinks the disc to `B(z', c₀ s)` with `z' = y + (c₀ s / a)(z - y)`, internally tangent
at `y`, and compares `±v` with the exponential barrier
`K (1 - exp (p * ((c₀ s)² - |x - z'|²) / s²))` on `Ω ∩ B(z', c₀ s + s)` by M8.

## Main results

* `GLSolvability.boundary_distance_barrier`
-/

@[expose] public section

open Metric Set Filter InnerProductSpace
open scoped Laplacian Topology RealInnerProductSpace

namespace GLSolvability

private abbrev Plane := EuclideanSpace ℝ (Fin 2)

private noncomputable def gaussian (o : Plane) (k D : ℝ) (x : Plane) : ℝ :=
  Real.exp (k * (D - ‖x - o‖ ^ 2))

private theorem gaussian_contDiff (o : Plane) (k D : ℝ) : ContDiff ℝ 2 (gaussian o k D) := by
  have h : ContDiff ℝ 2 (fun x : Plane => ‖x - o‖ ^ 2) :=
    (contDiff_id.sub contDiff_const).norm_sq ℝ
  exact (contDiff_const.mul (contDiff_const.sub h)).exp

private theorem gaussian_hasFDerivAt (o : Plane) (k D : ℝ) (x : Plane) :
    HasFDerivAt (gaussian o k D) ((-2 * k * gaussian o k D x) • innerSL ℝ (x - o)) x := by
  have hsub : HasFDerivAt (fun y : Plane => y - o) (ContinuousLinearMap.id ℝ Plane) x :=
    (hasFDerivAt_id x).sub_const o
  have h := (((HasFDerivAt.norm_sq hsub).const_sub D).const_mul k).exp
  unfold gaussian
  refine HasFDerivAt.congr_fderiv h ?_
  apply ContinuousLinearMap.ext
  intro e
  simp
  ring

private theorem gaussian_laplacian (o : Plane) (k D : ℝ) (x : Plane) :
    Δ (gaussian o k D) x = 4 * k * gaussian o k D x * (k * ‖x - o‖ ^ 2 - 1) := by
  let b := EuclideanSpace.basisFun (Fin 2) ℝ
  have hd : fderiv ℝ (gaussian o k D) =
      fun y => (-2 * k * gaussian o k D y) • innerSL ℝ (y - o) :=
    funext fun y => (gaussian_hasFDerivAt o k D y).fderiv
  have hi : HasFDerivAt (fun y : Plane => innerSL ℝ (y - o)) (innerSL ℝ) x :=
    (innerSL ℝ).hasFDerivAt.comp x ((hasFDerivAt_id x).sub_const o)
  have hdd := ((gaussian_hasFDerivAt o k D x).const_mul (-2 * k)).smul hi
  rw [laplacian_eq_iteratedFDeriv_orthonormalBasis _ b]
  simp only [iteratedFDeriv_two_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one, hd]
  have hsnd := hdd.fderiv
  change fderiv ℝ (fun y => (-2 * k * gaussian o k D y) • innerSL ℝ (y - o)) x = _ at hsnd
  simp only [hsnd, add_apply, smul_apply, ContinuousLinearMap.smulRight_apply, smul_eq_mul,
    innerSL_apply_apply]
  have hs : ∑ i, ⟪x - o, b i⟫_ℝ ^ 2 = ‖x - o‖ ^ 2 := b.sum_sq_inner_left _
  rw [← hs]
  simp only [Fin.sum_univ_two]
  have hb (i : Fin 2) : innerSL ℝ (b i) (b i) = 1 := by
    rw [innerSL_apply_apply, b.inner_eq_ite, ite_eq_left rfl]
  simp only [hb]
  change _ = 4 * k * gaussian o k D x * (k * (_ + _) - 1)
  ring

/-- **The exterior-disc boundary barrier** (blueprint E7, Note §7(b)). The constant `C` depends
only on `Λ` and `c₀`. -/
theorem boundary_distance_barrier {Λ c₀ : ℝ} (hΛ : 0 ≤ Λ) (hc₀ : 0 < c₀) :
    ∃ C : ℝ, ∀ (Ω : Set (EuclideanSpace ℝ (Fin 2))) (y z : EuclideanSpace ℝ (Fin 2))
      (a s U F : ℝ) (v c f : EuclideanSpace ℝ (Fin 2) → ℝ)
      (b : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)),
      IsOpen Ω → 0 < s → c₀ * s ≤ a → Disjoint (ball z a) Ω → dist y z = a →
      (∀ x ∈ Ω ∩ ball z (a + s), ContDiffAt ℝ 2 v x) →
      ContinuousOn v (closure (Ω ∩ ball z (a + s))) →
      (∀ x ∈ Ω ∩ ball z (a + s), Δ v x + fderiv ℝ v x (b x) + c x * v x = f x) →
      (∀ x ∈ Ω ∩ ball z (a + s), c x ≤ 0) →
      (∀ x ∈ frontier Ω ∩ ball z (a + s), v x = 0) →
      (∀ x ∈ Ω ∩ ball z (a + s), |v x| ≤ U) →
      (∀ x ∈ Ω ∩ ball z (a + s), |f x| ≤ F) →
      (∀ x ∈ Ω ∩ ball z (a + s), s * ‖b x‖ + s ^ 2 * |c x| ≤ Λ) →
      ∀ t : ℝ, 0 ≤ t → t < s → y + (t / a) • (y - z) ∈ closure (Ω ∩ ball z (a + s)) →
        |v (y + (t / a) • (y - z))| ≤ C * (U / s + s * F) * t := by
  let p := (2 + Λ * (1 + c₀)) / c₀ ^ 2
  have hp : 0 < p := by
    dsimp [p]
    positivity
  let m := Real.exp (-p * (1 + c₀) ^ 2)
  let q := 1 - Real.exp (-p * (1 + 2 * c₀))
  have hm : 0 < m := Real.exp_pos _
  have hq : 0 < q := by
    apply sub_pos.mpr
    rw [← Real.exp_zero, Real.exp_lt_exp]
    exact mul_neg_of_neg_of_pos (neg_neg_of_pos hp) (by positivity)
  let M := q⁻¹ + (4 * p * m)⁻¹
  have hM : 0 ≤ M := by dsimp [M]; positivity
  have hMq : 1 ≤ M * q := by
    dsimp [M]
    rw [add_mul, inv_mul_cancel₀ hq.ne']
    exact le_add_of_nonneg_right (by positivity)
  have hMp : 1 ≤ M * (4 * p * m) := by
    dsimp [M]
    rw [add_mul, inv_mul_cancel₀ (by positivity : 4 * p * m ≠ 0)]
    exact le_add_of_nonneg_left (by positivity)
  refine ⟨M * p * (1 + 2 * c₀), ?_⟩
  intro Ω y z a s U F v c f b hΩ hs ha hdisj hy hv₂ hv hode hc hzero hU hF hb t ht hts hx
  let ρ := c₀ * s
  let R := ρ + s
  have hρ : 0 < ρ := mul_pos hc₀ hs
  have hR : 0 < R := add_pos hρ hs
  have ha₀ : 0 < a := hρ.trans_le ha
  let ν : Plane := (1 / a) • (y - z)
  have hν : ‖ν‖ = 1 := by
    dsimp [ν]
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity), ← dist_eq_norm, hy,
      one_div, inv_mul_cancel₀ ha₀.ne']
  have hνa : a • ν = y - z := by
    dsimp [ν]
    rw [smul_smul, one_div, mul_inv_cancel₀ ha₀.ne', one_smul]
  let o := y - ρ • ν
  have ho : o - z = (a - ρ) • ν := by
    calc
      _ = (y - z) - ρ • ν := by dsimp [o]; abel
      _ = _ := by rw [← hνa, sub_smul]
  have hoz : dist o z = a - ρ := by
    rw [dist_eq_norm, ho, norm_smul, hν, mul_one, Real.norm_eq_abs,
      abs_of_nonneg (sub_nonneg.mpr ha)]
  let P := Ω ∩ ball z (a + s)
  let Q := Ω ∩ ball o R
  have hBalls (r : ℝ) : ball o r ⊆ ball z (r + (a - ρ)) := by
    intro x hx'
    exact (dist_triangle x o z).trans_lt (add_lt_add_of_lt_of_le hx' hoz.le)
  have houter : ball o R ⊆ ball z (a + s) := by
    have hrad : R + (a - ρ) = a + s := by dsimp [R]; ring
    simpa only [hrad] using hBalls R
  have hinner : ball o ρ ⊆ ball z a := by simpa only [add_sub_cancel] using hBalls ρ
  have hQP : Q ⊆ P := fun _ hx' => ⟨hx'.1, houter hx'.2⟩
  have hQopen : IsOpen Q := hΩ.inter isOpen_ball
  have hQb : Bornology.IsBounded Q := isBounded_ball.subset inter_subset_right
  have hcQP : closure Q ⊆ closure P := closure_mono hQP
  have hdist (x : Plane) (hx' : x ∈ closure Q) : ρ ≤ ‖x - o‖ := by
    rw [← dist_eq_norm]
    apply le_of_not_gt
    exact (closure_minimal (show Q ⊆ (ball o ρ)ᶜ from
      fun _ h hball => disjoint_left.mp hdisj (hinner hball) h.1) isOpen_ball.isClosed_compl) hx'
  let X := y + (t / a) • (y - z)
  have hX : ‖X - o‖ = ρ + t := by
    have hsmul : (t / a) • (y - z) = t • ν := by
      simp only [ν, smul_smul, div_eq_mul_inv, one_mul]
    change ‖y + (t / a) • (y - z) - (y - ρ • ν)‖ = ρ + t
    rw [hsmul, show y + t • ν - (y - ρ • ν) = (ρ + t) • ν by rw [add_smul]; abel,
      norm_smul, hν, mul_one, Real.norm_eq_abs, abs_of_nonneg (add_nonneg hρ.le ht)]
  have hXball : X ∈ ball o R := by
    rw [mem_ball, dist_eq_norm, hX]
    exact add_lt_add_right hts _
  have hXQ : X ∈ closure Q := by
    apply mem_closure_iff_frequently.mpr
    exact ((mem_closure_iff_frequently.mp hx).and_eventually
      (isOpen_ball.mem_nhds hXball)).mono fun _ h => ⟨h.1.1, h.2⟩
  obtain ⟨x₀, -, hx₀⟩ := mem_closure_iff.mp hx univ isOpen_univ (mem_univ X)
  have hU₀ := (abs_nonneg _).trans (hU x₀ hx₀)
  have hF₀ := (abs_nonneg _).trans (hF x₀ hx₀)
  have hUc (x : Plane) (hx' : x ∈ closure P) : |v x| ≤ U := by
    have htend := (hv x hx').abs.mono_left (nhdsWithin_mono x (subset_closure (s := P)))
    have : (𝓝[P] x).NeBot := mem_closure_iff_nhdsWithin_neBot.mp hx'
    exact le_of_tendsto htend (eventually_nhdsWithin_iff.mpr (Eventually.of_forall (hU)))
  let k := p / s ^ 2
  let K := M * (U + s ^ 2 * F)
  let g := gaussian o k (ρ ^ 2)
  let ψ : Plane → ℝ := fun x => K - K * g x
  have hk : 0 < k := by dsimp [k]; positivity
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have hkρ : k * ρ ^ 2 = 2 + Λ * (1 + c₀) := by
    dsimp [k, ρ, p]
    field_simp
  have hR' : R = (1 + c₀) * s := by dsimp [R, ρ]; ring
  have hUq : U ≤ K * q := by
    calc
      U ≤ U + s ^ 2 * F := le_add_of_nonneg_right (by positivity)
      _ ≤ (M * q) * (U + s ^ 2 * F) :=
        le_mul_of_one_le_left (by positivity) hMq
      _ = _ := by dsimp [K]; ring
  have hFm : F ≤ 4 * K * k * m := by
    have hprod : 4 * K * k * m = ((M * (4 * p * m)) * (U + s ^ 2 * F)) / s ^ 2 := by
      dsimp [K, k]
      ring
    rw [hprod]
    apply (le_div_iff₀ (by positivity)).mpr
    calc
      F * s ^ 2 ≤ U + s ^ 2 * F := by linarith only [hU₀]
      _ ≤ _ := le_mul_of_one_le_left (add_nonneg hU₀ (by positivity)) hMp
  have hg₂ : ContDiff ℝ 2 g := gaussian_contDiff _ _ _
  have hψ₂ : ContDiff ℝ 2 ψ := contDiff_const.sub (contDiff_const.mul hg₂)
  have hψ₀ (x : Plane) (hx' : x ∈ closure Q) : 0 ≤ ψ x := by
    have hle : g x ≤ 1 := by
      change Real.exp (k * (ρ ^ 2 - ‖x - o‖ ^ 2)) ≤ 1
      rw [← Real.exp_zero, Real.exp_le_exp]
      exact mul_nonpos_of_nonneg_of_nonpos hk.le
        (sub_nonpos.mpr (pow_le_pow_left₀ hρ.le (hdist x hx') 2))
    exact sub_nonneg.mpr (mul_le_of_le_one_right hK hle)
  have hψbd (x : Plane) (hx' : x ∈ frontier Q) : |v x| ≤ ψ x := by
    have hxQ := frontier_subset_closure hx'
    have hxR : x ∈ closedBall o R :=
      closure_minimal (inter_subset_right.trans ball_subset_closedBall) isClosed_closedBall hxQ
    by_cases hball : x ∈ ball o R
    · have hfront : x ∈ frontier Ω := by
        rcases frontier_inter_subset Ω (ball o R) hx' with h | h
        · exact h.1
        · have hbdy : x ∈ frontier (ball o R) := h.2
          rw [frontier_ball o hR.ne', mem_sphere] at hbdy
          exact ((mem_ball.mp hball).ne hbdy).elim
      rw [hzero x ⟨hfront, houter hball⟩, abs_zero]
      exact hψ₀ x hxQ
    · have hxr : ‖x - o‖ = R := by
        rw [← dist_eq_norm]
        exact le_antisymm hxR (le_of_not_gt hball)
      have harg : k * (ρ ^ 2 - R ^ 2) = -p * (1 + 2 * c₀) := by
        dsimp [k, R, ρ]
        field_simp
        ring
      have hψeq : ψ x = K * q := by
        change K - K * Real.exp (k * (ρ ^ 2 - ‖x - o‖ ^ 2)) = K * q
        rw [hxr, harg]
        dsimp [q]
        ring
      exact (hUc x (hcQP hxQ)).trans (hUq.trans_eq hψeq.symm)
  have hb' (x : Plane) (hx' : x ∈ Q) : ‖b x‖ ≤ Λ / s := by
    apply (le_div_iff₀ hs).mpr
    nlinarith only [hb x (hQP hx'), mul_nonneg (sq_nonneg s) (abs_nonneg (c x))]
  have hc' (x : Plane) (hx' : x ∈ Q) : -(Λ / s ^ 2) ≤ c x := by
    have h := (le_div_iff₀ (show 0 < s ^ 2 by positivity)).mpr
      (show |c x| * s ^ 2 ≤ Λ by
        nlinarith only [hb x (hQP hx'), mul_nonneg hs.le (norm_nonneg (b x))])
    exact (neg_le_neg h).trans (neg_abs_le _)
  have hLψ (x : Plane) (hx' : x ∈ Q) :
      Δ ψ x + fderiv ℝ ψ x (b x) + c x * ψ x ≤ -F := by
    have hxR : ‖x - o‖ ≤ R := (show dist x o < R from hx'.2).le
    have hkg : 0 ≤ K * k * g x := mul_nonneg (mul_nonneg hK hk.le) (Real.exp_pos _).le
    have hkr : 2 + Λ * (1 + c₀) ≤ k * ‖x - o‖ ^ 2 := by
      rw [← hkρ]
      exact mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ hρ.le (hdist x (subset_closure hx')) 2) hk.le
    have hinner' : ⟪x - o, b x⟫_ℝ ≤ Λ * (1 + c₀) := by
      calc
        _ ≤ ‖x - o‖ * ‖b x‖ := real_inner_le_norm _ _
        _ ≤ R * (Λ / s) := mul_le_mul hxR (hb' x hx') (norm_nonneg _) hR.le
        _ = _ := by rw [hR']; field_simp
    have hgm : m ≤ g x := by
      apply Real.exp_le_exp.mpr
      have hnorm := pow_le_pow_left₀ (norm_nonneg (x - o)) hxR 2
      have hh := mul_le_mul_of_nonneg_left hnorm hk.le
      have hscale : k * R ^ 2 = p * (1 + c₀) ^ 2 := by rw [hR']; dsimp [k]; field_simp
      rw [hscale] at hh
      nlinarith only [hh, mul_nonneg hk.le (sq_nonneg ρ)]
    have hΔ : Δ ψ x = -(K * (4 * k * g x * (k * ‖x - o‖ ^ 2 - 1))) := by
      have he : ψ = (fun _ => K) - K • g := rfl
      have hscale : ContDiff ℝ 2 (K • g) := contDiff_const.smul hg₂
      rw [he, (contDiffAt_const (c := K)).laplacian_sub hscale.contDiffAt,
        laplacian_const, laplacian_smul K hg₂.contDiffAt]
      change 0 - K * Δ (gaussian o k (ρ ^ 2)) x = _
      rw [gaussian_laplacian, zero_sub]
    have hD : fderiv ℝ ψ x (b x) = 2 * K * k * g x * ⟪x - o, b x⟫_ℝ := by
      have hd := ((gaussian_hasFDerivAt o k (ρ ^ 2) x).const_mul K).const_sub K
      have he : fderiv ℝ ψ x = _ := hd.fderiv
      rw [he]
      simp only [neg_apply, smul_apply, smul_eq_mul, innerSL_apply_apply]
      change _ = 2 * K * k * gaussian o k (ρ ^ 2) x * _
      ring
    rw [hΔ, hD]
    have hcoef : -4 * (k * ‖x - o‖ ^ 2 - 1) + 2 * ⟪x - o, b x⟫_ℝ ≤ -4 := by
      linarith only [hkr, hinner', mul_nonneg hΛ (show 0 ≤ 1 + c₀ by positivity)]
    have hmul := mul_le_mul_of_nonneg_left hcoef hkg
    have hmul' := mul_le_mul_of_nonneg_left hgm (show 0 ≤ 4 * K * k by positivity)
    have hzero' := mul_nonpos_of_nonpos_of_nonneg (hc x (hQP hx')) (hψ₀ x (subset_closure hx'))
    nlinarith only [hmul, hmul', hzero', hFm]
  have hcompare {u : Plane → ℝ} (hu : ContinuousOn u (closure Q))
      (hu₂ : ∀ x ∈ Q, ContDiffAt ℝ 2 u x)
      (hLu : ∀ x ∈ Q, -F ≤ Δ u x + fderiv ℝ u x (b x) + c x * u x)
      (hbd : ∀ x ∈ frontier Q, u x ≤ ψ x) : u X ≤ ψ X :=
    le_of_laplacian_comparison hQopen hQb hb' (fun x hx' => hc x (hQP hx')) hc'
      hu hu₂ hψ₂.continuous.continuousOn (fun _ _ => hψ₂.contDiffAt)
      (fun x hx' => (hLψ x hx').trans (hLu x hx')) hbd X hXQ
  have hplus := hcompare (hv.mono hcQP) (fun x hx' => hv₂ x (hQP hx'))
    (fun x hx' => by rw [hode x (hQP hx')]; exact (abs_le.mp (hF x (hQP hx'))).1)
    (fun x hx' => (le_abs_self _).trans (hψbd x hx'))
  have hminus := hcompare (u := -v) (hv.mono hcQP).neg (fun x hx' => (hv₂ x (hQP hx')).neg)
    (fun x hx' => by
      rw [laplacian_neg, fderiv_neg, Pi.neg_apply, neg_apply, Pi.neg_apply]
      linarith only [hode x (hQP hx'), (abs_le.mp (hF x (hQP hx'))).2])
    (fun x hx' => (neg_le_abs _).trans (hψbd x hx'))
  have hAbs : |v X| ≤ ψ X := abs_le.mpr ⟨neg_le.mp hminus, hplus⟩
  have hn : ψ X ≤ K * k * ((1 + 2 * c₀) * s * t) := by
    have hexp := Real.add_one_le_exp (k * (ρ ^ 2 - (ρ + t) ^ 2))
    have h1 : 1 - g X ≤ k * ((ρ + t) ^ 2 - ρ ^ 2) := by
      change 1 - Real.exp (k * (ρ ^ 2 - ‖X - o‖ ^ 2)) ≤ _
      rw [hX]
      linarith only [hexp]
    have h2 : (ρ + t) ^ 2 - ρ ^ 2 ≤ (1 + 2 * c₀) * s * t := by
      dsimp [ρ]
      nlinarith only [mul_nonneg ht (sub_nonneg.mpr hts.le)]
    calc
      ψ X = K * (1 - g X) := by dsimp [ψ]; ring
      _ ≤ K * (k * ((ρ + t) ^ 2 - ρ ^ 2)) := mul_le_mul_of_nonneg_left h1 hK
      _ ≤ _ := by
        simpa only [mul_assoc] using mul_le_mul_of_nonneg_left h2 (mul_nonneg hK hk.le)
  exact hAbs.trans (hn.trans_eq (by dsimp [K, k]; field_simp))

end GLSolvability
