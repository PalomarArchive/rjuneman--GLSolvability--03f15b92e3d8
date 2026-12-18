# Progress

## Done

- **13 Dec 2026: formalisation started** (orchestrator Claude, Codex workers in tmux panes `%1`
  and `%2`; protocol in `CLAUDE.md`, deleted on 17 Dec 2026, last version in commit `32aec15`).
  - M3, one-dimensional part (`GLSolvability/Preliminaries/Analysis/Calculus/LocalExtr/SecondDeriv.lean`):
    `IsLocalMax.deriv_deriv_nonpos` and `IsLocalMin.deriv_deriv_nonneg`, the necessary
    second-derivative conditions missing from Mathlib. Proved by `%1`; axioms std.
  - V15 (`Proof/Profile/Reflection.lean`): `GLSolvability.reflection_comparison`, the
    Hervé–Hervé reflection comparison, following the blueprint (Wronskian, sign of `β'(T₀)`,
    ratio limit, first crossing). Proved by `%2`; axioms std.
  - Profile API (`Proof/Profile/Basic.lean`): `C²` and differentiability at each `r > 0`,
    continuity of `w'` and `w''` on `(0, ∞)`, (1.3) solved for `w''`, continuity at `0`.
    Proved by `%1`; axioms std.
  - V5 (`Proof/Profile/Bounds.lean`): `IsVortexProfile.abs_lt_one` (`|w| < 1` on `(0, ∞)`),
    with `lt_one` and `neg_one_lt`, by M3 at an interior maximum or minimum. Proved by `%1`;
    axioms std.
  - M17 (`GLSolvability/Preliminaries/Analysis/ODE/SecondOrderLinear.lean`):
    `eqOn_zero_of_secondOrderLinear`, uniqueness for `y'' + p y' + q y = 0` with zero data,
    from `ODE_solution_unique_of_mem_Icc_right`. Proved by `%2`; axioms std.
  - Step 3 of V6 (`Proof/Profile/LogVariable.lean`): `logProfile w t = w (exp t)` and
    `reflect φ T₀ t = -φ (2 T₀ - t)` are `C²` and satisfy the two equations of V15. Proved by
    `%1`; axioms std.
  - **V6 (`Proof/Profile/Positivity.lean`): `IsVortexProfile.pos`, every profile is positive
    on `(0, ∞)`**, the core of Corollary V′. The proof follows the audited blueprint: last zero
    `R₀`, transversality by M17, the reflection comparison V15 in the log variable, and the
    limit `r → ∞`. Proved by `%2`; axioms std, no `sorry` in its dependencies.
  - V14 (`Proof/Profile/TheoremV.lean`): `norm_vortex` (`‖vortex w x‖ = |w ‖x‖|` for `x ≠ 0`),
    `IsVortexProfile.norm_vortex_eq` and `IsVortexProfile.vortex_ne_zero`. Proved by `%1`;
    axioms std.
  - **X5 (`MainTheorems/CorollaryV.lean`): `GLSolvability.corollaryV : CorollaryV`, the first of the
    four frozen statements, proved.** Axioms std. A scratch copy of `Challenge.lean` with
    `import GLSolvability` closes `GLChallenge.IsVortexProfile.pos_and_vortex_ne_zero` by
    `GLSolvability.corollaryV ⟨hw.1, hw.2, hw.3, hw.4, hw.5⟩`; `#print axioms` then shows only
    `propext`, `Classical.choice` and `Quot.sound` (13 Dec 2026).
  - M1, first part (`GLSolvability/Preliminaries/Analysis/ODE/Linear.lean`): for `A : ℝ → E →L[ℝ] E`
    and `f` continuous on an open interval `I` (any Banach space `E`), uniqueness
    (`eqOn_of_hasDerivAt_linearODE`) and global existence on all of `I`
    (`exists_hasDerivAt_linearODE`) for `u' = A u + f`. Proved by `%2`; axioms std.
  - M1, second part (`GLSolvability/Preliminaries/Analysis/ODE/LinearSecondOrder.lean`): global
    existence and uniqueness for `u'' + B u' + C u = f` on an open interval, by reduction to the
    first-order system on `E × E` (`exists_secondOrder_linearODE`,
    `eqOn_of_secondOrder_linearODE`). Proved by `%1`; axioms std.
  - M1, third part (`GLSolvability/Preliminaries/Analysis/ODE/LinearSolutionSpace.lean`): the
    solution space of a homogeneous linear ODE, as a linear solution map
    (`exists_linearMap_linearODE`) and in a basis of initial data (`eqOn_sum_of_linearODE`,
    `eqOn_sum_of_secondOrder_linearODE`). M1 is now complete. Proved by `%1`; axioms std.
  - G1 (`GLSolvability/Preliminaries/Analysis/InnerProductSpace/PlaneRotation.lean`,
    `GLSolvability/Proof/Setup/Vortex.lean`): the rotations `EuclideanSpace.planeRotation t` and
    the reflection `EuclideanSpace.planeReflection` of the plane (linear isometry equivalences),
    and `W(r e^{iθ}) = w(r) e^{iθ}`, `W(R_t x) = e^{it} W(x)`, `W(S x) = conj W(x)`
    (`vortex_polar`, `vortex_planeRotation`, `vortex_planeReflection`). Proved by `%1`; axioms
    std.
  - M9, first part (`GLSolvability/Preliminaries/Analysis/InnerProductSpace/LogPotential.lean`): the
    logarithmic potential `logPotential f` of a bounded measurable `f` supported in a disc is `C¹`
    with gradient `logPotentialGrad f` (`hasGradientAt_logPotential`,
    `continuous_logPotentialGrad`, `contDiff_logPotential`), and both are bounded by `C_a sup |f|`
    on `B_{2a}` (`exists_bound_logPotential`), via the regularised kernels
    `log (|z|² + ε) / 2`. Proved by `%2`; axioms std.
  - M9, second part (`GLSolvability/Preliminaries/Analysis/InnerProductSpace/LogPotentialLaplacian.lean`):
    `∫ log |z| Δφ = 2π φ(0)` for compactly supported `C²` functions
    (`integral_log_norm_mul_laplacian`), hence `∫ N f Δη = ∫ f η`
    (`integral_logPotential_mul_laplacian`). Proved by `%2`; axioms std.
  - M9, third part (`GLSolvability/Preliminaries/Analysis/InnerProductSpace/LogPotentialGradHolder.lean`):
    `∇N f` is `α`-Hölder on `ℝ²` for every `α < 1`, with constant `C_{a,α} sup |f|`
    (`exists_holderWith_logPotentialGrad`). M9 is now complete. Proved by `%1`; axioms std.
  - M11 (`GLSolvability/Preliminaries/Analysis/InnerProductSpace/Harmonic/Weyl.lean`): Weyl's lemma in
    the plane (`exists_harmonicOnNhd_ae_eq_of_integral_mul_laplacian_eq_zero`): a locally
    integrable `u` with `∫ u Δη = 0` for all smooth compactly supported `η` in `Ω` agrees a.e.
    on `Ω` with a smooth harmonic function, by radial mollification and the mean value
    property. Proved by `%2`; axioms std.
  - E7 (`GLSolvability/Proof/Elliptic/Barrier.lean`, Note §7(b)): the exterior-disc boundary
    barrier `boundary_distance_barrier`, `|v(y + tν)| ≤ C(Λ, c₀)(U/s + sF) t`, by comparison
    (M8) on the shrunken disc with the exponential barrier
    `K(1 - exp(p((c₀s)² - |x - z'|²)/s²))` in place of the blueprint's power barrier. Proved by
    `%1`; axioms std.
  - E1 (`GLSolvability/Proof/Elliptic/GradientLaplace.lean`): the interior gradient bound for the
    Poisson equation `gradient_le_of_laplacian`, `|∇u(x)| ≤ C (U/ρ + ρ G)` for `u` `C²` on
    `B(x, ρ)` with `|u| ≤ U`, `|Δu| ≤ G` (M9, M11, M13, then rescaling). Proved by `%2`; axioms
    std.
  - M12, first part (`GLSolvability/Preliminaries/Analysis/InnerProductSpace/Harmonic/CircleMean.lean`):
    the circle mean of a harmonic function on an annulus is `c₁ + c₂ log r`
    (`exists_circleMean_eq_add_mul_log`), and constant if the function is bounded on a punctured
    disc (`exists_circleMean_eq_const_of_bounded`). Proved by `%1`; axioms std.
  - E2 (`GLSolvability/Proof/Elliptic/InteriorGradient.lean`, Note §6 (A3)): the interior gradient
    estimate with drift `interior_gradient_estimate`, `‖∇u(0)‖ ≤ K(F, Λ)(U + G)` for
    `Δu + ∑ⱼ Bⱼ ∂ⱼu + Qu = f` on the unit disc, for `u` valued in any finite-dimensional inner
    product space `F` (E1 componentwise and absorption in a weighted seminorm). Proved by `%2`;
    axioms std.
  - E3 (`GLSolvability/Proof/Elliptic/InteriorGradientScaled.lean`): the scaled form
    `interior_gradient_estimate_scaled`, `‖∇u(x)‖ ≤ K(F, Λ)(U/s + sG)` on `B(x, s)` when
    `s‖Bⱼ‖, s²‖Q‖ ≤ Λ`. Proved by `%2`; axioms std.
  - M12, second part
    (`GLSolvability/Preliminaries/Analysis/InnerProductSpace/Harmonic/RemovablePoint.lean`): a bounded
    harmonic function on a punctured disc agrees there with a harmonic function on the disc
    (`exists_harmonicOnNhd_eqOn_of_bounded`), via radial cutoffs, the constant circle means and
    Weyl's lemma. With it, Green's identity against compactly supported test functions
    (`integral_mul_laplacian_eq_integral_laplacian_mul`,
    `GLSolvability/Preliminaries/Analysis/InnerProductSpace/GreenIdentity.lean`). M12 is now complete.
    Proved by `%1`; axioms std.
  - K3 (`GLSolvability/Proof/ModeSystem/Euler.lean`): the Euler model systems (3.13), (4.12)
    `u'' + (3/r)u' − r⁻² M_k u = 0`; the four basis solutions of the paper (with `r⁻¹ log r` for
    `k = 1`), their independence, and that they span every solution on an open interval in
    `(0, ∞)` (`exists_eqOn_sum_eulerBasis`). Proved by `%1`; axioms std.
  - F2 and F5 (`GLSolvability/Proof/Fourier/Modes.lean`): the angular modes `angularMode q j r`,
    the mode types `ModeType` with `ModeType.sign`, the profiles (1.20), the real coefficients
    `modeCoeff`, `modeZeroCoeff` (1.20), (1.22), and the classes `IsSingleMode`,
    `HasModesAtLeast`, `IsFiniteAngularSum`; real against complex coefficients, the modes of a
    single mode, continuity in `r`, and Fourier uniqueness on each circle (F5). Proved by `%2`;
    axioms std.
  - Cleanup: public Laplacian lemmas
    (`GLSolvability/Preliminaries/Analysis/InnerProductSpace/Laplacian.lean`) replace private copies in
    five files, which now also use the public Green identity (275 lines fewer). By `%1`.
  - M2 (`GLSolvability/Preliminaries/Analysis/ODE/Volterra.lean`): the weighted contraction principle
    with an a-posteriori bound (`exists_fixedPoint_of_weighted_contraction`), linear weighted
    integral equations (`exists_eq_add_integral`) and continuity of their solutions
    (`continuousOn_of_eq_add_integral`). Design audited by a fresh subagent; proved by `%1`
    from the auditor's scratch proofs; axioms std.
  - V1 setup and converse half: `SolvesProfileODE` (`Proof/Profile/ProfileODE.lean`); every
    solution on `(0, ε)` tending to `0` has `w/r → α` and `w' → α`, and two solutions with the
    same `α` agree near `0` (`Proof/Profile/LocalUniqueness.lean`). Design audited; proved by
    `%1`; axioms std.
  - M10 (`GLSolvability/Preliminaries/Analysis/InnerProductSpace/LogPotentialHolder.lean`): the
    logarithmic potential of a bounded, compactly supported density that is Hölder on a ball
    is `C²` there with `Δ N f = f` (Gilbarg–Trudinger Lemma 4.2 in 2D), by a cutoff of the
    gradient kernel and a uniform Cauchy estimate; no Schauder theory. Design audited; proved
    by `%2`; axioms std. The helper `integrableOn_closedBall_smul_comp_sub` in
    `LogPotential.lean` is now public.
  - V1 Lemma B (`GLSolvability/Preliminaries/Analysis/Calculus/ParametricIntegral.lean`): averages
    along rays `σ ↦ ∫₀¹ φ(u) F(σu) du` preserve `C^n` on open star-shaped sets
    (`contDiffOn_integral_mul_comp_mul`; Mathlib has no parametric `ContDiff` lemma). By `%1`.
  - V1 existence (`Proof/Profile/LocalRegular.lean`): for `|α| ≤ A` the profile equation has a
    solution `w = r a(r²)` near `0` with `a` smooth, `a(0) = α`, `a'(0) = −α/8`, bounds uniform
    in `α` and Lipschitz dependence on `α` (`exists_regular_local_solution`), by the weighted
    contraction of M2 and Lemma B. By `%2`; axioms std. **V1 is proved.**
  - V2 (`Proof/Profile/Symmetry.lean`): the profile equation is odd; near `0` the solution with
    `w/r → 0` is `0` and the one with `w/r → −α` is minus the one with `α`. By `%1`.
  - V8 (`Proof/Profile/Origin.lean`): every profile is `w = r a(r²)` near `0` with `a` smooth,
    `a(0) = α > 0` (sign from V6), `a'(0) = −α/8`; expansions of `w, w', w''` and
    `w'/w = 1/r − r/4 + O(r³)`. By `%1`, from the auditor's scratch proofs.
  - V3 part 1 (`Proof/Profile/Truncated.lean`): the profile equation with the nonlinearity
    truncated outside `|w| ≤ 2` (11-Lipschitz), its first-order field (Lipschitz for `r ≥ a > 0`)
    and uniqueness on open intervals of `(0, ∞)`. By `%1`.
  - V3 global existence (`GLSolvability/Preliminaries/Analysis/ODE/GlobalExistence.lean`): a field on
    `[t₀, ∞) × E`, continuous, `K`-Lipschitz in the state with `‖F t 0‖ ≤ M`, has a solution on
    all of `[t₀, ∞)` (weighted contraction of M2). By `%2`.
  - V3 shooting family (`Proof/Profile/Continuation.lean`, `exists_shootingFamily`): for every `α`
    the solution `W α` of the truncated equation on `(0, ∞)` with `W α (r)/r → α`; uniqueness,
    `W 0 = 0`, `W (−α) = −W α`, uniform bounds near `0`, continuous dependence on `α`. By `%2`.
    **V3 is proved.** Design change for the author's review: V3 truncates the nonlinearity
    outside `|w| ≤ 2` instead of using maximal intervals (V4 only needs `0 < w ≤ 1`).
  - V16 (`Proof/Profile/Bootstrap.lean`, new node): a `C²` solution of (1.3) on an open set
    of positive radii is `C^∞` there, and `w'''` is given by differentiating the equation;
    vortex profiles are `C^∞` on `(0, ∞)`. Used by V7, V10, V12. By `%1`.
  - V10 (`Proof/Profile/Smooth.lean`): the vortex `W` is `C^∞` on `ℝ²` (near `0` it is
    `a(|x|²)(x₁ + ix₂)` by V8) and solves `ΔW + (1 − |W|²)W = 0` on all of `ℝ²` (polar Laplacian
    off `0`, continuity at `0`). By `%1`, from the auditor's scratch proofs.
  - V4 part 1 (`Proof/Profile/ShootingBounds.lean`): comparison lemmas for (1.3) while
    `0 < w < 1` (`αr − αr³/8 ≤ w ≤ αr`, `rw' ≤ w`), slopes `≥ 2` reach `1` before `r = 1`,
    slopes `≤ 1/6` turn before `r = 3`, the first critical point has `w'' < 0` and `T > 1`, the
    first time `w = 1` has `w' > 0`, increasing solutions below `1` tend to `1`. By `%1`, from
    the auditor's scratch proofs.
  - V4 part 2 (`Proof/Profile/Shooting.lean`, `exists_isVortexProfile`): there is a vortex profile
    with `0 < w < 1` and `w' > 0`. The slopes that turn below `1` and those that overshoot `1`
    form disjoint open sets (continuous dependence, V3), both nonempty, so some slope does
    neither, and its solution increases to `1`. By `%2`, from the auditor's scratch proofs.
    **V4 is proved**; with V11 (uniqueness) it gives Theorem V (V13).
  - E6 part 1: `tendsto_integral_smul_fderiv_of_tendstoLocallyUniformlyOn`
    (`GLSolvability/Preliminaries/Analysis/Calculus/Rademacher/WeakLimitOperator.lean`, M15 for
    `F`-valued maps against an operator weight) and `Proof/Elliptic/CompactnessAux.lean` (the
    weak form of a classical solution, Lipschitz bounds from gradient bounds on a thickening,
    eventual gradient and Lipschitz bounds on compacts from E3). By `%1`.
  - E6 part 2 (`Proof/Elliptic/Compactness.lean`, `elliptic_compactness`): solutions on an
    exhaustion with locally bounded data and locally uniformly convergent Hölder coefficients have
    a subsequence converging locally uniformly to a `C²` solution of the limit equation (M14, the
    weak form and the vector M15, then E4). By `%2`, from the auditor's scratch proofs. The
    subsequence lemma `TendstoLocallyUniformlyOn.comp_strictMono` went to
    `GLSolvability/Preliminaries/Topology/UniformSpace/LocallyUniformConvergence.lean`. **E6 is proved.**
  - V7 (`Proof/Profile/Monotone.lean`, autonomous batch 1): every profile has `w' > 0` on
    `(0, ∞)` and is strictly increasing on `[0, ∞)`. At the first zero `T` of `w'`, `w''(T) < 0`
    (V4's first-critical-point lemma), so `w(T)² < 1 − 1/T²`; an interior minimum `r₂ > T`
    before `w` returns towards `1` has `w(r₂)² ≥ 1 − 1/r₂²`, a contradiction. By `%1`, from the
    auditor's scratch proof.
  - F1 (`Proof/Fourier/Reduction.lean`, autonomous batch 1): off the origin,
    `L[iWψ] = iW (Δψ + 2(w'/w)∂_rψ + 2ir⁻²∂_θψ − 2iw²ψ₂)` for `ψ ∈ C²`, the same for
    `ψ = φ/(iW)`, `Lφ = h ⟺ reducedOp … ψ = h/(iW)`, the real form (5.4)–(5.5) and the polar form
    of the reduced operator. New definitions `radialDeriv`, `angularDeriv`, `reducedOp β γ`.
    Proof by a polar product rule for `Δ` and V10's `ΔW`. By `%1`, from the auditor's scratch
    proofs.
  - E5 (autonomous batch 1): removable origin for `L`. If `φ` is `C²` and bounded on a punctured
    disc, `h` Hölder and `Lφ = h` off `0`, then `φ` with a suitable value at `0` is `C²` with
    `Lφ = h` on the disc (`Proof/Elliptic/RemovableOrigin.lean`, local and global forms). Weak
    Poisson + M12 give a `C¹` extension solving the equation weakly across `0`
    (`GLSolvability/Preliminaries/Analysis/InnerProductSpace/RemovablePoisson.lean`, a Mathlib
    candidate); E4 makes it classical. By `%2`, from the auditor's scratch proofs.
  - V9 (`Proof/Profile/Infinity.lean`, autonomous batch 1): for every profile, on `[R, ∞)`,
    `w = 1 − 1/(2r²) + O(r⁻⁴)`, `w = 1 − 1/(2r²) − 9/(8r⁴) + O(r⁻⁶)`, `w' = r⁻³ + O(r⁻⁵)` and
    `w'' = −3r⁻⁴ + O(r⁻⁶)`. A barrier lemma for `u'' + u'/r − c u` with `c ≥ 1`
    (`abs_le_div_pow_of_massive`, from M7) applied to `1 − w` and its corrections, then a
    monotonicity argument for `r w'`. By `%2`, from the auditor's scratch proofs.
  - V11 (`Proof/Profile/Uniqueness.lean`, autonomous batch 2): two profiles agree on `[0, ∞)`.
    With `aᵢ = wᵢ'/wᵢ`, `F = r(a₁ − a₂)(w₁² − w₂²)` has
    `F' = r(w₁² − w₂²)² + r(a₁ − a₂)²(w₁² + w₂²) ≥ 0` and tends to `0` at both ends (V8, V9),
    so `F ≡ 0` and `w₁² = w₂²`. By `%1`, from the auditor's scratch proof.
  - V13 (`Proof/Profile/ExistsUnique.lean`, autonomous batch 2): Theorem V,
    `isVortexProfile_exists_unique`, from V4 (existence) and V11 (uniqueness). Glue, written
    by the orchestrator.
  - **X4 (`MainTheorems/TheoremV.lean`): `GLSolvability.theoremV : TheoremV`, the second of the
    four frozen statements, proved.** Axioms std. A scratch copy of `Challenge.lean` with
    `import GLSolvability.MainTheorems.TheoremV` closes `GLChallenge.isVortexProfile_exists_unique`
    from `GLSolvability.theoremV` (converting `IsVortexProfile` field by field); `#print axioms`
    shows only `propext`, `Classical.choice` and `Quot.sound` (14 Dec 2026).
  - V12 (`Proof/Profile/Estimates.lean`, autonomous batch 2): profile bounds used downstream:
    `r w' < w`, `0 < w'/w < 1/r`, `w ≍ min(r, 1)`, `1 − w² ≍ min(1, r⁻²)`, `w'/w` smooth with the
    Riccati equation `(w'/w)' = 1/r² − (w'/w)/r − (1 − w²) − (w'/w)²`, bounds for `w'/w` and
    `(w'/w)'` near `0` and at infinity, and the sharp forms `1 − w² = r⁻² + O(r⁻⁴)`,
    `w'/w = r⁻³ + O(r⁻⁵)`, `(w'/w)' = −3r⁻⁴ + O(r⁻⁶)`. By `%2`, from the auditor's scratch
    proofs.
  - G2 (`Proof/Setup/PartialVortex.lean`, autonomous batch 3): at `x = r e^{iθ}`, `r > 0`,
    `∂₁W = iW(−r⁻¹ sin θ − i(w'/w) cos θ)` and `∂₂W = iW(r⁻¹ cos θ − i(w'/w) sin θ)`, and the
    same for `∂ⱼW/(iW)`. By `%1`, from the auditor's scratch proof.
  - F4 (`Proof/Fourier/Lift.lean`, autonomous batch 3): a solution `u` on an open
    `I ⊆ (0, ∞)` of `u'' + (1/r + 2β)u' − r⁻² M u = f`, `M = [[k², 2σk], [2σk, k² + 2γr²]]`
    (`modeCoupling`), lifts to `modeLift k l u` (`u₁ cos kθ + i u₂ sin kθ`, type 2 swapped;
    `modeZeroLift` for mode 0), which is `C²` with `reducedOp β γ (lift u) = lift f`; for `L`,
    `L(iW · lift u) = iW · lift f`. Plus bounds, continuity and identification of the lift
    with single-mode data, and the Mathlib candidate `contDiffOn_two_of_hasDerivAt`. By
    `%2`, from the auditor's scratch proofs.
  - G4 (`Proof/Setup/Norms.lean`, autonomous batch 3): norm calculus. `psi` is linear; `‖·‖_*`
    and `‖·‖_**` are subadditive and homogeneous under real scalars; pointwise bounds bound
    the norms (`normStar_le_of_bounds`, relative forms `…_le_mul_of_bounds`); and from
    `H = ‖h‖_** < ∞`: `|h| ≤ H` everywhere, `|h₁| ≤ H r⁻²`, `|h₂| ≤ H` on `r ≥ 2`,
    `|h/(iW)| ≤ CH/r` on `0 < r ≤ 2`. By `%1`, from the auditor's scratch proofs.
  - Z1 (`Proof/ModeZero/Real.lean`, autonomous batch 3): mode 0, real part ((2.4)).
    `ψ(r) = ∫₀^r p⁻¹∫₀^s p f` (`p = w²r`) solves `ψ'' + (1/r + 2w'/w)ψ' = f` on `(0, ∞)`, and
    if `|f| ≤ A/r` on `(0, 2]`, `|f| ≤ A/r²` on `[2, ∞)`, then `|ψ| ≤ CAr` on `(0, 1]` and
    `|ψ| ≤ CA(1 + log² r)` on `[1, ∞)`. By `%2`, from the auditor's scratch proof.
  - K1 (`Proof/ModeSystem/Basic.lean`, autonomous batch 4): `IsModeSolution w k σ I f u u'`
    (the mode system (1.23) in M1's first-order form, unfolding to F4's hypothesis); on an
    open interval `I ⊆ (0, ∞)`: global existence, uniqueness, `C²`, a basis of four
    homogeneous solutions, spanning by any four independent ones, the divergence form
    `(p u')' = p f + (w²/r) M u`, extension from subintervals, linearity. By `%1`, from the
    auditor's scratch proof.
  - R1 (`Proof/Annulus/Operators.lean`, autonomous batch 4): the scalar annular operators
    `D_m v = Δv + b·∇v − m w² v` ((5.6), (5.10); `m = 0, 2`) with drift `b = 2(w'/w)x/r`:
    `r|b| < 2`, `|b| ≤ 2/ρ` on `r ≥ ρ`, `|b| ≤ C/r³` on `r ≥ 1`, `−2w² ∈ [−2, 0]`, the
    bridges `Re/Im reducedOp = D₀ψ₁ ∓ …` ((5.4), (5.5)) and the polar form. By `%2`.
  - K2 (`Proof/ModeSystem/Conjugacy.lean`, autonomous batch 4): `J = diag(1, −1)`,
    `J M_{k,−σ} = M_{k,σ} J`, so `Q_{k,−σ}u = f ⇔ Q_{k,σ}(Ju) = Jf` (type 2 ↔ type 1);
    `J` preserves norms and componentwise absolute values. By `%1`.
  - F3 (`Proof/Fourier/ModeODE.lean`, autonomous batch 4): mode equations (1.23)–(1.26). If
    `reducedOp β γ ψ = g` with `ψ` `C²` on the annulus over an open `I ⊆ (0, ∞)`, every mode
    coefficient of `ψ` solves the radial system with sign `l.sign`, drift `1/r + 2β` and
    right-hand side the coefficient of `g` (K1's `IsModeSolution` form for `L`). By `%2`.
  - K6 (`Proof/ModeSystem/Energy.lean`, autonomous batch 4): for `k ≥ 2`, `σ² = 1`, `M_{k,σ}`
    is positive definite, and a homogeneous solution with `w²r u·u' → 0` at `0` and either
    `u(R) = 0` (or `u → 0` at `R⁻` on `(0, R)`) or `w²r u·u' → 0` at `∞` vanishes (energy
    identity in pointwise form: `F = p u·u'` is monotone). By `%1`.
  - T1 (`Proof/ModeOne/Translation.lean`, autonomous batch 4): `z₁₁ = (1/r, −w'/w)` solves
    the type-1 mode-1 system (3.9) on `(0, ∞)` (`IsModeSolution w 1 1`); `z₁₁ = (r⁻¹,
    −r⁻¹ + O(r))` at `0`, `(r⁻¹, −r⁻³ + O(r⁻⁵))` at `∞`, with derivatives; `|z₁₁| ≤ C/r`,
    `|z₁₁'| ≤ C/r²`; `z₂ < 0 < −z₂ < z₁`. By `%1`.
  - K4 (`Proof/ModeSystem/Lagrange.lean`, autonomous batch 4): the Lagrange pairing
    `ω(u, v) = w²r(u·v' − u'·v)` (derivative `p(u·g − f·v)`, constant on homogeneous
    solutions, nondegenerate, bilinear algebra, limits at the ends); for a symplectic basis
    (`ω(z₀, z₁) = ω(z₂, z₃) = −1`, cross pairings `0`) and any antiderivatives `aᵢ' = p f·zᵢ`,
    `a₁z₀ − a₀z₁ + a₃z₂ − a₂z₃` solves `Q u = f`, and every solution is this plus a
    combination of the `zᵢ`; rescaling to a symplectic basis. By `%2`.
  - D4 (`Proof/ModeRemainder/Liouville.lean`, autonomous batch 4): bounded Euler solutions vanish
    for `k ≥ 3`, and a bounded `q ∈ C²(ℝ² \ {0})` with modes `≥ 3` solving the model (5.20)
    (`reducedOp (fun r ↦ r⁻¹) 0 q = 0`) vanishes. By `%1`. Note for D8: the glue from E6's
    operator form to `reducedOp`, and `HasModesAtLeast` under limits, are not yet written.
  - K5 (`Proof/ModeSystem/Positivity.lean`, autonomous batch 4): for `k ≥ 1`, `σ = +1`, a
    homogeneous solution with both components tending to `0` and positive near one end is
    positive on `(0, ∞)`; none decays at both ends while positive near one. By `%1`.
  - E8, part 1 (`Preliminaries/Analysis/ODE/Dirichlet.lean`, autonomous batch 4): the two-point
    problem `c'' + p c' + q c = f`, `c(a) = α`, `c(b) = β` (`p`, `q`, `f` continuous on
    `[a, b]`, `q ≤ 0`, complex values) has exactly one solution continuous on `[a, b]` (M7
    for uniqueness, shooting with M1 for existence). By `%2`. Part 2 (the annulus) next.
  - M18 (`GLSolvability/Mathlib/Analysis/ODE/VariationOfConstants.lean`, new node): variation of
    constants with a projection `P` (the `P`-part integrated from the left, the rest from the
    right), the split kernel in M2's integral-equation form, the step from the integral
    equation back to the ODE, and fundamental matrices from a basis of solutions. Shared by
    T2, T3, H1, H2, V9, Z2, Z3. By `%1`, from the auditor's scratch proofs.
  - E4 (`Proof/Elliptic/Regularity.lean`): a locally Lipschitz weak solution of
    `Δu + ∑ Bⱼ ∂ⱼu + Q u = f` with locally Hölder `B, Q, f` is `C²` and a classical solution.
    Shared pieces: `exists_harmonicOnNhd_eqOn_add_logPotential`
    (`GLSolvability/Preliminaries/Analysis/InnerProductSpace/WeakPoisson.lean`: weak Poisson with a
    bounded right-hand side is harmonic plus a logarithmic potential, for E5 too) and Hölder
    algebra (`GLSolvability/Preliminaries/Topology/MetricSpace/Holder.lean`). By `%2`.
  - M13 (`GLSolvability/Preliminaries/Analysis/InnerProductSpace/Harmonic/Gradient.lean`): the interior
    gradient bound `|∇v(x)| ≤ 2M/ρ` for `v` harmonic on `B(x, ρ)` in `ℝ²` with `|v| ≤ M`
    (`norm_gradient_le_of_harmonicOnNhd`, from Mathlib's Herglotz–Riesz representation on `ℂ`),
    and invariance of the Laplacian and of harmonicity under linear isometry equivalences.
    Proved by `%1`; axioms std.
  - M14 (`GLSolvability/Preliminaries/Topology/UniformSpace/AscoliExhaustion.lean`): a diagonal
    Arzelà–Ascoli theorem on an open set (`exists_tendstoLocallyUniformlyOn_subseq`): eventual
    uniform bounds and Lipschitz constants on each compact give a locally uniformly convergent
    subsequence with a locally Lipschitz limit (no monotone exhaustion needed). Proved by `%1`;
    axioms std.
  - M15 (`GLSolvability/Preliminaries/Analysis/Calculus/Rademacher/WeakLimit.lean`): locally uniform
    limits of functions with locally bounded derivatives are locally Lipschitz and a.e.
    differentiable, and `∫ ∂_w u n · g → ∫ ∂_w v · g` for continuous compactly supported `g`
    (`locallyLipschitzOn_of_tendstoLocallyUniformlyOn`,
    `ae_differentiableAt_of_tendstoLocallyUniformlyOn`,
    `tendsto_integral_fderiv_mul_of_tendstoLocallyUniformlyOn`). Proved by `%1`; axioms std.
  - M7 (`GLSolvability/Preliminaries/Analysis/ODE/MaximumPrinciple.lean`): the one-dimensional weak
    maximum principle `le_max_of_secondOrder_nonneg` and the comparison principle
    `le_of_secondOrder_comparison`, for `u'' + β u' + γ u` with `γ ≤ 0`. Proved by `%1`;
    axioms std.
  - M6 (`GLSolvability/Preliminaries/Analysis/InnerProductSpace/LaplacianPolar.lean`):
    `EuclideanSpace.polar r θ = (r cos θ, r sin θ)`, its norm, the radial and angular
    derivatives, and `laplacian_eq_polar` (`Δu = U_rr + U_r/r + U_θθ/r²`, any real normed
    codomain), via the rotating orthonormal frame. Proved by `%2`; axioms std.
  - M16 (`GLSolvability/Preliminaries/MeasureTheory/Integral/EuclideanPolar.lean`): integrals and
    integrability over `EuclideanSpace ℝ (Fin 2)` in polar coordinates, and the iterated form
    (`EuclideanSpace.integral_comp_polar`, `integrableOn_comp_polar_iff`,
    `integral_eq_integral_polar_iterated`). Proved by `%1`; axioms std.
  - M3, several variables (`GLSolvability/Preliminaries/Analysis/Calculus/LocalExtr/Laplacian.lean`):
    `D²u(x)(v, v) ≤ 0` and `Δu(x) ≤ 0` at a local maximum of a `C²` function (and the minimum
    versions). M3 is now complete. Proved by `%2`; axioms std.
  - M8 (`GLSolvability/Preliminaries/Analysis/InnerProductSpace/MaximumPrinciple.lean`, Note §7(a)):
    the weak maximum principle `le_of_laplacian_add_nonneg` for `Δu + Du(b) + cu ≥ 0` with
    `c ≤ 0` on a bounded open set, and the comparison principle `le_of_laplacian_comparison`.
    Proved by `%2`; axioms std.
  - M4 (`GLSolvability/Preliminaries/Analysis/Fourier/Circle.lean`): for `2π`-periodic functions and
    `fourierCoeffOn` on `[-π, π]`, uniqueness of coefficients (continuous case), coefficients
    of a derivative (`i n f̂ₙ`), and differentiation of coefficients in a parameter. Proved by
    `%1`; axioms std.
  - M5 (`GLSolvability/Preliminaries/Analysis/Fourier/Fejer.lean`): the Fejér kernel `fejerKernel` and
    means `fejerMean`; nonnegativity, mean one, the coefficients `(1 - |n|/(N+1)) ĝₙ` of a
    Fejér mean, and uniform convergence for continuous periodic functions. Proved by `%2`;
    axioms std.
- **13 Dec 2026:** the author approved the batch below, including the namespace change in
  Decision 5. It was committed in three local commits (not pushed).
- **12 Dec 2026: author decisions 1–7 implemented** (see `BLUEPRINT.md` §3).
  1. **`Challenge.lean` frozen.**
     - It is the 27 Nov draft, now approved. It compiles with exactly four `sorry`s, all in
       theorem proofs, and its definitions use only `propext`, `Classical.choice` and `Quot.sound`.
     - The SHA-256 is in `Challenge.lean.sha256` (and `AXIOM_STATUS.md`), and CI checks it.
  2. **Positivity of every profile (V6) proved on paper.**
     - The proof is the reflection argument of Hervé–Hervé, Prop. 3 (also Chen–Elliott–Qi,
       Lemma 5.4), applied at the last zero of `w`. It uses only V5 (`|w| < 1`) and the new node
       V15 (the reflection comparison).
     - Chen–Elliott–Qi's problem (1.2) assumes `u ≥ 0`, but their §5 is sign-free.
     - Two fresh-subagent audits found no critical or major issue, and their suggestions are
       applied. V6 is no longer blocked, so nothing in the blueprint is blocked.
  3. **Errata E-1, E-2 and E-3** are recorded, with derivations, in `ERRATA.md`. Nodes T3, H1 and
     Z6 are unblocked.
  4. **Lemma 3.5** resonance flag dropped. Node T2 explains why (3.12) has no resonance.
  5. **`GLSolvability/Statements/`** holds verbatim copies of the eight definitions and four
     `Prop`-valued statements, one declaration per file, in the namespace `GLSolvability`. The
     library builds.
     - **Change from the proposal, approved by the author on 13 Dec 2026:** the namespace is
       `GLSolvability`, not `GLChallenge`. Lean's auxiliary proof constants are named per module,
       so the comparator can see identical terms only if `Solution.lean` repeats `Challenge.lean`
       verbatim and closes its theorems from the library (`BLUEPRINT.md`, chapter S and X6).
     - A scratch test confirmed that this bridge typechecks for all four theorems.
     - `scripts/check_statements.sh` checks two things:
       - each copy matches `Challenge.lean` (up to namespace and proofs);
       - importing the library leaves `Challenge.lean` exactly unchanged.

       A negative test confirmed that it catches changed copies.
  6. **LaTeX blueprint retired.** `blueprint/` was removed; its last version is in commit
     `1927c87`. `BLUEPRINT.md` is the single source of truth, and `CLAUDE.md` points to it.
  7. **CI** (`.github/workflows/build-project.yml`) now:
     - checks the hash of `Challenge.lean`;
     - fails when `GLSolvability.lean` is out of date;
     - builds the library;
     - compiles `Challenge.lean`;
     - runs `scripts/check_statements.sh`.

  `BLUEPRINT.md` then had 119 nodes, the graph is acyclic, and no node is blocked. `AXIOM_STATUS.md`
  is the per-node ledger. Copies of the cited references are in `refs/`, which is git-ignored.
- **12 Dec 2026: status review.** `BLUEPRINT.md` (dependency map) and `AXIOM_STATUS.md` (ledger)
  were written for the 27 November note.
  - (P) and (A1)–(A4) became nodes to prove.
  - (A1) was replaced by the mode-wise nondegeneracy nodes Z4, T4 and H3.
  - The Fejér route replaced the diagonal cutoffs.

  An independent audit found no critical issue; its findings are fixed (`BLUEPRINT.md` §5).
- **27 Nov 2026: `Challenge.lean`** translates Sections 1–4 of `notes/informal-statements.tex`,
  importing only Mathlib, and uses Mathlib's definitions wherever they exist: `Δ`, `fderiv`,
  `⟪·, ·⟫_ℝ`, `HolderOnWith`, `‖·‖ₑ`.
  - It states Theorem V (`GLChallenge.isVortexProfile_exists_unique`), Corollary V′
    (`GLChallenge.IsVortexProfile.pos_and_vortex_ne_zero`), Theorem A
    (`GLChallenge.exists_solution_of_orthogonal`) and Theorem B (`GLChallenge.exists_solution`).
  - Their only hypothesis is `IsVortexProfile w`.
  - Scratch checks (not committed) proved that `Δ` is `∂₁² + ∂₂²` on `C²` functions, that
    `⟪z, w⟫_ℝ = Re(z w̄)`, and that the definitions agree with the earlier drafts.
- **24–25 Nov 2026:** the first drafts took (P) and (A1)–(A4) as hypotheses; these were removed on
  27 Nov. Real-part orthogonality was approved on 24 Nov. The 97-node LaTeX blueprint of 25–26 Nov
  is retired (see above).

## Batches and later changes (13–18 Dec 2026)

In order.

- **Autonomous batch 1** (13 Dec 2026, under the author's standing authorization; see
  "Autonomous Decisions" below): V7, V9, F1, E5. Designs and stubs written, each audited by a
  fresh subagent. V7, F1, E5, V9 proved (batch 1 complete).
- **Autonomous batch 2** (14 Dec 2026): V11, V12, V13, X4 (Theorem V); all proved and pushed.
- **Autonomous batch 3** (14 Dec 2026): F4, G2, G4, Z1; all proved and pushed.
- **Autonomous batch 4** (14 Dec 2026): K1, R1, K2, F3, K6, T1, K4, D4, K5, E8 part 1; all
  proved and pushed.
- **Autonomous batch 5** (14 Dec 2026): G3, R6, R7, E8 part 2, F8, Z2, Z3; all proved and pushed.
- **Autonomous batch 6** (14–15 Dec 2026): R2, R3, R4, R5, Z4, F6, T3; all proved and pushed.
  Subagents were blocked by a weekly-limit error from about 00:10 to 02:00 UTC on 15 Dec (the
  audits of T2 and Z5 were cut off and later resumed); no node was dispatched without its audit.
- **Autonomous batch 7** (15 Dec 2026): Z5, F7, Z6, Z7, R8, T2, H2, T4, H1, T5, T6, T7, T8, H3;
  all proved and pushed (mode zero and the annulus chapter complete).
- **Autonomous batch 8** (15 Dec 2026): T9, T10, T11, H4–H8, D1–D11 (D11 new), X1–X3, X6; all
  proved and pushed. **Every blueprint node is proved**: `Solution.lean` closes the four theorems
  of `Challenge.lean` (Theorems V, A, B and Corollary V′) with only `propext`, `Classical.choice`
  and `Quot.sound`.
- **Method** (13–15 Dec 2026): two Codex workers driven from tmux (protocol in `CLAUDE.md`, see
  above). Each node was stubbed with exact signatures, proved by a worker in a new file,
  verified (no `sorry`, standard axioms only) and committed on its own.
- **Shared Laplacian lemmas:** use `GLSolvability/Preliminaries/Analysis/InnerProductSpace/Laplacian.lean`
  (support, continuity, translations, reflections, dilations, and
  `fderiv_fderiv_apply_eq_iteratedFDeriv`), `GreenIdentity.lean` and `integrableOn_log_norm_ball`
  (`LogPotential.lean`) instead of new private copies; the old copies were removed on
  13 Dec 2026.
- **Mode vectors** are `EuclideanSpace ℝ (Fin 2)` (Decision 8 in `BLUEPRINT.md`, approved
  13 Dec 2026).
- **Variation of constants:** T2, T3, H1, H2, V9, Z2 and Z3 were proved without M18
  (`VariationOfConstants.lean`), which was removed on 17 Dec 2026.
- `Solution.lean` (node X6) is written and committed: `Challenge.lean` verbatim plus
  `public import GLSolvability`, `isVortexProfile_iff_library`, and one-line bridges from
  `GLSolvability.theoremV`, `corollaryV`, `theoremA`, `theoremB`.
- **CI** compiles `Solution.lean` and checks with `scripts/check_solution.sh` that its theorems
  (four on 15 Dec 2026, five since 16 Dec) depend only on `propext`, `Classical.choice`,
  `Quot.sound`.
- **Cleanup pass** (15 Dec 2026, at the author's request; no statement in `Statements/` or
  `Challenge.lean` changed). CI compiles `Solution.lean` and checks its axioms; the `LAKE_JOBS`
  note is gone (the build lock is the only guard). Shared code:
  - tail and head integrals (`hasDerivAt_integral_Ioi`, `hasDerivAt_integral_Ioc`,
    `ContinuousOn.intervalIntegrable_zero_of_bounded`) in two files under
    `Preliminaries/MeasureTheory/Integral/IntervalIntegral/`, replacing nine private copies;
  - `Proof/ModeSystem/GreenLayers.lean`: the layers and nested layers of T3 and H2, and one
    weighted fixed point for a pair on any set (`exists_fixed_pair`, with the predicate
    `IsWeightedGreen`) for T2, T3, H1 and H2, replacing about 1,000 lines of copies.
  - the column helpers of T3 and H2: `IsVortexProfile.hasDerivAt_mul_sqrt` and
    `hasDerivAt_deriv_mul_sqrt` (`m = w √r`, also used by Z2) in `Profile/Basic.lean`;
    `IsModeSolution.congr_forcing` in `ModeSystem/Basic.lean`; `continuousOn_euclidean_pair` in
    `Fourier/Lift.lean`; the exponential building blocks (`fpow`, `expQ`, …) in
    `ModeOne/InfinityAlgebraic.lean`; `rpow_neg_five_halves`, `rpow_neg_three_halves`,
    `continuousOn_delta` made public in `ModeOne/InfinityColumn.lean`.
  - elementary bounds: the new `Proof/Elementary.lean` (real inequalities such as
    `abs_le_of_abs_sub_le`, `eq_zero_of_abs_mul_le`, `half_le_abs_log`, `rpow_neg_one_half`) and
    the file `Preliminaries/Analysis/InnerProductSpace/PiL2.lean`
    (`EuclideanSpace.norm_le_abs_add_abs`, `abs_apply_le_norm`, `inner_fin_two`,
    `abs_inner_fin_two_le`), replacing about forty private copies in twenty files; the bounds on
    the Lagrange pairing of S1 and H5 (`abs_lagrangePairing_le_comp`, `_norm`) in
    `ModeSystem/Lagrange.lean`.
  - the origin layers computed by antiderivatives (`head_layer_le`, `tail_layer_le`) and
    `zero_euler` in `ModeSystem/OriginGreen.lean`, the gauge coefficients in
    `ModeSystem/OriginGauge.lean`; the combinations of basis columns (`apply_of_eqOn_sum`,
    `eqOn_sub_smul`, `isBigO_apply_of_eqOn_sum`, `isBigO_origin_of_sub`, …) in
    `ModeOne/BasisWeights.lean`; `IsModeSolution.sum` in `ModeSystem/Basic.lean`; the decay
    weight `√s e^{−√2 s}` in `Proof/Elementary.lean`.
  - polar coordinates (`EuclideanSpace.norm_polar_of_pos`, `continuous_polar`,
    `continuous_polar_angle`, `contDiff_polar_radial`, `contDiff_polar_angular`) in the mirror
    `LaplacianPolar.lean`, `planeRotation_neg_polar` in `PlaneRotation.lean`; the frequencies
    `e^{ijθ}` (`frequency`, `norm_frequency`, `fourierCoeffOn_eq_integral_frequency`) and the
    bounds on the mode coefficients (`abs_inv_pi_mul_integral_le`, `norm_modeCoeff_le`,
    `norm_modeCoeff_le_of_circle`) in `Fourier/Modes.lean`; `hasDerivAt_exp_mul_I`,
    `fderiv_vortex_radial`, `fderiv_vortex_angular` in `Profile/Smooth.lean`; `conj_exp_int`,
    `hasDerivAt_exp_int` in `Elliptic/AnnulusDirichlet.lean`; `psi_real_smul_apply` in
    `Setup/Norms.lean`.
  - M15: `locallyLipschitzOn_of_tendstoLocallyUniformlyOn` and
    `ae_differentiableAt_of_tendstoLocallyUniformlyOn` now take values in any (finite-dimensional,
    for the second) real normed space instead of `ℝ`; the vector-valued private copies in
    `WeakLimitOperator.lean` are gone. The real case is unchanged for every caller.
  Proof trimming: 48 mechanical simplifications (`rw … at h; exact h` to `rwa`,
  `simp only … at h; exact h` to `simpa … using h`, `push_cast at h; exact h` to
  `exact_mod_cast`, single-`exact` tactic blocks to terms); one `simpa` that also rewrote the goal
  was kept in its old form.
  Last copies: `EuclideanSpace.exists_polar_of_ne_zero` (PolarRepresentation mirror, a corollary
  of the existing `exists_polar`), `ContinuousOn.continuous_comp_polar` (`Fourier/Modes.lean`) and
  `EuclideanSpace.tendsto_apply_of_tendsto_zero` (PiL2 mirror). Left on purpose: the per-file
  `private abbrev Plane` (a local abbreviation), the `Setting`-relative estimates of
  `ModeOne/Estimates.lean` and `HigherModes/Estimates.lean` (same text over two different
  structures), and helpers whose statements differ (`log_facts`, `continuous_slice` of
  `Fourier/ModeODE.lean`).
- **Nondegeneracy as a fifth target** (16 Dec 2026, at the author's request; Decision 9 in
  `BLUEPRINT.md`). `Challenge.lean` states `GLChallenge.exists_eq_of_linearizedOp_eq_zero`
  (S13): every bounded `φ ∈ C²(ℝ²)` with `L_W[φ] = 0` is `a iW + b ∂_{x₁}W + c ∂_{x₂}W` with
  real `a, b, c`, the inclusion half of (A1) of the note. `Challenge.lean.sha256` is regenerated;
  the frozen copy is `GLSolvability.Nondegeneracy` (`Statements/Nondegeneracy.lean`), checked by
  `scripts/check_statements.sh`. Proof (audited by a fresh subagent before any code):
  - Z8 (`Proof/ModeZero/Kernel.lean`): the bounded kernel in mode `0` is `(a, 0)`. The phase has
    constant flux `w² r z'`, which must vanish since `z = O(r⁻¹)`; the amplitude is a multiple of
    Z5's positive solution, which grows linearly at `∞`. Z2's bridge
    `isModeZeroSolution_of_isModeSolution` and Z4's flux derivative
    (`IsVortexProfile.hasDerivAt_flux_of_isModeZeroSolution`) are now public.
  - X7 (`Proof/Kernel.lean`): `ψ = φ/(iW)` has `O(r⁻¹)`, `O(1)` mode coefficients; H3 kills the
    modes `k ≥ 2`, T4 (and K2 for type 2) gives the mode-`1` kernel, Z8 the mode-`0` kernel;
    G2 identifies them with `Φ = a iW − b ∂_{x₁}W + c ∂_{x₂}W`, and Fourier uniqueness (F5) plus
    density at the origin give `φ = Φ`. New public helpers: `norm_modeZeroCoeff_le_of_circle`,
    `modeCoeff_eq_add_of_slice`, `modeZeroCoeff_eq_add_of_slice`, `modeCoeff_const`,
    `modeZeroCoeff_const`, `IsVortexProfile.mode_one_kernel_two`.
  - X8 (`MainTheorems/Nondegeneracy.lean`): `GLSolvability.nondegeneracy : Nondegeneracy`. Solution.lean
    closes the fifth theorem by a one-line bridge; `check_solution.sh` checks all five (standard
    axioms only). The reverse inclusion (the span lies in the bounded kernel) is not stated.
- **Module system** (16 Dec 2026, at the author's request; Decision 10 in `BLUEPRINT.md`). Every
  `.lean` file, `Challenge.lean`, `Solution.lean` and `Statements/` included, is a Lean module:
  copyright comment, `module`, `public import`s, module docstring, `@[expose] public section`.
  No definition or statement changed; `Challenge.lean.sha256` is regenerated. Four private helpers
  that appear in public definitions became public (`originLayer`, `originGreen`,
  `originGreenDeriv`, `layerSign₂`), `Plane` in `LogPotential.lean` became a local notation, and
  the hypothesis bundles of T8 and H7 became public (`ModeOneSetting`, renamed from `Setting`, and
  `HighModeEstimates.Setting`): a private type in a `variable` binder silently turns the theorems
  using it into `sorry`.
  `GLSolvability.lean` comes from `lake exe mk_all --module`; the statement fingerprint is a module
  whose body `check_statements.sh` appends.
- **Comparator targets** (16 Dec 2026, approved by the author). `lakefile.toml` gained
  `[[lean_lib]]` entries `Challenge` and `Solution`, so the comparator's `lake build Challenge` and
  `lake build Solution` resolve; both build (`Challenge` with its five `sorry` warnings). A bare
  `lake exe mk_all` now also looks for folders `Challenge/` and `Solution/` and fails, so CI and
  `CLAUDE.md` use `mk_all --lib GLSolvability`. The default target is still `GLSolvability`.
  CI builds both targets (`lake build Challenge Solution`, after the library).
- **New `Challenge.lean`** (17 Dec 2026, uploaded by the author). Shorter docstrings without the
  note's numbering, the module docstring's conventions list and section comments removed, and the
  nondegeneracy theorem moved from Section 5 to Section 3 (before the norms). With comments
  removed the code is unchanged apart from that move; `check_statements.sh` and
  `check_solution.sh` pass, and `Challenge.lean.sha256` and `AXIOM_STATUS.md` record the new hash.
  `Solution.lean` was then synced with it (same docstrings and order; it adds only
  `public import GLSolvability`, `isVortexProfile_iff_library` and the five proofs). Its
  statement fingerprint is byte-identical to that of `Challenge.lean`.
- **Repository cleanup** (17 Dec 2026, at the author's request). Removed the template files
  (`CODE_OF_CONDUCT.md`, `CONTRIBUTING.md`, `scripts/customize_template.py`, `scripts/update.sh`,
  the workflows `update.yml` and `create-release.yml`, the issue templates, Dependabot and
  `GLSolvability/Example.lean`), the editor settings folder `.vscode/`, and the publisher's PDF
  `notes/paper.pdf` (the docs cite the DOI and arXiv instead). GitHub Pages is turned off and CI keeps only `contents: read`. M18
  (`VariationOfConstants.lean`), the one library file the five theorems did not use, is removed;
  its last version is in commit `87822eb`. The documents other than `README.md`
  (`AXIOM_STATUS.md`, `BLUEPRINT.md`, `CLAUDE.md`, `ERRATA.md`, `PROGRESS.md`) moved to `notes/`;
  Lean docstrings still name `BLUEPRINT.md` without the folder. `notes/CLAUDE.md`, the
  instructions for AI assistants, was then deleted at the author's request (last version in
  commit `32aec15`).
- **`GLSolvability/Mathlib/` renamed `GLSolvability/Preliminaries/`** (17 Dec 2026, at the
  author's request: these general results are not meant for submission to Mathlib). Modules are now
  `GLSolvability.Preliminaries.*`, and the subfolders still follow Mathlib's layout. Declaration
  names are unchanged (Mathlib-style, e.g. `IsLocalMax.deriv_deriv_nonpos`). The folder's template
  `README.md` now describes its contents.
- **`Infra/` renamed `Proof/`, `Proofs/` renamed `MainTheorems/`** (17 Dec 2026, at the author's
  request). `GLSolvability/Proof/` holds the proof, organised by the sections of the paper, and
  `GLSolvability/MainTheorems/` has the five short files that derive the public statements from it.
  Modules are `GLSolvability.Proof.*` and `GLSolvability.MainTheorems.*`. Declaration names are
  unchanged. With the author's approval, the folder name in the docstrings of five files in
  `Statements/` was updated; their statements are unchanged (`check_statements.sh`).
- **`Proof/HighModes/` renamed `Proof/ModeRemainder/`** (17 Dec 2026, at the author's request), so
  that it is not confused with `Proof/HigherModes/`. `HigherModes/` treats each mode `k ≥ 2` (§4 of
  the paper), and `ModeRemainder/` treats the high-mode remainder all at once (§5).
- **`notes/informal-statements.tex` brought up to date** (17 Dec 2026, with the author's approval).
  It now specifies all five public statements: a new Section 3, "Nondegeneracy", states the
  nondegeneracy theorem as Theorem N, worded as in `Challenge.lean` (an inclusion; the reverse
  inclusion is not stated), and (A1) points to it. The later sections moved from 3–6 to 4–7, and the
  references "Note §3", "Note §5" and "Note §6" in the notes and in the docstrings of 14 Lean files
  were renumbered (docstrings only). The note's hash in `AXIOM_STATUS.md` is updated.
- **Documentation brought up to date** (17 Dec 2026, at the author's request): the status header
  and Decision 7 (the CI steps) in `BLUEPRINT.md`, the verified state in `AXIOM_STATUS.md` for
  the new `Challenge.lean`, the sections of this log, the README's line count of `Challenge.lean`,
  its list of documents, `Proof/Elementary.lean` in the README and in the layout table, and the
  name of the CI step that checks the hash.
- **`ERRATA.md` renamed `ERRATA_AND_DEVIATIONS.md`** (18 Dec 2026, at the author's request). Part 1
  keeps the errata E-1 to E-3, now noting where the proofs of Propositions 3.4 and 4.4 repeat E-1
  and E-2. Part 2 records the choice of `z₂,₁` and `z₂,ₖ` in those proofs as an expository point,
  as the author classified it (the blueprint's node H4 had called it a gap). Parts 3 and 4 record
  where the statements and proofs differ from the paper and from [1, 4, 9, 14]. Earlier entries
  in this log keep the old file name.

## Next

- **Left for the author:** run the external comparator (no comparator tool is installed here).
  `comparator.json` is written (16 Dec 2026, X6), and `lakefile.toml` declares `Challenge` and
  `Solution` as libraries (16 Dec 2026, approved), so `lake build Challenge Solution` builds both;
  CI does so on every change. `lake exe mk_all` needs `--lib GLSolvability` (CI passes it).

## Autonomous Decisions

The author was away from about 13:00 UTC on 13 Dec 2026 and authorized me to approve my own
designs and move from batch to batch, keeping every gate (fresh-subagent audits, full build,
statement check, no `sorry`, standard axioms only) and pushing at the end of each batch. Every
decision the author would normally approve is listed here for review.

- **Batch choice** (batch 1): V7, V9, F1, E5, the four nodes whose dependencies were all proved.
- **V7 redesigned.** The first zero of `w'` has `w'' < 0` by V4's first-critical-point lemma
  (`C²` only), and an interior minimum after it gives the contradiction. Uses V4, V6, V8, M3
  instead of V5, V6, V8, V16, M3. Adds `IsVortexProfile.strictMonoOn`.
- **V9 redesigned and strengthened.** One barrier lemma (`abs_le_div_pow_of_massive`, maximum
  principle M7) applied with `n = 2, 4, 6`, then a monotonicity argument for `r w'`. Uses V5, M7
  instead of V5, M2, M18, M7. The statement adds `w = 1 − 1/(2r²) − 9/(8r⁴) + O(r⁻⁶)` and
  `w'' = −3r⁻⁴ + O(r⁻⁶)`, which T1 needs.
- **F1: new public definitions** `radialDeriv`, `angularDeriv` and `reducedOp β γ`
  (`Δψ + 2β ∂_rψ + 2i r⁻² ∂_θψ − 2iγ ψ₂`), so that F3 can treat general `β`, `γ`; plus the
  version for `ψ = φ/(iW)` and the real and imaginary parts (5.4)–(5.5). After the audit, two
  statements were added: `reducedOp_polar` (polar form, for F3) and `linearizedOp_eq_iff`.
- **E5 redesigned.** Weak Poisson lemma + M12 give a `C¹` extension solving the equation weakly
  across `0`; E4 makes it `C²`. Uses E4, M9, M12, V10 (M10 only through E4). New Mathlib
  candidate `exists_contDiffOn_eqOn_of_laplacian_bounded`. The statement updates `φ` at `0`
  (`Function.update φ 0 c`) and takes E4's form of the Hölder hypothesis. After the audit, a global
  form `linearizedOp_removable_origin_of_locallyHolder` (`LocallyHolder h`, hypotheses on
  `ℝ² \ {0}`, conclusion on `ℝ²`) was added for the six consumers.
- **Batch choice** (batch 2): V11, V12, V13, X4, the nodes unblocked by batch 1. F4 was planned
  for batch 2 and moved to batch 3 to push batch 2 while its audit runs.
- **Batch choice** (batch 3): F4, G2, G4, Z1. (Batch 4): K1, F3, R1, then K2, K6, T1, K4, K5,
  D4, E8 as each became ready. (Batch 5): E8 part 2, Z2, Z3, R6, R7, G3, F8; closed before F6
  finished, to push after a usage-limit pause. (Batch 6): F6, R2–R5, Z4, then the T and H bases.
- **R3, R4, R5 strengthened**: stated for every `v ∈ C²(A) ∩ C(Ā)` (R4, R5: no finite-mode
  hypothesis; R3: none on the inner data), since their proofs are maximum-principle arguments;
  explicit constants (`1`, `π²/3`).
- **F4 designed for a general `reducedOp β γ`** on any open `I ⊆ (0, ∞)`, in M1's ODE form,
  with new definitions `modeCoupling` (blueprint convention 4's `M_{k,σ}`), `angularPower`
  (`e^{ikθ}` without an angle function), `modeLift`, `modeZeroLift`; after the audit, an API
  (bounds, `modeLift_eq_of_polar`, continuity, `psi_iW_mul`) for the six consumers.
- **G4 extended.** Bounds *into* the norms (`normStar_le_of_bounds`, `normStarStar_le_of_bounds`
  and relative forms) and `sub` forms added for the consumers; homogeneity is for real scalars
  only (the norms are not complex-homogeneous).
- **Z1 stated for an abstract right-hand side** `f` with the bounds `‖h‖_**` gives (`A = CH`),
  so Z1 uses V5, V6, V7 and not G4; Z7 combines Z1 with G4.
- **K1 stated on any open interval** `I ⊆ (0, ∞)` (D2 and E8 work on `(0, R)` and annuli), with
  `IsModeSolution` unfolding to F4's hypothesis (so K1 uses F4); mode `0` is `k = 0`. After the
  audit: spanning by any four independent solutions, divergence form, extension.
- **R1 extended** after the audit: the bridges hold at every `x` (no `x ≠ 0`), plus
  `|b| ≤ 2/ρ` on `r ≥ ρ` (for M8, E3, E7) and the polar form of `D_m` (for E8, R2, R4, R5).
- **Blueprint repair** (commit 004374b): the G4 commit had dropped the chapter F heading;
  restored. Node replacement now stops at a rule or chapter heading.
- **F3 proved without M4** (the auditor's route: differentiation under the real integral, since
  M4's complex coefficients need `k ≥ 1`); `C²` of the coefficients moved to K1.
- **K6 in pointwise form** (no integrals): `F = p u·u'` is monotone with limits `0`. Uses K1,
  F4, V6 (not V12). Added a Dirichlet form on `(0, R)` for D3 and `ModeType.sign_sq`.
- **T1 uses V12, F4, K1** (not V8, V9, V10: V12 already carries the asymptotics of `w'/w`);
  added the sign facts and the global envelopes for T4, T5, T8.
- **K4 by an ODE argument, not Cramer's rule:** with K1's spanning, the symplectic
  normalisation gives the two pointwise identities the variation-of-parameters formula needs.
  Antiderivatives are hypotheses (`aᵢ' = p f·zᵢ`), so T7 and H6 choose the endpoints.
- **K5 without `IsVortexProfile`:** the proof uses no property of `w` (`m = w²r² ≥ 0`), so the
  statements live in the `IsModeSolution` namespace; Uses K1, M3, F4.
- **E8 split into two files:** the one-dimensional Dirichlet problem (a Mathlib candidate) and
  the annulus (`Proof/Elliptic/AnnulusDirichlet.lean`, for R1's `annularScalarOp w m`, any
  `m ≥ 0`). The annulus conclusion also gives the radial equation for every angular mode of the
  solution (`IsAnnularModeSolution`), which R2 needs. Uses M1, M7, M8, R1, F2, F4, V12 (M6
  enters through R1's polar form).
- **G2 restated** at `x = polar r θ`, in `fderiv` and `ψ` forms; the `O(r⁻¹)`, `O(r⁻³)` remark is
  left to V12, so G2 uses G1, M6, V10, V14 (not V12).
- **V11 redesigned.** The Picone / Brezis–Oswald integral identity is used in pointwise form
  (`F' ≥ 0` for `F = r(a₁ − a₂)(w₁² − w₂²)`, `F → 0` at both ends): no integrals. Uses V6, V8,
  V9 (V5 dropped after the audit).
- **V12 strengthened.** After the audit (major finding: T1, T3, H2 need sharper asymptotics),
  `exists_sharp_infinity` was added, and `logDeriv_pos`, `logDeriv_lt_inv` and the Riccati
  equation `deriv_logDeriv_eq` were made public for T1 and R1. Uses V6, V7, V8, V9, V16.
- **V13 and X4 written by the orchestrator**, not dispatched: each is a few lines of glue over V4
  and V11 with no design choice, checked by the kernel and by the bridge to `Challenge.lean`;
  no subagent audit (the audit gate applies to dispatched designs). V13 lives in a new file
  `Proof/Profile/ExistsUnique.lean` instead of the committed `TheoremV.lean`.
- **M5 API exposed for F8.** `continuous_fejerKernel`, `periodic_fejerKernel`,
  `fejerKernel_le_of_abs_ge` and `fejerMean_sub` are now public, and `fejerMean_eq_sum` (a Fejér
  mean is the weighted trigonometric polynomial) is new: F8 needs Fejér convergence uniformly over
  a compact family of circles, which the single-function `tendstoUniformly_fejerMean` does not
  give. No statement changed.
- **Shared helpers from the G3 audit.** `EuclideanSpace.exists_polar` (every point is
  `polar ‖x‖ θ`; new file `Preliminaries/Analysis/InnerProductSpace/PolarRepresentation.lean`, replacing
  the private copies in future files) and `LocallyHolder.continuous` (`Proof/Setup/Holder.lean`;
  F6, F7 and F8 need measurability of locally Hölder data).
- **F8 designed as one lemma per property**, each with its weakest hypothesis; the audit found
  `eq_zero_of_hasModesAtLeast` false with continuity at `0` only (non-measurable data have all
  modes `0` in Lean), so it takes `Continuous H`. **G3** gained the two polar pairing identities
  for F7. **R6/R7**: the barrier case is `d < s/2` (the design's `d < s` was off by a factor).
  **E8 part 2** gained `annularScalarOp_sub` and `eqOn_of_isAnnularModeSolution`.
- **Z2 split into two files** (`Origin.lean`: the predicate, scalar calculus, regular solution;
  `OriginSingular.lean`: singular solution and span) with the new interface
  `exists_modeZero_regular_quarter`; added the span lemma `exists_eqOn_add_smul` (Z4 needs it)
  and public helpers (combinations, uniqueness, extension, reduction of order for Z5).
  **Z3** follows the audit's route `z = y/(w√r)`, which removes the first-order term.
- **Tooling.** Heavy Lean commands (`lake build`, `lake env lean`) are serialized by
  `flock .lake/gl-build.lock` and by nothing else; full builds have stayed within memory.
- **Batch 6 statements.** R2–R5 hold for every `C²(A) ∩ C(Ā)` solution with `C = π²/3` (R2, R3)
  and `C = 1` (R4, R5); the audits found all of them true as written. `norm_polar_of_pos` is now
  public as `EuclideanSpace.norm_polar_of_pos` (in `PolarRepresentation.lean`), instead of yet
  another private copy. **F6 split in two** (`LowModes.lean`, `LowModesBounds.lean`; 879 lines of
  audited proof) with three new public helpers (`psi_reflectionConj`,
  `highModeRemainder_eq_sub` for X1, `IsVortexProfile.continuous_psi_polar`); the unused
  hypotheses `hw`, `hr` of the two convolution identities and `hk` of
  `normStarStar_lowModeProjection_le` were dropped (so the first two lost the `IsVortexProfile.`
  prefix). **Z4** takes the audit's simpler maximum argument.
- **T3 proved from its audit** (about 2,900 lines in six files). The support files use the
  namespace `GLSolvability.ModeOneInfinity`, which keeps generic helper names (`layer`, `green`,
  `delta`, …) out of `GLSolvability`. T3's Uses dropped M18 and V9 (unused). The audit found that
  E-1's column needs an extra `−r⁻³` in its second component (`q = −r⁻¹ − 2r⁻³ log r − r⁻³`);
  the stated envelopes are unchanged.
- **T2, T3, Z5, H1, H2, F7 designs** (T3 audited and proved; the others await audit). T2: one
  theorem with the four (3.12)
  columns as perturbations of K3's `eulerBasis 1`, norm envelopes `(r, r|log r|, r³, r⁻¹)` and
  derivative
  envelopes `(1, |log r|, r², r⁻²)` on `(0, δ]`, `δ ≤ 1/2`, plus independence and span. T3: one
  theorem with column `0` exactly T1's `translationSol` and componentwise envelopes at `∞` (the
  two components of the exponential columns differ by `r²`, so a norm bound would lose the
  first), column 1 as corrected by E-1. Z5: positive pair with Wronskian `1` and the envelopes Z6
  needs for `ψ` and `ψ'` on `(0, 1]` and `[1, ∞)`. H1, H2: the analogues of T2, T3 for each
  `k ≥ 2` (type 1; type 2 by K2), with E-2's `|log r|` at `k = 2` written as
  `if k = 2 then |log r| else 1`; my resonance check (in the designs) finds no other change to
  (4.11) or (4.13). F7: the two pairing identities in terms of F2's `modeCoeff` (the `θ`-integral
  of G3's polar forms is `π` times the coefficients), plus one statement per F6 piece.
- **Batch 7 designs.** Z6 and Z7 follow Z1's pattern: Z6 solves (2.5) for an abstract source `f`
  with G4's bounds (`|f| ≤ A/r` on `(0, 2]`, `|f| ≤ A` on `[2, ∞)`), one constant from `w`, and
  also bounds `ψ'`; Z7 is stated in Theorem A's form for data whose `h/(iW)` is radial, the form
  F6 gives for `h⁰`. F7 states the two pairing identities with F2's `modeCoeff` and one lemma per
  F6 piece. **R8** is stated for complex `ψ` with `reducedOp (w'/w) w² ψ = h`, as D6 will use it;
  the angular derivatives `∂_θ vᵢ` are built from E8 with the rotation derivative `rotDeriv` of the
  source and identified mode by mode through E8's uniqueness (the `vᵢ` are only `C²`), with a new
  helper file `Proof/Annulus/AngularDeriv.lean` (24 public lemmas on `rotDeriv` and finite angular
  sums). **For D2:** `IsDiscSolution` should state the finite sum of `psi w φ` on radii that
  include `R` (e.g. `Ioc 0 R`) and of `G/(iW)` on `Ioi 0`, with the same `N` (R8 audit).
- **T2 proved by a different route** (audit): instead of M18's first-order system, the gauge
  `g = α r / w` removes the first-order perturbation exactly, and each column is a fixed point of
  two explicit Green operators near `0`. The Green and gauge files
  (`Proof/ModeSystem/OriginGreen.lean`, `OriginGauge.lean`, namespace `GLSolvability.OriginEuler`)
  are general in `k` for H1; T2 no longer uses M18 (Uses updated). `exists_fixed_pair_on` there
  duplicates T3's private `exists_fixed_pair` on a general set; merging them is left as cleanup.
- **T4 stated generally.** Growth conditions as `Asymptotics.IsBigO` at `𝓝[>] 0` and `atTop`;
  the paper's two consequences ("the regular column is unbounded", "the decaying exponential
  column is not `O(r⁻¹)` at `0`") as general corollaries for T5 to apply: a solution tending to
  `0` at `0⁺` and bounded at `∞` is zero, and one `O(r⁻¹)` at `0` and `O(r⁻²)` at `∞` is zero.
  No use of Pacard–Rivière (A1).
- **H1 proved from its audit**, reusing T2's general Green and gauge files. The non-leading
  directions use weights one power more singular than needed, which are never resonant; the only
  logarithm is erratum E-2's (`k = 2`, column `0`). New shared lemma for H3, D1, D3:
  `HigherModeOrigin.singular_coeffs_eq_zero` (`O(r⁻¹)` at `0` kills columns `0` and `3`). Private
  copies of five T2 helpers remain (cleanup).
- **T5–T8 interfaces.** T5's conclusion is a predicate `IsModeOneBasis w z z'` (solutions, `z 0 =
  translationSol`, independence, upper envelopes with derivatives: norms on `(0, 1/2]`, components
  on `[1/2, ∞)`), so T6–T8 take it as a hypothesis and were audited in parallel with T5. T6
  rescales to a symplectic basis at `r₀ = 1` (`Proof/ModeOne/Symplectic.lean`); T7 fixes the
  antiderivatives of (3.17) (`modeOneCoeff`; K4 already gives Proposition 3.8); T8 estimates the
  particular solution for an abstract forcing with G4's bounds, with and without orthogonality.
  T5's audit closed a gap in the independence step (`z₀`'s own `r⁻³` coefficient).
- **H2 proved from its audit**, with a two-term algebraic ansatz (`p = r^m + a r^{m−2}`,
  `q = −k r^{m−2} + b r^{m−4}`; the one-term ansatz is too weak for the derivative of the second
  component). Its seven files (`Proof/HigherModes/Infinity*.lean`, namespace
  `GLSolvability.HigherModeInfinity`) repeat about 700 lines of T3's private Green machinery
  (`layer`, `green`, `exists_fixed_pair`, `isModeSolution_of_transformed`). **Cleanup to do:** one
  public copy of that machinery in `Proof/ModeSystem/`, used by T2, T3 and H2. Uses corrected to
  M2, K1, V12, T3.
- **T9–T11 through one core.** Both types and both bounds come from one public theorem,
  `IsVortexProfile.exists_modeOne_solution` (`Proof/ModeOne/TypeOne.lean`): a solution with
  `|ψ| ≤ C‖h‖_**` near `0`, Theorem B's bounds at `∞`, and `|ψ| ≤ C‖h‖_**` everywhere under F7's
  pairing condition; type 2 goes through K2 there, so T10 and T11 are about 50 lines each. Also
  public: `normStar_le_of_norm_psi_le` (pointwise bound on `ψ` to `‖φ‖_*`) and `ofReal_mul_toReal`.
- **H4: a gap in the paper's construction.** The paper takes `z₂,ₖ` as H1's second regular
  column, but that column generally has a component along the growing exponential at `∞`; the
  matched basis uses `z 1 = u₁ − μ u₂` (`μ = d₁₂/d₂₂`) to cancel it (and `z 0 = U₀ − ν U₃` to
  cancel the `r^{−k−2}` part at `0`). The statement is unaffected. Independence is proved in the
  `U` basis at `∞`; the coefficient `a₁ = d₁₁ − μ d₂₁` is nonzero by H3. As for T5, H4 concludes
  with a predicate (`IsHighModeBasis w k z z'`), so H5–H7 were audited in parallel with it.
- **H5–H7 and D1, D3 interfaces.** H5–H7 follow T6–T8 for `k ≥ 2`; H6's forcing has G4's
  componentwise bounds at `∞` (`|f₁| ≤ A/r²`, `|f₂| ≤ A`), without which the coefficient `a₀`
  diverges at `k = 2`; H7's near-origin bound is `C A · (1, r|log r|, r)` for `k = 2, 3, ≥ 4`, with
  no orthogonality. D1 is stated for `k ≥ 2` and `σ² = 1` (injectivity for solutions `O(r⁻¹)` at
  `0`, surjectivity with a solution bounded at `0`). D3 adds a barrier form
  (`‖φ‖ ≤ C(R − |x|)` on the open disc) for D7, whose limits live on the open disc.
- **H8 with `k`-general helpers.** `Proof/HigherModes/ModeTwo.lean` also publishes, for D2 and
  X1: G4 bounds for `modeCoeff (psi w h) k l` of any continuous `h`; a particular solution of the
  mode-`k` system (`k ≥ 2`, both types) bounded by `C A` on `(0, ∞)`; additivity of `L` over finite
  sums (`laplacian_finset_sum` is a Mathlib candidate); the lift of a finite sum of mode solutions
  `O(1)` at `0` to `φ ∈ C²(ℝ²)` (F4 and E5); the single-mode solution for any `k ≥ 2`.
- **New node D11** (`Proof/ModeRemainder/Limits.lean`), split off D5, D7 and D10: E6 for `L` (`B = 0`,
  `Q x z = (1 − |W|²) z − 2⟪W, z⟫ W`, smooth), locally uniform convergence of `φ/(iW)` off `0`,
  and modes `≥ m` under locally uniform limits, stated per circle because the `ψₙ` of the
  contradiction argument live on discs. This is the glue noted at D4.
- **D2's predicate** `IsDiscSolution w R N G φ`: continuity on `B̄_R`, `C²` and `Lφ = G` in `B_R`,
  `φ = 0` on `∂B_R`, `ψ` bounded, `ψ` a finite angular sum of modes `3..N` on `(0, R]` (radii up to
  `R`, for R8 in D6), and the data clauses on `G/(iW)`; `R > 0`, no lower bound on `N`. The proof
  reuses H8's helpers and adds the lift sums (`Proof/ModeRemainder/LiftSum.lean`, namespace
  `ModeSum`), and `IsDiscSolution.smul` for D9's normalization. D5–D9 share the structure
  `IsBlowupSeq` (`Proof/ModeRemainder/Blowup.lean`).
- **D5–D10: the contradiction argument for Proposition 5.6.** D5–D9 share `IsBlowupSeq`
  (normalized disc solutions with `|ψₙ| ≤ 1` and `‖Gₙ‖_** → 0`), closed under subsequences. D5
  and D6 are combined into D7's form (`blowup_tendsto_zero_of_tendsto_atTop`), so D9 treats both
  radius cases alike; D8 is stated as `¬ ∀ n, 1/2 ≤ |ψₙ(xₙ)|` for `xₙ → 0` and applied to
  subsequences. D8's glue is public in `Proof/ModeRemainder/Rescaling.lean` (namespace
  `ReducedOpForm`): `reducedOp` in E6's form and under rescaling. D9 takes `Continuous G` and
  `‖G‖_** < ∞` besides `IsDiscSolution`; D10 takes F8's Fejér truncations on discs `B_{j+2}`.
- **X1–X3, X6.** X1 proves, for one profile, the bodies of the frozen `TheoremA` and `TheoremB`;
  `MainTheorems/TheoremA.lean` and `TheoremB.lean` are one line each. `Solution.lean` is
  `Challenge.lean` with `import GLSolvability`, the lemma `isVortexProfile_iff_library` and four
  one-line bridges; its four theorems depend only on `propext`, `Classical.choice`, `Quot.sound`.
  CI compiles `Solution.lean` and checks these axioms (`scripts/check_solution.sh`); the external
  comparator has not been run.

## Remaining `sorry`s

- `Challenge.lean`: `GLChallenge.isVortexProfile_exists_unique` (Theorem V),
  `GLChallenge.IsVortexProfile.pos_and_vortex_ne_zero` (Corollary V′),
  `GLChallenge.exists_solution_of_orthogonal` (Theorem A), `GLChallenge.exists_solution`
  (Theorem B) and `GLChallenge.exists_eq_of_linearizedOp_eq_zero` (nondegeneracy, 16 Dec 2026).
  These are the challenge statements and stay `sorry` by design; `Solution.lean` proves all five
  (standard axioms only).
- The library (`GLSolvability/`) has no `sorry`: only finished modules are committed.
