# Axiom and proof-status ledger

The status ledger for the nodes of `BLUEPRINT.md`. Update it in the same commit as any change to a
node's Lean code. Last full check: **17 Dec 2026**, Lean `v4.33.1`, Mathlib `v4.33.1`.

## Policy

- **Allowed axioms:** `propext`, `Classical.choice`, `Quot.sound` (written "std" below). Nothing
  else may appear in `#print axioms` for any declaration except `sorryAx` on unfinished nodes.
- **Forbidden:** `axiom`, `native_decide`, `@[implemented_by]`, `@[extern]`, `unsafe`, `opaque`
  used to hide content, and `sorry` inside a definition or a statement.
- **Unfinished proofs** use `sorry` and are listed below with status `stated`.
- **Status values:** `stated` (statement in Lean, proof `sorry`), `todo` (no Lean yet),
  `partial` (some of the node's declarations proved), `proved` (all proved, no `sorry`).
- **Assumed results (explicit hypotheses):** **none**. Since the 27 November note, (P) and
  (A1)–(A4) are nodes to prove, not hypotheses. Any future assumed result needs prior author
  approval and gets its own section here.

## Frozen statement record

| File | SHA-256 | State |
|---|---|---|
| `Challenge.lean` | `6c89320fe3700932014874560405736d201bf8b8383201f12dd8f199009ed0f5` | **frozen** by the author, 12 Dec 2026 (BLUEPRINT.md, Decision 1); fifth theorem added at the author's request on 16 Dec 2026 (Decision 9); converted to a Lean module at the author's request on 16 Dec 2026 (Decision 10, header only), hash regenerated; new version uploaded by the author on 17 Dec 2026 (shorter docstrings, nondegeneracy moved to Section 3, no definition or statement changed), hash regenerated; hash in `Challenge.lean.sha256`, checked by CI |
| `notes/informal-statements.tex` | `5ce2f35223b4298dfcccb2587516905f8e6b4ce378312446520eed2526b26bc3` | 27 Nov 2026, author-approved specification; Corollary V′ added by the author on 12 Dec 2026; updated with the author's approval on 17 Dec 2026 (new Section 3 stating the nondegeneracy theorem, Theorem N, as in `Challenge.lean`; later sections renumbered) |
| `notes/paper.pdf` | `19479ecfa19e2b6998888f779face5da1ed56ecdceb4d2b2bbbf10bad078425e` | JFA 289 (2025) 111105, the version the blueprint follows; the publisher's PDF was removed from the repository on 17 Dec 2026 (see doi:10.1016/j.jfa.2025.111105 and arXiv:2410.12646) |

No agent may change the definitions or the theorem statements in `Challenge.lean`, or their
copies in `GLSolvability/Statements/` (namespace `GLSolvability`), nor add hypotheses to them.
CI checks:
- the hash, with `sha256sum --check Challenge.lean.sha256`;
- the copies, with `scripts/check_statements.sh`.

## Verified state

**12 Dec 2026** (Decision 1, `Challenge.lean` frozen):

- `lake env lean Challenge.lean`: compiles, exit 0, exactly four warnings `declaration uses
  'sorry'`, at lines 75, 90, 143 and 155. These are the proofs of Theorem V, Corollary V′,
  Theorem A and Theorem B.
- `#print axioms` (scratch copy of `Challenge.lean`):
  - `LocallyHolder`, `IsVortexProfile`, `vortex`, `linearizedOp`, `psi`, `normStar`,
    `normStarStar` and `SatisfiesOrthogonality` use std only: no definition contains `sorry`.
  - `isVortexProfile_exists_unique`, `exists_solution_of_orthogonal` and `exists_solution` use std
    + `sorryAx`, from their proofs only.
- Scratch checks, not committed:
  - the second summand of `normStar` is `|ψ₁| / (log ‖x‖)²` (`rfl`);
  - `(1 - w r ^ 2) * w r` is `(1 - (w r)²) * w r` (`rfl`);
  - `⟪a, b⟫_ℝ = Re(conj a * b)` on `ℂ`;
  - `x 0` elaborates to `x.ofLp 0`;
  - the zero datum satisfies `LocallyHolder` and `normStarStar = 0`, so the hypotheses of Theorem
    A on `h` are satisfiable.
- `lake build`: builds `GLSolvability`, which contains the empty `GLSolvability/Example.lean`
  (removed on 17 Dec 2026) and the twelve files of `GLSolvability/Statements/`. `#print axioms` on
  each of the twelve `GLSolvability` copies (`LocallyHolder` … `SatisfiesOrthogonality`,
  `TheoremV`, `CorollaryV`, `TheoremA`, `TheoremB`) gives std only.
- `scripts/check_statements.sh` passes:
  - the copies match `Challenge.lean` up to namespace and proofs (32 entries);
  - `Challenge.lean` with `import GLSolvability` is exactly unchanged.

  A negative test (two perturbed copies) failed as it should.
- `lake exe mk_all --check` exits 1 when an import is missing and 0 otherwise; CI no longer masks
  it.
- CI (Decision 7) checks the hash, `mk_all`, the build, `lake env lean Challenge.lean` and the
  statement check.

**16 Dec 2026** (Decision 9): `Challenge.lean` gains `exists_eq_of_linearizedOp_eq_zero`
(nondegeneracy, S13); it compiles with exactly five `sorry` warnings (lines 76, 91, 144, 156,
172), and `scripts/check_statements.sh` compares 33 entries.

**16 Dec 2026** (Decision 10): every `.lean` file is a Lean module. `Challenge.lean` changed only in
its header (`module`, `public import Mathlib`, `@[expose] public section`); it still compiles with
exactly five `sorry` warnings, and `scripts/check_statements.sh` still compares 33 entries.

**17 Dec 2026** (new `Challenge.lean` uploaded by the author: shorter docstrings, nondegeneracy
moved to Section 3, no definition or statement changed): it compiles with exactly five `sorry`
warnings (lines 55, 70, 85, 129, 141); `scripts/check_statements.sh` compares 33 entries;
`scripts/check_solution.sh` reports only `propext`, `Classical.choice` and `Quot.sound` for the five
theorems of `Solution.lean`; the full build, `lake build Challenge Solution` and
`scripts/check_layout.py` pass. CI runs all of these on every change to the Lean code
(`BLUEPRINT.md`, Decision 7).

## Counts

| | Nodes |
|---|---:|
| Total | 127 |
| `stated` (in `Challenge.lean`) | 13 |
| `todo` | 0 |
| `partial` | 0 |
| `blocked` on the author | 0 (V6, Z6, T3 and H1 unblocked on 12 Dec 2026) |
| Proved | 113 (M1, M2, M3, M4, M5, M6, M7, M8, M9, M10, M11, M12, M13, M14, M15, M16, M17, D1, D2, D3, D4, D5, D6, D7, D8, D9, D10, D11, E1, E2, E3, E4, E5, E6, E7, E8, F1, F2, F3, F4, F5, F6, F7, F8, G1, G2, G3, G4, K1, K2, K3, K4, K5, K6, R1, R2, R3, R4, R5, R6, R7, R8, T1, T2, T3, T4, T5, T6, T7, T8, T9, T10, T11, V1, V2, V3, V4, V5, V6, V7, V8, V9, V10, V11, V12, V13, V14, V15, V16, X1, X2, X3, X4, X5, X6, X7, X8, Z1, Z2, Z3, Z4, Z5, Z6, Z7, Z8, H1, H2, H3, H4, H5, H6, H7, H8) |
| Removed | 1 (M18, 17 Dec 2026: unused by the five theorems) |
| Remaining `sorry` in the repository | 5 (`Challenge.lean`, by design) |

## Per-node ledger

Columns: `sorry` says whether the Lean declaration exists with a `sorry` proof (— means not yet
written). Axioms is the `#print axioms` output.

### Chapter S — Frozen statements

| Node | Title | Status | `sorry` | Axioms | Notes |
|---|---|---|---|---|---|
| S1 | `LocallyHolder` (Note §1(v)) | stated | no | std | frozen in `Challenge.lean`; copy in `Statements/` (std) |
| S2 | `IsVortexProfile` (Note Def 2.1, paper (1.3)) | stated | no | std | frozen in `Challenge.lean`; copy in `Statements/` (std) |
| S3 | `vortex` (Note Def 2.2, paper (1.2)) | stated | no | std | frozen in `Challenge.lean`; copy in `Statements/` (std) |
| S4 | `linearizedOp` (paper (1.5)) | stated | no | std | frozen in `Challenge.lean`; copy in `Statements/` (std) |
| S5 | `psi` (paper (1.14)) | stated | no | std | frozen in `Challenge.lean`; copy in `Statements/` (std) |
| S6 | `normStar` (paper (1.15)) | stated | no | std | frozen in `Challenge.lean`; copy in `Statements/` (std) |
| S7 | `normStarStar` (paper (1.16)) | stated | no | std | frozen in `Challenge.lean`; copy in `Statements/` (std) |
| S8 | `SatisfiesOrthogonality` (paper (1.12), real-part form) | stated | no | std | frozen in `Challenge.lean`; copy in `Statements/` (std) |
| S9 | Theorem V statement | stated | yes | std + `sorryAx` | frozen in `Challenge.lean`; copy in `Statements/` (std) |
| S10 | Corollary V′ statement | stated | yes | std + `sorryAx` | frozen in `Challenge.lean`; copy in `Statements/` (std) |
| S11 | Theorem A statement (paper Theorem 1.1) | stated | yes | std + `sorryAx` | frozen in `Challenge.lean`; copy in `Statements/` (std) |
| S12 | Theorem B statement (paper Remark 1.2, plus a bound near the origin) | stated | yes | std + `sorryAx` | frozen in `Challenge.lean`; copy in `Statements/` (std) |
| S13 | Nondegeneracy statement (Note (A1), kernel inclusion) | stated | yes | std + `sorryAx` | 16 Dec 2026, author request (Decision 9); frozen in `Challenge.lean`; copy in `Statements/` (std) |

### Chapter M — General results for `GLSolvability/Preliminaries/`

| Node | Title | Status | `sorry` | Axioms | Notes |
|---|---|---|---|---|---|
| M1 | Linear ODE systems on an open interval | proved | no | std | 13 Dec 2026: `eqOn_of_hasDerivAt_linearODE`, `exists_hasDerivAt_linearODE` (`GLSolvability/Preliminaries/Analysis/ODE/Linear.lean`); `exists_secondOrder_linearODE`, `eqOn_of_secondOrder_linearODE` (`.../ODE/LinearSecondOrder.lean`); `exists_linearMap_linearODE`, `eqOn_sum_of_linearODE`, `eqOn_sum_of_secondOrder_linearODE` (`.../ODE/LinearSolutionSpace.lean`) |
| M2 | Weighted contraction and linear integral equations | proved | no | std | 13 Dec 2026: `exists_fixedPoint_of_weighted_contraction`, `exists_eq_add_integral`, `continuousOn_of_eq_add_integral` (`GLSolvability/Preliminaries/Analysis/ODE/Volterra.lean`); audited |
| M3 | Second-derivative test | proved | no | std | 13 Dec 2026: `IsLocalMax.deriv_deriv_nonpos`, `IsLocalMin.deriv_deriv_nonneg` (`.../LocalExtr/SecondDeriv.lean`); `IsLocalMax.iteratedFDeriv_two_nonpos`, `IsLocalMin.iteratedFDeriv_two_nonneg`, `IsLocalMax.laplacian_nonpos`, `IsLocalMin.laplacian_nonneg` (`.../LocalExtr/Laplacian.lean`) |
| M4 | Fourier coefficients on circles | proved | no | std | 13 Dec 2026: `eq_zero_of_fourierCoeffOn_eq_zero`, `fourierCoeffOn_deriv`, `hasDerivAt_fourierCoeffOn_of_contDiffOn` (`GLSolvability/Preliminaries/Analysis/Fourier/Circle.lean`); (iii) is stated for `C¹` and is applied twice for `C²` |
| M5 | Fejér kernel | proved | no | std | 13 Dec 2026: `fejerKernel`, `fejerMean`, `fejerKernel_nonneg`, `integral_fejerKernel`, `fourierCoeffOn_fejerMean`, `tendstoUniformly_fejerMean` (`GLSolvability/Preliminaries/Analysis/Fourier/Fejer.lean`) |
| M6 | Laplacian in polar coordinates | proved | no | std | 13 Dec 2026: `EuclideanSpace.polar`, `EuclideanSpace.norm_polar`, `hasDerivAt_comp_polar_radial`, `hasDerivAt_comp_polar_angular`, `laplacian_eq_polar` (`GLSolvability/Preliminaries/Analysis/InnerProductSpace/LaplacianPolar.lean`); the product formula for radial × angular functions is left to its users |
| M7 | One-dimensional maximum principle | proved | no | std | 13 Dec 2026: `le_max_of_secondOrder_nonneg`, `le_of_secondOrder_comparison` (`GLSolvability/Preliminaries/Analysis/ODE/MaximumPrinciple.lean`) |
| M8 | Weak maximum principle in ℝ² (Note §7(a)) | proved | no | std | 13 Dec 2026: `le_of_laplacian_add_nonneg`, `le_of_laplacian_comparison` (`GLSolvability/Preliminaries/Analysis/InnerProductSpace/MaximumPrinciple.lean`), for any nontrivial finite-dimensional inner product space |
| M9 | Logarithmic potential of a bounded density | proved | no | std | 13 Dec 2026: `logPotential`, `logPotentialGrad`, `hasGradientAt_logPotential`, `continuous_logPotentialGrad`, `contDiff_logPotential`, `exists_bound_logPotential` (`GLSolvability/Preliminaries/Analysis/InnerProductSpace/LogPotential.lean`); `integral_log_norm_mul_laplacian`, `integral_logPotential_mul_laplacian` (`.../InnerProductSpace/LogPotentialLaplacian.lean`); `exists_holderWith_logPotentialGrad` (`.../InnerProductSpace/LogPotentialGradHolder.lean`) |
| M10 | Logarithmic potential of a Hölder density (Gilbarg–Trudinger Lemma 4.2 in 2D) | proved | no | std | 13 Dec 2026: `contDiffAt_logPotential_of_holderOnWith` (`GLSolvability/Preliminaries/Analysis/InnerProductSpace/LogPotentialHolder.lean`); audited |
| M11 | Weyl's lemma in ℝ² | proved | no | std | 13 Dec 2026: `exists_harmonicOnNhd_ae_eq_of_integral_mul_laplacian_eq_zero` (`GLSolvability/Preliminaries/Analysis/InnerProductSpace/Harmonic/Weyl.lean`) |
| M12 | Removable point for bounded harmonic functions | proved | no | std | 13 Dec 2026: `exists_circleMean_eq_add_mul_log`, `exists_circleMean_eq_const_of_bounded` (`GLSolvability/Preliminaries/Analysis/InnerProductSpace/Harmonic/CircleMean.lean`); `exists_harmonicOnNhd_eqOn_of_bounded` (`.../Harmonic/RemovablePoint.lean`), with Green's identity `integral_mul_laplacian_eq_integral_laplacian_mul` (`.../InnerProductSpace/GreenIdentity.lean`) |
| M13 | Interior gradient bound for harmonic functions | proved | no | std | 13 Dec 2026: `norm_gradient_le_of_harmonicOnNhd` (constant `2`), with `laplacian_comp_linearIsometryEquiv`, `InnerProductSpace.HarmonicAt.comp_linearIsometryEquiv` (`GLSolvability/Preliminaries/Analysis/InnerProductSpace/Harmonic/Gradient.lean`) |
| M14 | Diagonal Arzelà–Ascoli on an exhaustion | proved | no | std | 13 Dec 2026: `exists_tendstoLocallyUniformlyOn_subseq` (`GLSolvability/Preliminaries/Topology/UniformSpace/AscoliExhaustion.lean`) |
| M15 | Weak derivatives of uniform limits (Note §6 (A4) bridge) | proved | no | std | 13 Dec 2026: `locallyLipschitzOn_of_tendstoLocallyUniformlyOn`, `ae_differentiableAt_of_tendstoLocallyUniformlyOn`, `tendsto_integral_fderiv_mul_of_tendstoLocallyUniformlyOn` (`GLSolvability/Preliminaries/Analysis/Calculus/Rademacher/WeakLimit.lean`) |
| M16 | Lebesgue measure on `EuclideanSpace ℝ (Fin 2)` in polar coordinates | proved | no | std | 13 Dec 2026: `EuclideanSpace.integral_comp_polar`, `EuclideanSpace.integrableOn_comp_polar_iff`, `EuclideanSpace.integral_eq_integral_polar_iterated` (`GLSolvability/Preliminaries/MeasureTheory/Integral/EuclideanPolar.lean`) |
| M17 | Uniqueness for second-order linear ODEs | proved | no | std | 13 Dec 2026: `eqOn_zero_of_secondOrderLinear` (`GLSolvability/Preliminaries/Analysis/ODE/SecondOrderLinear.lean`) |
| M18 | Variation of constants with a projection | removed | — | std | 13 Dec 2026: `hasDerivAt_variationOfConstants`, `hasDerivAt_of_eq_add_integral_splitKernel`, the split kernel and `columnsCLM` lemmas (`GLSolvability/Mathlib/Analysis/ODE/VariationOfConstants.lean`); new node, audited. 17 Dec 2026: removed at the author's request, unused by the five theorems (last version in commit `87822eb`) |

### Chapter E — Elliptic toolkit

| Node | Title | Status | `sorry` | Axioms | Notes |
|---|---|---|---|---|---|
| E1 | Gradient bound for the Poisson equation | proved | no | std | 13 Dec 2026: `GLSolvability.gradient_le_of_laplacian` (`GLSolvability/Proof/Elliptic/GradientLaplace.lean`), stated with `|Δu| ≤ G` |
| E2 | Note §6 (A3): interior gradient estimate with drift | proved | no | std | 13 Dec 2026: `GLSolvability.interior_gradient_estimate` (`GLSolvability/Proof/Elliptic/InteriorGradient.lean`), for `u` valued in any finite-dimensional real inner product space |
| E3 | Scaled form of (A3) | proved | no | std | 13 Dec 2026: `GLSolvability.interior_gradient_estimate_scaled` (`GLSolvability/Proof/Elliptic/InteriorGradientScaled.lean`) |
| E4 | Note §6 (A4): regularity of Lipschitz weak solutions | proved | no | std | 13 Dec 2026: `contDiffOn_of_weak_solution` (`Proof/Elliptic/Regularity.lean`), with `exists_harmonicOnNhd_eqOn_add_logPotential` (`.../InnerProductSpace/WeakPoisson.lean`) and Hölder helpers (`GLSolvability/Preliminaries/Topology/MetricSpace/Holder.lean`); audited |
| E5 | Removable origin for `L` | proved | no | std | 14 Dec 2026: `linearizedOp_removable_origin`, `linearizedOp_removable_origin_of_locallyHolder` (`Proof/Elliptic/RemovableOrigin.lean`), with `exists_contDiffOn_eqOn_of_laplacian_bounded` (`GLSolvability/Preliminaries/Analysis/InnerProductSpace/RemovablePoisson.lean`); redesigned via E4, audited |
| E6 | Note §7(c): elliptic compactness | proved | no | std | 13 Dec 2026: `elliptic_compactness` (`Proof/Elliptic/Compactness.lean`), with `Proof/Elliptic/CompactnessAux.lean`, `GLSolvability/Preliminaries/Analysis/Calculus/Rademacher/WeakLimitOperator.lean` and `GLSolvability/Preliminaries/Topology/UniformSpace/LocallyUniformConvergence.lean`; audited |
| E7 | Exterior-disc boundary barrier (Note §7(b)) | proved | no | std | 13 Dec 2026: `GLSolvability.boundary_distance_barrier` (`GLSolvability/Proof/Elliptic/Barrier.lean`), with an exponential barrier on the shrunken disc |
| E8 | Note §6 (A2): finite-mode Dirichlet problems on annuli | proved | no | std | 14 Dec 2026: part 1 `Preliminaries/Analysis/ODE/Dirichlet.lean`; part 2 `Proof/Elliptic/AnnulusDirichlet.lean` (`IsAnnularModeSolution`, uniqueness, existence as a finite angular sum, mode equations); audited |

### Chapter V — The radial profile

| Node | Title | Status | `sorry` | Axioms | Notes |
|---|---|---|---|---|---|
| V1 | Note (S1): local regular solutions near 0 | proved | no | std | 13 Dec 2026: design audited; `exists_regular_local_solution` (`Proof/Profile/LocalRegular.lean`), Lemma B `contDiffOn_integral_mul_comp_mul` (`GLSolvability/Preliminaries/Analysis/Calculus/ParametricIntegral.lean`), `SolvesProfileODE` (`Proof/Profile/ProfileODE.lean`), `exists_tendsto_div_of_solvesProfileODE`, `eventuallyEq_of_solvesProfileODE` (`Proof/Profile/LocalUniqueness.lean`) |
| V2 | Symmetries of the profile ODE | proved | no | std | 13 Dec 2026: `SolvesProfileODE.neg`, `solvesProfileODE_zero`, `eqOn_zero_of_solvesProfileODE`, `eqOn_neg_of_solvesProfileODE` (`Proof/Profile/Symmetry.lean`); audited |
| V3 | The shooting family: continuation and continuous dependence | proved | no | std | 13 Dec 2026: `exists_shootingFamily` (`Proof/Profile/Continuation.lean`), with the truncated equation (`Proof/Profile/Truncated.lean`) and global existence (`GLSolvability/Preliminaries/Analysis/ODE/GlobalExistence.lean`); design change (truncation instead of maximal intervals) audited |
| V4 | Note (S2): existence by shooting (Chen–Elliott–Qi [1]) | proved | no | std | 13 Dec 2026: `exists_isVortexProfile` (`Proof/Profile/Shooting.lean`), with the comparison lemmas of `Proof/Profile/ShootingBounds.lean`; no Bessel functions, no implicit function theorem; audited |
| V5 | Any profile satisfies `|w| < 1` | proved | no | std | 13 Dec 2026: `IsVortexProfile.abs_lt_one`, `lt_one`, `neg_one_lt` (`Proof/Profile/Bounds.lean`) |
| V15 | Reflection comparison (Hervé–Hervé [9, Prop. 3]; Chen–Elliott–Qi [1, Lemma 5.4]) | proved | no | std | 13 Dec 2026: `GLSolvability.reflection_comparison` (`Proof/Profile/Reflection.lean`) |
| V16 | Bootstrap regularity for the profile equation | proved | no | std | 13 Dec 2026: `SolvesProfileODE.contDiffOn_infty`, `SolvesProfileODE.deriv_deriv_deriv`, `IsVortexProfile.contDiffOn_infty` (`Proof/Profile/Bootstrap.lean`); new node, audited |
| V6 | Any profile is positive (core of Corollary V′) | proved | no | std | 13 Dec 2026: `IsVortexProfile.pos` (`Proof/Profile/Positivity.lean`; step 3 in `Proof/Profile/LogVariable.lean`) |
| V7 | (P2): `0 < w < 1` and `w' > 0` | proved | no | std | 13 Dec 2026: `IsVortexProfile.deriv_pos`, `IsVortexProfile.strictMonoOn` (`Proof/Profile/Monotone.lean`); redesigned (first critical point via V4), audited |
| V8 | (P3): asymptotics at the origin, with the sign | proved | no | std | 13 Dec 2026: `IsVortexProfile.exists_origin_expansion`, `IsVortexProfile.exists_origin_bounds` (`Proof/Profile/Origin.lean`); audited |
| V9 | (P4), paper (1.4): asymptotics at infinity | proved | no | std | 14 Dec 2026: `abs_le_div_pow_of_massive` (barrier lemma), `IsVortexProfile.exists_infinity_bounds` (`Proof/Profile/Infinity.lean`); redesigned, strengthened (`9/(8r⁴)` term, `w''`), audited |
| V10 | (P5): smoothness of `W` and the vortex equation | proved | no | std | 13 Dec 2026: `IsVortexProfile.contDiff_vortex`, `IsVortexProfile.laplacian_vortex` (`Proof/Profile/Smooth.lean`); audited |
| V11 | Uniqueness of the profile | proved | no | std | 14 Dec 2026: `IsVortexProfile.eqOn_Ici` (`Proof/Profile/Uniqueness.lean`); pointwise Picone identity, audited |
| V12 | Profile bounds used downstream | proved | no | std | 14 Dec 2026: nine theorems in `Proof/Profile/Estimates.lean` (`mul_deriv_lt`, `exists_bound_min`, `exists_one_sub_sq_bound`, `contDiffOn_logDeriv`, `exists_logDeriv_bounds`, `exists_sharp_infinity`, ...); audited, strengthened |
| V13 | Theorem V | proved | no | std | 14 Dec 2026: `isVortexProfile_exists_unique` (`Proof/Profile/ExistsUnique.lean`) |
| V14 | Corollary V′ | proved | no | std | 13 Dec 2026: `norm_vortex`, `IsVortexProfile.norm_vortex_eq`, `IsVortexProfile.vortex_ne_zero` (`Proof/Profile/TheoremV.lean`) |

### Chapter G — Vortex geometry, norms and pairings

| Node | Title | Status | `sorry` | Axioms | Notes |
|---|---|---|---|---|---|
| G1 | Polar form and rotation covariance of `W` | proved | no | std | 13 Dec 2026: `vortex_polar`, `vortex_planeRotation`, `vortex_planeReflection` (`GLSolvability/Proof/Setup/Vortex.lean`), with `EuclideanSpace.planeRotation`, `EuclideanSpace.planeReflection` (`GLSolvability/Preliminaries/Analysis/InnerProductSpace/PlaneRotation.lean`); `W ≠ 0` off the origin is `IsVortexProfile.vortex_ne_zero` (V14) |
| G2 | Translation derivatives | proved | no | std | 14 Dec 2026: `fderiv_vortex_single_zero/one`, `psi_fderiv_vortex_single_zero/one` (`Proof/Setup/PartialVortex.lean`); audited |
| G3 | Integrability of the real pairing (Note §4) | proved | no | std | 14 Dec 2026: 6 theorems in `Proof/Setup/Pairing.lean` (polar pairing identities, majorant `C‖h‖_**(1+|x|)⁻³`, integrability, bound, reduction of (1.12)); audited |
| G4 | Norm calculus | proved | no | std | 14 Dec 2026: 19 lemmas in `Proof/Setup/Norms.lean` (linearity of `psi`, subadditivity and real homogeneity of both norms, bounds into and from the norms); audited |

### Chapter F — Polar reduction and Fourier modes

| Node | Title | Status | `sorry` | Axioms | Notes |
|---|---|---|---|---|---|
| F1 | Polar reduction, paper (1.14), (5.4)–(5.5) | proved | no | std | 14 Dec 2026: `radialDeriv`, `angularDeriv`, `reducedOp` (new definitions), `linearizedOp_iW_mul`, `linearizedOp_eq_iW_mul_reducedOp_psi`, `linearizedOp_eq_iff`, `reducedOp_polar`, `reducedOp_re`, `reducedOp_im` (`Proof/Fourier/Reduction.lean`); audited |
| F2 | Mode coefficients and mode classes | proved | no | std | 13 Dec 2026: definitions `angularMode`, `ModeType`, `modeCoeff`, `modeZeroCoeff`, `IsSingleMode`, `HasModesAtLeast`, `IsFiniteAngularSum` and their basic lemmas (`GLSolvability/Proof/Fourier/Modes.lean`) |
| F3 | Mode equations, paper (1.23)–(1.26) | proved | no | std | 14 Dec 2026: `hasDerivAt_modeCoeff_of_reducedOp`, `hasDerivAt_modeZeroCoeff_of_reducedOp` (`Proof/Fourier/ModeODE.lean`); real-integral route, no M4; audited |
| F4 | Lifting radial solutions | proved | no | std | 14 Dec 2026: `modeCoupling`, `angularPower`, `modeLift`, `modeZeroLift` (definitions), `reducedOp_modeLift`, `linearizedOp_iW_modeLift` and mode-0 forms, API (`Proof/Fourier/Lift.lean`); `contDiffOn_two_of_hasDerivAt` (`GLSolvability/Preliminaries/Analysis/Calculus/ContDiff/Deriv.lean`); audited |
| F5 | Fourier uniqueness on the punctured plane | proved | no | std | 13 Dec 2026: `GLSolvability.eq_zero_of_angularMode_eq_zero`, `GLSolvability.eq_zero_of_modeCoeff_eq_zero` (`GLSolvability/Proof/Fourier/Modes.lean`), on each circle |
| F6 | Low-mode projections and the high-mode datum (Note §7(d), first part) | proved | no | std | 15 Dec 2026: 5 definitions, 15 theorems in `Proof/Fourier/LowModes.lean` and `LowModesBounds.lean`; audited |
| F7 | Translation pairings by mode | proved | no | std | 15 Dec 2026: 8 theorems in `Proof/Fourier/Pairing.lean` (two pairing identities, one per F6 piece); audited |
| F8 | Fejér truncation (Note §7(d), second part) | proved | no | std | 14 Dec 2026: `fejerTruncation` and 10 theorems in `Proof/Fourier/Fejer.lean` (polar form, modes, finite sum, origin, Hölder, norm, local uniform convergence); M5 API made public; audited |

### Chapter K — The radial systems

| Node | Title | Status | `sorry` | Axioms | Notes |
|---|---|---|---|---|---|
| K1 | Global theory of `Q_{k,σ} u = f` | proved | no | std | 14 Dec 2026: `IsModeSolution` (definition), existence, uniqueness, `C²`, bases, spanning, divergence form, extension (`Proof/ModeSystem/Basic.lean`); audited |
| K2 | Sign conjugacy (paper Corollaries 3.2 and 4.2) | proved | no | std | 14 Dec 2026: `signFlip` (definition), `signFlip_modeCoupling`, `isModeSolution_neg_iff`, `isModeSolution_two_iff`, `norm_signFlip` (`Proof/ModeSystem/Conjugacy.lean`); audited |
| K3 | Euler model systems, paper (3.13) and (4.12) | proved | no | std | 13 Dec 2026: `GLSolvability.exists_eqOn_sum_eulerBasis` and companions (`GLSolvability/Proof/ModeSystem/Euler.lean`) |
| K4 | Lagrange pairing and variation of parameters | proved | no | std | 14 Dec 2026: `lagrangePairing`, `IsSymplecticBasis`, `variationOfParameters` (definitions); derivative and constancy of the pairing, nondegeneracy, variation of parameters, completeness, rescaling (`Proof/ModeSystem/Lagrange.lean`); audited |
| K5 | Positivity propagation (paper Lemmas 3.7, 4.7) | proved | no | std | 14 Dec 2026: `IsModeSolution.pos_of_tendsto_nhdsGT_zero`, `pos_of_tendsto_atTop`, `false_of_tendsto_zero_of_pos` (`Proof/ModeSystem/Positivity.lean`); audited |
| K6 | Energy identity for `k ≥ 2` | proved | no | std | 14 Dec 2026: `inner_modeCoupling_pos`, `eqOn_zero_of_isModeSolution_dirichlet` (and `_Ioo`), `eqOn_zero_of_isModeSolution_decay` (`Proof/ModeSystem/Energy.lean`); pointwise form; audited |

### Chapter Z — Mode `k = 0`

| Node | Title | Status | `sorry` | Axioms | Notes |
|---|---|---|---|---|---|
| Z1 | Real part, paper (2.4) | proved | no | std | 14 Dec 2026: `modeZeroFlux`, `modeZeroRealSol` (definitions), `hasDerivAt_modeZeroRealSol`, `exists_modeZeroRealSol_bound` (`Proof/ModeZero/Real.lean`); abstract right-hand side, audited |
| Z2 | Origin classification for (2.6) | proved | no | std | 14 Dec 2026: `IsModeZeroSolution` and 10 theorems in `Proof/ModeZero/Origin.lean` and `OriginSingular.lean` (bridge to K1, scalar calculus, regular and singular solutions, span, bounded solutions); audited |
| Z3 | Decaying solution at infinity | proved | no | std | 14 Dec 2026: `exists_modeZero_decaying` in `Proof/ModeZero/Decay.lean` (substitution `z = y/(w√r)`, Volterra equation at infinity); audited |
| Z4 | Nondegeneracy in mode 0 (replaces [4], [14] in Lemma 2.2) | proved | no | std | 15 Dec 2026: 4 theorems in `Proof/ModeZero/Nondegeneracy.lean` (nondegeneracy, positivity, `r²z → b > 0`, packaged `z₂,₀`); audited |
| Z5 | Paper Lemma 2.2: fundamental pair | proved | no | std | 15 Dec 2026: `exists_modeZero_fundamental_pair` in `Proof/ModeZero/Pair.lean` (positive pair, Wronskian 1, envelopes for Z6); audited |
| Z6 | Green formula for (2.5), sign corrected | proved | no | std | 15 Dec 2026: `exists_modeZero_imag_solution` in `Proof/ModeZero/Green.lean` (E-3 sign; abstract source, `|ψ|, |ψ'| ≤ CA`); audited |
| Z7 | Paper Proposition 2.1 | proved | no | std | 15 Dec 2026: `mode_zero_solvability` in `Proof/ModeZero/Solvability.lean` (Theorem A's form for mode-0 data); audited |
| Z8 | Bounded kernel in mode 0 (for X7) | proved | no | std | 16 Dec 2026: `mode_zero_kernel`, `exists_const_of_modeZero_phase`, `eqOn_zero_of_isModeZeroSolution_of_isBigO` in `Proof/ModeZero/Kernel.lean`; audited |

### Chapter T — Mode `k = 1`

| Node | Title | Status | `sorry` | Axioms | Notes |
|---|---|---|---|---|---|
| T1 | Translation solution | proved | no | std | 14 Dec 2026: `translationSol`, `translationSolDeriv` (definitions), `isModeSolution_translationSol`, asymptotics at `0` and `∞`, envelopes, signs (`Proof/ModeOne/Translation.lean`); audited |
| T2 | Paper Lemma 3.5: origin basis | proved | no | std | 15 Dec 2026: `exists_modeOne_origin_basis` in `Proof/ModeOne/Origin.lean` and four support files (gauge route; general-`k` Green and gauge files for H1); audited |
| T3 | Paper Lemma 3.6: infinity basis (corrected) | proved | no | std | 15 Dec 2026: `exists_modeOne_infinity_basis` in `Proof/ModeOne/Infinity.lean` and five support files (E-1 column; 2,900 lines); audited |
| T4 | Paper Lemma 3.3, proved without (A1) | proved | no | std | 15 Dec 2026: `mode_one_kernel` and two corollaries in `Proof/ModeOne/Nondegeneracy.lean`, without Pacard–Rivière; audited |
| T5 | Paper Proposition 3.4: matched global basis | proved | no | std | 15 Dec 2026: `IsModeOneBasis` and `mode_one_fundamental_system` in `Proof/ModeOne/Basis.lean`, with `BasisWeights.lean`, `BasisColumns.lean`; audited |
| T6 | Symplectic normalization | proved | no | std | 15 Dec 2026: `IsModeOneBasis.exists_isSymplecticBasis` and `exists_modeOne_symplecticBasis` in `Proof/ModeOne/Symplectic.lean`; audited |
| T7 | Paper Proposition 3.8: representation formula | proved | no | std | 15 Dec 2026: `modeOneCoeff` and `mode_one_representation` in `Proof/ModeOne/Representation.lean`; audited |
| T8 | Estimates (3.17)–(3.19) and Remark 3.9 | proved | no | std | 15 Dec 2026: `IsModeOneBasis.exists_modeOne_estimates` in `Proof/ModeOne/Estimates.lean`, with `EstimateBounds.lean`; audited |
| T9 | Paper Proposition 3.1 (type 1) | proved | no | std | 15 Dec 2026: `mode_one_type_one_solvability` and the shared core `IsVortexProfile.exists_modeOne_solution` (both types) in `Proof/ModeOne/TypeOne.lean`; audited |
| T10 | Paper Corollary 3.2 (type 2) | proved | no | std | 15 Dec 2026: `mode_one_type_two_solvability` in `Proof/ModeOne/TypeTwo.lean`, from T9's core; audited |
| T11 | Paper Remark 3.9 (no orthogonality, both types) | proved | no | std | 15 Dec 2026: `mode_one_without_orthogonality` in `Proof/ModeOne/NoOrthogonality.lean`, from T9's core; audited |

### Chapter H — Modes `k ≥ 2`

| Node | Title | Status | `sorry` | Axioms | Notes |
|---|---|---|---|---|---|
| H1 | Paper Lemma 4.5: origin basis (corrected at `k = 2`) | proved | no | std | 15 Dec 2026: `exists_highMode_origin_basis` in `Proof/HigherModes/Origin.lean` and four support files (namespace `GLSolvability.HigherModeOrigin`, with `singular_coeffs_eq_zero` for H3, D1, D3); audited |
| H2 | Paper Lemma 4.6: infinity basis | proved | no | std | 15 Dec 2026: `exists_highMode_infinity_basis` in `Proof/HigherModes/Infinity.lean` and six support files (namespace `GLSolvability.HigherModeInfinity`); audited |
| H3 | Paper Lemma 4.3, proved without (A1) | proved | no | std | 15 Dec 2026: `higher_mode_kernel_trivial` (and both types, origin bound, flux at `0`) in `Proof/HigherModes/Nondegeneracy.lean`, without Pacard–Rivière; audited |
| H4 | Paper Proposition 4.4: matched global basis | proved | no | std | 15 Dec 2026: `IsHighModeBasis` and `IsVortexProfile.higher_mode_fundamental_system` in `Proof/HigherModes/Basis.lean`, with `BasisWeights.lean`, `BasisColumns.lean`; audited (paper gap: `z₁ = u₁ − μ u₂`) |
| H5 | Symplectic normalization | proved | no | std | 15 Dec 2026: `IsHighModeBasis.exists_isSymplecticBasis` and `exists_highMode_symplecticBasis` in `Proof/HigherModes/Symplectic.lean`; audited |
| H6 | Paper Proposition 4.8: representation formula | proved | no | std | 15 Dec 2026: `highModeCoeff` and `higher_mode_representation` in `Proof/HigherModes/Representation.lean`; audited |
| H7 | Estimates (4.16)–(4.18), both types | proved | no | std | 15 Dec 2026: `IsHighModeBasis.exists_highMode_estimates` in `Proof/HigherModes/Estimates.lean`; audited |
| H8 | Paper Proposition 4.1, Corollary 4.2, Remark 4.9 at `k = 2` | proved | no | std | 15 Dec 2026: `mode_two_solvability` and `k`-general helpers for D2 in `Proof/HigherModes/ModeTwo.lean`; audited |

### Chapter R — Annular estimates

| Node | Title | Status | `sorry` | Axioms | Notes |
|---|---|---|---|---|---|
| R1 | Scalar annular operators, paper (5.6) and (5.10) | proved | no | std | 14 Dec 2026: `annularDrift`, `annularScalarOp` (definitions), drift bounds, potential in `[−2, 0]`, bridges to `reducedOp`, polar form (`Proof/Annulus/Operators.lean`); audited |
| R2 | Lemma 5.2, Fourier part | proved | no | std | 15 Dec 2026: mode bound and `|v| ≤ (π²/3) S` in `Proof/Annulus/FourierBound.lean`; audited |
| R3 | Paper Lemma 5.2 (finite-mode data) | proved | no | std | 15 Dec 2026: `annulus_massless_estimate` in `Proof/Annulus/Massless.lean` (all `C²(A) ∩ C(Ā)` solutions); audited |
| R4 | Paper Lemma 5.3 (finite-mode data) | proved | no | std | 15 Dec 2026: `exists_annulus_massive_estimate` in `Proof/Annulus/Massive.lean` (all `C²(A) ∩ C(Ā)` solutions, `C = 1`); audited |
| R5 | Paper Lemma 5.4 (finite-mode data) | proved | no | std | 15 Dec 2026: `exists_annulus_massive_weighted_estimate` in `Proof/Annulus/Massive.lean` (barrier `|x|⁻²`, `C = 1`); audited |
| R6 | Massless gradient bound | proved | no | std | 14 Dec 2026: `exists_norm_fderiv_le_massless` in `Proof/Annulus/Gradient.lean` (shared core with R7); audited |
| R7 | Massive gradient bound | proved | no | std | 14 Dec 2026: `exists_norm_fderiv_le_massive` in `Proof/Annulus/Gradient.lean`; audited |
| R8 | Paper Proposition 5.5 (finite-mode solutions) | proved | no | std | 15 Dec 2026: `annulus_coupled_estimate` in `Proof/Annulus/Coupled.lean`, finite-sum calculus in `AngularDeriv.lean` (24 helpers); audited |

### Chapter D — Disc problems and passage to the plane

| Node | Title | Status | `sorry` | Axioms | Notes |
|---|---|---|---|---|---|
| D1 | Regular boundary map (Note §7(e)) | proved | no | std | 15 Dec 2026: `eqOn_zero_of_regular_of_eq_zero` and `exists_regular_highMode_solution` in `Proof/ModeRemainder/BoundaryMap.lean` (`k ≥ 2`, both types); audited |
| D2 | Finite-mode Dirichlet problem on discs (Note §7(e)) | proved | no | std | 15 Dec 2026: `IsDiscSolution`, `finite_mode_dirichlet` and `IsDiscSolution.smul` in `Proof/ModeRemainder/FiniteDirichlet.lean`, with `LiftSum.lean`; audited |
| D3 | Uniqueness on discs for high modes | proved | no | std | 15 Dec 2026: `eqOn_zero_of_disc` and the barrier form `eqOn_zero_of_disc_of_le` in `Proof/ModeRemainder/DiscUniqueness.lean`; audited |
| D4 | Liouville theorem for the model (5.20) | proved | no | std | 14 Dec 2026: `eq_zero_of_bounded_euler`, `eq_zero_of_reducedOp_model_eq_zero` (`Proof/ModeRemainder/Liouville.lean`); audited |
| D5 | Vanishing of whole-plane limits (radii `→ ∞`) | proved | no | std | 15 Dec 2026: `IsBlowupSeq` (`Proof/ModeRemainder/Blowup.lean`) and `blowup_tendstoUniformlyOn_of_tendsto_atTop`, `blowup_tendsto_zero_of_tendsto_atTop` in `Proof/ModeRemainder/Contradiction.lean`; audited |
| D6 | Outer vanishing (radii `→ ∞`) | proved | no | std | 15 Dec 2026: `exists_blowup_outer` in `Proof/ModeRemainder/Contradiction.lean` (R8 with D5's inner trace); audited |
| D7 | Bounded-radius case | proved | no | std | 15 Dec 2026: `blowup_tendsto_zero_of_tendsto` in `Proof/ModeRemainder/BoundedRadius.lean` (E7 barrier, D3); audited |
| D8 | No concentration at the origin | proved | no | std | 15 Dec 2026: `blowup_no_concentration` in `Proof/ModeRemainder/Origin.lean`, with `Rescaling.lean` (`reducedOp` in E6's form and under rescaling); audited |
| D9 | Paper Proposition 5.6: estimate uniform in `R` and `N` | proved | no | std | 15 Dec 2026: `finite_mode_uniform_estimate` in `Proof/ModeRemainder/Uniform.lean`; audited |
| D10 | Paper Proposition 5.1 (existence part), Note §7(f) | proved | no | std | 15 Dec 2026: `high_mode_solvability` in `Proof/ModeRemainder/PlaneLimit.lean`; audited |
| D11 | Compactness for `L` and limits of modes (glue for D5–D10) | proved | no | std | 15 Dec 2026: `linearizedOp_compactness`, `tendstoLocallyUniformlyOn_psi`, `hasModesAtLeast_of_tendstoLocallyUniformlyOn` in `Proof/ModeRemainder/Limits.lean` (new node); audited |

### Chapter X — Assembly and targets

| Node | Title | Status | `sorry` | Axioms | Notes |
|---|---|---|---|---|---|
| X1 | Assembly of the modes | proved | no | std | 15 Dec 2026: `exists_solution_of_orthogonal` and `exists_solution` in `Proof/Assembly.lean`; audited |
| X2 | Theorem A | proved | no | std | 15 Dec 2026: `theoremA` in `MainTheorems/TheoremA.lean` |
| X3 | Theorem B | proved | no | std | 15 Dec 2026: `theoremB` in `MainTheorems/TheoremB.lean` |
| X4 | Theorem V | proved | no | std | 14 Dec 2026: `theoremV : TheoremV` (`MainTheorems/TheoremV.lean`); bridge to `GLChallenge.isVortexProfile_exists_unique` checked in scratch |
| X5 | Corollary V′ | proved | no | std | 13 Dec 2026: `GLSolvability.corollaryV : CorollaryV` (`MainTheorems/CorollaryV.lean`); bridge to `Challenge.lean` checked in a scratch copy |
| X6 | `Solution.lean` and comparator check | proved | no | std | 15 Dec 2026: `Solution.lean` closes the four theorems of `Challenge.lean`; axioms std. 16 Dec 2026: five theorems |
| X7 | Whole-plane nondegeneracy (Note (A1)) | proved | no | std | 16 Dec 2026: `IsVortexProfile.exists_eq_of_linearizedOp_eq_zero`, `mode_one_kernel_two` in `Proof/Kernel.lean`; audited |
| X8 | Nondegeneracy | proved | no | std | 16 Dec 2026: `GLSolvability.nondegeneracy : Nondegeneracy` (`MainTheorems/Nondegeneracy.lean`) |
