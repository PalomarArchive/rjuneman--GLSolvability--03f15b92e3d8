# GLSolvability blueprint (dependency map)

**About this file.** This is the plan the formalisation was built from: the dependency map from
Mathlib to the five frozen statements in `Challenge.lean`. It is kept as a map from the paper to
the Lean code. Every node is proved, and where this file and the Lean code differ, the code is
authoritative. The risk ratings, size estimates, "suggested route" proofs and audit notes were
written while the formalisation was under way and are not maintained.

**Status (18 Dec 2026):**
- Every node is proved. `Solution.lean` proves the five statements of `Challenge.lean` using only
  the standard axioms (`propext`, `Classical.choice`, `Quot.sound`), and the library has no `sorry`.
- The author decided Decisions 1–10 (§3). `Challenge.lean` is frozen (Decision 1); every change
  since then was approved by the author and is listed under Decision 1.
- On 18 Dec 2026 the project moved to Lean and Mathlib v4.37.0 (Decision 7). `Challenge.lean` did
  not change.
- Lean's comparator passed on 18 Dec 2026 with Lean v4.37.0 (workflow `comparator.yml`, run
  50301313140, commit `aad7bb6`), as it had with Lean v4.33.1 (run 50250269009, commit `842ec36`);
  see X6.

The fifth statement was added on 16 Dec 2026 (Decision 9). The LaTeX blueprint was retired
(Decision 6). The errata in the paper, and where the formalisation differs from the paper and the
earlier literature, are in `ERRATA_AND_DEVIATIONS.md`.

Sources:

- **Paper**: del Pino, Juneman, Musso, J. Funct. Anal. 289 (2025) 111105,
  [doi:10.1016/j.jfa.2025.111105](https://doi.org/10.1016/j.jfa.2025.111105),
  [arXiv:2410.12646](https://arxiv.org/abs/2410.12646).
  "Lemma 3.6" etc. refer to it.
- **Note**: `notes/informal-statements.tex`, version of 17 December 2026. "Note §6 (S1)", "Note §7(d)"
  etc. refer to it.
- **Targets**: `Challenge.lean` (namespace `GLChallenge`).

## 1. How to read this file

Each node has an identifier (`V6`, `E4`, …), its Lean declarations and file, an informal
statement, the nodes it **uses** (statement and proof dependencies together), the Mathlib results it
builds on, a proof sketch, a status and a risk. Edges point from `Uses` to the node. The graph is
acyclic. Node headers match `^### ([A-Z]+[0-9]+) `, and `Uses` lines list node identifiers
separated by commas.

Status values:
- `proved`: the node's Lean declarations are proved, with the date and the axioms used (`std`
  means only `propext`, `Classical.choice` and `Quot.sound`).
- `stated`: the definitions and statements of `Challenge.lean` (chapter S). There the five
  theorems are `sorry` by design; `Solution.lean` proves them (nodes X2–X5 and X8, checked by X6).
- Node M18 was proved and then removed (17 Dec 2026), since none of the five theorems uses it.

Risk ratings (`low`, `med`, `high`) estimated, before the proofs were written, the formalisation
effort and the mathematical uncertainty.

### Global invariants

1. **No assumptions.** There are no `axiom`s and no hypothesis bundles. Every lemma in `Proof/` about
   the vortex takes only `(w : ℝ → ℝ) (hw : IsVortexProfile w)` and derives the profile facts it needs
   from chapter V. (P2)–(P5) and (A1)–(A4) of the note are nodes to prove, not hypotheses.
2. **Mode-wise nondegeneracy replaces (A1).** The paper cites Pacard–Rivière [14, Thm 3.2] in
   Lemmas 2.2, 3.3 and 4.3 and in Proposition 5.6. Here these are proved directly: Z4 by the maximum
   principle, T4 by a dimension count with positivity propagation, H3 by an energy identity.
   - This removes the external citation, not a cycle. In the paper, Lemma 3.3 rests only on [14].
   - Because Propositions 3.4 and 4.4 use Lemmas 3.3 and 4.3, T4 and H3 may use only the endpoint
     bases (T2, T3, H1, H2) and must not use T5 or H4.
   - The whole-plane classification (A1) is never needed for Theorems A and B (Note §6 (A1)
     permits this). Since 16 Dec 2026 its kernel inclusion is a separate target (S13, X7, X8),
     derived from the mode-wise nodes (Decision 9).
3. **Uniform constants.** Constants in X1–X3 depend only on `w`. The ODE constants `C_k` in chapter
   H are used only for `k = 2` and for finite-mode constructions, and are never summed over `k`. The
   estimates in R2–R8 and D9 are uniform in the radii and in the Fourier cutoff `N`.
4. **Signs and conventions.** Mode systems are `Q_{k,σ} u = u'' + (2w'/w + 1/r) u' − r⁻² M_{k,σ} u`
   with `M_{k,σ} = [[k², 2σk], [2σk, k² + 2w²r²]]`, weight `p = w² r`, so `(p u')' − (w²/r) M u =
   p · (Q u)`. Type 1 is `σ = +1` and type 2 is `σ = −1` (paper (1.23)). For `q : ℝ² \ {0} → ℂ`,
   the complex angular modes are `q̂_j(r) = ⨍ q(r e^{iθ}) e^{−ijθ} dθ`; "supported in modes ≥ 3"
   means `q̂_j = 0` for `|j| ≤ 2`.

## 2. Module layout

Every file stays under about 1,000 lines.

| Layer | Directory | Chapters |
|---|---|---|
| 0 | `GLSolvability/Statements/` | S: definitions and the five statements (author-approved) |
| 1 | `GLSolvability/Preliminaries/` (organised like Mathlib) | M: general analysis results |
| 1 | `GLSolvability/Proof/Elementary.lean` | small real inequalities shared by chapters Z, T and H (no node) |
| 2 | `GLSolvability/Proof/Elliptic/` | E: 2D elliptic toolkit, Note §6 (A2)–(A4), §7(a)–(c) |
| 2 | `GLSolvability/Proof/Profile/` | V: the radial profile, Note §6 (S1)–(S2), (P2)–(P5) |
| 3 | `GLSolvability/Proof/Setup/` | G: vortex geometry, norms, pairings (paper §1) |
| 3 | `GLSolvability/Proof/Fourier/` | F: polar reduction, modes, low-mode removal, Fejér (Note §7(d)) |
| 4 | `GLSolvability/Proof/ModeSystem/` | K: common theory of the radial systems (1.23) |
| 5 | `GLSolvability/Proof/ModeZero/` | Z: paper §2 |
| 5 | `GLSolvability/Proof/ModeOne/` | T: paper §3 |
| 5 | `GLSolvability/Proof/HigherModes/` | H: paper §4 |
| 6 | `GLSolvability/Proof/Annulus/` | R: paper Lemmas 5.2–5.4, Proposition 5.5 |
| 6 | `GLSolvability/Proof/ModeRemainder/` | D: paper Propositions 5.6, 5.1; Note §7(e)–(f) |
| 7 | `GLSolvability/Proof/Assembly.lean`, `Proof/Kernel.lean`, `GLSolvability/MainTheorems/` | X: assembly and the five targets |
| 8 | `Solution.lean` (top level) | X6: restates `Challenge.lean`, checked by the comparator |

Every `.lean` file is a module (Decision 10): the copyright comment, `module`, `public import`
lines, the module docstring, then `@[expose] public section`, left open to the end of the file.

Layers are indicative, not strict: some edges join chapters on the same layer (for example, G uses
V, and D6 uses R8), and E5 and E8 (layer 2) use V10 and V12. The `Uses` lines are authoritative.
Any node can be developed as soon as the statements of the nodes it uses exist, even with `sorry`
proofs, because a file depends only on the statements it imports.

---

## Chapter S — Frozen statements (layer 0)

The eight definitions and five theorem statements of `Challenge.lean`, frozen by the author on
12 Dec 2026 (Decision 1); the fifth statement (S13) was added at the author's request on
16 Dec 2026 (Decision 9). They exist in two places.

- **`Challenge.lean`** (namespace `GLChallenge`), and later **`Solution.lean`**, which repeats it
  verbatim (X6).
- **`GLSolvability/Statements/`** (namespace `GLSolvability`), one declaration per file, built in
  `lake build` (Decision 5, implemented 12 Dec 2026):
  - a verbatim copy of each definition;
  - one `Prop`-valued definition per theorem (`TheoremV`, `CorollaryV`, `TheoremA`, `TheoremB`,
    `Nondegeneracy`), whose body is the theorem's statement with the same binders.

  The whole library is stated in terms of these copies.

**Why two namespaces.** Lean names the auxiliary proofs inside a definition (for example the proof
of `Nat.AtLeastTwo 2` behind a numeral `2`) after the declaration and module that first needed
them, such as `GLChallenge.linearizedOp._proof_2`. A theorem statement elaborated in another
module therefore uses different auxiliary constants from the same statement in `Challenge.lean`.
So the comparator can see identical terms only if `Solution.lean` repeats `Challenge.lean`
verbatim, in one module, rather than importing the definitions. `Solution.lean` imports the
library and closes each theorem from the library's statement. This typechecks because each copy
unfolds to the same term as the original, up to proofs. The two `IsVortexProfile` structures are
converted field by field. A scratch test on 12 Dec 2026 checked this bridge for all four
theorems.

**CI check** (`scripts/check_statements.sh`, fragment `scripts/StatementFingerprint.lean`):

1. Each copy, and each `Prop`-valued statement, is the same term as in `Challenge.lean`, up to the
   namespace and to proofs (proof irrelevance).
2. `Challenge.lean` compiled with `public import GLSolvability` added has exactly the same
   definitions and statements as `Challenge.lean` alone. This is the precondition for
   `Solution.lean`.

A negative test (changing `β < 1` to `β ≤ 1`, and a radius `2` to `3`) was caught by check 1.

### S1 — `LocallyHolder` (Note §1(v))
- **Lean:** `GLChallenge.LocallyHolder` (`Challenge.lean`); copy `GLSolvability.LocallyHolder` ·
  `Statements/LocallyHolder.lean`
- **Statement:** `∃ β ∈ (0,1), ∀ K compact, ∃ C, HolderOnWith C β h K`.
- **Uses:** none
- **Status:** stated · **Risk:** low

### S2 — `IsVortexProfile` (Note Def 2.1, paper (1.3))
- **Lean:** `GLChallenge.IsVortexProfile`; copy `GLSolvability.IsVortexProfile` ·
  `Statements/IsVortexProfile.lean`
- **Statement:** `w` is continuous on `[0,∞)` and `C²` on `(0,∞)`, solves
  `w'' + w'/r − w/r² + (1 − w²) w = 0` for `r > 0`, and satisfies `w 0 = 0` and `w → 1`.
- **Uses:** none
- **Status:** stated · **Risk:** low

### S3 — `vortex` (Note Def 2.2, paper (1.2))
- **Lean:** `GLChallenge.vortex`; copy `GLSolvability.vortex` · `Statements/Vortex.lean`
- **Statement:** `W 0 = 0`, `W x = w(|x|)(x₁ + i x₂)/|x|`.
- **Uses:** none
- **Status:** stated · **Risk:** low

### S4 — `linearizedOp` (paper (1.5))
- **Lean:** `GLChallenge.linearizedOp`; copy `GLSolvability.linearizedOp` ·
  `Statements/LinearizedOp.lean`
- **Statement:** `L φ = Δφ + (1 − |W|²) φ − 2 ⟪W, φ⟫_ℝ W`.
- **Uses:** S3
- **Status:** stated · **Risk:** low

### S5 — `psi` (paper (1.14))
- **Lean:** `GLChallenge.psi`; copy `GLSolvability.psi` · `Statements/Psi.lean`
- **Statement:** `ψ = φ / (iW)`, with Lean's `x / 0 = 0` at the origin.
- **Uses:** S3
- **Status:** stated · **Risk:** low

### S6 — `normStar` (paper (1.15))
- **Lean:** `GLChallenge.normStar`; copy `GLSolvability.normStar` · `Statements/NormStar.lean`
- **Uses:** S5
- **Status:** stated · **Risk:** low

### S7 — `normStarStar` (paper (1.16))
- **Lean:** `GLChallenge.normStarStar`; copy `GLSolvability.normStarStar` ·
  `Statements/NormStarStar.lean`
- **Uses:** S5
- **Status:** stated · **Risk:** low

### S8 — `SatisfiesOrthogonality` (paper (1.12), real-part form)
- **Lean:** `GLChallenge.SatisfiesOrthogonality`; copy `GLSolvability.SatisfiesOrthogonality` ·
  `Statements/SatisfiesOrthogonality.lean`
- **Uses:** S3
- **Status:** stated · **Risk:** low

### S9 — Theorem V statement
- **Lean:** `GLChallenge.isVortexProfile_exists_unique` (`Challenge.lean`);
  `GLSolvability.TheoremV : Prop` · `Statements/TheoremV.lean`
- **Uses:** S2
- **Status:** stated · **Risk:** low

### S10 — Corollary V′ statement
- **Lean:** `GLChallenge.IsVortexProfile.pos_and_vortex_ne_zero`; `GLSolvability.CorollaryV` ·
  `Statements/CorollaryV.lean`
- **Uses:** S2, S3
- **Status:** stated · **Risk:** low

### S11 — Theorem A statement (paper Theorem 1.1)
- **Lean:** `GLChallenge.exists_solution_of_orthogonal`; `GLSolvability.TheoremA` ·
  `Statements/TheoremA.lean`
- **Uses:** S1, S2, S4, S6, S7, S8
- **Status:** stated · **Risk:** low

### S12 — Theorem B statement (paper Remark 1.2, plus a bound near the origin)
- **Lean:** `GLChallenge.exists_solution`; `GLSolvability.TheoremB` · `Statements/TheoremB.lean`
- **Uses:** S1, S2, S4, S5, S7
- **Status:** stated · **Risk:** low

### S13 — Nondegeneracy statement (Note (A1), kernel inclusion)
- **Lean:** `GLChallenge.exists_eq_of_linearizedOp_eq_zero` (`Challenge.lean`);
  `GLSolvability.Nondegeneracy` · `Statements/Nondegeneracy.lean`
- **Statement:** For every `w` with `IsVortexProfile w`, every bounded `φ ∈ C²(ℝ²)` with
  `L_W[φ] = 0` on `ℝ²` is `a iW + b ∂_{x₁}W + c ∂_{x₂}W` on `ℝ²` for some `a, b, c ∈ ℝ`: the
  inclusion "bounded classical kernel ⊆ real span" of (A1).
- **Uses:** S2, S3, S4
- **Design** (16 Dec 2026, added at the author's request; Decision 9). Boundedness is
  `∃ M : ℝ, ∀ x, ‖φ x‖ ≤ M`; the partial derivatives are written as in `SatisfiesOrthogonality`,
  `fderiv ℝ (vortex w) x (EuclideanSpace.single j 1)`; the coefficients are reals cast to `ℂ`.
  The reverse inclusion (the three functions are bounded kernel elements) is not stated.
- **Audit** (fresh subagent, 16 Dec 2026): faithful to (A1) as an inclusion; the statement uses
  only Mathlib and the definitions of `Challenge.lean`; the fingerprint check covers it.
- **Status:** stated (16 Dec 2026) · **Risk:** low

---

## Chapter M — General results for `GLSolvability/Preliminaries/` (layer 1)

Results with no Ginzburg–Landau content (the preliminaries; not intended for submission to
Mathlib).

### M1 — Linear ODE systems on an open interval
- **Lean:** `GLSolvability/Preliminaries/Analysis/ODE/Linear.lean`
- **Statement:** For continuous `A : I → Matrix (Fin n) (Fin n) ℝ` and `f : I → ℝⁿ` on an open
  interval `I`, each initial value at `t₀ ∈ I` has a unique `C¹` solution of `u' = A u + f` on all
  of `I`. The homogeneous solutions form an `n`-dimensional space, and `u ↦ u(t₀)` is a linear
  isomorphism onto `ℝⁿ`. Includes the reduction of second-order systems `u'' + B u' + C u = f`.
- **Uses:** none
- **Mathlib:** `IsPicardLindelof`, `IsPicardLindelof.exists_eq_forall_mem_Icc_hasDerivWithinAt`,
  `ODE_solution_unique_of_mem_Icc_right`, `norm_le_gronwallBound_of_norm_deriv_right_le`
- **Proof:** Picard–Lindelöf on compact subintervals (linear growth gives a uniform Lipschitz
  constant), then glue by uniqueness.
- **Status:** proved (13 Dec 2026), axioms std, for any Banach space and `A : ℝ → E →L[ℝ] E`:
  `Linear.lean` (uniqueness, global existence), `LinearSecondOrder.lean` (second-order
  reduction), `LinearSolutionSpace.lean` (the solution map `u₀ ↦ u` is linear and inverse to
  `u ↦ u(t₀)`; solutions in a basis of initial data) · **Risk:** med

### M2 — Weighted contraction and linear integral equations
- **Lean:** `exists_fixedPoint_of_weighted_contraction`, `exists_eq_add_integral`,
  `continuousOn_of_eq_add_integral` · `GLSolvability/Preliminaries/Analysis/ODE/Volterra.lean`
- **Setting.** `E` is a real Banach space, `I ⊆ ℝ`, and `ω : ℝ → ℝ` is a weight with `ω > 0` on
  `I`. A function `u : ℝ → E` lies in the *weighted ball of radius `R`* if `‖u(r)‖ ≤ R ω(r)` for
  all `r ∈ I`. A sequence `uₙ` converges *weighted-uniformly* to `v` on `I` if for every `ε > 0`,
  eventually `‖uₙ(r) − v(r)‖ ≤ ε ω(r)` for all `r ∈ I`.
- **Statement (a), abstract principle.** Let `0 ≤ q < 1`. Let `C` be a set of functions
  `ℝ → E` closed under weighted-uniform limits on `I`. Let `Φ` map `C ∩ ball(R)` into
  `C ∩ ball(R)`, and suppose that for `u, v ∈ C ∩ ball(R)` and every `D`,
  `‖u − v‖ ≤ D ω` on `I` implies `‖Φu − Φv‖ ≤ q D ω` on `I`. If `C ∩ ball(R)` is nonempty, then
  `Φ` has a fixed point `u ∈ C ∩ ball(R)` on `I` (`Φu = u` on `I`). Moreover (a-posteriori
  bound) every `v ∈ C ∩ ball(R)` with `‖Φv − v‖ ≤ δ ω` on `I` satisfies
  `‖v − u‖ ≤ δ ω/(1 − q)` on `I`. With `δ = 0` this is uniqueness on `I`; applied to a
  fixed point of a perturbed map it gives Lipschitz dependence on parameters. `Φ` may be
  nonlinear.
- **Statement (b), linear equations.** Let `I` be measurable, `g : ℝ → E` measurable on `I`
  with `‖g‖ ≤ G ω` on `I`, and `K : ℝ → ℝ → (E →L E)` jointly a.e.-strongly measurable on
  `I × I`, with `K(r, ·)` a.e.-strongly measurable on `I` for each `r ∈ I`. Suppose that for each
  `r ∈ I`, `s ↦ ‖K(r, s)‖ ω(s)` is integrable on `I` and `∫_I ‖K(r, s)‖ ω(s) ds ≤ ω(r)/2`. Then
  there is `u`, measurable on `I`, with `‖u‖ ≤ 2G ω` on `I`, such that for each `r ∈ I`,
  `s ↦ K(r, s)u(s)` is integrable on `I` and `u(r) = g(r) + ∫_I K(r, s) u(s) ds`. Any measurable
  `v` with `‖v‖ ≤ D ω` on `I` for some `D` that solves the same equation on `I` equals `u` on `I`.
  Volterra equations (integration from an endpoint of `I` to `r`) are the case where `K(r, s) = 0`
  for `s` on one side of `r`; Levinson-type equations mixing both directions are covered too.
- **Statement (c), continuity.** Let `I` be measurable, `D ≥ 0`, `u` measurable on `I` with
  `‖u‖ ≤ D ω` on `I`, solving `u(r) = g(r) + ∫_I K(r, s) u(s) ds` for `r ∈ I`. Suppose `g` is
  continuous on `I`; `K(r, ·)` is a.e.-strongly measurable on `I` for `r ∈ I`; for each
  `r₀ ∈ I` and a.e. `s ∈ I`, `r ↦ K(r, s)` is continuous within `I` at `r₀`; and for each
  `r₀ ∈ I` there is `b` integrable on `I` with `‖K(r, s)‖ ω(s) ≤ b(s)` for a.e. `s ∈ I`, for all
  `r ∈ I` near `r₀`. Then `u` is continuous on `I`.
- **Uses:** none
- **Mathlib:** `AEStronglyMeasurable.integral_prod_right'`, `aestronglyMeasurable_of_tendsto_ae`,
  `norm_integral_le_of_norm_le`, `continuousWithinAt_of_dominated`, `cauchySeq_tendsto_of_complete`
- **Proof of (a).** Iterate `u₀ ∈ C ∩ ball(R)`, `uₙ₊₁ = Φuₙ`; all iterates lie in `C ∩ ball(R)`.
  Since `‖u₁ − u₀‖ ≤ 2R ω`, induction gives `‖uₙ₊₁ − uₙ‖ ≤ qⁿ 2R ω` on `I` (note `R ≥ 0` when `I`
  is nonempty, because `0 ≤ ‖u₀(r)‖ ≤ R ω(r)`; when `I` is empty everything is trivial), and
  so `‖uₘ − uₙ‖ ≤ qⁿ 2R ω/(1 − q)` for `m ≥ n`. For each `r ∈ I` the sequence `uₙ(r)` is Cauchy
  in `E`; let `v(r)` be its limit (and `v(r) = 0` off `I`). Letting `m → ∞`,
  `‖uₙ − v‖ ≤ qⁿ 2R ω/(1 − q)` on `I`, so `uₙ → v` weighted-uniformly and `v ∈ C`; also
  `‖v‖ ≤ R ω` on `I` by passing to the limit. Then `‖Φv − uₙ₊₁‖ = ‖Φv − Φuₙ‖ ≤ q qⁿ 2R ω/(1 − q)`
  on `I`, so `Φv(r) = lim uₙ₊₁(r) = v(r)` for `r ∈ I`. A-posteriori bound: if `v ∈ C ∩ ball(R)`
  and `‖Φv − v‖ ≤ δ ω`, then `D = sup_I ‖v − u‖/ω ≤ 2R` is finite, and
  `‖v − u‖ ≤ ‖v − Φv‖ + ‖Φv − Φu‖ ≤ (δ + qD) ω`, so `D ≤ δ + qD`, i.e. `D ≤ δ/(1 − q)` (if `δ < 0`
  and `I ≠ ∅` the hypothesis is impossible). Equivalently, iterate `D ↦ δ + qD` from `2R`.
- **Proof of (b).** Apply (a) with `q = 1/2`, `R = 2G`, `u₀ = 0`,
  `C = {u : u is a.e.-strongly measurable for volume restricted to I}`, and
  `Φu(r) = g(r) + ∫_I K(r, s) u(s) ds`.
  - *`C` is closed:* weighted-uniform convergence on `I` implies pointwise convergence on `I`,
    hence a.e. convergence for the restricted measure (`I` measurable), and a.e. limits of
    a.e.-strongly measurable functions are a.e.-strongly measurable.
  - *Integrability:* for `u ∈ C ∩ ball(R')` and `r ∈ I`, `s ↦ K(r, s)u(s)` is a.e.-strongly
    measurable on `I` (product of the measurable `K(r, ·)` and `u`), and
    `‖K(r, s)u(s)‖ ≤ R' ‖K(r, s)‖ ω(s)` for `s ∈ I`, an integrable majorant.
  - *`Φ` preserves `C`:* `(r, s) ↦ K(r, s)u(s)` is a.e.-strongly measurable on `I × I`
    (`K` jointly measurable, `u ∘ snd` measurable), so `r ↦ ∫_I K(r, s)u(s) ds` is a.e.-strongly
    measurable on `I` by Fubini's measurability lemma; add `g`.
  - *`Φ` preserves the ball:* `‖Φu(r)‖ ≤ G ω(r) + 2G ∫_I ‖K(r, s)‖ ω(s) ds ≤ 2G ω(r)`
    (`G ≥ 0` when `I` is nonempty).
  - *Contraction:* both integrals are integrable, so
    `‖Φu(r) − Φv(r)‖ = ‖∫_I K(r, s)(u − v)(s) ds‖ ≤ D ∫_I ‖K(r, s)‖ ω(s) ds ≤ (D/2) ω(r)`.

  This gives `u`. For uniqueness, a solution `v` with `‖v‖ ≤ D ω` lies in the ball of radius
  `R' = max(2G, D)`; (a) with radius `R'` (the same checks apply) gives a fixed point `u'`, and
  its a-posteriori bound with `δ = 0` gives `u = u'` and `v = u'` on `I`.
- **Proof of (c).** On `I`, `u = g + T` with `T(r) = ∫_I F(r, s) ds`, `F(r, s) = K(r, s)u(s)`.
  For `r` near `r₀` in `I`: `F(r, ·)` is a.e.-strongly measurable on `I`; for a.e. `s ∈ I`,
  `‖F(r, s)‖ ≤ ‖K(r, s)‖ D ω(s) ≤ D b(s)` (using `‖u(s)‖ ≤ D ω(s)` for `s ∈ I` and `D ≥ 0`);
  and for a.e. `s ∈ I`, `r ↦ F(r, s)` is continuous within `I` at `r₀`. Dominated convergence
  (`continuousWithinAt_of_dominated`) gives `T` continuous within `I` at `r₀`, so `u = g + T` is
  continuous within `I` at every `r₀ ∈ I`, i.e. continuous on `I`.
- **Downstream use** (replaces the former "derivative" clause). T2, T3, H1, H2 and V9 apply (b)
  and (c) to the *first-order system* for `Y = (u, r u')` (or `(u, u')`) with values in
  `E = ℝ² × ℝ²` or `ℝ × ℝ`, written by variation of constants against a fundamental matrix `Φ₀`
  of the model system: `K(r, s) = Φ₀(r) P Φ₀(s)⁻¹ A₁(s)` on one side of the diagonal and
  `−Φ₀(r)(1 − P)Φ₀(s)⁻¹ A₁(s)` on the other, `P` a projection. Bounds on `u'` are then part of the
  bound on `Y`, and the ODE follows from the integral equation by the fundamental theorem of
  calculus once (c) gives continuity. V1, whose equation is nonlinear, applies (a) with `C` the
  functions continuous on a compact interval and `ω = 1`.
- **Notes for the users** (from the audit of 13 Dec 2026).
  - *Per-component envelopes.* (b) has one scalar weight. Where components need different
    envelopes (T3: `(r⁻¹ + O(r⁻³), −r⁻³ + O(r⁻⁵))`; V9: `z = O(r⁻⁴)`, `z' = O(r⁻⁵)`), conjugate
    by a diagonal `D(r)`: `K̃(r, s) = D(r)⁻¹ K(r, s) D(s)`, `g̃ = D⁻¹ g`.
  - *Exponential columns at infinity* (T3, H2, V9). Use the model `u'' + u'/r − (2 + 1/(4r²))u = 0`
    with explicit solutions `r^{−1/2} e^{±√2 r}`, leaving an `O(r⁻²)` perturbation. With
    `e^{±√2 r}` alone, the `u'/r` term makes the kernel integral grow like `log(r/r₀)` and the
    hypothesis `∫ ‖K‖ ω ≤ ω/2` fails.
  - *From the integral equation back to the ODE.* Each of T2, T3, H1, H2, V9 must split the
    kernel `Φ₀(r) P Φ₀(s)⁻¹ A₁(s)` at the diagonal, check the hypotheses of (b), (c), and
    differentiate. A shared node for this (variation of constants with a projection, for
    first-order systems) is planned; it will be audited before use.
  - *V1* uses (a) with `C` the functions continuous **on** `I` (`ContinuousOn`), closed under
    uniform limits on `I` (`TendstoUniformlyOn.continuousOn`).
- **Status:** proved (13 Dec 2026), axioms std. Design and proof audited by a fresh subagent
  (13 Dec 2026): no critical or major problem in M2 itself; its findings are folded in above
  · **Risk:** med

### M3 — Second-derivative test
- **Lean:** `GLSolvability/Preliminaries/Analysis/Calculus/LocalExtr/SecondDeriv.lean`
- **Statement:** At an interior local maximum of a `C²` function `f : ℝ → ℝ`: `f' = 0`, `f'' ≤ 0`.
  At an interior local maximum of a `C²` function `u` on an open subset of `ℝ²`: `∇u = 0` and
  `∂ᵢ²u ≤ 0`, so `Δu ≤ 0`.
- **Uses:** none
- **Mathlib:** `IsLocalMax.hasFDerivAt_eq_zero`, `laplacian_eq_iteratedFDeriv_stdOrthonormalBasis`
- **Status:** proved (13 Dec 2026), axioms std: `SecondDeriv.lean` (one variable) and
  `LocalExtr/Laplacian.lean` (`D²u(x)(v, v)` and `Δu`) · **Risk:** low

### M4 — Fourier coefficients on circles
- **Lean:** `GLSolvability/Preliminaries/Analysis/Fourier/Circle.lean`
- **Statement:** (i) A continuous `2π`-periodic function with all coefficients zero is zero.
  (ii) The coefficients of `f'` are `ij f̂_j` for `C¹` periodic `f`. (iii) For `q(r,θ)` jointly
  `C²` on `(a,b) × ℝ`, `r ↦ q̂_j(r)` is `C²` with derivatives the coefficients of `∂_r q`,
  `∂_r² q`.
- **Uses:** none
- **Mathlib:** `AddCircle.fourierCoeff`, `AddCircle.span_fourier_closure_eq_top`,
  `hasDerivAt_integral_of_dominated_loc_of_deriv_le`
- **Status:** proved (13 Dec 2026), axioms std, with Mathlib's `AddCircle.fourierCoeffOn` on
  `[-π, π]`; (iii) is stated for `C¹` and is applied twice for `C²` · **Risk:** low

### M5 — Fejér kernel
- **Lean:** `GLSolvability/Preliminaries/Analysis/Fourier/Fejer.lean`
- **Statement:** `F_N(t) = (N+1)⁻¹ |∑_{ℓ=0}^N e^{iℓt}|² = ∑_{|j|≤N} (1 − |j|/(N+1)) e^{ijt}`
  satisfies `F_N ≥ 0` and `⨍ F_N = 1`. For continuous periodic `g`, `F_N * g → g` uniformly, and
  `(F_N * g)^_j = (1 − |j|/(N+1)) ĝ_j` for `|j| ≤ N` (zero otherwise).
- **Uses:** M4
- **Mathlib:** none (Fejér is not in Mathlib)
- **Status:** proved (13 Dec 2026), axioms std · **Risk:** low

### M6 — Laplacian in polar coordinates
- **Lean:** `GLSolvability/Preliminaries/Analysis/InnerProductSpace/LaplacianPolar.lean`
- **Statement:** For `u ∈ C²(ℝ² \ {0})` and `U(r,θ) = u(r cos θ, r sin θ)`:
  `Δu = U_rr + U_r/r + U_θθ/r²`. Also `∂_r`, `∂_θ` of a radial times angular product.
- **Uses:** none
- **Mathlib:** `laplacian_eq_iteratedFDeriv_stdOrthonormalBasis`, chain rule, `polarCoord`
- **Status:** proved (13 Dec 2026), axioms std: `EuclideanSpace.polar`, `laplacian_eq_polar`,
  `hasDerivAt_comp_polar_radial`, `hasDerivAt_comp_polar_angular`. The radial × angular product
  rule is a two-line consequence, left to its users. · **Risk:** low

### M7 — One-dimensional maximum principle
- **Lean:** `le_max_of_secondOrder_nonneg`, `le_of_secondOrder_comparison` ·
  `GLSolvability/Preliminaries/Analysis/ODE/MaximumPrinciple.lean`
- **Statement:** On `[a,b]`, if `u'' + β u' + γ u ≥ 0` on `(a,b)`, with `β` and `γ ≤ 0`
  continuous on the closed interval `[a,b]`, then `u ≤ max(0, u(a), u(b))`. A comparison form
  gives two-sided barrier bounds.
- **Uses:** M3
- **Proof:** perturb by `ε e^{αx}` with `α² − α sup|β| − sup|γ| > 0`, apply M3 at an interior
  positive maximum, and let `ε → 0`. (13 Dec 2026: the statement now asks for continuity on the
  closed interval, since the perturbation needs `β` and `γ` bounded. With `γ ≤ 0` alone, the
  unperturbed argument gives only `Lu ≤ 0` at the maximum, which is no contradiction.)
- **Status:** proved (13 Dec 2026), axioms std · **Risk:** low

### M8 — Weak maximum principle in ℝ² (Note §7(a))
- **Lean:** `GLSolvability/Preliminaries/Analysis/InnerProductSpace/MaximumPrinciple.lean`
- **Statement:** Let `Ω ⊂ ℝ²` be bounded and open, with `b` and `c ≤ 0` bounded on `Ω`, and let
  `u ∈ C²(Ω) ∩ C(Ω̄)`. If `Δu + b·∇u + c u ≥ 0` in `Ω`, then `sup_Ω̄ u ≤ max(0, sup_∂Ω u)`.
  Corollaries: comparison and uniqueness for the Dirichlet problem.
- **Uses:** M3
- **Proof:** perturb by `ε e^{α x₁}` with `α² − α‖b‖ − ‖c‖ > 0`, then apply M3 at an interior
  positive maximum.
- **Status:** proved (13 Dec 2026), axioms std: `le_of_laplacian_add_nonneg`,
  `le_of_laplacian_comparison`, for `Du(b)` the derivative along `b`, `‖b‖ ≤ B`, `-C ≤ c ≤ 0`, in
  any nontrivial finite-dimensional inner product space · **Risk:** low

### M9 — Logarithmic potential of a bounded density
- **Lean:** `GLSolvability/Preliminaries/Analysis/InnerProductSpace/LogPotential.lean`
- **Statement:** For bounded measurable `f` supported in `B̄_a`,
  `N f(x) = (2π)⁻¹ ∫ log|x−y| f(y) dy` is `C¹` on `ℝ²`, with
  `∇N f(x) = (2π)⁻¹ ∫ (x−y)/|x−y|² f(y) dy`. Moreover `|N f|, |∇N f| ≤ C_a ‖f‖_∞` on `B_{2a}`,
  `∇N f` is `α`-Hölder for each `α < 1` (constant `C_{a,α} ‖f‖_∞`), and
  `∫ N f · Δη = ∫ f η` for every test function `η`.
- **Uses:** M6, M16
- **Mathlib:** `integral_comp_polarCoord_symm`, `hasFDerivAt_integral_of_dominated_of_fderiv_le`
- **Proof:** local integrability of `log|z|` and `|z|⁻¹` in polar coordinates, then dominated
  differentiation. For the distributional identity: `∫ log|z| Δη(z) dz = 2π η(0)` by integration by
  parts in polar coordinates, then Fubini.
- **Status:** proved (13 Dec 2026), axioms std: `logPotential`, `logPotentialGrad`,
  `hasGradientAt_logPotential`, `contDiff_logPotential`, `exists_bound_logPotential`;
  `integral_log_norm_mul_laplacian`, `integral_logPotential_mul_laplacian` (test functions
  `C²` with compact support); `exists_holderWith_logPotentialGrad` (global `α`-Hölder bound,
  `α < 1`) · **Risk:** med

### M10 — Logarithmic potential of a Hölder density (Gilbarg–Trudinger Lemma 4.2 in 2D)
- **Lean:** `contDiffAt_logPotential_of_holderOnWith` ·
  `GLSolvability/Preliminaries/Analysis/InnerProductSpace/LogPotentialHolder.lean`
- **Statement:** Let `f : ℝ² → ℝ` be a.e.-strongly measurable with `|f| ≤ F` and
  `support f ⊆ closedBall 0 a` (the hypotheses of M9). If `f` is `β`-Hölder on `B(x₀, ρ)` with
  constant `C` and `β > 0`, then `N f = logPotential f` is `C²` at every `x ∈ B(x₀, ρ)` and
  `Δ N f (x) = f(x)`.
- **Uses:** M9
- **Also uses:** Green's identity (`integral_mul_laplacian_eq_integral_laplacian_mul`),
  `Laplacian.lean`; radial integrals by Mathlib's `integral_fun_norm_addHaar` (no ball-volume
  constant is needed). The statement is stronger than the old M10 (`C²` on all of `B(x₀, ρ)`,
  not `B(x₀, ρ/2)`); E4 and E5 apply it componentwise to `F χ`, which is bounded everywhere.
- **Mathlib:** `hasFDerivAt_integral_of_dominated_of_fderiv_le`, `hasFDerivAt_of_tendstoUniformlyOn`,
  `TendstoUniformlyOn` / `UniformCauchySeqOn.tendstoUniformlyOn_of_tendsto`,
  `contDiffAt_succ_iff_hasFDerivAt`, `IsOpen.ae_eq_zero_of_integral_contDiff_smul_eq_zero`,
  `HolderOnWith.continuousOn`, `integral_smul_fderiv_eq_neg_fderiv_smul_of_integrable` (the
  kernels are vector-valued), `ContDiffBump`, `Measure.eqOn_open_of_ae_eq`.
- **Notation.** `K(z) = z/|z|²` (`K(0) = 0`), so by M9 `∇N f = G` with
  `G(x) = (2π)⁻¹ ∫ K(x − y) f(y) dy` (`logPotentialGrad`), and `G` is continuous.
- **Proof.**
  0. *Reduction.* `C²` at a point and the value of `Δ` there are local, and for `x ∈ B(x₀, ρ)`
     the function `f` is `β`-Hölder on `B(x, ρ')` with `ρ' = ρ − |x − x₀| > 0`. So it suffices to
     show: `N f` is `C²` on `B(x₀, ρ/2)` and `Δ N f = f` there (then apply this with `x, ρ'`).
  1. *Regularised kernels.* Fix `η ∈ C^∞(ℝ)` with `0 ≤ η ≤ 1`, `η = 0` on `(−∞, 1]` and `η = 1` on
     `[2, ∞)`. For `ε > 0` let `k_ε(z) = η(|z|/ε) K(z)` (`k_ε = 0` on `B(0, ε)`). Then `k_ε` is
     `C^∞` on `ℝ²`, `k_ε = K` on `|z| ≥ 2ε`, `|k_ε(z)| ≤ |z|⁻¹`, and there is `C₀` independent of
     `ε` with `‖Dk_ε(z)‖ ≤ C₀ |z|⁻²` for `z ≠ 0` (from `‖DK(z)‖ ≤ 2|z|⁻²` and
     `|K(z)| |Dη_ε(z)| ≤ |z|⁻¹ ‖η'‖_∞ ε⁻¹ 1_{ε ≤ |z| ≤ 2ε} ≤ 2‖η'‖_∞ |z|⁻²`). In particular `k_ε`
     and `Dk_ε` are bounded (by `ε⁻¹` and `C₀ ε⁻²`).
  2. *Regularised gradients.* `v_ε(x) = (2π)⁻¹ ∫ k_ε(x − y) f(y) dy` is `C¹` on `ℝ²` with
     `Dv_ε(x) = (2π)⁻¹ ∫ Dk_ε(x − y) f(y) dy`: differentiate under the integral sign (`f` is
     integrable, being bounded with compact support, and `Dk_ε` is bounded and continuous), and
     `Dv_ε` is continuous by dominated convergence.
  3. *`v_ε → G` uniformly on `ℝ²`.* `G(x) − v_ε(x) = (2π)⁻¹ ∫ (K − k_ε)(x − y) f(y) dy` and
     `K − k_ε` vanishes off `B(0, 2ε)` with `|K − k_ε| ≤ |z|⁻¹`, so
     `|G(x) − v_ε(x)| ≤ (2π)⁻¹ F ∫_{|z| < 2ε} |z|⁻¹ dz = 2Fε` (polar coordinates, M16).
  4. *`Dv_ε` is uniformly Cauchy on `B(x₀, ρ/2)`.* Let `0 < ε' < ε < ρ/4` and `x ∈ B(x₀, ρ/2)`.
     The function `d = k_ε − k_ε'` is `C^∞` with support in `closedBall 0 (2ε)`, so
     `∫ Dd(x − y) dy = 0` (the integral of a derivative of a compactly supported `C¹` function,
     e.g. integration by parts against the constant `1` on the support). Hence
     `Dv_ε(x) − Dv_ε'(x) = (2π)⁻¹ ∫ Dd(x − y) (f(y) − f(x)) dy`. The integrand vanishes unless
     `|x − y| < 2ε < ρ/2`, in which case `y ∈ B(x₀, ρ)` and `|f(y) − f(x)| ≤ C |x − y|^β`; and
     `‖Dd(z)‖ ≤ 2C₀ |z|⁻²`. So
     `‖Dv_ε(x) − Dv_ε'(x)‖ ≤ (2π)⁻¹ 2C₀ C ∫_{|z| < 2ε} |z|^{β−2} dz = 2C₀ C (2ε)^β / β`,
     which tends to `0` with `ε`, uniformly in `x` (polar coordinates; `β > 0` makes
     `r^{β−1}` integrable on `(0, 2ε)`).
  5. *`G` is `C¹` on `B(x₀, ρ/2)`.* Take `ε_n = ρ/(8(n + 1))`. By step 4, `Dv_{ε_n}` converges
     uniformly on `B(x₀, ρ/2)` to some `H`, continuous as a uniform limit of continuous functions;
     by step 3, `v_{ε_n} → G` uniformly. On the open convex ball, uniform convergence of the
     functions and of their derivatives gives `HasFDerivAt G (H x) x` for `x ∈ B(x₀, ρ/2)`
     (`hasFDerivAt_of_tendstoUniformlyOn`). So `G` is `C¹` there.
  6. *`N f` is `C²` on `B(x₀, ρ/2)`.* `N f` is differentiable with `fderiv (N f) x = ⟪G x, ·⟫`
     (M9), a continuous linear image of `G`, hence `C¹` near each point of the ball; so `N f` is
     `C²` there (`contDiffAt_succ_iff_hasFDerivAt`).
  7. *`Δ N f = f` on `B(x₀, ρ/2)`.* Let `U = B(x₀, ρ/2)` and `φ ∈ C_c^∞` with `tsupport φ ⊆ U`.
     Green's identity (U open, `N f` `C²` on `U`) gives `∫ N f Δφ = ∫ Δ(N f) φ`, and M9 gives
     `∫ N f Δφ = ∫ f φ`. So `∫ φ (Δ N f − f) = 0` for all such `φ`. `Δ N f − f` is continuous on
     `U` (`N f` is `C²` there; `f` is Hölder, hence continuous, on `U`), hence locally integrable
     on `U`, so it vanishes a.e. on `U`
     (`IsOpen.ae_eq_zero_of_integral_contDiff_smul_eq_zero`), hence everywhere on `U` by
     continuity (Lebesgue measure charges every nonempty open set).
- **Remark.** This avoids Gilbarg–Trudinger's boundary integral and divergence theorem: the only
  integration by parts is that of step 4, for a compactly supported smooth function. No formula
  for `D²N f` is needed: step 5 gets the derivative as a uniform limit.
- **Audit** (fresh subagent, 13 Dec 2026): statement true, every step correct; minor fixes
  folded in (the easy constant in step 1 is `3`, not `2`; cutoff by a fixed `ContDiffBump`
  rescaled as `k_ε(z) = ε⁻¹ k₁(ε⁻¹ z)`; only pointwise convergence is needed in step 5; the
  integrability of `Δ N f · φ` in step 7 is proved from continuity on `tsupport φ`).
- **Status:** proved (13 Dec 2026), axioms std · **Risk:** med (was high)

### M11 — Weyl's lemma in ℝ²
- **Lean:** `GLSolvability/Preliminaries/Analysis/InnerProductSpace/Harmonic/Weyl.lean`
- **Statement:** If `u ∈ L¹_loc(Ω)` and `∫ u Δη = 0` for all `η ∈ C_c^∞(Ω)`, then `u` agrees almost
  everywhere with a smooth harmonic function on `Ω`.
- **Uses:** none
- **Mathlib:** `HarmonicOnNhd.circleAverage_eq` (mean value on ℂ, transported),
  `HasCompactSupport.contDiff_convolution_left`, `ContDiffBump.convolution_tendsto_right`,
  `ae_eq_zero_of_integral_contDiff_smul_eq_zero`
- **Proof:** mollify with radial bumps. Each `u_ε` is smooth and harmonic, and the mean value
  property gives `u_ε = u_δ` on common domains.
- **Status:** proved (13 Dec 2026), axioms std:
  `exists_harmonicOnNhd_ae_eq_of_integral_mul_laplacian_eq_zero` (`LocallyIntegrableOn u Ω`,
  smooth compactly supported test functions; the representative is `ContDiffOn ℝ ∞` and
  `HarmonicOnNhd` on `Ω`) · **Risk:** med

### M12 — Removable point for bounded harmonic functions
- **Lean:** `GLSolvability/Preliminaries/Analysis/InnerProductSpace/Harmonic/RemovablePoint.lean`
- **Statement:** A bounded `C²` function with `Δu = 0` on `B_a \ {0}` extends to a harmonic
  function on `B_a`.
- **Uses:** M11, M4, M6, M16
- **Proof:** The circle mean `ū` satisfies `(r ū')' = 0`, so `ū = c₁ + c₂ log r`, and boundedness
  gives `c₂ = 0`. Hence `∫ u Δη = 0` for all test functions on `B_a` (use radial cutoffs and Green's
  identity on annuli). Then apply M11.
- **Status:** proved (13 Dec 2026), axioms std, at the origin: `exists_circleMean_eq_add_mul_log`,
  `exists_circleMean_eq_const_of_bounded` (`Harmonic/CircleMean.lean`) and
  `exists_harmonicOnNhd_eqOn_of_bounded` (`Harmonic/RemovablePoint.lean`; for real-valued
  `u`, so E5 applies it to real and imaginary parts) · **Risk:** med

### M13 — Interior gradient bound for harmonic functions
- **Lean:** `GLSolvability/Preliminaries/Analysis/InnerProductSpace/Harmonic/Gradient.lean`
- **Statement:** If `v` is harmonic on `B(x,ρ)` and bounded, then `|∇v(x)| ≤ C ρ⁻¹ sup |v|`.
- **Uses:** none
- **Mathlib:** `InnerProductSpace.HarmonicOnNhd.exists_analyticOnNhd_ball_re_eq`,
  `HarmonicContOnCl.circleAverage_poissonKernel_smul`
- **Status:** proved (13 Dec 2026), axioms std, with `C = 2`:
  `norm_gradient_le_of_harmonicOnNhd` (`InnerProductSpace.HarmonicOnNhd v (ball x ρ)`,
  `|v| ≤ M` ⟹ `‖gradient v x‖ ≤ 2M/ρ`) · **Risk:** low

### M14 — Diagonal Arzelà–Ascoli on an exhaustion
- **Lean:** `GLSolvability/Preliminaries/Topology/UniformSpace/AscoliExhaustion.lean`
- **Statement:** If `Ω_n ↑ Ω` are open and `u_n : Ω_n → ℝᵐ` are locally uniformly bounded and
  locally equi-Lipschitz (on each compact `K ⊂ Ω`, eventually), then a subsequence converges
  locally uniformly on `Ω`.
- **Uses:** none
- **Mathlib:** `arzela_ascoli`, `CompactExhaustion`
- **Status:** proved (13 Dec 2026), axioms std: `exists_tendstoLocallyUniformlyOn_subseq`, for
  total functions `u n : E → F` with eventual bounds and Lipschitz constants on each compact
  `K ⊆ Ω` (so the sets `Ω_n` of E6 need not be monotone); the limit is Lipschitz on each compact
  · **Risk:** low

### M15 — Weak derivatives of uniform limits (Note §6 (A4) bridge)
- **Lean:** `GLSolvability/Preliminaries/Analysis/Calculus/Rademacher/WeakLimit.lean`
- **Statement:** If `C¹` functions `u_n → u` locally uniformly with locally uniformly bounded
  gradients, then `u` is locally Lipschitz, and for continuous compactly supported `g`,
  `∫ ∂ⱼu_n · g → ∫ ∂ⱼu · g`, where `∂ⱼu` is the a.e. derivative.
- **Uses:** none
- **Mathlib:** `LipschitzWith.ae_differentiableAt`, `integral_lineDeriv_mul_eq`
- **Status:** proved (13 Dec 2026), axioms std, with eventual derivative bounds on each compact
  (as in M14): `locallyLipschitzOn_of_tendstoLocallyUniformlyOn`,
  `ae_differentiableAt_of_tendstoLocallyUniformlyOn`,
  `tendsto_integral_fderiv_mul_of_tendstoLocallyUniformlyOn` · **Risk:** low
- **Cleanup (15 Dec 2026):** the first two now take values in any real normed space
  (finite-dimensional for the second), replacing the vector-valued private copies in
  `WeakLimitOperator.lean`; every real-valued use is unchanged.

### M16 — Lebesgue measure on `EuclideanSpace ℝ (Fin 2)` in polar coordinates
- **Lean:** `GLSolvability/Preliminaries/MeasureTheory/Integral/EuclideanPolar.lean`
- **Statement:** For `f : EuclideanSpace ℝ (Fin 2) → E`,
  `∫ f = ∫_{(0,∞) × (−π,π)} f(r cos θ, r sin θ) r d(r,θ)`, with the matching integrability
  statement and Fubini in `(r, θ)`.
- **Uses:** none
- **Mathlib:** `PiLp.volume_preserving_ofLp`, `MeasureTheory.volume_preserving_finTwoArrow`,
  `integral_comp_polarCoord_symm`
- **Status:** proved (13 Dec 2026), axioms std · **Risk:** low

### M17 — Uniqueness for second-order linear ODEs
- **Lean:** `eqOn_zero_of_secondOrderLinear` ·
  `GLSolvability/Preliminaries/Analysis/ODE/SecondOrderLinear.lean`
- **Statement:** Let `p`, `q`, `y`, `y'` be continuous on `[a, b]`, with right derivatives
  `y' = (y)'` and `(y')' = −(p y' + q y)` on `[a, b)`. If `y(a) = y'(a) = 0`, then `y = 0` on
  `[a, b]`.
- **Uses:** none
- **Mathlib:** `ODE_solution_unique_of_mem_Icc_right`, `IsCompact.exists_bound_of_continuousOn`,
  `HasDerivWithinAt.prodMk`
- **Proof:** apply `ODE_solution_unique_of_mem_Icc_right` to the system
  `(y, y')' = (y', −(p y' + q y))` on `ℝ × ℝ` and to the zero solution. The right-hand side is
  Lipschitz in the state with constant `1 + sup |p| + sup |q|`.
- **Note:** added on 13 Dec 2026 for step 2 of V6. It is the uniqueness half of M1 in the scalar
  second-order case, and M1 may reuse it.
- **Status:** proved (13 Dec 2026), axioms std · **Risk:** low

### M18 — Variation of constants with a projection
- **Lean:** `variationOfConstants`, `hasDerivAt_variationOfConstants`, `splitKernel`,
  `integral_splitKernel_apply`, `hasDerivAt_of_eq_add_integral_splitKernel`,
  `aestronglyMeasurable_splitKernel`, `ae_continuousWithinAt_splitKernel`, `splitKernel_eq_comp`,
  `columnsCLM` (with `_apply`, `hasDerivAt_`, `continuousOn_`, `isInvertible_`),
  `continuousOn_inverse` ·
  `GLSolvability/Mathlib/Analysis/ODE/VariationOfConstants.lean` (removed on 17 Dec 2026; last
  version in commit `87822eb`)
- **Why** (M2 audit, 13 Dec 2026). T2, T3, H1, H2, V9, Z2 and Z3 each build solutions of a
  perturbed linear system `Y' = A Y + B Y + g` from the weighted integral equation of M2 (b) with a
  kernel split at the diagonal, and each must then show that the solution of the integral equation
  solves the ODE. This node does that once.
- **Statement.** `E, E'` Banach spaces; `Φ : ℝ → (E' →L E)`, `Ψ : ℝ → (E →L E')`,
  `A, B : ℝ → (E →L E)`, `P : E' →L E'`, `I ⊆ ℝ`.
  `VoC_I(h)(r) = Φ(r) (∫_{I ∩ (−∞, r)} P Ψ(s) h(s) ds − ∫_{I ∩ (r, ∞)} (1 − P) Ψ(s) h(s) ds)`.
  (a) If `I` is a neighbourhood of `r`, `Φ'(r) = A(r) Φ(r)`, `Φ(r) Ψ(r) = 1`, `s ↦ Ψ(s) h(s)` is
      continuous on `I`, `P Ψ h` is integrable on `I ∩ (−∞, r)` and `(1 − P) Ψ h` on
      `I ∩ (r, ∞)`, then `Y = VoC_I(h)` has `Y'(r) = A(r) Y(r) + h(r)`.
  (b) With the split kernel `K(r, s) = Φ(r) P Ψ(s) B(s)` for `s < r` and
      `−Φ(r) (1 − P) Ψ(s) B(s)` for `s ≥ r`: if `I` is measurable and the two pieces of
      `Ψ B u` are integrable as in (a), then `∫_I K(r, s) u(s) ds = VoC_I(B u)(r)`.
  (b′) **Combination.** If `u = g + ∫_I K(·, s) u(s) ds` on `I` with absolutely convergent
      integrals, `I` is a neighbourhood of `r`, `Ψ Φ = 1` on `I` and `Φ(r) Ψ(r) = 1`,
      `Φ' = A Φ` and `g' = A g + g₀` at `r`, and `Ψ, B, u` are continuous on `I`, then
      `u'(r) = A(r) u(r) + B(r) u(r) + g₀`. (Covers `g = Φ c` and forced problems.)
  (c) If `I` is measurable and `Φ, Ψ, B` are continuous on `I`, then `K` is a.e.-strongly
      measurable for `vol|_I ⊗ vol|_I` and each `K(r, ·)` for `vol|_I` (hypotheses `hK`, `hKr`
      of M2 (b)); and `∀ r₀ ∈ I, ∀ᵐ s ∂ vol|_I, r ↦ K(r, s)` is continuous within `I` at `r₀`
      (hypothesis `hKc` of M2 (c)). Transport: if `s < r ↔ s < ρ` and `Ψ(ρ) Φ(ρ) = 1`, then
      `K(r, s) = Φ(r) Ψ(ρ) K(ρ, s)`, which with continuity of `Φ` gives the domination `hKd`.
  (d) `columnsCLM y r : (ι → ℝ) →L E`, `c ↦ ∑ c_i y_i(r)`: if every column solves `y' = A y`,
      then `Φ' = A Φ`; continuous columns give a continuous `Φ`; linearly independent columns,
      `card ι = dim E`, give an invertible `Φ(r)` (for K3: every `r > 0`). If `Φ` is continuous on
      `I` and invertible at each point, `r ↦ Φ(r)⁻¹` (`ContinuousLinearMap.inverse`) is continuous
      on `I`; the identities are Mathlib's `IsInvertible.self_comp_inverse`, `inverse_comp_self`.
  *How users combine them:* with `Φ` built from a basis of homogeneous solutions (e.g. K3 in
  first-order form) and `Ψ = Φ⁻¹` (by (d)), a solution of `u = Φ c + VoC_I(g) + ∫_I K(·, s) u(s) ds`
  from M2 (b), (c) (hypotheses from (c)) satisfies `u = Φ c + VoC_I(B u + g)` by (b) and linearity,
  hence `u' = (A + B) u + g` at interior points of `I` by (a).
- **Uses:** none
- **Proof.**
  (a) For `ρ` near `r`, `Y(ρ) = Φ(ρ) (c + G(ρ))` with
      `G(ρ) = ∫_{I ∩ (−∞, ρ)} f₁ − ∫_{I ∩ (ρ, ∞)} f₂`, `f₁ = P Ψ h`, `f₂ = (1 − P) Ψ h`. Choose
      `ε > 0` with `[r − ε, r + ε] ⊆ I`. For `|ρ − r| < ε`:
      `∫_{I ∩ (−∞, ρ)} f₁ = ∫_{I ∩ (−∞, r − ε)} f₁ + ∫_{r−ε}^{ρ} f₁` and
      `∫_{I ∩ (ρ, ∞)} f₂ = ∫_{I ∩ (r + ε, ∞)} f₂ + ∫_{ρ}^{r+ε} f₂` (the integrands are continuous on
      `[r − ε, r + ε]`, hence integrable there; the boundary points are null). By the FTC
      (`intervalIntegral.integral_hasDerivAt_right`, continuity at `r`), `G'(r) = f₁(r) + f₂(r)
      = Ψ(r) h(r)`. The product rule for `ρ ↦ Φ(ρ) v(ρ)` (`HasDerivAt.clm_apply`) gives
      `Y'(r) = Φ'(r)(c + G(r)) + Φ(r) Ψ(r) h(r) = A(r) Y(r) + h(r)`.
  (b) Split `I = (I ∩ (−∞, r)) ∪ (I ∩ [r, ∞))` (`setIntegral_union`); on the first piece
      `K(r, s) u(s) = Φ(r) (P Ψ(s) B(s) u(s))`, on the second `−Φ(r) ((1 − P) Ψ(s) B(s) u(s))`, and
      `I ∩ [r, ∞)` differs from `I ∩ (r, ∞)` by a null set. Pull `Φ(r)` out of the integrals
      (`ContinuousLinearMap.integral_comp_comm`).
  (c) `vol|_I ⊗ vol|_I = (vol ⊗ vol)|_{I × I}` (`Measure.prod_restrict`). On `I × I` each branch of
      `K` is continuous (composition of continuous maps), and the sets `{s < r}`, `{s ≥ r}` are
      measurable, so `K` is a.e.-strongly measurable (`ContinuousOn.aestronglyMeasurable` and a
      piecewise argument). Same for `K(r, ·)`. For `s ≠ r₀`, the branch of `K(r, s)` is constant for
      `r` near `r₀`, and `Φ` is continuous within `I` at `r₀`.
  (b′) Left inverse: `Ψ(ρ) K(ρ, s) = ± (P or 1 − P) Ψ(s) B(s)`, so the integrability of `K(ρ, ·) u`
      on `I` gives that of the two pieces (scratch proof in the audit); (b) at every `ρ` near `r`
      gives `u =ᶠ g + VoC(B u)`; add the derivatives ((a) and `hg`) and use `congr_of_eventuallyEq`.
  (d) Columns: `ContinuousLinearEquiv.piRing`, `hasDerivAt_pi`; invertibility from linear
      independence and the dimension count (`LinearIndependent` gives injectivity, finite
      dimension gives bijectivity). Inverse:
      `ContinuousLinearMap.IsInvertible.contDiffAt_map_inverse` (`n = 0`) composed with `Φ` (within
      `I`).
- **Audit** (fresh subagent, 13 Dec 2026): all statements true (proved in scratch:
  `audit-M18-b..e.lean`, std axioms). It asked for the combination lemma, the column builder and
  the transport identity; all are included above. Possible later additions if V9/Z3 need them:
  the converse (a solution of `Y' = A Y + h` is `Φ c + VoC(h)`, from (a) and M1), and
  `ContinuousOn (VoC g₀) I`.
- **Status:** proved (13 Dec 2026), axioms std; **removed** on 17 Dec 2026 at the author's
  request, since none of the five theorems uses it: T2, T3, H1, H2, V9, Z2 and Z3 were proved by
  other routes (see their notes). · **Risk:** low

---

## Chapter E — Elliptic toolkit (layer 2, `Proof/Elliptic/`)

### E1 — Gradient bound for the Poisson equation
- **Lean:** `GLSolvability.gradient_le_of_laplacian` · `Proof/Elliptic/GradientLaplace.lean`
- **Statement:** If `u ∈ C²(B(x,ρ))` is bounded and `Δu = g` is bounded and continuous, then
  `|∇u(x)| ≤ C (ρ⁻¹ sup|u| + ρ sup|g|)`.
- **Uses:** M9, M11, M13
- **Proof:** Prove the case `ρ = 1`, `x = 0` and rescale, since M9's constant `C_a` is not scale
  invariant. Then `u − N[g 1_{B_{1/2}}]` is distributionally harmonic by M9, hence harmonic by M11.
  Apply M13 to it and M9 to the potential.
- **Status:** proved (13 Dec 2026), axioms std, stated with `|Δu| ≤ G` on `B(x, ρ)` (for
  `u ∈ C²` the hypothesis "`Δu = g` bounded and continuous" says exactly this) · **Risk:** med

### E2 — Note §6 (A3): interior gradient estimate with drift
- **Lean:** `GLSolvability.interior_gradient_estimate` · `Proof/Elliptic/InteriorGradient.lean`
- **Statement:** For `m ∈ {1,2}` and `Λ > 0` there is `K(Λ)` such that if `u ∈ C²(B₁; ℝᵐ)` is
  bounded and `Δu + ∑ⱼ Bⱼ ∂ⱼu + Q u = f` with continuous matrix coefficients `|Bⱼ|, |Q| ≤ Λ` and
  bounded `f`, then `|∇u(0)| ≤ K(Λ) (sup|u| + sup|f|)`.
- **Uses:** E1
- **Proof:** Apply E1 to `Δu = f − B·∇u − Qu` on the discs `B(x, ε d(x))`, with the weighted
  seminorm `sup d(x)|∇u(x)|` on `B_{1−δ}`. Absorb with `ε = ε(Λ)` and let `δ → 0`.
- **Status:** proved (13 Dec 2026), axioms std, for `u` valued in any finite-dimensional real
  inner product space `F` (so `ℝ` and `ℂ ≅ ℝ²`), with `K = K(F, Λ)`; no continuity of the
  coefficients is needed, and `δ = 1/2` replaces the limit `δ → 0` · **Risk:** med

### E3 — Scaled form of (A3)
- **Lean:** `GLSolvability.interior_gradient_estimate_scaled` · `Proof/Elliptic/InteriorGradientScaled.lean`
- **Statement:** On `B(x,s)`, if `s|Bⱼ| ≤ Λ` and `s²|Q| ≤ Λ`, then
  `|∇u(x)| ≤ K(Λ) (s⁻¹ sup|u| + s sup|f|)`.
- **Uses:** E2
- **Status:** proved (13 Dec 2026), axioms std, with `K = K(F, Λ)` as in E2 · **Risk:** low

### E4 — Note §6 (A4): regularity of Lipschitz weak solutions
- **Lean:** `GLSolvability.contDiffOn_of_weak_solution` · `Proof/Elliptic/Regularity.lean`
- **Statement:** Let `Ω ⊆ ℝ²` be open and `F` a finite-dimensional real inner product space (`ℝ`
  or `ℂ ≅ ℝ²` in the paper). Let `u : ℝ² → F` be locally Lipschitz on `Ω` (each `x ∈ Ω` has a
  neighbourhood on which `u` is Lipschitz), and `Bⱼ, Q : ℝ² → (F →L[ℝ] F)` (`j = 1, 2`),
  `f : ℝ² → F` Hölder near each point of `Ω` (some exponent `> 0`, which may vary). Suppose that
  for every `η ∈ C_c^∞(ℝ²; ℝ)` with `tsupport η ⊆ Ω`,
  `∫ (Δη · u + η · (∑ⱼ Bⱼ ∂ⱼu + Q u)) = ∫ η · f`, where `∂ⱼu(x) = Du(x) eⱼ` (`fderiv`; it is the
  a.e. derivative, and `0` where `u` is not differentiable). Then `u ∈ C²(Ω)` and
  `Δu + ∑ⱼ Bⱼ ∂ⱼu + Q u = f` at every point of `Ω`.
- **Design note.** The old text asked for `m ≤ 2` components; any finite-dimensional `F` works, as
  in E2. The drift term uses the a.e. derivative, because E6 produces a locally Lipschitz limit
  and passes to the limit in `∫ ∂ⱼuₙ · g` with M15 (proved for exactly this). Scalar test functions
  with vector-valued integrals are equivalent to vector-valued test functions.
- **Uses:** M9, M10, M11
- **Proof.** Fix `x₀ ∈ Ω`. Choose `r > 0` with `closedBall x₀ r ⊆ Ω` and inside the neighbourhoods
  where `u` is `L`-Lipschitz and `Bⱼ, Q, f` are Hölder; lower all exponents to a common
  `β ∈ (0, 1/2]` (`HolderOnWith.of_le`, valid on bounded sets). Let `S = ball x₀ r` (open, as in
  E1). Fix an orthonormal basis `(eᵢ)` of `F` and write `uᵢ = ⟪eᵢ, u⟫`.
  1. *A bounded right-hand side.* Put `G = f − ∑ⱼ Bⱼ ∂ⱼu − Q u`. On `S`, `‖Du‖ ≤ L` at every point
     (`norm_fderiv_le_of_lipschitzOn`, which also covers points where `u` is not differentiable),
     and `Bⱼ, Q, f, u` are bounded on `closedBall x₀ r` (continuous on a compact set); so `G` is
     bounded on `S`. Measurability: `(measurable_fderiv ℝ u).aestronglyMeasurable` with
     `apply_continuousLinearMap` and `aestronglyMeasurable_comp₂` (`F` has no `MeasurableSpace`);
     for functions that are junk outside `Ω`, write `η • w = η • Ω.indicator w`
     (`aestronglyMeasurable_indicator_iff`). The weak equation gives `∫ uᵢ Δη = ∫ ⟪eᵢ, G⟫ η` for
     test functions supported in `S` (pair with `innerSL ℝ eᵢ`,
     `integral_comp_comm`).
  2. *Weak Poisson lemma* (new shared lemma, `WeakPoisson.lean`). If `U ⊆ S` with `U` open and `S`
     bounded and measurable, `v` is continuous on `U`, `g` is bounded and a.e.-strongly measurable
     on `S`, and `∫ v Δη = ∫ g η` for tests in `U`, then `v = H + N(1_S g)` on `U` with `H` smooth
     and harmonic on `U`. Proof: by M9, `∫ N(1_S g) Δη = ∫ 1_S g η = ∫ g η`, so `v − N(1_S g)` is
     weakly harmonic on `U`; M11 gives a smooth harmonic `H` equal to it a.e. on `U`, hence
     everywhere on `U` by continuity (`ae_restrict_iff'`, `Measure.eqOn_open_of_ae_eq`). Apply it
     with `U = S`, `v = uᵢ`, `g = ⟪eᵢ, G⟫`: `uᵢ = Hᵢ + N gᵢ` on `S`, where `gᵢ = 1_S ⟪eᵢ, G⟫`.
  3. *`Du` is Hölder near `x₀`.* So `uᵢ` is `C¹` on `S` with `∇uᵢ = ∇Hᵢ + ∇N gᵢ`. `∇N gᵢ` is
     `β`-Hölder on `ℝ²` (M9, `exists_holderWith_logPotentialGrad`), and `∇Hᵢ` is Lipschitz on the
     convex compact `closedBall x₀ (r/2)` (`Convex.lipschitzOnWith_of_nnnorm_fderiv_le`, second
     derivatives bounded there), hence `β`-Hölder on `ball x₀ (r/2)`. So `Du` is bounded and
     `β`-Hölder on `ball x₀ (r/2)`, and `∂ⱼu` is the classical derivative there.
  4. *`G` is Hölder near `x₀`.* `u` is Lipschitz, hence `β`-Hölder, on the bounded ball. Sums of
     `β`-Hölder maps on a set, and `x ↦ T(x) v(x)` for bounded `β`-Hölder `T` and `v` (constant
     `C_T M_v + M_T C_v`), are `β`-Hölder. Mathlib has `HolderWith.add` but no `HolderOnWith.add`
     and no product lemma: add them (via `HolderWith.restrict_iff` or a `holderOnWith_of_dist_le`
     helper) in `GLSolvability/Preliminaries/Topology/MetricSpace/Holder.lean`. So each `⟪eᵢ, G⟫` is
     `β`-Hölder on `ball x₀ (r/2)`.
  5. *`u ∈ C²` near `x₀`.* `gᵢ` is bounded, measurable, supported in `closedBall 0 (‖x₀‖ + r)`, and
     on `ball x₀ (r/2)` equal to `⟪eᵢ, G⟫`, so `β`-Hölder there (transfer the Hölder bound to the
     indicator by hand). M10 gives `N gᵢ ∈ C²` on `ball x₀ (r/2)` with `Δ N gᵢ = ⟪eᵢ, G⟫` there.
     With step 2, `uᵢ = Hᵢ + N gᵢ` is `C²` there and `Δuᵢ = ⟪eᵢ, G⟫` (`ΔHᵢ = 0`).
  6. *Conclusion.* `u = ∑ᵢ uᵢ eᵢ` is `C²` at `x₀` (`b.repr`, `contDiffAt_euclidean`), and
     `Δu = ∑ᵢ (Δuᵢ) eᵢ = G` there (`ContDiffAt.laplacian_CLM_comp_left` with `innerSL ℝ eᵢ`). With
     the classical `∂ⱼu` this is `Δu + ∑ⱼ Bⱼ ∂ⱼu + Q u = f` at `x₀`.
- **Files.** `GLSolvability/Preliminaries/Topology/MetricSpace/Holder.lean` (Hölder helpers, ~100 lines),
  `GLSolvability/Preliminaries/Analysis/InnerProductSpace/WeakPoisson.lean` (step 2, ~60 lines, stated
  on an open `U ⊆ S` so that E5 can use it on a punctured disc), `Proof/Elliptic/Regularity.lean`
  (~350 lines).
- **Mathlib:** `norm_fderiv_le_of_lipschitzOn`, `measurable_fderiv`, `Measure.eqOn_open_of_ae_eq`,
  `HolderOnWith.of_le`, `HolderWith.restrict_iff`, `Convex.lipschitzOnWith_of_nnnorm_fderiv_le`,
  `stdOrthonormalBasis`, `contDiffAt_euclidean`, `ContDiffAt.laplacian_CLM_comp_left`; project: M9
  (`integral_logPotential_mul_laplacian`, `hasGradientAt_logPotential`,
  `exists_holderWith_logPotentialGrad`), M10 (`contDiffAt_logPotential_of_holderOnWith`), M11
  (`exists_harmonicOnNhd_ae_eq_of_integral_mul_laplacian_eq_zero`), `Laplacian.lean`.
- **Audit** (fresh subagent, 13 Dec 2026): statement true, no critical or major problem in E4;
  the proof above incorporates its simplifications (one weak-Poisson step instead of two) and
  lemma corrections. For E6: turning M15 (real-valued) into the vector-valued `hweak` needs about
  100 lines of glue (componentwise expansion, a globally continuous weight, `fderiv ⟪eᵢ, u⟫ =
  ⟪eᵢ, fderiv u ·⟫` a.e., a componentwise Green identity); budget it in E6.
- **Status:** proved (13 Dec 2026), axioms std · **Risk:** med

### E5 — Removable origin for `L`
- **Lean:** `exists_contDiffOn_eqOn_of_laplacian_bounded` ·
  `GLSolvability/Preliminaries/Analysis/InnerProductSpace/RemovablePoisson.lean` (Mathlib candidate);
  `GLSolvability.linearizedOp_removable_origin`,
  `GLSolvability.linearizedOp_removable_origin_of_locallyHolder` ·
  `Proof/Elliptic/RemovableOrigin.lean`
- **Statement:** If `φ` is `C²` and bounded on `B_a \ {0}`, `h` is Hölder near each point of
  `B_a`, and `Lφ = h` on `B_a \ {0}`, then for some `c ∈ ℂ` the function `φ` updated to `c` at `0`
  (`Function.update φ 0 c`) is `C²` on `B_a` and satisfies `Lφ = h` on `B_a`. (`c` is unique: it is
  the limit of `φ` at `0`.) The Hölder hypothesis has E4's form
  `∀ x ∈ B_a, ∃ U ∈ 𝓝 x, ∃ C β, 0 < β ∧ HolderOnWith C β h U`; `LocallyHolder h` implies it.
- **Uses:** E4, M9, M12, V10
- **Also uses:** S4 (the definition `linearizedOp`).
- **Design change** (autonomous, 13 Dec 2026). The old proof (`φ − N[gχ]` harmonic off `0` by M10,
  then M12, then M10 again at `0`) needs `g = Δφ` Hölder off `0` and a Hölder algebra for `g`. E4
  (proved) already contains the weak Poisson lemma (stated on an open `U ⊆ S` "so that E5 can use it
  on a punctured disc") and the upgrade from Lipschitz weak solutions to `C²`. So: weak Poisson +
  M12 give a `C¹` extension that solves the equation weakly across `0`, and E4 makes it classical.
  M10 is used only through E4.
- **Proof.**
  *Part 1, real-valued* (`exists_contDiffOn_eqOn_of_laplacian_bounded`). If `a ≤ 0`, `ball 0 a = ∅`:
  take `v = u` (the test function vanishes). Let `a > 0`, `B = ball 0 a`, `U = B \ {0}` (open).
  1. *Weak equation on `U`.* For `η` smooth with compact support in `U`, Green's identity
     (`integral_mul_laplacian_eq_integral_laplacian_mul`, `GreenIdentity.lean`, on the open set `U`;
     `η` is `C²`) and `hΔ` give `∫ u Δη = ∫ Δu η = ∫ g η` (`integral_congr` on `tsupport η ⊆ U`:
     off `tsupport η` both integrands vanish).
  2. *Weak Poisson.* Let `g' = {0}ᶜ.indicator g` (equal to `g` on `U`, bounded by `max G 0` on
     `B`, a.e.-strongly measurable on `B`: continuous on `U`, and `{0}` is null). Apply
     `exists_harmonicOnNhd_eqOn_add_logPotential` with `U ⊆ S := B`, `v = u` (continuous on `U`):
     `u = H + N(1_B g')` on `U`, `H` smooth and harmonic on `U`. (The weak equation for `g'` equals
     that for `g`, since `g' = g` a.e.)
  3. *Removable point.* `N(1_B g')` is `C¹` on `ℝ²` (M9, `contDiff_logPotential`), so bounded on the
     compact `closedBall 0 a`; with `|u| ≤ M` on `U`, `H` is bounded on `U`. M12
     (`exists_harmonicOnNhd_eqOn_of_bounded`) gives `H̃` harmonic on `B` with `H̃ = H` on `U`.
  4. *Extension.* `v = H̃ + N(1_B g')`: `C¹` on `B` (`HarmonicOnNhd.contDiffOn` gives `C²`), and
     `v = u` on `U`.
  5. *Weak equation on `B`.* For `η` smooth with compact support in `B`:
     `∫ H̃ Δη = ∫ ΔH̃ η = 0` (Green on `B`; `ΔH̃ = 0`), and `∫ N(1_B g') Δη = ∫ 1_B g' η`
     (M9, `integral_logPotential_mul_laplacian`, with `η` `C²`) `= ∫ g η` (on `tsupport η ⊆ B`,
     `1_B g' = g` off `0`, a null set). Integrability: both integrands are continuous with compact
     support. So `∫ v Δη = ∫ g η`.
  *Part 2, `L`* (`linearizedOp_removable_origin`). Assume `a > 0` (else `ball 0 a = ∅`). Let
  `Q x : ℂ →L[ℝ] ℂ`, `Q x z = (1 − ‖W x‖²) z − 2 ⟪W x, z⟫_ℝ W x`
  (`(1 − ‖W x‖²) • ContinuousLinearMap.id ℝ ℂ − 2 • (innerSL ℝ (W x)).smulRight (W x)`), so
  `linearizedOp w φ x = Δφ x + Q x (φ x)`. `Q` is `C^∞` (V10), hence locally Lipschitz, hence
  Hölder with exponent `1` near each point (`ContDiffAt.exists_lipschitzOnWith`,
  `LipschitzOnWith.holderOnWith`).
  6. *Smaller disc.* Let `a' = a/2`, `B' = ball 0 a'`. On `closedBall 0 a'` (compact), `h` and `W`
     are continuous, hence bounded; `‖φ‖ ≤ M`. So `G := h − Qφ` is continuous and bounded on
     `B' \ {0}`, and `Δφ = G` there (`heq`).
  7. *Components.* Apply part 1 on `B'` to `u = Re ∘ φ`, `g = Re ∘ G` and to `Im`: `Re ∘ φ` is `C²`
     off `0` with `Δ(Re ∘ φ) = Re (Δφ)` (`ContDiffAt.laplacian_CLM_comp_left` with
     `Complex.reCLM`, `Complex.imCLM`). Get `v₁`, `v₂`; set `φ̃ = v₁ + v₂ I`. Then `φ̃` is `C¹` on
     `B'` (so locally Lipschitz: `ContDiffAt.exists_lipschitzOnWith`) and `φ̃ = φ` on `B' \ {0}`.
  8. *Weak form for E4.* For `η` smooth with compact support in `B'`:
     `∫ Δη • φ̃ = ∫ η • G` (real and imaginary parts from part 1: `integral_re`, `integral_im` or
     `Complex.ext`), and `G = h − Qφ̃` off `0` (a null set), so
     `∫ (Δη • φ̃ + η • Q φ̃) = ∫ η • h` (integrands continuous with compact support), which is E4's
     `hweak` with `B = 0` (the sum `∑ j, 0 = 0`).
  9. *E4.* `contDiffOn_of_weak_solution` on `Ω = B'` (with `F = ℂ`, `B = 0`, `Q`, `f = h`; `hh` for
     points of `B'`): `φ̃` is `C²` on `B'` and `Δφ̃ + Q φ̃ = h` there.
  10. *Assemble.* `c = φ̃ 0`. `Function.update φ 0 c = φ̃` on `B'`, a neighbourhood of `0`, so it is
      `C²` at `0` and `linearizedOp` agrees at `0` (`laplacian_congr_nhds`). At `x ∈ B_a \ {0}`,
      `Function.update φ 0 c =ᶠ[𝓝 x] φ` (`{0}ᶜ` is open), so `hφ` and `heq` transfer. Conclude
      with `ContDiffOn` from `ContDiffAt` at each point of the open ball.
- **Global form** (added after the audit). `linearizedOp_removable_origin_of_locallyHolder`:
  `φ` `C²` on `ℝ² \ {0}`, bounded on some `ball 0 a \ {0}`, `LocallyHolder h`, `Lφ = h` off `0`
  ⟹ `update φ 0 c` is `C²` on `ℝ²` with `Lφ = h` everywhere. From the local form with
  `U = closedBall x 1` for the Hölder hypothesis, `ContDiffOn` on the open ball at `0`, and
  `update φ 0 c =ᶠ[𝓝 x] φ` at `x ≠ 0`. Six consumers (Z7, T9, T10, T11, H8, D2) use this form.
- **Audit fixes** (fresh subagent, 13–14 Dec 2026).
  - *Step 2:* apply the weak Poisson lemma with `S := U = ball 0 a \ {0}` (open, measurable,
    bounded) and `k = U.indicator g`; no `g'` and no `a ≤ 0` split in part 1
    (`hg.aestronglyMeasurable hU.measurableSet`).
  - *Step 8:* compare with `Gt = h − Q φ̃` (continuous on `B'`), equal to `G` a.e., so all
    integrands are continuous with compact support; recombine with `Complex.ext`,
    `integral_re`, `integral_im`.
  - *Q* is private in `RemovableOrigin.lean` (with `linearizedOp = Δ + Q` and `ContDiff`); make it
    public in a shared file if D5/E8 need it.
  - Names: `InnerProductSpace.laplacian_congr_nhds … |>.self_of_nhds`; `sdiff_subset`,
    `sdiff_subset_sdiff_left`, root `zero_apply` (the `Set.`/`ContinuousLinearMap.` forms are
    deprecated).
- **Audit** (fresh subagent, 13–14 Dec 2026): verdict *ready*; no critical or major finding;
  both local statements machine-checked in scratch (std axioms).
- **Size:** part 1 about 95 lines; part 2 about 250 lines.
- **Mathlib:** `exists_harmonicOnNhd_eqOn_add_logPotential` (E4's weak Poisson lemma),
  `exists_harmonicOnNhd_eqOn_of_bounded` (M12), `contDiff_logPotential`,
  `integral_logPotential_mul_laplacian` (M9), `integral_mul_laplacian_eq_integral_laplacian_mul`,
  `contDiffOn_of_weak_solution` (E4), `laplacian_congr_nhds`, `ContDiffAt.laplacian_CLM_comp_left`,
  `ContDiffAt.exists_lipschitzOnWith`, `LipschitzOnWith.holderOnWith`
- **Status:** proved (14 Dec 2026), axioms std · **Risk:** med

### E6 — Note §7(c): elliptic compactness
- **Lean:** `GLSolvability.elliptic_compactness` · `Proof/Elliptic/Compactness.lean`; ingredients
  `integral_weak_form_of_contDiffAt`, `lipschitzOnWith_of_thickening`,
  `eventually_norm_fderiv_le`, `eventually_lipschitzOnWith` · `Proof/Elliptic/CompactnessAux.lean`;
  `TendstoLocallyUniformlyOn.comp_strictMono` (subsequences; for D5, D7, D8) ·
  `GLSolvability/Preliminaries/Topology/UniformSpace/LocallyUniformConvergence.lean`;
  `tendsto_integral_smul_fderiv_of_tendstoLocallyUniformlyOn` (vector-valued M15 with an operator
  weight, a Mathlib candidate) ·
  `GLSolvability/Preliminaries/Analysis/Calculus/Rademacher/WeakLimitOperator.lean`
- **Statement:** `F` a finite-dimensional real inner product space (`ℂ` for the users). Let `Ω` and
  `Ωₙ n` be open subsets of `ℝ²` such that every compact `K ⊆ Ω` lies in `Ωₙ n` for all large `n`
  (no monotonicity; `Ωₙ n ⊆ Ω` is not required). Let `u n` be `C²` on `Ωₙ n` with
  `Δuₙ + ∑ⱼ Bₙⱼ ∂ⱼuₙ + Qₙ uₙ = fₙ` on `Ωₙ n`, where `Bₙⱼ, Qₙ, fₙ` are continuous on `Ωₙ n`; on each
  compact `K ⊆ Ω` let `‖uₙ‖ ≤ C_K` for all large `n`; let `Bₙⱼ → Bⱼ`, `Qₙ → Q`, `fₙ → f` locally
  uniformly on `Ω`, with `Bⱼ, Q, f` Hölder near each point of `Ω` (as in E4). Then there are a
  strictly increasing `φ` and `v` with `u (φ n) → v` locally uniformly on `Ω`, `v ∈ C²(Ω)` and
  `Δv + ∑ⱼ Bⱼ ∂ⱼv + Q v = f` on `Ω`.
- **Uses:** E3, E4, M14, M15
- **Proof.**
  1. *Coefficient bounds* (`hcoef`). `Bⱼ, Q, f` are continuous on `Ω` (Hölder near each point).
     For compact `K ⊆ Ω`, locally uniform convergence is uniform on `K`
     (`tendstoLocallyUniformlyOn_iff_forall_isCompact`), and the limits are bounded on `K`
     (`IsCompact.exists_bound_of_continuousOn`), so `‖Bₙⱼ‖, ‖Qₙ‖, ‖fₙ‖ ≤ M_K` on `K` eventually.
  2. *Gradient bounds* (`eventually_norm_fderiv_le`). Given compact `K ⊆ Ω`, pick `δ ∈ (0, 1]` with
     `K' = cthickening (2δ) K ⊆ Ω` (`IsCompact.exists_cthickening_subset_open`; `K'` is compact).
     Eventually `K' ⊆ Ωₙ n`, `‖uₙ‖ ≤ C` on `K'`, and the coefficients are bounded by `M` on `K'`.
     For `x ∈ K` (indeed for `x ∈ cthickening δ K`), `ball x δ ⊆ K'`, so E3 with `s = δ` and
     `Λ = max (δ M) (δ² M)` gives `‖Duₙ(x)‖ ≤ K_E3(Λ) (C/δ + δ M)`. (`uₙ` is `C²`, hence
     differentiable, on `K' ⊆ Ωₙ n`.)
  3. *Lipschitz bounds* (`lipschitzOnWith_of_thickening`, then `eventually_lipschitzOnWith`). For
     `x, y ∈ K`: if `‖x − y‖ < δ`, the segment lies in `ball x δ ⊆ thickening δ K`, where
     `‖Du‖ ≤ G`, so `‖u x − u y‖ ≤ G ‖x − y‖` (`Convex.norm_image_sub_le_of_norm_fderiv_le` on the
     convex ball); otherwise `‖u x − u y‖ ≤ 2C ≤ (2C/δ) ‖x − y‖`. Apply step 2 to the compact
     `cthickening δ K ⊆ Ω` to get the derivative bound on `thickening δ K`.
  4. *Subsequence.* M14 (`exists_tendstoLocallyUniformlyOn_subseq`) with steps 1–3 gives `φ`, `v`,
     `u (φ n) → v` locally uniformly on `Ω`, `v` Lipschitz on each compact `K ⊆ Ω`; hence locally
     Lipschitz on `Ω` (use `K = closedBall x r ⊆ Ω`), as E4 requires.
  5. *Weak form of `uₙ`* (`integral_weak_form_of_contDiffAt`). Green's identity componentwise: for
     an orthonormal basis `b` of `F`, `⟪b i, ∫ Δη • u⟫ = ∫ Δη ⟪b i, u⟫ = ∫ η Δ⟪b i, u⟫ =
     ⟪b i, ∫ η • Δu⟫` (`integral_inner`, M-node `integral_mul_laplacian_eq_integral_laplacian_mul`
     in `GreenIdentity.lean`, `ContDiffAt.laplacian_CLM_comp_left`), then `ext` in the basis
     (`b.sum_repr` / `ext_inner_left`). On `U`, `η • (∑ⱼ Bⱼ∂ⱼu + Q u) = η • (f − Δu)`, and `η = 0`
     off `U`, so the integrand equals `Δη • u + η • f − η • Δu` everywhere; all three terms are
     continuous with compact support (`Δu` continuous on `U` by
     `continuousOn_laplacian_of_contDiffAt`, `Laplacian.lean`), hence integrable. No continuity of
     `B`, `Q` is needed here.
  6. *Passing to the limit.* Fix a test function `η` (smooth, compact support, `tsupport η ⊆ Ω`).
     Eventually `tsupport η ⊆ Ωₙ (φ n)`, so step 5 gives the weak identity for `u (φ n)`. Term by
     term, on the compact `S = tsupport η`:
     - `∫ Δη • uₙ → ∫ Δη • v`, `∫ η • Qₙ uₙ → ∫ η • Q v`, `∫ η • fₙ → ∫ η • f`: uniform
       convergence on `S` and uniform bounds (dominated convergence with a constant times the
       indicator of `S`, or a direct `‖∫‖ ≤ vol(S) sup` estimate);
     - `∫ η • Bₙⱼ (∂ⱼuₙ) = ∫ η • Bⱼ (∂ⱼuₙ) + ∫ η • (Bₙⱼ − Bⱼ)(∂ⱼuₙ)`: the second term is at most
       `vol(S) sup|η| sup_S ‖Bₙⱼ − Bⱼ‖ · G → 0` (step 2 on `S`); the first tends to
       `∫ η • Bⱼ (∂ⱼv)` by `tendsto_integral_smul_fderiv_of_tendstoLocallyUniformlyOn` with
       `T = Bⱼ` (continuous on `Ω`) and `e = single j 1`.
     The weak identities converge to the weak identity for `v` (`tendsto_nhds_unique`), which is
     `hweak` of E4 with the limit coefficients.
  7. *Regularity.* E4 (`contDiffOn_of_weak_solution`) with `hu` from step 4 and `hB, hQ, hf`.
  8. *Vector M15* (`tendsto_integral_smul_fderiv_of_tendstoLocallyUniformlyOn`). With an orthonormal
     basis `b` of `F`: `⟪b k, η x • T x y⟫ = ∑ i, gₖᵢ(x) ⟪b i, y⟫` with
     `gₖᵢ(x) = η x * ⟪b k, T x (b i)⟫`, continuous on all of `E` (it vanishes off `tsupport η` and
     `T` is continuous on the open `Ω ⊇ tsupport η`) with compact support in `Ω`. For `n` large,
     `⟪b i, fderiv (u n) x e⟫ = fderiv (fun y ↦ ⟪b i, u n y⟫) x e` on `tsupport η` (`uₙ`
     differentiable there); the components `⟪b i, u n ·⟫ → ⟪b i, v ·⟫` locally uniformly
     (`UniformContinuous.comp_tendstoLocallyUniformlyOn` or a direct estimate) with the same
     derivative bounds. M15 gives the convergence of each `∫ gₖᵢ ∂_e⟪b i, uₙ⟫`. For `v`: `v` is
     locally Lipschitz on `Ω` (M15's first lemma applied to components, or directly), so
     differentiable a.e. on `Ω`, and where `v` is differentiable the same identity holds; where it
     is not, `gₖᵢ = 0` or the point lies in a null set
     (`ae_differentiableAt_of_tendstoLocallyUniformlyOn` for each component, and differentiability
     of all components implies that of `v`). Sum over `i` and reassemble the vector from its
     components (`b.sum_repr`, `integral_inner`).
- **Mathlib:** `tendstoLocallyUniformlyOn_iff_forall_isCompact`,
  `IsCompact.exists_cthickening_subset_open`, `IsCompact.cthickening`, `ball_subset_thickening`,
  `Convex.norm_image_sub_le_of_norm_fderiv_le`, `ContDiffAt.laplacian_CLM_comp_left`,
  `integral_inner`, `stdOrthonormalBasis`, `OrthonormalBasis.sum_repr`, `ext_inner_left`,
  `tendsto_integral_of_dominated_convergence`, `tendsto_nhds_unique`; project: E3
  `interior_gradient_estimate_scaled`, E4 `contDiffOn_of_weak_solution`, M14
  `exists_tendstoLocallyUniformlyOn_subseq`, M15 (`WeakLimit.lean`), Green's identity
  (`GreenIdentity.lean`), `continuousOn_laplacian_of_contDiffAt` (`Laplacian.lean`)
- **Audit fixes** (fresh subagent, 13 Dec 2026; folded in here rather than above).
  - *Gap:* integrability of `η • T (∂_e v)` (step 8) and of `η • Bⱼ (∂ⱼv)` (step 6) was not shown.
    Bound `‖Dv‖ ≤ L` on `tsupport η`: a compact `J` between `tsupport η` and `Ω`
    (`exists_compact_between`), `v` Lipschitz on `J` (M14), `norm_fderiv_le_of_lipschitzOn`;
    measurability from `(measurable_fderiv ℝ v).aestronglyMeasurable.apply_continuousLinearMap e`.
  - *Step 2:* take `δ` from `IsCompact.exists_cthickening_subset_open` and `K' = cthickening δ K`
    (no `δ ≤ 1`, no `2δ`); E3 applies on `ball x δ ⊆ K'` for `x ∈ K` with
    `Λ = max (δ M) (δ² M)`.
  - *Step 5:* `integral_inner` needs an extra import; use `(innerSL ℝ c).integral_comp_comm` and
    `ext_inner_left ℝ` with arbitrary `c` (no basis needed).
  - *Step 6:* the bounds hold only eventually, so use
    `tendsto_integral_filter_of_dominated_convergence` with bound `S.indicator (fun _ ↦ M)`.
  - *Step 8:* M15's local-Lipschitz and a.e.-differentiability lemmas hold verbatim for
    `F`-valued maps; use components only to expand `⟪c, η x • T x D⟫` and apply the real M15.
  - *Subsequences:* `TendstoLocallyUniformlyOn` along a strictly increasing `φ` is a 3-line
    helper (no Mathlib lemma); D5, D7, D8 will want it public later.
  - Names: `integral_finsetSum`, `tendsto_finsetSum`, root `smul_apply`/`sub_apply`.
  - `hfc` is redundant (it follows from the other hypotheses); kept, since all users have it.
- **Audit** (fresh subagent, 13 Dec 2026): verdict *ready*; no critical or major finding; all
  five statements machine-checked in scratch with the stubs' exact signatures (std axioms).
  Adequate for D5, D7, D8, D10.
- **Status:** proved (13 Dec 2026), axioms std · **Risk:** med

### E7 — Exterior-disc boundary barrier (Note §7(b))
- **Lean:** `GLSolvability.boundary_distance_barrier` · `Proof/Elliptic/Barrier.lean`
- **Statement:** Let `y ∈ ∂Ω`, and suppose a disc `B(z,a)` with `a ≥ c₀ s` lies outside `Ω` and
  touches `∂Ω` at `y`. Let `P = Ω ∩ B(z, a+s)`, and suppose `v ∈ C²(P) ∩ C(P̄)` solves
  `Δv + b·∇v + cv = f` in `P` with `c ≤ 0`, `v = 0` on `∂Ω ∩ B(z, a+s)`, `|v| ≤ U`, `|f| ≤ F` and
  `s|b| + s²|c| ≤ Λ`. Then for `x` on the inner normal at `y`, `|v(x)| ≤ C(Λ, c₀) (U/s + sF) |x − y|`.
- **Uses:** M8
- **Proof:** First shrink the disc: `B(z', c₀s)` with `z'` on the segment `[y, z]` is internally
  tangent at `y`, lies outside `Ω`, and satisfies `B(z', c₀s + s) ⊂ B(z, a+s)`. Then use the
  barrier `K(1 − (c₀s/|x−z'|)^p)` with `p > Λ(1 + c₀)` and `K = C(U + s²F)`, compared via M8 on
  `Ω ∩ B(z', c₀s + s)`.
  - Uniformity: on that patch `|b||x − z'| ≤ Λ(1 + c₀)`. Without the shrinking, `|b||x−z|` would
    grow like `a/s` (audit finding).
  - For thin annuli both circles carry zero data, which only helps.
  - This settles the old not-ready node `lem:boundary-barrier`.
- **Status:** proved (13 Dec 2026), axioms std. The Lean proof keeps the shrinking step but uses
  the exponential barrier `K(1 − exp(p((c₀s)² − |x − z'|²)/s²))` instead of the power barrier;
  the constant still depends only on `Λ` and `c₀`. · **Risk:** low

### E8 — Note §6 (A2): finite-mode Dirichlet problems on annuli
- **Lean:** part 1 `eqOn_of_dirichlet_secondOrder`, `exists_dirichlet_secondOrder` ·
  `Preliminaries/Analysis/ODE/Dirichlet.lean`; part 2 `GLSolvability.IsAnnularModeSolution`
  (definition), `angularMode_eq_of_finiteSum`, `angularMode_ofReal_neg`,
  `annularScalarOp_sub`, `IsVortexProfile.eqOn_annulus_of_annularScalarOp`,
  `IsVortexProfile.exists_annulus_dirichlet`, `IsVortexProfile.eqOn_of_isAnnularModeSolution` ·
  `Proof/Elliptic/AnnulusDirichlet.lean`
- **Statement:** Let `0 < ρ < R`, and let `D₀ = Δ + 2(w'/w)∂_r` and `D₂ = D₀ − 2w²`. Suppose the
  forcing and the data on both circles are finite angular Fourier sums, with radial coefficients
  continuous on `[ρ, R]`. Then each Dirichlet problem has a unique solution in `C²(A_{ρ,R}) ∩ C(Ā_{ρ,R})`,
  and it is a finite angular sum.
- **Uses:** M1, M7, M8, R1, F2, F4, V12
- **Proof:** Mode `k` is a two-point boundary value problem with zero-order coefficient `≤ 0`. M7
  gives uniqueness and linear shooting (M1) gives existence. M6 reassembles the solution, and M8
  gives uniqueness in `C²(A) ∩ C(Ā)`.
- **Design** (autonomous, 14 Dec 2026). Stated for R1's `annularScalarOp w m` with any `m ≥ 0`
  (`m = 0, 2` are `D₀`, `D₂`), so R2–R8 reuse R1's operator. "Finite angular sum" is F2's
  `IsFiniteAngularSum` (complex coefficients, modes `|j| ≤ N`) of the real function cast to `ℂ`;
  the data on a circle is a finite angular sum on `{ρ}` or `{R}`. The conclusion also says that
  each angular mode of the solution solves the radial equation with the same mode of the forcing
  (`IsAnnularModeSolution`), which R2 needs for its mode bounds. Split into two files: part 1 is
  the general one-dimensional Dirichlet problem (a Mathlib candidate), part 2 the annulus. M6 enters
  through R1's polar form `annularScalarOp_polar`, so the Uses list R1 instead of M6.
- **Part 1 (E8a): the one-dimensional Dirichlet problem** · `Preliminaries/Analysis/ODE/Dirichlet.lean`
  (`eqOn_of_dirichlet_secondOrder`, `exists_dirichlet_secondOrder`). For `p`, `q`, `f` continuous
  on `[a, b]` and `q ≤ 0`, `c'' + p c' + q c = f` on `(a, b)` with `c(a) = α`, `c(b) = β`
  (complex values, real coefficients) has exactly one solution continuous on `[a, b]`.
  1. *Uniqueness.* `e = c − d` solves the homogeneous equation with `e(a) = e(b) = 0`. Apply M7
     `le_max_of_secondOrder_nonneg` (`β := p`, `γ := q`) to each of `Re e`, `−Re e`, `Im e`, `−Im e`
     (the equation holds for each, with `= 0`): each is `≤ max 0 (max 0 0) = 0`. M7's hypotheses
     are stated with `deriv`: on the open `(a, b)`, `deriv u = Re e'` near `t`
     (`HasDerivAt.deriv`, `Filter.EventuallyEq.deriv_eq`), and `Complex.reCLM`/`imCLM` transport
     `HasDerivAt` (`HasDerivAt.real_of_complex`-style, or `reCLM.hasFDerivAt.comp_hasDerivAt`).
  2. *Existence (shooting).* Extend `p`, `q`, `f` to `ℝ` by `p̃ t = p (max a (min b t))`
     (continuous;
     `ContinuousOn.comp_continuous`). M1 `exists_secondOrder_linearODE` on `I = univ` with
     `B t = p̃ t • id`, `C t = q̃ t • id` (`ContinuousLinearMap.smulRight` or
     `p̃ t • ContinuousLinearMap.id ℝ ℂ`) gives `y` (homogeneous, `y a = 0`, `y' a = 1`) and `z`
     (forcing `f̃`, `z a = α`, `z' a = 0`). `y b ≠ 0`: otherwise step 1 gives `y = 0` on `[a, b]`,
     so `y' = 0` on `(a, b)` (`HasDerivAt.unique` with a locally zero function) and, by continuity
     of
     `y'` at `a` (it is differentiable), `y' a = 0 ≠ 1`. Take
     `c = z + ((β − z b) / y b) • y`, `c' = z' + ((β − z b) / y b) • y'`.
  - Audit (fresh subagent, 14 Dec 2026): *ready*; both statements true and machine-checked in
    scratch (std axioms). Simpler: if `y b = 0` then `y = 0` on `[a, b]`, and
    `(uniqueDiffOn_Icc hab a _).eq_deriv` contradicts `y' a = 1`. A helper for any
    `ℓ : ℂ →L[ℝ] ℝ` (`ℓ ∘ e ≤ 0`) gives uniqueness with `ℓ = ±reCLM, ±imCLM`. Lean: root
    `neg_apply`, `smul_apply`; `.congr_deriv` then `simp only [map_sub, map_neg, map_smul]`.
  - Size about 130 lines. Uses M1, M7.
- **Part 2: the annulus** (`Proof/Elliptic/AnnulusDirichlet.lean`).
  1. *Modes of a finite sum* (`angularMode_eq_of_finiteSum`): `angularMode q j r` is
     `AddCircle.fourierCoeffOn` of `θ ↦ ∑ c_k e^{ikθ}` on `[−π, π]`; linearity
     (`AddCircle.fourierCoeffOn` of a finite sum) and orthonormality of `e^{ikθ}` on `[−π, π]`
     (`AddCircle.fourierCoeffOn_eq_integral`, `integral_exp_mul_complex`, or the
     `AddCircle.fourier` basis of `AddCircle (2π)`:
     `AddCircle.fourierCoeff_toLp`/`AddCircle.orthonormal_fourier`); F2's
     `modeCoeff_modeProfile` does a similar computation.
  2. *Conjugate symmetry* (`angularMode_ofReal_neg`): `conj ∫ e^{−ijθ} v = ∫ e^{ijθ} v` for real
     `v` (`integral_conj`, `Complex.conj_ofReal`, `Complex.exp_conj`).
  3. *Uniqueness* (`eqOn_annulus_of_annularScalarOp`). `e = u − v` is continuous on the closed
     annulus, `C²` in the open annulus `Ω = {x | ‖x‖ ∈ Ioo ρ R}` (open: preimage under the norm),
     and `annularScalarOp w m e = 0` there (`InnerProductSpace.laplacian_sub` or linearity of
     `Δ` for `C²` functions, `fderiv_sub`). Apply M8 `le_of_laplacian_add_nonneg` on `Ω` to `e` and
     `−e` with `b = annularDrift w`, `‖b‖ ≤ 2/ρ` (R1 `norm_annularDrift_le`),
     `c x = −(m w(‖x‖)²) ∈ [−m, 0]` (`w² ≤ 1`: `abs_lt_one`, `apply_zero` at `0` is not needed since
     `ρ > 0`), `M = 0`: `frontier Ω ⊆ {‖x‖ = ρ} ∪ {‖x‖ = R}` (frontier ⊆ closure \ Ω, closure ⊆ the
     closed annulus, which is closed) and `closure Ω ⊆ {‖x‖ ∈ Icc ρ R}`. So `e = 0` on `Ω`, and on
     the circles by `h₁`, `h₂`.
  4. *Existence.* Let `cf`, `c₁`, `c₂` be the coefficients given by `hf`, `hg₁`, `hg₂`. For each
     `|j| ≤ N` solve (part 1) on `[ρ, R]` with `p r = r⁻¹ + 2w'/w`, `q r = −(j²/r² + m w²)` (`≤ 0`,
     continuous on `[ρ, R]` since `ρ > 0`: V12 `contDiffOn_logDeriv`, V6), forcing `cf j`, data
     `c₁ j ρ`, `c₂ j R`; call the solution `a j`. Realness: `conj ∘ a (−j)` solves the problem with
     forcing `conj (cf (−j))` and data `conj (c₁ (−j) ρ)`, `conj (c₂ (−j) R)`, which equal
     `cf j`, `c₁ j ρ`, `c₂ j R` (steps 1, 2 applied to the real `f`, `g₁`, `g₂`: both are the
     `j`-th mode); so `a (−j) = conj ∘ a j` on `[ρ, R]` (part 1 uniqueness).
     Set `V x = ∑_{|j| ≤ N} a j ‖x‖ · E_j x` with `E_j x = angularPower j x` for `j ≥ 0` and its
     conjugate for `j < 0` (F4; `E_j (polar r θ) = e^{ijθ}` for `r > 0`), and `v x = (V x).re`.
     - `V` is real on the closed annulus (reindex `j ↦ −j`), so `(v x : ℂ) = V x` there; hence
       `IsFiniteAngularSum` with coefficients `a j` (continuous on `[ρ, R]`), the boundary values
       (`a j ρ = c₁ j ρ`: `v (polar ρ θ) = (g₁ (polar ρ θ) : ℂ).re`), and the modes
       `angularMode v j r = a j r` (`|j| ≤ N`) or `0` (step 1), each solving the radial equation
       (`IsAnnularModeSolution`, the zero function for `|j| > N`; and `angularMode f j = cf j` on
       `[ρ, R]` by step 1).
     - `C²` in `Ω`: `a j` is `C²` on `(ρ, R)` (`contDiffOn_two_of_hasDerivAt`: `a j'' ` is
       continuous there), the norm is smooth off `0`, `E_j` is smooth off `0` (a polynomial times
       `‖x‖⁻ʲ`), and `re` is linear.
     - The equation: at `x = polar r θ` (every `x ≠ 0` has this form), R1 `annularScalarOp_polar`
       reduces `D_m v` to one-variable derivatives of `s ↦ v (polar s θ) = Re ∑ a j s e^{ijθ}` and
       `φ ↦ v (polar r φ) = Re ∑ a j r e^{ijφ}`; these give
       `Re ∑ (a j'' + (1/r + 2w'/w) a j' − (j²/r² + m w²) a j) e^{ijθ} = Re ∑ cf j r e^{ijθ}
       = f (polar r θ)`.
  - Size about 450 lines.
  - *Audit* (fresh subagent, 14 Dec 2026): ready; all statements true as written and proved in
    scratch (522 lines, standard axioms). Added `annularScalarOp_sub` (linearity of `D_m`; for
    the uniqueness proof, R3 and R8) and `eqOn_of_isAnnularModeSolution` (uniqueness for the mode
    equations, from part 1; for R2 and R8). The angular factor is easiest as
    `e^{ijθ} = ((x₀ + i x₁)/‖x‖)^j` with an integer power (smooth off `0`: split `j = n` or
    `j = −n`). R8 should take its angular-derivative forcing explicitly (finite-sum form on the
    closed range `[ρ, R]`) and identify modes with `eqOn_of_isAnnularModeSolution`.
- **Size:** about 580 lines in two files.
- **Mathlib:** `AddCircle.fourierCoeffOn_eq_integral`, `integral_conj`, `Complex.exp_conj`,
  `InnerProductSpace.laplacian_sub`, `IsOpen.preimage`, `closure_minimal`, `frontier_subset_closure`
- **Status:** proved (14 Dec 2026), axioms std · **Risk:** med

---

## Chapter V — The radial profile (layer 2, `Proof/Profile/`)

This chapter proves Theorem V, Corollary V′ and (P2)–(P5) for **every** `w` with
`IsVortexProfile w`. No result of the paper covers it; the paper cites [1, 9]. Copies of both are
in `refs/` (git-ignored): `refs/chen-elliott-qi.pdf` ([1]) and `refs/herve-herve.pdf` ([9]).

The auxiliary file `Proof/Profile/Basic.lean` holds the elementary API used by every node of the
chapter: smoothness and differentiability at each `r > 0`, (1.3) solved for `w''`, and continuity
at `0` from the right.

### V1 — Note (S1): local regular solutions near 0
- **Lean:** `GLSolvability.SolvesProfileODE`, `IsVortexProfile.solvesProfileODE`,
  `SolvesProfileODE.mono` (`Proof/Profile/ProfileODE.lean`);
  `GLSolvability.exists_regular_local_solution` (`Proof/Profile/LocalRegular.lean`), with Lemma B
  `contDiffOn_integral_mul_comp_mul` (`GLSolvability/Preliminaries/Analysis/Calculus/ParametricIntegral.lean`);
  `GLSolvability.exists_tendsto_div_of_solvesProfileODE`,
  `GLSolvability.eventuallyEq_of_solvesProfileODE` (`Proof/Profile/LocalUniqueness.lean`)
- **Statement.** `SolvesProfileODE w s` means: `w` is `C²` on `s` and
  `w'' + w'/r − w/r² + (1 − w²) w = 0` at every `r ∈ s` (Mathlib `deriv`, as in
  `IsVortexProfile`). A profile solves it on `(0, ∞)`.
  - *(Existence.)* For every `A` there are `δ > 0`, functions `a α` (`α ∈ ℝ`) and `L` such that
    for `|α| ≤ A`: `a α` is `C^∞` on `(−δ, δ)`, `a α (0) = α`, `r ↦ r a α (r²)` solves (1.3) on
    `(0, √δ)`; `4 s a'' + 8 a' + (1 − s a²) a = 0` on `(−δ, δ)`; `(a α)'(0) = −α/8`;
    `|a α s − α| ≤ L |α| |s|` and `|(a α)'(s)| ≤ L |α|` on `(−δ, δ)`; and for `|α|, |β| ≤ A`,
    `s ∈ (−δ, δ)`: `|a α s − a β s| ≤ 2|α − β|` and `|(a α)'(s) − (a β)'(s)| ≤ L |α − β|`.
  - *(Limit.)* If `w` solves (1.3) on `(0, ε)` and `w(r) → 0` as `r ↓ 0`, then `w(r)/r → α` and
    `w'(r) → α` for some `α`.
  - *(Uniqueness.)* If `w₁, w₂` solve (1.3) on `(0, ε)` and `wᵢ(r)/r → α` for both, they agree on
    some `(0, ε')`.
  Together: every solution vanishing at `0` coincides near `0` with the regular solution of
  `α = lim w/r` (the regular solution has `w/r = a α (r²) → α`).
- **Uses:** M2
- **Notes for users.** The germ of `a α` at `0` does not depend on `A` or `δ` (by the uniqueness
  statement); V3 continues that germ to `W α`, a solution on `(0, ∞)` of the equation with the
  nonlinearity truncated outside `|w| ≤ 2`. `(a α)'(0) = −α/8` is
  the coefficient `β = −α/8` of `w = αr + βr³ + …` used in T2 and H1 (via V8).
- **Proof.**
  0. *Two reformulations.* For `w = r v` on `(0, ε)`,
     `w'' + w'/r − w/r² = r v'' + 3 v' = r⁻² (r³ v')'`, so (1.3) is `(r³ v')' = r² f` with
     `f = −(1 − w²) w`. For `w(r) = r a(r²)`, `s = r²`, the same computation gives
     `w'' + w'/r − w/r² + (1 − w²)w = r [4 s a'' + 8 a' + (1 − s a²) a]_{s = r²}`, and
     `4 s a'' + 8 a' = (4/s)(s² a')'` for `s ≠ 0`.
  1. *Fixed-point problem.* Let `N(t, x) = (1 − t x²) x`, `S[F](σ) = ∫₀¹ u F(σu) du`, and
     `Φ_α(a)(s) = α − (1/4) ∫₀^s S[N(·, a(·))](σ) dσ`. Given `A`, put `R = |A| + 1` and choose
     `δ ∈ (0, 1]` with `(δ/8) R (1 + δR²) ≤ 1` and `(δ/8)(1 + 3δR²) ≤ 1/2`. Let `I = [−δ, δ]`,
     `ω = 1`, and `C` the functions continuous on `I` (closed under uniform limits on `I`).
     For `a ∈ C` with `|a| ≤ R` on `I` and `|α| ≤ A`:
     - `σ ↦ S[N(·, a)](σ)` is continuous on `I` (for `σ ∈ I`, `σu ∈ I`; `N` continuous), so
       `Φ_α(a)` is continuous (indeed `C¹`) on `I`, and depends only on `a|_I`;
     - `|S[F](σ)| ≤ (1/2) sup_I |F|` and `|N(t, x)| ≤ R(1 + δR²)` for `|t| ≤ δ`, `|x| ≤ R`, so
       `|Φ_α(a)(s)| ≤ A + (δ/8) R(1 + δR²) ≤ R` on `I`;
     - `|∂ₓ N(t, x)| = |1 − 3t x²| ≤ 1 + 3δR²` there, so `|Φ_α(a) − Φ_α(b)| ≤
       (δ/8)(1 + 3δR²) sup_I |a − b| ≤ (1/2) sup_I |a − b|` on `I`.
     M2 (a) with `q = 1/2` and `u₀ = 0` gives a fixed point `a α ∈ C`, `|a α| ≤ R` on `I`,
     unique there. (For `|α| > A` set `a α = 0`; nothing is claimed.)
  2. *Lipschitz in `α`.* `a α − a β = (α − β) + (Φ_α(a α) − α) − (Φ_β(a β) − β)`, and the last two
     terms differ by at most `(1/2) sup_I |a α − a β|` (the same estimate as above), so
     `sup_I |a α − a β| ≤ 2|α − β|` (in Lean: the a-posteriori bound of M2 (a), since
     `‖Φ_α(a β) − a β‖ = |α − β|`; no `sSup` needed). Since `Φ_0(0) = 0`, `a 0 = 0`, so
     `|a α| ≤ 2|α|` and, as `N(t, 0) = 0`, `|N(t, a α(t))| ≤ (1 + 3δR²) 2|α|`. Hence
     `|a α s − α| ≤ (1/4)|s|(1/2)(1 + 3δR²) 2|α| = L |α| |s|` with `L = (1 + 3δR²)/4`. An explicit
     admissible choice is `δ = 1/(R(1 + 3R²))`.
  3. *Smoothness.* `a = a α` satisfies `a = Φ_α(a)` on `I`, so on `J = (−δ, δ)` it is
     differentiable with `a' = −(1/4) S[N(·, a)]` (fundamental theorem of calculus).
     *Lemma B:* for every `k ∈ ℕ` and every continuous `φ` on `[0, 1]`, if `F` is `C^k` on `J`
     then `σ ↦ ∫₀¹ φ(u) F(σu) du` is `C^k` on `J`, with derivative `∫₀¹ u φ(u) F'(σu) du` when
     `k ≥ 1` (induction on `k` for all `φ` at once; differentiate under the integral sign on
     compact subintervals of `J`, where `F'` is bounded). Then `a ∈ C^k(J)` implies
     `N(·, a) ∈ C^k(J)`, hence `a' ∈ C^k(J)` by Lemma B, hence `a ∈ C^{k+1}(J)`; so `a ∈ C^∞(J)`.
     Also `|a α' − a β'| ≤ (1/4)(1/2)(1 + 3δR²) · 2|α − β| = L |α − β|` and `|a α'| ≤ L |α|` on `J`;
     and `a'(0) = −(1/4) ∫₀¹ u N(0, α) du = −α/8`.
     (Lean: Lemma B is `contDiffOn_integral_mul_comp_mul`, for `n : ℕ∞`; its induction must
     generalise over both `φ` and `F`.)
  4. *The equation.* For `s ∈ J`, `s² S[F](s) = ∫₀^s t F(t) dt` (substitute `t = su`; both sides
     vanish at `s = 0`). So `s² a'(s) = −(1/4) ∫₀^s t N(t, a(t)) dt` and
     `(s² a')' = −(s/4) N(s, a(s))` on `J`. For `s ≠ 0` this is
     `4 s a'' + 8 a' + (1 − s a²) a = 0`; at `s = 0` it reads `8 a'(0) + α = 0`, true by step 3. By step 0, `w(r) = r a(r²)` solves (1.3) on `(0, √δ)`,
     and `w` is `C^∞` (hence `C²`) there.
  5. *Limit.* Let `w` solve (1.3) on `(0, ε)` with `w → 0`. Put `v = w/r`, `B = r³ v'` and
     `f = −(1 − w²) w`, so `B' = r² f` on `(0, ε)` by step 0. Fix `r₀ ∈ (0, ε)` with `|w| ≤ 1` on
     `(0, r₀]`; then `|f| ≤ |w| ≤ 1` there and `f → 0`. Hence `B(r) = B(r₀) − ∫_r^{r₀} t² f`
     converges, as `r ↓ 0`, to `B₀ = B(r₀) − ∫₀^{r₀} t² f`.
     *Claim `B₀ = 0`.* Otherwise there is `r₁ ∈ (0, r₀]` with `|B| ≥ |B₀|/2` and `B` of constant
     sign on `(0, r₁]`, so `|v'(r)| ≥ |B₀|/(2r³)` with constant sign, and
     `|v(r)| ≥ (|B₀|/4)(r⁻² − r₁⁻²) − |v(r₁)|`. Then `|w(r)| = r|v(r)| → ∞` as `r ↓ 0`, a
     contradiction.
     So `B(r) = ∫₀^r t² f`, and `|v'(r)| ≤ r⁻³ ∫₀^r t² |f| ≤ (1/3) sup_{(0, r]} |f|`. Thus `v'` is
     bounded on `(0, r₀]` and tends to `0`; `v` is Lipschitz there, so `v(r) → α` for some `α`;
     and `w' = v + r v' → α`.
  6. *Uniqueness.* Let `w₁, w₂` be as in the statement. Then `wᵢ = r (wᵢ/r) → 0`. Put
     `d = w₁ − w₂`, `v_d = d/r → 0`, `f_d = f₁ − f₂ = −d (1 − w₁² − w₁w₂ − w₂²)`. Fix `r₀` with
     `|wᵢ| ≤ 1` on `(0, r₀]`, so `|f_d| ≤ 4|d| = 4 r |v_d|` there. By linearity
     `(r³ v_d')' = r² f_d`, and the argument of step 5 (with `d → 0`, `f_d` bounded) gives
     `r³ v_d'(r) = ∫₀^r t² f_d`. Let `m(r) = sup_{(0, r]} |v_d|` (finite: `v_d` is continuous on
     `(0, r₀]` and tends to `0`). For `t ≤ r ≤ r₀`, `|v_d'(t)| ≤ t⁻³ ∫₀^t 4τ³ m(r) dτ = t m(r)`, and
     since `v_d → 0`, `|v_d(t)| ≤ ∫₀^t |v_d'| ≤ t² m(r)/2 ≤ r² m(r)/2`. So `m(r) ≤ (r²/2) m(r)`,
     hence `m(r) = 0` for `r < min(r₀, 1)`, i.e. `w₁ = w₂` on `(0, min(r₀, 1))`. (In Lean, avoid
     `sSup`: any bound `M` of `|v_d|` on `(0, r]` improves to `(r²/2) M`, hence to `(r²/2)ⁿ M`.
     The constant `4` may be replaced by `2`.)
  7. *Lemma C* (shared by steps 5 and 6). If `w` is `C²` on `(0, ε)`, `B = r² w' − r w`
     (`= r³ (w/r)'`) has derivative `r² g` on `(0, ε)` with `g` continuous and bounded on
     `(0, r₀]`, and `w → 0` at `0`, then `B(r) = ∫₀^r t² g` on `(0, r₀]`. For `B₀ = 0` reduce to
     `B₀ > 0` by `(w, g) ↦ (−w, −g)`; then `h(r) = w/r + (B₀/4) r⁻²` is monotone near `0`, so
     `w(r) ≤ r h(r₁) − B₀/(4r) → −∞`. For `v → α` write `v(r) = v(r₀) − ∫_r^{r₀} B/t³`.
- **Audit** (fresh subagent, 13 Dec 2026): no false statement and no mathematical error; the two
  additions to the existence statement (`a'(0) = −α/8` with the ODE for `a`, and the bounds
  uniform in `α`) and the Lean advice above come from it.
- **Status:** proved (13 Dec 2026), axioms std: existence by `%2`, Lemma B and the converse
  by `%1` · **Risk:** high (was)

### V2 — Symmetries of the profile ODE
- **Lean:** `GLSolvability.SolvesProfileODE.neg`, `GLSolvability.solvesProfileODE_zero`,
  `GLSolvability.eqOn_zero_of_solvesProfileODE`, `GLSolvability.eqOn_neg_of_solvesProfileODE` ·
  `Proof/Profile/Symmetry.lean`
- **Statement:**
  (a) If `w` solves (1.3) on `s` (`SolvesProfileODE w s`), so does `−w`; `0` solves (1.3) on every
  set.
  (b) A solution on `(0, ε)` with `w(r)/r → 0` as `r ↓ 0` vanishes on some `(0, ε')`.
  (c) If `w₁, w₂` solve (1.3) on `(0, ε)` with `w₁/r → α` and `w₂/r → −α`, then `w₂ = −w₁` on some
  `(0, ε')`.
  The same facts for the global shooting family (`W 0 = 0`, `W(−α) = −W α`) are part of V3, where
  the family is defined.
- **Uses:** V1
- **Proof:**
  (a) `deriv (fun r ↦ −w r) = −deriv w` for every function (`deriv.fun_neg'` / `deriv.fun_neg`;
  `deriv.neg` is stated for `deriv (-f)` and does not rewrite `fun r ↦ -w r`), so also for the
  second derivative; `ContDiffOn.neg`. Each term of (1.3) is odd in `w`:
  `(1 − (−w)²)(−w) = −(1 − w²) w`. For `0`: the derivative of a constant is `0`.
  (b) `0` solves (1.3) on `(0, ε)` with `0/r → 0`; apply the uniqueness half of V1
  (`eventuallyEq_of_solvesProfileODE`) to `w` and `0`.
  (c) By (a), `−w₁` solves (1.3) on `(0, ε)`, and `(−w₁)/r = −(w₁/r) → −α`; apply the uniqueness
  half of V1 to `w₂` and `−w₁`.
- **Audit** (fresh subagent, 13 Dec 2026, with V8): all statements true; proved in scratch.
- **Status:** proved (13 Dec 2026), axioms std · **Risk:** low

### V3 — The shooting family: continuation and continuous dependence
- **Lean:** `GLSolvability.truncatedNonlinearity`, `GLSolvability.SolvesTruncatedProfileODE`,
  `GLSolvability.truncatedProfileField` and their lemmas,
  `GLSolvability.eqOn_of_solvesTruncatedProfileODE` (`Proof/Profile/Truncated.lean`);
  `exists_hasDerivWithinAt_Ici_of_lipschitzWith`
  (`GLSolvability/Preliminaries/Analysis/ODE/GlobalExistence.lean`, step 3 as a general lemma);
  `GLSolvability.exists_shootingFamily` (`Proof/Profile/Continuation.lean`)
- **Design change** (13 Dec 2026, reported to the author with this batch). The old statement used
  maximal intervals `(0, R_α)` with a blow-up alternative. V3 is used only by V4, and the shooting
  argument of V4 only looks at `w_α` while `0 < w_α ≤ 1` (the sets `A`, `B` are defined by which of
  "`w_α` reaches `1`" and "`w_α'` vanishes" happens first, and for `α* ∉ A ∪ B` the solution stays
  in `(0, 1)`). So V3 now truncates the nonlinearity outside `|w| ≤ 2`: solutions of the truncated
  equation exist on all of `(0, ∞)`, and they solve (1.3) wherever `|w| ≤ 2`. No maximal interval,
  no blow-up alternative.
- **Statement.** Let `c(x) = max(−2, min(2, x))` and `g(x) = (1 − c(x)²) x`, so `g(x) = (1 − x²) x`
  for `|x| ≤ 2`, `g` is odd and `11`-Lipschitz. Call `w` a solution of the truncated equation on
  `s` if `w ∈ C²(s)` and `w'' + w'/r − w/r² + g(w) = 0` on `s`.
  (a) Where `|w| ≤ 2`, the truncated equation and (1.3) have the same solutions. Solutions on an
      open interval `J ⊆ (0, ∞)` with the same `(w, w')` at one `r₀ ∈ J` agree on `J`.
  (b) There is a family `W : ℝ → ℝ → ℝ` such that:
      - each `W α` solves the truncated equation on `(0, ∞)`, `W α (0) = 0`, `W α` is continuous
        from the right at `0`, and `W α (r)/r → α`;
      - (uniqueness) every solution of the truncated equation on `(0, ε)` with `w(r)/r → α` equals
        `W α` on `(0, ε)`;
      - (symmetry) `W 0 = 0` and `W(−α) = −W α` on `[0, ∞)`;
      - (uniformly near `0`) for every `A` there are `ρ > 0`, `L` with `|W α r − αr| ≤ L|α| r³`
        and `|(W α)'(r) − α| ≤ L|α| r²` for `|α| ≤ A`, `0 < r < ρ`;
      - (continuous dependence) for all `α₀`, `r₁` and `ε > 0` there is `η > 0` such that
        `|α − α₀| < η` implies `|W α − W α₀| ≤ ε` and `|(W α)' − (W α₀)'| ≤ ε` on `(0, r₁]`.
- **Uses:** V1, M2
- **Proof.**
  0. *Truncation.* `g(x) = −3x + 4c(x) − c(x)³` for all `x` (check the three cases `|x| ≤ 2`,
     `x > 2`, `x < −2`). The map `t ↦ 4t − t³` is `8`-Lipschitz on `[−2, 2]` (its derivative
     `4 − 3t²` lies in `[−8, 4]`) and `c` is `1`-Lipschitz with values in `[−2, 2]`, so `g` is
     `3 + 8 = 11`-Lipschitz. `c(−x) = −c(x)` gives oddness; `g(0) = 0`.
  1. *Uniqueness (a)* (with the field API of `Truncated.lean`: `truncatedProfileField`, its
     Lipschitz bound, `hasDerivAt_field` and the converse
     `solvesTruncatedProfileODE_of_hasDerivAt`). With `Y = (w, w')`, the truncated equation is `Y'
     = F(r, Y)`, `F(r, y) = (y₂, −y₂/r + y₁/r² − g(y₁))`. For `r ≥ a > 0`, `F(r, ·)` is
     `K_a`-Lipschitz on `ℝ × ℝ` (sup norm) with `K_a = 1 + 1/a + 1/a² + 11`. Apply
     `ODE_solution_unique_of_mem_Ioo` on intervals `Ioo c d ⊆ J`, `c > 0`, containing `r₀` and the
     point considered. Derivatives: `w ∈ C²` on the open `J` gives `HasDerivAt w (w' r) r` and
     `HasDerivAt w' (w'' r) r`, with `w''` from the equation.
  2. *Germs at `0`.* Fix `A ≥ 0` and take `δ, a, L` from V1 for `A`; replace `L` by `max L 0`
     (V1 does not promise `L ≥ 0`). For `|α| ≤ A`,
     `|a_α(s)| ≤ |α| (1 + Lδ)` on `(−δ, δ)`, so with
     `ρ_A = min(√δ / 2, 1/(A(1 + Lδ) + 1))`, `w_α(r) = r a_α(r²)` has
     `|w_α| ≤ 2ρ_A A(1 + Lδ) < 2` on `(0, 2ρ_A)` (and `r² < 4ρ_A² ≤ δ`), so it solves the
     truncated equation there (by (a)). Also, from V1,
     `|w_α − αr| ≤ L|α| r³` and `|w_α' − α| ≤ 3L|α| r²` on `(0, 2ρ_A)`, using
     `w_α'(r) = a_α(r²) + 2r² a_α'(r²)`.
  3. *Global continuation* (general lemma `exists_hasDerivWithinAt_Ici_of_lipschitzWith`: `F`
     continuous on `[t₀, ∞) × E`, `K`-Lipschitz in the state, `‖F t 0‖ ≤ M`). Fix `r₀ > 0` and
     `Y₀`. Let `K = K_{r₀}`, `I = [r₀, ∞)`, `ω(r) = exp(2K(r − r₀))`, `C = {Y : ContinuousOn Y I}`
     and `Φ(Y)(r) = Y₀ + ∫_{r₀}^r f_Y(s) ds` with `f_Y(s) = F(max r₀ s, Y(max r₀ s))`: clamping
     **both** arguments makes `f_Y` continuous on `ℝ` (the `1/s` terms are not integrable across
     `0`), so `Φ(Y)` has a two-sided derivative everywhere, including at `r₀`; since `Y = Φ(Y)` on
     `I`, `Y` has the right derivative needed by the uniqueness theorems at `r₀`. Apply M2 (a)
     with `q = 1/2`, `R = 2‖Y₀‖ + 1` (in general `R = 2‖Y₀‖ + M/K + 1`), `u₀ = 0`:
     - closedness: weighted-uniform convergence on `I` is locally uniform (`ω` is bounded on
       compacts), so the limit is continuous on `I`;
     - `F(s, 0) = 0`, so `‖Φ(Y)(r)‖ ≤ ‖Y₀‖ + ∫_{r₀}^r K R ω = ‖Y₀‖ + (R/2)(ω(r) − 1) ≤ R ω(r)`;
     - `‖Φ(Y) − Φ(Z)‖(r) ≤ ∫_{r₀}^r K D ω = (D/2)(ω(r) − 1) ≤ (1/2) D ω(r)` (`D ≥ 0` from the
       hypothesis at `r₀ ∈ I`).
     The fixed point `Y` is continuous on `I`, so `s ↦ F(s, Y(s))` is continuous on `I` and `Y` is
     differentiable on `(r₀, ∞)` with `Y' = F(r, Y)` (FTC). So `w = Y₁` is `C²` on `(r₀, ∞)`
     (`w' = Y₂`, `w'' = F₂(r, Y)` continuous) and solves the truncated equation there.
  4. *The family.* Prove `∀ α, ∃ w, (clause 1 for w)`, then `choose W`; get every other clause
     from uniqueness (step 5) plus V1 for whatever `A` is needed. For each `α` put `A = |α|`, take
     `ρ_A`, `w_α` from step 2, `r₀ = ρ_A`, and `Y` from step 3 with `Y₀ = (w_α(r₀), w_α'(r₀))`. On
     `[r₀, 2ρ_A)` the pair `(w_α, w_α')` and `Y` solve the same system with the same value at `r₀`,
     so they agree there (`ODE_solution_unique_of_mem_Icc_right`). Define `W α (r) = w_α(r)` for `0
     < r < 2ρ_A`, `Y₁(r)` for `r ≥ 2ρ_A`, and `0` for `r ≤ 0`. On the open sets `(0, 2ρ_A)` and
     `(r₀, ∞)`, which cover `(0, ∞)`, `W α` agrees with a `C²` solution; so `W α` solves the
     truncated equation on `(0, ∞)` (both `C²` and the equation are local). `W α (r)/r = a_α(r²) →
     α`, and `W α → 0 = W α (0)` from the right.
  5. *Uniqueness.* Let `w` solve the truncated equation on `(0, ε)` with `w/r → α`. Then `w → 0`,
     so `|w| ≤ 2` on some `(0, ε₁)`, where `w` solves (1.3) (by (a)); likewise `W α` near `0`. The
     uniqueness half of V1 gives `w = W α` on some `(0, ε₂)`, so at any `r₂ ∈ (0, ε₂)` they have the
     same value and derivative (`deriv` is local). By (a) on `J = (0, ε)`, `w = W α` on `(0, ε)`.
  6. *Symmetry.* `−W α` solves the truncated equation (`SolvesTruncatedProfileODE.neg`) with
     `(−W α)/r → −α`, so `W(−α) = −W α` on `(0, ∞)` by step 5; both vanish at `0`. The zero
     function solves it with `0/r → 0`, so `W 0 = 0`.
  7. *Uniform bounds near `0`.* For `|α| ≤ A`, step 5 shows `W α = w_α` (the V1 solution for this
     `A`) on `(0, 2ρ_A)`; step 2 gives the bounds with `ρ = ρ_A` and `3L`.
  8. *Continuous dependence.* Fix `α₀`, `r₁`, `ε`; put `A = |α₀| + 1` and restrict to
     `|α − α₀| < 1`. By step 7 (and step 5), `W α = r a_α(r²)` on `(0, 2ρ_A)` with V1's family for
     this `A`. V1's Lipschitz bounds give, for `0 < r < 2ρ_A`,
     `|W α r − W α₀ r| ≤ 2r |α − α₀|` and
     `|(W α)'(r) − (W α₀)'(r)| ≤ |a_α − a_α₀|(r²) + 2r² |a_α' − a_α₀'|(r²) ≤ (2 + 8ρ_A² L)|α − α₀|`.
     On `[ρ_A, r₁]` (if `r₁ > ρ_A`), both `Y_α = (W α, (W α)')` and `Y_α₀` solve `Y' = F(r, Y)`
     with `F(r, ·)` `K`-Lipschitz for `r ≥ ρ_A`, `K = K_{ρ_A}`; Gronwall
     (`dist_le_of_trajectories_ODE_of_mem` with `s t = univ`; the plain version needs Lipschitz
     for every `t`) gives
     `‖Y_α(r) − Y_α₀(r)‖ ≤ ‖Y_α(ρ_A) − Y_α₀(ρ_A)‖ exp(K(r − ρ_A))`. Choose `η` accordingly.
- **Mathlib:** `ODE_solution_unique_of_mem_Icc_right`, `ODE_solution_unique_of_mem_Icc`,
  `dist_le_of_trajectories_ODE`, `intervalIntegral.integral_hasDerivAt_right`,
  `TendstoUniformlyOn.continuousOn`, `contDiffOn_succ_iff_deriv_of_isOpen`, `HasDerivAt.prodMk`
- **Notes for V4** (audit). Openness needs `w''(T) < 0` at the first critical point. The audit
  expected the degenerate case `w' = w'' = 0` to need `C³`; V4 avoids it with the `C²` argument of
  Chen–Elliott–Qi [1, Lemma 2.5] (V4, step 4), so V4 does not use V16.
- **Audit** (fresh subagent, 13 Dec 2026): all statements true (Lipschitz identity and constant
  proved in scratch); design adequate for V4; Mathlib has no global existence theorem, so step 3
  via M2 is right. Its fixes (no V2 import, shared field API, the clamping of both arguments,
  `max L 0`, `dist_le_of_trajectories_ODE_of_mem`) are folded in above.
- **Status:** proved (13 Dec 2026), axioms std · **Risk:** med

### V4 — Note (S2): existence by shooting (Chen–Elliott–Qi [1])
- **Lean:** `GLSolvability.exists_isVortexProfile` · `Proof/Profile/Shooting.lean`; the ODE
  comparison lemmas `SolvesProfileODE.shooting_bounds`, `.false_of_two_le_slope`,
  `.false_of_slope_le`, `.deriv_deriv_neg_of_first_critical`, `.deriv_pos_of_first_eq_one`,
  `.tendsto_one_of_deriv_pos` · `Proof/Profile/ShootingBounds.lean`
- **Statement:** There is `w` with `IsVortexProfile w` and `0 < w < 1`, `w' > 0` on `(0, ∞)`.
- **Uses:** V3
- **Design** (13 Dec 2026). [1, §2] uses three tools Mathlib lacks: Bessel functions (small
  slopes oscillate), differentiability in `α` with a maximum principle for `∂_α w` (large slopes),
  and the implicit function theorem (openness). The proof below replaces them with comparison
  bounds from (1.3) alone and with the continuous dependence of V3. It needs `w ∈ C²` only, not
  the `C³` lemma (now V16).
- **Notation.** `W` is the family of V3. For `α > 0`, `w = W α` solves the truncated equation on
  `(0, ∞)`, hence (1.3) on every interval where `|w| ≤ 2`
  (`SolvesTruncatedProfileODE.solvesProfileODE` with `.mono`); near `0`,
  `|w − αr| ≤ Lα r³` and `|w' − α| ≤ Lα r²` on `(0, ρ)` (V3, uniform bounds with `A = α`).
  Write `(H)` for "`0 < w`, `w < 1` and `w' > 0` on `(0, t)`".
- **Proof.**
  1. *Comparison bounds* (`shooting_bounds`; hypotheses `0 < w < 1` on `(0, t)` and the bounds
     near `0`). Let `φ = r² w' − r w`. On `(0, t)`, `φ' = r² w'' + r w' − w = −r²(1 − w²) w ≤ 0`
     by (1.3), and `|φ(r)| ≤ r²|w' − α| + r|w − αr| ≤ 2C r⁴ → 0`. So `φ ≤ 0`
     (`antitoneOn_of_deriv_nonpos` on `Ioc 0 r`, then `le_of_tendsto` as the left end tends to
     `0`): `r w' ≤ w`. Then `(w/r)' = φ/r³ ≤ 0` and `w/r → α`, so `w ≤ αr`. Next
     `ψ = φ + α r⁴/4` has `ψ' = −r²(1 − w²)w + α r³ ≥ −r² w + α r³ ≥ 0` (as `0 < w ≤ αr`) and
     `ψ(0+) = 0`, so `φ ≥ −α r⁴/4`; then `χ = w/r − α + α r²/8` has `χ' = φ/r³ + αr/4 ≥ 0` and
     `χ(0+) = 0`, so `w ≥ αr − αr³/8`.
  2. *Large slopes* (`false_of_two_le_slope`): with `t > 1`, step 1 at `r = 1` gives
     `w(1) ≥ 7α/8 ≥ 7/4 > 1`, contradicting `w(1) < 1`.
  3. *Small slopes* (`false_of_slope_le`; `(H)` with `t > 3`, `α ≤ 1/6`). By step 1, `w ≤ αr ≤ 1/2`
     on `(0, 3]` and `2 w'(2) ≤ w(2)`. On `[2, 3]`, `(r w')' = r w'' + w' = r w (1/r² − 1 + w²)`
     (by (1.3)) `≤ r w (1/4 − 1 + 1/4) = −r w/2 ≤ −r w(2)/2` (`w` increasing). Integrating
     (or monotonicity of `r w'(r) + w(2) r²/4`): `3 w'(3) ≤ 2 w'(2) − (5/4) w(2) ≤ −w(2)/4 < 0`,
     contradicting `w'(3) > 0`.
  4. *First critical point* (`deriv_deriv_neg_of_first_critical`, [1, Lemma 2.5]). `w''(T) ≤ 0`:
     otherwise `w'` would be negative just left of `T` (`w'(T) = 0` and `(w')'(T) > 0`). By (1.3),
     `w''(T) = w(T)(1/T² − 1 + w(T)²)`. If `w''(T) = 0`, then `g = w² + 1/r² − 1` has `g(T) = 0`
     and `g'(T) = 2 w w' − 2/T³ = −2/T³ < 0`, so `g > 0` on some `(T − δ, T)`, where also `w > 0`;
     there `(r w')' = r w g > 0`, so `T w'(T) > (T − δ) w'(T − δ) > 0`, contradicting `w'(T) = 0`.
     So `w''(T) < 0`; then `1/T² − 1 + w(T)² < 0` gives `T > 1`.
  5. *First time `w = 1`* (`deriv_pos_of_first_eq_one`, [1, Lemma 2.6]). `w'(T) ≥ 0` since
     `w < 1 = w(T)` on the left. If `w'(T) = 0`, (1.3) gives `w''(T) = 1/T² > 0`, so `w' < 0` just
     left of `T` and `w > w(T) = 1` there (mean value theorem), a contradiction.
  6. *Limit* (`tendsto_one_of_deriv_pos`, [1, Lemma 2.3]). `w` increases and is bounded by `1`, so
     `w → b ∈ (0, 1]` (`tendsto_atTop_ciSup` after restricting to `(0, ∞)`, or by hand). If
     `b < 1`: for `r ≥ R₀` large, `1/r² − 1 + w² ≤ −(1 − b²)/2` and `w ≥ w(1) > 0`, so
     `(r w')' ≤ −c r` with `c = w(1)(1 − b²)/2 > 0`, and `r w'(r) ≤ R₀ w'(R₀) − c(r² − R₀²)/2`
     becomes negative, contradicting `w' > 0`. So `b = 1`.
  7. *Exit time.* For `α > 0` let `E = {r > 0 : w'(r) ≤ 0 ∨ w(r) ≥ 1}`. Near `0`, `w' > 0` and
     `w < 1` (bounds of V3), so `E ∩ (0, ρ') = ∅` for some `ρ' > 0`. If `E ≠ ∅`, `T = inf E ≥ ρ'`
     lies in `E` (`E ∩ [ρ', ∞)` is closed: `w`, `w'` are continuous on `(0, ∞)`), and `(H)` holds
     with `t = T` (`w > 0` as `w` increases from `w(0+) = 0`). By continuity `w'(T) ≥ 0` and
     `w(T) ≤ 1`, so `w'(T) = 0` or `w(T) = 1`, and not both (step 5). On `(0, T]`, `|w| ≤ 1`, so
     steps 4–5 apply on `(0, t')` for some `t' > T` with `|w| ≤ 2` there.
     - *Turning set* `A`: `α > 0` with `T < ∞`, `w'(T) = 0`, `w(T) < 1`.
     - *Overshooting set* `B`: `α > 0` with `T < ∞`, `w(T) = 1`, `w'(T) > 0`.
     - *Good set* `G`: `α > 0` with `E = ∅`, i.e. `(H)` on `(0, ∞)`.
     These partition `(0, ∞)`. It is convenient to characterise `A` and `B` by witnesses:
     `α ∈ A` iff `∃ z > 0, w'(z) = 0, w' > 0 on (0, z), w < 1 on (0, z]`; `α ∈ B` iff
     `∃ z > 0, w(z) = 1, w' > 0 on (0, z], w < 1 on (0, z)`; disjointness is then immediate.
  8. *`A` is open.* Let `α₀ ∈ A` with witness `z`. By step 4, `w''(z) < 0`, so `w' < 0` on
     `(z, z₁]` for some `z₁ > z` (`eventually_nhdsWithin_sign_eq_of_deriv_neg` for `w'` at `z`).
     Then `w` increases on `(0, z]` and decreases on `[z, z₁]`, so `w ≤ w(z) < 1` on `(0, z₁]`
     and `w'(z₁) < 0`. Let `ε > 0` be less than `−w'(z₁)` and `1 − w(z)`. By V3 (continuous
     dependence with `r₁ = z₁`) there is `η`, which we shrink to `η ≤ α₀` so that `α > 0`, such
     that `|α − α₀| < η` gives
     `|W α − W α₀| ≤ ε/2`, `|(W α)' − (W α₀)'| ≤ ε/2` on `(0, z₁]`. For such `α > 0`:
     `(W α)'(z₁) < 0` and `W α < 1` on `(0, z₁]`, so the exit time of `α` is `≤ z₁` with
     `w(T) < 1`: `α ∈ A`.
  9. *`B` is open.* Let `α₀ ∈ B` with witness `z`; `w'(z) > 0`, so `w(z₁) > 1` and `w' > 0` on
     `(0, z₁]` for some `z₁ > z`. Moreover `m = inf_{(0, z₁]} w' > 0` (`w' ≥ α₀/2` on `(0, ρ'')`
     by the V3 bounds with `C = L α₀`, taking `L r² ≤ 1/2`; compactness of `[ρ'', z₁]`). Continuous
     dependence with `ε < min(m, w(z₁) − 1)` gives, for `α` near `α₀`, `(W α)' > 0` on `(0, z₁]` and
     `W α(z₁) > 1`; the exit time is `≤ z₁` with `w' > 0` there: `α ∈ B`.
  10. *Nonempty.* `1/6 ∈ A`: the exit time exists with `T ≤ 3` (otherwise `(H)` holds on `(0, T)`
      with `T > 3`, or on `(0, 4)` if there is no exit time, contradicting step 3), and `w(T) ≤ αT
      ≤ 1/2 < 1` (step 1 on `(0, T)`, continuity), so the solution turns. `2 ∈ B`: if `T > 1` or `E
      = ∅`, `(H)` holds on `(0, t)` with `t > 1`, contradicting step 2; so `T ≤ 1`, and a turn at
      `T ≤ 1` is impossible by step 4.
  11. *Conclusion.* `(0, ∞)` is preconnected (`isPreconnected_Ioi`), `A`, `B` are open, disjoint
      and nonempty, and `A ∪ B ⊆ (0, ∞)`; so `A ∪ B ≠ (0, ∞)` and some `α* ∈ G`. For `w = W α*`:
      `(H)` on `(0, ∞)`, so `w` solves (1.3) on `(0, ∞)`; `w(0) = 0`, `w` is continuous from the
      right at `0` (V3), hence `ContinuousOn w (Ici 0)`; `C²` on `(0, ∞)`; and `w → 1` by step 6.
      This is `IsVortexProfile w`, with `0 < w < 1` and `w' > 0`.
- **Mathlib:** `antitoneOn_of_deriv_nonpos`, `monotoneOn_of_deriv_nonneg`,
  `strictMonoOn_of_deriv_pos`, `le_of_tendsto` (with `nhdsWithin_le_nhds (s := Iio T)`),
  `IsClosed.csInf_mem`, `ContinuousOn.preimage_isClosed_of_isClosed`, `isPreconnected_Ioi` with
  `IsPreconnected.subset_or_subset`, `IsCompact.exists_isMinOn`, `tendsto_atTop_ciSup` (applied to
  `x ↦ w (max x 1)`), and from `Mathlib/Analysis/Calculus/DerivativeTest.lean`:
  `eventually_nhdsWithin_sign_eq_of_deriv_pos` / `_neg`, `isLocalMin_of_deriv_deriv_pos` (step 5)
- **Lean structure** (audit). Exit lemma: if `w'(z) ≤ 0` or `w(z) ≥ 1` at some `z > 0`, then `w`
  turns or overshoots at some `T ∈ (0, z]` (closed set `Icc (ρ'/2) z ∩` preimage, `csInf_mem`);
  trichotomy, both openness proofs and nonemptiness all follow from it. Keep the turn/overshoot
  predicates, the exit lemma and the openness lemmas private in `Shooting.lean`.
- **Audit** (fresh subagent, 13 Dec 2026): verdict *ready*; no critical or major finding; all six
  `ShootingBounds` lemmas and the assembly of `exists_isVortexProfile` machine-checked in scratch
  (std axioms). Wording fixes in steps 8–10 folded in. V4 does not need V16 (step 4 is `C²`).
- **Status:** proved (13 Dec 2026), axioms std · **Risk:** med (was high: no Bessel functions
  needed)

### V5 — Any profile satisfies `|w| < 1`
- **Lean:** `Proof/Profile/Bounds.lean`
- **Statement:** If `IsVortexProfile w`, then `|w(r)| < 1` for every `r > 0`.
- **Uses:** M3
- **Proof:** Suppose `|w(r₀)| ≥ 1` for some `r₀ > 0`. Since `w(0) = 0` and `w → 1`, the maximum of
  `w` (if `w(r₀) ≥ 1`) or the minimum (if `w(r₀) ≤ −1`) is attained at an interior point. There
  `w'' = w(1/r² − 1 + w²)` has the wrong sign: at a maximum with `w ≥ 1`, `w'' ≥ w/r² > 0`; at a
  minimum with `w ≤ −1`, `w'' < 0`.
- **Status:** proved (13 Dec 2026), axioms std · **Risk:** low

### V15 — Reflection comparison (Hervé–Hervé [9, Prop. 3]; Chen–Elliott–Qi [1, Lemma 5.4])
- **Lean:** `GLSolvability.reflection_comparison` · `Proof/Profile/Reflection.lean`
- **Statement:** Let `T₀ < T` be real, `a(t) = e^{2t}` and `b(t) = e^{4T₀ − 2t}`. Let
  `φ, ψ : ℝ → ℝ` be `C²` with, for all `t`, `φ'' = φ − a(1 − φ²)φ` and `ψ'' = ψ − b(1 − ψ²)ψ`.
  Assume `φ(T₀) = ψ(T₀) = 0`, `φ'(T₀) = ψ'(T₀) > 0`, and on `(T₀, T)` both `φ > 0` and `ψ ≤ 1`.
  Then `φ < ψ` on `(T₀, T)`.
- **Uses:** none
- **Mathlib:** `strictAntiOn_of_deriv_neg`, `hasDerivAt_iff_tendsto_slope_left_right`,
  `Filter.Tendsto.div`, `Real.exp` calculus
- **Proof:** On `(T₀, ∞)`, `b < a`; at `T₀`, `a(T₀) = b(T₀) = c := e^{2T₀}`. Put
  `W = ψφ' − φψ'` and `β = b(1 − ψ²) − a(1 − φ²)`. The two equations give `W' = φψβ`, and
  `W(T₀) = 0`.
  1. *Start.* Since `ψ'(T₀) > 0`, `ψ > 0` on some `(T₀, T₀ + δ]`. The function `β` is `C¹` with
     `β(T₀) = 0` and `β'(T₀) = b'(T₀) − a'(T₀) = −4c < 0`; the terms `−2bψψ'` and `2aφφ'` vanish
     at `T₀`. Shrinking `δ` (with `δ < T − T₀`), `β' < 0` and hence `β < 0` on `(T₀, T₀ + δ]`.
     So `W' = φψβ < 0` and `W < 0` there.
  2. *Ratio.* On any interval `(T₀, s)` where `ψ > 0` and `W < 0`, the ratio `g = φ/ψ` has
     `g' = W/ψ² < 0`, so `g` is strictly decreasing. Moreover `g(t) → 1` as `t ↓ T₀`: the slopes
     `φ(t)/(t − T₀)` and `ψ(t)/(t − T₀)` both tend to `φ'(T₀) ≠ 0`. Hence `g < 1`, that is
     `φ < ψ`, on `(T₀, s)`.
  3. *Continuation.* Let `τ = sup{s ∈ (T₀, T] : φ < ψ on (T₀, s)}`. By steps 1–2, `τ ≥ T₀ + δ`.
     - On `(T₀, τ)` we have `0 < φ < ψ ≤ 1`, so `ψ > 0` and `φ² < ψ²`.
     - Since `b ≤ a` and `1 − ψ² ≥ 0`, `β ≤ a(1 − ψ²) − a(1 − φ²) = a(φ² − ψ²) < 0`.
     - Hence `W < 0` on `(T₀, τ)`, and `g` is strictly decreasing there with `g < 1`.
     - Suppose `τ < T`. By continuity, `ψ(τ) ≥ φ(τ) > 0`, so `g` is continuous at `τ`. For
       `T₀ < s < s' < τ`, `g(τ) = lim_{t↑τ} g(t) ≤ g(s') < g(s) < 1`. Then `φ < ψ` on
       `(T₀, τ + ε)`, contradicting the maximality of `τ`. So `τ = T`.
- **Hypotheses:** no positivity of `ψ` is assumed; steps 1 and 3 supply it. Nothing is assumed at
  `T`, and nothing about `φ ≤ 1`.
- **Sources:** [9, p. 431, Prop. 3] and [1, p. 1085, Lemma 5.4] prove this inequality, starting
  from a fourth-order Taylor comparison at `T₀`. Step 1 replaces that comparison with the sign of
  `β'(T₀)`; the expansions agree, since `W ≈ −cp²(t − T₀)⁴` and `g ≈ 1 − c(t − T₀)³/3` with
  `p = φ'(T₀)`. Step 3 follows [9] (the Wronskian ratio); [1] instead uses an interior-maximum
  argument.
- **Status:** proved (13 Dec 2026), axioms std · **Risk:** low


### V16 — Bootstrap regularity for the profile equation
- **Lean:** `GLSolvability.SolvesProfileODE.contDiffOn_infty`,
  `GLSolvability.SolvesProfileODE.deriv_deriv_deriv`,
  `GLSolvability.IsVortexProfile.contDiffOn_infty` · `Proof/Profile/Bootstrap.lean`
- **Why** (13 Dec 2026). V10 needs `w ∈ C^∞(0, ∞)`, and V7 needs `C³` at a degenerate critical
  point (`w' = w'' = 0`, where the differentiated equation gives `w''' = −2w/r³`). The author
  approved a small `C³` lemma for V4 on 13 Dec 2026; since V7 and V10 need it too, it is a node of
  its own, so that they do not depend on the shooting argument. (V4's design turned out not to
  need it: see V4.)
- **Statement.** Let `s ⊆ (0, ∞)` be open and `w` a solution of (1.3) on `s`
  (`SolvesProfileODE w s`: `C²` on `s` and the equation at every point of `s`).
  (a) `w` is `C^∞` on `s`.
  (b) At every `r ∈ s`,
      `w'''(r) = −w''(r)/r + 2w'(r)/r² − 2w(r)/r³ − (1 − 3w(r)²) w'(r)`.
  (c) A vortex profile is `C^∞` on `(0, ∞)`.
- **Uses:** none
- **Also uses:** the predicate `SolvesProfileODE` (V1) and S2.
- **Proof.**
  (a) Let `g(r) = −(1/r) w'(r) + (1/r²) w(r) − (1 − w(r)²) w(r)`; the equation says
      `w'' = g` on `s`. By induction on `n : ℕ`, `w` is `C^{n+2}` on `s`: if so, `w'` is
      `C^{n+1}` on `s` (`ContDiffOn.deriv_of_isOpen`), `r ↦ 1/r` is smooth on `s ⊆ (0, ∞)`, so `g`
      is `C^{n+1}` on `s`, hence `w'' = g` is (`ContDiffOn.congr`), so `w'` is `C^{n+2}` and `w`
      is `C^{n+3}` (`contDiffOn_succ_iff_deriv_of_isOpen` twice: `w`, `w'` are differentiable on
      `s` since they are `C¹`). Conclude with `contDiffOn_infty`.
  (b) `deriv (deriv w) =ᶠ[𝓝 r] g` since `s` is open (`Filter.EventuallyEq.deriv_eq`); `w` and
      `w'` are differentiable at `r` (from (a), or `C²`), so `g` has derivative
      `(1/r²) w' − (1/r) w'' − (2/r³) w + (1/r²) w' − (1 − 3w²) w'` at `r` (product and
      quotient rules; `w''` appears from differentiating `−(1/r) w'`), which is the stated form
      (`field_simp; ring`).
  (c) (a) with `s = Ioi 0` and `IsVortexProfile.solvesProfileODE`.
- **Mathlib:** `contDiffOn_infty`, `contDiffOn_succ_iff_deriv_of_isOpen`,
  `ContDiffOn.deriv_of_isOpen`, `ContDiffOn.congr`, `Filter.EventuallyEq.deriv_eq`,
  `HasDerivAt.mul`, `HasDerivAt.inv`
- **Lean notes** (audit). Inside `SolvesProfileODE.contDiffOn_infty` write
  `_root_.contDiffOn_infty` (the bare name is the theorem being proved). Induct on
  `ContDiffOn ℝ (n + 2 : ℕ) w s`; the `ω` side condition of `contDiffOn_succ_iff_deriv_of_isOpen`
  closes by `simp`. For `w²` use `(hasDerivAt_pow 2 (w r)).comp r hd`.
- **Audit** (fresh subagent, 13 Dec 2026): all statements true; proved in scratch (about 90 lines,
  std axioms); only Lean-level fixes, folded in above.
- **Status:** proved (13 Dec 2026), axioms std · **Risk:** low
### V6 — Any profile is positive (core of Corollary V′)
- **Lean:** `GLSolvability.IsVortexProfile.pos` · `Proof/Profile/Positivity.lean`; step 3 in
  `Proof/Profile/LogVariable.lean` (`logProfile`, `reflect` and their equations)
- **Statement:** If `IsVortexProfile w`, then `w(r) > 0` for every `r > 0`.
- **Uses:** V5, V15, M17
- **Mathlib:** `ContinuousOn.preimage_isClosed_of_isClosed`, `IsClosed.csSup_mem`,
  `intermediate_value_Ioo`, `ODE_solution_unique_of_mem_Icc_right`, `HasDerivAt.comp`,
  `Real.hasDerivAt_exp`, `contDiffOn_succ_iff_deriv_of_isOpen`, `ContDiffOn.deriv_of_isOpen`,
  `tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within`
- **Proof:** The reflection of [9, Prop. 3] and [1, Lemma 5.4], used once, at the last zero of
  `w`. By V5, `|w| < 1` on `(0, ∞)`.
  1. *Last zero.* Let `Z₀ = {r ≥ 0 : w(r) = 0}`.
     - `Z₀` is closed, because `w` is continuous on the closed set `[0, ∞)`, and it contains `0`.
     - Choose `M` with `w > 1/2` on `[M, ∞)`. Then `Z₀ ⊂ [0, M)`, so `R₀ = sup Z₀` lies in `Z₀`.
     - If `R₀ = 0`, then `w` has no zero in `(0, ∞)`, and `w > 0` there by the intermediate value
       theorem, since `w → 1`.
     - Otherwise `R₀ > 0`, and `w > 0` on `(R₀, ∞)` for the same reason. We derive a
       contradiction.
  2. *Transversality.* Suppose `w'(R₀) = 0`.
     - On `[R₀, R₀ + 1]`, `Y = (w, w')` and `Y = 0` both solve the **linear** system
       `Y' = A(r)Y` with `A(r) = [[0, 1], [−(1 − 1/r² − w(r)²), −1/r]]`, and both vanish at `R₀`.
     - On that interval the field `Y ↦ A(r)Y` is Lipschitz with constant
       `K = 2 + 1/R₀² + 1/R₀`. Here `|w| < 1` (V5) and `R₀ > 0` bound the entries of `A`.
     - `ODE_solution_unique_of_mem_Icc_right` then gives `w = 0` on `[R₀, R₀ + 1]`, contradicting
       `w > 0` on `(R₀, ∞)`. In Lean this step is M17, with `p = 1/r` and
       `q = 1 − 1/r² − w²`, whose Lipschitz constant comes from compactness instead of V5.

     So `w'(R₀) ≠ 0`. The right difference quotients `w(r)/(r − R₀)` are positive, so their limit
     `w'(R₀)` is `≥ 0`. Hence `w'(R₀) > 0`.
  3. *Logarithmic variable.*
     - `φ(t) = w(e^t)` is `C²` on `ℝ`. Multiplying the ODE by `r²` gives
       `r²w'' + rw' = w − r²(1 − w²)w`, that is `φ'' = φ − e^{2t}(1 − φ²)φ`.
     - Let `T₀ = log R₀` and `ψ(t) = −φ(2T₀ − t) = −w(R₀²e^{−t})`. Then
       `ψ'' = ψ − e^{4T₀ − 2t}(1 − ψ²)ψ`, `ψ(T₀) = 0` and `ψ'(T₀) = φ'(T₀) = R₀w'(R₀) > 0`.
     - `ψ < 1` everywhere by V5, and `φ > 0` on `(T₀, ∞)`.
  4. *Comparison.* V15, applied for every `T > T₀`, gives `φ < ψ` on `(T₀, ∞)`, that is
     `w(r) < −w(R₀²/r)` for every `r > R₀`.
  5. *Contradiction.* As `r → ∞`, `w(r) → 1` and `w(R₀²/r) → w(0) = 0`, by continuity of `w` at
     `0` within `[0, ∞)`. So `1 ≤ 0`.
  - *Dependencies.* The proof uses only `IsVortexProfile`, V5, V15 and M17 (a corollary of
    `ODE_solution_unique_of_mem_Icc_right`). It needs no expansion at `0` or `∞`, no shooting
    theory and no general linear-ODE theory (M1). So it cannot form a
    cycle with the rest of chapter V; V7, V8, V11 and V12 come after it.
  - *Sources.* In [1], problem (1.2) assumes `u ≥ 0`, and the proof of Lemma 3.2 uses it. But §5
    of [1] is sign-free: Lemma 5.4, together with the first paragraph of the proof of Theorem 5.2
    (p. 1086), is steps 4–5 above. The case `t₀ = −∞` on p. 433 of [9] is the same argument.
  - *Numerical sanity check (not part of the proof).* Scratch RK4 integrations of the oscillating
    solutions `w_a`, `a ∈ {0.1, 0.3, 0.5, 0.58}`, after the first zero:
    - the supremum of `|φ/ψ|` is `1`, approached only as `t ↓ T₀`;
    - on a 400-point grid up to the next zero, the ratio decreases strictly.

    Both audits also ran random trials of V15 as stated (300 and 400) and found no
    counterexample.
- **Status:** proved (13 Dec 2026), axioms std · **Risk:** low

### V7 — (P2): `0 < w < 1` and `w' > 0`
- **Lean:** `GLSolvability.IsVortexProfile.deriv_pos`, `GLSolvability.IsVortexProfile.strictMonoOn`
  · `Proof/Profile/Monotone.lean`
- **Statement:** If `IsVortexProfile w`, then `w'(r) > 0` for every `r > 0`, and `w` is strictly
  increasing on `[0, ∞)`. (With V5 and V6, `0 < w < 1` on `(0, ∞)`.)
- **Uses:** V4, V6, V8, M3
- **Design change** (autonomous, 13 Dec 2026). The old text used `C³` at a degenerate critical point
  (`w' = w'' = 0`, from V16) and a local maximum followed by a local minimum. V4 part 1 already
  proves, with `C²` only, that `w'' < 0` at the *first* critical point
  (`SolvesProfileODE.deriv_deriv_neg_of_first_critical`, Chen–Elliott–Qi [1, Lemma 2.5]); the
  minimum after it comes from compactness. So V7 uses V4 (part 1) and no longer V5, V16.
- **Proof.** Write `w'` for `deriv w` and `w''` for `deriv (deriv w)`. At every `r > 0` the
  equation (1.3) reads `w'' = −w'/r + w/r² − (1 − w²) w`; at a critical point (`w'(r) = 0`) it gives
  `w''(r) = w(r) (1/r² − 1 + w(r)²)`. (∗)
  1. *`w' > 0` near `0`.* By V8 (`exists_origin_bounds`) there are `α > 0`, `ρ > 0`, `C` with
     `|w' − α| ≤ C r²` on `(0, ρ)`. So `w' > 0` on `(0, ρ']` for `ρ' = min (ρ/2) (√(α/(2|C|+1)))`
     (any explicit positive `ρ' < ρ` with `|C| ρ'² < α` works).
  2. *First zero.* Suppose `w'(r₀) ≤ 0` for some `r₀ > 0`; then `r₀ > ρ'`. The set
     `E = Icc ρ' r₀ ∩ {r | w' r ≤ 0}` is closed (`w'` is continuous on `(0, ∞)`:
     `IsVortexProfile.continuousOn_deriv`; use `ContinuousOn.preimage_isClosed_of_isClosed`),
     bounded below and nonempty; let `T = sInf E ∈ E` (`IsClosed.csInf_mem`). Then `w'(T) ≤ 0`,
     `T > ρ'` (since `w'(ρ') > 0`), and `w' > 0` on `(0, T)` (on `(0, ρ']` by step 1, on
     `[ρ', T)` by minimality). Since `w'` is continuous at `T` and positive to the left of `T`,
     `w'(T) ≥ 0` (`ge_of_tendsto` along `𝓝[<] T`, with `Ioo_mem_nhdsLT`), so
     `w'(T) = 0`.
  3. *`w''(T) < 0`.* Apply `SolvesProfileODE.deriv_deriv_neg_of_first_critical` (V4 part 1) with
     `t = T + 1`, `hw.solvesProfileODE.mono`, `0 < w T` (V6, `IsVortexProfile.pos`), `w'(T) = 0` and
     `w' > 0` on `(0, T)`: `w''(T) < 0` (and `T > 1`). By (∗) and `w(T) > 0`:
     `w(T)² < 1 − 1/T²`. (∗∗)
  4. *`w` dips after `T`.* `w''(T) < 0` and `w'(T) = 0`, so `w' < 0` on `(T, T + δ)` for some
     `δ > 0` (`eventually_nhdsWithin_sign_eq_of_deriv_neg` with `f = deriv w` — despite its name
     it gives an `𝓝 T` statement — then `deriv_neg_right_of_sign_deriv` and
     `mem_nhdsGT_iff_exists_Ioo_subset`). Let `s = T + δ/2`; `strictAntiOn_of_deriv_neg` on
     `Icc T s` (`interior_Icc`) gives `w(s) < w(T)`.
  5. *`w` comes back.* `w(T) < 1` by (∗∗), and `w → 1` (`hw.tendsto_atTop`), so there is `R > s`
     with `w(R) > w(T)`.
  6. *Interior minimum.* `w` is continuous on `[T, R]`, so it has a minimum there at some `r₂`
     (`IsCompact.exists_isMinOn`). Since `w(r₂) ≤ w(s) < w(T) < w(R)`, `r₂ ∈ (T, R)`, so
     `IsLocalMin w r₂` (`IsMinOn.isLocalMin` with `Icc_mem_nhds`). Hence `w'(r₂) = 0`
     (`IsLocalMin.deriv_eq_zero`) and `w''(r₂) ≥ 0` (M3, `IsLocalMin.deriv_deriv_nonneg`, with
     `hw.continuousAt`). By (∗) and `w(r₂) > 0` (V6): `w(r₂)² ≥ 1 − 1/r₂²`.
  7. *Contradiction.* `r₂ > T > 0` gives `1/r₂² < 1/T²`, so with (∗∗)
     `w(r₂)² ≥ 1 − 1/r₂² > 1 − 1/T² > w(T)²`. But `0 < w(r₂) < w(T)` gives `w(r₂)² < w(T)²`.
     Hence `w' > 0` on `(0, ∞)`.
  8. *`strictMonoOn`.* `strictMonoOn_of_deriv_pos` on the convex set `Ici 0`, with
     `hw.continuousOn` and `interior (Ici 0) = Ioi 0` (`interior_Ici`).
- **Size:** about 150 lines.
- **Mathlib:** `IsClosed.csInf_mem`, `ContinuousOn.preimage_isClosed_of_isClosed`, `ge_of_tendsto`,
  `eventually_nhdsWithin_sign_eq_of_deriv_neg`, `deriv_neg_right_of_sign_deriv`,
  `IsCompact.exists_isMinOn`, `IsMinOn.isLocalMin`, `IsLocalMin.deriv_eq_zero`,
  `strictMonoOn_of_deriv_pos`, `strictAntiOn_of_deriv_neg`
- **Audit** (fresh subagent, 13 Dec 2026): verdict *ready*; no critical or major finding; the
  whole node machine-checked in scratch (std axioms). Lemma names in steps 2 and 4 corrected.
- **Status:** proved (13 Dec 2026), axioms std · **Risk:** low

### V8 — (P3): asymptotics at the origin, with the sign
- **Lean:** `GLSolvability.IsVortexProfile.exists_origin_expansion`,
  `GLSolvability.IsVortexProfile.exists_origin_bounds` · `Proof/Profile/Origin.lean`
- **Statement:** For every profile `w` there is `α > 0` with `w(r)/r → α` as `r ↓ 0`, and, with
  `β = −α/8` (the coefficient of `r³` used by T2 and H1):
  (a) `w(r) = r a(r²)` on `[0, √δ)` for some `δ > 0` and some `a`, `C^∞` on `(−δ, δ)`, with
  `a(0) = α`, `a'(0) = β` and `4 s a'' + 8 a' + (1 − s a²) a = 0` on `(−δ, δ)`;
  (b) as `r ↓ 0`: `w = αr + O(r³)`, `w' = α + O(r²)`, `w = αr + βr³ + O(r⁵)` and
  `w' = α + 3βr² + O(r⁴)`, `w'' = 6βr + O(r³) = −(3α/4) r + O(r³)` and
  `w'/w = 1/r + 2(β/α) r + O(r³) = 1/r − r/4 + O(r³)` (one `ρ > 0` and one constant `C` for all
  six bounds on `(0, ρ)`). The last two are what T2, H1 (`2w'/w − 2/r = −r/2 + O(r³)`) and T1
  use.
  The sign `α > 0` comes from V6, which is proved and does not use V8. (Previously the sign was
  deferred to V12; that part of V12 is now V8.)
- **Uses:** V1, V2, V6
- **Proof:**
  1. *`w/r` has a limit.* `w` solves (1.3) on `(0, ∞)` (`IsVortexProfile.solvesProfileODE`), hence
     on `(0, 1)` (`SolvesProfileODE.mono`), and `w → 0` as `r ↓ 0` (`tendsto_nhdsWithin_zero`
     gives `𝓝[≥] 0`; restrict to `𝓝[>] 0`). The converse half of V1
     (`exists_tendsto_div_of_solvesProfileODE`) gives `α` with `w/r → α`.
  2. *Sign.* `w > 0` on `(0, ∞)` (V6, `IsVortexProfile.pos`), so `w(r)/r > 0` and `α ≥ 0`
     (`ge_of_tendsto`). If `α = 0`, V2 (b) gives `w = 0` on some `(0, ε')`, contradicting `w > 0`.
     So `α > 0`.
  3. *Representation.* Apply V1 existence (`exists_regular_local_solution`) with `A = α`; take
     `δ₀, a = a_α, L`. Then `w_reg(r) = r a(r²)` solves (1.3) on `(0, √δ₀)`, and
     `w_reg(r)/r = a(r²) → a(0) = α` (`a` is continuous at `0`). The uniqueness half of V1 gives
     `ε' > 0` with `w = w_reg` on `(0, ε')`. With `δ = min(δ₀, ε'²)`, `(0, √δ) ⊆ (0, ε')` and
     `(−δ, δ) ⊆ (−δ₀, δ₀)`; the properties of `a` restrict (`a` itself is unchanged). The common
     interval for the uniqueness step is `(0, √δ₀)`. At `r = 0`: `w(0) = 0 = 0 · a(0)`.
  4. *Bounds.* `a''` is continuous on `(−δ, δ)` (`ContDiffOn.deriv_of_isOpen`,
     `continuousOn_deriv_of_isOpen`), so `|a''| ≤ M` on `Icc 0 (δ/2)` for some `M ≥ 0`
     (`IsCompact.exists_bound_of_continuousOn`, then `max M₀ 0`; no supremum). For
     `0 ≤ s ≤ δ/2`: `|a'(s) − β| ≤ M s` (`Convex.norm_image_sub_le_of_norm_deriv_le`) and
     `|a(s) − α − β s| ≤ M s²/2` (`image_norm_le_of_norm_deriv_right_le_deriv_boundary` with
     `B(t) = M t²/2`); also `|a(s) − α| ≤ (|β| + M δ) s` and
     `|a'(s)| ≤ |β| + M δ`. On the open interval `(0, √δ)` we have `w = w_reg`, hence
     `w'(r) = a(r²) + 2 r² a'(r²)` (chain rule and `Filter.EventuallyEq.deriv_eq`). With `s = r²`,
     `ρ = √(δ/2)`:
     - `w − αr = r (a(s) − α)`, `w' − α = (a(s) − α) + 2s a'(s)`: `O(r³)`, `O(r²)`;
     - `w − αr − βr³ = r (a(s) − α − βs)`: at most `(M/2) r⁵`;
     - `w' − α − 3βr² = (a(s) − α − βs) + 2s (a'(s) − β)`: at most `(5M/2) r⁴`;
     - `w''`: by the ODE (`IsVortexProfile.deriv_deriv_eq`), `w'' = w/r² − w'/r − (1 − w²) w`, and
       `w − r w' = −2βr³ + O(r⁵)`, `(1 − w²) w = αr + O(r³)`, so `w'' = (−2β − α) r + O(r³)
       = −(3α/4) r + O(r³)`;
     - `w'/w`: `r w' − w + (r²/4) w = (2β + α/4) r³ + O(r⁵) = O(r⁵)` (as `β = −α/8`), and
       `r w ≥ α r²/2` once `C r² ≤ α/2`; dividing gives `w'/w − (1/r − r/4) = O(r³)`. Shrink `ρ`
       accordingly.
     Lean tip: in `hda.hasDerivAt.comp r hp` with inner function `r ^ 2`, pass
     `(h := fun r ↦ r ^ 2)` explicitly (otherwise it unifies with `Real.mul (npowRec 1 r)`).
- **Planning notes** (audit). V12's file cannot be `Bounds.lean` (V6's `Positivity.lean` imports
  it, and V12 uses V6 and V8): use `Proof/Profile/Estimates.lean`. V10 should list V8 in its Uses
  (`W = (x₁ + ix₂) a(|x|²)` at `x = 0`).
- **Audit** (fresh subagent, 13 Dec 2026): all statements true (proved in scratch, std axioms);
  no cycle (V6 uses V5, V15, M17). The `w''` and `w'/w` bounds were added on its advice.
- **Status:** proved (13 Dec 2026), axioms std · **Risk:** low

### V9 — (P4), paper (1.4): asymptotics at infinity
- **Lean:** `GLSolvability.abs_le_div_pow_of_massive`,
  `GLSolvability.IsVortexProfile.exists_infinity_bounds` · `Proof/Profile/Infinity.lean`
- **Statement:** For every profile, as `r → ∞`: `w = 1 − 1/(2r²) + O(r⁻⁴)`, more precisely
  `w = 1 − 1/(2r²) − 9/(8r⁴) + O(r⁻⁶)`; `w' = r⁻³ + O(r⁻⁵)`; `w'' = −3r⁻⁴ + O(r⁻⁶)`. In Lean:
  `∃ R C, 0 < R ∧ ∀ r ≥ R, |w − (1 − 1/(2r²))| ≤ C/r⁴ ∧ |w − (1 − 1/(2r²) − 9/(8r⁴))| ≤ C/r⁶ ∧
  |w' − 1/r³| ≤ C/r⁵ ∧ |w'' + 3/r⁴| ≤ C/r⁶`.
- **Uses:** V5, M7
- **Design change** (autonomous, 13 Dec 2026). The old plan (barrier, then a Volterra correction
  with M2/M18, then `w'` "as in [9, §4]") is replaced by three applications of one barrier lemma
  and a monotonicity argument for `r v'`; M2 and M18 are not needed. The `r⁻⁴` term of `w` and the
  bound for `w''` are added because T1 needs `(w'/w)' = −3r⁻⁴ + O(r⁻⁶)` ("with derivatives").
- **Proof.** Let `v = 1 − w`. By V5, `0 < v` on `(0, ∞)`; `v → 0`. For `r > 0`, (1.3) becomes
  `v'' + v'/r − c v = −1/r²`, with `c = 2 − 3v + v² + 1/r²` (expand
  `(1 − (1 − v)²)(1 − v) = 2v − 3v² + v³`). (E)
  Write `L u = u'' + u'/r − c u`. `c` is continuous on `(0, ∞)`, and `c ≥ w(1 + w) ≥ 10/9 ≥ 1`
  once `w ≥ 2/3`, which holds on `[R₀, ∞)` for some `R₀ > 0` (`w → 1`). For `n : ℕ`,
  `(r⁻ⁿ)'' + (r⁻ⁿ)'/r = n² r⁻ⁿ⁻²`.
  1. *Barrier lemma* (`abs_le_div_pow_of_massive`). Hypotheses as in the stub; let
     `B = max (2K) (Rⁿ |u(R)|)` and `z = B r⁻ⁿ`. On `[R, ∞)`, `2n² ≤ R² ≤ r²` and `c ≥ 1` give
     `L z = B r⁻ⁿ (n²/r² − c) ≤ −B r⁻ⁿ/2 ≤ −K r⁻ⁿ`, so `L(u − z) ≥ −K r⁻ⁿ + K r⁻ⁿ ≥ 0` and
     likewise `L(−u − z) ≥ 0`. Fix `r ≥ R` and `ε > 0`; pick `R' > r` with `|u(R')| < ε` (`hlim`).
     On `[R, R']` apply M7 (`le_max_of_secondOrder_nonneg` with `β = 1/r`, `γ = −c`, both
     continuous on `Icc R R'` since `R > 0`) to `u − z`: `u − z ≤ max 0 (max (u(R) − z(R))
     (u(R') − z(R')))` on `[R, R']`, with `u(R) − z(R) ≤ 0` (as `B ≥ Rⁿ|u(R)|`) and
     `u(R') − z(R') ≤ u(R') < ε`. So `u(r) − z(r) ≤ ε` for every `ε > 0`, hence `u ≤ z`; the same
     for `−u`. (`u − z` and `−u − z` are continuous on `Icc R R'` and twice differentiable on
     `Ioo R R'`; `deriv` of `B / r ^ n` by `HasDerivAt` and `Filter.EventuallyEq.deriv_eq`.)
  2. *`v = O(r⁻²)`.* Apply step 1 to `u = v`, `n = 2`, `K = 1`, on `[R₁, ∞)` with
     `R₁ = max R₀ 3` (`2·2² ≤ 9`): `|v| ≤ A/r²`. (`v` is `C²` on `(0, ∞)`; `deriv v = −deriv w`,
     `deriv (deriv v) = −deriv (deriv w)` on `(0, ∞)` by `deriv_const_sub` and eventual equality.)
  3. *`e = v − 1/(2r²) = O(r⁻⁴)`.* `L(1/(2r²)) = 2/r⁴ − c/(2r²)`, so by (E)
     `L e = (c − 2)/(2r²) − 2/r⁴`. Since `c − 2 = −3v + v² + 1/r²` and `|v| ≤ A/r²`, `r ≥ 1`:
     `|c − 2| ≤ (3A + A² + 1)/r²` and `|L e| ≤ K₂/r⁴` with `K₂ = (3A + A² + 1)/2 + 2`. Step 1 with
     `n = 4` on `[R₂, ∞)`, `R₂ = max R₁ 6` (`2·4² ≤ 36`): `|e| ≤ B₂/r⁴`. `e → 0` since `v → 0`.
  4. *`e₂ = v − 1/(2r²) − 9/(8r⁴) = O(r⁻⁶)`.* `L(9/(8r⁴)) = 18/r⁶ − 9c/(8r⁴)`. With
     `δ = c − 2 = −1/(2r²) − 3e + v²` (substitute `v = 1/(2r²) + e`):
     `L e₂ = δ/(2r²) − 2/r⁴ − 18/r⁶ + 9c/(8r⁴) = (−3e + v²)/(2r²) + 9δ/(8r⁴) − 18/r⁶`
     (the `r⁻⁴` terms cancel: `−1/(4r⁴) − 2/r⁴ + 9/(4r⁴) = 0`). With `|e| ≤ B₂/r⁴`, `|v| ≤ A/r²`
     and `|δ| ≤ (3A + A² + 1)/r²`: `|L e₂| ≤ K₃/r⁶`. Step 1 with `n = 6` on `[R₃, ∞)`,
     `R₃ = max R₂ 9` (`2·6² ≤ 81`): `|e₂| ≤ B₃/r⁶`. This gives the first two bounds for `w`
     (`|w − (1 − 1/(2r²))| = |e| ≤ 9/(8r⁴) + B₃/r⁶`).
  5. *`w' = r⁻³ + O(r⁻⁵)`.* Let `q(r) = r v'(r)`. By (E), `q' = v' + r v'' = r (c v − 1/r²)`, and
     `c v − 1/r² − 2/r⁴ = 2e₂ − 3 e (v + 1/(2r²)) + v³ + e/r²` (expand `c v = 2v − 3v² + v³ + v/r²`
     with `v = 1/(2r²) + 9/(8r⁴) + e₂`, `v² − 1/(4r⁴) = e (v + 1/(2r²))`), so
     `|q' − 2/r³| ≤ K₄/r⁵` on `[R₃, ∞)`. Then `g₊ = q + 1/r² + K₄/(4r⁴)` is antitone and
     `g₋ = q + 1/r² − K₄/(4r⁴)` is monotone on `[R₃, ∞)` (`antitoneOn_of_deriv_nonpos`,
     `monotoneOn_of_deriv_nonneg` on `Ici R₃`). Fix `r ≥ R₃`.
     - If `g₊(r) = −ε < 0`: for `t ≥ r`, `q(t) ≤ g₊(t) ≤ −ε`, so `v'(t) ≤ −ε/t`, so
       `t ↦ v(t) + ε log t` is antitone on `[r, ∞)` and `v(t) ≤ v(r) − ε log (t/r) < 0` for large
       `t`, contradicting `v > 0`.
     - If `g₋(r) = ε > 0`: for `t ≥ r`, `q(t) ≥ ε − 1/t² ≥ ε/2` once `t² ≥ 2/ε`, so
       `t ↦ v(t) − (ε/2) log t` is monotone there and `v → ∞`, contradicting `v → 0`.
     So `|q(r) + 1/r²| ≤ K₄/(4r⁴)`, that is `|v'(r) + 1/r³| ≤ K₄/(4r⁵)`; and `w' = −v'`.
  6. *`w''`.* By (1.3), `w'' = −w'/r + w/r² − (1 − w²) w`. Substituting `w = 1 − v`,
     `v = 1/(2r²) + 9/(8r⁴) + e₂` and `w' = 1/r³ + d` with `|d| ≤ K₅/r⁵` gives
     `w'' + 3/r⁴ = O(r⁻⁶)`: using `(1 − w²) w = 1/r² + (3/2)/r⁴ + O(r⁻⁶)` and
     `w/r² = 1/r² − 1/(2r⁴) + O(r⁻⁶)`, the `r⁻²` terms cancel and at order `r⁻⁴`
     `−1 − 1/2 − 3/2 + 3 = 0`; `d/r = O(r⁻⁶)`.
  Take `R = R₃` and `C` the largest of the constants (with `r ≥ 1`, so `r⁻ᵏ ≤ r⁻ʲ` for `k ≥ j`).
- **Lean notes.** Keep the algebra in steps 3–6 as explicit identities proved by `field_simp; ring`
  followed by `abs` estimates (`abs_add`, `abs_mul`, `pow_le_pow_left`), rather than `nlinarith` on
  the whole expression. A private lemma for `deriv` and `deriv ∘ deriv` of `a / r ^ n` on `Ioi 0`
  serves steps 1, 3 and 4.
- **Audit fixes** (fresh subagent, 14 Dec 2026).
  - `c ≥ 1` follows directly from `v < 1/3` (`2 − 3v ≥ 1`, `v² ≥ 0`, `r⁻² ≥ 0`); the same bound
    serves step 5's second contradiction.
  - Step 6: `w'' + 3/r⁴ = −X − (w' − 1/r³)/r` with `X = c v − 1/r² − 2/r⁴` already bounded in
    step 5 (`linear_combination` from (E)); no new expansion.
  - Lean: scaled variables `x = v r²`, `y = e r⁴`, `z = e₂ r⁶`, introduced opaquely; forcing
    terms as `P/rᵏ` by `field_simp; ring`, bounded by `linarith` (avoid `nlinarith` with `set`).
    Put step 5 in its own lemma (heartbeats). `HasDerivAt.fun_div`/`fun_add`/`fun_mul`,
    `deriv.fun_neg`, `abs_add_le`.
  - Downstream caveat: V9 gives no `w'''` asymptotics; differentiating (1.3) with V16 gives only
    `w''' = O(r⁻⁵)`.
- **Audit** (fresh subagent, 14 Dec 2026): verdict *ready*; no critical or major finding; both
  statements machine-checked in scratch (std axioms, default heartbeats).
- **Size:** about 600 lines.
- **Mathlib:** `le_max_of_secondOrder_nonneg` (M7), `antitoneOn_of_deriv_nonpos`,
  `monotoneOn_of_deriv_nonneg`, `Real.tendsto_log_atTop`, `Filter.EventuallyEq.deriv_eq`,
  `deriv_const_sub`
- **Status:** proved (14 Dec 2026), axioms std · **Risk:** med

### V10 — (P5): smoothness of `W` and the vortex equation
- **Lean:** `GLSolvability.IsVortexProfile.contDiff_vortex`,
  `GLSolvability.IsVortexProfile.laplacian_vortex` · `Proof/Profile/Smooth.lean`
- **Statement:** If `IsVortexProfile w` and `W = vortex w`, then
  (a) `W ∈ C^∞(ℝ²; ℂ)`;
  (b) `ΔW(x) + (1 − |W(x)|²) W(x) = 0` for every `x ∈ ℝ²`, with Mathlib's Laplacian (as in
      `linearizedOp`: the real scalar `1 − ‖W x‖²` cast to `ℂ`).
  (`w ∈ C^∞(0, ∞)` is V16 (c).)
- **Uses:** V8, V16, M6, G1, S2, S3
- **Proof.**
  1. *Off the origin.* For `x ≠ 0`, `vortex w =ᶠ[𝓝 x] fun y ↦ (w ‖y‖ / ‖y‖ : ℝ) • (y₀ + y₁ i)`
     (unfold the `if`: `{y ≠ 0}` is open; `(a : ℂ) * z / (b : ℂ) = ((a / b : ℝ) : ℂ) * z`). Here
     `‖·‖` is `C^∞` at `y ≠ 0` (`contDiffAt_norm`), `w` is `C^∞` at `‖x‖ > 0` (V16 (c), open set),
     the real quotient is `C^∞` since `‖x‖ ≠ 0`, `Complex.ofRealCLM` and the coordinate maps
     `y ↦ (y i : ℂ)` are continuous linear, and products of `ℂ`-valued `C^∞` maps are `C^∞`
     (`ContDiffAt.mul`, `ℂ` as a normed `ℝ`-algebra). So `vortex w` is `C^∞` at `x`
     (`ContDiffAt.congr_of_eventuallyEq`).
  2. *Near the origin.* V8 (`IsVortexProfile.exists_origin_expansion`) gives `δ > 0` and `a`,
     `C^∞` on `(−δ, δ)`, with `w r = r a(r²)` for `r ∈ [0, √δ)`. For `‖y‖ < √δ`:
     `vortex w y = (a(‖y‖²) : ℂ) * (y₀ + y₁ i)` (for `y ≠ 0`, `w‖y‖/‖y‖ = a(‖y‖²)`; for `y = 0` both
     sides are `0`). `y ↦ ‖y‖²` is `C^∞` (`contDiff_norm_sq`) with values in `[0, δ) ⊆ (−δ, δ)`,
     so the right side is `C^∞` at every `y` with `‖y‖ < √δ`, in particular at `0`. With step 1 and
     `contDiff_iff_contDiffAt`, (a) follows.
  3. *The equation off the origin.* For `x ≠ 0` there are `r > 0`, `θ` with
     `EuclideanSpace.polar r θ = x` (`θ = Complex.arg (x₀ + x₁ i)`, `r = ‖x₀ + x₁ i‖`, with
     `Complex.norm_mul_cos_arg`, `Complex.norm_mul_sin_arg`; the pattern is already used in
     `Proof/Fourier/Modes.lean`); state it as `∃ r θ, 0 < r ∧ polar r θ = x` and substitute. By M6
     (`laplacian_eq_polar`, needs `ContDiffAt ℝ 2`), `ΔW(x) = U_rr + r⁻¹ U_r + r⁻² U_θθ` with `U(s,
     φ) = W(polar s φ)`. By G1 (`vortex_polar`), `U(s, θ) = w(s) e^{iθ}` for `s > 0` (eventually
     near `r`) and `U(r, φ) = w(r) e^{iφ}` for all `φ`. So `U_r = w'(r) e^{iθ}`, `U_rr = w''(r)
     e^{iθ}` (the first derivatives agree near `r`), `U_θθ = −w(r) e^{iθ}`, and `ΔW(x) = (w'' +
     w'/r − w/r²)(r) e^{iθ} = −(1 − w(r)²) w(r) e^{iθ}` by (1.3). Since `W(x) = w(r) e^{iθ}` and
     `‖W(x)‖ = |w(r)|` (compute directly: `norm_mul`, `Complex.norm_real`,
     `Complex.norm_exp_ofReal_mul_I`), this is `−(1 − ‖W x‖²) W x`.
  4. *At the origin.* `x ↦ ΔW(x) + (1 − ‖W x‖²) W x` is continuous (`ContDiff.continuous_laplacian`
     from (a); `W` continuous) and vanishes on the dense set `{0}ᶜ` (`dense_compl_singleton`), so
     it vanishes everywhere (`Continuous.ext_on` with the zero function).
- **Mathlib:** `contDiffAt_norm`, `contDiff_norm_sq`, `contDiff_iff_contDiffAt`,
  `ContDiffAt.congr_of_eventuallyEq`, `ContDiffOn.contDiffAt`, `Filter.EventuallyEq.deriv_eq`,
  `dense_compl_singleton`, `Continuous.ext_on`; project: `laplacian_eq_polar` (M6), `vortex_polar`
  (G1), `ContDiff.continuous_laplacian` (`Laplacian.lean`)
- **Lean notes** (audit). `contDiffAt_norm ℝ hx`, `contDiff_norm_sq ℝ` take `ℝ` explicitly; write
  `((deriv w s : ℝ) : ℂ)`; `y ↦ y₀ + y₁ i` is `Complex.orthonormalBasisOneI.repr.symm`
  (`LinearIsometryEquiv.contDiff`); `HasDerivAt.ofReal_comp`; `2 ≤ ∞` by
  `WithTop.coe_le_coe.mpr le_top`; finish step 3 with `Complex.real_smul` and
  `linear_combination`.
- **Notes for G2** (audit). G2 will want step 1 as a public lemma
  (`vortex w =ᶠ[𝓝 x] fun y ↦ ((w ‖y‖ / ‖y‖ : ℝ) : ℂ) * (y₀ + y₁ i)` for `x ≠ 0`); add it there.
- **Audit** (fresh subagent, 13 Dec 2026): both statements true; proved in scratch (about 170
  lines, std axioms). Fixes folded in: no dependence on V14 (the norm is computed directly), the
  polar-angle lemma names, Lean notes. Blueprint: add V16, V7 should use V16 instead of V10.
- **Status:** proved (13 Dec 2026), axioms std · **Risk:** low

### V11 — Uniqueness of the profile
- **Lean:** `GLSolvability.IsVortexProfile.eqOn_Ici` · `Proof/Profile/Uniqueness.lean`
- **Statement:** Two profiles agree on `[0,∞)`.
- **Uses:** V6, V8, V9
- **Design change** (autonomous, 13 Dec 2026). The Picone / Brezis–Oswald integral identity is used
  in pointwise form: a function `F` with `F' ≥ r(w₁² − w₂²)²` that tends to `0` at both ends. No
  integrals or integrability are needed.
- **Proof.** Let `w₁`, `w₂` be profiles. By V6 and V5, `0 < wᵢ < 1` on `(0, ∞)`. On `(0, ∞)` let
  `aᵢ = wᵢ'/wᵢ` and `F(r) = r (a₁(r) − a₂(r)) (w₁(r)² − w₂(r)²)`.
  1. *Derivatives.* `wᵢ` is `C²` on `(0, ∞)` (`hasDerivAt`, `hasDerivAt_deriv` in
     `Proof/Profile/Basic.lean`), so `aᵢ` is differentiable with `aᵢ' = wᵢ''/wᵢ − aᵢ²`. By (1.3),
     `wᵢ'' = −wᵢ'/r + wᵢ/r² − (1 − wᵢ²) wᵢ` (`deriv_deriv_eq`), so
     `(r aᵢ)' = aᵢ + r aᵢ' = 1/r − r(1 − wᵢ²) − r aᵢ²`.
  2. *`F'`.* With `wᵢ wᵢ' = aᵢ wᵢ²`:
     `F' = [(r a₁)' − (r a₂)'](w₁² − w₂²) + 2r (a₁ − a₂)(a₁ w₁² − a₂ w₂²)`
     `   = r(w₁² − w₂²)² − r(a₁² − a₂²)(w₁² − w₂²) + 2r(a₁ − a₂)(a₁w₁² − a₂w₂²)`
     `   = r(w₁² − w₂²)² + r(a₁ − a₂)²(w₁² + w₂²)`
     (the last two terms are `r(a₁ − a₂)[(a₁ − a₂)w₁² + (a₁ − a₂)w₂²]`; `ring` after substituting
     the derivatives). So `F' ≥ 0` on `(0, ∞)` and `F` is monotone on `Ioi 0`
     (`monotoneOn_of_deriv_nonneg` with `convex_Ioi`, `interior_Ioi`).
  3. *`F → 0` at `0⁺`.* V8 (`exists_origin_bounds`, last clause): `|aᵢ − (1/r − r/4)| ≤ Cᵢ r³` on
     `(0, ρᵢ)`. So `|a₁ − a₂| ≤ (C₁ + C₂) r³` and, with `|w₁² − w₂²| ≤ 1`, `|F| ≤ (C₁ + C₂) r⁴` on
     `(0, min ρ₁ ρ₂)`; `squeeze_zero_norm'`.
  4. *`F → 0` at `∞`.* V9 (`exists_infinity_bounds`): `|wᵢ' − 1/r³| ≤ Cᵢ/r⁵` for `r ≥ Rᵢ`, so
     `|wᵢ'| ≤ (1 + Cᵢ)/r³` for `r ≥ max Rᵢ 1`; `wᵢ ≥ 1/2` eventually (`tendsto_atTop`), so
     `|aᵢ| ≤ 2(1 + Cᵢ)/r³`, and `|F| ≤ r · 2(2 + C₁ + C₂)/r³ · 1 → 0`.
  5. *`F ≡ 0`.* Fix `r > 0`. For `t ≥ r`, `F(r) ≤ F(t) → 0`, so `F(r) ≤ 0`
     (`ge_of_tendsto` / `le_of_tendsto'` along `atTop`); for `0 < t ≤ r`, `F(t) ≤ F(r)` and
     `F(t) → 0` along `𝓝[>] 0`, so `F(r) ≥ 0`. Hence `F = 0` on `Ioi 0`.
  6. *Conclusion.* `F` is constant on the open set `Ioi 0`, so its derivative there is `0`
     (`Filter.EventuallyEq.deriv_eq` with the constant `0`); by step 2,
     `r(w₁² − w₂²)² + r(a₁ − a₂)²(w₁² + w₂²) = 0`, and both terms are `≥ 0`, so `w₁² = w₂²`, and
     `w₁ = w₂` since both are positive. At `0`, `w₁ 0 = 0 = w₂ 0` (`apply_zero`).
- **Audit fixes** (fresh subagent, 14 Dec 2026). Steps 3–4 work by combining limits
  (`r aᵢ → 1` and `wᵢ → 0` at `0⁺`; `r wᵢ' → 0` and `wᵢ → 1` at `∞`), so V5 and the bound
  `|w₁² − w₂²| ≤ 1` are not needed. Last step: `sq_eq_sq₀` (not `pow_left_injective`). State each
  `HasDerivAt` with the function written out and close with `congr_deriv`, `field_simp; ring`
  (`convert … using 1` fails on `id * (deriv w / w)` forms).
- **Audit** (fresh subagent, 14 Dec 2026): verdict *ready*; no critical or major finding; the
  whole theorem machine-checked in scratch (std axioms apart from the V9 stub).
- **Size:** about 150 lines.
- **Mathlib:** `monotoneOn_of_deriv_nonneg`, `ge_of_tendsto`, `le_of_tendsto`,
  `HasDerivAt.unique`, `HasDerivAt.div`, `HasDerivAt.mul`, `sq_eq_sq₀`
- **Status:** proved (14 Dec 2026), axioms std · **Risk:** low

### V12 — Profile bounds used downstream
- **Lean:** `GLSolvability.IsVortexProfile.mul_deriv_lt`, `IsVortexProfile.logDeriv_pos`,
  `IsVortexProfile.logDeriv_lt_inv`, `IsVortexProfile.exists_bound_min`,
  `IsVortexProfile.exists_one_sub_sq_bound`, `IsVortexProfile.contDiffOn_logDeriv`,
  `IsVortexProfile.deriv_logDeriv_eq`, `IsVortexProfile.exists_logDeriv_bounds`,
  `IsVortexProfile.exists_sharp_infinity` · `Proof/Profile/Estimates.lean` (not `Bounds.lean`:
  V6's `Positivity.lean` imports `Bounds.lean`, and V12 uses V6 and V8)
- **Statement:** (The sign `α > 0` and the expansions at `0`, including `w'/w = 1/r − r/4 + O(r³)`
  and `w'' = −(3α/4) r + O(r³)`, are in V8.) For every profile, on `(0, ∞)`:
  (a) `r w' < w`, so with V7 `0 < r w'/w < 1`;
  (b) `c min(r, 1) ≤ w ≤ C min(r, 1)` with `c > 0`;
  (c) `c min(1, r⁻²) ≤ 1 − w² ≤ C min(1, r⁻²)` with `c > 0`;
  (d) `w'/w` is `C^∞`;
  (e) on `(0, 1]`: `|w'/w − 1/r| ≤ C r` and `|(w'/w)' + 1/r²| ≤ C`; on `[1, ∞)`: `|w'/w| ≤ C r⁻³`
      and `|(w'/w)'| ≤ C r⁻⁴`;
  (f) `0 < w'/w < 1/r` (from (a), V6, V7), and the Riccati equation
      `(w'/w)' = 1/r² − (w'/w)/r − (1 − w²) − (w'/w)²` (from (1.3));
  (g) on `[1, ∞)`: `|1 − w² − r⁻²| ≤ C r⁻⁴`, `|w'/w − r⁻³| ≤ C r⁻⁵` and
      `|(w'/w)' + 3r⁻⁴| ≤ C r⁻⁶` (for T1, T3, H2).
- **Uses:** V6, V7, V8, V9, V16
- **Design** (autonomous, 13 Dec 2026). Statements fixed for the consumers: R1 (`r|b| ≤ C`, from
  (a); `|b| ≤ C r⁻³`, from (e); the potential `−2w² ∈ [−2, 0]`), K1 and E8 (continuity of the
  coefficients, from (d)), G2 and T1 (`w'/w` and its derivative at `∞`, from (e)), norms (`w ≍ r`
  near `0`, `w ≍ 1` at `∞`, from (b)). V10 is no longer needed (only V16's smoothness of `w`).
- **Proof.**
  (a) `φ = r²w' − rw` is differentiable on `(0, ∞)` with `φ' = r²w'' + rw' − w = −r²(1 − w²)w < 0`
      (by (1.3); `0 < w < 1` by V5, V6). By V8 (`exists_origin_bounds`, first two clauses),
      `|φ| ≤ r²|w' − α| + r|w − αr| ≤ 2C r⁴ → 0` as `r → 0⁺`. `φ` is strictly antitone on
      `Ioi 0` (`strictAntiOn_of_deriv_neg`), so for `0 < s < r`, `φ(r) < φ(s)`; letting `s → 0⁺`,
      `φ(r) ≤ 0`, and strictly: `φ(r) < φ(r/2) ≤ 0`. Divide by `r`.
  (b) By (a), `(w/r)' = (rw' − w)/r² < 0`, so `w/r` is antitone on `(0, ∞)`, with limit `α` at
      `0⁺` (V8), so `w ≤ α r`; also `w < 1` (V5). So `w ≤ max α 1 · min r 1`. For `r ≤ 1`,
      `w(r)/r ≥ w(1)`; for `r ≥ 1`, `w(r) ≥ w(1)` (V7, `strictMonoOn`). So `c = w(1) > 0` (V6).
  (c) Upper: `1 − w² ≤ 1`; by V9, `1 − w = 1/(2r²) + O(r⁻⁴)`, so `1 − w² ≤ 2(1 − w) ≤ C₁/r²` for
      `r ≥ R`; on `[1, R]`, `1 − w² ≤ 1 ≤ R²/r²`. Lower: for `r ≤ 1`, `1 − w(r)² ≥ 1 − w(1)² > 0`
      (V7); for `r ≥ R'` (V9), `1 − w² ≥ 1 − w ≥ 1/(4r²)`; on `[1, R']`,
      `1 − w(r)² ≥ 1 − w(R')² ≥ (1 − w(R')²)/r²`.
  (d) `w` is `C^∞` on `Ioi 0` (V16, `IsVortexProfile.contDiffOn_infty`), so `deriv w` is
      (`ContDiffOn.deriv_of_isOpen`), and `w > 0` there: `ContDiffOn.div`.
  (e) Write `a = w'/w`. *On `(0, ρ)`* (V8, `ρ ≤ 1`): `|a − 1/r| ≤ r/4 + C r³ ≤ (1/4 + C) r`. For
      the derivative, `a' = w''/w − a²` (from (d), or `deriv_div`); with V8's clauses
      `|w'' + 3αr/4| ≤ C r³`, `|w − αr| ≤ C r³` and `|a − (1/r − r/4)| ≤ C r³`, one gets
      `a' = −1/r² − 1/4 + O(r²)` (`w''/w = −3/4 + O(r²)`, `a² = 1/r² − 1/2 + O(r²)`), so
      `|a' + 1/r²| ≤ C'` on `(0, ρ')`. *On `[ρ', 1]`*: `a − 1/r` and `a' + 1/r²` are continuous,
      hence bounded by some `M` (`IsCompact.exists_bound_of_continuousOn`), and `M ≤ (M/ρ') r`.
      *On `[1, ∞)`*: by V9, for `r ≥ R`, `|w'| ≤ (1 + C)/r³`, `|w''| ≤ (3 + C)/r⁴`, `w ≥ 1/2`, so
      `|a| ≤ 2(1 + C)/r³` and `|a'| ≤ |w''|/w + a² ≤ C''/r⁴`; on `[1, R]` by compactness, with
      `M ≤ M R⁴/r⁴`. Take `C` the largest constant.
- **Audit** (fresh subagent, 14 Dec 2026): verdict *ready*; all statements machine-checked in
  scratch (std axioms). Major finding: T1 (`−w'/w = −r⁻³ + O(r⁻⁵)` with derivatives), T3
  (residual `4r⁻³ + O(r⁻⁵)`) and H2 need sharper asymptotics than (c) and (e); hence (g), proved
  from V9 and (b). Minor: export (f) (T1, R1); simpler route for (e) below.
- **Audit fixes.** (e) by the Riccati identity: with `e = a − 1/r`,
  `a' + 1/r² = −3e/r − e² − (1 − w²)`, so the derivative bound on `(0, 1]` follows from the first
  bound (V8's last clause, with `min ρ 1` and `|C|`); `0 < a < 1/r` covers `[ρ, 1]` and `[1, R]`
  directly (no compactness); at infinity `|a'| ≤ |w''|/w + a²` with V9 and `w ≥ c` from (b).
  (c) at infinity needs `R'` with `r² ≥ 4|C|`. (g): split into one lemma per clause (the
  auditor's single block needed `maxHeartbeats 1000000`). Ascribe `HasDerivAt` types explicitly
  (`.mul`/`.div` give function-level products); replace large `nlinarith` calls by `calc`.
- **Size:** about 600 lines.
- **Mathlib:** `strictAntiOn_of_deriv_neg`, `ContDiffOn.deriv_of_isOpen`, `ContDiffOn.div`,
  `HasDerivAt.div`, `HasDerivAt.congr_deriv`, `ge_of_tendsto`, `squeeze_zero_norm'`
- **Status:** proved (14 Dec 2026), axioms std · **Risk:** low

### V13 — Theorem V
- **Lean:** `GLSolvability.isVortexProfile_exists_unique` · `Proof/Profile/ExistsUnique.lean`
  (not `TheoremV.lean`, which holds V14 and is imported by fewer files)
- **Statement:** A profile exists, and any two profiles agree on `[0,∞)`.
- **Uses:** V4, V11
- **Proof:** V4's `exists_isVortexProfile` and V11's `IsVortexProfile.eqOn_Ici`.
- **Status:** proved (14 Dec 2026), axioms std · **Risk:** low

### V14 — Corollary V′
- **Lean:** `Proof/Profile/TheoremV.lean`
- **Statement:** `w > 0` on `(0,∞)`, and `|vortex w x| = w(|x|) > 0` for `x ≠ 0`.
- **Uses:** V6, S3
- **Status:** proved (13 Dec 2026), axioms std · **Risk:** low

---

## Chapter G — Vortex geometry, norms and pairings (layer 3, `Proof/Setup/`)

### G1 — Polar form and rotation covariance of `W`
- **Lean:** `Proof/Setup/Vortex.lean`
- **Statement:** `W(re^{iθ}) = w(r)e^{iθ}`, `W(R_t x) = e^{it}W(x)`, `W(Sx) = conj W(x)` for the
  reflection `S(x₁,x₂) = (x₁,−x₂)`, and `W ≠ 0` off the origin.
- **Uses:** S3, V6
- **Status:** proved (13 Dec 2026), axioms std. `R_t = EuclideanSpace.planeRotation t` and
  `S = EuclideanSpace.planeReflection` are linear isometry equivalences
  (`Preliminaries/Analysis/InnerProductSpace/PlaneRotation.lean`); `W ≠ 0` off the origin is
  `IsVortexProfile.vortex_ne_zero` (V14) · **Risk:** low

### G2 — Translation derivatives
- **Lean:** `GLSolvability.IsVortexProfile.fderiv_vortex_single_zero`,
  `IsVortexProfile.fderiv_vortex_single_one`, `IsVortexProfile.psi_fderiv_vortex_single_zero`,
  `IsVortexProfile.psi_fderiv_vortex_single_one` · `Proof/Setup/PartialVortex.lean`
- **Statement:** `fderiv ℝ W x (single 0 1) = iW(−r⁻¹ sin θ − i(w'/w) cos θ)` and
  `fderiv ℝ W x (single 1 1) = iW(r⁻¹ cos θ − i(w'/w) sin θ)`. The coefficients are `O(r⁻¹)` and
  `O(r⁻³)` at infinity.
- **Uses:** G1, M6, V10, V14
- **Design** (autonomous, 14 Dec 2026). Stated at `x = polar r θ`, `r > 0`, in two forms: `fderiv`
  and `ψ = ∂ⱼW/(iW)` (the form G3, F7 and chapter T use). The `O(r⁻¹)`, `O(r⁻³)` remark is not
  restated: the coefficients are `1/r` and `w'/w`, bounded by V12 where needed, so G2 no longer
  uses V12.
- **Proof.**
  1. *Radial and angular derivatives* (as F1's private `fderiv_vortex_radial`,
     `fderiv_vortex_angular` in `Proof/Fourier/Reduction.lean`; copy them, privately):
     `DW(x)(cos θ, sin θ) = w'(r) e^{iθ}` and `DW(x)(−r sin θ, r cos θ) = i w(r) e^{iθ}`, from M6's
     `hasDerivAt_comp_polar_radial`/`_angular`, G1's `vortex_polar` and `HasDerivAt.unique`;
     `W` is differentiable by V10 `contDiff_vortex`, `w` at `r > 0` by `hw.contDiffOn`.
  2. *Decomposition.* `single 0 1 = cos θ • (cos θ, sin θ) + (−sin θ / r) • (−r sin θ, r cos θ)`
     and `single 1 1 = sin θ • (cos θ, sin θ) + (cos θ / r) • (−r sin θ, r cos θ)` (`ext i`,
     `fin_cases i`, `field_simp`, `sin_sq_add_cos_sq`). By linearity (`map_add`, `map_smul`),
     `∂₁W = cos θ w' e^{iθ} − (sin θ / r) i w e^{iθ}`. With `W = w e^{iθ}` (G1) and `w(r) ≠ 0`
     (`hw.pos`), this is `iW(−r⁻¹ sin θ − i(w'/w) cos θ)`: `Complex.ext` or `field_simp; ring`
     after `push_cast`, using `I² = −1`.
  3. *`ψ` form.* `psi w F x = F x / (i W x)` with `i W x ≠ 0` (V14 `vortex_ne_zero`, `x ≠ 0` from
     `‖polar r θ‖ = r > 0`); `mul_div_cancel_left₀`.
- **Audit** (fresh subagent, 14 Dec 2026): verdict *ready*; all four statements machine-checked
  in scratch (std axioms; types identical to the stub's); signs checked against F7's pairings.
  Minor: the proof copies F1's private radial/angular lemmas (a third copy; acceptable);
  `open Set` may be added. `⟪iW a, iW b⟫_ℝ = |W|²⟪a, b⟫_ℝ` belongs to G3, not G2.
- **Size:** about 135 lines.
- **Mathlib:** `HasDerivAt.unique`, `ContinuousLinearMap.map_add`, `map_smul`, `Complex.ext_iff`
- **Status:** proved (14 Dec 2026), axioms std · **Risk:** low

### G3 — Integrability of the real pairing (Note §4)
- **Lean:** `GLSolvability.IsVortexProfile.inner_fderiv_vortex_single_zero_polar`, `_one_polar`,
  `IsVortexProfile.exists_abs_inner_fderiv_vortex_le`,
  `IsVortexProfile.integrable_inner_fderiv_vortex`,
  `IsVortexProfile.exists_abs_integral_inner_fderiv_vortex_le`,
  `IsVortexProfile.satisfiesOrthogonality_iff` · `Proof/Setup/Pairing.lean`
- **Statement:** For measurable `h` with `‖h‖_** < ∞`, `Re(h ∂ⱼW̄) ∈ L¹(ℝ²)` and
  `|⟨h, ∂ⱼW⟩| ≤ C‖h‖_**`.
- **Uses:** G2, G4, S8, V10, V12
- **Design** (autonomous, 14 Dec 2026). The integrand is exactly S8's
  `⟪h x, fderiv ℝ (vortex w) x (EuclideanSpace.single j 1)⟫_ℝ`. A pointwise majorant
  `C H (1 + |x|)⁻³` (public: F7 reuses it), integrability for a.e.-strongly-measurable `h`, the
  bound on the integral (no measurability needed: the integral of a non-integrable function is
  `0`), and the reduction of S8 to the vanishing of the two integrals. M16 is not needed:
  Mathlib's `integrable_one_add_norm` (`(1 + |x|)^{−s}` is integrable for `s > 2`) suffices;
  V10 gives the smoothness of `W`.
- **Proof.**
  1. *Near the origin* (`|x| ≤ 2`): `|⟪a, b⟫| ≤ |a| |b|`; `|h x| ≤ H` (G4
     `norm_le_of_normStarStar`); `‖fderiv ℝ (vortex w) x‖ ≤ C₀` on the closed ball (`vortex w` is
     `C¹`, V10; `IsCompact.exists_bound_of_continuousOn` for `x ↦ fderiv`), and
     `‖single j 1‖ = 1`; `(1 + |x|)⁻³ ≥ 3⁻³`.
  2. *Away from it* (`|x| ≥ 2`): `x = polar r θ` with `r = |x|` (via `Complex.arg` of
     `x 0 + x 1 * I`). G2 `fderiv_vortex_single_zero/one`: `∂ⱼW = iW φ` with
     `φ = (∓ sin θ / r or cos θ / r) − i (w'/w)(cos θ or sin θ)`; `h = iW ψ` with `ψ = psi w h x`
     (`W ≠ 0`, `psi`'s definition). Then
     `⟪iWψ, iWφ⟫_ℝ = |W|² ⟪ψ, φ⟫_ℝ = w² (ψ₁φ₁ + ψ₂φ₂)` (`Complex.inner`, `|W| = w`), and
     `|ψ₁| ≤ H r⁻²`, `|ψ₂| ≤ H` (G4 `abs_re/abs_im_psi_le_of_normStarStar`), `|φ₁| ≤ r⁻¹`,
     `|φ₂| ≤ C r⁻³` (V12 `exists_logDeriv_bounds`), `w ≤ 1`; so `≤ 2CH r⁻³ ≤ 16 C H (1 + r)⁻³`.
  3. *Integrability.* `Integrable.mono'` with majorant `C H (1 + ‖x‖)^(−3)`
     (`integrable_one_add_norm` with `finrank ℝ ℝ² = 2 < 3`), measurability of the integrand from
     `hm` and continuity of `fderiv ℝ (vortex w) · (single j 1)` (`Continuous.inner`,
     `AEStronglyMeasurable.inner`).
  4. *Integral bound.* `norm_integral_le_of_norm_le` with the same majorant; `C = C₁ ∫ (1 + ‖x‖)⁻³`.
  5. *S8.* `SatisfiesOrthogonality` unfolds to `∀ j, Integrable … ∧ ∫ … = 0`; step 3 supplies the
     integrability.
- **Audit** (fresh subagent, 14 Dec 2026): ready; all statements true as written and proved in
  scratch (270 lines, standard axioms). Added the two polar identities
  `⟪h, ∂ⱼW⟫_ℝ = w²(ψ₁φ₁ + ψ₂φ₂)` at `polar r θ` as public lemmas for F7. Polar representation of
  a point: `EuclideanSpace.exists_polar` (committed); `‖single j 1‖ = 1` by `simp`
  (`EuclideanSpace.norm_single` is deprecated). Measurability of locally Hölder data for F7:
  `LocallyHolder.continuous` (committed, `Proof/Setup/Holder.lean`).
- **Size:** about 250 lines.
- **Mathlib:** `integrable_one_add_norm`, `Integrable.mono'`, `norm_integral_le_of_norm_le`,
  `real_inner_le_norm`, `Complex.inner`, `IsCompact.exists_bound_of_continuousOn`
- **Status:** proved (14 Dec 2026), axioms std · **Risk:** low

### G4 — Norm calculus
- **Lean:** `GLSolvability.psi_add`, `psi_sub`, `psi_smul`, `normStar_add_le`, `normStar_smul`,
  `normStarStar_add_le`, `normStarStar_smul`, `normStar_le_of_bounds`, `normStarStar_le_of_bounds`,
  `norm_le_of_normStarStar`, `abs_re_psi_le_of_normStarStar`, `abs_im_psi_le_of_normStarStar`,
  `IsVortexProfile.norm_le_of_normStarStar`, `IsVortexProfile.exists_norm_psi_le_of_normStarStar` ·
  `Proof/Setup/Norms.lean`
- **Statement:** Subadditivity and homogeneity of `normStar` and `normStarStar`, and linearity of
  `psi`. Pointwise consequences of `H = ‖h‖_** < ∞`: `|h| ≤ H` on `B̄₂`; `|h₁|, |h₂| ≤ CH/r` on
  `0 < r ≤ 2`; `|h₁| ≤ H r⁻²` and `|h₂| ≤ H` on `r ≥ 2`; `|h| ≤ H` on `ℝ²`.
- **Uses:** S5, S6, S7, V5, V12, V14
- **Design** (autonomous, 14 Dec 2026).
  - Homogeneity is for **real** scalars (`c • φ`, `c : ℝ`): the norms treat `ψ₁` and `ψ₂`
    separately, so they are not complex-homogeneous.
  - Added *bounds into the norms* (`normStar_le_of_bounds`, `normStarStar_le_of_bounds`), the
    form in which Z7, T9–T11, H8, X1 and F6 prove `‖φ‖_* ≤ C‖h‖_**` and `‖h⁰‖_** ≤ C₀‖h‖_**`.
    They need no sign hypotheses: the conclusion is `ofReal A + ofReal B + ofReal D`.
  - The pointwise consequences take `normStarStar w h ≠ ∞` and use `H = (normStarStar w h).toReal`.
    `|h₁|, |h₂| ≤ CH/r` on `0 < r ≤ 2` is stated as `|h/(iW)| ≤ CH/r` (`C` from `w` only).
- **Proof.**
  1. *`psi`.* `psi w φ x = φ x / (i W x)`: `add_div`, `sub_div`, `mul_div_assoc` (`Pi.add_apply`,
     `Pi.smul_apply`, `smul_eq_mul`).
  2. *Subadditivity.* Each of the three suprema is subadditive: for `iSup₂` of a sum, bound each
     term by `le_iSup₂` and use `iSup₂_le`, `add_le_add`. Termwise: `‖a + b‖ₑ ≤ ‖a‖ₑ + ‖b‖ₑ`
     (`eNorm_add_le`); `ofReal (|(a + b).re| / L) ≤ ofReal (|a.re| / L) + ofReal (|b.re| / L)`
     (`Complex.add_re`, `abs_add_le`, `add_div`, `ENNReal.ofReal_add` for nonnegative terms,
     `ENNReal.ofReal_le_ofReal`; `L = log² r ≥ 0`); likewise `r² |·|`. Then regroup the six terms
     (`add_add_add_comm`, `add_le_add`).
  3. *Homogeneity.* `psi w (c • φ) = (c : ℂ) • psi w φ`; `‖(c : ℂ) z‖ₑ = ofReal |c| * ‖z‖ₑ`
     (`enorm_smul`, `Real.enorm_eq_ofReal_abs`); `((c : ℂ) z).re = c z.re`, `.im = c z.im`
     (`Complex.re_ofReal_mul`); `ofReal (|c| t) = ofReal |c| * ofReal t` (`ENNReal.ofReal_mul`);
     pull the constant out of each supremum (`ENNReal.mul_iSup`) and out of the sum (`mul_add`).
  4. *Bounds into the norms.* Each supremum is `≤` the corresponding `ofReal` bound
     (`iSup₂_le`; `‖z‖ₑ = ofReal ‖z‖` by `ofReal_norm_eq_enorm` and `ENNReal.ofReal_le_ofReal`;
     for the `log` term, `|ψ₁| / log² r ≤ B` from `hB` when `log² r > 0`, i.e. `r ≥ 2 > 1`;
     `div_le_iff₀`); then `add_le_add`.
  5. *Bounds from the norm.* With `S₁, S₂, S₃` the three suprema, `S₁ + S₂ + S₃ = ‖h‖_** ≠ ∞`, so
     each `Sᵢ ≠ ∞` and `Sᵢ.toReal ≤ H` (`ENNReal.toReal_mono`, `le_add_right`). A term of a
     supremum is `≤` it (`le_iSup₂`), and `toReal` (`ENNReal.toReal_mono`,
     `ENNReal.toReal_ofReal`, `toReal_enorm`) gives `‖h x‖ ≤ S₁.toReal`, `r² |h₁| ≤ S₂.toReal`,
     `|h₂| ≤ S₃.toReal`.
  6. *`|h| ≤ H` on `ℝ²` (profile).* `r ≤ 2`: step 5. `r ≥ 2`: `h x = (i W x) ψ` (`W x ≠ 0`, V14
     `vortex_ne_zero`; `div_mul_cancel₀`), `‖i W x‖ = w r < 1` (V14 `norm_vortex_eq`, V5 `lt_one`),
     so `|h| ≤ |ψ| ≤ |ψ₁| + |ψ₂|` (`Complex.norm_le_abs_re_add_abs_im`)
     `≤ S₂.toReal / r² + S₃.toReal ≤ S₂.toReal + S₃.toReal ≤ H` (`r² ≥ 4 ≥ 1`;
     `ENNReal.toReal_add`).
  7. *`|ψ| ≤ CH/r` on `0 < r ≤ 2`.* V12 `exists_bound_min`: `w ≥ c min(r, 1) ≥ c r / 2` for
     `0 < r ≤ 2`. `|ψ| = |h| / w(r) ≤ H · 2/(c r)` (`norm_div`, `norm_mul`, V14 `norm_vortex_eq`,
     step 5). Take `C = 2/c`.
- **Audit** (fresh subagent, 14 Dec 2026): verdict *ready*; all statements true as written
  (real homogeneity is necessary: `c = i` would fail; `0 · ∞ = 0` handles `c = 0`) and
  machine-checked in scratch (std axioms).
- **Audit fixes.** Added `normStar_sub_le`, `normStarStar_sub_le` (F6's remainder),
  `IsVortexProfile.enorm_le_normStarStar` (no finiteness hypothesis; D5) and the relative forms
  `normStar_le_mul_of_bounds`, `normStarStar_le_mul_of_bounds`. Step 6 must use the second and
  third suprema separately (the two public lemmas only give `5H/4`); work in `ℝ≥0∞`. Inside the
  profile lemmas write `_root_.GLSolvability.norm_le_of_normStarStar` (name clash).
  `ofReal_norm` (not the deprecated `ofReal_norm_eq_enorm`); `ENNReal.ofReal_add_le`.
- **Size:** about 300 lines.
- **Mathlib:** `iSup₂_le`, `le_iSup₂`, `ENNReal.mul_iSup`, `ENNReal.ofReal_add`,
  `ENNReal.ofReal_mul`, `ENNReal.toReal_mono`, `ENNReal.toReal_add`, `eNorm_add_le`,
  `Complex.norm_le_abs_re_add_abs_im`
- **Status:** proved (14 Dec 2026), axioms std · **Risk:** low

---

## Chapter F — Polar reduction and Fourier modes (layer 3, `Proof/Fourier/`)

### F1 — Polar reduction, paper (1.14), (5.4)–(5.5)
- **Lean:** `GLSolvability.radialDeriv`, `GLSolvability.angularDeriv`, `GLSolvability.reducedOp`
  (definitions); `radialDeriv_polar`, `angularDeriv_polar`, `reducedOp_re`, `reducedOp_im`,
  `reducedOp_polar`, `linearizedOp_iW_mul`, `IsVortexProfile.contDiffAt_psi`,
  `linearizedOp_eq_iW_mul_reducedOp_psi`, `linearizedOp_eq_iff`
  · `Proof/Fourier/Reduction.lean`
- **Statement:** For `x ≠ 0` and `ψ` of class `C²` at `x`,
  `L[iWψ](x) = iW(x) (Δψ + 2(w'/w)∂_rψ + 2ir⁻²∂_θψ − 2iw²ψ₂)(x)`, with `r = |x|`,
  `∂_rψ(x) = Dψ(x)(x/|x|)`, `∂_θψ(x) = Dψ(x)(−x₂, x₁)`, `ψ₂ = Im ψ`. The bracket is
  `reducedOp β γ ψ` with `β = w'/w`, `γ = w²` (F3 treats general continuous `β`, `γ`). Equivalently,
  for `φ` of class `C²` at `x ≠ 0`, `ψ = φ/(iW)` is `C²` at `x` and
  `Lφ(x) = iW(x) · reducedOp (w'/w) (w²) ψ (x)`. Real form ((5.4)–(5.5)):
  `Re = Δψ₁ + 2β ∂_rψ₁ − 2r⁻² ∂_θψ₂` and `Im = Δψ₂ + 2β ∂_rψ₂ + 2r⁻² ∂_θψ₁ − 2γ ψ₂` (stated
  with `(Δψ).re`, `(∂_rψ).re`, … to avoid composing with `re`). In polar coordinates
  `∂_rψ(polar r θ) = Dψ (cos θ, sin θ)` and `∂_θψ(polar r θ) = Dψ (−r sin θ, r cos θ)`, the
  derivatives of M6 along rays and circles.
- **Uses:** M6, V6, V10, G1
- **Design** (autonomous, 13 Dec 2026). New public definitions `radialDeriv`, `angularDeriv`,
  `reducedOp`, so that F3 can state the mode equations for general `β`, `γ`.
- **Proof.**
  1. *`radialDeriv_polar`, `angularDeriv_polar`.* `‖polar r θ‖ = r` for `r > 0`
     (`EuclideanSpace.norm_polar`), so `‖x‖⁻¹ • x = !₂[cos θ, sin θ]`; and
     `!₂[−x 1, x 0] = !₂[−(r sin θ), r cos θ]` by the definition of `polar`. Then `congr` (`ext`
     on `EuclideanSpace` coordinates, `field_simp`).
  2. *`reducedOp_re`, `reducedOp_im`.* Unfold `reducedOp`, `simp` with `Complex.add_re`,
     `Complex.mul_re`, `Complex.I_re`, `Complex.ofReal_re`, … and `ring`.
  3. *Polar form.* Let `x ≠ 0`; write `x = polar r θ` with `r = ‖x‖ > 0` (take
     `θ = Complex.arg (x 0 + x 1 * I)`; or reuse a lemma as in V10's `Smooth.lean`, where
     `exists_polar_of_ne_zero` is private: make a local copy). By G1 (`vortex_polar`),
     `W(polar s φ) = w(s) e^{iφ}` for `s > 0`.
  4. *Slices.* Let `Ψ(s, φ) = ψ(polar s φ)`, `U = iWψ`. Along the ray (`s` near `r`, `s > 0`):
     `U(polar s θ) = i e^{iθ} w(s) Ψ(s, θ)`; along the circle: `U(polar r φ) = i w(r) e^{iφ} Ψ(r,
     φ)`. `ψ` is `C²` near `x` (`ContDiffAt.eventually`), and `polar` is smooth, so both slices of
     `Ψ` are `C²` near `r`, resp. `θ`; `w` is `C²` near `r` (`IsVortexProfile.contDiffAt`). A
     private lemma: for `a, b : ℝ → ℂ` `C²` at `t`, `deriv (deriv (a * b)) t = a'' b + 2 a' b' + a
     b''` (eventual `deriv_mul`, `Filter.EventuallyEq.deriv_eq`, then `deriv_mul` again). Hence,
     with `Ψ_r = ∂_s Ψ`, `Ψ_θ = ∂_φ Ψ` at `(r, θ)` and `E = e^{iθ}`:
     `U_r = iE (w' Ψ + w Ψ_r)`, `U_rr = iE (w'' Ψ + 2w' Ψ_r + w Ψ_rr)`,
     `U_θθ = i w E (−Ψ + 2i Ψ_θ + Ψ_θθ)`.
  5. *Laplacians.* M6 (`laplacian_eq_polar`) for `U` (`C²` at `x`: `W` is `C^∞` by V10, product of
     `C²` maps) and for `ψ`:
     `ΔU = U_rr + U_r/r + U_θθ/r² = iE [(w'' + w'/r − w/r²) Ψ + w Δψ + 2w' Ψ_r + 2i w Ψ_θ/r²]`,
     using `Δψ(x) = Ψ_rr + Ψ_r/r + Ψ_θθ/r²`. By (1.3), `w'' + w'/r − w/r² = −(1 − w²) w`.
  6. *Lower-order terms.* `‖W(x)‖ = |w(r)| = w(r)` (`norm_vortex`, V6), so
     `(1 − ‖W‖²) U = iE w (1 − w²) Ψ`, cancelling the first term of step 5. And
     `⟪W, U⟫_ℝ = Re(W̄ U) = Re(i w² Ψ) = −w² Ψ₂`, so `−2⟪W, U⟫ W = 2 w² Ψ₂ · wE = iW·(−2i w² Ψ₂)`.
  7. *Identify.* `Ψ_r = radialDeriv ψ x` and `Ψ_θ = angularDeriv ψ x` by M6
     (`hasDerivAt_comp_polar_radial`, `hasDerivAt_comp_polar_angular`) and step 1. With
     `W(x) = wE` and `w(r) > 0` (V6), `2w'Ψ_r = w · 2(w'/w)Ψ_r`, which gives
     `linearizedOp_iW_mul` (`field_simp`; `linear_combination` for the final identity in `ℂ`).
  8. *`contDiffAt_psi`.* `psi w φ = φ / (I * W)`; `W` is `C^∞` (V10) and `W(x) ≠ 0`
     (`vortex_ne_zero`), so `ContDiffAt.div`.
  9. *`linearizedOp_eq_iW_mul_reducedOp_psi`.* Near `x`, `W ≠ 0` (continuity), so
     `φ =ᶠ[𝓝 x] fun y ↦ I * W y * psi w φ y`; hence `Δ` agrees at `x` (`laplacian_congr_nhds`) and
     so do the values, so `linearizedOp w φ x = linearizedOp w (I W ψ) x`; apply
     `linearizedOp_iW_mul` with step 8.
- **Audit fixes** (fresh subagent, 13 Dec 2026).
  - *Simpler route for steps 4–5:* a polar product rule
    `Δ(fg)(x) = Δf·g + f·Δg + 2(Df e_r · Dg e_r + r⁻² Df τ · Dg τ)` at `x = polar r θ`, `r ≠ 0`,
    `τ = (−r sin θ, r cos θ)` (M6 three times and a one-variable `deriv (deriv (a*b))` lemma),
    then V10's `laplacian_vortex` for `ΔW`: the ODE (1.3) is not needed, only
    `DW e_r = w'E` and `DW τ = iwE` (G1, `HasDerivAt.unique`).
  - *Step 8:* `ContDiffAt.div` needs a scalar codomain; use `hφ.mul (hW.fun_inv hne)`.
  - *Step 9:* `InnerProductSpace.laplacian_congr_nhds` returns `Δ f₁ =ᶠ[𝓝 x] Δ f₂`
    (`.self_of_nhds`); `laplacian_smul` for the factor `I`; `deriv_fun_mul` for lambda products.
  - *Added statements:* `reducedOp_polar` (the reduced operator as
    `Ψ_rr + (1/r + 2β)Ψ_r + r⁻²Ψ_θθ + 2i r⁻²Ψ_θ − 2iγΨ₂`, the form F3 integrates) and
    `linearizedOp_eq_iff` (`Lφ = h ↔ reducedOp … ψ = h/(iW)` off `0`).
- **Audit** (fresh subagent, 13 Dec 2026): verdict *ready*; no critical or major finding; all
  statements (with the two additions) machine-checked in scratch (std axioms).
- **Size:** about 250 lines.
- **Mathlib:** `laplacian_congr_nhds`, `ContDiffAt.eventually`, `deriv_mul`, `ContDiffAt.div`,
  `Complex.ext_iff`, `Complex.arg`, `Complex.abs_mul_exp_arg_mul_I`
- **Status:** proved (14 Dec 2026), axioms std · **Risk:** med

### F2 — Mode coefficients and mode classes
- **Lean:** `Proof/Fourier/Modes.lean`
- **Statement:** Definitions of the complex coefficients `q̂_j(r)`, the paper's real type-1 and
  type-2 coefficients (1.20) and (1.22), "single mode `k` of type `l`", "supported in modes ≥ 3",
  and finite angular sums.
- **Uses:** M4
- **Status:** proved (13 Dec 2026), axioms std. Classes are relative to a set of radii `s`;
  "supported in modes ≥ 3" is `HasModesAtLeast q 3 s`; finite angular sums carry radial
  coefficients continuous on `s` · **Risk:** low

### F3 — Mode equations, paper (1.23)–(1.26)
- **Lean:** `GLSolvability.hasDerivAt_modeCoeff_of_reducedOp`,
  `hasDerivAt_modeZeroCoeff_of_reducedOp` · `Proof/Fourier/ModeODE.lean`
- **Statement:** For operators `Δψ + 2β(r)∂_rψ + 2ir⁻²∂_θψ − 2iγ(r)ψ₂`, the mode coefficients of
  a `C²` solution solve the radial systems with drift `2β + 1/r` on their interval (they are
  then `C²` by K1 when `β`, `γ` and the right-hand side are continuous). The instances are
  `L` (`β = w'/w`, `γ = w²`) and the model (5.20)
  (`β = 1/r`, `γ = 0`).
- **Uses:** F1, F2, F4, M6
- **Design** (autonomous, 14 Dec 2026). Stated for F1's `reducedOp β γ` on `{x | |x| ∈ I}`,
  `I ⊆ (0, ∞)` open, in M1's first-order form with F4's `modeCoupling` (so the conclusion is
  K1's `IsModeSolution` when `β = w'/w`, `γ = w²`), with the explicit derivative
  `u' = modeCoeff (radialDeriv ψ) k l`. No continuity of `β`, `γ` is needed (they are constant on
  each circle); `C²` of the coefficients then follows from K1 / F4's
  `contDiffOn_two_of_hasDerivAt` when `β`, `γ`, `g` are continuous. True for every `k ≥ 0`, both
  types; mode `0` uses `modeZeroCoeff` and `modeCoupling 0 1`.
- **Proof.** Fix `r ∈ I` and `a < r < b` with `[a, b] ⊆ I`. Let `q(s, θ) = ψ(polar s θ)`.
  1. *Regularity.* `q` is `C²` on `(a, b) × ℝ` (`ψ` is `C²` near each `polar s θ`,
     `|polar s θ| = s`; `polar` is smooth, `contDiff_euclidean`).
     `∂_s q(s, θ) = radialDeriv ψ (polar s θ)` (F1 `radialDeriv_polar`, M6
     `hasDerivAt_comp_polar_radial`), which is `C¹` on `(a, b) × ℝ`.
  2. *Radial derivatives.* M4 `hasDerivAt_fourierCoeffOn_of_contDiffOn` (or differentiation under
     the integral, `hasDerivAt_integral_of_dominated_loc_of_deriv_le`, for the real integrals of
     `modeCoeff`) applied to `q` and to `∂_s q` gives `u' = modeCoeff (radialDeriv ψ) k l` and
     `u'' = modeCoeff (∂_s² q) k l` at `r`, where `∂_s² q (r, θ) = deriv (deriv (s ↦ q(s, θ))) r`.
  3. *The equation on the circle.* By F1 `reducedOp_polar`, for every `θ`,
     `∂_s² q = g − (1/r + 2β)∂_s q − r⁻² ∂_θ² q − 2i r⁻² ∂_θ q + 2iγ Im q` at `(r, θ)`.
  4. *Angular terms.* `θ ↦ q(r, θ)` is `2π`-periodic and `C²`; integrating by parts on `[−π, π]`
     (`intervalIntegral.integral_mul_deriv_eq_deriv_mul`, boundary terms cancel by periodicity):
     `∫ (∂_θ² f) cos kθ = −k² ∫ f cos kθ`, `∫ (∂_θ f) cos kθ = k ∫ f sin kθ`,
     `∫ (∂_θ f) sin kθ = −k ∫ f cos kθ`, and likewise with `sin`. For type 1 (`u₁ ↔ Re·cos`,
     `u₂ ↔ Im·sin`): `Re(2i∂_θ q) = −2 Im ∂_θ q`, `Im(2i∂_θ q) = 2 Re ∂_θ q`,
     `Im(2iγ Im q) = 2γ Im q`, so the coefficients of
     `−r⁻²∂_θ²q − 2ir⁻²∂_θq + 2iγ Im q` are `r⁻²(k²u₁ + 2k u₂, 2k u₁ + (k² + 2γr²)u₂)`
     `= r⁻² modeCoupling k 1 (γ r²) u` (F4 `modeCoupling_apply`). Type 2 gives `σ = −1`; mode `0`
     (`k = 0`, circle means) gives `(0, 2γ u₂)`.
  5. Linearity of `modeCoeff` in the function (integral linearity, all integrands continuous in
     `θ`) assembles steps 2–4.
- **Audit** (fresh subagent, 14 Dec 2026): verdict *ready*; both statements true and
  machine-checked in scratch (std axioms; signs re-derived: type 1 `σ = +1`, type 2 `σ = −1`,
  mode 0 `modeCoupling 0 1`). For `β = w'/w`, `γ = w²` the conclusion is K1's
  `IsModeSolution w k l.sign I` (D3, D5); for `β = 1/r`, `γ = 0` it gives K3's Euler system (D4).
- **Audit fixes.** Step 2 uses the direct real-integral route (differentiation under the
  integral, `intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le`, which takes
  `s ∈ 𝓝 x₀`), not M4 (M4's complex coefficients need `k ≥ 1`), so M4 leaves the Uses. Mathlib
  has no `Function.Periodic.deriv`: get `∂_θ f(π) = ∂_θ f(−π)` from
  `deriv_comp_add_const f (2*π) (-π)`. Identify `radialDeriv (radialDeriv ψ) (polar r θ)` with
  `deriv (deriv fun s ↦ ψ (polar s θ)) r` (`EventuallyEq.deriv_eq`) before `reducedOp_polar`.
  F1's `contDiff_polar_angular`, `continuous_polar`, `norm_polar_of_pos` are private: reprove.
  `C²` of the coefficients is not part of F3 (it follows from K1 when `β`, `γ`, `g` are
  continuous). For D3: the trace `u(R) = 0` and continuity up to `R` are not given by F3.
- **Size:** about 440 lines.
- **Mathlib:** `hasDerivAt_fourierCoeffOn_of_contDiffOn`, `fourierCoeffOn_deriv` (M4),
  `intervalIntegral.integral_mul_deriv_eq_deriv_mul`,
  `hasDerivAt_integral_of_dominated_loc_of_deriv_le`,
  `contDiff_euclidean`
- **Status:** proved (14 Dec 2026), axioms std · **Risk:** med

### F4 — Lifting radial solutions
- **Lean:** `GLSolvability.modeCoupling`, `angularPower`, `modeLift`, `modeZeroLift` (definitions);
  `modeCoupling_apply`, `modeLift_polar`, `modeZeroLift_polar`, `reducedOp_modeLift`,
  `reducedOp_modeZeroLift`, `linearizedOp_iW_modeLift`, `linearizedOp_iW_modeZeroLift`;
  API: `norm_angularPower_le_one`, `abs_re_modeLift_le`, `abs_im_modeLift_le`, `norm_modeLift_le`,
  `norm_modeZeroLift_le`, `modeLift_eq_of_polar`, `continuousOn_modeLift`, `psi_iW_mul`,
  `hasDerivAt_euclidean_pair` ·
  `Proof/Fourier/Lift.lean`; `contDiffOn_two_of_hasDerivAt` ·
  `GLSolvability/Preliminaries/Analysis/Calculus/ContDiff/Deriv.lean` (Mathlib candidate)
- **Statement:** If `(u₁,u₂) ∈ C²(0,∞)` solves (1.23) with right-hand side the mode-`k` type-`l`
  coefficients of `h/(iW)`, then `φ = iW(u₁ cos kθ + iu₂ sin kθ)` (respectively type 2), or the
  mode-0 analogue, lies in `C²(ℝ² \ {0})` and solves `Lφ = h^l_k` there.
- **Uses:** F1, F2, M6, V10, V14
- **Design** (autonomous, 14 Dec 2026).
  - *General operator.* The lift is proved for F1's `reducedOp β γ` (continuous `β`, `γ` on an
    open `I ⊆ (0, ∞)`), then specialised to `L` (`β = w'/w`, `γ = w²`) by F1's
    `linearizedOp_iW_mul`. The right-hand side is any `f` continuous on `I`; F6 will define
    `h^l_k` as `iW · modeLift k l (coefficients of h/(iW))`.
  - *ODE form.* The hypothesis is M1's solution form,
    `HasDerivAt u (u' r) r ∧ HasDerivAt u' (f r − (1/r + 2β) • u' r + r⁻² • M (u r)) r` on `I`,
    with `M = modeCoupling k σ (γ(r) r²) = [[k², 2σk], [2σk, k² + 2γr²]]` and `σ = l.sign`. This is
    `u'' + (1/r + 2β)u' − r⁻² M u = f`, i.e. (1.23) of the paper for `L` (blueprint convention 4).
    Mode `0` is the same system with `k = 0` (where `σ` plays no role: `σ = 1` is fixed).
  - *Lift without an angle.* `angularPower k x = ((x₀ + i x₁)/|x|)^k` is `e^{ikθ}` at
    `x = r e^{iθ}`;
    `modeLift k .one u x = u₁(|x|) Re(e^{ikθ}) + i u₂(|x|) Im(e^{ikθ})`, and `.two` swaps `Re`/`Im`.
    `modeZeroLift u x = u₁(|x|) + i u₂(|x|)`. These are visibly smooth off `0`.
  - *New Mathlib candidate* `contDiffOn_two_of_hasDerivAt`: on an open `s ⊆ ℝ`,
    `u' = Du`, `u'' = Du'` with `u''` continuous ⟹ `u ∈ C²(s)`.
- **Proof.**
  1. *`contDiffOn_two_of_hasDerivAt`.* `contDiffOn_succ_iff_deriv_of_isOpen` twice: `u'` is
     differentiable on `s` with `deriv u' = u''` continuous, so `u' ∈ C¹(s)`
     (`contDiffOn_one_iff_deriv_of_isOpen`, or the same lemma at `n = 0` with
     `contDiffOn_zero.mpr`); `deriv u = u'` on `s` (`ContDiffOn.congr`), so `u ∈ C²(s)`.
  2. *`modeCoupling_apply`.* `Matrix.toEuclideanCLM_toLp` (as for `eulerCoupling` in
     `Proof/ModeSystem/Euler.lean`), `ext i; fin_cases i; simp [Matrix.mulVec, dotProduct,
     Fin.sum_univ_two]; ring`.
  3. *`modeLift_polar`.* `polar r θ = !₂[r cos θ, r sin θ]` and `‖polar r θ‖ = r`
     (`EuclideanSpace.norm_polar`, `abs_of_pos`). Then `(r cos θ + r sin θ · i)/r = e^{iθ}`
     (`Complex.exp_mul_I`, `r ≠ 0`), `(e^{iθ})^k = e^{ikθ}` (`← Complex.exp_nat_mul`), whose real
     and imaginary parts are `cos kθ`, `sin kθ` (`Complex.exp_ofReal_mul_I_re`, `_im`, after
     rewriting `k θ i` as `((kθ : ℝ) : ℂ) i`). `modeZeroLift_polar` is `‖polar r θ‖ = r`.
  4. *Regularity of `u`.* From `hu`, `u'' r := f r − (1/r + 2β r) • u' r + r⁻² • M_r (u r)` is
     continuous on `I`: `u`, `u'` are continuous on `I` (differentiable), `β`, `γ`, `f` are, `r⁻¹`
     and `(r²)⁻¹` are on `I ⊆ (0, ∞)`, and `modeCoupling_apply` writes `M_r (u r)` with continuous
     entries. By step 1, `u ∈ C²(I)`, so `u` is `ContDiffAt ℝ 2` at each point of `I` (open).
  5. *`ContDiffAt` of the lifts at `x` with `|x| ∈ I` (so `x ≠ 0`).* `y ↦ ‖y‖` is smooth near `x`
     (`contDiffAt_norm`), so `y ↦ u(‖y‖) i` is `C²` near `x` (`ContDiffAt.comp`, components by
     `EuclideanSpace.proj`); `y ↦ (y₀ : ℂ) + (y₁ : ℂ) i` is a continuous linear map composed with
     `ofRealCLM`, `‖y‖` cast is smooth and nonzero, so `angularPower k` is smooth near `x`
     (`ContDiffAt.div`, `.pow`), and so are its real and imaginary parts (`Complex.reCLM`,
     `imCLM`). Products and casts (`Complex.ofRealCLM`) finish.
  6. *`reducedOp` of the lift.* Write `x = polar r θ` with `r = ‖x‖ > 0` (θ = `arg(x₀ + x₁ i)`;
     F1's private `exists_polar_of_ne_zero` shows how). By F1's `reducedOp_polar` (`C²` from
     step 5):
     `reducedOp β γ ψ (polar r θ) = Ψ_rr + (1/r + 2β)Ψ_r + r⁻²Ψ_θθ + 2i r⁻²Ψ_θ − 2iγ Im Ψ`.
     - *Radial.* `s ↦ ψ(polar s θ)` agrees near `r` with `s ↦ modeProfile k l (u s) θ`
       (step 3, `Ioi_mem_nhds`), which is a continuous linear map of `u s`; so its first and
       second derivatives at `r` are `modeProfile k l (u' r) θ` and `modeProfile k l (u'' r) θ`
       (`Filter.EventuallyEq.deriv_eq`, `Filter.EventuallyEq.deriv` for the derivative function).
     - *Angular.* `φ ↦ ψ(polar r φ) = modeProfile k l (u r) φ` for all `φ` (step 3); for type 1,
       `(a cos kφ + i b sin kφ)' = −k a sin kφ + i k b cos kφ` and the second derivative is
       `−k²(a cos kφ + i b sin kφ)` (type 2 likewise).
     - *Algebra.* With `P = modeProfile k l · θ` (real-linear), `u'' = f − (1/r + 2β)u' + r⁻²Mu`
       gives `Ψ_rr + (1/r + 2β)Ψ_r = P(f) + r⁻² P(Mu)`, and for type 1
       `P(Mu) − k²P(u) + 2iΨ_θ = 2i m u₂ sin kθ` with `m = γ r²`, which cancels
       `r² · 2iγ Im Ψ = 2iγ r² u₂ sin kθ`. Type 2: `σ = −1` and `2i m u₂ cos kθ`. Mode 0: `k = 0`
       and `2i m u₂`. Close by `Complex.ext` and `simp [modeProfile, modeCoupling_apply]`,
       `field_simp`, `ring`; the result is `P(f) = modeLift k l f (polar r θ)` (step 3).
  7. *For `L`.* `β = w'/w` and `γ = w²` are continuous on `I ⊆ (0, ∞)` (`hw.contDiffOn_infty`
     gives `w ∈ C^∞(0, ∞)`, hence `deriv w` continuous there; `hw.pos`). `vortex w` is smooth
     (`hw.contDiff_vortex`), so `iW · modeLift k l u` is `C²` at `x` (step 5); F1's
     `linearizedOp_iW_mul` (`x ≠ 0`) and step 6 give `L(iWψ) = iW · reducedOp … ψ = iW · lift f`.
- **Audit** (fresh subagent, 14 Dec 2026): verdict *ready with fixes*; all statements true as
  written (signs re-derived for both types and mode 0, and checked end to end against the frozen
  `linearizedOp`); everything machine-checked in scratch (std axioms). M1's output converts to
  `hu` by one `simpa [sub_eq_add_neg]`.
- **Audit fixes.**
  - *Major (API):* added the bounds `norm_modeLift_le` etc. (E5 needs boundedness near `0`, every
    consumer needs sup bounds), `modeLift_eq_of_polar` (identifies `iW · lift f` with the datum),
    `continuousOn_modeLift` (D2), `psi_iW_mul`, `hasDerivAt_euclidean_pair` (Z1/Z6 give scalar
    solutions). A public `EuclideanSpace.exists_polar_of_ne_zero` (now private in F1 and V10) is
    left for a later M6 addition.
  - Step 1: `contDiffOn_succ_iff_deriv_of_isOpen` at `n = 0` with `contDiffOn_zero` (there is no
    `contDiffOn_one_iff_deriv_of_isOpen`); the `n = ω` conjunct is `by simp`.
  - Step 2: `ext i; fin_cases i <;> simp [modeCoupling, Matrix.mulVec, dotProduct,
    Fin.sum_univ_two]` (`toEuclideanCLM_toLp` only fires on `toLp _ x`).
  - Step 4: `modeCoupling k σ m = modeCoupling k σ 0 + m • modeCoupling 0 0 1` and
    `ContinuousOn.clm_apply` (do not `simp_rw` with it: it loops).
  - Step 5: `.mul (hn.fun_inv hne)` instead of `ContDiffAt.div`; `Complex.ofRealCLM.contDiff.comp`;
    `contDiffAt_norm ℝ hx`; `contDiffAt_const (c := Complex.I)`.
  - Step 6: `cases l`, unfold `ModeType.sign`, rewrite the components of `u''`, then an explicit
    `simp only [Complex.add_re, …]` and `field_simp; ring` (plain `simp` turns real casts of
    `cos` into `Complex.cos` and breaks `ring`).
  - Step 7: `hw.continuousOn_deriv` suffices (no V16).
- **Size:** about 500 lines (`Lift.lean`) and 25 lines (Mathlib candidate).
- **Mathlib:** `contDiffOn_succ_iff_deriv_of_isOpen`, `Matrix.toEuclideanCLM_toLp`,
  `contDiffAt_norm`, `ContDiffAt.div`, `Complex.exp_nat_mul`, `Complex.exp_ofReal_mul_I_re`,
  `Filter.EventuallyEq.deriv_eq`, `HasDerivAt.unique`
- **Status:** proved (14 Dec 2026), axioms std · **Risk:** low

### F5 — Fourier uniqueness on the punctured plane
- **Lean:** `Proof/Fourier/Modes.lean`
- **Statement:** A continuous `q` on an annulus with every mode coefficient zero is zero.
- **Uses:** F2, M4
- **Status:** proved (13 Dec 2026), axioms std, on each circle `sphere 0 r` (`r > 0`), so it
  applies to annuli circle by circle · **Risk:** low

### F6 — Low-mode projections and the high-mode datum (Note §7(d), first part)
- **Lean:** `GLSolvability.rotationAverage`, `reflectionConj`, `modeZeroProjection`,
  `lowModeProjection`, `highModeRemainder` (definitions); `eq_add_highModeRemainder`,
  `highModeRemainder_eq_sub`, `IsVortexProfile.continuous_psi_polar`, `psi_rotationAverage_polar`,
  `psi_reflectionConj`, `psi_reflectionConj_polar`,
  `IsVortexProfile.psi_modeZeroProjection_polar`, `IsVortexProfile.psi_lowModeProjection_polar`,
  `highModeRemainder_apply_zero`, `IsVortexProfile.hasModesAtLeast_highModeRemainder`,
  `locallyHolder_modeZeroProjection`, `locallyHolder_lowModeProjection`,
  `locallyHolder_highModeRemainder`, `IsVortexProfile.normStarStar_modeZeroProjection_le`,
  `IsVortexProfile.normStarStar_lowModeProjection_le`,
  `IsVortexProfile.normStarStar_highModeRemainder_le` · `Proof/Fourier/LowModes.lean`,
  `Proof/Fourier/LowModesBounds.lean`
- **Statement:** For locally Hölder `h` with `‖h‖_** < ∞`, each lifted projection `h⁰` and `h^l_k`
  (`k = 1, 2`; `l = 1, 2`) is an explicit average of `x ↦ h(R_{−t}x)` and
  `x ↦ −conj h(S R_{−t} x)` against trigonometric kernels. For example,
  `h⁰ = ∫ e^{it} h(R_{−t}x) dν(t)`, and type separation uses `σq(θ) = conj q(−θ)`, whose lift is
  `−conj(h∘S)`. Hence each projection is defined on all of `ℝ²`, locally Hölder with the same
  exponent, and bounded by `‖·‖_** ≤ C₀‖h‖_**`. The remainder `H = h − h⁰ − ∑ h^l_k` has modes
  `≥ 3`, satisfies `H(0) = 0`, and obeys `‖H‖_** ≤ C₀‖h‖_**`.
- **Uses:** G1, G4, F2, S1, S7
- **Design** (autonomous, 14 Dec 2026). One averaging operator
  `rotationAverage κ g x = (2π)⁻¹ • ∫_{−π}^{π} κ(t) (e^{it} g(R_{−t} x)) dt` (F8's
  `fejerTruncation N` is the case `κ = F_N`) and the lifted reflection
  `reflectionConj h x = −conj h(Sx)`. Then `h⁰ = A_1 h` and
  `hˡₖ = A_{2 cos k·}((h + sign(l) σ̃h)/2)` (`ModeType.sign`: `+1` type 1, `−1` type 2), and
  `H = h − h⁰ − ∑_{k=1,2} (h¹ₖ + h²ₖ)`. The mode content is stated through F2's `modeZeroCoeff`,
  `modeCoeff`, `modeZeroProfile`, `modeProfile` (the forms Z7, T9–T11 and H8 consume). Constants:
  `C₀ = 1` (mode 0), `2` (modes 1, 2), `10` (remainder). Hypotheses are the weakest each property
  needs: `Continuous h` (from `LocallyHolder.continuous`) for the polar forms and bounds,
  `LocallyHolder h` for the Hölder conclusions, nothing for `H(0) = 0`.
- **Proof.**
  1. *Convolution form* (`psi_rotationAverage_polar`). `R_{−t}(polar r θ) = polar r (θ − t)`
     (`planeRotation_polar`), `W(polar r φ) = w(r)e^{iφ}` (G1), `w r ≠ 0`:
     `e^{it} g(polar r (θ − t)) / (iW(polar r θ)) = ψ_g(polar r (θ − t))`; pull the constant
     `(iW)⁻¹` through the integral (no integrability needed).
  2. *Reflection* (`psi_reflectionConj_polar`). `S(polar r θ) = polar r (−θ)`
     (`planeReflection_apply`), `W(Sx) = conj W(x)` (G1 `vortex_planeReflection`):
     `−conj h(Sx)/(iW(x)) = conj(h(Sx)/(i conj W(x)))`.
  3. *Mode 0.* Step 1 with `κ = 1`; substitute `φ = θ − t` and use `2π`-periodicity
     (`Function.Periodic.intervalIntegral_add_eq`), then split the integral into real and
     imaginary parts (`intervalIntegral.integral_re`/`integral_im`; continuity gives
     integrability).
  4. *Modes `k ≥ 1`.* Step 1 with `κ = 2 cos k·` applied to `g = (h ± σ̃h)/2`, `ψ_g = (ψ ± σψ)/2`
     (`psi_add`, `psi_smul`, step 2). Expand `2 cos k(θ − φ) = 2(cos kθ cos kφ + sin kθ sin kφ)`;
     in the `σψ` term substitute `φ ↦ −φ`. Real and imaginary parts give exactly
     `modeProfile k l (modeCoeff ψ k l r) θ`: for type 1, `v₁ = π⁻¹∫ψ₁ cos kφ`,
     `v₂ = π⁻¹∫ψ₂ sin kφ` (the `sin·cos` cross terms cancel between `ψ` and `σψ`).
  5. *Origin.* `R_{−t} 0 = 0`, `S 0 = 0`; `∫_{−π}^{π} e^{it} dt = 0`,
     `∫ 2 cos(kt) e^{it} dt = 2π` if `k = 1` and `0` if `k = 2`
     (`integral_exp_mul_complex` or `integral_cos`/`integral_sin` by parts); so
     `h⁰(0) = 0`, `hˡ₂(0) = 0`, and `h¹₁(0) + h²₁(0) = (h(0) − conj h(0))/2 + (h(0) + conj h(0))/2
     = h(0)`; hence `H(0) = 0`.
  6. *Modes of `H`.* `angularMode` is linear for continuous data (`AddCircle.fourierCoeffOn` of
     sums); the modes `|j| ≤ 2` of `ψ⁰ + ∑ ψˡₖ` equal those of `ψ` (steps 3, 4 and F2's
     `angularMode_modeProfile`
     / the mode-0 analogue: type 1 + type 2 of mode `k` is the full mode `±k` part).
  7. *Hölder.* For compact `K ⊆ closedBall 0 ρ`, use `h`'s Hölder constant on `closedBall 0 ρ`
     (which `R_{−t}` and `S` map into itself isometrically); `|κ| ≤ 2`, `‖e^{it}‖ = 1`:
     `‖A_κ g x − A_κ g y‖ ≤ 2 C ‖x − y‖^β`. For `H`, sums of `β`-Hölder functions on `K`
     (`HolderOnWith.add`-style, same `β`).
  8. *Norms.* Term by term in `normStarStar`'s three suprema (`EuclideanSpace.exists_polar` for
     `|x| ≥ 2`): (i) `|A_κ g x| ≤ (2π)⁻¹∫|κ| sup_{‖y‖ = ‖x‖}|g y|`, `|g| ≤ sup|h|` on the circle;
     (ii), (iii) by steps 3, 4: `Re ψˡₖ = v₁ cos kθ` (type 1) with `|v₁| ≤ 2 sup_φ |ψ₁(polar r φ)|`
     and likewise for `Im`; mode 0 with constant 1. `H` from G4 `normStarStar_sub_le` and
     `normStarStar_add_le`: `1 + 1 + 4 · 2 = 10`.
- **Audit** (fresh subagent, 15 Dec 2026): ready; all 13 statements true as written and proved in
  scratch (879 lines, standard axioms). Sign chain checked: type 1 gives `(Re(a_k + a_{−k}),
  Re(a_k − a_{−k}))`, type 2 `(Im(a_{−k} − a_k), Im(a_k + a_{−k}))`, matching F2's
  `modeCoeff_eq_angularMode`. Changes made from it: split into `LowModes.lean` (definitions,
  decomposition, polar forms, `H(0) = 0`, modes `≥ 3`) and `LowModesBounds.lean` (Hölder and
  `‖·‖_**`
  bounds); public helpers `psi_reflectionConj`, `highModeRemainder_eq_sub` (for X1) and
  `IsVortexProfile.continuous_psi_polar`; unused hypotheses dropped (`hw`, `hr` from the two
  convolution identities, now `psi_rotationAverage_polar w κ g r θ` and
  `psi_reflectionConj_polar w h r θ`; `hk` from `normStarStar_lowModeProjection_le`).
- **Size:** about 600 lines (the auditor may propose a split: definitions and polar forms, then
  Hölder and norm bounds).
- **Mathlib:** `intervalIntegral.integral_comp_sub_left`,
  `Function.Periodic.intervalIntegral_add_eq`,
  `intervalIntegral.integral_re`, `integral_exp_mul_complex`, `HolderOnWith`, `iSup₂_le`
- **Status:** proved (15 Dec 2026), axioms std · **Risk:** med

### F7 — Translation pairings by mode
- **Lean:** `GLSolvability.IsVortexProfile.integral_inner_fderiv_vortex_one_eq`,
  `integral_inner_fderiv_vortex_zero_eq`, `integral_inner_lowModeProjection_one`,
  `integral_inner_lowModeProjection_two`, `integral_inner_lowModeProjection_cross`,
  `integral_inner_modeZeroProjection`, `integral_inner_lowModeProjection_two_modes`,
  `integral_inner_highModeRemainder` · `Proof/Fourier/Pairing.lean`
- **Statement:** With `ζ = (1/r, −w'/w)` (the field `z₁₁` of T1, written out here because T1 is
  in a later layer) and `p = w²r`: `⟨h, ∂₂W⟩ = ⟨h¹₁, ∂₂W⟩ = π ∫₀^∞ p (h¹₁₁, h¹₁₂)·ζ dr`, and
  `⟨h, ∂₁W⟩ = ⟨h²₁, ∂₁W⟩ = −π ∫₀^∞ p (h²₁₁, −h²₁₂)·ζ dr`. All other mode pairings vanish.
- **Uses:** G3, F2, F6, M16
- **Design** (autonomous, 15 Dec 2026). `∂ⱼW` is `fderiv ℝ (vortex w) x (single j 1)` with
  `j = 0` for `∂₁` and `j = 1` for `∂₂`, as in `SatisfiesOrthogonality`; `(h¹₁₁, h¹₁₂)` is
  `modeCoeff (psi w h) 1 .one r` and `(h²₁₁, h²₁₂)` is `modeCoeff (psi w h) 1 .two r` (F2). The two
  identities take continuous `h` with `‖h‖_** < ∞`; the piece statements take `LocallyHolder h`
  (the data of X1, T9, T10), so that the pieces are continuous with finite norm (F6).
- **Proof.**
  1. *Identities.* G3 `integrable_inner_fderiv_vortex` and M16
     `EuclideanSpace.integral_eq_integral_polar_iterated` write `⟨h, ∂ⱼW⟩` as
     `∫_{r>0} ∫_{−π<θ<π} r ⟪h, ∂ⱼW⟫(r cos θ, r sin θ)`. G3's polar forms
     (`inner_fderiv_vortex_single_one_polar`: `w² (ψ₁ cos θ / r − ψ₂ (w'/w) sin θ)`;
     `…_single_zero_polar`: `w² (−ψ₁ sin θ / r − ψ₂ (w'/w) cos θ)`) and linearity of the
     `θ`-integral (each term is continuous in `θ` for `r > 0`, so integrable on `[−π, π]`; `Ioo`
     and `-π..π` agree, `intervalIntegral.integral_of_le`, `integral_Ioc_eq_integral_Ioo`) give
     `π (u₁/r − u₂ w'/w)` and `−π (u₁/r + u₂ w'/w)` by the definition of `modeCoeff`
     (`π⁻¹ ∫ ψ₁ cos θ`, `π⁻¹ ∫ ψ₂ sin θ` for type 1; `π⁻¹ ∫ ψ₁ sin θ`, `π⁻¹ ∫ ψ₂ cos θ` for
     type 2). Then `integral_const_mul` for the factor `π`.
  2. *Pieces.* Each piece `g` is continuous (`LocallyHolder.continuous` with F6's
     `locallyHolder_*`) with `‖g‖_** < ∞` (F6's `normStarStar_*_le`). Apply step 1 to `g`; its
     mode-`1` coefficients on each circle are: F6 `psi_lowModeProjection_polar` with F2
     `modeCoeff_modeProfile` for `h¹₁`, `h²₁` (the matching type gives `h`'s coefficients, the
     other type `0`) and `h^l_2` (`0`); F6 `psi_modeZeroProjection_polar` for `h⁰` (constant in
     `θ`, so its integrals against `cos θ`, `sin θ` vanish); F6
     `hasModesAtLeast_highModeRemainder` with F2 `modeCoeff_eq_angularMode` for `H`
     (`q̂_{±1} = 0`; continuity of `ψ_H` on circles from F6 `continuous_psi_polar`). Rewrite
     under the `r`-integral with `setIntegral_congr_fun` on `Ioi 0`.
- **Audit** (fresh subagent, 15 Dec 2026): ready; all eight statements true as written (signs and
  `π` checked by hand and in Lean, and against the conditions in the proofs of Proposition 3.1 and
  Corollary 3.2) and proved in scratch (253 lines, standard axioms). G2 dropped from Uses (unused).
  Hand-offs checked: T9 gets `∫ w² r ⟪modeCoeff (psi w h) 1 .one r, translationSol w r⟫ = 0` in
  four lines (`congr 1; simp [PiLp.inner_apply, Fin.sum_univ_two, translationSol]; ring`, then
  `pi_ne_zero`), T10 the same with `signFlip`; X1 gets the orthogonality of each piece from
  `satisfiesOrthogonality_iff`. Note for the port: `continuousOn_psi_sphere` is private in
  `LowModes.lean`, so H's case reproves it (six lines).
- **Size:** about 250 lines.
- **Status:** proved (15 Dec 2026), axioms std · **Risk:** low

### F8 — Fejér truncation (Note §7(d), second part)
- **Lean:** `GLSolvability.fejerTruncation` · `Proof/Fourier/Fejer.lean`; results
  `fejerTruncation_apply_zero`, `IsVortexProfile.eq_zero_of_hasModesAtLeast`,
  `IsVortexProfile.psi_fejerTruncation_polar`, `IsVortexProfile.angularMode_psi_fejerTruncation`,
  `IsVortexProfile.hasModesAtLeast_psi_fejerTruncation`,
  `IsVortexProfile.isFiniteAngularSum_psi_fejerTruncation`, `locallyHolder_fejerTruncation`,
  `IsVortexProfile.normStarStar_fejerTruncation_le`, `tendstoUniformlyOn_fejerTruncation`,
  `tendstoLocallyUniformly_fejerTruncation`
- **Statement:** Let `H` be any locally Hölder field with `‖H‖_** < ∞` and `H/(iW)` supported in
  modes `≥ 3` (for example the `H` of F6; continuity forces `H(0) = 0`). Then
  `H_N(x) = ∫ F_N(t) e^{it} H(R_{−t}x) dν(t)` satisfies:
  `H_N/(iW) = F_N * (H/(iW))` with modes `3 ≤ |j| ≤ N`, a finite angular sum with continuous radial
  coefficients; `H_N` is locally Hölder with `H_N(0) = 0`; `‖H_N‖_** ≤ ‖H‖_**`; and `H_N → H`
  uniformly on every closed disc.
- **Uses:** M5, F2, G1, G4
- **Design** (autonomous, 14 Dec 2026). `fejerTruncation N H x =
  (2π)⁻¹ • ∫_{−π}^{π} F_N(t) (e^{it} H(R_{−t} x)) dt` (no `w`; `R_t = planeRotation t`,
  `F_N = fejerKernel N` of M5). The statement is split into one lemma per property, each with the
  weakest hypothesis it needs (`Continuous H` for most; `LocallyHolder` only for the Hölder
  conclusion); `H(0) = 0` is a separate lemma from continuity at `0` and the absence of the mode
  `−1`. Uniform convergence is stated on closed discs and locally uniformly (E6's input). M5's
  kernel facts were made public for this node (`fejerKernel_le_of_abs_ge`, `fejerMean_sub`,
  `continuous_fejerKernel`, `periodic_fejerKernel`, `fejerMean_eq_sum`, commit 8edb6ee).
- **Proof.**
  1. *Polar form.* `R_{−t}(polar r θ) = polar r (θ − t)` (`planeRotation_polar`) and
     `W(polar r φ) = w(r) e^{iφ}` (G1 `vortex_polar`), `w r ≠ 0` (V6). Then
     `e^{it} H(polar r (θ − t)) / (iW(polar r θ)) = ψ(polar r (θ − t))` with `ψ = psi w H`; pull the
     constant `(iW)⁻¹` into the integral (`intervalIntegral.integral_div` or `integral_mul_const`):
     `psi w H_N (polar r θ) = fejerMean N (φ ↦ ψ(polar r φ)) θ`. No continuity needed.
  2. *Modes.* `g(φ) = ψ(polar r φ)` is continuous (H continuous, `W ≠ 0` off `0`) and `2π`-periodic;
     `angularMode q j r = AddCircle.fourierCoeffOn … (φ ↦ q (polar r φ)) j` and step 1 (as
     functions of `θ`, `funext`) give the modes from M5 `fourierCoeffOn_fejerMean`. Absence of low
     modes follows.
  3. *Finite angular sum.* `c j r = (1 − |j|/(N+1)) · angularMode ψ j r`, continuous on `(0, ∞)` by
     F2 `continuousOn_angularMode` on `(0, ρ)` for every `ρ` (ψ is continuous off the origin), and
     step 1 with M5 `fejerMean_eq_sum`.
  4. *Origin.* `R_{−t} 0 = 0`, so the integrand is `F_N(t) e^{it} H(0) = 0`. For
     `eq_zero_of_hasModesAtLeast` (`H` continuous): the mode `−1` of `ψ` on the circle of radius `r`
     is
     `(2π)⁻¹ ∫ ψ(polar r θ) e^{iθ} dθ = (i w(r))⁻¹ (2π)⁻¹ ∫ H(polar r θ) dθ` (since
     `ψ(polar r θ) e^{iθ} = H(polar r θ)/(i w r)`), so the circle mean of `H` vanishes for each
     `r > 0`; it tends to `H(0)` as `r → 0⁺` (continuity at `0`, `‖polar r θ‖ = r`, a uniform bound
     on the circle), so `H(0) = 0`.
  5. *Hölder.* Given compact `K ⊆ closedBall 0 ρ`, take `H`'s Hölder constant `C` on
     `closedBall 0 ρ` (exponent `β` from `H`); each `R_{−t}` is a linear isometry mapping the ball
     into itself, so `‖H_N x − H_N y‖ ≤ (2π)⁻¹ ∫ F_N(t) C ‖x − y‖^β dt = C ‖x − y‖^β`
     (`F_N ≥ 0`, `∫ F_N = 2π`, `‖e^{it}‖ = 1`; `intervalIntegral.norm_integral_le_of_norm_le`).
  6. *Norm.* Term by term in `normStarStar`'s three suprema. (i) `|x| ≤ 2`:
     `‖H_N x‖ ≤ (2π)⁻¹ ∫ F_N ‖H(R_{−t} x)‖ ≤ sup_{|y| ≤ 2} ‖H y‖` (`‖R_{−t} x‖ = ‖x‖`). (ii) and
     (iii) `|x| ≥ 2`, `x = polar ‖x‖ θ` (`EuclideanSpace.exists_polar`): by step 1,
     `Re ψ_N(x) = (2π)⁻¹ ∫ F_N(t) Re ψ(polar r (θ − t)) dt` (`F_N` real; continuity of the
     integrand gives integrability), so `r² |Re ψ_N(x)| ≤ sup_φ r² |Re ψ(polar r φ)|`, and likewise
     for `Im`. In `ℝ≥0∞`: bound each term of `H_N` by the corresponding `⨆` of `H` (`iSup₂_le` and
     `le_iSup₂_of_le`), handling the case where a supremum is `⊤` by the per-point bound
     `ENNReal.ofReal a ≤ ⨆ …` directly (no `toReal`).
  7. *Uniform convergence on `closedBall 0 R`.* `H_N x − H x = (2π)⁻¹ ∫ F_N(t) (G(t, x) − G(0, x))`
     with `G(t, x) = e^{it} H(R_{−t} x)` (`integral_fejerKernel`). `G` is continuous on
     `[−π, π] × closedBall 0 R` (compact), hence uniformly continuous and bounded by `M`; given `ε`,
     take `δ ≤ π` with `‖G(t, x) − G(0, x)‖ ≤ ε/2` for `|t| < δ`, and on `δ ≤ |t| ≤ π` use
     `fejerKernel_le_of_abs_ge` (`F_N ≤ ((N + 1) sin²(δ/2))⁻¹`): the tail is
     `≤ 2M/((N + 1) sin²(δ/2)) → 0`, uniformly in `x`. This is the proof of M5's
     `tendstoUniformly_fejerMean` with `θ` replaced by `x ∈ closedBall 0 R`.
  8. *Locally uniformly.* `tendstoLocallyUniformly_iff_forall_isCompact` (ℝ² is locally compact)
     and `K ⊆ closedBall 0 R` (`IsCompact.isBounded`), `TendstoUniformlyOn.mono`.
- **Audit** (fresh subagent, 14 Dec 2026): nine of ten statements true as written;
  `eq_zero_of_hasModesAtLeast` was false with `ContinuousAt H 0` (a field equal to
  `1 + ‖x‖ 1_A(x)` with `A` a non-measurable sector has all modes `0`, since the interval integral
  of a non-measurable function is `0`, yet `H(0) = 1`), so its hypothesis is now `Continuous H`;
  `2 ≤ m` is sharp. All ten proved in scratch (489 lines, standard axioms). Adequate for D2 (which
  should take `HasModesAtLeast … 3` and `IsFiniteAngularSum … N` as hypotheses) and D10 (via
  `tendstoLocallyUniformlyOn_univ` and `TendstoLocallyUniformlyOn.comp_strictMono`).
- **Size:** about 550 lines.
- **Mathlib:** `AddCircle.fourierCoeffOn`, `intervalIntegral.norm_integral_le_of_norm_le`,
  `IsCompact.uniformContinuousOn_of_continuous`, `tendstoLocallyUniformly_iff_forall_isCompact`,
  `HolderOnWith`, `iSup₂_le`
- **Status:** proved (14 Dec 2026), axioms std · **Risk:** low

---

## Chapter K — The radial systems (layer 4, `Proof/ModeSystem/`)

### K1 — Global theory of `Q_{k,σ} u = f`
- **Lean:** `GLSolvability.IsModeSolution` (definition); `IsModeSolution.zero`, `.mono`, `.add`,
  `.sub`, `.smul`, `.contDiffOn`, `.hasDerivAt_weight_smul`,
  `IsVortexProfile.exists_isModeSolution`, `IsVortexProfile.isModeSolution_unique`,
  `IsVortexProfile.exists_modeBasis`, `IsVortexProfile.exists_eqOn_sum_of_isModeSolution`,
  `IsVortexProfile.exists_isModeSolution_extend` ·
  `Proof/ModeSystem/Basic.lean`
- **Statement:** For continuous `f` on `(0,∞)`, solutions exist globally and are unique given
  `(u,u')(r₀)`. The homogeneous space is 4-dimensional. Likewise for the scalar mode-0 equations.
- **Uses:** M1, F4, V12
- **Design** (autonomous, 14 Dec 2026).
  - `IsModeSolution w k σ I f u u'` is M1's first-order form of
    `u'' + (1/r + 2w'/w)u' − r⁻² M_{k,σ} u = f` with `M_{k,σ} = modeCoupling k σ (w²r²)` (F4), and
    unfolds to the hypothesis of F4's `linearizedOp_iW_modeLift` (with `σ = l.sign`). Hence K1
    uses F4.
  - Mode `0` is `k = 0` (any `σ`): the system splits into (1.25)–(1.26), so no separate scalar
    statements are needed.
  - Stated on any open interval `I ⊆ (0, ∞)` (`IsOpen`, `OrdConnected`), not only `(0, ∞)`: D2 and
    E8 work on `(0, R)` and annuli.
  - "4-dimensional" is stated as: four homogeneous solutions, every homogeneous solution a
    combination of them (derivatives included), with unique coefficients.
- **Proof.**
  1. *Reduction to M1.* With `B t = (t⁻¹ + 2 w'(t)/w(t)) • id` and
     `C t = −(t²)⁻¹ • modeCoupling k σ (w(t)² t²)`, `IsModeSolution` is M1's
     `HasDerivAt u' (f t − B t (u' t) − C t (u t)) t` (`sub_eq_add_neg`, `neg_smul`). `B`, `C` are
     continuous on `I ⊆ (0, ∞)`: `w'/w` by V12 `contDiffOn_logDeriv`, `w` by `hw.contDiffOn`,
     `modeCoupling k σ m = modeCoupling k σ 0 + m • modeCoupling 0 0 1` (prove by `ext`; do not
     `simp_rw` with it).
  2. *Existence* is `exists_secondOrder_linearODE`; *uniqueness* of `u` is
     `eqOn_of_secondOrder_linearODE`; for `u'`, at `r ∈ I` (open) `u =ᶠ[𝓝 r] v`, so
     `u' r = deriv u r = deriv v r = v' r` (`HasDerivAt.deriv`, `Filter.EventuallyEq.deriv_eq`).
  3. *Regularity:* F4's `contDiffOn_two_of_hasDerivAt`; `u''` is continuous on `I` since `f`, `B`,
     `C`, `u`, `u'` are (`HasDerivAt.continuousAt`).
  4. *Basis.* Let `b` be a basis of `ℝ² × ℝ²` indexed by `Fin 4` (e.g. `(EuclideanSpace.basisFun
     (Fin 2) ℝ).toBasis.prod …` reindexed by `finSumFinEquiv`, or `Pi.basisFun` through a linear
     equivalence), `r₀ ∈ I`, `z i` the solution with data `b i` (step 2, `f = 0`). Every
     homogeneous solution is `∑ (b.repr (u r₀, u' r₀) i) • z i` by
     `eqOn_sum_of_secondOrder_linearODE` (derivative: step 2's argument). If `∑ cᵢ zᵢ = 0` on `I`,
     its derivative `∑ cᵢ z'ᵢ` vanishes on `I` (step 2), so `∑ cᵢ b i = 0` at `r₀` and `c = 0`
     (`b.linearIndependent`, `Fintype.linearIndependent_iff`).
  5. *Linearity, `mono`:* `HasDerivAt.add`, `.sub`, `.const_smul`, `map_add`, `map_sub`,
     `map_smul` of `modeCoupling`, then `module` or `simp [smul_add, smul_sub]; abel`.
- **Audit** (fresh subagent, 14 Dec 2026): verdict *ready with fixes*; all statements true as
  written and machine-checked in scratch (std axioms); `IsModeSolution w k l.sign` feeds F4's
  `linearizedOp_iW_modeLift` with no conversion (use `σ = 1` for mode 0).
- **Audit fixes.** Added (all proved in scratch): `exists_eqOn_sum_of_isModeSolution` (any four
  independent solutions span; T4, T5, H4, D1), `hasDerivAt_weight_smul` (divergence form
  `(p u')' = p f + (w²/r) M u`, `p = w²r`; K4, K6), `IsModeSolution.zero`,
  `exists_isModeSolution_extend` (T2, T3, H1, H2). `contDiffOn` renamed into the
  `IsModeSolution` namespace (dot notation). Lean notes: F4's `modeCoupling_eq_add_smul` is
  private (reprove it); use `HasDerivAt.congr_deriv`, not `convert … using 1`, in `ℝ²`;
  `_root_.smul_apply`; basis by `Module.finBasisOfFinrankEq ℝ _ (by simp [Module.finrank_prod])`.
- **Size:** about 300 lines.
- **Mathlib:** `exists_secondOrder_linearODE`, `eqOn_of_secondOrder_linearODE`,
  `eqOn_sum_of_secondOrder_linearODE` (M1), `contDiffOn_two_of_hasDerivAt` (F4),
  `Filter.EventuallyEq.deriv_eq`, `Module.Basis.prod`, `Fintype.linearIndependent_iff`
- **Status:** proved (14 Dec 2026), axioms std · **Risk:** low

### K2 — Sign conjugacy (paper Corollaries 3.2 and 4.2)
- **Lean:** `GLSolvability.signFlip` (definition); `signFlip_apply`, `signFlip_signFlip`,
  `abs_signFlip_apply`, `norm_signFlip`, `signFlip_modeCoupling`, `isModeSolution_neg_iff`,
  `isModeSolution_two_iff` · `Proof/ModeSystem/Conjugacy.lean`
- **Statement:** With `J = diag(1,−1)`: `Q_{k,−1}u = f ⇔ Q_{k,1}(Ju) = Jf`. Componentwise absolute
  bounds are preserved.
- **Uses:** K1, F4
- **Design** (autonomous, 14 Dec 2026). Stated for every sign: `Q_{k,−σ}u = f ⇔ Q_{k,σ}(Ju) = Jf`
  (`isModeSolution_neg_iff`), and type 2 ↔ type 1 via `ModeType.sign` (`isModeSolution_two_iff`).
  "Componentwise absolute bounds are preserved" is `|(Jv)ᵢ| = |vᵢ|` (`abs_signFlip_apply`).
- **Proof.**
  1. `signFlip_apply`: `Matrix.toEuclideanCLM` applied to `v`; `ext i; fin_cases i; simp
     [signFlip, Matrix.mulVec, dotProduct, Fin.sum_univ_two]` (as F4's `modeCoupling_apply`).
     Involution and absolute values follow (`abs_neg`).
  2. `signFlip_modeCoupling`: both sides by `signFlip_apply` and F4's `modeCoupling_apply`;
     `ext i; fin_cases i; simp; ring`. (`M_{−σ}v = (k²v₁ − 2σkv₂, −2σkv₁ + (k² + 2m)v₂)`, and
     `J` of it equals `M_σ(v₁, −v₂)`.)
  3. `isModeSolution_neg_iff`: `J` is a continuous linear map, so `HasDerivAt u u' r ↔
     HasDerivAt (J ∘ u) (J u') r` (`ContinuousLinearMap.hasDerivAt.comp`, and `J ∘ J = id` for
     the converse); the right-hand side transforms by `map_sub`, `map_add`, `map_smul` and
     step 2. `isModeSolution_two_iff` is the case `σ = 1` (`ModeType.sign`, `neg_neg`).
- **Audit** (fresh subagent, 14 Dec 2026): verdict *ready*; all statements true and
  machine-checked in scratch (std axioms). No lift lemma is needed (F4's lift and bounds take
  any `ModeType`); type-2 consumers solve type 1 with data `Jf` and lift `Ju` with `l = .two`.
- **Audit fixes.** Added `norm_signFlip` (`|Jv| = |v|`; T10, H7, H8, D2 transfer norm
  bounds). Lean: `signFlip.hasFDerivAt.comp_hasDerivAt r h` then `congr_deriv` and
  `simp only [map_add, map_sub, map_smul, signFlip_modeCoupling]`; the converse by `neg_neg σ`
  and `signFlip_signFlip`; `isModeSolution_two_iff` by
  `simpa only [ModeType.sign] using isModeSolution_neg_iff (σ := 1)`.
- **Size:** about 90 lines.
- **Mathlib:** `Matrix.toEuclideanCLM`, `ContinuousLinearMap.hasDerivAt`, `HasDerivAt.comp`
- **Status:** proved (14 Dec 2026), axioms std · **Risk:** low

### K3 — Euler model systems, paper (3.13) and (4.12)
- **Lean:** `Proof/ModeSystem/Euler.lean`
- **Statement:** For `k ≥ 2`, `u'' + 3u'/r − r⁻²[[k², 2k],[2k, k²]]u = 0` has the basis
  `r^{−k}(1,−1)`, `r^{k−2}(1,−1)`, `r^k(1,1)`, `r^{−k−2}(1,1)`. For `k = 1` the basis is
  `r⁻¹(1,−1)`, `r⁻¹ log r (1,−1)`, `r(1,1)`, `r⁻³(1,1)`.
- **Uses:** M1
- **Status:** proved (13 Dec 2026), axioms std: `eulerCoupling`, `IsEulerSolution`,
  `eulerBasis`, `eulerBasisDeriv`; `isEulerSolution_eulerBasis`,
  `linearIndependent_eulerBasis`, `exists_eqOn_sum_eulerBasis` (every solution on an open
  interval in `(0, ∞)` is a combination of the basis, derivatives included) · **Risk:** low

### K4 — Lagrange pairing and variation of parameters
- **Lean:** `GLSolvability.lagrangePairing`, `IsSymplecticBasis`, `variationOfParameters`
  (definitions); `inner_modeCoupling_comm`, `IsModeSolution.hasDerivAt_lagrangePairing`,
  `IsVortexProfile.lagrangePairing_eq`, `IsVortexProfile.eqOn_zero_of_lagrangePairing`,
  `IsSymplecticBasis.eq_zero_of_eqOn`, `lagrangePairing_comm`, `_self`, `_smul_left`,
  `_smul_right`, `_sum_left`, `_sum_right`, `IsVortexProfile.lagrangePairing_eq_of_tendsto`,
  `IsVortexProfile.eqOn_zero_of_lagrangePairing_basis`, `IsVortexProfile.lagrangePairing_ne_zero`,
  `isSymplecticBasis_smul`,
  `IsVortexProfile.isModeSolution_variationOfParameters`,
  `IsVortexProfile.exists_eqOn_variationOfParameters_add` · `Proof/ModeSystem/Lagrange.lean`
- **Statement:** For homogeneous solutions of `Q_{k,σ}u = 0`, `ω(u,v) = p(u·v' − u'·v)` is constant
  and nondegenerate. Suppose `ω(z₁,z₂) = ω(z₃,z₄) = −1` and `ω(zᵢ,zⱼ) = 0` for
  `{i,j} ∈ {{1,3},{1,4},{2,3},{2,4}}`. Then
  `u = z₁∫pf·z₂ − z₂∫pf·z₁ + z₃∫pf·z₄ − z₄∫pf·z₃` solves `Q u = f` for any choice of antiderivatives
  (endpoints `0`, `r` or `∞` where integrable), and every solution has this form. This replaces the
  paper's Cramer's-rule computation in Proposition 3.8.
- **Uses:** K1, F4
- **Design** (autonomous, 14 Dec 2026). Indices are `Fin 4` (`z₀, …, z₃` for the paper's
  `z₁, …, z₄`). "Any choice of antiderivatives" is a hypothesis `aᵢ' = p f·zᵢ` on `I`
  (`HasDerivAt`), which covers every endpoint choice; the normalisation `IsSymplecticBasis` is
  required at one point `r₀ ∈ I` only (constancy propagates it). Nondegeneracy is stated as
  "pairing to zero with every homogeneous solution at `r₀` forces `u = 0`", plus independence of a
  symplectic basis (the hypothesis K1 `exists_eqOn_sum_of_isModeSolution` needs).
- **Proof.**
  1. *Symmetry.* `⟪Mu, v⟫ = ⟪u, Mv⟫` from F4 `modeCoupling_apply` (`PiLp.inner_apply`,
     `Fin.sum_univ_two`; `ring`).
  2. *Derivative.* `ω = ⟪u, p v'⟫ − ⟪p u', v⟫`; K1 `hasDerivAt_weight_smul` gives
     `(p u')' = p f + (w²/r) M u`, `(p v')' = p g + (w²/r) M v`; `HasDerivAt.inner` twice:
     `ω' = ⟪u', p v'⟫ + ⟪u, p g + (w²/r)Mv⟫ − ⟪p f + (w²/r)Mu, v⟫ − ⟪p u', v'⟫ = p(⟪u, g⟫ − ⟪f, v⟫)`
     by step 1 (`real_inner_comm`, `inner_smul_left/right`).
  3. *Constancy.* Derivative `0` on the open interval `I` (convex: `Set.OrdConnected` on `ℝ`),
     so constant (`IsOpen.is_const_of_deriv_eq_zero` / `Convex.is_const_of_fderivWithin_eq_zero`
     or `constant_of_derivWithin_zero` on `[r, s] ⊆ I`).
  4. *Nondegeneracy.* For `e ∈ ℝ²` take (K1 `exists_isModeSolution`) the homogeneous `v` with
     `v(r₀) = 0`, `v'(r₀) = e`: `ω = −p ⟪u'(r₀), 0⟫ + p⟪u(r₀), e⟫`, so `⟪u(r₀), e⟫ = 0` for all
     `e` (`p(r₀) > 0`), `u(r₀) = 0`; with `v(r₀) = e`, `v'(r₀) = 0`, `u'(r₀) = 0`. K1 uniqueness
     against `IsModeSolution.zero`.
  5. *Independence.* If `∑ cᵢ zᵢ = 0` on `I` then `∑ cᵢ zᵢ' = 0` on `I` (derivatives of an
     eventually-zero function, `HasDerivAt.unique`); `ω` is linear in its first argument, so
     `∑ᵢ cᵢ ω(zᵢ, zⱼ)(r₀) = 0` for each `j`; by the normalisation and antisymmetry
     (`ω(v, u) = −ω(u, v)`), `j = 1, 0, 3, 2` give `c₀ = c₁ = c₂ = c₃ = 0`.
  6. *Two identities at every `r ∈ I`* (the heart of the proof). For a homogeneous `y`, K1
     spanning (with step 5) gives `y = ∑ cᵢ zᵢ`; pairing with `zⱼ` at `r` (constancy, step 3)
     identifies `c₀ = −ω(y, z₁)`, `c₁ = ω(y, z₀)`, `c₂ = −ω(y, z₃)`, `c₃ = ω(y, z₂)`. Take `y`
     with `y(r) = 0`, `p(r) y'(r) = e`: then `ω(y, zⱼ)(r) = −⟪e, zⱼ(r)⟫`, and evaluating `y` and
     `y'` at `r` gives, for all `e`,
     `A e := ⟪e, z₁⟫z₀ − ⟪e, z₀⟫z₁ + ⟪e, z₃⟫z₂ − ⟪e, z₂⟫z₃ = 0` and
     `p (⟪e, z₁⟫z₀' − ⟪e, z₀⟫z₁' + ⟪e, z₃⟫z₂' − ⟪e, z₂⟫z₃') = e` (all at `r`).
     (Equivalently `Φ Ω⁻¹ Φᵀ = J⁻¹` for the 4×4 matrix `Φ = [z; p z']`; the ODE route avoids
     matrices.)
  7. *Variation of parameters.* `u = a₁z₀ − a₀z₁ + a₃z₂ − a₂z₃` has derivative
     `(a₁z₀' − …) + p A f = variationOfParameters z' a` (step 6, first identity, with `e = f`);
     and that has derivative `p(⟪f, z₁⟫z₀' − …) + ∑ ±aᵢ zⱼ''`, where `zⱼ'' = −(1/r + 2β)zⱼ' +
     r⁻² M zⱼ` (K1 definition), so it equals `f − (1/r + 2β)u' + r⁻² M u` (step 6, second
     identity; linearity of `M`). This is `IsModeSolution … f`.
  8. *Completeness.* `v − u` is homogeneous (`IsModeSolution.sub`); K1
     `exists_eqOn_sum_of_isModeSolution` with step 5.
- **Audit** (fresh subagent, 14 Dec 2026): verdict *ready*; all statements true and
  machine-checked in scratch (std axioms); the signs of `variationOfParameters` against
  `IsSymplecticBasis` re-derived (`Φ Ω⁻¹ Φᵀ = J⁻¹` applied to `(e, 0)` gives the two identities
  of step 6). T7 and H6 supply the antiderivatives (`∫₀ʳ`, `−∫ᵣ^∞`) through `ha`.
- **Audit fixes.** Independence renamed `IsSymplecticBasis.eq_zero_of_eqOn` without the unused
  `hw`, `hI₀`. Added the pairing algebra (`comm`, `self`, `smul`, `sum`) and, for T6 and H5,
  `lagrangePairing_eq_of_tendsto` (evaluate at `0` or `∞`), `eqOn_zero_of_lagrangePairing_basis`,
  `lagrangePairing_ne_zero` and `isSymplecticBasis_smul` (rescaling). Lean: `.inner ℝ`;
  constancy by `hI.is_const_of_deriv_eq_zero hIc.isPreconnected`; step 6 as a helper on
  `variationOfParameters z (fun i _ ↦ ⟪e, z i r⟫) r`, closed by `module`; step 7 by
  `linear_combination (norm := module)`.
- **Size:** about 380 lines.
- **Mathlib:** `HasDerivAt.inner`, `inner_smul_left`, `inner_smul_right`, `real_inner_comm`,
  `IsOpen.is_const_of_deriv_eq_zero`, `HasDerivAt.unique`, `Finset.sum_apply`, `Fin.sum_univ_four`
- **Status:** proved (14 Dec 2026), axioms std · **Risk:** med

### K5 — Positivity propagation (paper Lemmas 3.7, 4.7)
- **Lean:** `GLSolvability.IsModeSolution.pos_of_tendsto_nhdsGT_zero`,
  `IsModeSolution.pos_of_tendsto_atTop`, `IsModeSolution.false_of_tendsto_zero_of_pos` ·
  `Proof/ModeSystem/Positivity.lean`
- **Statement:** For `k ≥ 1` and `σ = +1`: (i) if both components tend to `0` at one endpoint and
  are positive near it, they are positive on `(0,∞)`; (ii) no nonzero solution has both components
  tending to `0` at **both** endpoints while being positive near one of them.
- **Uses:** K1, M3, F4
- **Proof:** At a positive interior maximum of one component, the equation gives `uᵢ'' > 0`.
- **Design** (autonomous, 14 Dec 2026). Homogeneous solutions on `(0, ∞)` with `σ = 1` (type 1;
  type 2 goes through K2). "Tend to `0`" is `Tendsto u (𝓝[>] 0) (𝓝 0)` or `Tendsto u atTop (𝓝 0)`;
  "positive near" is an `∀ᶠ` over the same filter. (ii) is stated as `False` (positivity near an
  endpoint already makes the solution nonzero). No property of `w` is used (`m = w²r² ≥ 0`
  always), so the statements need no `IsVortexProfile`; Uses F4 (`modeCoupling_apply`), not V12.
- **Proof.**
  1. *Key lemma* (private). If `r₀ > 0` is a local maximum of `fun r ↦ u r i` (`i = 0` or `1`)
     and both components are positive at `r₀`, we have a contradiction. Indeed
     `u' r₀ i = 0` (`IsLocalMax.hasDerivAt_eq_zero` for the component, `HasDerivAt` of
     `fun r ↦ u r i` from K1 via `(EuclideanSpace.proj i).hasFDerivAt.comp_hasDerivAt`), and
     M3 `IsLocalMax.deriv_deriv_nonpos` gives `(u i)'' (r₀) ≤ 0`, while the equation gives
     `(u i)'' (r₀) = −(1/r₀ + 2β) · 0 + r₀⁻² (M u)ᵢ` with `(M u)₀ = k² u₀ + 2k u₁ > 0` and
     `(M u)₁ = 2k u₀ + (k² + 2m) u₁ > 0` (`k ≥ 1`, `m ≥ 0`). (`deriv (deriv (u · i)) r₀` is the
     component of `u'`'s derivative: `HasDerivAt.deriv` and `Filter.EventuallyEq.deriv_eq` on the
     open set `Ioi 0`.)
  2. *(i) from `0`.* Suppose `r₁ > 0` has `u r₁ 0 ≤ 0 ∨ u r₁ 1 ≤ 0`. Positivity holds on
     `(0, δ)`, so `S = {r ∈ [δ/2, r₁] | u r 0 ≤ 0 ∨ u r 1 ≤ 0}` is closed, nonempty and bounded;
     `r* = sInf S` has both components positive on `(0, r*)` and one, say `i`, with
     `u r* i = 0` (continuity: `≥ 0` from the left and `≤ 0` at `r*`). Pick `t ∈ (0, r*)`; since
     `u · i → 0` at `0⁺`, choose `δ' < t` with `u s i < u t i` on `(0, δ']`; the maximum of `u · i`
     on the compact `[δ', r*]` (`IsCompact.exists_isMaxOn`) is attained at an interior point
     (values at both ends are `< u t i`), which is a local maximum with both components positive:
     contradiction by step 1.
  3. *(i) from `∞`.* The mirror image: `r* = sSup` of the bad set in `[r₁, R]`, and the maximum on
     `[r*, R']` with `R'` large (`u · i → 0` at `∞`).
  4. *(ii).* By (i) both components are positive on `(0, ∞)`; `u · 0 → 0` at both ends, so it has
     an interior maximum on some `[δ, R]` (same compactness argument) with `u · 1 > 0` there:
     contradiction by step 1.
- **Audit** (fresh subagent, 14 Dec 2026): verdict *ready with one fix*; all statements true and
  machine-checked in scratch (std axioms). Adequate for T4, T5, H4 (H3 uses K6); type 2 goes
  through K2, sub-intervals through K1's extension.
- **Audit fixes.** `hw` was unused: the theorems moved to the `IsModeSolution` namespace without
  it. Simplification: at the first bad point `r*` it suffices that `u r* i ≤ 0`. Lean: use the
  component derivative term as F4's private `hasDerivAt_apply` (`simpa` through `proj` fails);
  write the bad set as `Icc a b ∩ (g₀⁻¹' Iic 0 ∪ g₁⁻¹' Iic 0)`; `Ioo_mem_nhdsGT`.
- **Size:** about 220 lines.
- **Mathlib:** `IsLocalMax.hasDerivAt_eq_zero`, `IsCompact.exists_isMaxOn`, `isCompact_Icc`,
  `IsClosed.csInf_mem`, `csInf_le`, `IsMaxOn.isLocalMax`, `Icc_mem_nhds`
- **Status:** proved (14 Dec 2026), axioms std · **Risk:** low

### K6 — Energy identity for `k ≥ 2`
- **Lean:** `GLSolvability.ModeType.sign_sq`, `GLSolvability.inner_modeCoupling_pos`,
  `IsVortexProfile.eqOn_zero_of_isModeSolution_dirichlet`,
  `IsVortexProfile.eqOn_zero_of_isModeSolution_decay`,
  `IsVortexProfile.eqOn_zero_of_isModeSolution_dirichlet_Ioo` · `Proof/ModeSystem/Energy.lean`
- **Statement:** For `k ≥ 2`, `M_{k,σ}` is positive definite for `r > 0`. Let `u` be a homogeneous
  solution with `p u·u' → 0` at `0`, and either `u(R) = 0` or `p u·u' → 0` at `∞`. Then
  `∫ w²r|u'|² + (w²/r) u·Mu = 0`, so `u = 0`.
- **Uses:** K1, F4, V6
- **Design** (autonomous, 14 Dec 2026). Pointwise form (as V11): no integrals. Solutions are
  taken on `(0, ∞)`; a solution on `(0, R)` continuous up to `R` extends (K1
  `exists_isModeSolution_extend`), which is how D3 applies the Dirichlet form. `σ² = 1` covers
  both types (`ModeType.sign_sq`). Uses V6 (`w > 0`) and F4 (`modeCoupling_apply`), not V12.
- **Proof.**
  1. *Positivity of `M`.* `⟪v, Mv⟫ = k²v₁² + 4σk v₁v₂ + (k² + 2m)v₂²` (F4 `modeCoupling_apply`,
     `EuclideanSpace.inner_eq_star_dotProduct` or `PiLp.inner_apply`, `Fin.sum_univ_two`)
     `= k²(v₁ + 2σv₂/k)² + (k² − 4σ² + 2m)v₂²` for `k > 0`; with `σ² = 1`, `k ≥ 2`, `m > 0` the
     second coefficient is `≥ 2m > 0`, and `v ≠ 0` makes the sum positive (if `v₂ = 0` then
     `v₁ ≠ 0`). `nlinarith` with these hints, or `positivity` after the decomposition.
  2. *`F' ≥ 0`.* `F(r) = p(r)⟪u r, u' r⟫` with `p = w²r`. K1 `hasDerivAt_weight_smul` gives
     `(p u')' = (w²/r) M u` (`f = 0`); with `HasDerivAt.inner` (`u` has derivative `u'`),
     `F' = ⟪u', p u'⟫ + ⟪u, (w²/r) M u⟫ = p‖u'‖² + (w²/r)⟪u, Mu⟫ ≥ 0` on `(0, ∞)`
     (`m = w²r² > 0` by V6). So `F` is monotone on `(0, ∞)` (`monotoneOn_of_deriv_nonneg` on
     `Ioi 0`, convex, interior `Ioi 0`).
  3. *`F ≡ 0`.* Dirichlet: `F(R) = 0` (`u R = 0`). For `0 < r ≤ R`: `F(t) ≤ F(r) ≤ F(R) = 0` for
     `t < r`, and `F(t) → 0` as `t → 0⁺`, so `F(r) ≥ 0` (`ge_of_tendsto` along `𝓝[>] 0`, i.e.
     `le_of_tendsto`), hence `F = 0` on `(0, R]`. Decay: for every `r > 0`, `F(r) ≤ F(t) → 0`
     (`atTop`) and `F(r) ≥ 0` likewise, so `F = 0` on `(0, ∞)`. (In this Mathlib `le_of_tendsto`
     gives `0 ≤ F(r)` at `0⁺` and `ge_of_tendsto` gives `F(r) ≤ 0` at `∞`.)
  4. *`u = 0`.* On the open interval `(0, R)` (resp. `(0, ∞)`) `F` is locally constant, so its
     derivative vanishes (`HasDerivAt.unique` against `hasDerivAt_const`, as in V11); both terms of
     step 2 are `≥ 0`, so `⟪u, Mu⟫ = 0` and `u = 0` there by step 1. Pick `r₀` in the interval:
     `u r₀ = 0` and `u' r₀ = 0` (`u' = deriv u` and `u = 0` near `r₀`, or `‖u'‖² = 0` from the
     same step), so K1 `isModeSolution_unique` with the zero solution (`IsModeSolution.zero`)
     gives `u = 0` on `(0, ∞)`.
- **Audit** (fresh subagent, 14 Dec 2026): verdict *ready*; all statements true and
  machine-checked in scratch (std axioms). The weighted hypothesis `w² r u·u' → 0` is the right
  one (for `k = 2` the regular solution has `r|u||u'| ↛ 0`; `w = O(r)` fixes it).
- **Audit fixes.** Added `eqOn_zero_of_isModeSolution_dirichlet_Ioo` (solutions on `(0, R)`
  with `u → 0` at `R⁻`; D3 needs no extension) and `ModeType.sign_sq`. Uses are K1, F4, V6.
  Lean: `HasDerivAt.inner ℝ`; write `F = ⟪u, (w²r)•u'⟫` (`inner_smul_right`), `congr_deriv` with
  `real_inner_self_eq_norm_sq`; `monotoneOn_of_hasDerivWithinAt_nonneg (f' := …)`; the quadratic
  form by `simp only [PiLp.inner_apply, Fin.sum_univ_two, RCLike.inner_apply, conj_trivial, …]`
  and `linear_combination (-4 * v 1 ^ 2) * hσ`; `Ioo_mem_nhdsGT`, `Ioo_mem_nhdsLT`.
- **Size:** about 190 lines.
- **Mathlib:** `HasDerivAt.inner`, `monotoneOn_of_deriv_nonneg`, `le_of_tendsto`,
  `ge_of_tendsto`, `HasDerivAt.unique`, `EuclideanSpace.inner_eq_star_dotProduct`
- **Status:** proved (14 Dec 2026), axioms std · **Risk:** low

---

## Chapter Z — Mode `k = 0` (layer 5, `Proof/ModeZero/`, paper §2)

### Z1 — Real part, paper (2.4)
- **Lean:** `GLSolvability.modeZeroFlux`, `modeZeroRealSol` (definitions);
  `IsVortexProfile.hasDerivAt_modeZeroRealSol`, `IsVortexProfile.exists_modeZeroRealSol_bound` ·
  `Proof/ModeZero/Real.lean`
- **Statement:** `ψ₁⁰(r) = ∫₀^r p(s)⁻¹ ∫₀^s p h₁⁰` solves `(pψ')' = p h₁⁰`, with `|ψ₁⁰| ≤ CHr` on
  `(0,1]` and `|ψ₁⁰| ≤ CH(1 + log² r)` on `[1,∞)`.
- **Uses:** V5, V6, V7
- **Design** (autonomous, 14 Dec 2026). An ODE lemma for an abstract right-hand side `f`
  continuous on `(0, ∞)` with `|f| ≤ A/r` on `(0, 2]` and `|f| ≤ A/r²` on `[2, ∞)`: these are the
  bounds G4 gives for `h₁⁰` with `A = CH`, so Z7 applies Z1 with `f = h₁⁰` and G4, and Z1 itself no
  longer uses G4. The equation is stated in F4's form: `ψ' = p⁻¹∫₀^r p f` and
  `(p⁻¹∫₀^r p f)' = f − (1/r + 2w'/w) p⁻¹∫₀^r p f`. Constants depend only on `w`.
- **Proof.** Let `g(t) = w(t)² t f(t)` and `F(s) = ∫₀^s g` (`modeZeroFlux`), `p(s) = w(s)² s`.
  Let `0 < c ≤ C` with `c min(s, 1) ≤ w(s) ≤ C min(s, 1)` (V12 `exists_bound_min`); `w < 1` (V5).
  1. *Integrability.* `|g(t)| ≤ w² A ≤ A` on `(0, 1]` and `g` is continuous on `(0, ∞)`; so `g` is
     interval integrable on `[0, s]` for every `s ≥ 0` (bounded and a.e.-strongly measurable on
     `Ioc 0 1`, continuous on `[1, s]`; `IntervalIntegrable.trans`). FTC
     (`intervalIntegral.integral_hasDerivAt_right`, `g` continuous at `r > 0`):
     `HasDerivAt F (g r) r`.
  2. *Near `0`.* For `0 < s ≤ 1`: `|F(s)| ≤ ∫₀^s C² t² A dt = C² A s³/3` (`w ≤ C t`,
     `intervalIntegral.norm_integral_le_of_norm_le`), and `p(s) ≥ c² s³`, so
     `|p⁻¹ F| ≤ C² A/(3c²)` on `(0, 1]`. The outer integrand `p⁻¹F` is continuous on `(0, ∞)`
     (`p > 0`, `F` differentiable) and bounded near `0`, hence interval integrable on `[0, r]`;
     FTC gives `HasDerivAt ψ (p(r)⁻¹ F(r)) r`.
  3. *Second derivative.* `p` is differentiable at `r > 0` (`hw` gives `w` differentiable), with
     `p' = 2ww'r + w²`, so `p'/p = 2w'/w + 1/r`; the product rule (`HasDerivAt.inv`, `.mul`)
     gives `(p⁻¹F)' = −(p'/p²) F + p⁻¹ g = f − (1/r + 2w'/w)(p⁻¹F)` (`field_simp; ring`,
     `w r ≠ 0` by `hw.pos`).
  4. *Bounds.* `A ≥ 0` (from `|f 1| ≤ A`). On `(0, 1]`: `|ψ(r)| ≤ r · C² A/(3c²)` (step 2).
     For `s ≥ 1`: `|F(s)| ≤ ∫₀² |g| + ∫₂^s A/t ≤ 2A + A log s` (on `(0, 2]`, `|g| ≤ t·A/t = A`;
     on `[2, s]`, `|g| ≤ t · A/t² = A/t`; `integral_inv`, `log(s/2) ≤ log s`; for `s ≤ 2` just
     `2A`), and `p(s) ≥ c² s`, so `|p⁻¹F| ≤ (2A + A log s)/(c² s)`. Hence for `r ≥ 1`,
     `|ψ(r)| ≤ |ψ(1)| + (2A log r + A log² r/2)/c²` (`integral_log_div` or
     `∫₁^r log s / s = log² r / 2` by FTC), and `log r ≤ 1 + log² r` gives
     `|ψ(r)| ≤ C' A (1 + log² r)`. Take `C` the larger constant.
- **Audit** (fresh subagent, 14 Dec 2026): verdict *ready*; both statements machine-checked in
  scratch (std axioms); adequate for Z7 (F4's first component at `k = 0` is exactly Z1's
  equation; E5 needs only boundedness near `0`).
- **Audit fixes.** Simpler route: monotonicity of `w` (V7) instead of V12's constants:
  `|F(s)| ≤ A w(s)² s` (`norm_integral_le_of_norm_le_const`), so `|p⁻¹F| ≤ A` on `(0, 2]`, and
  `p(s) ≥ w(1)² s` for `s ≥ 1`; large-`r` bounds by
  `image_norm_le_of_norm_deriv_right_le_deriv_boundary'` with comparison functions
  `A(1 + 2 log s)` and `A + A(log x + log² x)/w(1)²` (no integrals computed). There is no
  `integral_log_div`. Integrability on `Ioc 0 1`: `ContinuousOn.aestronglyMeasurable` and
  `HasFiniteIntegral.restrict_of_bounded`, then `IntervalIntegrable.trans`. Uses V5, V6, V7
  (V12 only through the import).
- **Size:** about 260 lines.
- **Mathlib:** `intervalIntegral.integral_hasDerivAt_right`,
  `intervalIntegral.norm_integral_le_of_norm_le`, `IntervalIntegrable.trans`, `integral_inv`,
  `HasDerivAt.inv`, `HasDerivAt.mul`
- **Status:** proved (14 Dec 2026), axioms std · **Risk:** low

### Z2 — Origin classification for (2.6)
- **Lean:** `GLSolvability.IsModeZeroSolution` (definition); `isModeZeroSolution_iff`,
  `IsModeZeroSolution.lincomb`, `IsVortexProfile.isModeZeroSolution_unique`,
  `IsVortexProfile.exists_isModeZeroSolution_extend`, `IsVortexProfile.isModeZeroSolution_mul`,
  `IsVortexProfile.exists_modeZero_regular_quarter`, `IsVortexProfile.exists_modeZero_regular` ·
  `Proof/ModeZero/Origin.lean`; `IsVortexProfile.exists_modeZero_singular`,
  `IsVortexProfile.exists_eqOn_add_smul`, `IsVortexProfile.exists_eqOn_smul_of_bounded` ·
  `Proof/ModeZero/OriginSingular.lean`
- **Statement:** Near `0`, the solutions of `(pz')' = 2pw²z` are spanned by `1 + O(r²)` and
  `r⁻² + O(|log r|)`, with derivative bounds. Bounded solutions are multiples of the first.
- **Uses:** M2, Z1, K1, F4, V5, V7, V8, V12
- **Design** (autonomous, 14 Dec 2026). A scalar predicate `IsModeZeroSolution` for (2.6) in
  first-order form, with a bridge to K1's mode-`0` system (second component), so K1's existence,
  uniqueness and extension apply. Solutions are global (`Ioi 0`) with the asymptotics on some
  `(0, δ]`. "Bounded solutions are multiples of the first" is stated against any solution `z₁` with
  `z₁ → 1` at `0⁺` (which is then the regular one). The regular solution uses Z1's operator, so Z1
  joins the Uses; M18 is not needed for a scalar Volterra equation.
- **Proof.**
  1. *Bridge.* `modeCoupling 0 1 m v = (0, 2m v₁)` (F4 `modeCoupling_apply`), and
     `(r²)⁻¹ · 2w²r² = 2w²` for `r > 0`; compare components (`EuclideanSpace` ext, `fin_cases`), and
     the first component is the zero solution.
  2. *Regular solution.* Fix `δ ∈ (0, 1]` small. For `z` continuous on `(0, δ]` with `|z| ≤ 2`, set
     `Φ z = 1 + T(2w² · z(min · δ))` (`T = modeZeroRealSol w`, Z1). By V8/V12
     (`w ≤ Cr` on `(0, 1]`), `|2w² z(min r δ)| ≤ 4C² r²`, so Z1's identity
     `p (T f)' = ∫₀^r p f` and `p ≥ c r³` give
     `|(T f)'| ≤ C' r³ ‖f‖` and `|T f| ≤ C' r⁴ ‖f‖` with `‖f‖ = sup |f|/r²` on `(0, δ]` (direct
     estimate from the definition `modeZeroRealSol w f r = ∫₀^r (w² s)⁻¹ ∫₀^s w² t f`, or Z1
     `exists_modeZeroRealSol_bound` with `A ≍ δ³`). For `δ` small `Φ` is a contraction on
     `{z : |z| ≤ 2 on (0, δ]}` (M2 `exists_fixedPoint_of_weighted_contraction`, `ω = 1`, class:
     continuous on `Ioc 0 δ`), and the fixed point satisfies `z = 1 + T(2w²z)` on `(0, δ]`; Z1
     `hasDerivAt_modeZeroRealSol` gives (2.6) on `(0, δ)` with `z' = (T f)'`, and the bounds
     `|z − 1| ≤ C r⁴ ≤ C r²`, `|z'| ≤ C r³ ≤ C r`. Extend to `(0, ∞)` with K1
     `exists_isModeSolution_extend` through the bridge (data at `δ/2`), keeping the values on
     `(0, δ)`; shrink `δ`.
  3. *Singular solution.* With `z₁` regular and `z₁ ≥ 1/2` on `(0, δ]`, set
     `z₂ = 2α² z₁ ∫_r^δ (p z₁²)⁻¹` on `(0, δ)` (`α` from V8: `w = αr + O(r³)`, so
     `p = α²r³(1 + O(r²))`, V8 `exists_origin_bounds`). Then `(p z₂')' = 2pw²z₂` by direct
     differentiation (`p (z₁' z₂ − z₁ z₂') = 2α²` constant, the reduction-of-order identity), and
     `∫_r^δ ds/(α² s³ (1 + O(s²))) = (2α²)⁻¹ r⁻² + O(|log r|)` gives the asymptotics; the
     derivative `z₂' = z₁' ∫ − 2α²/(p z₁)` gives `−2r⁻³ + O(r⁻¹)`. Extend by K1.
  4. *Bounded solutions.* `z₁` (any solution with `z₁ → 1`) and the singular `z₂` of step 3 are
     independent; with the regular `z_reg` of step 2 they span
     (K1 `exists_eqOn_sum_of_isModeSolution` through the bridge, two-dimensional for the second
     component: use the basis
     `{(0, z_reg), (0, z₂), (z_a, 0), (z_b, 0)}` or argue directly with M1 uniqueness from data at a
     point). Write `z₁ = a z_reg + b z₂`: `z₁ → 1` forces `b = 0` (else `|z₁| ≥ |b| r⁻²/2` near
     `0`), so `z₁ = a z_reg`, `a = 1`. Likewise `z = c z_reg + d z₂` with `d = 0` by boundedness.
- **Audit** (fresh subagent, 14 Dec 2026): ready; all statements true as written and proved in
  scratch (858 lines, standard axioms). Changes: (i) Z4 needs the span, so
  `exists_eqOn_add_smul` (any `z₁ → 1`, `r² z₂ → 1`) was added; (ii) the scalar helpers
  `IsModeZeroSolution.lincomb`, `isModeZeroSolution_unique`, `exists_isModeZeroSolution_extend`
  and the reduction of order `isModeZeroSolution_mul` (Z5's Wronskian) are public; (iii) split
  into two files, with `exists_modeZero_regular_quarter` (explicit constants on `(0, 1/4]`) as the
  interface. Simpler regular route: `w` increasing gives `|p⁻¹∫₀^s p f| ≤ s sup|f|`, so
  `|T f| ≤ r² sup|f|` and M2 applies on `(0, 1/2]` with `ω = 1` (no V8 smallness). Step 3 typo:
  `z₂' = 2α²(z₁'G − (p z₁)⁻¹)`. Uses corrected (M18 and M1 not used directly; F4, V5, V7 used).
- **Size:** about 340 + 500 lines in two files.
- **Mathlib:** `intervalIntegral.integral_comp_mul_deriv`, `integral_rpow`, `Real.log`,
  `intervalIntegral.integral_hasDerivAt_left`
- **Status:** proved (14 Dec 2026), axioms std · **Risk:** med

### Z3 — Decaying solution at infinity
- **Lean:** `GLSolvability.IsVortexProfile.exists_modeZero_decaying` · `Proof/ModeZero/Decay.lean`
- **Statement:** There is a solution `z₂,₀ ≍ r^{−1/2}e^{−√2 r}`, with derivative, as `r → ∞`.
- **Uses:** M1, M2, Z2, V12
- **Design** (autonomous, 14 Dec 2026). A global solution of (2.6) (Z2's `IsModeZeroSolution` on
  `Ioi 0`) with two-sided bounds `c ≤ z / (r^{−1/2}e^{−√2 r}) ≤ C` on `[R₀, ∞)` (so `z > 0` there)
  and the derivative in the form `z' = −√2 z + O(r^{−3/2}e^{−√2 r})`. Real powers `r ^ (-(1/2))`
  (`Real.rpow`). V12's asymptotics replace V9 (`exists_sharp_infinity`: `1 − w² = r⁻² + O(r⁻⁴)`,
  `w'/w = r⁻³ + O(r⁻⁵)`); Z2 supplies the predicate and K1 the extension to `(0, ∞)`.
- **Proof** (the audit's route; Z2 supplies only the definition `IsModeZeroSolution`).
  1. *Substitution.* `z = y/m` with `m = w√r` (`m² = p = w² r`). Then (2.6) becomes
     `y'' = (2 + q) y` with `q = 3/(4r²) − 3(1 − w²)`: no first-order term and no `w'/w`
     (`m'' = (3/(4r²) − (1 − w²)) m`; check through `(m² z')' = 2w² m² z`). V12
     `exists_sharp_infinity` gives `|q| ≤ K/r²` on `[R₁, ∞)`.
  2. *Scalar integral equation.* `y = e^{−√2 r} v` gives `v'' = 2√2 v' + q v`; solve
     `v = 1 + ∫_r^∞ (1 − e^{−2√2(s−r)})/(2√2) · q v ds` on `[R₀, ∞)` with M2
     `exists_eq_add_integral` (`E = ℝ`, weight `ω = 1`, `R₀ ≥ 2K` so the kernel integral is
     `≤ K/r ≤ 1/2`) and `continuousOn_of_eq_add_integral`; differentiate the tail integrals:
     `|v − 1| ≤ 2K/r`, `|v'| ≤ 2K/r`. The only explicit integral is `∫_r^∞ s⁻² = 1/r`.
  3. *Back to `z`.* Bounds from a pure-algebra lemma (`c = 1/2`, `C = (2K + 3)/c_w`), using V12
     `exists_bound_min`, `lt_one`, `deriv_pos`, `mul_deriv_lt`.
  4. *Extension to `(0, ∞)`.* M1 `exists_secondOrder_linearODE` and
     `eqOn_of_secondOrder_linearODE` with `E = ℝ` (no K1, no Z2 bridge).
- **Audit** (fresh subagent, 14 Dec 2026): ready; the statement is true as written and proved in
  scratch (494 lines, standard axioms) by the route above, which replaces the design's
  `z = r^{−1/2} y` (that left a `w'/w` first-order term and needed a two-dimensional system with
  M18). Adequate for Z4–Z7 (the derivative bound is an extra). Z3 must be committed after Z2
  (it imports Z2's file for the definition).
- **Size:** about 500 lines.
- **Mathlib:** `Real.rpow`, `Real.exp`, `Real.sinh`, `Real.cosh`, `integral_exp_mul_complex`,
  `MeasureTheory.integral_Ioi_of_hasDerivAt_of_tendsto`
- **Status:** proved (14 Dec 2026), axioms std · **Risk:** med

### Z4 — Nondegeneracy in mode 0 (replaces [4], [14] in Lemma 2.2)
- **Lean:** `GLSolvability.IsVortexProfile.eqOn_zero_of_isModeZeroSolution`,
  `IsVortexProfile.pos_of_isModeZeroSolution`,
  `IsVortexProfile.exists_tendsto_of_isModeZeroSolution`,
  `IsVortexProfile.exists_modeZero_decaying_pos` · `Proof/ModeZero/Nondegeneracy.lean`
- **Statement:** No nonzero solution of (2.6) is bounded at `0` and tends to `0` at `∞`. Hence
  `z₂,₀ > 0` on `(0,∞)` and `z₂,₀ ≍ r⁻²` at `0`.
- **Uses:** Z2, Z3, M3
- **Proof:** A positive interior maximum contradicts `z'' = 2w²z − (…)z'`. A supremum approached at
  `0` contradicts `(pz')' > 0` with `pz' → 0`. The same argument gives positivity.
- **Design** (autonomous, 14 Dec 2026). Four statements on Z2's `IsModeZeroSolution`:
  nondegeneracy; positivity of a solution that tends to `0` at `∞` and is eventually positive;
  `r² z → b > 0` and `r³ z' → −2b` at `0⁺` for such a positive solution; and the packaged `z₂,₀`
  (Z3's decaying solution with Z3's bounds, positivity and the origin limits), which Z5–Z7 use.
  M7 is not needed.
- **Proof details.**
  1. *Interior maximum.* If `z` has a local maximum at `r₀ > 0` with `z r₀ > 0`: `z' r₀ = 0`
     (`IsLocalMax.hasDerivAt_eq_zero`) and `z'' r₀ = 2w(r₀)² z r₀ > 0` (from `hz`, with
     `w r₀ ≠ 0`), contradicting M3 `IsLocalMax.deriv_deriv_nonpos` (`deriv z = z'` near `r₀`,
     `deriv (deriv z) r₀ = z'' r₀`). Alternatively: `z'' > 0` and `z' = 0` give a strict local
     minimum (`isLocalMin_of_deriv_deriv_pos`).
  2. *Nondegeneracy.* By Z2 `exists_eqOn_smul_of_bounded` with the regular solution
     (`exists_modeZero_regular`, `z₁ → 1`), `z = c z₁`, so `z → c` at `0⁺` and `p z' = c p z₁' → 0`
     (`|z₁'| ≤ C r`, `p = w² r ≤ r`). Suppose `z(r₁) > 0` for some `r₁ > 0` (else use `−z`). Let
     `s = sup_{(0,∞)} z ∈ (0, ∞)` (bounded: near `0` by `hM`, at `∞` by the limit, continuous in
     between). If `s` is attained at some `r₀ > 0`, step 1 contradicts. Otherwise `c = s` (the
     supremum is approached only at `0`: `z → 0 < s` at `∞`, and a sequence `rₙ → r₀ > 0` would
     attain it). Then `z > 0` near `0`, so `(p z')' = 2 p w² z > 0` (`hz`, `p' z' + p z'' =
     2pw²z`), `p z'` is increasing near `0` with limit `0`, hence `z' > 0` near `0`, `z` is
     increasing there and `z(r) > lim_{0⁺} z = s`: contradiction.
  3. *Positivity.* `Z = {r > 0 : z r ≤ 0}` is bounded (`hev`). If nonempty, `r₁ = sup Z > 0` lies
     in `Z` (closed in `(0, ∞)`), `z r₁ = 0` (`z > 0` on `(r₁, ∞)`, continuity), and `z` attains a
     positive maximum on `(r₁, ∞)` (`z → 0` at `∞`): step 1.
  4. *Origin.* Z2 `exists_eqOn_add_smul` with `z₁` regular and `z₂` singular (`r² z₂ → 1` and
     `r³ z₂' → −2` from `exists_modeZero_singular`'s bounds: `r²(1 + |log r|) → 0`,
     `r³ · C/r → 0`): `z = a z₁ + b z₂`, so `r² z → b` and `r³ z' → −2b` (`r² z₁ → 0`,
     `r³ z₁' → 0`). `b ≥ 0` since `r² z > 0`; `b ≠ 0`, else `z = a z₁` is bounded near `0` and
     step 2 gives `z = 0`, contradicting positivity.
  5. *Packaged `z₂,₀`.* Z3 `exists_modeZero_decaying`: `z → 0` at `∞` (upper bound, `rpow` and
     `exp` limits) and `z > 0` on `[R₀, ∞)`; then steps 3 and 4.
- **Audit** (fresh subagent, 15 Dec 2026): ready; all four statements true as written and proved
  in scratch (370 lines, standard axioms). Simpler step 2: one private maximum lemma (a function
  continuous on `(lo, ∞)`, below `z t` near `lo⁺` and near `∞`, has a local maximum `r₀ > lo`
  with `z t ≤ z r₀`), used for nondegeneracy (with `z = c z₁`, `c > 0`: `p z'` increasing from
  `0` gives `z' > 0` near `0`) and positivity (`r₁ = sSup {z ≤ 0}`, only `z r₁ ≤ 0` needed).
  Adequate for Z5–Z7; Z5 should get `z₁,₀' = O(r)` from Z2 (`exists_eqOn_smul_of_bounded`), not
  from the reduction-of-order formula, whose two `r⁻¹` terms cancel.
- **Size:** about 350 lines.
- **Mathlib:** `IsLocalMax.hasDerivAt_eq_zero`, `IsCompact.exists_isMaxOn`, `csSup_mem`,
  `tendsto_rpow_neg_atTop`, `Real.tendsto_exp_neg_atTop_nhds_zero`
- **Status:** proved (14 Dec 2026), axioms std · **Risk:** low

### Z5 — Paper Lemma 2.2: fundamental pair
- **Lean:** `GLSolvability.IsVortexProfile.exists_modeZero_fundamental_pair` ·
  `Proof/ModeZero/Pair.lean`
- **Statement:** `z₁,₀ = z₂,₀ ∫₀^r (p z₂,₀²)⁻¹` is `O(1)` at `0` and `O(r^{−1/2}e^{√2 r})` at `∞`,
  and `p(z₁,₀' z₂,₀ − z₁,₀ z₂,₀') = 1`.
- **Uses:** Z2, Z3, Z4, V12
- **Design** (autonomous, 15 Dec 2026). One theorem: positive solutions `z₁`, `z₂` of (2.6) on
  `(0, ∞)` (`IsModeZeroSolution w (Ioi 0)`), Wronskian `w² r (z₁' z₂ − z₁ z₂') = 1`, and the
  envelopes Z6 needs for the Green formula and its derivative: on `(0, 1]`, `z₁ ≤ C`,
  `|z₁'| ≤ C r`, `z₂ ≤ C r⁻²`, `|z₂'| ≤ C r⁻³`; on `[1, ∞)`, `z₁, |z₁'| ≤ C r^{−1/2} e^{√2 r}` and
  `z₂, |z₂'| ≤ C r^{−1/2} e^{−√2 r}`.
- **Proof.**
  1. `z₂` from Z4 `exists_modeZero_decaying_pos` (positive; Z3's two-sided bounds and
     `|z₂' + √2 z₂| ≤ C r^{−3/2} e^{−√2 r}` for `r ≥ R₀`; `r² z₂ → b > 0`, `r³ z₂' → −2b` at `0⁺`).
  2. `G r = ∫₀^r (p z₂²)⁻¹` with `p = w² r`: near `0`, `(p z₂²)⁻¹ ≤ C s` (V12 `exists_bound_min`
     gives `w ≥ c s`; `z₂ ≥ (b/2) s⁻²`), so the integrand is integrable at `0`, continuous on
     `(0, ∞)`, and `G' = (p z₂²)⁻¹` (FTC, `intervalIntegral.integral_hasDerivAt_right` after
     splitting at a point). `z₁ = z₂ G`, `z₁' = z₂' G + (p z₂)⁻¹`; Z2 `isModeZeroSolution_mul`
     gives the equation; the Wronskian is algebra; `z₁ > 0` since `G > 0`.
  3. *Near `0`.* `G ≤ C r²` and `z₂ ≤ C r⁻²` give `z₁ ≤ C`; Z2 `exists_eqOn_smul_of_bounded`
     (with the regular solution of `exists_modeZero_regular`) gives `z₁ = c z_reg`, hence
     `|z₁'| ≤ C r` on `(0, δ]`. Do not read `z₁'` off the formula `z₂' G + (p z₂)⁻¹`: its two `r⁻¹`
     terms cancel (Z4 audit). On `[δ, 1]` all four functions are continuous, so bounded
     (`IsCompact.exists_bound_of_continuousOn`), and `r`, `r⁻²`, `r⁻³` are bounded below there.
  4. *At `∞`.* For `s ≥ R₀`, `(p z₂²)⁻¹ ≤ C e^{2√2 s}` (with `w ≥ 1/2` there), so
     `G r ≤ G R₀ + C e^{2√2 r}`; hence `z₁ ≤ C r^{−1/2} e^{√2 r}`, and
     `|z₁'| ≤ |z₂'| G + (p z₂)⁻¹ ≤ C r^{−1/2} e^{√2 r}` (using `|z₂'| ≤ C r^{−1/2} e^{−√2 r}` from
     Z3's bounds and `(p z₂)⁻¹ ≤ C r^{−1/2} e^{√2 r}`). On `[1, R₀]` compactness again.
- **Audit** (fresh subagent, 15 Dec 2026): ready; true as written and proved in scratch (458 lines,
  standard axioms). Adequate for Z6 (checked against G4's bounds: `ψ' = −z₁' A − z₂' B`, the
  boundary terms cancel) and Z7. Route fixes: at `∞` use V12 `exists_bound_min` (`w ≥ c` on
  `[1, ∞)`), not `w ≥ 1/2`; FTC directly on `[0, r]` once `(p z₂²)⁻¹` is bounded on `(0, 1]`
  (no split). For Z6: the exact `r^{−1/2}` factors matter, and Z6 needs
  `∫_r^∞ s^{1/2} e^{−√2 s} ≤ C r^{1/2} e^{−√2 r}` and `∫_1^r s^{1/2} e^{√2 s} ≤ C r^{1/2} e^{√2 r}`.
- **Size:** about 350 lines.
- **Status:** proved (15 Dec 2026), axioms std · **Risk:** low

### Z6 — Green formula for (2.5), sign corrected
- **Lean:** `GLSolvability.IsVortexProfile.exists_modeZero_imag_solution` ·
  `Proof/ModeZero/Green.lean`
- **Statement:** `ψ₂⁰ = −z₁,₀ ∫_r^∞ p h₂⁰ z₂,₀ − z₂,₀ ∫₀^r p h₂⁰ z₁,₀` solves (2.5), and
  `sup|ψ₂⁰| ≤ CH`. In Lean, for an abstract source `f` with `|f| ≤ A/r` on `(0, 2]` and `|f| ≤ A` on
  `[2, ∞)`: a solution with `|ψ|, |ψ'| ≤ C A` (Z7 supplies `f = h₂⁰`, `A = C‖h‖_**` by G4).
- **Uses:** Z5, V12
- **Proof:** Direct differentiation. The page-8 formula with `+` signs yields `−h₂⁰` (erratum E-3,
  approved 12 Dec 2026; derivation in `ERRATA_AND_DEVIATIONS.md`). The bounds are unaffected.
- **Design** (autonomous, 15 Dec 2026). As for Z1: an abstract right-hand side `f` continuous on
  `(0, ∞)` with `|f| ≤ A/r` on `(0, 2]` and `|f| ≤ A` on `[2, ∞)` (G4's bounds for `h₂⁰`,
  `A = C‖h‖_**`; Z7 applies Z6 with them, so Z6 no longer uses G4), one constant `C` depending
  only on `w`, and an existence statement (the pair `z₁, z₂` of Z5 is existential): `ψ`, `ψ'`
  with `HasDerivAt ψ (ψ' r) r` and `HasDerivAt ψ' (f r + 2w² ψ r − (r⁻¹ + 2w'/w) ψ' r) r` on
  `(0, ∞)` (the form of Z2's `IsModeZeroSolution` with the source `f`), and `|ψ|, |ψ'| ≤ C A`.
  The derivative bound is cheap and may serve Z7's `C²` argument at the origin.
- **Proof.** Let `z₁, z₂` be Z5's pair, `p = w² r`, `a(r) = ∫_r^∞ p f z₂`, `b(r) = ∫₀^r p f z₁`,
  `ψ = −z₁ a − z₂ b`, `ψ' = −z₁' a − z₂' b`.
  1. *Integrability.* Near `0`: `|p f z₂| ≤ C s³ (A/s) s⁻² = C A` and `|p f z₁| ≤ C A s²`
     (V12 `w ≤ C min(s, 1)`; Z5's envelopes); at `∞`: `|p f z₂| ≤ C A s^{1/2} e^{−√2 s}`. So `a`
     and `b` are finite; FTC (`integral_Ioi` form for `a`: `a(r) = ∫_r^R + ∫_R^∞`) gives
     `a' = −p f z₂`, `b' = p f z₁` at every `r > 0` (`f`, `z_i` continuous there).
  2. *Equation.* `ψ' = −z₁' a + z₁ p f z₂ − z₂' b − z₂ p f z₁ = −z₁' a − z₂' b`;
     `ψ'' = −z₁'' a − z₂'' b + p f (z₁' z₂ − z₁ z₂') = −z₁'' a − z₂'' b + f` (Wronskian `= 1`),
     and Z5's equation for `z_i''` gives the stated form (`ring`).
  3. *Bounds on `(0, 1]`.* `|a(r)| ≤ C A` (split at `1`), `|b(r)| ≤ C A r³`; so
     `|ψ| ≤ C·CA + Cr⁻²·CAr³` and `|ψ'| ≤ Cr·CA + Cr⁻³·CAr³`.
  4. *Bounds on `[1, ∞)`.* `|a(r)| ≤ C A ∫_r^∞ s^{1/2} e^{−√2 s} ≤ C A r^{1/2} e^{−√2 r}` and
     `|b(r)| ≤ |b(1)| + C A ∫_1^r s^{1/2} e^{√2 s} ≤ C A r^{1/2} e^{√2 r}` (the two elementary
     integral bounds by comparing derivatives, Z5 audit; for `b`, `1 ≤ r^{1/2} e^{√2 r}`). With
     Z5's envelopes `z₁, |z₁'| ≤ C r^{−1/2} e^{√2 r}` and `z₂, |z₂'| ≤ C r^{−1/2} e^{−√2 r}`, each
     product is `≤ C A`.
- **Audit** (fresh subagent, 15 Dec 2026): ready; true as written and proved in scratch (435 lines,
  standard axioms; constant `C₀²(3 + 2C_w²)`). G4 dropped from Uses (Z7 uses it). The equation
  closes by `linear_combination f r * hW r hr` (Wronskian). Tail bound for `a` by
  `integral_Ioi_of_hasDerivAt_of_nonpos` with `G = √s e^{−√2 s}`; bound for `b` by the comparison
  theorem `image_norm_le_of_norm_deriv_right_le_deriv_boundary'` with `√x e^{√2 x}`.
- **Size:** about 350 lines.
- **Status:** proved (15 Dec 2026), axioms std · **Risk:** low

### Z7 — Paper Proposition 2.1
- **Lean:** `GLSolvability.mode_zero_solvability` · `Proof/ModeZero/Solvability.lean`
- **Statement:** For locally Hölder mode-0 data `h` with `‖h‖_** < ∞` there is `φ ∈ C²(ℝ²)` with
  `Lφ = h`, `sup_{0<r≤2}|ψ| ≤ CH`, `|ψ₁| ≤ CH log² r` and `|ψ₂| ≤ CH` for `r ≥ 2`.
- **Uses:** Z1, Z6, F4, E5, G4, F2
- **Design** (autonomous, 15 Dec 2026). Theorem A's form, so that X1 can sum the pieces:
  `∃ C : ℝ≥0, ∀ h, LocallyHolder h → normStarStar w h < ⊤ → (mode 0) → ∃ φ, ContDiff ℝ 2 φ ∧
  (∀ x, linearizedOp w φ x = h x) ∧ normStar w φ ≤ C * normStarStar w h` (the three bounds of the
  statement are exactly `‖φ‖_*`). "Mode 0" is
  `∃ v : ℝ → ℝ², ∀ r > 0, ∀ θ, psi w h (polar r θ) = modeZeroProfile (v r)`, the form F6's
  `psi_modeZeroProjection_polar` gives for `h⁰`.
- **Proof.** Let `H = (normStarStar w h).toReal`.
  1. *Coefficients.* `v r = !₂[(ψ_h (polar r 0)).re, (ψ_h (polar r 0)).im]` (from the hypothesis
     at `θ = 0`, `modeZeroProfile`), continuous on `(0, ∞)` (`h` continuous by
     `LocallyHolder.continuous`, `W ≠ 0` off `0`); by `EuclideanSpace.exists_polar`,
     `psi w h x = modeZeroProfile (v ‖x‖)` for `x ≠ 0`. G4: `|v₁|, |v₂| ≤ C₀H/r` on `(0, 2]`
     (`exists_norm_psi_le_of_normStarStar`), `|v₁| ≤ H r⁻²` and `|v₂| ≤ H` on `[2, ∞)`
     (`abs_re_psi_le_of_normStarStar`, `abs_im_psi_le_of_normStarStar`).
  2. *Radial solutions.* Z1 (`modeZeroRealSol w v₁`, `hasDerivAt_modeZeroRealSol`,
     `exists_modeZeroRealSol_bound` with `A = (C₀ + 1) H`: on `(0, 2]`, `|v₁| ≤ A/r`; on `[2, ∞)`,
     `|v₁| ≤ A/r²`) and Z6 (`exists_modeZero_imag_solution` with `f = v₂`, same `A`). Put
     `u = !₂[ψ₁, ψ₂]`, `u' = !₂[ψ₁', ψ₂']` (`hasDerivAt_euclidean_pair`); the equation is F4's
     mode-0 form (`modeCoupling_apply` with `k = 0`: `(r²)⁻¹ • modeCoupling 0 1 (w² r²) u =
     !₂[0, 2w² u₂]`).
  3. *Off the origin.* F4 `linearizedOp_iW_modeZeroLift` (`I = Ioi 0`): `φ₀ = iW · modeZeroLift u`
     is `C²` at every `x ≠ 0` and `Lφ₀ = iW · modeZeroLift v = h` there (step 1 and
     `psi`'s definition).
  4. *Origin.* `‖φ₀‖ ≤ ‖u ‖x‖‖ ≤ |ψ₁| + |ψ₂| ≤ C A` near `0` (`w ≤ 1`, `norm_modeZeroLift_le`;
     Z1's `|ψ₁| ≤ CAr`, Z6's `|ψ₂| ≤ CA`). E5 `linearizedOp_removable_origin_of_locallyHolder`
     gives `c` with `φ = update φ₀ 0 c` in `C²(ℝ²)` and `Lφ = h` everywhere.
  5. *Norm.* `psi w φ x = modeZeroProfile (u ‖x‖)` for `x ≠ 0` (`update` changes only `0`;
     `psi_iW_mul`). G4 `normStar_le_of_bounds` with `A₁ = CA(1 + log² 2) + CA`,
     `B = CA(1 + 1/log² 2)`
     (`1 + log² r ≤ (1 + 1/log² 2) log² r` for `r ≥ 2`), `D = CA`; all are `K · H` with `K` from
     `w`, so `normStar w φ ≤ ofReal (3K H) ≤ ⟨3K⟩ * normStarStar w h` (`ENNReal.ofReal_toReal`).
- **Audit** (fresh subagent, 15 Dec 2026): ready; true as written and proved in scratch (277 lines,
  standard axioms apart from Z6's stub) through a private lemma taking Z6's statement as a
  hypothesis. The radial data come from the ray `θ = 0` (`g r = psi w h (polar r 0)`), so `v`
  need not be continuous. Applied to `modeZeroProjection h` with F6's lemmas, it gives X1
  `normStar w φ⁰ ≤ C * normStarStar w h` (checked). Imports `Holder` and `PolarRepresentation`
  added. Simpler constants: `|ψ₁| ≤ 2 C₁ A` on `(0, 2]` (`log r ≤ r − 1`) and
  `1 + log² r ≤ 5 log² r` for `r ≥ 2` (`Real.log_two_gt_d9`).
- **Size:** about 250 lines.
- **Status:** proved (15 Dec 2026), axioms std · **Risk:** low

### Z8 — Bounded kernel in mode 0 (for X7)
- **Lean:** `GLSolvability.IsVortexProfile.mode_zero_kernel`,
  `IsVortexProfile.exists_const_of_modeZero_phase`,
  `IsVortexProfile.eqOn_zero_of_isModeZeroSolution_of_isBigO` · `Proof/ModeZero/Kernel.lean`
- **Statement:** A solution `u = (u₁, u₂)` of the homogeneous mode-`0` system on `(0, ∞)` (the
  homogeneous (2.4) and (2.6)) that is `O(r⁻¹)` at `0` and bounded at `∞` is `(a, 0)` for a
  constant `a`.
- **Uses:** K1, Z2, Z4, Z5, V5, V12, F4
- **Design** (16 Dec 2026). As T4: `IsModeSolution w 0 1 (Ioi 0) 0 u u'`,
  `u =O[𝓝[>] 0] fun r ↦ r⁻¹`, `u =O[atTop] fun _ ↦ 1`; conclusion
  `∃ a, EqOn u (fun _ ↦ !₂[a, 0]) (Ioi 0)`. One public scalar lemma per component. Z2's private
  bridge `isModeZeroSolution_of_isModeSolution` and Z4's private `hasDerivAt_flux` become public.
- **Proof.**
  1. *Components.* `(M_{0,1}(m) v)₁ = 0` and `(M_{0,1}(m) v)₂ = 2m v₂` (F4 `modeCoupling_apply`),
     so `z = u₁` satisfies `z'' = −(1/r + 2w'/w) z'`, that is `(p z')' = 0` with `p = w² r`, and
     `u₂` solves (2.6) (the Z2 bridge). Both are `O(r⁻¹)` at `0` and `O(1)` at `∞` (`|uᵢ| ≤ ‖u‖`).
  2. *Phase (`u₁`).* `p z'` has derivative `0` on `(0, ∞)`, so `p z' = κ` there. Suppose `κ ≠ 0`;
     replacing `z` by `−z`, `κ > 0`. With `w ≤ C r` on `(0, 1]` (V12 `exists_bound_min`),
     `z' = κ/(w² r) ≥ κ/(C² r³)` there, so `h = z + κ/(2C² r²)` is monotone on `(0, 1]` and
     `z(r) ≤ h(1) − κ/(2C² r²)`. With `z ≥ −K/r` near `0` this gives `κ/(2C²) ≤ h(1) r² + K r`,
     whose right side tends to `0`: a contradiction. So `κ = 0`, `z' = 0` (`w > 0`), and `z` is
     constant on `(0, ∞)`.
  3. *Amplitude (`y = u₂`): span at `0`.* Z2 `exists_modeZero_regular` gives `z_reg → 1`,
     `|z_reg'| ≤ C r` near `0`; Z4 `exists_modeZero_decaying_pos` gives `z₂` with `r² z₂ → b > 0`.
     Z2 `exists_eqOn_add_smul` (with `z₂/b`) writes `y = α z_reg + β z₂/b`. Since `y = O(r⁻¹)`,
     `r² y → 0`; also `r² z_reg → 0`; so `β = 0` and `y = α z_reg`.
  4. *Growth.* Z5's `z₁` is positive with `z₁ ≤ C` and `|z₁'| ≤ C r` on `(0, 1]`; Z2
     `exists_eqOn_smul_of_bounded` gives `z₁ = c z_reg` with `c ≠ 0`, so `y = λ z₁`. The flux
     `F = p z₁'` has `F' = 2 w⁴ r z₁ > 0` (Z4 `hasDerivAt_flux`) and `|F| ≤ C r²` on `(0, 1]`
     (`w < 1`, V5), so `F` is strictly increasing from the limit `0` at `0⁺`: `F > 0`, hence
     `z₁' > 0` and `z₁` is increasing. For `s ≥ 1`, `w(s) ≥ c` (V12) and `z₁(s) ≥ z₁(1)`, so
     `F' ≥ κ := 2c⁴ z₁(1) > 0` and `F(s) ≥ κ(s − 1)`; then `z₁' = F/(w² s) ≥ κ(s − 1)/s ≥ κ/2`
     for `s ≥ 2`, and `z₁(s) ≥ z₁(2) + κ(s − 2)/2 → ∞`.
  5. *Conclusion.* `y = λ z₁` is bounded at `∞`, so `λ = 0` by step 4 and `y = 0`; with step 2,
     `u = (a, 0)`.
- **Audit** (fresh subagent, 16 Dec 2026): ready with glue fixes. The Z2 bridge and the Z4 flux
  lemma become public (`isModeZeroSolution_of_isModeSolution`,
  `IsVortexProfile.hasDerivAt_flux_of_isModeZeroSolution`); there is no
  `IsModeZeroSolution.const_mul`, so the rescaling `z₂/b` is written inline.
- **Size:** 357 lines (three public theorems, three private helpers).
- **Mathlib:** `IsOpen.exists_is_const_of_deriv_eq_zero`, `monotoneOn_of_deriv_nonneg`,
  `strictMonoOn_of_deriv_pos`, `Asymptotics.IsBigO.bound`
- **Status:** proved (16 Dec 2026), axioms std · **Risk:** low

---

## Chapter T — Mode `k = 1` (layer 5, `Proof/ModeOne/`, paper §3)

### T1 — Translation solution
- **Lean:** `GLSolvability.translationSol`, `translationSolDeriv` (definitions);
  `translationSol_apply_zero/one`, `translationSolDeriv_apply_zero/one`,
  `IsVortexProfile.isModeSolution_translationSol`, `IsVortexProfile.translationSol_apply_one_neg`,
  `IsVortexProfile.exists_translationSol_origin`, `IsVortexProfile.exists_translationSol_infinity`,
  `IsVortexProfile.exists_norm_translationSol_le` · `Proof/ModeOne/Translation.lean`
- **Statement:** `z₁₁ = (1/r, −w'/w)` solves (3.9). It is `(r⁻¹, −r⁻¹ + O(r))` at `0` and
  `(r⁻¹, −r⁻³ + O(r⁻⁵))` at `∞`, with derivatives.
- **Uses:** V12, F4, K1
- **Design** (autonomous, 14 Dec 2026). `z₁₁` and its derivative are explicit definitions;
  (3.9) is `IsModeSolution w 1 1 (Ioi 0) 0` (type 1: `ModeType.one.sign = 1` by `rfl`). V12
  already carries the asymptotics of `β = w'/w` and `β'` (it used V8, V9), so the Uses shrink to
  V12, F4 and K1. Added: the sign facts `z₂ < 0 < −z₂ < z₁` (V12 `logDeriv_pos`,
  `logDeriv_lt_inv`) and the global envelopes `|z| ≤ C/r`, `|z'| ≤ C/r²`, which T4, T5
  and T8 use.
- **Proof.**
  1. The `apply` lemmas: `rfl`/`simp [translationSol]` (as F4's `modeCoupling_apply`).
  2. *Derivatives.* `z₁ = r⁻¹` has derivative `−(r²)⁻¹` (`hasDerivAt_inv`). `β` is smooth on
     `(0, ∞)` (V12 `contDiffOn_logDeriv`), so `HasDerivAt β (deriv β r) r` and
     `HasDerivAt (deriv β) (deriv (deriv β) r) r`; with `β' = 1/r² − β/r − (1 − w²) − β²`
     (V12 `deriv_logDeriv_eq`, valid on the open set `Ioi 0`, so `deriv β` agrees with this
     formula near `r`: `Filter.EventuallyEq.deriv_eq`) and `w' = βw` (`w > 0`),
     `β'' = −β'/r + β/r² − 2/r³ + 2w²β − 2ββ'`. Assemble the pair with
     `hasDerivAt_euclidean_pair` (F4) or `EuclideanSpace`'s `hasDerivAt_pi`-style lemma used in K1.
  3. *The equation.* With `M_{1,1}(m)v = (v₁ + 2v₂, 2v₁ + (1 + 2m)v₂)` (F4 `modeCoupling_apply`),
     `m = w²r²`: component 1 is `2/r³ − (1/r + 2β)/r² − (1/r − 2β)/r² = 0`; component 2 is
     `−β'' − (1/r + 2β)β' − (2/r − (1 + 2w²r²)β)/r² = 0` after substituting `β''` from step 2
     (`field_simp; ring`). Compare with `ext i; fin_cases i`.
  4. *Signs.* `z₂ = −β < 0` and `−z₂ = β < 1/r = z₁` (V12).
  5. *Origin.* V12 `exists_logDeriv_bounds` (on `(0, 1]`): `|β − 1/r| ≤ Cr`, `|β' + 1/r²| ≤ C`;
     rewrite `1/r = r⁻¹`.
  6. *Infinity.* V12 `exists_sharp_infinity`: `|β − 1/r³| ≤ C/r⁵`, `|β' + 3/r⁴| ≤ C/r⁶`.
  7. *Envelopes.* `‖v‖ ≤ |v₀| + |v₁|` (`EuclideanSpace.norm_eq`, `Real.sqrt_le_left`-type bound,
     or `norm_le_of_forall` style via `PiLp.norm_eq_of_L2`). On `(0, 1]`: `|z₂| ≤ 1/r` (step 4) so
     `‖z‖ ≤ 2/r`; `|z₂'| ≤ 1/r² + C ≤ (1 + C)/r²`. On `[1, ∞)`: `|z₂| ≤ C/r³ ≤ C/r`,
     `|z₂'| ≤ C/r⁴ ≤ C/r²` (V12 `exists_logDeriv_bounds`). Take the maximum of the constants.
- **Audit** (fresh subagent, 14 Dec 2026): verdict *ready*; all statements true and
  machine-checked in scratch (std axioms); enough for T3–T8 (T4's `z₁₁ ≠ 0` is
  `translationSol_apply_zero`; T8's bounds on `(0, 1/2]` come from the envelopes).
- **Audit notes.** Step 2 needs no formula for `β''`: prove `deriv β =ᶠ[𝓝 r] F` with
  `F s = 1/s² − β s/s − (1 − w s²) − β s²` (V12 `deriv_logDeriv_eq` on `Ioi 0`), build
  `HasDerivAt F`, then `congr_of_eventuallyEq`, `congr_deriv`, `ext i; fin_cases i; simp
  [modeCoupling_apply, …]; field_simp; ring` (`β'` cancels). For F7: write `ζ` as
  `!₂[r⁻¹, -(deriv w r / w r)]`, the body of `translationSol`, so T9 matches it by `rfl`.
- **Size:** about 150 lines.
- **Mathlib:** `hasDerivAt_inv`, `ContDiffOn.contDiffAt`, `ContDiffAt.differentiableAt`,
  `Filter.EventuallyEq.deriv_eq`, `EuclideanSpace.norm_eq`
- **Status:** proved (14 Dec 2026), axioms std · **Risk:** low

### T2 — Paper Lemma 3.5: origin basis
- **Lean:** `GLSolvability.IsVortexProfile.exists_modeOne_origin_basis` ·
  `Proof/ModeOne/Origin.lean`, with `Proof/ModeSystem/OriginGreen.lean`, `OriginGauge.lean` (general
  `k`, namespace `GLSolvability.OriginEuler`) and `Proof/ModeOne/OriginWeights.lean`,
  `OriginColumn.lean` (namespace `GLSolvability.ModeOneOrigin`)
- **Statement:** As printed in (3.12), together with derivative bounds.
- **Uses:** K3, M2, K1, V8, V12
- **Proof:** Volterra perturbation (M2) of the Euler basis (K3).
- **Design** (autonomous, 14 Dec 2026). One theorem: four solutions `u i` of (3.9)
  (`IsModeSolution w 1 1 (Ioi 0) 0`) with, on some `(0, δ]`, `δ ≤ 1/2`,
  `‖u i − eulerBasis 1 i‖ ≤ C · env_i` and `‖u' i − eulerBasisDeriv 1 i‖ ≤ C · env'_i`, where
  `env = (r, r|log r|, r³, r⁻¹)` and `env' = (1, |log r|, r², r⁻²)` ((3.12) and its derivative);
  plus independence (in the form K1's `exists_eqOn_sum_of_isModeSolution` takes) and the span, for
  T4 and T5.
- **Proof** (suggested route; the auditor may choose another).
  1. *Perturbed Euler system.* With `β = w'/w`, (3.9) is
     `φ'' + (3/r) φ' − r⁻² M₀ φ = B(r)(φ, φ')`, `B(r)(φ, φ') = −(2β − 2/r) φ' + 2w²(0, φ₂)`
     (`modeCoupling_apply`; `M₀ = eulerCoupling 1`); V8 `exists_origin_bounds`:
     `|2β − 2/r| ≤ C r` and `2w² ≤ C r²` on `(0, ρ)`.
  2. *First-order form.* `y = (φ, φ') ∈ ℝ² × ℝ²`; Euler fundamental matrix `Φ(r)` from the columns
     `(eulerBasis 1 i, eulerBasisDeriv 1 i)` (M18 `columnsCLM`, `continuousOn_inverse`; K3
     `isEulerSolution_eulerBasis`, `linearIndependent_eulerBasis`).
  3. *Column `i`.* Solve `y = Φ e_i + VoC(B y)` on `I = (0, δ]` (M18 `variationOfConstants`,
     `splitKernel`) with the projection `P` integrating from `0` the coefficients of columns that
     are smaller than column `i` at `0` and from `δ` those that are larger; weight `ω = env_i`
     (per-component envelopes by conjugating with a diagonal `D(r)`, as M18's docstring says). The
     kernel bound `∫ ‖K(r, s)‖ ω(s) ds ≤ ω(r)/2` holds for `δ` small because `B` gains `r²` relative
     to the Euler scaling (`|2β − 2/r| · r ≤ C r²`, `2w² r² ≤ C r⁴`); the only resonance (column
     `r⁻³e₊` at the second level, `(α²/4) r log r`) lies inside `O(r⁻¹)` (Decision 4). M2
     `exists_eq_add_integral`, `continuousOn_of_eq_add_integral`, and M18
     `hasDerivAt_of_eq_add_integral_splitKernel` give a solution on `(0, δ)` with
     `|y − Φ e_i| ≤ C env_i` componentwise (re-insert the bound once to get the stated envelope).
  4. *Global solutions.* K1 `exists_isModeSolution_extend` from `(0, δ)` to `(0, ∞)`.
  5. *Independence and span.* The leading terms `eulerBasis 1 i` dominate their remainders as
     `r → 0`: if `∑ c_i u_i = 0`, multiply by `r³` (then `r` with the `e₋` component,
     `r / log r`, `r⁻¹`) and let `r → 0` to get `c₃ = 0`, `c₀ = 0`, `c₁ = 0`, `c₂ = 0` in turn
     (projecting on `e₊ = (1, 1)` and `e₋ = (1, −1)`). Span: K1
     `exists_eqOn_sum_of_isModeSolution`.
- **Audit** (fresh subagent, 15 Dec 2026; cut off by the quota once, then resumed): true exactly as
  written and proved in scratch (2,034 lines in five files, standard axioms). Adequate for T4–T8.
  **Route changed:** not M18's first-order system but the gauge `g = α r / w`, which removes the
  first-order perturbation exactly (by the equation for `w''`); in `ψ = p(1,1) + q(1,−1)`,
  `p'' + 3p'/r − (k²+2k)p/r² = (2w²−1)p − w²q` and `q'' + 3q'/r − (k²−2k)q/r² = −w²p + (2w²−1)q`
  for every `k`, and each column is a fixed point of two explicit Green operators near `0`
  (as in T3). M18 is not used. The Green and gauge files are generic in `k` (and the Green file in
  `w`), so H1 reuses them.
- **Size:** about 2,000 lines in five files.
- **Status:** proved (15 Dec 2026), axioms std · **Risk:** high

### T3 — Paper Lemma 3.6: infinity basis (corrected)
- **Lean:** `GLSolvability.IsVortexProfile.exists_modeOne_infinity_basis` ·
  `Proof/ModeOne/Infinity.lean`, with the support files
  `Proof/ModeOne/Infinity{Green,Weights,Column,Algebraic,Exponential}.lean`
  (namespace `GLSolvability.ModeOneInfinity`)
- **Statement:** The decaying columns are `(r⁻¹ + O(r⁻³), −r⁻³ + O(r⁻⁵))` (namely `z₁₁`) and
  `r^{−5/2}e^{−√2r}(1 + O(r⁻¹)), r^{−1/2}e^{−√2r}(1 + O(r⁻¹))`. The growing columns are
  **`(r + O(r⁻¹ log r), −r⁻¹ + O(r⁻³ log r))`** (corrected) and the exponentially growing column.
  All come with derivative bounds.
- **Uses:** T1, M2, K1, V12
- **Proof:** Substituting `(r, −r⁻¹)` leaves the residual `4r⁻³ + O(r⁻⁵)` in the first equation.
  Since `r⁻¹` lies in the kernel of the Euler operator `E = ∂² + r⁻¹∂ − r⁻²` and
  `E[r⁻¹ log r] = −2r⁻³`, the correction is `2r⁻¹ log r`, not `O(r⁻¹)` (erratum E-1, approved
  12 Dec 2026; derivation in `ERRATA_AND_DEVIATIONS.md`). Proposition 3.4 uses only the envelopes
  `O(r)` and `O(r⁻¹)`, which are unaffected.
- **Design** (autonomous, 15 Dec 2026). One theorem: four global solutions of (3.9)
  (`IsModeSolution w 1 1 (Ioi 0) 0`), column `0` exactly T1's `translationSol`, and for `r ≥ R₀`
  componentwise bounds (the two components of the exponential columns have different envelopes,
  so a norm bound would lose the first): column 1 as corrected by E-1; columns 2 and 3 with
  leading terms `(r^{−5/2}, r^{−1/2}) e^{±√2 r}`, relative errors `O(r⁻¹)`, and derivatives
  `±√2 ×` the leading terms with the same relative errors. Plus independence and span (for T4, T5).
- **Proof** (suggested route; the auditor may choose another).
  1. *Equations.* With `β = w'/w` and `1 − w² = r⁻² + O(r⁻⁴)`, `β = r⁻³ + O(r⁻⁵)` (V9/V12
     `exists_sharp_infinity`): (3.9) reads
     `φ₁'' + (1/r + 2β) φ₁' − r⁻² φ₁ − 2r⁻² φ₂ = 0`,
     `φ₂'' + (1/r + 2β) φ₂' − 2r⁻² φ₁ − (r⁻² + 2w²) φ₂ = 0`.
  2. *Column 1 (algebraic growth).* Ansatz `φ = (r + 2r⁻¹ log r, −r⁻¹) + ρ` with a remainder solving
     a Volterra equation on `[R₀, ∞)` (integrated from `∞` for the decaying directions and from
     `R₀` for the growing ones; M18 `variationOfConstants` with the fundamental matrix of the
     decoupled model `(E, ∂² + r⁻¹∂ − 2)`), weight `r⁻¹ log r` / `r⁻³ log r`. The residual of the
     ansatz is `O(r⁻³ log r)` in the first equation and `O(r⁻³ log r)` in the second.
  3. *Columns 2, 3 (exponential).* Liouville–Green as in Z3 (`φ₂ = y/(w√r)`-type substitution or
     `r^{−1/2} e^{±√2 r} v`); `φ₁` from the first equation by variation of constants against
     the Euler kernel (`φ₁ ≈ r⁻² φ₂`). The decaying column is integrated from `∞`; the growing one
     from `R₀` (or obtained by reduction of order from the decaying one, via the Lagrange pairing
     K4).
  4. *Global solutions, independence, span.* K1 `exists_isModeSolution_extend` from `(R₀, ∞)` to
     `(0, ∞)`; independence from the growth rates at `∞` (divide by `e^{√2 r} r^{−1/2}`, then by
     `r`, `e^{−√2 r}`…); span by K1 `exists_eqOn_sum_of_isModeSolution`.
- **Audit** (fresh subagent, 15 Dec 2026): true exactly as written and proved in scratch (about
  2,800 lines in six files, standard axioms; `R₀ = 9 + 100 Cs` with `Cs` from V12). Adequate for
  T4–T8 (T4 can reuse the growth argument of the independence proof). The proof uses neither M18
  nor V9, so Uses is now T1, M2, K1, V12. Route: a generic column theorem (`exists_column`: Volterra
  fixed point on `(R, ∞)` for the transformed system, Euler Green operator for the first component,
  exponential Green operator for the second, weights rescaled by `8` or `1/8`), six weighted Green
  bounds, and explicit ansätze. Column 1 needs an extra `−r⁻³` in the second component:
  `p = r + 2r⁻¹ log r`, `q = −r⁻¹ − 2r⁻³ log r − r⁻³`, with residuals `O(r⁻⁵ log r)` (exact
  identities `resid₁_alg`, `resid₂_alg`). Columns 2 and 3 are one lemma with `c² = 2`. The growing
  integrals need `R ≥ 7`. Independence by growth at `∞` (`c₂`, then `c₁`, `c₀`, `c₃`).
- **Size:** about 2,800 lines in six files.
- **Status:** proved (15 Dec 2026), axioms std · **Risk:** high

### T4 — Paper Lemma 3.3, proved without (A1)
- **Lean:** `GLSolvability.IsVortexProfile.mode_one_kernel`,
  `IsVortexProfile.modeOne_eqOn_zero_of_tendsto_zero`,
  `IsVortexProfile.modeOne_eqOn_zero_of_isBigO_inv_sq` · `Proof/ModeOne/Nondegeneracy.lean`
- **Statement:** Every solution of (3.9) that is `O(r⁻¹)` at `0` and bounded at `∞` is a multiple
  of `z₁₁`. Consequently the regular column `r(1,1)` is unbounded at `∞`, and the decaying
  exponential column is not `O(r⁻¹)` at `0`.
- **Uses:** T1, T2, T3, K5, K1
- **Design** (autonomous, 15 Dec 2026). Type-1 homogeneous solutions `IsModeSolution w 1 1 (Ioi 0) 0
  v v'`; growth conditions as `Asymptotics.IsBigO` (`v =O[𝓝[>] 0] fun r ↦ r⁻¹`,
  `v =O[atTop] fun _ ↦ 1`); conclusion `v = a • translationSol w` and `v' = a • translationSolDeriv
  w` on `Ioi 0`. The two consequences are stated generally, for T5 to apply to its columns: a
  solution tending to `0` at `0⁺` and bounded at `∞` is zero (the regular column); a solution
  `O(r⁻¹)` at `0` and `O(r⁻²)` at `∞` is zero (the decaying exponential column, which is
  `O(r^{-1/2}e^{-√2 r})`). Only T5 uses T4.
- **Proof** (suggested route).
  1. *At `0`* (T2's basis `u`): if `∑ cᵢ uᵢ = O(r⁻¹)` at `0`, then `c₃ = 0` (multiply by `r³`;
     `eulerBasis 1 3 = r⁻³(1,1)`) and then `c₁ = 0` (multiply by `r / |log r|`; `eulerBasis 1 1 =
     r⁻¹ log r (1,−1)`), the other columns being `O(r⁻¹)`. So every solution `O(r⁻¹)` at `0` is
     `c₀u₀ + c₂u₂`. `z₁₁` is `O(r⁻¹)` at `0` (T1 `exists_translationSol_origin`) with `z₁₁ r 0 =
     r⁻¹`, so `z₁₁ = e₀u₀ + e₂u₂` with `e₀ ≠ 0` (else `z₁₁ → 0` at `0`). Hence every solution
     `O(r⁻¹)` at `0` is `a z₁₁ + b u₂`.
  2. *At `∞`* (T3's basis `U`, `U 0 = z₁₁`): if `∑ dᵢ Uᵢ` is bounded at `∞`, then `d₂ = 0`
     (`e^{√2 r}` growth) and `d₁ = 0` (growth like `r`). So a bounded solution is `d₀ z₁₁ + d₃U₃`,
     and tends to `0` at `∞` (`z₁₁ = O(r⁻¹)` by `translationSol_apply_zero` and T1
     `exists_translationSol_infinity`; `U₃` decays exponentially).
  3. *Kernel.* By 1, `v = a z₁₁ + b u₂`. `z₁₁` is bounded at `∞`, so `b u₂ = v − a z₁₁` is
     bounded at `∞`. If `b ≠ 0`, `u₂` is bounded at `∞`, hence tends to `0` there (2); it tends to
     `0` at `0⁺` with both components positive near `0` (`u₂ = r(1,1) + O(r³)`), contradicting K5
     `IsModeSolution.false_of_tendsto_zero_of_pos`. So `v = a z₁₁` on `Ioi 0`, and `v' = a z₁₁'`
     by uniqueness of derivatives (`IsModeSolution` gives `HasDerivAt v (v' r) r`, T1
     `isModeSolution_translationSol`).
  4. *Consequences.* With `v = a z₁₁`: if `v → 0` at `0⁺` then `a r⁻¹ → 0`, so `a = 0`; if
     `v = O(r⁻²)` at `∞` then `a r⁻¹ = O(r⁻²)`, so `a = 0`.
- **Audit** (fresh subagent, 15 Dec 2026): ready; the three statements are true as written and
  proved in scratch (561 lines, standard axioms), along the route above. Adequate for T5: K5 and
  (a), (b) give the nonzero exponential coefficient of `z₃₁` and the nonzero `r⁻³` coefficient of
  `z₄₁`. `tendsto_atTop_of_isBigO_one` (a mode-one solution bounded at `∞` tends to `0` there) is
  kept public for T5.
- **Size:** about 560 lines.
- **Status:** proved (15 Dec 2026), axioms std · **Risk:** low

### T5 — Paper Proposition 3.4: matched global basis
- **Lean:** `GLSolvability.IsModeOneBasis` (definition),
  `GLSolvability.IsVortexProfile.mode_one_fundamental_system` · `Proof/ModeOne/Basis.lean`, with
  `BasisWeights.lean`, `BasisColumns.lean` (namespace `GLSolvability.ModeOneBasis`)
- **Statement:** There are independent `z₁₁, z₂₁, z₃₁, z₄₁` with the envelopes (3.10) and matching
  derivative envelopes. `z₂₁` is the logarithmic origin column minus the multiple of `z₃₁` that
  cancels exponential growth.
- **Uses:** T1, T2, T3, T4, K5, K1
- **Design** (autonomous, 15 Dec 2026). The conclusion is a predicate `IsModeOneBasis w z z'`
  (indices `Fin 4`, `z 0 … z 3` for the paper's `z₁₁ … z₄₁`), so that T6–T8 can consume it:
  homogeneous type-1 solutions on `(0, ∞)`, `z 0 = translationSol w`, `z' 0 =
  translationSolDeriv w`, independence, and upper envelopes with one constant `C`: norms on
  `(0, 1/2]` (`r⁻¹`, `r⁻¹|log r|`, `r`, `r⁻³`; derivatives `r⁻²`, `r⁻²|log r|`, `1`, `r⁻⁴`) and
  components on `[1/2, ∞)` (`(r⁻¹, r⁻³)`, `(r, r⁻¹)`, `(r^{-5/2}e^{√2r}, r^{-1/2}e^{√2r})`,
  `(r^{-5/2}e^{-√2r}, r^{-1/2}e^{-√2r})`; derivatives `(r⁻², r⁻⁴)`, `(1, r⁻²)`, and the same
  exponential envelopes). The split at `1/2` serves T8, which estimates on `(0, 1/2]` and
  `[1/2, ∞)`; compactness covers `[1/2, R₀]` here. Only upper envelopes: T6 gets `ω(z₀, z₁) ≠ 0`,
  `ω(z₂, z₃) ≠ 0` from independence (K4 `lagrangePairing_ne_zero`).
- **Proof** (suggested route). T2's basis `u` (on `(0, δ]`), T3's basis `U` (on `[R₀, ∞)`,
  `U 0 = z₁₁`).
  1. *Columns.* `z 0 = z₁₁`, `z 2 = u 2`, `z 3 = U 3`, and `z 1 = u 1 − λ u 2`, where, writing
     `u i = ∑ⱼ dᵢⱼ Uⱼ` (T3 span), `λ = d₁₂ / d₂₂`.
  2. *`d₂₂ ≠ 0`* (T4, K5). `u 2 → 0` at `0⁺` with both components positive near `0`, so K5
     `pos_of_tendsto_nhdsGT_zero` makes both positive on `(0, ∞)`. If `d₂₂ = 0`: if `d₂₁ = 0`,
     `u 2` is bounded at `∞` and T4 `modeOne_eqOn_zero_of_tendsto_zero` gives `u 2 = 0`, false;
     if `d₂₁ ≠ 0`, the components behave like `d₂₁ r` and `−d₂₁ r⁻¹` for large `r`, opposite
     signs, false.
  3. *`z 3` has a nonzero `r⁻³` coefficient* (for independence). Write `U 3 = ∑ eᵢ uᵢ`. `U 3` is
     positive near `∞` and tends to `0` there (T4 `modeOne_tendsto_atTop_of_isBigO_one`), so K5
     `pos_of_tendsto_atTop` makes it positive on `(0, ∞)`. If `e₃ = 0`: if `e₁ = 0`, `U 3` is
     `O(r⁻¹)` at `0` and `O(r⁻²)` at `∞`, and T4 `modeOne_eqOn_zero_of_isBigO_inv_sq` gives
     `U 3 = 0`, false; if `e₁ ≠ 0`, near `0` `U 3 ≈ e₁ r⁻¹ log r (1, −1)`, opposite signs, false.
  4. *Envelopes at `0`* on `(0, δ]` from T2 (every solution is a combination of the `u i`; `z 0`
     by T1 `exists_translationSol_origin`; `z 3 = ∑ eᵢ uᵢ` is `O(r⁻³)`), with
     `1 ≤ |log r| / log 2` on `(0, 1/2]`. *Envelopes at `∞`* on `[R₀, ∞)` from T3: `z 1 =
     ∑ⱼ (d₁ⱼ − λ d₂ⱼ) Uⱼ` has no `U 2` part. *Middle*: on `[δ, 1/2]` and `[1/2, R₀]` the `z i`,
     `z' i` are continuous (`IsModeSolution` gives `HasDerivAt`), so bounded on compacts, and the
     envelope weights are bounded below by positive constants there.
  5. *Independence.* If `∑ cᵢ zᵢ = 0`: the `U 2` coefficient is `c₂ d₂₂`, so `c₂ = 0` (T3
     independence); then the `u 3` coefficient is `c₃ e₃`, so `c₃ = 0`; then the `u 1` coefficient
     is `c₁`, so `c₁ = 0` (T2 independence); then `c₀ z₁₁ = 0` with `z₁₁ r 0 = r⁻¹`, so `c₀ = 0`.
- **Audit** (fresh subagent, 15 Dec 2026): ready; true as written and proved in scratch (about
  1,200 lines in three files, standard axioms); adequate for T6–T8 (the pairings are `O(r²)`,
  `O(r²|log r|)` at `0` and exponentially small at `∞`). Step 5 had a gap (`z₀`'s own `u₃`
  coefficient also enters); fixed by extracting coefficients with `IsBigO` comparisons: `c₂ = 0`
  (T3), then `c₃e₃ = 0` (`r⁻³` against `|log r|/r`), then `c₁ = 0`, then `c₀ = 0`. Steps 2–3 by
  one sign lemma (`f = a g + o(g)`, `f, g > 0` gives `a ≥ 0`). `λ` renamed `μ`.
- **Size:** about 1,200 lines in three files.
- **Status:** proved (15 Dec 2026), axioms std · **Risk:** med

### T6 — Symplectic normalization
- **Lean:** `GLSolvability.IsModeOneBasis.exists_isSymplecticBasis`,
  `IsVortexProfile.exists_modeOne_symplecticBasis` · `Proof/ModeOne/Symplectic.lean`
- **Statement:** The cross pairings `ω(z₁,z₃)` and `ω(z₂,z₃)` vanish (evaluate at `0`), and
  `ω(z₁,z₄)` and `ω(z₂,z₄)` vanish (evaluate at `∞`). After rescaling `z₂₁` and `z₄₁`,
  `ω(z₁,z₂) = ω(z₃,z₄) = −1`, with `z₁₁` unchanged.
- **Uses:** T5, K4, V12
- **Design** (autonomous, 15 Dec 2026). Stated for any `IsModeOneBasis` (T5's predicate): there is
  a rescaled `y` that is still `IsModeOneBasis` and `IsSymplecticBasis w y y' 1` (K4; at `r₀ = 1`,
  constancy propagates it). Own file (`Basis.lean` holds T5).
- **Proof.** In `Fin 4` indexing: `ω(z₀, z₂)`, `ω(z₁, z₂)` tend to `0` at `0⁺` (`p = w² r ≤ K r³`
  near `0`, V12; envelopes at `0`: `r³ (r⁻¹·1 + r⁻²·r) = O(r²)` and `r³ |log r| r⁻¹ … = O(r²
  |log r|)`); `ω(z₀, z₃)`, `ω(z₁, z₃)` tend to `0` at `∞` (`p ≤ r` since `w ≤ 1`; `z₃` decays
  exponentially, `z₀`, `z₁` grow at most like `r`). K4 `lagrangePairing_eq_of_tendsto` turns the
  limits into values at `1`; K4 `lagrangePairing_ne_zero` (independence) gives `ω(z₀, z₁) ≠ 0`,
  `ω(z₂, z₃) ≠ 0`; K4 `isSymplecticBasis_smul` with `c₁ = −ω(z₀, z₁)⁻¹`, `c₃ = −ω(z₂, z₃)⁻¹`.
  The rescaled family keeps `z₀`, the envelopes (constant `C·max(1, |c₁|, |c₃|)`) and
  independence (`c₁, c₃ ≠ 0`).
- **Audit** (fresh subagent, 15 Dec 2026): ready; true as written and proved in scratch
  (287 lines, standard axioms; the corollary inherits T5). Pairings at `0` are `O(r)` on
  `(0, 1/2]` (`w ≤ K min r 1`, `Real.abs_log_mul_self_lt`); at `∞` `O(r² e^{−√2 r})`. The rescaled
  family keeps the predicate with constant `(1 + |c₁| + |c₃|) C`. Uses V12 (`exists_bound_min`).
- **Size:** about 250 lines.
- **Status:** proved (15 Dec 2026), axioms std · **Risk:** low

### T7 — Paper Proposition 3.8: representation formula
- **Lean:** `GLSolvability.modeOneCoeff` (definition), `IsModeOneBasis.integrableOn_Ioc_modeOne`,
  `IsModeOneBasis.integrableOn_Ioi_modeOne_three`, `IsModeOneBasis.hasDerivAt_modeOneCoeff`,
  `IsVortexProfile.mode_one_representation` · `Proof/ModeOne/Representation.lean`
- **Uses:** T5, K4, K1, V12
- **Design** (autonomous, 15 Dec 2026). K4 already gives Proposition 3.8 (variation of
  parameters for any antiderivatives `aᵢ' = p f·zᵢ`, `p = w² r`, and completeness). T7 fixes the
  antiderivatives of (3.17): `modeOneCoeff w z f i r = ∫_{(0,r]} p f·zᵢ` for `i = 0, 1, 2` and
  `−∫_{(r,∞)} p f·z₃` (in K4's `variationOfParameters z a = a₁z₀ − a₀z₁ + a₃z₂ − a₂z₃` this is
  exactly (3.17)), and proves they are antiderivatives on `(0, ∞)` for a continuous forcing with
  `‖f‖ ≤ A/r` on `(0, 2]` and `‖f‖ ≤ A` on `[2, ∞)` (G4's bounds, abstracted as in Z6). The
  symplectic hypothesis is needed only for `mode_one_representation`.
- **Proof.** Integrability near `0` of `p f·zᵢ` for `i = 0, 1, 2`: `p ≤ K r³` (V12), so the
  integrands are `O(r)`, `O(r|log r|)`, `O(r³)` by the envelopes at `0`. Integrability on
  `(r, ∞)` of `p f·z₃`: `p ≤ r` (`w ≤ 1`), `|f| ≤ A` and `z₃ = O(r^{-1/2}e^{-√2r})`. Continuity of
  the integrands on `(0, ∞)` (`IsModeSolution` gives continuity of `zᵢ`; `w` is continuous).
  Then FTC: `integral_Ioc` as `∫_0^r` (`intervalIntegral.integral_hasDerivAt_right` with
  `IntervalIntegrable` and `ContinuousAt`), and `∫_{(r,∞)} = ∫_{(1,∞)} + ∫_r^1`. Finally K4
  `isModeSolution_variationOfParameters` with `I = Ioi 0`, `r₀ = 1`.
- **Audit** (fresh subagent, 15 Dec 2026): ready; true as written and proved in scratch
  (256 lines, standard axioms). Added for T8: `integrableOn_Ioc_modeOne` (`i ≠ 3`, on `(0, r]`) and
  `integrableOn_Ioi_modeOne_three` (on `(r, ∞)`). T7 assumes `‖f‖ ≤ A` on `[2, ∞)`, T8 the finer
  componentwise bounds; T9 converts (`‖f‖ ≤ (5/4)A`).
- **Size:** about 250 lines.
- **Status:** proved (15 Dec 2026), axioms std · **Risk:** low

### T8 — Estimates (3.17)–(3.19) and Remark 3.9
- **Lean:** `GLSolvability.IsModeOneBasis.exists_modeOne_estimates` ·
  `Proof/ModeOne/Estimates.lean` (weight integrals in `Proof/ModeOne/EstimateBounds.lean`)
- **Statement:** The solution (3.17) satisfies `|u| ≤ CHr|log r|` on `(0,1/2]`. If
  `∫ p h̃·z₁₁ = 0`, then `|u| ≤ CH` on `[1/2,∞)`; otherwise `|u₁| ≤ CHr` and `|u₂| ≤ CH` there.
  Only the upper envelopes from T5 are needed.
- **Uses:** T5, T7, K4, V5, V6, V8
- **Design** (autonomous, 15 Dec 2026). Abstract forcing `f` (as in Z6): continuous on `(0, ∞)`,
  `‖f‖ ≤ A/r` on `(0, 2]`, `|f₁| ≤ A/r²` and `|f₂| ≤ A` on `[2, ∞)` (G4's pointwise bounds for
  `A = C‖h‖_**`; T9 supplies them). `u = variationOfParameters z (modeOneCoeff w z f)` (T7); the
  orthogonality condition is `∫_{(0,∞)} w² s f·z₀ = 0` (F7 turns `⟨h, ∂₂W⟩ = 0` into it). One
  constant `C` from the basis. No symplectic hypothesis is needed.
- **Proof** (paper's "directly verified"). `p = w² r ≤ K r³` near `0` (V12) and `p ≤ r` (`w ≤ 1`).
  On `(0, 1/2]`: `|a₁ z₀| ≤ (∫₀ʳ s|log s|) C/r`, `|a₀ z₁| ≤ (∫₀ʳ s) C|log r|/r`, `|a₃ z₂| ≤
  (∫ᵣ^{1/2} s⁻¹ + const) C r`, `|a₂ z₃| ≤ (∫₀ʳ s³) C/r³`, each `≤ C A r|log r|` (with
  `1 ≤ |log r|/log 2`). On `[1/2, ∞)`: `|p f·z₁| ≤ 2CA` gives `|a₁| ≤ CA r` against
  `z₀ = (O(r⁻¹), O(r⁻³))`; `|p f·z₀| ≤ 2CA/s²` gives `|a₀| ≤ CA` against `z₁ = (O(r), O(r⁻¹))`,
  and under orthogonality `a₀ = −∫ᵣ^∞`, `|a₀| ≤ CA/r`; `|a₃| ≤ CA r^{1/2}e^{−√2r}` against
  `z₂ = O(r^{-1/2}e^{√2r})`; `|a₂| ≤ CA r^{1/2}e^{√2r}` (`∫₂ʳ s^{1/2}e^{√2s} ≤ C r^{1/2}e^{√2r}`)
  against `z₃ = O(r^{-1/2}e^{−√2r})`. The integrals over `(0, 2]` are bounded by the `(0, 1/2]`
  and `[1/2, 2]` cases.
- **Audit** (fresh subagent, 15 Dec 2026): ready; true as written and proved in scratch (872 lines
  in two files, standard axioms; `C = C₀²(20K + 7000)`). The orthogonality integrand is integrable
  (`O(s)` near `0`, `O(s⁻²)` at `∞`); on `[1/2, 2]`, `‖f‖ ≤ A/r` gives the componentwise bounds;
  upper bounds use integrable majorants only. From `IsModeOneBasis` it uses the `IsModeSolution`
  clause (continuity of `z 0`, `z 3`) and the envelopes on `z`, nothing else. Adequate for T9–T11.
  Uses corrected to T5, T7, K4, V5, V6, V8 (V12 and G4 are T9's).
- **Size:** about 870 lines in two files.
- **Status:** proved (15 Dec 2026), axioms std · **Risk:** med

### T9 — Paper Proposition 3.1 (type 1)
- **Lean:** `GLSolvability.mode_one_type_one_solvability` · `Proof/ModeOne/TypeOne.lean`
- **Uses:** T6, T7, T8, F2, F4, F7, E5, G4, K2
- **Design** (autonomous, 15 Dec 2026). Z7's form (Theorem A's shape for one piece): `C : ℝ≥0`;
  for locally Hölder `h` with `‖h‖_** < ⊤`, `IsSingleMode (psi w h) 1 .one (Ioi 0)` (F2; the form
  F6 gives for `h¹₁`) and `∫ ⟪h, ∂₂W⟫ = 0` (as in `SatisfiesOrthogonality`, `j = 1`), there is
  `φ ∈ C²(ℝ²)` with `Lφ = h` everywhere and `‖φ‖_* ≤ C‖h‖_**`.
- **Proof** (as Z7).
  1. *Forcing.* `v r` from `IsSingleMode`; `v r = modeCoeff (psi w h) 1 .one r` (F2
     `modeCoeff_modeProfile`), continuous on `(0, ∞)` (F2 `continuousOn_angularMode` /
     `modeCoeff_eq_angularMode`). G4: `|psi| ≤ CH/r` on `(0, 2]`, `|Re psi| ≤ H r⁻²`,
     `|Im psi| ≤ H` on `[2, ∞)`; the coefficients are means against `cos θ`, `sin θ`, so the same
     bounds hold for `v` with a factor `2`; `A = C' H`. (`‖f‖ ≤ A` on `[2, ∞)` for T7 follows.)
  2. *Orthogonality.* F7 `integral_inner_fderiv_vortex_one_eq` turns `∫⟪h, ∂₂W⟫ = 0` into
     `∫_{(0,∞)} w² r (v₀ r⁻¹ − v₁ w'/w) = 0`, which is `∫ w² r ⟪v, z 0⟫ = 0` with
     `z 0 = translationSol w` (T5).
  3. *ODE solution.* T6 `exists_modeOne_symplecticBasis`; T7 `mode_one_representation` gives
     `u = variationOfParameters z (modeOneCoeff w z v)` solving `IsModeSolution w 1 1 (Ioi 0) v u
     u'`; T8 with orthogonality: `|u| ≤ C A r|log r| ≤ C A` on `(0, 1/2]`, `|u| ≤ C A` on
     `[1/2, ∞)`.
  4. *Lift.* `φ(r e^{iθ}) = iW · modeProfile 1 .one (u r) θ` (F4's lift, as Z7 uses
     `Fourier.Lift`): `C²` off `0`, `Lφ = h` off `0` (F4), `psi w φ = modeProfile 1 .one (u r) θ`.
  5. *Origin.* `φ` is bounded near `0`, so E5 `linearizedOp_removable_origin_of_locallyHolder`
     gives `φ ∈ C²(ℝ²)` after redefining `φ(0)`, with `Lφ = h` on `ℝ²`.
  6. *Norm.* `|psi w φ| ≤ |u₀| + |u₁|`; G4 `normStar_le_of_bounds` with `B = C A / log² 2`.
- **Audit** (fresh subagent, 15 Dec 2026): ready; true as written and proved in scratch (383
  lines, standard axioms), through one core for both types,
  `IsVortexProfile.exists_modeOne_solution` (solution with `|ψ| ≤ C‖h‖_**` near `0`, Theorem B's
  bounds at `∞`, and `|ψ| ≤ C‖h‖_**` everywhere under F7's pairing condition), so that T10 and T11
  are about 50 lines each. Coefficients are read off at `θ = 0`, `π/2` (as Z7). T7's single `A` is
  met with `2A`. Adequate for X1 (every hypothesis has an existing lemma for F6's pieces).
- **Size:** about 380 lines.
- **Status:** proved (15 Dec 2026), axioms std · **Risk:** low

### T10 — Paper Corollary 3.2 (type 2)
- **Lean:** `GLSolvability.mode_one_type_two_solvability` · `Proof/ModeOne/TypeTwo.lean`
- **Uses:** T9, F7
- **Design** (autonomous, 15 Dec 2026). As T9 with `IsSingleMode (psi w h) 1 .two (Ioi 0)` and
  `∫ ⟪h, ∂₁W⟫ = 0` (`j = 0`). Imports T9 to reuse its helpers (made public there if needed).
- **Proof.** The type-2 system for `(u, f)` is the type-1 system for `(J u, J f)`,
  `J(v₁, v₂) = (v₁, −v₂)` (K2 `isModeSolution_neg_iff`, `isModeSolution_two_iff`); F7
  `integral_inner_fderiv_vortex_zero_eq` gives `−π ∫ w² r (v₀ r⁻¹ + v₁ w'/w) = 0`, i.e.
  `∫ w² r ⟪J v, z 0⟫ = 0`. Solve for `J v` as in T9 steps 3–6, lift with type `2` and `u = J ũ`;
  `J` is an isometry (`norm_signFlip`, `abs_signFlip_apply`).
- **Audit** (fresh subagent, 15 Dec 2026, with T9): ready; proved in scratch (about 50 lines) from
  T9's core `exists_modeOne_solution`; standard axioms.
- **Size:** about 50 lines.
- **Status:** proved (15 Dec 2026), axioms std · **Risk:** low

### T11 — Paper Remark 3.9 (no orthogonality, both types)
- **Lean:** `GLSolvability.mode_one_without_orthogonality` · `Proof/ModeOne/NoOrthogonality.lean`
- **Statement:** A solution `φ ∈ C²(ℝ²)` exists with `sup_{0<r≤2}|ψ| ≤ CH`, `|ψ₁| ≤ CHr` and
  `|ψ₂| ≤ CH` on `r ≥ 2`.
- **Uses:** T9
- **Design** (autonomous, 15 Dec 2026). Both types in one statement (`l : ModeType`), with the
  bounds in Theorem B's exact form (`⨆ (x) (_ : 0 < ‖x‖ ∧ ‖x‖ ≤ 2), ‖psi w φ x‖ₑ ≤ C * ‖h‖_**`,
  `‖Re psi‖ₑ ≤ C * ‖x‖ₑ * ‖h‖_**`, `‖Im psi‖ₑ ≤ C * ‖h‖_**` for `‖x‖ ≥ 2`), so that X3 adds the
  pieces. No orthogonality hypothesis.
- **Proof.** As T9 (type 1) and T10 (type 2), using T8's bounds without orthogonality:
  `|u| ≤ C A` on `(0, 1/2]`; `|u₀| ≤ C A r`, `|u₁| ≤ C A` on `[1/2, ∞)` (so `|u| ≤ 3 C A` on
  `[1/2, 2]`).
- **Audit** (fresh subagent, 15 Dec 2026, with T9): ready; proved in scratch (about 50 lines) from
  T9's core `exists_modeOne_solution`; standard axioms.
- **Size:** about 50 lines.
- **Status:** proved (15 Dec 2026), axioms std · **Risk:** low

---

## Chapter H — Modes `k ≥ 2` (layer 5, `Proof/HigherModes/`, paper §4)

### H1 — Paper Lemma 4.5: origin basis (corrected at `k = 2`)
- **Lean:** `GLSolvability.IsVortexProfile.exists_highMode_origin_basis` ·
  `Proof/HigherModes/Origin.lean`
- **Statement:** As printed in (4.11), with derivative bounds, except that for **`k = 2`** the
  first column is `(r⁻² + O(|log r|), −r⁻² + O(|log r|))`.
- **Uses:** K3, M2, K1, V8, V12, T2
- **Proof:** Write `w = αr + βr³ + …`. From (1.3), `β = −α/8 ≠ 0`, so
  `2w'/w − 2/r = 4(β/α)r + O(r³) = −r/2 + O(r³)`. The resulting forcing `≍ r⁻²` in the `(1,−1)`
  direction meets the indicial root `0` of `λ² + 2λ` when `k = 2` (erratum E-2, approved
  12 Dec 2026; derivation in `ERRATA_AND_DEVIATIONS.md`). For `k ≥ 3` the printed remainders are
  correct. The envelopes of Proposition 4.4 are unaffected.
- **Design** (autonomous, 15 Dec 2026). One theorem for each `k ≥ 2`, type 1
  (`IsModeSolution w k 1 (Ioi 0) 0`; type 2 follows by K2), the exact analogue of T2: four
  solutions with, on `(0, δ]`, `δ ≤ 1/2`, `‖u i − eulerBasis k i‖ ≤ C · env_i` and
  `‖u' i − eulerBasisDeriv k i‖ ≤ C · env'_i`, `env = (r^{2−k} · (|log r| if k = 2 else 1), r^k,
  r^{k+2}, r^{−k})`, `env' = (r^{1−k}, r^{k−1}, r^{k+1}, r^{−k−1})`; plus independence and span
  (for H3, H4).
- **Resonance check** (orchestrator, 15 Dec 2026). With `L₀ = ∂² + (3/r)∂ − r⁻² M_k`, the
  indicial roots are `k, −k−2` on `e₊ = (1, 1)` and `k−2, −k` on `e₋ = (1, −1)`. A column with
  leading exponent `m₀` gets a first correction of exponent `m₀ + 2` from `−(r/2) φ'` (same
  direction) and `m₀ + 4` from `2w² φ₂` (both directions). A logarithm appears only when that
  exponent is a root in the direction concerned: column 1 (`m₀ = −k`, `e₋`) at `k = 2` (E-2, the
  `|log r|`) and at `k = 3` (`r log r` from the `w²` term, inside `O(r^{−1})`); column 4
  (`m₀ = −k−2`) at `k = 2` (`log r`, inside `O(r^{−2})`). Second-level terms gain `r⁴` and are
  inside every envelope.
- **Proof** (suggested route): as for T2 (`node-T2.md`); T2 and H1 should share one
  Levinson-type lemma for the perturbed Euler system near `0` (the auditor of whichever comes first
  should state it for general `k`).
- **Audit** (fresh subagent, 15 Dec 2026): true exactly as written for every `k ≥ 2` and proved in
  scratch (1,335 lines in five files, standard axioms), reusing T2's gauge and fixed-point files
  (`OriginEuler`). One Green operator covers every non-resonant case (`c = a² + 2a`, `A = r^a`,
  weight `s^m` to `r^{m+2}`); the off-leading directions use weights one power more singular
  (`s^{1−k}`, `s^{−k−1}`), which are never resonant; the only log is the real one at `k = 2`,
  column `0` (erratum E-2), by a logarithmic operator. At `k = 3` the `r log r` term is second
  order. Added for H3, D1, D3: `HigherModeOrigin.OriginEnvelopes` and `singular_coeffs_eq_zero`
  (`O(r⁻¹)` at `0` kills the coefficients of columns `0` and `3`). Uses: T2 added, M18 dropped.
- **Size:** about 1,350 lines in five files.
- **Status:** proved (15 Dec 2026), axioms std · **Risk:** high

### H2 — Paper Lemma 4.6: infinity basis
- **Lean:** `GLSolvability.IsVortexProfile.exists_highMode_infinity_basis` ·
  `Proof/HigherModes/Infinity.lean`
- **Statement:** As printed in (4.13), for fixed `k`, with derivative bounds. There is no
  resonance for `k ≥ 2`, since `E_k[r^{k−2}] = (4 − 4k)r^{k−4} ≠ 0`.
- **Uses:** M2, K1, V12, T3
- **Design** (autonomous, 15 Dec 2026). One theorem for each `k ≥ 2`, type 1, the analogue of T3:
  for `r ≥ R₀`, componentwise
  `u 0 = (r^{−k} + O(r^{−k−2}), −k r^{−k−2} + O(r^{−k−4}))`,
  `u 1 = (r^k + O(r^{k−2}), −k r^{k−2} + O(r^{k−4}))`,
  `u 2`, `u 3` with `E = e^{±√2 r}`: `(k r^{−5/2} E + O(r^{−7/2} E), r^{−1/2} E + O(r^{−3/2} E))`;
  derivatives: the derivatives of the leading terms (`−k r^{−k−1}`, `k(k+2) r^{−k−3}`;
  `k r^{k−1}`, `−k(k−2) r^{k−3}`; `±√2 ×` the exponential leading terms) with remainders one
  power of `r` lower (`r^{−k−3}`, `r^{−k−5}`; `r^{k−3}`, `r^{k−5}`; the same relative `O(r⁻¹)`);
  plus independence and span.
- **Resonance check** (orchestrator, 15 Dec 2026). First corrections: `E_k[r^{k−2}] = (4 − 4k)
  r^{k−4}` and `E_k[r^{−k−2}] = (4k + 4) r^{−k−4}` are nonzero. At the second level,
  `E_k[r^{k−4}] = (16 − 8k) r^{k−6}` vanishes at `k = 2`, giving `r^{−2} log r` inside `O(r^{k−2}) =
  O(1)`; `E_k[r^{−k−4}] = (8k + 16) r^{−k−6} ≠ 0`. The coefficients enter through
  `1 − w² = r⁻² + O(r⁻⁴)` and `w'/w = r⁻³ + O(r⁻⁵)` (V12 `exists_sharp_infinity`). The
  exponential columns' leading coefficient `k` comes from `2A = 2k` in (4.14).
- **Proof** (suggested route): as for T3 (`node-T3.md`); T3 and H2 should share the Volterra
  lemmas at `∞` (the auditor of whichever comes first should state them for general `k`).
- **Audit** (fresh subagent, 15 Dec 2026): true exactly as written for every `k ≥ 2`
  (`R₀ = 20(k² + C_s + 1) + 1`), adequate for H3–H8, and proved in scratch (2,977 lines in seven
  files, standard axioms). Findings: the one-term algebraic ansatz is too weak for the derivative
  of the second component; a two-term ansatz `p = r^m + a r^{m−2}`, `q = −k r^{m−2} + b r^{m−4}`
  with `a = (m + k²)/(2(m−1))`, `b = k(2m − 3 − a)` cancels the `r^{m−4}` residual. About 700
  lines duplicate T3's private Green machinery (`layer`, `green`, `exists_fixed_pair`,
  `isModeSolution_of_transformed`); ported as is, with merging left as cleanup. Uses corrected to
  M2, K1, V12, T3 (M18 and V9 unused). A simproc panic from `simp only [← Real.rpow_intCast];
  push_cast` is avoided by explicit rewrites.
- **Size:** about 3,000 lines in seven files.
- **Status:** proved (15 Dec 2026), axioms std · **Risk:** high
- **Cleanup (15 Dec 2026):** the duplicated Green machinery is merged: the layers, nested layers
  and the weighted fixed point for a pair (`exists_fixed_pair`, hypotheses packaged as
  `IsWeightedGreen`) live in `Proof/ModeSystem/GreenLayers.lean`, shared by T2, T3, H1 and H2.

### H3 — Paper Lemma 4.3, proved without (A1)
- **Lean:** `GLSolvability.IsVortexProfile.higher_mode_kernel_trivial`,
  `IsVortexProfile.highMode_bound_origin_of_isBigO`,
  `IsVortexProfile.tendsto_highMode_flux_nhdsGT_zero`,
  `IsVortexProfile.higher_mode_kernel_trivial_of_sq_eq_one` · `Proof/HigherModes/Nondegeneracy.lean`
- **Statement:** For `k ≥ 2`, a solution of (4.9) that is `O(r⁻¹)` at `0` and bounded at `∞` is
  zero.
- **Uses:** H1, H2, K6, K2
- **Design** (autonomous, 15 Dec 2026). As T4: type-1 homogeneous solutions on `(0, ∞)`, growth
  conditions as `Asymptotics.IsBigO` (`v =O[𝓝[>] 0] fun r ↦ r⁻¹`, `v =O[atTop] fun _ ↦ 1`),
  conclusion `v = 0` and `v' = 0` on `Ioi 0`. Type 2 follows by K2's isometric `signFlip`
  (`isModeSolution_neg_iff`), which D5 applies; it is not restated here.
- **Proof.**
  1. *At `0`.* H1's basis `u` spans; `O(r⁻¹)` at `0` kills the coefficients of columns `0` and `3`
     (H1 `HigherModeOrigin.singular_coeffs_eq_zero`, with `OriginEnvelopes` from H1's main
     theorem), so `v = c₁u₁ + c₂u₂` and, by the envelopes with derivatives, `|v| ≤ C r^{k−2}`,
     `|v'| ≤ C r^{k−3}` on `(0, δ]`. (The H1 auditor checked this step in
     about 100 lines of Lean.)
  2. *At `∞`.* H2's basis `U` spans; boundedness kills the coefficients of the growing columns
     `1` and `2` (exponential growth of the second component first, then `r^k`), as in H2's
     independence proof (`HigherModeInfinity.highMode_independent`), so `v = d₀U₀ + d₃U₃` and
     `|v| ≤ C r^{−k}`, `|v'| ≤ C r^{−k−1}` for large `r`.
  3. *Energy.* `p v·v'` with `p = w² r` is `O(r³ r^{2k−5}) = O(r^{2k−2}) → 0` at `0⁺`
     (`w ≤ C r` near `0`) and `O(r · r^{−2k−1}) → 0` at `∞` (`w ≤ 1`); K6
     `eqOn_zero_of_isModeSolution_decay` gives `v = 0` on `Ioi 0`, and `v' = 0` by uniqueness of
     derivatives.
- **Audit** (fresh subagent, 15 Dec 2026): ready; true as written and proved in scratch (554
  lines, standard axioms). Step 2 needs only `|v|, |v'| ≤ B r⁻¹` at `∞` (`e^{−√2 r} ≤ r⁻¹`); it is
  split into per-column scalar lemmas to stay within the heartbeat limit. Added for D1, D3, D5:
  the origin bound `highMode_bound_origin_of_isBigO`, the vanishing flux at `0`
  `tendsto_highMode_flux_nhdsGT_zero`, and both types `higher_mode_kernel_trivial_of_sq_eq_one`
  (K2). Adequate for H4 (contrapositive on a nonzero column).
- **Size:** about 550 lines.
- **Status:** proved (15 Dec 2026), axioms std · **Risk:** low

### H4 — Paper Proposition 4.4: matched global basis
- **Lean:** `GLSolvability.IsHighModeBasis` (definition),
  `GLSolvability.IsVortexProfile.higher_mode_fundamental_system` · `Proof/HigherModes/Basis.lean`
- **Uses:** H1, H2, H3, K5, K1
- **Design** (autonomous, 15 Dec 2026). As T5: the conclusion is a predicate
  `IsHighModeBasis w k z z'` (homogeneous type-1 solutions on `(0, ∞)`, independence, the envelopes
  (4.10) with derivatives: norms on `(0, 1/2]`, components on `[1/2, ∞)`; one constant, depending
  on `k`), for H5–H7 to consume. Powers as `zpow` (`r ^ (-(k : ℤ))`), as in H1; exponential
  envelopes as in T5.
- **Expository point in the paper** (classified by the author, 18 Dec 2026; Part 2 of
  `ERRATA_AND_DEVIATIONS.md`). Proposition 4.4 takes for `z₂,ₖ` the H1 column
  `r^{k−2}(1,−1) + …` and asserts that it is `(O(r^k), O(r^{k−2}))` at `∞` ("the remaining
  behaviour"). That column is determined only up to adding multiples of `z₃,ₖ` (the regular
  column `r^k(1,1) + …`, whose exponential coefficient is nonzero), so the intended choice is the
  one without an exponentially growing component. As for T5's `z₂₁`: subtract the multiple of
  `z₃,ₖ` that cancels it; the envelopes at `0` are unchanged. The statement of the proposition is
  unaffected.
- **Proof** (suggested route; as T5). H1's basis `u` (columns `r^{−k}(1,−1)`, `r^{k−2}(1,−1)`,
  `r^k(1,1)`, `r^{−k−2}(1,1)` plus remainders) and H2's basis `U` (`U 0 = (r^{−k}, −k r^{−k−2})
  + …`, `U 1 = (r^k, −k r^{k−2}) + …`, `U 2`, `U 3` exponential).
  1. *`z 2 = u 2`* has nonzero `U 2` coefficient `d₂₂`: `u 2 → 0` at `0⁺` with positive components
     near `0`, so K5 makes it positive on `(0, ∞)`; if `d₂₂ = 0`, either the `U 1` coefficient is
     nonzero (components `≈ b r^k` and `≈ −b k r^{k−2}`, opposite signs) or `u 2` is bounded, and
     H3 `higher_mode_kernel_trivial` (`u 2 = O(r^k) ⊆ O(r⁻¹)` at `0`) gives `u 2 = 0`; both false.
  2. *`z 3 = U 3`* has nonzero `u 3` coefficient `e₃`: `U 3` is positive near `∞` and tends to
     `0`, so positive on `(0, ∞)` (K5 `pos_of_tendsto_atTop`); if `e₃ = 0`, either `e₀ ≠ 0`
     (`≈ e₀ r^{−k}(1, −1)` near `0`, opposite signs) or `U 3 = O(r^{k−2})` at `0` and bounded,
     so `0` by H3; both false.
  3. *`z 0 = U 0 − (f₃/e₃) U 3`* where `U 0 = ∑ fᵢ uᵢ`: no `u 3` part, so `O(r^{−k})` at `0`.
     *`z 1 = u 1 − (d₁₂/d₂₂) u 2`*: no `U 2` part, so `(O(r^k), O(r^{k−2}))` at `∞`.
  4. *Envelopes* from H1 and H2 near the ends, compactness in between (as T5).
  5. *Independence* by coefficient extraction as in T5's audit: the `U 2` coefficient gives
     `c₂ = 0`; then the `u 3` coefficient `c₃e₃` (`z 0`, `z 1`, `z 2` have none) gives `c₃ = 0`;
     then at `∞` the `U 1` coefficient (only `z 1` has one: `u 1`'s, nonzero since else `u 1` is
     bounded and `O(r^{k−2})` at `0`, so `0` by H3) gives `c₁ = 0`; then `c₀ = 0`.
- **Audit** (fresh subagent, 15 Dec 2026): ready; true as written for every `k ≥ 2`, proved in
  scratch (851 lines in three files, standard axioms): `z 0 = U₀ − ν U₃`, `z 1 = u₁ − μ u₂` (the
  paper's expository point), `z 2 = u₂`, `z 3 = U₃`; at `k = 2` the logarithmic remainder of H1's
  column `0` is `≤ |C| r^{1−k}`. Fix to step 5: independence entirely in the `U` basis (`U₂`, then
  `U₁` with `a₁ = d₁₁ − μ d₂₁ ≠ 0` by H3, then `U₀`, `U₃`). H2's exponential columns need a
  `k`-version of T5's `colExp_atTop`. Import only `ModeOne.BasisWeights` (name clashes with
  `BasisColumns`).
- **Size:** about 850 lines in three files.
- **Status:** proved (15 Dec 2026), axioms std · **Risk:** med

### H5 — Symplectic normalization
- **Lean:** `GLSolvability.IsHighModeBasis.exists_isSymplecticBasis`,
  `IsVortexProfile.exists_highMode_symplecticBasis` · `Proof/HigherModes/Symplectic.lean`
- **Uses:** H4, K4, V12
- **Design** (autonomous, 15 Dec 2026). As T6, for `IsHighModeBasis w k` (`k ≥ 2`): a rescaled
  `y` that is still matched and `IsSymplecticBasis w y y' 1`.
- **Proof** (as T6). Pairings at `0` (`p ≤ K r³`): `ω(z₀, z₂) = O(r³ (r^{−k} r^{k−1} + r^{−k−1}
  r^k)) = O(r²)`, `ω(z₁, z₂) = O(r^{2k})`; at `∞` (`p ≤ r`): `ω(z₀, z₃)`, `ω(z₁, z₃)` are
  `O(r^{k+1} e^{−√2 r})`. K4 `lagrangePairing_eq_of_tendsto`, `lagrangePairing_ne_zero`,
  `isSymplecticBasis_smul`; the rescaled family keeps the predicate with constant
  `(1 + |c₁| + |c₃|) C` and independence.
- **Audit** (fresh subagent, 15 Dec 2026): ready; true as written, proved in scratch (305 lines,
  standard axioms). Pairings: `ω(z₀, z₂) ≤ 2K²C² r²`, `ω(z₁, z₂) ≤ 2K²C² r^{2k}` at `0⁺`,
  `ω(z₀, z₃), ω(z₁, z₃) ≤ 4C² r^{k+1} e^{−√2 r}` at `∞`. Uses every clause of `IsHighModeBasis`
  except `z₃` at `0` and `z₂` at `∞` (the rescaling helper copies the predicate field by field).
- **Size:** about 300 lines.
- **Status:** proved (15 Dec 2026), axioms std · **Risk:** low

### H6 — Paper Proposition 4.8: representation formula
- **Lean:** `GLSolvability.highModeCoeff` (definition), `IsHighModeBasis.integrableOn_Ioc_highMode`,
  `IsHighModeBasis.integrableOn_Ioi_highMode`, `IsHighModeBasis.hasDerivAt_highModeCoeff`,
  `IsVortexProfile.higher_mode_representation` · `Proof/HigherModes/Representation.lean`
- **Uses:** H4, K4, K1, V12
- **Design** (autonomous, 15 Dec 2026). As T7. The coefficients of (4.16) in K4's
  `variationOfParameters z a = a₁z₀ − a₀z₁ + a₃z₂ − a₂z₃`: `a₀ = −∫ᵣ^∞ p f·z₀`, `a₁ = ∫₀ʳ p f·z₁`,
  `a₂ = ∫₀ʳ p f·z₂`, `a₃ = −∫ᵣ^∞ p f·z₃` (`p = w² s`). The forcing has G4's componentwise bounds at
  `∞` (`|f₁| ≤ A/r²`, `|f₂| ≤ A`): with only `‖f‖ ≤ A`, `p f·z₀ ≈ A s^{1−k}` is not integrable at
  `k = 2`.
- **Proof** (as T7). Near `0` (`p ≤ K s³`): `p f·z₁ = O(s^k)`, `p f·z₂ = O(s^{k+2})`. At `∞`
  (`p ≤ s`): `|p f·z₀| ≤ s(A s^{−2} C s^{−k} + A C s^{−k−2}) = 2AC s^{−k−1}`; `p f·z₃` decays
  exponentially. On `[r, 2]` continuity. FTC as in T7; then K4
  `isModeSolution_variationOfParameters` with `I = Ioi 0`, `r₀ = 1`.
- **Audit** (fresh subagent, 15 Dec 2026): ready; true as written for every `k ≥ 2` (at `k = 2`
  the componentwise bound is needed: `|p f·z₀| ≤ 2AC s^{−3}` with it, `≈ AC/s` without), proved
  in scratch (275 lines, standard axioms). Fix applied: `integrableOn_Ioi_highMode` drops the
  unused `‖f‖ ≤ A/r` hypothesis (as T7's `integrableOn_Ioi_modeOne_three`).
- **Size:** about 280 lines.
- **Status:** proved (15 Dec 2026), axioms std · **Risk:** low

### H7 — Estimates (4.16)–(4.18), both types
- **Lean:** `GLSolvability.IsHighModeBasis.exists_highMode_estimates` ·
  `Proof/HigherModes/Estimates.lean`
- **Statement:** For fixed `k ≥ 2`, the solution (4.16) is `C²` on `(0,∞)` and satisfies, on
  `(0,1/2]`, `|u| ≤ C_k H` (`k = 2`), `C H r|log r|` (`k = 3`) and `C_k H r` (`k ≥ 4`). On
  `[1/2,∞)`, `|u| ≤ C_k H`. Type 2 follows via K2.
- **Uses:** H6, H4, K4, T8, V5, V6, V8
- **Design** (autonomous, 15 Dec 2026). As T8: abstract forcing with G4's bounds, `u =
  variationOfParameters z (highModeCoeff w z f)`, one constant (depending on `k` through the
  basis); the near-origin bound as `C * A * (if k = 2 then 1 else if k = 3 then r * |log r| else
  r)`. No orthogonality. Type 2 is left to the consumers (H8, D2) through K2, as in T10.
- **Proof** (as T8; the paper's "directly verified"). On `(0, 1/2]`: `|a₁ z₀| ≤ (∫₀ʳ K s^k)
  C r^{−k} = O(r)`; `|a₀ z₁|`: `∫ᵣ^∞ p f·z₀` is `O(1)` (`k = 2`), `O(|log r|)` (`k = 3`),
  `O(r^{3−k})` (`k ≥ 4`), against `z₁ = O(r^{k−2})`; `|a₃ z₂| ≤ O(r^{1−k}) r^k`;
  `|a₂ z₃| ≤ O(r^{k+3}) r^{−k−2}`. On `[1/2, ∞)`: `|a₁| = O(r^k)` against `z₀ = (O(r^{−k}),
  O(r^{−k−2}))`; `|a₀| = O(r^{−k})` against `z₁ = (O(r^k), O(r^{k−2}))`; the exponential pairs as
  in T8.
- **Audit** (fresh subagent, 15 Dec 2026): ready; true as written for every `k ≥ 2`, proved in
  scratch (654 lines, standard axioms; `C = C₀²(20K + 20·2^k + 7000)`). Near `0` only `a₀z₁`
  sets the regime. Uses only H6's definition, H4's envelopes on `z` (not `z'`, not independence)
  and T8's public `ModeOneEstimates` bounds. Helpers go in `GLSolvability.HighModeEstimates`.
- **Size:** about 650 lines.
- **Status:** proved (15 Dec 2026), axioms std · **Risk:** med

### H8 — Paper Proposition 4.1, Corollary 4.2, Remark 4.9 at `k = 2`
- **Lean:** `GLSolvability.mode_two_solvability`; public helpers for D2 and X1:
  `IsVortexProfile.exists_modeCoeff_psi_bounds`, `IsSingleMode.polar_eq_modeProfile_modeCoeff`,
  `IsVortexProfile.exists_highMode_particular`, `laplacian_finset_sum`,
  `linearizedOp_finset_sum`, `IsVortexProfile.exists_solution_of_isModeSolution_sum`,
  `IsVortexProfile.exists_solution_of_isModeSolution`, `IsVortexProfile.exists_highMode_solution`
  · `Proof/HigherModes/ModeTwo.lean`
- **Statement:** For locally Hölder mode-2 data of either type, there is `φ ∈ C²(ℝ²)` with
  `Lφ = h` and `sup_{x≠0}|ψ| ≤ C‖h‖_**`.
- **Uses:** H5, H6, H7, K2, F2, F4, E5, G4
- **Design** (autonomous, 15 Dec 2026). T9's form for X1: `∃ C : ℝ, 0 ≤ C ∧ ∀ l h, LocallyHolder
  h → normStarStar w h ≠ ⊤ → IsSingleMode (psi w h) 2 l (Ioi 0) → ∃ φ, ContDiff ℝ 2 φ ∧ (∀ x,
  linearizedOp w φ x = h x) ∧ ∀ x ≠ 0, ‖psi w φ x‖ ≤ C * (normStarStar w h).toReal` (X1 turns it
  into `‖φ‖_*` with T9's public `normStar_le_of_norm_psi_le`).
- **Proof** (as T9's core, `Proof/ModeOne/TypeOne.lean`, whose steps are private and specific to
  `k = 1`).
  1. *Forcing.* From `IsSingleMode (psi w h) 2 l`, the coefficient `f` with `ψ = modeProfile 2 l
     (f r)` on circles: read off at `θ = 0` and `θ = π/4` (type 1: `cos 0 = 1`, `sin(π/2) = 1`;
     type 2 swapped), or as `modeCoeff`, with continuity from `h`. G4 bounds: `‖f‖ ≤ C H/r` on
     `(0, 2]`, `|f₁| ≤ H/r²`, `|f₂| ≤ H` at `∞`.
  2. *Radial solution.* Type 1: H5's symplectic basis, H6's particular solution `u =
     variationOfParameters z (highModeCoeff w z f)`, H7's bound `|u| ≤ C A` on `(0, ∞)` (`k = 2`).
     Type 2: K2 (`signFlip` keeps the forcing bounds) as in T9.
  3. *Lift and origin.* F4 `linearizedOp_iW_modeLift` off `0`; `φ₀ = iW · modeLift 2 l u` is
     bounded near `0`; E5 `linearizedOp_removable_origin_of_locallyHolder` gives `φ ∈ C²(ℝ²)` with
     `Lφ = h`, equal to `φ₀` off `0`. `|ψ| = |modeLift 2 l u| ≤ ‖u‖` (`norm_modeLift_le`).
  The audit should say whether steps 1 and 3 are better stated once for every `k ≥ 1` (public, for
  T9, H8 and D2) than repeated.
- **Audit** (fresh subagent, 15 Dec 2026): ready; true as written, proved in scratch (371 lines,
  standard axioms). Steps 1 and 3 are stated once for every `k` and made public (for D2): G4
  bounds for `modeCoeff (psi w h) k l` of any continuous `h` (not only single modes); the
  particular solution bounded on `(0, ∞)` for every `k ≥ 2` (H7's factors are `≤ 1`); additivity
  of `L` over finite sums; the lift of a finite sum of mode solutions `O(1)` at `0` (the form of
  D1's output) to `φ ∈ C²(ℝ²)` with E5; and the solution for a single mode `k ≥ 2`.
- **Size:** about 370 lines.
- **Status:** proved (15 Dec 2026), axioms std · **Risk:** low

---

## Chapter R — Annular estimates (layer 6, `Proof/Annulus/`, paper §5)

All constants are independent of `ρ` and `R` and of the number of modes.

### R1 — Scalar annular operators, paper (5.6) and (5.10)
- **Lean:** `GLSolvability.annularDrift`, `annularScalarOp` (definitions);
  `IsVortexProfile.mul_norm_annularDrift_lt`, `IsVortexProfile.exists_norm_annularDrift_le`,
  `IsVortexProfile.norm_annularDrift`, `IsVortexProfile.norm_annularDrift_le`,
  `IsVortexProfile.annularPotential_mem_Icc`, `annularScalarOp_polar`,
  `reducedOp_re_eq_annularScalarOp`,
  `reducedOp_im_eq_annularScalarOp` · `Proof/Annulus/Operators.lean`
- **Statement:** Definitions of `D₀` and `D₂` with Cartesian drift `b = 2(w'/w)x/r`. Bounds:
  `r|b| ≤ C` for all `r`, `|b| ≤ C r⁻³` for `r ≥ 1`, and `D₂`'s potential lies in `[−2, 0]`.
- **Uses:** F1, V5, V12
- **Design** (autonomous, 14 Dec 2026).
  - `annularScalarOp w m v x = Δv x + Dv(x)(b x) + (−m w(|x|)²) v x`, exactly the form of M8
    (`Δ u x + fderiv ℝ u x (b x) + c x * u x`); `D₀` is `m = 0`, `D₂` is `m = 2`. E8 should use
    these definitions too (its `D₀ = Δ + 2(w'/w)∂_r` is the same operator).
  - `r|b| ≤ C` is stated sharply as `r|b| < 2` (V12 `0 < w'/w < 1/r`).
  - Added the bridge to F1 ((5.4)–(5.5)): `Re(reducedOp ψ) = D₀ψ₁ − 2r⁻² Im ∂_θψ` and
    `Im(reducedOp ψ) = D₂ψ₂ + 2r⁻² Re ∂_θψ` off the origin for `C²` `ψ` (hence R1 uses F1).
- **Proof.**
  1. *Drift.* `‖b x‖ = 2 (w'/w)(r)` for `x ≠ 0` (`norm_smul`, `w'/w > 0` by V12 `logDeriv_pos`,
     `‖x‖ / ‖x‖ = 1`), so `r‖b‖ = 2r(w'/w) < 2` (V12 `logDeriv_lt_inv`). For `r ≥ 1`, V12
     `exists_logDeriv_bounds` gives `|w'/w| ≤ C r⁻³`, so `‖b‖ ≤ 2C r⁻³`.
  2. *Potential.* `0 ≤ w(r)² ≤ 1` for all `r ≥ 0` (`w 0 = 0`, V5 `abs_lt_one` or `lt_one` and
     V6 `pos` for `r > 0`; `‖x‖ ≥ 0`).
  3. *Bridge.* The Laplacian commutes with the continuous linear map `reCLM`
     (`ContDiffAt.laplacian_CLM_comp_left`), so
     `Δ(Re ψ) = Re(Δψ)`; `fderiv (Re ∘ ψ) x v = Re (fderiv ψ x v)` (`fderiv_comp`, `reCLM`); and
     `Dψ(x)(b x) = 2(w'/w) Dψ(x)(r⁻¹ x) = 2(w'/w) radialDeriv ψ x` (`map_smul`, `smul_smul`).
     Then F1 `reducedOp_re` / `reducedOp_im` and `ring`. Same for `Im` with `imCLM`.
- **Audit** (fresh subagent, 14 Dec 2026): verdict *ready with fixes*; all statements true and
  machine-checked in scratch (std axioms); M8 applies to `annularScalarOp` directly with
  `c x = −m w(|x|)²` (checked).
- **Audit fixes.** The bridge lemmas hold at every `x` (Lean's conventions at `0`), so their
  unused `x ≠ 0` hypothesis is dropped. Added `norm_annularDrift` (`|b| = 2w'/w`),
  `norm_annularDrift_le` (`|b| ≤ 2/ρ` on `|x| ≥ ρ`; M8, E3, E7 need it) and the polar form
  `annularScalarOp_polar` (E8's mode reassembly, R2, the barriers of R4/R5). For R6/R7: E3 takes
  the drift as `∑ j, B j y (fderiv ℝ u y (single j 1))`; the conversion belongs there.
- **Size:** about 160 lines.
- **Mathlib:** `norm_smul`, `Complex.reCLM`, `Complex.imCLM`, `fderiv_comp`,
  `ContDiffAt.laplacian_CLM_comp_left`
- **Status:** proved (14 Dec 2026), axioms std · **Risk:** low

### R2 — Lemma 5.2, Fourier part
- **Lean:** `GLSolvability.IsVortexProfile.norm_le_of_isAnnularModeSolution_massless`,
  `IsVortexProfile.abs_le_of_annularScalarOp_massless` · `Proof/Annulus/FourierBound.lean`
- **Statement:** Let `D₀v = f` with zero boundary data and mean-zero finite-mode `f`. Then
  `|v̂_j| ≤ j⁻² sup r²|f|` and `v̂₀ = 0`, so `sup|v| ≤ (π²/3) sup r²|f|`.
- **Uses:** E8, M7, R1
- **Design** (autonomous, 14 Dec 2026). A mode lemma (any solution of E8's
  `IsAnnularModeSolution w 0 j` with zero boundary values) and the sup bound for any
  `v ∈ C²(A) ∩ C(Ā)` vanishing on both circles, identified with E8's solution by E8's uniqueness.
- **Proof.**
  1. *Mode bound.* For `α ∈ ℝ` let `u = Re(e^{−iα} c)` (real, with `u'' = Re(e^{−iα} f) −
     (1/r + 2w'/w) u' + (j²/r²) u` on `(ρ, R)`) and `φ = S/j²` (`S ≥ 0`: `ρ < R`). Then
     `(u − φ)'' + β (u − φ)' + γ (u − φ) = Re(e^{−iα} f) + S/r² ≥ 0` with `β = 1/r + 2w'/w`,
     `γ = −j²/r² ≤ 0` (continuous on `[ρ, R]`; V12 `contDiffOn_logDeriv`), and `u − φ ≤ 0` at
     `ρ`, `R`. M7 `le_max_of_secondOrder_nonneg` gives `u ≤ φ`. Taking `α = arg c(r)` gives
     `‖c r‖ ≤ S/j²`.
  2. *Sup bound.* By E8 `exists_annulus_dirichlet` (`m = 0`, `g₁ = g₂ = 0`) and E8 uniqueness
     `eqOn_annulus_of_annularScalarOp`, `v` is a finite angular sum on `[ρ, R]` with modes
     `c_j = angularMode v j` solving `IsAnnularModeSolution w 0 j ρ R f̂_j c_j`. Boundary values
     `c_j(ρ) = c_j(R) = 0` (`angularMode` reads only the circle, where `v = 0`). Mode `0`:
     `f̂₀ = 0`, so `c₀ = 0` (E8 `eqOn_of_isAnnularModeSolution` against the zero solution).
     Modes `j ≠ 0`: `r² ‖f̂_j r‖ ≤ S` (`‖f̂_j(r)‖ ≤ sup_θ |f(polar r θ)|`,
     `AddCircle.fourierCoeffOn` bound), so step 1. Then
     `|v(polar r θ)| ≤ ∑_{0<|j|≤N} S/j² ≤ 2S ∑_{n ≥ 1} n⁻² = (π²/3) S`
     (`hasSum_zeta_two`, `sum_le_hasSum`), and every `x` with `‖x‖ ∈ [ρ, R]` is `polar ‖x‖ θ`
     (`EuclideanSpace.exists_polar`).
- **Audit** (fresh subagent, 15 Dec 2026): ready; R2 (both statements) and R3 true as written
  and proved in scratch (332 lines, standard axioms). `S ≥ 0`, `G ≥ 0` follow from `ρ < R`,
  `ρ > 0`; the finite-sum hypothesis on `Icc ρ R` is what E8 needs. Mode bound via M7
  `le_of_secondOrder_comparison` applied to `Re(conj c(r₀) · c)` (no `arg`); mode `0` handled by
  `S/0 = 0`; `∑_{j∈ℤ} j⁻² = π²/3` by `HasSum.of_nat_of_neg_add_one` and `hasSum_zeta_two`. Import
  `PolarRepresentation` added. Adequate for R8 (R2's output is R6's input with `M = (π²/3) S`).
- **Size:** about 250 lines.
- **Mathlib:** `hasSum_zeta_two`, `sum_le_hasSum`, `AddCircle.fourierCoeffOn_eq_integral`,
  `intervalIntegral.norm_integral_le_of_norm_le_const`
- **Status:** proved (15 Dec 2026), axioms std · **Risk:** low

### R3 — Paper Lemma 5.2 (finite-mode data)
- **Lean:** `GLSolvability.IsVortexProfile.annulus_massless_estimate` ·
  `Proof/Annulus/Massless.lean`
- **Statement:** Let `0 < ρ < R`. Let `h₁` be a mean-zero finite angular sum, and `g₁` a finite
  angular sum on `∂B_ρ`, both with coefficients continuous on `[ρ, R]`. The E8 solution of
  `D₀ψ₁ = h₁`, `ψ₁ = g₁` on `∂B_ρ`, `ψ₁ = 0` on `∂B_R` satisfies
  `sup|ψ₁| ≤ C(sup_{∂B_ρ}|g₁| + sup r²|h₁|)`, with `C` independent of `ρ`, `R` and the number of
  modes.
- **Uses:** R2, E8, M8
- **Design** (autonomous, 14 Dec 2026; strengthened). Stated for any `v ∈ C²(A) ∩ C(Ā)` with
  `D₀ v = h`, `v = 0` on `∂B_R` and `|v| ≤ G` on `∂B_ρ`; no finite-sum hypothesis on the inner
  data (only `h` is a finite angular sum of mean zero); `C = 1`, bound `G + (π²/3) S`.
- **Proof.** Let `u` be E8's solution (`exists_annulus_dirichlet`, `m = 0`, forcing `h`, data
  `0`, `0`; the zero function is a finite angular sum). R2 gives `|u| ≤ (π²/3) S`. `e = v − u`
  solves `D₀ e = 0` (E8 `annularScalarOp_sub`), `|e| ≤ G` on `∂B_ρ` and `e = 0` on `∂B_R`; M8
  `le_of_laplacian_add_nonneg` (`c = 0`, `M = G ≥ 0`, the annulus bookkeeping of E8's uniqueness
  proof) applied to `e` and `−e` gives `|e| ≤ G`.
- **Audit** (fresh subagent, 15 Dec 2026): ready; R2 (both statements) and R3 true as written
  and proved in scratch (332 lines, standard axioms). `S ≥ 0`, `G ≥ 0` follow from `ρ < R`,
  `ρ > 0`; the finite-sum hypothesis on `Icc ρ R` is what E8 needs. Mode bound via M7
  `le_of_secondOrder_comparison` applied to `Re(conj c(r₀) · c)` (no `arg`); mode `0` handled by
  `S/0 = 0`; `∑_{j∈ℤ} j⁻² = π²/3` by `HasSum.of_nat_of_neg_add_one` and `hasSum_zeta_two`. Import
  `PolarRepresentation` added. Adequate for R8 (R2's output is R6's input with `M = (π²/3) S`).
- **Size:** about 100 lines.
- **Status:** proved (15 Dec 2026), axioms std · **Risk:** low

### R4 — Paper Lemma 5.3 (finite-mode data)
- **Lean:** `GLSolvability.IsVortexProfile.exists_annulus_massive_estimate` ·
  `Proof/Annulus/Massive.lean` (with R5)
- **Statement:** There is `ρ₀ ≥ 2` such that for `ρ₀ ≤ ρ < R` and finite-mode `h₂`, `g₂` as in R3
  (not necessarily mean-zero), the E8 solution of `D₂ψ₂ = h₂`, `ψ₂ = g₂` on `∂B_ρ`, `ψ₂ = 0` on
  `∂B_R` satisfies `sup|ψ₂| ≤ C(sup_{∂B_ρ}|g₂| + sup|h₂|)`.
- **Uses:** M8, R1, V12
- **Design** (autonomous, 14 Dec 2026; strengthened). Stated for every `v ∈ C²(A) ∩ C(Ā)` (no
  finite-mode hypothesis, no E8): the proof is the maximum principle alone. `C = 1`: with
  `|v| ≤ G` on the inner circle, `v = 0` on the outer and `|h| ≤ H` in `A`, `|v| ≤ G + H`.
- **Proof.** Choose `ρ₀ ≥ 2` with `w(r)² ≥ 1/2` for `r ≥ ρ₀` (V12 `exists_sharp_infinity` or
  `tendsto_atTop`, `w` increasing). With `K = G + H` (`G ≥ 0` from a point of the inner circle,
  `H ≥ 0` from a point of `A`, nonempty since `ρ < R`):
  `D₂(v − K) = h + 2w²K ≥ −H + K ≥ 0` in `A` (`annularScalarOp` of `v − K`: `Δ`, `fderiv` of a
  constant vanish), and `v − K ≤ 0` on both circles. M8 `le_of_laplacian_add_nonneg` on
  `Ω = {ρ < |x| < R}` (open, bounded; `b = annularDrift w`, `‖b‖ ≤ 2/ρ` by R1
  `norm_annularDrift_le`; `c = −2w² ∈ [−2, 0]` by R1 `annularPotential_mem_Icc`; `M = 0`;
  `frontier Ω ⊆` the two circles and `closure Ω ⊆ Ā`, as in E8 part 2's uniqueness proof) gives
  `v ≤ K`; the same for `−v`.
- **Audit** (fresh subagent, 14 Dec 2026): ready; R4 and R5 true as written (`C = 1`) and proved
  in scratch (288 lines with a shared maximum-principle helper, standard axioms). `ρ₀ = max 2 N`
  (R4) and `max 3 N` (R5) with `w ≥ 9/10` on `[N, ∞)`; `ρ < R` is needed (it makes `H ≥ 0`).
  Adequate for R8 (R4 applies to `ψ̃₂ = ψ₂ − ∂_θ v₂` directly; R5's conclusion is R7's hypothesis).
  Imports added: E8 (`annularScalarOp_sub`) and `PolarRepresentation`.
- **Size:** about 120 lines.
- **Status:** proved (15 Dec 2026), axioms std · **Risk:** low

### R5 — Paper Lemma 5.4 (finite-mode data)
- **Lean:** `GLSolvability.IsVortexProfile.exists_annulus_massive_weighted_estimate` ·
  `Proof/Annulus/Massive.lean` (with R4)
- **Statement:** For `ρ ≥ ρ₀` and finite-mode `f`, the E8 solution of `D₂v = f` with zero data on
  both circles satisfies `sup r²|v| ≤ C sup r²|f|`, since `D₂(r⁻²) ≤ −r⁻²`.
- **Uses:** M8, R1, V12
- **Design** (autonomous, 14 Dec 2026; strengthened). Stated for every `v ∈ C²(A) ∩ C(Ā)` with
  zero data on both circles (no finite-mode hypothesis, no E8); `C = 1`.
- **Proof.** Barrier `B(x) = ‖x‖⁻²`, smooth off `0`. By R1 `annularScalarOp_polar` (or a direct
  radial computation, `β = w'/w`):
  `D₂ B = 6r⁻⁴ − (1/r + 2β) 2r⁻³ − 2w² r⁻² = 4r⁻⁴ − 4β r⁻³ − 2w² r⁻² ≤ 4r⁻⁴ − 2w² r⁻²`
  (`β > 0`, V12 `logDeriv_pos`). Choose `ρ₀ ≥ 3` with `w² ≥ 3/4` for `r ≥ ρ₀`; then
  `D₂ B ≤ −r⁻²(2w² − 4r⁻²) ≤ −r⁻² · (3/2 − 4/9) ≤ −r⁻²`. With `S ≥ 0` (a point of `A`):
  `D₂(v − S B) ≥ f + S r⁻² ≥ 0` in `A` (`|f| ≤ S r⁻²`; linearity of `D₂`, E8
  `annularScalarOp_sub`), `v − S B ≤ 0` on both circles; M8 as in R4 gives `v ≤ S r⁻²`; the same
  for `−v`.
- **Audit** (fresh subagent, 14 Dec 2026): ready; R4 and R5 true as written (`C = 1`) and proved
  in scratch (288 lines with a shared maximum-principle helper, standard axioms). `ρ₀ = max 2 N`
  (R4) and `max 3 N` (R5) with `w ≥ 9/10` on `[N, ∞)`; `ρ < R` is needed (it makes `H ≥ 0`).
  Adequate for R8 (R4 applies to `ψ̃₂ = ψ₂ − ∂_θ v₂` directly; R5's conclusion is R7's hypothesis).
  Imports added: E8 (`annularScalarOp_sub`) and `PolarRepresentation`.
- **Size:** about 150 lines.
- **Status:** proved (15 Dec 2026), axioms std · **Risk:** low

### R6 — Massless gradient bound
- **Lean:** `GLSolvability.IsVortexProfile.exists_norm_fderiv_le_massless` ·
  `Proof/Annulus/Gradient.lean` (with R7)
- **Statement:** Let `ρ ≥ ρ₀`, `D₀v = f`, `v = 0` on both circles, `|v| ≤ M` and `|f| ≤ M/r²`.
  Then `|∇v| ≤ CM/r`.
- **Uses:** E7, E3, R1
- **Proof:** If `d(x) ≥ r/8`, apply E3 at scale `r/8`. Otherwise apply E7 at scale `r/4` from the
  nearest boundary point, giving `|v| ≤ CM d/r` on `B(x, d/2)`, then E3 at scale `d/2`.
- **Design** (autonomous, 14 Dec 2026). R6 and R7 share one file and the same two-case argument.
  `ρ₀ = 1` suffices for R6 (`r|b| < 2` everywhere, R1); R7 takes `ρ ≥ 2`. The constant depends
  only on `w`. E3 takes the drift as `∑ⱼ Bⱼ y (∂ⱼ v)`: use `Bⱼ y = (b y)ⱼ • id`, so
  `∑ⱼ Bⱼ y (fderiv v y eⱼ) = fderiv v y (b y)` (`EuclideanSpace.basisFun` expansion) and
  `‖Bⱼ y‖ ≤ ‖b y‖`; `Q = 0` (R6) or `Q y = −2w(|y|)² • id` (R7, `‖Q‖ ≤ 2`).
- **Proof details** (both nodes). Fix `x ∈ A`, `r = |x|`, `d = min(r − ρ, R − r)`, scale `s`
  (`r/4` for R6, `1/4` for R7).
  1. *Interior case* `d ≥ s`: `B(x, s) ⊆ A`, points there have `|y| ≥ r − s ≥ 3r/4` (R6) or
     `≥ r − 1/4 ≥ r/2` (R7). E3 `interior_gradient_estimate_scaled` (`F = ℝ`) with `U = M` and
     `G = M/(3r/4)²` (R6), or `U = G = M/(r/2)²` (R7), and `s‖Bⱼ‖ ≤ s · 2/|y| ≤ Λ` (R1
     `norm_annularDrift_le`), `s²‖Q‖ ≤ Λ`: `|∇v(x)| ≤ K(U/s + sG)`, i.e. `≤ CM/r` (R6) or
     `≤ CM/r²` (R7).
  2. *Boundary case* `d < s`: the nearest boundary point is `y = ρ x/|x|` (inner) or `y = R x/|x|`
     (outer). Exterior disc of radius `a`: inner `z = (ρ − a) x/|x|` with `a = ρ/2` (R6: `s = r/4 ≤
     ρ/3`, so `c₀ s ≤ a` with `c₀ = 1`) or `a = 1/4` (R7); outer `z = (R + a) x/|x|`, `a = s`.
     `ball z a` is disjoint from `A` (triangle inequality), `dist y z = a`, and
     `y + (t/a)(y − z) = (ρ + t) x/|x|` (inner) or `(R − t) x/|x|` (outer). E7
     `boundary_distance_barrier` (`Ω = A`, `c = 0` or `−2w²`, `U = M` or `M/(r/2)²`,
     `F = sup |f|` on `A ∩ ball z (a + s)`, `Λ` from R1's drift bound and `|c| ≤ 2`) gives
     `|v((ρ + t) x'/|x'|)| ≤ C(U/s + sF) t` for every `x'` near the circle; so
     `|v| ≤ C' (M/r) · 3d/2`
     (R6) or `≤ C' (M/r²) · 3d/2` (R7) on `B(x, d/2)` (each point there is within `3d/2 < s` of the
     same circle). The frontier of `A` is the two circles (`frontier_subset_closure`, interior).
     Then E3 at scale `d/2` on `B(x, d/2) ⊆ A`: `|∇v(x)| ≤ K(C'' M/r + (d/2) G) ≤ CM/r` (R6), and
     likewise `≤ CM/r²` (R7).
- **Audit** (fresh subagent, 14 Dec 2026): ready; both statements true as written and proved in
  scratch (433 lines, standard axioms). Fix to the case split above: the barrier case is
  `d < s/2` (otherwise E3 on `B(x, s/2)`), since for `2s/3 ≤ d < s` points of `B(x, d/2)` need
  not lie within `s` of the circle; the exterior disc can have radius `s` on both circles (centre
  `(ρ − s)x/|x|` or `(R + s)x/|x|`). Shared private core `gradient_core` (`4s ≤ |x|`, `m s² ≤ 1`)
  gives `‖∇v(x)‖ ≤ K(U/s + sF)`; R6 takes `s = r/4`, R7 `s = 1/4`. R6 holds for any `ρ ≥ 0` and R7
  for `ρ ≥ 1`; the stated `1 ≤ ρ` and `2 ≤ ρ` are kept (R8 uses `ρ₀ ≥ 2`).
- **Size:** about 450 lines for R6 and R7 together.
- **Mathlib:** `Metric.ball`, `dist_eq_norm`, `norm_smul`, `EuclideanSpace.basisFun`,
  `frontier_subset_closure`, `closure_mono`
- **Status:** proved (14 Dec 2026), axioms std · **Risk:** low

### R7 — Massive gradient bound
- **Lean:** `GLSolvability.IsVortexProfile.exists_norm_fderiv_le_massive` ·
  `Proof/Annulus/Gradient.lean` (with R6)
- **Statement:** Let `ρ ≥ ρ₀`, `D₂v = f` with zero boundary data, and `r²(|v| + |f|) ≤ M`. Then
  `|∇v| ≤ CM/r²`, using unit-scale discs.
- **Uses:** E7, E3, R1
- **Design** (autonomous, 14 Dec 2026): `ρ₀ = 2`; hypotheses `r²|v| ≤ M` on the closed annulus
  and `r²|f| ≤ M` on the open one; the same two-case argument as R6 with scale `s = 1/4` and
  `Q = −2w² · id` (`m s² ≤ 1`). See R6 for the proof and the audit.
- **Status:** proved (14 Dec 2026), axioms std · **Risk:** low

### R8 — Paper Proposition 5.5 (finite-mode solutions)
- **Lean:** `GLSolvability.IsVortexProfile.annulus_coupled_estimate` ·
  `Proof/Annulus/Coupled.lean` (helpers in `Proof/Annulus/AngularDeriv.lean`, to be fixed by the
  audit)
- **Statement:** There are `C` and `ρ₀ ≥ 2` such that for `ρ₀ ≤ ρ < R` and any finite-mode solution
  `ψ ∈ C²(A) ∩ C(Ā)` of (5.4)–(5.5) with modes `≠ 0`, `ψ = 0` on `∂B_R`, and right-hand sides
  `h₁, h₂ ∈ C(Ā)` that are finite angular sums,
  `sup|ψ| ≤ C(sup_{∂B_ρ}|ψ| + sup r²|h₁| + sup|h₂|)`.
- **Uses:** E8, R2, R3, R4, R5, R6, R7, F1, F2
- **Proof:** As in the paper, with `ψ₁ = ψ̃₁ + ∂_θv₁` and `ψ₂ = ψ̃₂ + ∂_θv₂`, where the `vᵢ` come
  from E8. `∂_θ` commutes with `D₀` and `D₂` mode by mode, through E8's uniqueness (the `vᵢ` are
  only known to be `C²`), so the old angular-commutation node is not needed.
- **Design** (autonomous, 15 Dec 2026). Complex form, as D6 will use it: `ψ : ℝ² → ℂ` with
  `reducedOp (w'/w) w² ψ = h` on the open annulus (R1: its real and imaginary parts are (5.4) and
  (5.5)); `ψ`, `h` finite angular sums (F2's `IsFiniteAngularSum` on `Icc ρ R`) with
  `angularMode · 0 = 0` (D6 has `h = G/(iW)` with modes `3..N`); data `|ψ| ≤ G` on `|x| = ρ`,
  `r²|Re h| ≤ S`, `|Im h| ≤ H` inside; conclusion `|ψ| ≤ C(G + S + H)` on the closed annulus.
  R2 was added to Uses (it bounds `v₁`).
- **Proof** (suggested route).
  1. *Finite-sum calculus* (helper file). With `rotDeriv q x = deriv (fun t ↦ q (planeRotation t
     x)) 0` (`planeRotation_polar`): (a) `IsFiniteAngularSum` passes to `Re`, `Im` (as casts of
     real functions; coefficients `(c_j + conj c_{−j})/2`, `(c_j − conj c_{−j})/(2i)`) and to
     products with a radial factor continuous on the radii; mode `0` vanishes for them when it
     does for `q`. (b) If `q` is a finite angular sum on `s` (witness `c`), so is `rotDeriv q`
     (witness `j i c_j`), and `rotDeriv q (polar r θ) = ∑ j i c_j(r) e^{ijθ}` for `r ∈ s`; this
     needs no differentiability of `q`. (c) If `q` is differentiable at `x ≠ 0`,
     `rotDeriv q x = fderiv q x !₂[−x 1, x 0]` (`angularDeriv`, chain rule along the rotation
     curve), so `|rotDeriv q x| ≤ ‖x‖ ‖fderiv q x‖`. (d) `IsAnnularModeSolution` is preserved by
     multiplying both `f` and `c` by a complex constant.
  2. *`v₁` and `u₁ = ∂_θ v₁`.* `f₁ = 2ψ₂/r²` (real; finite sum without mode `0` by 1(a)). E8
     `exists_annulus_dirichlet` (`m = 0`, zero data) gives `v₁`; E8 again with source `rotDeriv f₁`
     gives `u₁`, zero on both circles, `D₀ u₁ = rotDeriv f₁` inside. Mode by mode, `ij·(mode j of
     v₁)` and `mode j of u₁` solve the same mode equation (1(b), 1(d)) with zero values at `ρ`, `R`,
     so they agree (E8 `eqOn_of_isAnnularModeSolution`); hence `u₁ = rotDeriv v₁` on the closed
     annulus (1(b) for both), `= angularDeriv v₁` inside (1(c)).
  3. *Bounds for `u₁`.* `M₂ = sup |ψ₂|` on the closed annulus (compact, `ψ` continuous). R2
     `abs_le_of_annularScalarOp_massless`: `|v₁| ≤ (π²/3)·2M₂ =: M`; R6
     `exists_norm_fderiv_le_massless` (`|f₁| ≤ M/r²` since `π²/3 ≥ 1`): `‖∇v₁‖ ≤ C₆ M/r`, so
     `|u₁| ≤ C₆ M` (inside by 1(c), `0` on the circles).
  4. *`ψ̃₁ = ψ₁ − u₁`.* Inside, R1 `reducedOp_re_eq_annularScalarOp` gives `D₀ψ₁ = Re h +
     2r⁻² Im angularDeriv ψ`, and `rotDeriv f₁ = 2r⁻² rotDeriv ψ₂ = 2r⁻² angularDeriv ψ₂ =
     2r⁻² Im angularDeriv ψ` (rotations preserve `‖x‖`; 1(c)); so `D₀ψ̃₁ = Re h`
     (`annularScalarOp_sub`). R3 `annulus_massless_estimate` (data `G` on `|x| = ρ` since
     `u₁ = 0` there; `Re h` a finite sum without mode `0` by 1(a)): `M₁ ≤ G + (π²/3) S + C₆ M`.
  5. *`v₂`, `u₂`, `ψ̃₂`.* `f₂ = −2ψ₁/r²`; E8 (`m = 2`) twice as in step 2. R5
     `exists_annulus_massive_weighted_estimate`: `r²|v₂| ≤ 2M₁`; R7: `‖∇v₂‖ ≤ C₇·2M₁/r²`, so
     `|u₂| ≤ 2C₇ M₁/ρ`. R1 `reducedOp_im_eq_annularScalarOp` and step 4's argument give
     `D₂(ψ₂ − u₂) = Im h`; R4 `exists_annulus_massive_estimate`:
     `M₂ ≤ G + H + 2C₇ M₁/ρ`.
  6. *Closing.* `ρ₀ = max` of R4's and R5's `ρ₀`, `1`, and `8 C₆ (π²/3) C₇ + 1`: substituting
     5 into 4 gives `M₁ ≤ 2(G + (π²/3)S + 2C₆(π²/3)(G + H))`, then `M₂`, then
     `|ψ| ≤ M₁ + M₂ ≤ C(G + S + H)`.
- **Audit** (fresh subagent, 15 Dec 2026): ready; true as written and proved in scratch (365 lines
  of helpers with 24 public declarations, 275 lines main; standard axioms). Constants
  `C = 4(1 + K₆ + π²/3) + 1`, `K₆ = 2(π²/3)C₆`, `ρ₀ = max(ρ₄, ρ₅, 4K₆C₇ + 2C₇ + 2)`; `M₁`, `M₂`
  attained on the compact annulus. Step 2 packaged once for every `m ≥ 0` as
  `exists_annulus_dirichlet_rotDeriv`. `hh0` follows from the equation and `hψ0` (kept). For D6:
  `IsFiniteAngularSum.mono` restricts D2's finite sums to `Icc ρ R`; **D2's `IsDiscSolution`
  should state the finite sum of `psi w φ` on radii including `R` (e.g. `Ioc 0 R`) and of
  `G/(iW)` on `Ioi 0`, with the same `N`.**
- **Size:** about 750 lines (helpers about 350, main about 400).
- **Status:** proved (15 Dec 2026), axioms std · **Risk:** med

---

## Chapter D — Disc problems and passage to the plane (layer 6, `Proof/ModeRemainder/`)

### D1 — Regular boundary map (Note §7(e))
- **Lean:** `GLSolvability.IsVortexProfile.eqOn_zero_of_regular_of_eq_zero`,
  `IsVortexProfile.exists_regular_highMode_solution` · `Proof/ModeRemainder/BoundaryMap.lean`
- **Statement:** For `k ≥ 3`, `σ = ±1` and `R > 0`, `u ↦ u(R)` is an isomorphism from the
  2-dimensional space of regular homogeneous solutions of `Q_{k,σ}u = 0` onto `ℝ²`.
- **Uses:** H1, H3, K6, K1, K2
- **Design** (autonomous, 15 Dec 2026). Stated for `k ≥ 2` (K6 needs only that) and `σ² = 1`, in
  two parts: injectivity for solutions `O(r⁻¹)` at `0` (the weakest regularity), and surjectivity
  with a solution bounded near `0` (`=O[𝓝[>] 0] fun _ ↦ 1`, what D2 needs for E5).
- **Proof.**
  1. *Injectivity, type 1.* H3 `tendsto_highMode_flux_nhdsGT_zero` (flux `w² r v·v' → 0` at `0`)
     and K6 `eqOn_zero_of_isModeSolution_dirichlet` (`v R = 0`) give `v = 0`; `v' = 0` by
     uniqueness of derivatives. *Type 2:* `σ = −1`; K2 `isModeSolution_neg_iff` makes `J v` a
     type-1 solution, `J` an isometry (`norm_signFlip`), so `J v = O(r⁻¹)` and `J v R = 0`.
  2. *Surjectivity, type 1.* H1's columns `u 1 = r^{k−2}(1,−1) + O(r^k)` and `u 2 = r^k(1,1) +
     O(r^{k+2})` are bounded near `0` (`k ≥ 2`). The linear map `c ↦ c₁ u 1 R + c₂ u 2 R` on `ℝ²` is
     injective (if zero, `c₁ u 1 + c₂ u 2` vanishes at `R` and is `O(r⁻¹)`, so it is `0` by step 1,
     and `c = 0` by H1 independence), hence surjective (`LinearMap.injective_iff_surjective` in
     finite dimension, or an explicit 2×2 determinant). *Type 2:* apply type 1 to `J a`, then `J`.
- **Audit** (fresh subagent, 15 Dec 2026): ready; true as written, proved in scratch (170 lines,
  standard axioms). Adequate for D2 (`a = −u_p(R)`, `σ = l.sign`, `ModeType.sign_sq`).
- **Size:** about 170 lines.
- **Status:** proved (15 Dec 2026), axioms std · **Risk:** low

### D2 — Finite-mode Dirichlet problem on discs (Note §7(e))
- **Lean:** `GLSolvability.IsDiscSolution` (definition),
  `GLSolvability.IsVortexProfile.finite_mode_dirichlet`, `linearizedOp_smul`,
  `IsDiscSolution.smul` · `Proof/ModeRemainder/FiniteDirichlet.lean`; lift sums ·
  `Proof/ModeRemainder/LiftSum.lean`
- **Statement:** Let `R > 1` and `N ≥ 3`, and let `G` be locally Hölder with `‖G‖_** < ∞` and
  `G/(iW)` a finite sum of modes `3..N`. Then there is `φ ∈ C²(B_R) ∩ C(B̄_R)` with `Lφ = G` in
  `B_R`, `φ = 0` on `∂B_R`, and `φ/(iW)` a finite sum of modes `3..N` that is bounded near `0`.
  Define the predicate `IsDiscSolution w R N G φ` for these conclusions; D5–D9 use it.
- **Uses:** H5, H6, H7, H8, D1, K2, F2, F4, E5, G4
- **Design** (autonomous, 15 Dec 2026). `R > 0` (the proof needs no more). `IsDiscSolution w R N G
  φ`: `φ` continuous on `closedBall 0 R`; `ContDiffAt ℝ 2` and `Lφ = G` on `ball 0 R`; `φ = 0` on
  `‖x‖ = R`; `‖psi w φ‖ ≤ M` on `ball 0 R`; `IsFiniteAngularSum (psi w φ) N (Ioc 0 R)` and
  `HasModesAtLeast (psi w φ) 3 (Ioc 0 R)` (radii including `R`, as R8's audit asked); and the data
  clauses `IsFiniteAngularSum (psi w G) N (Ioi 0)`, `HasModesAtLeast (psi w G) 3 (Ioi 0)` (with the
  same `N`, so that D5–D9 need only the predicate). Hypotheses: `LocallyHolder G`, `normStarStar w
  G ≠ ⊤` and the two data clauses (F8's `fejerTruncation` provides them for D10).
- **Proof.**
  1. *Reconstruction.* A finite angular sum with modes `≥ 3` is the sum of its mode lifts: for
     `r > 0`, `q(polar r θ) = ∑_{k=3}^N ∑_l modeProfile k l (modeCoeff q k l r) θ` (from
     `polar_eq_sum_angularMode`, `modeCoeff_eq_angularMode`, `angularMode` of modes `|j| < 3`
     zero; pair `j` with `−j`). New lemma (F-chapter or this file).
  2. *Forcing.* For `3 ≤ k ≤ N` and `l`, `f = modeCoeff (psi w G) k l` is continuous on `(0, ∞)`
     (`continuousOn_angularMode`) with `‖f‖ ≤ 2CH/r` on `(0, 2]` and `|f₁| ≤ 2H/r²`, `|f₂| ≤ 2H`
     at `∞` (means against `cos`, `sin` of G4's bounds; `Re` and `Im` are averaged separately).
  3. *Mode solutions.* Type 1: H6's particular solution `u_p`, bounded near `0` by H7 (`k ≥ 3`);
     D1 `exists_regular_highMode_solution` gives `v` with `v(R) = −u_p(R)`, bounded near `0`;
     `u = u_p + v` (`IsModeSolution.add`) has `u(R) = 0`. Type 2 by K2.
  4. *Lift.* `φ₀ = iW ∑_{k,l} modeLift k l u_{k,l}`: F4 `linearizedOp_iW_modeLift` and step 1 give
     `Lφ₀ = G` off `0`; `φ₀` is bounded near `0`; E5 removes the origin (`φ ∈ C²(ℝ²)`, `Lφ = G`
     everywhere). `φ = 0` on `‖x‖ = R` (`u_{k,l}(R) = 0`); `psi w φ = ∑ modeLift k l u_{k,l}` off
     `0` is a finite angular sum of modes `3..N` (expand `cos kθ`, `sin kθ` into exponentials) and
     bounded on `ball 0 R` (continuity on `[δ, R]` and the bound near `0`).
- **Audit** (fresh subagent, 15 Dec 2026): ready; true as written, proved in scratch (standard
  axioms), on H8's public helpers (`exists_modeCoeff_psi_bounds`, `exists_highMode_particular`,
  `exists_solution_of_isModeSolution_sum`). The unused `N ≥ 3` was dropped. Reconstruction without
  pairing `j` with `−j`: the lift sum's coefficients `liftCoeff` are compared term by term with
  `angularMode` (`angularMode_eq_of_finiteSum`). Added for D9: `linearizedOp_smul`,
  `IsDiscSolution.smul` (real scalars). The proof gives `φ ∈ C²(ℝ²)`, `Lφ = G` on the plane.
- **Size:** about 400 lines in two files (`LiftSum.lean` for the lift sums and the reconstruction).
- **Status:** proved (15 Dec 2026), axioms std · **Risk:** med

### D3 — Uniqueness on discs for high modes
- **Lean:** `GLSolvability.IsVortexProfile.eqOn_zero_of_disc`,
  `IsVortexProfile.eqOn_zero_of_disc_of_le` · `Proof/ModeRemainder/DiscUniqueness.lean`
- **Statement:** If `φ ∈ C²(B_R) ∩ C(B̄_R)`, `Lφ = 0`, `φ = 0` on `∂B_R`, and `φ/(iW)` is bounded
  with modes `≥ 3` only (finitely many or not), then `φ = 0`. Both types are covered.
- **Uses:** F1, F2, F3, F5, D1, K1, K2, K6
- **Design** (autonomous, 15 Dec 2026). `φ` continuous on `closedBall 0 R`, `ContDiffAt ℝ 2` and
  `Lφ = 0` on `ball 0 R`, `φ = 0` on `‖x‖ = R`, `‖psi w φ‖ ≤ M` on `ball 0 R`, and
  `HasModesAtLeast (psi w φ) 3 (Ioo 0 R)` (F2's form; D7 applies it to limits with infinitely many
  modes). Conclusion `EqOn φ 0 (closedBall 0 R)`.
- **Proof.**
  1. *Mode ODEs.* F1 `linearizedOp_eq_iff` turns `Lφ = 0` into `reducedOp (w'/w) w² ψ = 0` on
     `0 < ‖x‖ < R` (`psi w 0 = 0`); `ψ` is `C²` there (`W ≠ 0` off `0`, `IsVortexProfile`
     smoothness). F3 `hasDerivAt_modeCoeff_of_reducedOp` with `I = Ioo 0 R` gives, for `k ≥ 3` and
     each type `l`, `IsModeSolution w k l.sign (Ioo 0 R) 0 (modeCoeff ψ k l) (modeCoeff (radialDeriv
     ψ) k l)` (`modeCoeff 0 k l = 0`).
  2. *Extension and boundary value.* K1 `exists_isModeSolution_extend` (`J = Ioo 0 R`,
     `I = Ioi 0`) gives `v` on `(0, ∞)` equal to the coefficient on `(0, R)`. `ψ` is continuous on
     `0 < ‖x‖ ≤ R` (`φ` continuous on the closed disc, `W` continuous and nonzero there), so the
     coefficient is continuous on `(0, R]` (F2 `continuousOn_angularMode`,
     `modeCoeff_eq_angularMode`)
     with value `0` at `R` (`φ = 0` there); `v` is continuous at `R`, so `v R = 0`.
  3. *Vanishing.* The coefficient is bounded by `4M` near `0` (means of a function bounded by `M`),
     so `v = O(r⁻¹)` at `0`; D1 `eqOn_zero_of_regular_of_eq_zero` (`σ = l.sign`, `σ² = 1`) gives
     `v = 0`. Modes `0, 1, 2` vanish by `hm` (F2 `modeCoeff_eq_angularMode`,
     `modeZeroCoeff_eq_angularMode`).
  4. *Conclusion.* F5 `eq_zero_of_modeCoeff_eq_zero` on each circle `0 < r < R` gives `ψ = 0`, so
     `φ = iW ψ = 0` on `0 < ‖x‖ < R`; on `‖x‖ = R` by `hb`; at `0` by continuity of `φ`
     (`0` is a limit of points with `0 < ‖x‖ < R`).
- **Audit** (fresh subagent, 15 Dec 2026): ready; true as written, proved in scratch (339 lines,
  standard axioms). Fix to step 2: `continuousOn_angularMode` covers only open annuli; a helper
  (`r ↦ ∫ F(polar r θ) c θ` continuous on `Icc a b` for `F` continuous on `{a ≤ |x| ≤ b}`, `a > 0`)
  gives the limit `0` at `R⁻`. Added (for D7, whose E6 limits live on the open disc): the
  barrier form `eqOn_zero_of_disc_of_le` (`‖φ‖ ≤ C (R − |x|)` in `B_R`, conclusion on `B_R`).
- **Size:** about 340 lines.
- **Status:** proved (15 Dec 2026), axioms std · **Risk:** low

### D4 — Liouville theorem for the model (5.20)
- **Lean:** `GLSolvability.eq_zero_of_bounded_euler`, `eq_zero_of_reducedOp_model_eq_zero` ·
  `Proof/ModeRemainder/Liouville.lean`
- **Statement:** A bounded `q ∈ C²(ℝ² \ {0})` with modes `≥ 3` solving
  `Δq + (2/r)∂_r q + (2i/r²)∂_θ q = 0` is zero.
- **Uses:** K3, F3, F5, K2
- **Design** (autonomous, 14 Dec 2026). The model operator is `reducedOp (fun r ↦ r⁻¹) 0`
  (`β = 1/r`, `γ = 0`); "modes `≥ 3`" is `HasModesAtLeast q 3 (Ioi 0)` (F2's official form). The
  ODE half is a separate public lemma (bounded Euler solutions vanish for `k ≥ 3`), which D-chapter
  arguments can reuse.
- **Proof.**
  1. *Bounded Euler solutions.* K3 `exists_eqOn_sum_eulerBasis` (`k ≥ 1`) writes
     `u = c₀ r^{−k}(1,−1) + c₁ r^{k−2}(1,−1) + c₂ r^k(1,1) + c₃ r^{−k−2}(1,1)` on `(0, ∞)` (unfold
     `eulerBasis` for `k ≥ 2`). Then `u₀ + u₁ = 2(c₂ r^k + c₃ r^{−k−2})` and
     `u₀ − u₁ = 2(c₀ r^{−k} + c₁ r^{k−2})` are bounded by `2M` on `(0, ∞)`. Helper: if
     `|a r^p + b r^{−s}| ≤ B` on `(0, ∞)` with `p, s > 0` (here `p = k, s = k + 2` and
     `p = k − 2 ≥ 1, s = k`), then `a = b = 0`: as `r → ∞`, `|a| r^p ≤ B + |b| r^{−s} ≤ B + |b|`
     for `r ≥ 1` forces `a = 0` (take `r` large); then `|b| r^{−s} ≤ B` near `0` forces `b = 0`.
     (Use `zpow` or `rpow` as `eulerBasis` does.)
  2. *Mode coefficients.* For `k ≥ 1` and each type `l`, F3 `hasDerivAt_modeCoeff_of_reducedOp`
     with `I = Ioi 0`, `β = r⁻¹`, `γ = 0`, `g = 0` (`hψ` from `hq`, since `‖x‖ > 0 ↔ x ≠ 0`) gives
     `u = modeCoeff q k l`, `u' = modeCoeff (radialDeriv q) k l` with
     `u'' = 0 − (r⁻¹ + 2r⁻¹)u' + r⁻² M_{k,σ}(0) u` (`modeCoeff 0 k l r = 0`: integral of `0`).
     For type 1, `modeCoupling k 1 0 = eulerCoupling k` (`ext`, `modeCoupling_apply`), so
     `IsEulerSolution k (Ioi 0) u u'` (`r⁻¹ + 2r⁻¹ = 3/r`). For type 2 (`σ = −1`), K2
     `signFlip_modeCoupling` makes `J u` an Euler solution.
  3. *Bounds.* `‖modeCoeff q k l r‖ ≤ 4M`: each component is `π⁻¹∫_{−π}^{π}` of a function bounded
     by `M` (`intervalIntegral.norm_integral_le_of_norm_le_const`, `|cos|, |sin| ≤ 1`), and
     `‖v‖ ≤ |v₀| + |v₁|`. `J` is an isometry (K2 `norm_signFlip`).
  4. *Vanishing.* For `k ≥ 3`, steps 1–3 give `modeCoeff q k l r = 0`. For `k ∈ {1, 2}` and for
     mode `0`, `hmodes` (`angularMode q j r = 0` for `|j| < 3`) with F2
     `modeCoeff_eq_angularMode` (continuity of `q` on `sphere 0 r` from `hq`) and
     `modeZeroCoeff_eq_angularMode`. F5 `eq_zero_of_modeCoeff_eq_zero` on the circle of radius
     `‖x‖` gives `q x = 0`.
- **Audit** (fresh subagent, 14 Dec 2026): verdict *ready*; both statements true and
  machine-checked in scratch (std axioms). `k ≥ 3` is sharp (`e^{−2iθ}` and constants solve
  the model). Adequate for D8: E6's limit gives `hq` and `hM`.
- **Notes for D8 (glue not yet in the repo).** A lemma turning E6's operator
  `Δv + ∑ⱼ Bⱼ ∂ⱼv + Qv` into `reducedOp β γ` (also for D5, D7, D10), and one saying that
  `HasModesAtLeast` passes to locally uniform limits on `ℝ² \ {0}` and to dilations.
- **Size:** about 235 lines.
- **Mathlib:** `intervalIntegral.norm_integral_le_of_norm_le_const`, `tendsto_pow_atTop`,
  `ContDiffAt.continuousAt`, `ContinuousAt.continuousWithinAt`
- **Status:** proved (14 Dec 2026), axioms std · **Risk:** low

### D5 — Vanishing of whole-plane limits (radii `→ ∞`)
- **Lean:** `GLSolvability.IsBlowupSeq` (definition), `IsBlowupSeq.comp_strictMono`,
  `IsBlowupSeq.norm_le_one` · `Proof/ModeRemainder/Blowup.lean`;
  `GLSolvability.IsVortexProfile.blowup_tendstoUniformlyOn_of_tendsto_atTop`,
  `IsVortexProfile.blowup_tendsto_zero_of_tendsto_atTop` · `Proof/ModeRemainder/Contradiction.lean`
- **Statement:** Let `R_n → ∞` and `IsDiscSolution w R_n N_n G_n φ_n`, with `sup|ψ_n| ≤ 1` and
  `‖G_n‖_** → 0`. Then `ψ_n → 0` uniformly on compact subsets of `ℝ² \ {0}`.
- **Uses:** D2, D11, H3, F1, F3, F5, K2, G4, V12
- **Design** (autonomous, 15 Dec 2026). The setting of D5–D9 is a structure `IsBlowupSeq w R N G φ`
  (`Proof/ModeRemainder/Blowup.lean`, written by the orchestrator with its subsequence lemma): `Rₙ > 1`,
  `Nₙ ≥ 3`, `Gₙ` continuous with `‖Gₙ‖_** < ∞`, `IsDiscSolution w Rₙ Nₙ Gₙ φₙ`, `|ψₙ| ≤ 1` on
  `B_{Rₙ}`, `‖Gₙ‖_** → 0`. Conclusion `TendstoUniformlyOn (fun n ↦ psi w (φ n)) 0 atTop K` for
  compact `K ∌ 0`.
- **Proof.**
  1. *Subsequences.* If not, there are `ε > 0`, a subsequence and `yₙ ∈ K` with `|ψₙ(yₙ)| > ε`.
  2. *Limit.* D11 `linearizedOp_compactness` with `Ω = univ`, `Ωₙ = ball 0 Rₙ` (eventually
     contains each compact set), `|φₙ| = |W||ψₙ| ≤ 1` on `B_{Rₙ}`, `|Gₙ| ≤ ‖Gₙ‖_** → 0` uniformly
     (G4 `norm_le_of_normStarStar`), `g = 0`: a further subsequence `φₙ → φ`, `φ ∈ C²(ℝ²)`,
     `Lφ = 0`. D11 `tendstoLocallyUniformlyOn_psi`: `ψₙ → ψ = φ/(iW)` locally uniformly off `0`;
     `|ψ| ≤ 1`; D11 modes lemma: `HasModesAtLeast ψ 3 (Ioi 0)`.
  3. *Vanishing* (as D3 and D4). For `k ≥ 3` and each type, F1 + F3 on `I = Ioi 0` make the mode
     coefficient a solution of the homogeneous mode system; it is bounded by `4`, hence `O(r⁻¹)` at
     `0` and `O(1)` at `∞`, so H3 `higher_mode_kernel_trivial_of_sq_eq_one` kills it. Modes `< 3`
     vanish by step 2, and F5 gives `ψ = 0` off `0`.
  4. *Contradiction.* Uniform convergence on `K` to `0` against `|ψₙ(yₙ)| > ε`.
- **Audit** (fresh subagent, 15 Dec 2026, with D6): ready; true as written, proved in scratch
  (353 lines with D6, standard axioms). D11 is used as stated (`Ω = univ`, `Ωₙ = ball 0 Rₙ`,
  `g = 0`; modes on `univ \ {0}`, `s = Ioi 0`). Added: `IsBlowupSeq.norm_le_one` (`|φₙ| ≤ 1` at the
  origin needs continuity, as `psi w φ 0 = 0`), and the corollary
  `blowup_tendsto_zero_of_tendsto_atTop` (D5 and D6 in D7's form, so D9 treats both radius cases
  alike). The design's G4 lemma is `IsVortexProfile.norm_le_of_normStarStar` (whole plane).
- **Status:** proved (15 Dec 2026), axioms std · **Risk:** low

### D6 — Outer vanishing (radii `→ ∞`)
- **Lean:** `GLSolvability.IsVortexProfile.exists_blowup_outer` ·
  `Proof/ModeRemainder/Contradiction.lean`
- **Statement:** In the setting of D5, `sup_{ρ₀ ≤ r < R_n}|ψ_n| → 0`.
- **Uses:** R8, D5, G4, F1, F2
- **Design** (autonomous, 15 Dec 2026). `∃ ρ₀ ≥ 2, ∀ R N G φ, IsBlowupSeq … → Rₙ → ∞ → ∀ ε > 0,
  ∀ᶠ n, ∀ x, ρ₀ ≤ ‖x‖ → ‖x‖ < Rₙ → ‖ψₙ x‖ ≤ ε`; `ρ₀` is R8's.
- **Proof:** Apply R8 `annulus_coupled_estimate` with `ρ = ρ₀` once `Rₙ > ρ₀`. Its hypotheses
  come from `IsDiscSolution`: `ψₙ` continuous on the closed annulus (`φₙ` continuous on `B̄_{Rₙ}`,
  `W ≠ 0` there), `C²` inside (`contDiffAt_psi`), `reducedOp ψₙ = psi w Gₙ` (F1
  `linearizedOp_eq_iff`), `ψₙ = 0` on `|x| = Rₙ`, the finite-sum and mode-`0` clauses (mono from
  `Ioc 0 Rₙ` and `Ioi 0` to `Icc ρ₀ Rₙ`). Data: `r²|Re h| ≤ ‖Gₙ‖_**`, `|Im h| ≤ ‖Gₙ‖_**` (G4), and
  the inner trace `sup_{|x| = ρ₀}|ψₙ| → 0` by D5 (`K = sphere 0 ρ₀`).
- **Audit** (fresh subagent, 15 Dec 2026, with D5): ready; proved in scratch. Uses every clause
  of `IsDiscSolution` except the bound on `ψ`; R8 needs the finite-sum clause on the closed
  interval up to `R`, so it stays on `Ioc 0 R`.
- **Status:** proved (15 Dec 2026), axioms std · **Risk:** low

### D7 — Bounded-radius case
- **Lean:** `GLSolvability.IsVortexProfile.blowup_tendsto_zero_of_tendsto` ·
  `Proof/ModeRemainder/BoundedRadius.lean`
- **Statement:** Let `1 < R_n → R_∞ < ∞` and `IsDiscSolution w R_n N_n G_n φ_n`, with
  `sup|ψ_n| ≤ 1` and `‖G_n‖_** → 0`. Then `ψ_n → 0` uniformly on `{ε ≤ r < R_n}` for each `ε > 0`.
- **Uses:** D2, D5, D11, D3, E7, G4, V7
- **Design** (autonomous, 15 Dec 2026). For `IsBlowupSeq` (D5) with `Rₙ → R'`: `∀ δ > 0, ∀ᶠ n,
  ∀ x, ε ≤ ‖x‖ → ‖x‖ < Rₙ → ‖ψₙ x‖ ≤ δ`.
- **Proof.**
  1. *Barrier.* E7 `boundary_distance_barrier` (`Λ = 0`, `c₀ = 1`, `s = 1`, `b = 0`, `c = 0`) for
     each real component `v` of `φₙ` on `Ω = ball 0 Rₙ`, with `Δv = f`, `f` the component of
     `Gₙ − (1 − |W|²)φₙ + 2⟪W, φₙ⟫W` (`|f| ≤ ‖Gₙ‖_** + 3`, `|v| ≤ 1`), the exterior disc
     `B(z, 1)`, `z = (1 + 1/Rₙ) y` for `y = Rₙ x/|x|`: every `x` with `Rₙ − 1 < |x| < Rₙ` is on the
     inner normal at `y`, so `|φₙ(x)| ≤ C(Rₙ − |x|)`; for `|x| ≤ Rₙ − 1` it holds as `|φₙ| ≤ 1`.
     `C` is uniform for all large `n` (once `‖Gₙ‖_** ≤ 1`).
  2. *Limit.* D11 on `Ω = ball 0 R'` (`Ωₙ = ball 0 Rₙ`, `R' ≥ 1`): along a subsequence `φₙ → φ`,
     `Lφ = 0`, `|φ(x)| ≤ C(R' − |x|)`, `|ψ| ≤ 1`, modes `≥ 3` on `Ioo 0 R'`; D3
     `eqOn_zero_of_disc_of_le` gives `φ = 0` on `B_{R'}`.
  3. *Contradiction.* If `|ψₙ(yₙ)| > δ` with `ε ≤ |yₙ| < Rₙ` along a subsequence: if
     `Rₙ − |yₙ| → 0` (sub-subsequence), step 1 and `|W| ≥ w(ε) > 0` give `|ψₙ(yₙ)| → 0`;
     otherwise `yₙ → y` with `ε ≤ |y| < R'` and the locally uniform convergence of step 2 (D11
     `tendstoLocallyUniformlyOn_psi`) gives `ψₙ(yₙ) → 0`.
- **Audit** (fresh subagent, 15 Dec 2026): ready; true as written (including `R' = 1`), proved in
  scratch (341 lines, standard axioms). E7 once with `Λ = 0`, `c₀ = 1`, `a = s = U = 1`, the
  exterior disc centred at `(Rₙ + 1) x/|x|`; `Δ Re φ = Re Δφ`
  (`ContDiffAt.laplacian_CLM_comp_left`).
  Step 3: first `yₙ → y'`, then `|y'| = R'` (barrier) or `|y'| < R'` (limit). `|W(yₙ)| ≥ w(ε)` by
  V7's monotonicity. Uses `IsBlowupSeq.norm_le_one` (D5's file).
- **Status:** proved (15 Dec 2026), axioms std · **Risk:** low

### D8 — No concentration at the origin
- **Lean:** `GLSolvability.IsVortexProfile.blowup_no_concentration` ·
  `Proof/ModeRemainder/Origin.lean`; `reducedOp_eq_sum`, `reducedOp_comp_smul` ·
  `Proof/ModeRemainder/Rescaling.lean`
- **Statement:** In the settings of D5 and D7, there are no `x_n → 0` with `|ψ_n(x_n)| ≥ 1/2`.
- **Uses:** D2, D11, E6, D4, F1, V12, G4
- **Design** (autonomous, 15 Dec 2026). For `IsBlowupSeq` (D5), any radii: `xₙ ≠ 0`, `|xₙ| < Rₙ`,
  `xₙ → 0` ⇒ `¬ ∀ n, 1/2 ≤ |ψₙ(xₙ)|` (D9 applies it to subsequences).
- **Proof.**
  1. *Rescaling.* `λₙ = |xₙ| → 0`, `qₙ(y) = ψₙ(λₙ y)` on `0 < |y| < Rₙ/λₙ` (→ ∞). F1: `ψₙ` solves
     `reducedOp (w'/w) w² ψₙ = psi w Gₙ`; then `qₙ` solves
     `reducedOp βₙ γₙ qₙ = λₙ² (psi w Gₙ)(λₙ·)`
     with `βₙ(r) = λₙ w'(λₙ r)/w(λₙ r)`, `γₙ(r) = λₙ² w(λₙ r)²`.
  2. *E6 form.* `reducedOp β γ q = Δq + ∑ⱼ Bⱼ ∂ⱼq + Q q` with `Bⱼ(y) = 2β(|y|) yⱼ/|y| • id` plus the
     angular part `2i |y|⁻² (−y₁, y₀)ⱼ •` (multiplication by `i` as `ℂ →L[ℝ] ℂ`) and
     `Q(y) z = −2i γ(|y|) Im z` (a glue lemma, from `reducedOp`'s definition and `fderiv` along
     `x/|x|` and `(−x₁, x₀)`).
  3. *Convergence of coefficients* on compacts of `ℝ² \ {0}`: `r ↦ r w'(r)/w(r) → 1` as `r → 0⁺`
     (V8, V12), so `βₙ → 1/r`; `γₙ → 0` (`w ≤ 1`); the forcing is at most
     `λₙ² C ‖Gₙ‖_** /(λₙ |y|) → 0` (G4, for `λₙ|y| ≤ 2`). Limits Hölder (smooth off `0`).
  4. *Limit.* E6 on `Ω = ℝ² \ {0}`, `Ωₙ = {0 < |y| < Rₙ/λₙ}`, `|qₙ| ≤ 1`: `q ∈ C²(ℝ² \ {0})`
     solves the model `reducedOp (fun r ↦ r⁻¹) 0 q = 0`, `|q| ≤ 1`, modes `≥ 3` (D11), so `q = 0`
     by D4 `eq_zero_of_reducedOp_model_eq_zero`; but `xₙ/λₙ → e` (unit circle, subsequence) and
     `|qₙ(xₙ/λₙ)| ≥ 1/2` give `|q(e)| ≥ 1/2`.
- **Audit** (fresh subagent, 15 Dec 2026): ready; true as written, proved in scratch (about 500
  lines, standard axioms). The glue is public in a new file `Proof/ModeRemainder/Rescaling.lean`:
  `reducedOp` in E6's form (`reducedOp_eq_sum`, no hypotheses) and under rescaling
  (`reducedOp_comp_smul`, `c > 0`), with the coefficient bounds and Hölder facts. Step 4 needs no
  subsequence: the limit is `0` uniformly on the unit circle. V8 enters through V12's
  `exists_logDeriv_bounds` (`|w'/w − 1/r| ≤ C r`). `hxR` is redundant (kept in the signature).
- **Size:** about 500 lines in two files.
- **Status:** proved (15 Dec 2026), axioms std · **Risk:** med

### D9 — Paper Proposition 5.6: estimate uniform in `R` and `N`
- **Lean:** `GLSolvability.IsVortexProfile.finite_mode_uniform_estimate` ·
  `Proof/ModeRemainder/Uniform.lean`
- **Statement:** There is `C` such that every D2-solution satisfies
  `sup_{0<|x|<R}|ψ| ≤ C‖G‖_**` for all `R > 1` and `N ≥ 3`.
- **Uses:** D2, D5, D6, D7, D8, G4
- **Design** (autonomous, 15 Dec 2026). `∃ C ≥ 0, ∀ R N G φ, 1 < R → 3 ≤ N → Continuous G →
  normStarStar w G ≠ ⊤ → IsDiscSolution w R N G φ → ∀ x ∈ ball 0 R, ‖psi w φ x‖ ≤ C ‖G‖_**`.
- **Proof.** By contradiction with `C = n`: data `Rₙ, Nₙ, Gₙ, φₙ` and `xₙ` with `|ψₙ(xₙ)| >
  n‖Gₙ‖_**`. Normalize by `Mₙ = sup_{B_{Rₙ}} |ψₙ| >
  0` (finite by `IsDiscSolution`): `IsDiscSolution`
  and the norms are real-homogeneous (G4 `psi_smul`, `normStarStar_smul`; a scaling lemma for the
  predicate), giving an `IsBlowupSeq` (`‖Gₙ‖_**/Mₙ < 1/n`) and `yₙ ∈ B_{Rₙ}` with
  `|ψₙ(yₙ)| ≥ 1/2` (so `yₙ ≠ 0`, as `psi w φ 0 = 0`). Subsequences (`IsBlowupSeq.comp_strictMono`):
  if `yₙ → 0` along one, D8; otherwise `|yₙ| ≥ ε` eventually; if `Rₙ` is unbounded, take `Rₙ → ∞`:
  `|yₙ| ≤ ρ₀` frequently contradicts D5 on `{ε ≤ |x| ≤ ρ₀}`, `|yₙ| ≥ ρ₀` eventually contradicts D6;
  if `Rₙ` is bounded, `Rₙ → R'` along a subsequence (Bolzano–Weierstrass) and D7 contradicts.
- **Audit** (fresh subagent, 15 Dec 2026, with D10): ready; true as written, proved in scratch
  (178 lines, standard axioms apart from D8's stub). `psi w φ 0 = 0` makes `yₙ ≠ 0`; D8's `¬ ∀`
  form and D7's form suffice (subsequences by `MapClusterPt.tendsto_subseq`,
  `IsCompact.tendsto_subseq'`).
- **Size:** about 150 lines.
- **Status:** proved (15 Dec 2026), axioms std · **Risk:** low

### D10 — Paper Proposition 5.1 (existence part), Note §7(f)
- **Lean:** `GLSolvability.IsVortexProfile.high_mode_solvability` ·
  `Proof/ModeRemainder/PlaneLimit.lean`
- **Statement:** For locally Hölder `H` with modes `≥ 3` and `‖H‖_** < ∞` there is
  `φ ∈ C²(ℝ²)` with `Lφ = H` and `sup_{x≠0}|ψ| ≤ C‖H‖_**`.
- **Uses:** D2, D9, D11, F8
- **Design** (autonomous, 15 Dec 2026). T9's form: `∃ C ≥ 0, ∀ H, LocallyHolder H → normStarStar w
  H ≠ ⊤ → HasModesAtLeast (psi w H) 3 (Ioi 0) → ∃ φ, ContDiff ℝ 2 φ ∧ (∀ x, Lφ x = H x) ∧
  ∀ x ≠ 0, ‖psi w φ x‖ ≤ C ‖H‖_**` (X1 feeds it `highModeRemainder h`, F6).
- **Proof:** For `j`, take `Rⱼ = j + 2`, `Nⱼ = j + 3`, `Gⱼ = fejerTruncation Nⱼ H` (F8: locally
  Hölder, `‖Gⱼ‖_** ≤ ‖H‖_**`, finite sum of modes `3..Nⱼ`, `Gⱼ → H` locally uniformly; `H 0 = 0`
  by `eq_zero_of_hasModesAtLeast`), `φⱼ` from D2. D9: `|ψⱼ| ≤ C‖H‖_**` on `B_{Rⱼ}`, so
  `|φⱼ| ≤ C‖H‖_**`. D11 `linearizedOp_compactness` with `Ω = univ`, `Ωⱼ = ball 0 Rⱼ`, `g = H`
  (Hölder): `φ ∈ C²(ℝ²)`, `Lφ = H`; `ψⱼ → ψ` off `0` (D11), so `|ψ| ≤ C‖H‖_**`.
- **Audit** (fresh subagent, 15 Dec 2026, with D9): ready; true as written, proved in scratch
  (138 lines). The bound on `|φⱼ|` at the origin needs continuity (`ψⱼ(0) = 0`); `H 0 = 0`, D11's
  `ψ`-convergence and G4 are not needed (pointwise convergence suffices).
- **Size:** about 110 lines.
- **Status:** proved (15 Dec 2026), axioms std · **Risk:** low

### D11 — Compactness for `L` and limits of modes (glue for D5–D10)
- **Lean:** `GLSolvability.IsVortexProfile.linearizedOp_compactness`,
  `IsVortexProfile.tendstoLocallyUniformlyOn_psi`, `hasModesAtLeast_of_tendstoLocallyUniformlyOn`,
  `tendsto_angularMode`, `angularMode_comp_smul`, `LocallyHolder.holder_nhds` ·
  `Proof/ModeRemainder/Limits.lean`
- **Statement:** E6 for `L` (subsequence, `C²` limit solving `Lφ = g` on `Ω`); `φᵢ/(iW)` converges
  locally uniformly on `Ω \ {0}` when `φᵢ` does on `Ω`; modes `≥ m` pass to locally uniform limits
  of continuous functions on circles inside `Ω`.
- **Uses:** E6, F2, S4, V9
- **Design** (autonomous, 15 Dec 2026). New node, split off D5, D7 and D10 (the glue noted at D4:
  "E6's operator form to the D-chapter, and `HasModesAtLeast` under limits"). `L` in E6's form:
  `F = ℂ`, `B = 0`, `Q x = (1 − |W x|²) • id − 2 (⟪W x, ·⟫_ℝ) • W x` as `ℂ →L[ℝ] ℂ`.
- **Proof.**
  1. *Compactness.* Rewrite `linearizedOp w φ x = Δφ x + ∑ⱼ 0 + Q x (φ x)`. `Q` is the same for
     every `n` (constant sequence, `tendstoLocallyUniformlyOn_const`), continuous, and Hölder
     near each point: `vortex w` is `C^∞` (`IsVortexProfile.contDiff_vortex`), so `Q` is `C¹`,
     hence locally Lipschitz (`ContDiffAt.exists_lipschitzOnWith`), hence Hölder with exponent `1`
     on a ball (`LipschitzOnWith.holderOnWith`). Apply E6 `elliptic_compactness`; convert back.
  2. *Quotients.* `psi w φ = φ · (iW)⁻¹` with `(iW)⁻¹` continuous on `{0}ᶜ` (`vortex_ne_zero`);
     locally uniform convergence is preserved by multiplication by a function continuous on the
     (open) set: on a compact neighbourhood the factor is bounded.
  3. *Modes.* For `r ∈ s` the circle is compact in `Ω`, so `qᵢ ∘ polar r → q' ∘ polar r`
     uniformly on `[−π, π]`; `q'` is continuous on `Ω` (uniform limit, `TendstoLocallyUniformlyOn
     .continuousOn`); Fourier coefficients converge (`|∫ (f − g) e| ≤ 2π sup|f − g|`), so
     `angularMode q' j r = lim angularMode (qᵢ) j r = 0` for `|j| < m`.
- **Audit** (fresh subagent, 15 Dec 2026): ready; true as written (the modes lemma per circle,
  since the consumers' `ψₙ` live on discs), proved in scratch (261 lines, standard axioms). Added
  public: `tendsto_angularMode` (modes converge under uniform convergence on a circle),
  `angularMode_comp_smul` (D8's rescaling), `LocallyHolder.holder_nhds` (D10).
- **Size:** about 260 lines.
- **Status:** proved (15 Dec 2026), axioms std · **Risk:** low

---

## Chapter X — Assembly and targets (layers 7–8)

### X1 — Assembly of the modes
- **Lean:** `GLSolvability.IsVortexProfile.exists_solution_of_orthogonal`,
  `IsVortexProfile.exists_solution` · `Proof/Assembly.lean`
- **Statement:** For locally Hölder `h` with `‖h‖_** < ∞`, write
  `h = h⁰ + h¹₁ + h²₁ + h¹₂ + h²₂ + H` (F6) and add the solutions from Z7, T9/T10 or T11, H8 and
  D10. Under `SatisfiesOrthogonality w h` the sum satisfies `‖φ‖_* ≤ C‖h‖_**`. In general it
  satisfies the bounds of Theorem B, using `log² r ≤ Cr` for `r ≥ 2`.
- **Uses:** F6, F7, Z7, T9, T10, T11, H8, D10, G4, S4
- **Design** (autonomous, 15 Dec 2026). X1 proves, for one profile, exactly the bodies of the
  frozen `TheoremA` and `TheoremB` (`∃ C : ℝ≥0, 0 < C ∧ …`), so X2 and X3 are one line each
  (`fun _ hw ↦ hw.exists_solution_of_orthogonal`, written by the orchestrator in
  `MainTheorems/TheoremA.lean`, `MainTheorems/TheoremB.lean`).
- **Proof.**
  1. *Pieces* (F6, `Proof/Fourier/LowModes*.lean`): `h = modeZeroProjection h + ∑_{k ∈ {1, 2}, l}
     lowModeProjection k l h + highModeRemainder h` (`eq_add_highModeRemainder`); each piece is
     locally Hölder (`locallyHolder_*`), with `‖·‖_** ≤ C₀ ‖h‖_**` (`normStarStar_*_le`), and has
     the right mode form (`psi_modeZeroProjection_polar`, `psi_lowModeProjection_polar`,
     `hasModesAtLeast_highModeRemainder`).
  2. *Solutions:* Z7 `mode_zero_solvability`; mode one: Theorem A, T9 and T10 with the
     orthogonality of the pieces (F7 `integral_inner_lowModeProjection_one`, `_two`, from
     `SatisfiesOrthogonality` at `j = 1`, `j = 0`); Theorem B, T11; H8 `mode_two_solvability`;
     D10 `high_mode_solvability`. The bounds `|ψ| ≤ C‖·‖_**` of H8, D10 become `‖·‖_*` bounds by
     T9's `normStar_le_of_norm_psi_le`.
  3. *Sum:* `φ = ∑ φᵢ` is `C²`, `Lφ = ∑ hᵢ = h` (`linearizedOp_finset_sum`, H8), `psi` is additive
     (G4 `psi_add`), `normStar` subadditive (`normStar_add_le`).
  4. *Theorem B bounds:* from `‖φᵢ‖_*` (Z7): `|ψ| ≤ ‖φ‖_*` on `(0, 2]`, `|ψ₁| ≤ ‖φ‖_* log² r ≤
     C r ‖φ‖_*`, `|ψ₂| ≤ ‖φ‖_*` for `r ≥ 2`; from T11 directly; from H8, D10 `|ψ| ≤ C‖·‖_**`.
     Convert to the `ENNReal` form (`⨆`, `‖·‖ₑ`). `C > 0`: take `max C 1`.
- **Audit** (fresh subagent, 15 Dec 2026): ready; true as written, proved in scratch (268 lines;
  standard axioms apart from D10's stub). Type 1 goes with `j = 1`, type 2 with `j = 0`; the
  integrability parts of `SatisfiesOrthogonality` are not needed (F7 gets them from `‖h‖_** < ∞`).
  Mode `0` in Theorem B: `log² r ≤ 4r` for `r ≥ 1`. One shared lemma solves `Lφ = h − h¹₁ − h²₁`
  (modes `0`, `2`, `≥ 3`) with `‖φ‖_* ≤ C‖h‖_**` for both theorems; X2 and X3 typecheck as
  one-liners.
- **Size:** about 260 lines.
- **Status:** proved (15 Dec 2026), axioms std · **Risk:** low

### X2 — Theorem A
- **Lean:** `GLSolvability.theoremA : TheoremA` ·
  `MainTheorems/TheoremA.lean`
- **Uses:** X1, S11
- **Design** (autonomous, 15 Dec 2026). Written by the orchestrator: `theorem theoremA : TheoremA
  := fun _ hw ↦ hw.exists_solution_of_orthogonal` (X1 proves the body of the frozen statement for
  each profile); X1's audit checked that it typechecks.
- **Status:** proved (15 Dec 2026), axioms std · **Risk:** low

### X3 — Theorem B
- **Lean:** `GLSolvability.theoremB : TheoremB` · `MainTheorems/TheoremB.lean`
- **Uses:** X1, S12
- **Design** (autonomous, 15 Dec 2026). Written by the orchestrator: `theorem theoremB : TheoremB
  := fun _ hw ↦ hw.exists_solution`; X1's audit checked that it typechecks.
- **Status:** proved (15 Dec 2026), axioms std · **Risk:** low

### X4 — Theorem V
- **Lean:** `GLSolvability.theoremV` · `MainTheorems/TheoremV.lean`
- **Uses:** V13, S9
- **Status:** proved (14 Dec 2026), axioms std. A scratch copy of `Challenge.lean` closes
  `GLChallenge.isVortexProfile_exists_unique` from `theoremV` (std axioms) · **Risk:** low

### X5 — Corollary V′
- **Lean:** `MainTheorems/CorollaryV.lean`
- **Uses:** V14, S10
- **Status:** proved (13 Dec 2026), axioms std · **Risk:** low

### X6 — `Solution.lean` and comparator check
- **Lean:** `Solution.lean` (top level)
- **Statement:** `Solution.lean` is `Challenge.lean` verbatim, with `public import GLSolvability`
  added after `public import Mathlib`, and each `sorry` replaced by a short bridge from X2–X5.
  - The bridge for Theorems A and B and Corollary V′ is
    `GLSolvability.theoremA w ((isVortexProfile_iff_library w).1 hw)`, and similarly for the
    others. Theorem V converts `IsVortexProfile` in both directions.
  - `isVortexProfile_iff_library` converts the two structures field by field and is stated in
    `Solution.lean` itself.

  The comparator checks that the statements and the definitions they use are identical, and that
  only `propext`, `Classical.choice` and `Quot.sound` are used. `scripts/check_statements.sh`
  already guarantees the precondition: importing the library leaves `Challenge.lean`'s terms
  unchanged. The bridge was tested on 12 Dec 2026 against hypotheses
  `TheoremV`, `CorollaryV`, `TheoremA` and `TheoremB`.
- **Uses:** X2, X3, X4, X5, X8
- **Design** (autonomous, 15 Dec 2026). Written by the orchestrator as specified:
  `Challenge.lean` verbatim plus `import GLSolvability` (`public import` since Decision 10), the
  lemma `isVortexProfile_iff_library`
  after the structure, and the four one-line bridges (`diff Challenge.lean Solution.lean` shows
  nothing else). `lake env lean Solution.lean` compiles, and `#print axioms` of the four theorems
  shows only `propext`, `Classical.choice`, `Quot.sound`. CI compiles `Solution.lean` and checks
  these axioms with `scripts/check_solution.sh` (15 Dec 2026); the external comparator is not
  installed here and has not been run. **16 Dec 2026:** the fifth theorem (S13) is closed the
  same way, `GLSolvability.nondegeneracy w ((isVortexProfile_iff_library w).1 hw) φ hφ hbdd hL`,
  and `check_solution.sh` checks all five. `comparator.json` (16 Dec 2026) names the modules
  `Challenge` and `Solution`, the five theorems and the axioms `propext`, `Quot.sound`,
  `Classical.choice`. It has no `definition_names`: that key is for `sorry` holes, and the
  comparator checks only the type of a listed definition. The eight definitions of
  `Challenge.lean` are reached from the theorem statements, so the comparator compares them in
  full (checked with a closure computation over the statements). To run it, `lake build Challenge`
  and `lake build Solution` must resolve: `lakefile.toml` declares both as libraries (16 Dec 2026,
  with the author's approval), and both build. `Challenge` gives its five `sorry` warnings,
  `Solution` none. Since then `mk_all` needs `--lib GLSolvability`, as a bare `mk_all` also
  looks for folders `Challenge/` and `Solution/`.
- **Status:** proved (15 Dec 2026), axioms std. The comparator (`.github/workflows/comparator.yml`)
  passed on 18 Dec 2026 with Lean v4.33.1 (run 50250269009, commit `842ec36`) and with Lean v4.37.0
  (run 50301313140, commit `aad7bb6`) · **Risk:** low


### X7 — Whole-plane nondegeneracy (Note (A1))
- **Lean:** `GLSolvability.IsVortexProfile.exists_eq_of_linearizedOp_eq_zero`,
  `IsVortexProfile.mode_one_kernel_two`, `norm_modeZeroCoeff_le_of_circle`,
  `modeCoeff_eq_add_of_slice`, `modeZeroCoeff_eq_add_of_slice`, `modeCoeff_const`,
  `modeZeroCoeff_const` · `Proof/Kernel.lean`
- **Statement:** If `φ ∈ C²(ℝ²)` is bounded and `Lφ = 0` on `ℝ²`, then
  `φ = a iW + b ∂_{x₁}W + c ∂_{x₂}W` on `ℝ²` for some real `a, b, c`.
- **Uses:** K1, F1, F2, F3, F5, G2, V10, V12, V14, Z8, T1, T4, K2, H3
- **Design** (16 Dec 2026). X7 proves the body of `Nondegeneracy` for one profile, so X8 is one
  line. The mode-1 type-2 kernel (T4 through K2) is a public lemma of this file.
- **Proof.**
  1. *Bounds.* For `x ≠ 0`, `|ψ(x)| = |φ(x)|/w(|x|) ≤ M/(c min(|x|, 1))` (V14 `norm_vortex_eq`,
     V12 `exists_bound_min`). The mode coefficients at radius `r` (means over the circle against
     `cos kθ`, `sin kθ` or `1`) have norm `≤ 4M/(c min(r, 1))` (F2 `norm_modeCoeff_le_of_circle`;
     likewise for `modeZeroCoeff`), so they are `O(r⁻¹)` at `0` and `O(1)` at `∞`.
  2. *Mode equations* (as in D5, step 3). F1 `linearizedOp_eq_iff` with `h = 0` gives
     `reducedOp (w'/w) w² ψ = 0` off `0`, and `ψ` is `C²` there (`contDiffAt_psi`). F3
     `hasDerivAt_modeCoeff_of_reducedOp` on `Ioi 0` makes `modeCoeff ψ k l` a solution of
     `IsModeSolution w k l.sign (Ioi 0) 0`, and `hasDerivAt_modeZeroCoeff_of_reducedOp` makes
     `modeZeroCoeff ψ` one of `IsModeSolution w 0 1 (Ioi 0) 0`.
  3. *Modes `k ≥ 2`* vanish by H3 `higher_mode_kernel_trivial_of_sq_eq_one`.
  4. *Mode `1`.* Type 1: T4 `mode_one_kernel` gives `modeCoeff ψ 1 one = c • z₁₁` (T1
     `translationSol`). Type 2: K2 `isModeSolution_two_iff` makes `J ∘ u` a type-1 solution with
     the same norms (`norm_signFlip`), so `modeCoeff ψ 1 two = b • J z₁₁`.
  5. *Mode `0`.* Z8: `modeZeroCoeff ψ = (a, 0)`.
  6. *The candidate.* `Φ = a iW − b ∂_{x₁}W + c ∂_{x₂}W` is smooth (V10). By G2, at `r e^{iθ}`,
     `Φ/(iW) = a + modeProfile 1 one (c • z₁₁ r) θ + modeProfile 1 two (b • J z₁₁ r) θ`:
     `−b ∂_{x₁}W/(iW) = b r⁻¹ sin θ + i b (w'/w) cos θ` with `J z₁₁ = (r⁻¹, w'/w)`, and
     `c ∂_{x₂}W/(iW) = c r⁻¹ cos θ − i c (w'/w) sin θ` with `z₁₁ = (r⁻¹, −w'/w)`.
  7. *Fourier uniqueness.* `χ = φ − Φ` is `C²` and `χ/(iW) = ψ − Φ/(iW)` off `0`. The mode
     coefficients are linear on functions continuous on the circle. F2 `modeCoeff_modeProfile`
     and the means of a constant (`∫ cos kθ = ∫ sin kθ = 0` over `[−π, π]` for `k ≥ 1`) give the
     coefficients of `Φ/(iW)`: `(a, 0)` in mode `0`, `c • z₁₁` and `b • J z₁₁` in mode `1`,
     `0` otherwise. These are those of `ψ`, so every coefficient of `χ/(iW)` vanishes at every
     `r > 0`, F5 `eq_zero_of_modeCoeff_eq_zero` gives `χ/(iW) = 0`, and `χ = 0` off `0`.
  8. *Origin.* `χ` is continuous and vanishes on the dense set `ℝ² \ {0}`, so `χ = 0`.
     The witness of the statement is `(a, −b, c)`.
- **Audit** (fresh subagent, 16 Dec 2026): ready with glue fixes: a `modeZeroCoeff` bound and the
  linearity and constant-slice lemmas are new (written here); `ψ` is `C²` off `0` by
  `contDiffAt_psi`.
- **Size:** 347 lines.
- **Status:** proved (16 Dec 2026), axioms std · **Risk:** low

### X8 — Nondegeneracy
- **Lean:** `GLSolvability.nondegeneracy : Nondegeneracy` · `MainTheorems/Nondegeneracy.lean`
- **Uses:** X7, S13
- **Design** (16 Dec 2026). Written by the orchestrator:
  `fun _ hw _ hφ hb hL ↦ hw.exists_eq_of_linearizedOp_eq_zero hφ hb hL`.
- **Status:** proved (16 Dec 2026), axioms std · **Risk:** low

---

## 3. Author decisions (12–18 Dec 2026)

**Decision 1: `Challenge.lean` is frozen** (approved). No agent may modify its definitions or
theorem statements.
- Its SHA-256 is recorded in `Challenge.lean.sha256`, and CI enforces it.
- The interpretive choices approved with it:
  1. `h` is locally Hölder, and `φ ∈ C²(ℝ²)` solves `Lφ = h` pointwise. The paper does not state
     the regularity of `h` or the notion of solution.
  2. Orthogonality takes the real part inside the integral, `∫ Re(h ∂ⱼW̄) = 0`, and requires only
     that integrand to be integrable. The paper's `Re ∫ h ∂ⱼW̄` need not exist when
     `‖h‖_** < ∞`, so this is a strict generalisation.
  3. The theorems quantify over every `w` with `IsVortexProfile w`, and Theorem V supplies
     existence and uniqueness. Consequently Theorems A and B, and Corollary V′, depend on V6.
  4. Theorem B adds `sup_{0<|x|≤2}|ψ| ≤ C‖h‖_**`, which Remark 1.2 does not state. It follows from
     Remark 3.9 and (4.17).
  5. Suprema involving `ψ` exclude the origin, where `ψ` is undefined.
- Changes since the freeze. Each was approved by the author, none changed an existing definition
  or statement, and each time the hash was regenerated.
  1. 16 Dec 2026: the nondegeneracy theorem added as a fifth statement (Decision 9).
  2. 16 Dec 2026: the file converted to a Lean module, in its header only (Decision 10).
  3. 17 Dec 2026: a new version uploaded by the author. It has shorter docstrings without the
     note's numbering, drops the module docstring's list of conventions and the section comments,
     and moves the nondegeneracy theorem from Section 5 to Section 3, before the norms. Apart from
     comments, the code changed only by that move. `Solution.lean` was then synced with it.

**Decision 2: positivity of every profile (V6)** (resolved). The author supplied Hervé–Hervé [9]
and Chen–Elliott–Qi [1] (`refs/`, git-ignored).
- V6 is now proved by the reflection argument of [9, Prop. 3] (also [1, Lemma 5.4]), applied once
  at the last zero of `w`. It uses only V5 and the new node V15.
- Two fresh-subagent audits found no critical or major problem (§5).

**Decision 3: errata** (approved). E-1 (T3, Lemma 3.6), E-2 (H1, Lemma 4.5 at `k = 2`) and E-3
(Z6, the page-8 sign) are recorded, with derivations, in `ERRATA_AND_DEVIATIONS.md`. None touches
a frozen statement. T3, H1 and Z6 are unblocked.
- On 18 Dec 2026 the author classified the choice of `z₂,₁` and `z₂,ₖ` in the proofs of
  Propositions 3.4 and 4.4 (nodes T5, H4) as an expository point, not an erratum: the intended
  choice is clear but not written out. It is recorded in Part 2 of `ERRATA_AND_DEVIATIONS.md`.

**Decision 4: Lemma 3.5** (approved). The resonance flag is dropped. Node T2 records why (3.12) has
no resonance.

**Decision 5: Lean architecture** (approved; implemented with one change, which the author
approved on 13 Dec 2026).
`GLSolvability/Statements/` holds a verbatim copy of each of the eight definitions and four
`Prop`-valued statements, one per file.
- **Change from the proposal:** the copies live in the namespace **`GLSolvability`**, not
  `GLChallenge`. `Solution.lean` repeats `Challenge.lean` verbatim and closes its theorems from
  the library.
- The proposal (importing shared `GLChallenge` constants into `Solution.lean`) cannot give the
  comparator identical terms: Lean's auxiliary proof constants are named per module. Chapter S
  explains this, and CI checks both halves.

**Decision 6: the LaTeX blueprint** (retired).
- `blueprint/` was removed; its last version is in commit `1927c87`.
- This file is the single source of truth.

**Decision 7: CI** (implemented in `.github/workflows/build-project.yml`). It:
- checks the SHA-256 of `Challenge.lean`;
- checks that every `.lean` file is a module within the size limits (`scripts/check_layout.py`,
  Decision 10);
- fails if `GLSolvability.lean` is out of date (`mk_all --check --lib GLSolvability`, without
  the `|| echo`);
- builds the library;
- builds `Challenge` and `Solution` as Lake targets, as the comparator does
  (`lake build Challenge Solution`);
- compiles `Challenge.lean` and `Solution.lean`;
- checks that the five theorems of `Solution.lean` use only the standard axioms
  (`scripts/check_solution.sh`, node X6);
- runs `scripts/check_statements.sh`.

It runs on pushes and pull requests to `main` that change a `.lean` file, the hash file, the
scripts, the workflow itself, `lean-toolchain`, `lakefile.toml` or `lake-manifest.json`, and can be
started by hand. Changes to Markdown or TeX files alone do not start it.

A separate workflow, `.github/workflows/comparator.yml`, started by hand, runs Lean's comparator
on `Challenge.lean` and `Solution.lean` with `comparator.json`, on a fresh runner and in the
comparator's sandbox (added 18 Dec 2026 at the author's request).

On 18 Dec 2026, at the author's request, the project moved from Lean and Mathlib v4.33.1 to
v4.37.0, the newest Mathlib release (Lean's toolchain matches Mathlib's exactly). `Challenge.lean`
compiled unchanged, so it, its hash, `Solution.lean` and chapter S are as before. The library
needed only renamed lemmas and tactic adjustments, and no statement changed in substance: Mathlib
moved the Fourier coefficients into the `AddCircle` namespace, so the lemmas that mention them
(in `Preliminaries/Analysis/Fourier/`, `Proof/Fourier/` and `Proof/Elliptic/AnnulusDirichlet.lean`)
now name `AddCircle.fourierCoeffOn` and `AddCircle.fourier`, the same definitions.
Since then `comparator.yml` runs `lake comparator`, which is part of Lean since v4.35.0 and
sandboxes the build with bubblewrap; it replaces the standalone comparator v4.33.0 used for run
50250269009. It passed on `main` in run 50301313140 (commit `aad7bb6`).

**Decision 8: the type of mode vectors** (approved 13 Dec 2026). Mode vectors `(u₁, u₂)` in
chapters F, K, Z, T and H, the real mode coefficients of F2 and the solutions of the radial
systems, have type `EuclideanSpace ℝ (Fin 2)`, with the Euclidean norm and inner product.
Matrices act through `Matrix.toEuclideanCLM`, and vectors are written `!₂[a, b]`. The two mode
types are the inductive `ModeType` (`one`, `two`), with `ModeType.sign` the `σ` of global
invariant 4.

**Decision 9: the nondegeneracy (A1) as a fifth target** (author request, 16 Dec 2026). The
author asked for (A1) of the note, in its kernel-inclusion form, as a fifth public theorem of
`Challenge.lean`: every bounded `φ ∈ C²(ℝ²)` with `L_W[φ] = 0` is `a iW + b ∂_{x₁}W + c ∂_{x₂}W`
with `a, b, c ∈ ℝ`.
- `Challenge.lean` gained the theorem `exists_eq_of_linearizedOp_eq_zero` (no new definitions or
  imports), and `Challenge.lean.sha256` records the new hash. The existing definitions and
  statements are unchanged.
- Its copy is `GLSolvability.Nondegeneracy` (`Statements/Nondegeneracy.lean`), compared by
  `scripts/check_statements.sh` (one more statement pair in `scripts/StatementFingerprint.lean`).
- Nodes S13, Z8, X7 and X8; `Solution.lean` closes it as in X6.
- On 17 Dec 2026, with the author's approval, the note gained Section 3, "Nondegeneracy", stating
  it as Theorem N, so the note follows the order of `Challenge.lean`. Its later sections are now
  numbered 4–7 (formerly 3–6), and the references to them here, in the other notes and in Lean
  docstrings were renumbered.

**Decision 10: Lean's module system** (author request, 16 Dec 2026). Every `.lean` file, including
`Challenge.lean`, `Solution.lean` and `GLSolvability/Statements/`, is a module: after the copyright
comment come `module`, the imports as `public import`, the module docstring and
`@[expose] public section` (left open to the end of the file), so visibility and unfolding across
files are as before. No definition or statement changed; `Challenge.lean.sha256` records the new
hash.
- A private declaration may not appear in a public signature or an exposed body. Four helpers
  became public for this (`originLayer`, `originGreen`, `originGreenDeriv` in
  `ModeSystem/OriginGreen.lean`, `layerSign₂` in `HigherModes/InfinityGreen.lean`), and the private
  abbreviation `Plane` of `Preliminaries/Analysis/InnerProductSpace/LogPotential.lean` became a local
  notation.
- A private type in a `variable` binder inside the public section silently makes the theorems
  that use it `sorry` (a warning, not an error). The two hypothesis bundles of T8 and H7 used this
  way became public: `ModeOneSetting` (renamed from `Setting`, `ModeOne/Estimates.lean`) and
  `HighModeEstimates.Setting` (`HigherModes/Estimates.lean`).
- `GLSolvability.lean` is generated with `lake exe mk_all --module --lib GLSolvability`.
  `scripts/StatementFingerprint.lean` is a module importing only `Lean`;
  `scripts/check_statements.sh` appends its body (after `@[expose] public section`) to the files it
  checks.
- `scripts/check_layout.py` (run by CI) checks that every `.lean` file opens with `module`, with no
  docstring before it, and has fewer than 10,000 lines, and that `Challenge.lean` has fewer than
  1,000 lines and less than 100 KiB.

## 4. Changes from the 24 November LaTeX blueprint

- The five assumption nodes (P) and (A1)–(A4) become chapters V and E plus the mode-wise
  nondegeneracy nodes Z4, T4, H3, D5. (A1) is no longer used anywhere; since 16 Dec 2026 it is
  proved as a fifth target (S13, Z8, X7, X8; Decision 9).
- Ten not-ready nodes:
  - `lem:removable` → E5, with a full sketch;
  - `lem:scalar-decay` → Z3/Z4, with a maximum-principle proof;
  - `lem:3.5` → T2;
  - `lem:3.6` → T3, corrected;
  - `lem:mode-one-match` → T5, ready once T2 and T3 exist;
  - `lem:4.5` → H1, corrected;
  - `lem:4.6` → H2;
  - `lem:higher-match` → H4;
  - `lem:boundary-barrier` → E7, with a uniform barrier;
  - `lem:bounded-radius` → D7, with a sketch.
- The truncated disc norm, Dini–Lipschitz partial sums and diagonal cutoffs are replaced by the
  Fejér truncation (F6, F8, D10), as the 27 November note specifies.
- The angular-commutation node is dropped: all annular problems are finite angular sums (R8).
- New: chapter M (general results for `GLSolvability/Preliminaries/`), V (profile), the Weyl and potential
  route to (A3) and (A4) (M9–M13, E1–E5), and X6 (comparator).

## 5. Audit record

**12 Dec 2026, independent audit by a fresh subagent** (adversarial review of this file against
the paper, the note and `Challenge.lean`; it made no edits).

- **Result:** no critical findings. The declared graph is acyclic, and none of the missing edges it
  found closes a cycle. It independently re-derived errata E-1, E-2 and E-3 and agrees with all
  three, agrees with dropping the Lemma 3.5 flag (Decision 4), and found no discrepancy between
  `Challenge.lean` and the paper beyond Decision 1, items 1–5.
- **Arguments checked:** the new arguments Z4, T4, H3, K5, K6, V5, V11, D7 and R8 were re-derived
  and hold.
- **Fixes applied:**
  - The origin expansion V8 no longer needs V6. V6 has a cycle guard, and the sign `α > 0` moved
    to V12.
  - D5–D8 gained their D2 and G4 edges, and share the predicate `IsDiscSolution`.
  - D1, D3 and D5 gained K2 for type-2 modes.
  - The E7 barrier now shrinks to an internally tangent disc of radius `c₀s`, so `p` depends only on
    `(Λ, c₀)`.
  - V7 gained V8 and V10.
  - E6 assumes exhaustion by compacts, not monotone domains.
  - F8 holds for any high-mode `H`.
  - F7: the sign `−π` and the explicit `ζ`.
  - New node M16 (polar coordinates on `EuclideanSpace ℝ (Fin 2)`).
  - R3–R5 are stated for finite-mode data, and R8 has `h ∈ C(Ā)` and `ρ₀ ≥ 2`.
  - E1 is proved at unit scale and then rescaled.
  - V4 and V5: sketch corrections.
  - Wording in §1 and §2.

**12 Dec 2026, audits of the V6 proof (Decision 2).** Each auditor was a fresh subagent; neither
edited files.

- **Audit 1** reviewed the first draft of V15/V6 against [9], [1] and `Challenge.lean`.
  - *Result:* no critical finding, and both proofs correct (confidence about 95–97%). It
    re-derived every computation, including `W' = φψβ` and `β'(T₀) = −4e^{2T₀}`, and checked that
    the first-order start agrees with the fourth-order comparison in [9].
  - *Changes adopted:*
    - V15 no longer assumes `0 < ψ`; it follows.
    - V6 therefore needs no previous zero `R₁` and no case split.
    - The sentence claiming [1] cannot supply V6 was wrong and is corrected: [1, Lemma 5.4] is
      sign-free.
    - The zero set is taken in `[0, ∞)`, where it is closed.
    - Transversality uses Mathlib's one-sided ODE uniqueness instead of M1.
    - Tactic hints and lemma names were added; all exist in the pinned Mathlib.
- **Audit 2** checked the final text.
  - *Result:* no critical or major finding; V15 and V6 are correct and complete. Its random tests
    of V15 found no counterexample.
  - *Minor fixes adopted:*
    - an explicit Lipschitz constant in V6, step 2;
    - the limit step at `τ` in V15, step 3;
    - the source of `w'(R₀) ≥ 0`;
    - precise wording of the numerical check.

**13 Dec 2026, design audits before dispatch.** Each node below got a Lean-oriented design and
then a fresh-subagent audit (no file edits; scratch Lean proofs of the riskiest steps). All
verdicts were "ready after listed fixes"; no statement was false. The fixes are folded into each
node's text, which ends with an **Audit** bullet.

- *First batch:* M2 (uniqueness replaced by an a-posteriori bound), V1, M10.
- *Second batch:* E4, V2, V8, V3 and the new node M18. Changes to the plan:
  - V8 now carries the sign `α > 0` (from V6), `a'(0) = −α/8` and the expansions of `w''` and
    `w'/w`; V12 loses its sign clause and moves to `Estimates.lean` (import cycle with V6).
  - V3 truncates the nonlinearity outside `|w| ≤ 2` and gets global existence from M2 through a
    general lemma (`GlobalExistence.lean`); it no longer uses V2.
  - M18 is new, shared by T2, T3, H1, H2, V9, Z2 and Z3 (added to their Uses).
  - E6 notes about 100 lines of glue from M15 (real-valued) to E4 (vector-valued).

**16 Dec 2026, design audit of the nondegeneracy nodes** (Decision 9). S13, Z8, X7 and X8 got a
Lean-oriented design and then a fresh-subagent audit (no file edits; scratch Lean proofs of the
type-2 mode-1 kernel, the polar form of `Φ/(iW)`, the density step at the origin and coefficient
linearity). Verdict: ready with glue fixes, no mathematical finding. The fixes (two helpers made
public, the K1 edges, a `modeZeroCoeff` bound, the linearity and constant-slice lemmas, the
witness `(a, −b, c)`, the new `Challenge.lean` hash) are folded into the nodes.
