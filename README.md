# The degree-one Ginzburg–Landau vortex in Lean 4: existence, nondegeneracy and linearized invertibility

[![Build GLSolvability](https://github.com/rjuneman/GLSolvability/actions/workflows/build-project.yml/badge.svg?branch=main)](https://github.com/rjuneman/GLSolvability/actions/workflows/build-project.yml)
[![Comparator](https://github.com/rjuneman/GLSolvability/actions/workflows/comparator.yml/badge.svg?branch=main)](https://github.com/rjuneman/GLSolvability/actions/workflows/comparator.yml)

This repository is a [Lean 4](https://lean-lang.org) formalisation of the basic theory of the
degree-one Ginzburg–Landau vortex in the plane, namely W(x) = w(r) e^{iθ} solving ΔW + (1 − |W|²) W = 0:

- **existence and uniqueness** of the radial profile w, and its positivity, so that W vanishes only at the origin;
- **nondegeneracy** of W: the bounded kernel of the linearised operator is spanned by iW, ∂\_{x₁}W and ∂\_{x₂}W;
- **invertibility of the linearised operator** in weighted norms, as proved in

> M. del Pino, R. Juneman, M. Musso, *Solvability for the Ginzburg–Landau equation linearized at the degree-one
> vortex*, J. Funct. Anal. 289 (2025) 111105, [doi:10.1016/j.jfa.2025.111105](https://doi.org/10.1016/j.jfa.2025.111105),
> [arXiv:2410.12646](https://arxiv.org/abs/2410.12646).

The first two are classical results that the del Pino–Juneman–Musso paper takes from the literature (listed under [Papers](#papers) below);
here they are proved in full, from the profile equation. Every step is checked by Lean; nothing is assumed beyond
Lean's standard axioms.

**Author:** Rowan Juneman.

## At a glance

- **Existence and uniqueness of the profile.** There is a solution w of the profile equation with w(0) = 0 and
  w(r) → 1, and any two agree on [0, ∞). Existence is proved by shooting, uniqueness by comparing two positive
  profiles.
- **Positivity.** w(r) > 0 for every r > 0, so W(x) ≠ 0 for x ≠ 0. This is proved by a reflection argument.
- **Nondegeneracy.** Every bounded φ ∈ C²(ℝ²) with L\_W[φ] = 0 is a real linear combination of iW, ∂\_{x₁}W and
  ∂\_{x₂}W. The paper cites del Pino–Felmer–Kowalczyk and Pacard–Rivière for nondegeneracy; here it is proved
  directly, one Fourier mode at a time.
- **Theorem 1.1 of del Pino–Juneman–Musso.** Under orthogonality conditions with respect to ∂\_{x₁}W and ∂\_{x₂}W, the equation L\_W[φ] = h has a solution with
  ‖φ‖\_\* ≤ C ‖h‖\_\*\*.
- **Remark 1.2 of del Pino–Juneman–Musso.** Without orthogonality conditions, L\_W[φ] = h has a solution with the weaker bounds
  of Remark 1.2, together with a bound near the origin that the remark does not state.
- **Errata and deviations.** Formalising the paper found three errata in intermediate expansions and a sign, and one
  expository point. None of them affects Theorem 1.1, Remark 1.2 or the statements proved here. The same file records
  where the statements and proofs here differ from the paper and from the earlier literature. See
  [ERRATA_AND_DEVIATIONS.md](notes/ERRATA_AND_DEVIATIONS.md).

All five results depend only on Lean's standard axioms (`propext`, `Classical.choice`, `Quot.sound`).

## What the theorems say, in brief

**The vortex.** The Ginzburg–Landau equation Δu + (1 − |u|²) u = 0 in the plane has a solution of degree one of the
form W(x) = w(r) e^{iθ}, where the profile w solves the ODE

    w'' + w'/r − w/r² + (1 − w²) w = 0  (r > 0),   w(0) = 0,   w(r) → 1  (r → ∞).

Near the origin the solutions with w(0) = 0 behave like αr, and existence is proved by shooting in the slope α: exactly
one choice gives a solution that tends to 1. The formalisation proves that the profile is unique, positive and
increasing, with 0 < w < 1 on (0, ∞), and that W is smooth and vanishes only at the origin.

**Nondegeneracy.** The degree-one vortex is a basic building block for singular perturbation constructions in Ginzburg–Landau type equations. Each such construction needs to invert
the linearised operator

    L_W[φ] = Δφ + (1 − |W|²) φ − 2 Re(W̄ φ) W .

The Ginzburg–Landau equation is invariant under rotations of the phase, u ↦ e^{iγ}u, and under translations, so differentiating the
families e^{iγ}W and W(· − ξ) gives three bounded solutions of L\_W[φ] = 0: iW, ∂\_{x₁}W and ∂\_{x₂}W. Nondegeneracy
says that there are no others: every bounded solution is a real linear combination of these Jacobi fields.

**Solvability.** The inverse of L\_W loses decay at infinity. The paper measures φ and h through the quotients
ψ = φ/(iW) = ψ₁ + iψ₂ and h/(iW) = h₁ + ih₂, in the norms

    ‖φ‖_*  = sup_{0<|x|≤2} |ψ| + sup_{|x|≥2} |ψ₁| / (log |x|)² + sup_{|x|≥2} |ψ₂|,
    ‖h‖_** = sup_{|x|≤2} |h| + sup_{|x|≥2} |x|² |h₁| + sup_{|x|≥2} |h₂|,

which separate the phase direction ψ₁ from the modulus direction ψ₂. Theorem 1.1 says that for every locally Hölder
continuous h with ‖h‖\_\*\* < ∞ and ∫ Re(h ∂\_{x\_j}W̄) dx = 0 (j = 1, 2) there is φ ∈ C²(ℝ²) with L\_W[φ] = h and
‖φ‖\_\* ≤ C ‖h‖\_\*\*, with C depending only on the vortex. Remark 1.2 drops the orthogonality conditions: a solution still
exists, but its phase part may grow linearly, |ψ₁(x)| ≤ C |x| ‖h‖\_\*\* for |x| ≥ 2.

### The statements in Lean

These are the five theorems of [`Challenge.lean`](Challenge.lean) (namespace `GLChallenge`), verbatim except for
their docstrings. The file imports only Mathlib and contains every definition the statements use (`IsVortexProfile`,
`vortex`, `linearizedOp`, `psi`, `normStar`, `normStarStar`, `SatisfiesOrthogonality`, `LocallyHolder`), so to
check what is proved it is enough to read this one file against the paper. Each proof is `sorry` there;
[`Solution.lean`](Solution.lean) supplies the proofs (see [Comparator](#comparator)).

```lean
/-- **Existence and uniqueness of the degree-one radial profile**. -/
theorem isVortexProfile_exists_unique :
    (∃ w : ℝ → ℝ, IsVortexProfile w) ∧
      ∀ w₁ w₂ : ℝ → ℝ, IsVortexProfile w₁ → IsVortexProfile w₂ →
        ∀ r : ℝ, 0 ≤ r → w₁ r = w₂ r

/-- **The vortex vanishes only at the origin**. -/
theorem IsVortexProfile.pos_and_vortex_ne_zero {w : ℝ → ℝ} (hw : IsVortexProfile w) :
    (∀ r : ℝ, 0 < r → 0 < w r) ∧ ∀ x : ℝ², x ≠ 0 → vortex w x ≠ 0

/-- **Nondegeneracy** of the degree-one vortex. -/
theorem exists_eq_of_linearizedOp_eq_zero (w : ℝ → ℝ) (hw : IsVortexProfile w) (φ : ℝ² → ℂ)
    (hφ : ContDiff ℝ 2 φ) (hbdd : ∃ M : ℝ, ∀ x, ‖φ x‖ ≤ M)
    (hL : ∀ x, linearizedOp w φ x = 0) :
    ∃ a b c : ℝ, ∀ x, φ x = (a : ℂ) * (Complex.I * vortex w x)
      + (b : ℂ) * fderiv ℝ (vortex w) x (EuclideanSpace.single 0 1)
      + (c : ℂ) * fderiv ℝ (vortex w) x (EuclideanSpace.single 1 1)

/-- **Theorem 1.1** of the paper. -/
theorem exists_solution_of_orthogonal (w : ℝ → ℝ) (hw : IsVortexProfile w) :
    ∃ C : ℝ≥0, 0 < C ∧ ∀ h : ℝ² → ℂ, LocallyHolder h → normStarStar w h < ⊤ →
      SatisfiesOrthogonality w h →
      ∃ φ : ℝ² → ℂ, ContDiff ℝ 2 φ ∧ (∀ x, linearizedOp w φ x = h x) ∧
        normStar w φ ≤ C * normStarStar w h

/-- **Remark 1.2** of the paper, with an additional bound near the origin. -/
theorem exists_solution (w : ℝ → ℝ) (hw : IsVortexProfile w) :
    ∃ C : ℝ≥0, 0 < C ∧ ∀ h : ℝ² → ℂ, LocallyHolder h → normStarStar w h < ⊤ →
      ∃ φ : ℝ² → ℂ, ContDiff ℝ 2 φ ∧ (∀ x, linearizedOp w φ x = h x) ∧
        (⨆ (x : ℝ²) (_ : 0 < ‖x‖ ∧ ‖x‖ ≤ 2), ‖psi w φ x‖ₑ) ≤ C * normStarStar w h ∧
        ∀ x : ℝ², 2 ≤ ‖x‖ →
          ‖(psi w φ x).re‖ₑ ≤ C * ‖x‖ₑ * normStarStar w h ∧
          ‖(psi w φ x).im‖ₑ ≤ C * normStarStar w h
```

Here `ℝ²` is `EuclideanSpace ℝ (Fin 2)`, `IsVortexProfile w` says that w is continuous on [0, ∞), C² on (0, ∞), solves
w'' + w'/r − w/r² + (1 − w²) w = 0 there, w(0) = 0 and w(r) → 1, and the norms take values in [0, ∞].

### How the statements relate to the paper

The paper leaves some conventions implicit. The Lean statements make the following choices:

1. **Regularity.** h is locally Hölder continuous, and φ ∈ C²(ℝ²) solves L\_W[φ] = h pointwise. The paper does not
   state the regularity of h or the notion of solution.
2. **Orthogonality.** The conditions are ∫ Re(h ∂\_{x\_j}W̄) dx = 0, requiring only this real integrand to be
   integrable. The paper's Re ∫ h ∂\_{x\_j}W̄ dx need not exist when ‖h‖\_\*\* < ∞, so this is a strict generalisation.
3. **The profile.** The theorems hold for every w with `IsVortexProfile w`. Together with existence and uniqueness,
   this means the statements assume nothing about the vortex beyond its defining equation.
4. **Remark 1.2.** The Lean statement adds sup\_{0<|x|≤2} |ψ| ≤ C ‖h‖\_\*\*, which Remark 1.2 does not state but its
   proof gives.
5. **The origin.** Suprema involving ψ exclude the origin, where ψ = φ/(iW) is undefined.
6. **Nondegeneracy** is stated as an inclusion: every bounded solution lies in the span. The reverse inclusion (that
   iW, ∂\_{x₁}W and ∂\_{x₂}W are bounded solutions) is not part of the statement.

## How a result counts as "proved" here

1. **The statement is fixed first.** The statements and definitions in `Challenge.lean` were written and approved by
   the author, and frozen on 12 Dec 2026, before the proofs were written. The nondegeneracy theorem was added as a
   fifth statement on 16 Dec 2026. The file's SHA-256 hash is recorded in [`Challenge.lean.sha256`](Challenge.lean.sha256),
   and CI fails if the file changes without the hash being updated. Every later change to the file is recorded,
   with its reason, under Decision 1 of [`BLUEPRINT.md`](notes/BLUEPRINT.md); none changed an existing definition or
   statement.
2. **No gaps.** The proofs contain no `sorry`, and nothing is assumed: no added axioms, no hypotheses beyond those in
   the statements. Automated checks enforce this on every change.
3. **The same statements.** The library keeps its own copies of the definitions and statements
   (`GLSolvability/Statements/`). A check compares them with `Challenge.lean` term by term, and confirms that
   importing the library leaves `Challenge.lean` unchanged. Lean's comparator independently confirms that
   `Solution.lean` proves exactly the statements of `Challenge.lean` (see [Comparator](#comparator)).
4. **Reviewed plan.** Before any proof was written, the plan of the proof in [`BLUEPRINT.md`](notes/BLUEPRINT.md) was
   audited against the paper by separate Claude sessions that had not written it, and the new arguments it needed
   were re-derived ([audit record](notes/BLUEPRINT.md#5-audit-record)).

## How to verify

You need git and [elan](https://github.com/leanprover/elan), which installs the Lean version pinned in
[`lean-toolchain`](lean-toolchain) (v4.37.0). In a clone of this repository:

```bash
lake exe cache get              # download Mathlib's prebuilt files (Mathlib v4.37.0)
lake build                      # build the library GLSolvability: Lean checks every proof
lake build Challenge Solution   # build the statements and their proofs
```

`lake build Challenge` prints five `declaration uses 'sorry'` warnings, one for each theorem of `Challenge.lean`; this
is by design. To check the proofs, run

```bash
./scripts/check_solution.sh
```

It compiles `Solution.lean`, fails if it uses `sorry`, and runs `#print axioms` on its five theorems. The expected
report for each is

```text
'GLChallenge.exists_solution_of_orthogonal' depends on axioms: [propext, Classical.choice, Quot.sound]
```

and similarly for the other four. Then

```bash
./scripts/check_statements.sh
```

checks that the library's copies of the statements agree with `Challenge.lean`.

Continuous integration runs all of these on every change to the Lean code, the scripts or the build configuration,
together with the hash check of `Challenge.lean` and a check that every Lean file is a Lean module within the size
limits ([workflow](.github/workflows/build-project.yml)).

**Size.** The repository has 187 Lean files with about 47,300 lines: the library `GLSolvability` (184 files, about
46,800 lines), of which the proof itself (`GLSolvability/Proof/`) has 126 files and about 38,700 lines and the general
preliminaries (`GLSolvability/Preliminaries/`) 39 files and about 7,300 lines.

### Comparator

[`Challenge.lean`](Challenge.lean) states the five results in one file of 152 lines that imports only Mathlib, with
each proof left as `sorry`. [`Solution.lean`](Solution.lean) repeats its definitions and statements verbatim, imports
the library, and proves each theorem from it. Lean's comparator (`lake comparator`, part of Lean since v4.35.0),
configured by [`comparator.json`](comparator.json), checks that the two files state the same theorems about the same
definitions and that the Solution uses only the standard axioms.

**What has been run.** On every change, CI builds both files and runs `check_solution.sh`, which performs the axiom
check. The comparator itself runs in a separate workflow, [`comparator.yml`](.github/workflows/comparator.yml),
started by hand. With Lean and Mathlib v4.37.0 it passed on 18 Dec 2026
([run 50301313140](https://github.com/rjuneman/GLSolvability/actions/runs/50301313140), commit `aad7bb6`). On a
fresh GitHub runner, `lake comparator` built both files in its bubblewrap sandbox, compiling the library from
scratch, and confirmed that the five theorems prove the statements of `Challenge.lean`, use only `propext`,
`Quot.sound` and `Classical.choice`, and are accepted by the Lean kernel. Only Lean's own kernel was used, not the
additional checkers of `--paranoid`. The downloaded Mathlib cache is trusted: before the run, the project's `.lake`
directory held only Mathlib and its cache, and nothing of this project had been compiled. Before the upgrade to
v4.37.0, the standalone [comparator](https://github.com/leanprover/comparator) v4.33.0 had passed in the same way
with Lean and Mathlib v4.33.1
([run 50250269009](https://github.com/rjuneman/GLSolvability/actions/runs/50250269009), commit `842ec36`).

## Mathematics in the library

The proof is in [`GLSolvability/Proof/`](GLSolvability/Proof), organised by the sections of the paper. Each file
opens with a docstring naming the result it formalises and its node in [`BLUEPRINT.md`](notes/BLUEPRINT.md). Each of
the five results is then derived from it in one short file in
[`GLSolvability/MainTheorems/`](GLSolvability/MainTheorems).

- `Profile/`: existence of the profile by shooting, positivity by reflection, uniqueness, monotonicity, asymptotics
  at 0 and at ∞ (for example w = 1 − 1/(2r²) − 9/(8r⁴) + O(r⁻⁶)), and smoothness of W.
- `Setup/`: the polar form and symmetries of W, the translation derivatives ∂\_{x\_j}W, the calculus of the two norms,
  and integrability of the orthogonality integrand.
- `Fourier/`: the polar form of L\_W[iWψ], the ODE systems for the angular Fourier modes, the splitting of h into
  modes 0, 1, 2 and a high-mode remainder, and Fejér truncation of the remainder.
- `ModeSystem/`: the common theory of the mode-k ODE systems: Euler model systems, the Lagrange pairing, variation of
  parameters, an energy identity, positivity propagation and Green operators.
- `ModeZero/`, `ModeOne/`, `HigherModes/`: solvability in mode 0 (§2 of the paper), mode 1 (§3) and modes k ≥ 2 (§4),
  including nondegeneracy in each mode.
- `Annulus/`, `ModeRemainder/`: the high-mode remainder (§5): estimates on annuli, finite-mode Dirichlet problems on
  discs, an estimate uniform in the radius and the number of modes by a blow-up argument and a Liouville theorem, and
  the passage to the plane.
- `Elliptic/`: the elliptic theory in the plane the proof needs: interior gradient estimates, regularity of weak
  solutions, compactness, a boundary barrier, and a removable singularity at the origin for L\_W.
- `Assembly.lean` and `Kernel.lean`: the assembly of the modes into Theorem 1.1 and Remark 1.2, and nondegeneracy.
- `Elementary.lean`: small inequalities on real numbers shared by `ModeZero/`, `ModeOne/` and `HigherModes/`.

[`GLSolvability/Preliminaries/`](GLSolvability/Preliminaries) contains the general results the proof needs that are not
specific to the Ginzburg–Landau equation and are not in Mathlib, organised by subject as in Mathlib: linear ODE theory
and the one-dimensional maximum principle, the Laplacian in polar coordinates, the weak maximum principle, the
logarithmic potential and its Hölder estimates, Weyl's lemma and removable singularities for harmonic functions, the
Fejér kernel, polar coordinates on `EuclideanSpace ℝ (Fin 2)`, and a diagonal Arzelà–Ascoli theorem.

## Papers

| key | reference |
|---|---|
| target | M. del Pino, R. Juneman, M. Musso, *Solvability for the Ginzburg–Landau equation linearized at the degree-one vortex*, J. Funct. Anal. 289 (2025) 111105, [doi:10.1016/j.jfa.2025.111105](https://doi.org/10.1016/j.jfa.2025.111105), [arXiv:2410.12646](https://arxiv.org/abs/2410.12646) |
| HH94 | R.-M. Hervé, M. Hervé, *Étude qualitative des solutions réelles d'une équation différentielle liée à l'équation de Ginzburg–Landau*, Ann. Inst. H. Poincaré Anal. Non Linéaire 11 (1994) 427–440 (local solutions near the origin; positivity) |
| CEQ94 | X. Chen, C. M. Elliott, T. Qi, *Shooting method for vortex solutions of a complex-valued Ginzburg–Landau equation*, Proc. Roy. Soc. Edinburgh Sect. A 124 (1994) 1075–1088 (existence by shooting; positivity) |
| PR00 | F. Pacard, T. Rivière, *Linear and Nonlinear Aspects of Vortices*, Birkhäuser (2000) (nondegeneracy; cited by the paper, replaced here by a direct proof) |
| DFK04 | M. del Pino, P. Felmer, M. Kowalczyk, *Minimality and non-degeneracy of degree-one Ginzburg–Landau vortex as a Hardy's type inequality*, Int. Math. Res. Not. 30 (2004) 1511–1527 (nondegeneracy; cited by the paper, replaced here by a direct proof) |

## Documents

- [informal-statements.tex](notes/informal-statements.tex): the informal specification of the five statements,
  approved by the author, which `Challenge.lean` formalises.
- [ERRATA_AND_DEVIATIONS.md](notes/ERRATA_AND_DEVIATIONS.md): errata in the paper, with derivations, and where the
  formalisation differs from the paper and the earlier literature.
- [BLUEPRINT.md](notes/BLUEPRINT.md): the dependency map of the proof, from Mathlib to the five statements, with the
  author's decisions (§3) and the audit record (§5).

## How this was made

The author approved the statements in `Challenge.lean` and the decisions recorded in `BLUEPRINT.md` §3. The blueprint
itself was drafted by Claude, and the Lean code was written by AI coding agents under the author's direction: Claude
Code (`claude-opus-5-5`, extra high reasoning effort) orchestrated the workflow by coordinating tasks, verifying
results, and committing each step, while OpenAI Codex workers (`gpt-6.2-sol`, low and medium reasoning effort) wrote
many of the individual proofs. Gemini 4 Hydrogen provided additional workflow and technical guidance.

The overall process draws on Scott Armstrong's talk slides “Agentic workflows for math research in late 2026” and “A
Beginner’s Guide on How to Autoformalize Mathematics in Lean” by Lukas Liehr, David Muñoz-Lahoz, and Mitchell A.
Taylor.

## License

This repository is released under the Apache License 2.0; see [`LICENSE`](LICENSE).
