# The degree-one Ginzburg-Landau vortex in Lean 4: existence, nondegeneracy and linearized invertibility

[![License: Apache 2.0](https://img.shields.io/badge/License-Apache_2.0-lightblue.svg)](https://opensource.org/licenses/Apache-2.0)

A Lean 4 and Mathlib formalisation of

> M. del Pino, R. Juneman, M. Musso, *Solvability for the Ginzburg-Landau equation
> linearized at the degree-one vortex*, J. Funct. Anal. 289 (2025) 111105.

## Overview

The Ginzburg-Landau equation `Δu + (1 - |u|²) u = 0` in `ℝ²` has the degree-one vortex
`W(x) = w(r) e^{iθ}`, where the radial profile `w` solves

```text
w'' + w'/r - w/r² + (1 - w²) w = 0  on (0, ∞),    w(0) = 0,    w(r) → 1 as r → ∞.
```

The linearized operator at `W` is `L_W[φ] = Δφ + (1 - |W|²) φ - 2 Re(W̄ φ) W`. The project proves,
for this vortex:

- **existence**: the profile `w` exists, is unique on `[0, ∞)` and is positive, so `W` vanishes
  only at the origin;
- **nondegeneracy**: every bounded solution of `L_W[φ] = 0` is a real combination of `iW`,
  `∂_{x₁}W` and `∂_{x₂}W`;
- **linearized invertibility**: `L_W[φ] = h` is solvable with weighted estimates, Theorem 1.1 and
  Remark 1.2 of the paper.

## Main theorems

[`Challenge.lean`](Challenge.lean) states five theorems using only Mathlib, in namespace
`GLChallenge`. [`Solution.lean`](Solution.lean) is the same file with `public import GLSolvability`
and the proofs filled in. Every Lean file in the repository uses Lean's module system (`module`,
`public import`, `@[expose] public section`).

| | Lean name | Statement |
|---|---|---|
| 1 | `isVortexProfile_exists_unique` | **Theorem V.** A radial profile `w` exists (`IsVortexProfile w`), and any two agree on `[0, ∞)`. |
| 2 | `IsVortexProfile.pos_and_vortex_ne_zero` | **Corollary V′.** `w(r) > 0` for `r > 0`, and `W(x) ≠ 0` for `x ≠ 0`. |
| 3 | `exists_solution_of_orthogonal` | **Theorem A** (Theorem 1.1 of the paper). There is `C > 0` such that every locally Hölder `h` with `‖h‖_** < ∞` satisfying the orthogonality conditions `∫ Re(h ∂_{x_j}W̄) = 0` has a solution `φ ∈ C²(ℝ²)` of `L_W[φ] = h` with `‖φ‖_* ≤ C ‖h‖_**`. |
| 4 | `exists_solution` | **Theorem B** (Remark 1.2 of the paper, with a bound near the origin). Without orthogonality, there is a solution `φ ∈ C²(ℝ²)` of `L_W[φ] = h` with `ψ = φ/(iW)` satisfying `\|ψ\| ≤ C ‖h‖_**` on `0 < \|x\| ≤ 2`, and `\|Re ψ\| ≤ C \|x\| ‖h‖_**`, `\|Im ψ\| ≤ C ‖h‖_**` on `\|x\| ≥ 2`. |
| 5 | `exists_eq_of_linearizedOp_eq_zero` | **Nondegeneracy** ((A1) of the note). Every bounded `φ ∈ C²(ℝ²)` with `L_W[φ] = 0` on `ℝ²` is `a iW + b ∂_{x₁}W + c ∂_{x₂}W` for some real `a, b, c`. |

The norms `‖·‖_*` and `‖·‖_**` are (1.15) and (1.16) of the paper (`normStar`, `normStarStar`).
The fifth theorem reads:

```lean
theorem exists_eq_of_linearizedOp_eq_zero (w : ℝ → ℝ) (hw : IsVortexProfile w) (φ : ℝ² → ℂ)
    (hφ : ContDiff ℝ 2 φ) (hbdd : ∃ M : ℝ, ∀ x, ‖φ x‖ ≤ M)
    (hL : ∀ x, linearizedOp w φ x = 0) :
    ∃ a b c : ℝ, ∀ x, φ x = (a : ℂ) * (Complex.I * vortex w x)
      + (b : ℂ) * fderiv ℝ (vortex w) x (EuclideanSpace.single 0 1)
      + (c : ℂ) * fderiv ℝ (vortex w) x (EuclideanSpace.single 1 1)
```

It states the inclusion of the bounded kernel in the span. The converse, that `iW`, `∂_{x₁}W` and
`∂_{x₂}W` are themselves bounded kernel elements, is not stated.

## Status

- All five theorems are proved in `Solution.lean`. `#print axioms` shows only `propext`,
  `Classical.choice` and `Quot.sound` for each of them.
- The library `GLSolvability/` has no `sorry`. The only `sorry`s in the repository are the five
  proofs in `Challenge.lean`, which stay unproved by design.
- `Challenge.lean` is frozen: the author approved its statements on 12 Dec 2026, and the fifth
  theorem was added at the author's request on 16 Dec 2026. Its SHA-256 is recorded in
  [`Challenge.lean.sha256`](Challenge.lean.sha256).
- [`comparator.json`](comparator.json) configures the
  [comparator](https://github.com/leanprover/comparator) for the five theorems. `lakefile.toml`
  declares `Challenge` and `Solution` as libraries, so `lake build Challenge Solution` builds the
  two modules it compares. The comparator has not been run yet.

## Repository layout

- [`Challenge.lean`](Challenge.lean): the definitions and the five theorem statements, Mathlib
  only, with `sorry` proofs.
- [`Solution.lean`](Solution.lean): `Challenge.lean` with the proofs, each a short bridge to the
  library.
- [`GLSolvability/`](GLSolvability): the library.
  - `Statements/`: copies of the definitions and statements of `Challenge.lean`, one per file.
  - `Proofs/`: one short file per main theorem.
  - `Infra/`: the supporting library, organised by section of the paper (profile, Fourier modes,
    mode-by-mode analysis, annular and disc problems).
  - `Mathlib/`: general results that belong in Mathlib, at the paths Mathlib would use.
- [`BLUEPRINT.md`](BLUEPRINT.md): the dependency map from Mathlib to the five targets, with the
  proof of each node.
- [`AXIOM_STATUS.md`](AXIOM_STATUS.md): status and axioms of each blueprint node.
- [`PROGRESS.md`](PROGRESS.md): what has been done.
- [`ERRATA.md`](ERRATA.md): the approved errata in the paper.
- [`notes/informal-statements.tex`](notes/informal-statements.tex): the informal specification that
  `Challenge.lean` translates.
- [`comparator.json`](comparator.json): the comparator configuration (challenge and solution
  modules, the five theorems, the permitted axioms).
- [`scripts/`](scripts): the checks below.
- [`CLAUDE.md`](CLAUDE.md): instructions for the AI assistants that write the Lean code.

## Building and checking

The project uses Lean `v4.33.1` and Mathlib `v4.33.1`. With a working
[Lean installation](https://leanprover-community.github.io/get_started.html):

```bash
lake exe cache get                     # download precompiled Mathlib
lake build                             # build the library
lake build Challenge Solution          # the two modules the comparator builds
lake env lean Solution.lean            # compile the solution
./scripts/check_statements.sh          # Statements/ matches Challenge.lean
./scripts/check_solution.sh            # the five theorems use only the standard axioms
python3 scripts/check_layout.py        # every file starts with `module`; size limits
sha256sum --check Challenge.lean.sha256
```

CI runs these checks on pushes and pull requests to `main` that change Lean files, the scripts or
the toolchain. A file that imports all of Mathlib uses about 5.6 GB of memory.

## License

Apache 2.0; see [`LICENSE`](LICENSE).
