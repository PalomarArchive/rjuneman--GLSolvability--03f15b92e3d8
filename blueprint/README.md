# GLSolvability blueprint

This is the blueprint for the Lean formalisation of

> M. del Pino, R. Juneman, M. Musso, *Solvability for the Ginzburg–Landau equation linearized at
> the degree-one vortex*, J. Funct. Anal. 289 (2025) 111105.

It breaks the proof of Theorem 1.1 and Remark 1.2 of the paper (Theorems A and B of
`notes/informal-statements.tex`) into definitions, assumptions, lemmas and propositions. Each node
names a Lean declaration, and the dependency graph shows how the nodes depend on each other. The
specification is `notes/informal-statements.tex`, and the formal statements are in
`Challenge.lean`. The blueprint is built with
[leanblueprint](https://github.com/PatrickMassot/leanblueprint).

## Installation

Create a virtual environment with Python 3.10 or later, then install leanblueprint:

```sh
python3 -m venv .venv-blueprint
source .venv-blueprint/bin/activate
pip install leanblueprint
```

`requirements-lock.txt` records the package versions last used to build the blueprint;
`pip install -r blueprint/requirements-lock.txt` reproduces them. The PDF build also needs a TeX
distribution with `xelatex` and `latexmk`.

**Optional, macOS.** If installing `pygraphviz` fails because the Graphviz headers are missing,
install Graphviz with Homebrew and pass its include and library directories to pip (see
[PyGraphviz's installation instructions](https://pygraphviz.github.io/documentation/stable/install.html)):

```sh
brew install graphviz
GRAPHVIZ_PREFIX="$(brew --prefix graphviz)"
pip install \
  --config-settings="--global-option=build_ext" \
  --config-settings="--global-option=-I${GRAPHVIZ_PREFIX}/include" \
  --config-settings="--global-option=-L${GRAPHVIZ_PREFIX}/lib" \
  pygraphviz
```

## Build and preview

From the project root, with the virtual environment active:

```sh
leanblueprint pdf
leanblueprint web
python blueprint/check_blueprint.py
python -m http.server 8000 --bind 127.0.0.1 --directory blueprint/web
```

- The PDF is `blueprint/print/print.pdf`.
- The web version is `blueprint/web/index.html`, previewed at <http://127.0.0.1:8000/>. The
  dependency graph is at <http://127.0.0.1:8000/dep_graph_document.html>.
- `check_blueprint.py` checks `src/content.tex` against `node-inventory.json`, the generated
  dependency graph and the PDF log, and writes a summary to `validation.json`. Run it after both
  builds.

The PDF, the web output, `validation.json` and the virtual environment are not tracked by git.
`leanblueprint checkdecls` will report the proposed Lean names as missing until they are
implemented.

## Structure

The blueprint text is `src/content.tex`. `src/print.tex` and `src/web.tex` wrap it for the PDF
and web builds, and `src/macros/` holds the macros.

| Chapter | Nodes |
|---|---:|
| 1. Specification, definitions, and the five assumptions | 24 |
| 2. Fourier reduction and analytic tools | 13 |
| 3. Paper Section 2: the zero Fourier mode | 5 |
| 4. Paper Section 3: translation modes | 14 |
| 5. Paper Section 4: individual modes of order at least two | 11 |
| 6. Paper Section 5: annuli, barriers, and uniform gradients | 12 |
| 7. Finite Fourier Dirichlet construction and the whole-plane limit | 15 |
| 8. Assembly of the two target theorems | 3 |
| 9. Uniformity ledger and mathematical review | 0 |
| **Total** | **97** |

- Every node names a declaration in the namespace `GLChallenge`. The 24 nodes whose declarations
  already exist in `Challenge.lean` are marked `\leanok` (statement formalised). The other 73
  names are proposed. No proof is marked complete.
- The five assumption nodes (P) and (A1)–(A4) are hypotheses of the target theorems, not results
  to be proved.
- Nodes marked `\notready` (orange in the graph) need further mathematical work or review.
  Chapter 9 explains why; `PROGRESS.md` lists them.
