# Progress

## Done

- `Challenge.lean` (draft, 27 Nov 2026, not yet reviewed by the author) translates Sections 1–4 of
  the 27 November version of `notes/informal-statements.tex`, importing only Mathlib. It states
  four results and assumes nothing beyond the definitions:
  - Theorem V, `GLChallenge.isVortexProfile_exists_unique`: a profile `w` with
    `IsVortexProfile w` exists, and any two agree on `[0, ∞)`;
  - Corollary V′, `GLChallenge.IsVortexProfile.pos_and_vortex_ne_zero`: `w > 0` on `(0, ∞)` and
    `W(x) ≠ 0` for `x ≠ 0`;
  - Theorem A, `GLChallenge.exists_solution_of_orthogonal`, and Theorem B,
    `GLChallenge.exists_solution`, with the same conclusions as before and `IsVortexProfile w` as
    their only hypothesis.

  It compiles with `lake env lean Challenge.lean`, with exactly four `sorry` warnings.
- `Challenge.lean` now uses Mathlib's definitions wherever they exist (27 Nov 2026, not yet
  reviewed by the author). The mathematical content is unchanged.
  - Mathlib's Laplacian `Δ` replaces our `laplacian`.
  - `fderiv ℝ (vortex w) x (EuclideanSpace.single j 1)` replaces `partialDeriv`.
  - The real inner product `⟪·, ·⟫_ℝ` on `ℂ` replaces `pairing` and `Re(W̄ φ)`.
  - The new `LocallyHolder`, built from `HolderOnWith` and without the `Ω` parameter, replaces
    `LocallyHolderOn`.
  - `‖·‖ₑ` replaces `ENNReal.ofReal ‖·‖`, and the constants of Theorems A and B are in `ℝ≥0`.
  - The file is a `noncomputable section` with `set_option autoImplicit false`.

  Scratch-file checks (not committed) proved that Mathlib's `Δ` of a `C²` function on `ℝ²` is
  `∂₁² + ∂₂²`, that `⟪z, w⟫_ℝ = Re(z w̄)`, and that `LocallyHolder` is item (v) of the note. They
  also proved that the new definitions and the new Theorems A and B are equivalent to the
  previous ones.
- The previous version (24–25 Nov 2026) took the profile properties (P) and the analytic results
  (A1)–(A4) as hypotheses (`ProfileAssumptions`, `Nondegeneracy`, `DirichletSolvability`,
  `InteriorGradientEstimate`, `DistributionalRegularity`). These definitions are removed; in the
  new note, (P2)–(P5) and (A1)–(A4) are lemmas to prove (Sections 5–6).
- Orthogonality (1.12) and the pairing of Section 1(iii) use `∫ Re(h ∂_{x_j}W̄)` and require only
  the real part to be integrable (approved by the author, 24 Nov 2026).
- Blueprint draft in `blueprint/` (build instructions in `blueprint/README.md`), written for the
  24 November note. It has 97 nodes in nine chapters, covering every numbered result of paper
  Sections 2–5 and the assembly of Theorems A and B. It is now out of date; see "Next".

## Next

- Author review of `Challenge.lean`.
- Update the blueprint to the 27 November note:
  - turn the assumption nodes (P) and (A1)–(A4) into chapters of lemmas to prove, with chapters for
    the profile (Theorem V, Corollary V′, (S1)–(S2), (P2)–(P5)) and for (A1)–(A4);
  - replace the truncated-norm and diagonal-cutoff argument of Chapter 7 with the angular Fejér
    approximation of Section 6(d) of the note;
  - link the new declarations (`IsVortexProfile`, Theorem V, Corollary V′, `LocallyHolder`) and
    remove the links to the deleted ones (the old assumption definitions, `partialDeriv`,
    `laplacian`, `pairing`, `LocallyHolderOn`). The Chapter 1 nodes for the Laplacian, partial
    derivatives and the pairing should point to Mathlib instead (`\mathlibok`).

  Until then `python blueprint/check_blueprint.py` fails, because `IsVortexProfile`, Theorem V and
  `LocallyHolder` are not linked. Its declaration regex also stops at the dot in
  `IsVortexProfile.pos_and_vortex_ne_zero`, so it does not see Corollary V′ at all; the regex
  needs to allow dotted names.
- The ten not-ready blueprint nodes, listed below.

## Blueprint: open author decisions

1. **Paper errata.**
   - *Lemma 3.6* (node `lem:3.6`), the growing polynomial column at infinity. Substituting
     `(r, −r⁻¹)` into the first equation leaves the residual `4r⁻³ + O(r⁻⁵)`. The Euler operator
     maps `r⁻¹ log r` to `−2r⁻³`, so this indicates a `2r⁻¹ log r` correction, larger than the
     printed `O(r⁻¹)` remainder. A corrected statement needs review. The coarser envelopes used in
     Proposition 3.4 are consistent with the correction.
   - *Page 8 Green formula* (node `lem:zero-green`). With the reduction-of-order normalization
     printed in Lemma 2.2, the formula with two plus signs solves the equation with right-hand side
     `−h₂`. The blueprint uses a signed formula that gives `+h₂`.
2. **Suspected resonances.**
   - *Lemma 3.5* (node `lem:3.5`), the origin basis for mode one. The printed remainders may need
     logarithmic corrections; the weighted Volterra construction has to settle this.
   - *Lemma 4.5* (node `lem:4.5`), the origin basis for modes `k ≥ 2`. Integer-separated exponents
     can create logarithmic terms. At `k = 2`, a correction to the `r⁻²(1, −1)` branch resonates
     with the exponent `0`, so the printed `O(1)` remainder may have to become `O(|log r|)`. The
     leading envelopes in Proposition 4.4 are unaffected.

The Chapter 7 truncated-norm and diagonal-cutoff route, previously listed here, is superseded by
the angular Fejér approximation in Section 6(d) of the 27 November note.

## Blueprint: not-ready nodes

These ten nodes are marked `\notready` (orange in the dependency graph). They are proof
obligations or claims under review, not new assumptions.

| Node | Title | Proposed Lean name |
|---|---|---|
| `lem:removable` | Sections 2–4: removal of the puncture | `GLChallenge.linearized_removable_origin` |
| `lem:scalar-decay` | Lemma 2.2 intermediate: decaying scalar solution | `GLChallenge.mode_zero_decaying_solution` |
| `lem:3.5` | Paper Lemma 3.5: origin basis, remainder audit | `GLChallenge.mode_one_origin_basis` |
| `lem:3.6` | Paper Lemma 3.6: infinity basis, resonance audit | `GLChallenge.mode_one_infinity_basis` |
| `lem:mode-one-match` | Proposition 3.4 intermediate: matching endpoint subspaces | `GLChallenge.mode_one_basis_matching` |
| `lem:4.5` | Paper Lemma 4.5: origin basis for higher modes | `GLChallenge.higher_mode_origin_basis` |
| `lem:4.6` | Paper Lemma 4.6: infinity basis for higher modes | `GLChallenge.higher_mode_infinity_basis` |
| `lem:higher-match` | Proposition 4.4 intermediate: matched higher-mode basis | `GLChallenge.higher_mode_basis_matching` |
| `lem:boundary-barrier` | Note 6(c): exterior-disc boundary barrier | `GLChallenge.annulus_boundary_distance_barrier` |
| `lem:bounded-radius` | Note 6(e): bounded-radius contradiction case | `GLChallenge.high_mode_bounded_radius_limit` |

## Blueprint: other issues flagged in Chapter 9

These are proof obligations, not decisions:

- **Endpoint ODE constructions** (Lemmas 2.2, 3.5–3.6, 4.5–4.6). The paper's contraction-mapping
  arguments give no integral kernels, weighted operator bounds or derivative estimates.
- **Global basis matching.** The exponentially growing column must be subtracted explicitly to
  select the polynomial growing column. The four-integral formulas need all cross-Wronskians to
  vanish; the normalization node explains why they do, conditional on the endpoint derivative
  bounds.
- **Removal of the origin.** A bounded solution on the punctured plane must be extended across the
  origin (logarithmic-potential and harmonic-removal lemmas) before (A1) or (A4) applies.
- **Boundary barriers.** The exterior-disc barrier needs constants uniform in both radii, including
  thin annuli, and the disc variant for the bounded-radius case must be written out.

## Blueprint: installation record

- Installed leanblueprint 0.0.20 and plasTeX 3.1 (all versions in
  `blueprint/requirements-lock.txt`) in a virtual environment `.venv-blueprint` (not tracked),
  following the upstream instructions, then ran `leanblueprint new` from the project root.
- A first attempt with Python 3.9 selected PyGraphviz 1.11, which failed to build because the
  Graphviz headers were missing. With Python 3.12, pip installed the PyGraphviz 2.0.4 macOS wheel,
  which includes the Graphviz libraries, so no separate Graphviz installation was needed.
- `leanblueprint new` was given the paper title, the author, the library `GLSolvability` and the
  repository URL now in `blueprint/src/web.tex`. It created the files but did not commit. Lake
  modifications, API documentation, home-page generation and deployment CI were declined.

## Blueprint: validation log

- **26 Nov 2026**, after adding `\leanok` to (P) and (A1)–(A4):
  - `leanblueprint pdf` passed: 24 pages, with no undefined references, overfull boxes or LaTeX
    warnings in `print.log`.
  - `leanblueprint web` passed: nine chapter pages and the dependency graph, with no plasTeX
    warnings or errors.
  - `python blueprint/check_blueprint.py` passed. All 97 nodes are in the rendered graph, every
    label resolves, the dependencies are acyclic, and each assumption reaches both targets. It
    found 24 existing and 73 proposed Lean names and no proof marked `\leanok`. There are 402
    direct source dependencies and 178 edges in the rendered graph.
  - The five assumption nodes now have the green "statement formalised" border.
- **25 Nov 2026**, first draft: the same three checks passed with the same counts (19 nodes were
  marked `\leanok` then). The graph was also inspected in a browser, and all 24 PDF pages were
  checked for clipping and overlap.

## Remaining `sorry`s

- `Challenge.lean`: `GLChallenge.isVortexProfile_exists_unique` (Theorem V),
  `GLChallenge.IsVortexProfile.pos_and_vortex_ne_zero` (Corollary V′),
  `GLChallenge.exists_solution_of_orthogonal` (Theorem A) and `GLChallenge.exists_solution`
  (Theorem B). These are the challenge statements and stay `sorry` by design; `Solution.lean` will
  prove them.
