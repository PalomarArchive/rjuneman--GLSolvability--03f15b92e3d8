# GLSolvability: instructions for AI assistants

This repository is a Lean 4 formalisation of

> M. del Pino, R. Juneman, M. Musso, *Solvability for the Ginzburg-Landau equation
> linearized at the degree-one vortex*, J. Funct. Anal. 289 (2025) 111105.

The target is Theorem 1.1 of that paper. The human author supervises; you write the Lean code.

## Versions

- Lean `v4.33.1`, Mathlib `v4.33.1` (pinned in `lean-toolchain` and `lake-manifest.json`).
- Never change `lean-toolchain`, `lakefile.toml` or `lake-manifest.json` without asking.

## Layout

- `GLSolvability/Statements/`: definitions and public statements (main theorem, principal
  intermediate results), one declaration per file. **Reviewed and approved by the author.**
- `GLSolvability/Proofs/`: short files, each proving one public statement from `Infra`.
- `GLSolvability/Infra/`: the supporting library, organised by paper section.
- `GLSolvability/Mathlib/`: general results that belong in Mathlib. Mirror Mathlib's paths:
  a candidate for `Mathlib/A/B/C.lean` lives at `GLSolvability/Mathlib/A/B/C.lean`.
- `Challenge.lean`, `Solution.lean` (top level, added later): the main theorem restated using
  only Mathlib, checked by the comparator.
- `notes/`: the project documents, next to this file (`notes/CLAUDE.md`).
  `notes/BLUEPRINT.md` is the dependency map from Mathlib to the targets, the single source of
  truth for planning (the LaTeX blueprint was retired on 12 Dec 2026). `notes/AXIOM_STATUS.md` is
  the per-node status ledger, `notes/ERRATA.md` records the approved errata in the paper,
  `notes/PROGRESS.md` is the progress log, and `notes/informal-statements.tex` is the informal
  specification of `Challenge.lean`. `README.md` stays at the top level.

## Rules

1. **Never change a statement without approval.** `Challenge.lean` was frozen by the author on
   12 Dec 2026: no agent may modify its definitions or theorem statements (CI checks its SHA-256
   against `Challenge.lean.sha256`). The copies in `GLSolvability/Statements/` are frozen with it
   (CI checks them with `scripts/check_statements.sh`). Do not edit anything in
   `GLSolvability/Statements/`, `Challenge.lean` or `Solution.lean`'s statement, and do not
   change the meaning of any public definition, without asking first. If a proof seems to need
   a different statement, stop and explain why.
2. **No new axioms.** Never use `axiom`, `@[implemented_by]` tricks, `native_decide`, or
   anything that adds assumptions. Unfinished proofs use `sorry` and are reported.
3. **Assumed results are explicit hypotheses**, collected in the places agreed with the author,
   never hidden inside a proof or definition.
4. **Mathematical problems come to the author.** If a step in the paper looks wrong,
   incomplete or ambiguous, stop and describe it. Do not work around it silently.
5. **Build before every commit.** Run `lake build` and fix all errors. Run
   `lake exe mk_all --lib GLSolvability` after adding or removing files, so `GLSolvability.lean`
   imports everything (CI checks this).
6. **Small commits.** One task per commit, with a plain message such as
   "Add mode k = 0 ODE lemmas". Do not push; the author reviews and pushes.
7. **Keep `notes/PROGRESS.md` up to date**: what was done, what is next, and every remaining
   `sorry`.

## Conventions

- Follow Mathlib style: naming conventions, `theorem` for propositions, docstrings on every
  public definition and theorem.
- Every new file starts with the copyright comment, then `module`, its imports as
  `public import`, the module docstring and `@[expose] public section` (left open to the end of
  the file); no docstring may come before `module`:

  ```lean
  /-
  Copyright (c) 2026 Rowan Juneman. All rights reserved.
  Released under Apache 2.0 license as described in the file LICENSE.
  Authors: Rowan Juneman
  -/
  module

  public import Mathlib.Analysis.Calculus.Deriv.Basic

  /-!
  # Title
  -/

  @[expose] public section
  ```
- A private declaration cannot appear in a public statement or a public definition's body.
- Keep files under about 1,000 lines; split them by topic.
- Refer to the paper's numbering in docstrings, e.g. "Lemma 3.5 of the paper".
- Prefer existing Mathlib results to new ones; search before proving.

## Driving the Codex workers (tmux)

The orchestrator (Claude, pane `%0`) dispatches blueprint nodes to Codex workers in tmux panes
and verifies and commits their work. Workers never commit.

- **Panes.** `%1`: Codex, low reasoning effort, for routine setup, elementary inequalities and
  boilerplate lemmas. `%2`: Codex, medium effort, for the deeper ODE and analysis nodes. Check with
  `tmux list-panes -a -F '#{pane_id} #{pane_current_command}'` at the start of each session.
- **Send a task.** Write the full task to `dispatch/<pane>-<node>.md` (git-ignored), then send a
  one-line prompt pointing to it (a newline in the prompt would submit it early):

  ```sh
  tmux send-keys -t %1 -l "Read dispatch/p1-M3.md and do the task." && sleep 0.3 && tmux send-keys -t %1 Enter
  ```
- **Monitor.** `tmux capture-pane -p -t %1 | tail -n 30`.
- **Task contents.** Every task names:
  - the only files the worker may create or edit;
  - the exact theorem signatures, already in a stub file that compiles with `sorry`;
  - the rules: `notes/CLAUDE.md`, no `sorry`/`axiom`/`native_decide`, keep signatures unchanged;
  - the verification command;
  - the line to print when finished (`DONE <node>` or `BLOCKED <node>: <reason>`).
- **New files only.** Give workers new (uncommitted) files. The orchestrator's checks build the
  working tree, so a committed file with `sorry`s in progress would spoil the checks for every
  other commit: put extensions of a committed module in a new file that imports it.
- **Disjoint files.** Never let two workers touch the same `.lean` file at the same time. Workers
  must not edit `Challenge.lean`, `GLSolvability/Statements/`, `GLSolvability.lean`, the lake
  files, or the documents in `notes/` (`BLUEPRINT.md`, `AXIOM_STATUS.md`, `PROGRESS.md`,
  `CLAUDE.md`), and must not run `lake exe mk_all`.
- **Memory (8 GB).** Run every heavy Lean command through one lock, so two never run at once:
  `flock .lake/gl-build.lock lake env lean <file>`, or
  `flock .lake/gl-build.lock lake build <Module>`. A file importing all of Mathlib peaks at about
  5.6 GB resident.
- **Verify, then commit, then reassign.** When a worker reports `DONE`:
  - check that the stub's signatures are unchanged;
  - run `lake build <Module>` with no `sorry` warnings;
  - check that `#print axioms` shows only `propext`, `Classical.choice` and `Quot.sound`;
  - regenerate `GLSolvability.lean` from the git index only, so that unfinished stubs in the
    working tree are not imported (`lake exe mk_all` would add them), then run `lake build` and
    `./scripts/check_statements.sh`;
  - update `notes/PROGRESS.md` and `notes/AXIOM_STATUS.md`;
  - make one commit for the node;
  - only then assign that worker its next node.

## Useful commands

- `lake exe cache get`: download precompiled Mathlib.
- `lake build`: build the project.
- `lake exe mk_all --lib GLSolvability`: regenerate the import list in `GLSolvability.lean`
  (module style, inferred from the existing file; `--module` forces it). Always pass
  `--lib GLSolvability`: `Challenge` and `Solution` are libraries too, and a bare `mk_all` fails
  looking for folders `Challenge/` and `Solution/`.
- `lake build Challenge Solution`: build the two modules the comparator compares.
