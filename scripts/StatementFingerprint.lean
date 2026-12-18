/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import Lean

/-!
# Statement fingerprint

This module only imports `Lean`, so it compiles on its own. `scripts/check_statements.sh` appends
its body (everything after the line `@[expose] public section`) to three files and compares their
outputs:

* `Challenge.lean` itself;
* `import GLSolvability`, whose `GLSolvability/Statements/` holds verbatim copies of the definitions
  of `Challenge.lean` in the namespace `GLSolvability`, and `Prop`-valued copies of its five
  theorem statements;
* `Challenge.lean` with `public import GLSolvability` added, which is how `Solution.lean` begins.

Two comparisons are made.

1. **Copies.** Each copied definition (type, value, and the auxiliary constants of
   `IsVortexProfile`), and each `Prop`-valued statement, must be the same term as in
   `Challenge.lean`, up to the namespace (`GLSolvability` vs `GLChallenge`) and up to proofs: every
   proof subterm is replaced by a placeholder. By proof irrelevance this loses nothing, and it is
   needed because Lean represents the same proof differently in different places. A `def` body
   abstracts an instance proof such as `Nat.AtLeastTwo 2` into an auxiliary lemma named after the
   declaration and module that first needed it (e.g. `GLChallenge.linearizedOp._proof_2`), while
   a theorem statement keeps it inline.
2. **Solution environment.** Importing the library must not change any definition or theorem
   statement of `Challenge.lean`, even in auxiliary names. This is exact.

Terms are always compared up to the names of bound variables. Binder information (explicit or
implicit) is compared.

The definitions are `meta`, as they run only inside `#eval`: in a module such as `Challenge.lean`,
`Lean` is imported through Mathlib for meta code only, so a non-`meta` definition cannot use it.
-/

@[expose] public section

namespace GLStatementCheck

open Lean Meta Elab Command

/-- Rename every bound variable to `x`, keeping binder information. -/
meta partial def eraseBinderNames : Expr → Expr
  | .forallE _ t b bi => .forallE `x (eraseBinderNames t) (eraseBinderNames b) bi
  | .lam _ t b bi => .lam `x (eraseBinderNames t) (eraseBinderNames b) bi
  | .letE _ t v b nd => .letE `x (eraseBinderNames t) (eraseBinderNames v) (eraseBinderNames b) nd
  | .app f a => .app (eraseBinderNames f) (eraseBinderNames a)
  | .mdata m e => .mdata m (eraseBinderNames e)
  | .proj s i e => .proj s i (eraseBinderNames e)
  | e => e

/-- Replace every proof subterm by the constant `_proof`. -/
meta def eraseProofs (e : Expr) : MetaM Expr :=
  Meta.transform e (pre := fun s => do
    if (← isProof s) then return .done (mkConst `_proof) else return .continue)

/-- Map the library's namespace to `GLChallenge`. -/
meta def normalizeName (n : Name) : Name := n.replacePrefix `GLSolvability `GLChallenge

/-- A printed form of a term, insensitive to bound-variable names; with `normalize`, also to
proofs and to the namespace. -/
meta def render (normalize : Bool) (e : Expr) : CommandElabM String := do
  let e ← if normalize then
      let e ← liftTermElabM (eraseProofs e)
      pure (e.replace fun | .const n ls => some (.const (normalizeName n) ls) | _ => none)
    else pure e
  return toString (eraseBinderNames e)

/-- The definitions of `Challenge.lean` (with the auxiliary constants of the structure
`IsVortexProfile`), by their names relative to the namespace. -/
meta def copiedConstants : List Name := [
  `LocallyHolder, `IsVortexProfile, `IsVortexProfile.mk, `IsVortexProfile.rec,
  `IsVortexProfile.continuousOn, `IsVortexProfile.contDiffOn, `IsVortexProfile.ode,
  `IsVortexProfile.apply_zero, `IsVortexProfile.tendsto_atTop,
  `vortex, `linearizedOp, `psi, `normStar, `normStarStar, `SatisfiesOrthogonality]

/-- Each theorem of `Challenge.lean` with the `Prop`-valued definition that states it. -/
meta def statementPairs : List (String × Name × Name) := [
  ("TheoremV", `isVortexProfile_exists_unique, `TheoremV),
  ("CorollaryV", `IsVortexProfile.pos_and_vortex_ne_zero, `CorollaryV),
  ("TheoremA", `exists_solution_of_orthogonal, `TheoremA),
  ("TheoremB", `exists_solution, `TheoremB),
  ("Nondegeneracy", `exists_eq_of_linearizedOp_eq_zero, `Nondegeneracy)]

/-- Write a fingerprint to `$GL_FINGERPRINT_DIR/<label>.txt`. The definitions are read from the
namespace `ns`. The statements are the types of the theorems of `Challenge.lean`, or, with
`fromProps`, the values of the `Prop`-valued definitions in `ns`. -/
meta def fingerprint (label : String) (ns : Name) (fromProps normalize : Bool) :
    CommandElabM Unit := do
  let env ← getEnv
  let mut out := ""
  for n in copiedConstants do
    let some ci := env.find? (ns ++ n) | throwError "missing constant {ns ++ n}"
    out := out ++ s!"{n} : {← render normalize ci.type}\n"
    if let some v := ci.value? (allowOpaque := true) then
      out := out ++ s!"{n} := {← render normalize v}\n"
    if let .inductInfo iv := ci then
      let ctors := iv.ctors.map normalizeName
      out := out ++ s!"{n} ctors {ctors} params {iv.numParams} indices {iv.numIndices}\n"
  for (label, thm, prop) in statementPairs do
    if fromProps then
      let some ci := env.find? (ns ++ prop) | throwError "missing constant {ns ++ prop}"
      let some v := ci.value? | throwError "{ns ++ prop} is not a definition"
      out := out ++ s!"statement {label} : {← render normalize v}\n"
    else
      let some ci := env.find? (`GLChallenge ++ thm) | throwError "missing {`GLChallenge ++ thm}"
      out := out ++ s!"statement {label} : {← render normalize ci.type}\n"
  let some dir ← IO.getEnv "GL_FINGERPRINT_DIR" | throwError "GL_FINGERPRINT_DIR is not set"
  IO.FS.writeFile (dir ++ "/" ++ label ++ ".txt") out

end GLStatementCheck
