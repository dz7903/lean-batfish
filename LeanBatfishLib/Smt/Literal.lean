import Lean

/-!
# Values as literal terms

`literal_def name : T := e` evaluates `e` (compiled) when the file is elaborated and defines
`name` as the value, written out as a term with `ToExpr T`. Unlike `def name := e`, the
definition unfolds to constructors, so tactics can match on it without running `e`.
-/

namespace LeanBatfish.Smt

open Lean Elab Command Meta

syntax (name := literalDef) "literal_def " ident " : " term " := " term : command

unsafe def evalLiteral (ty : Expr) (e : Expr) : TermElabM Expr := do
  let toExprFn ← mkAppM ``ToExpr.toExpr #[e]
  let v ← evalExpr Expr (mkConst ``Expr) toExprFn
  return v

@[command_elab literalDef]
unsafe def elabLiteralDef : CommandElab := fun stx => do
  let name := stx[1].getId
  let ns ← getCurrNamespace
  let name := ns ++ name
  liftTermElabM do
    let ty ← Term.elabType stx[3]
    let e ← Term.elabTermEnsuringType stx[5] ty
    Term.synthesizeSyntheticMVarsNoPostponing
    let e ← instantiateMVars e
    let v ← evalLiteral ty e
    addAndCompile <| .defnDecl {
      name, levelParams := [], type := ty, value := v, hints := .regular 0, safety := .safe }
    enableRealizationsForConst name

end LeanBatfish.Smt
