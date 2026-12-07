import Lean

/-!
# Naming private auxiliaries of other modules

Lean's `Array.qsort` recurses through `let rec` auxiliaries that are private to its module.
`private% Array.qsort.sort` is the constant `_private.….Array.qsort.sort`, and
`private_unfold Array.qsort.sort` rewrites the goal once with its unfolding equation, so that
facts about `qsort` can be stated and proved here.
-/

namespace LeanBatfish.Smt

open Lean Elab Meta Term Tactic

def findPrivate (n : Name) : MetaM Name := do
  let some (c, _) := (← getEnv).constants.map₁.toList.find? fun (c, _) =>
      privateToUserName? c == some n
    | throwError "no private constant {n}"
  return c

elab "private% " n:ident : term => do
  let c ← findPrivate n.getId
  let info ← getConstInfo c
  let us ← info.levelParams.mapM fun _ => mkFreshLevelMVar
  return mkConst c us

elab "private_unfold " n:ident : tactic => do
  let c ← findPrivate n.getId
  let some eq ← getUnfoldEqnFor? c
    | -- Not recursive: unfold by delta.
      replaceMainGoal [← (← getMainGoal).deltaTarget (· == c)]
  let goal ← getMainGoal
  let r ← goal.rewrite (← goal.getType) (← mkConstWithFreshMVarLevels eq)
  let goal' ← goal.replaceTargetEq r.eNew r.eqProof
  replaceMainGoal (goal' :: r.mvarIds)

end LeanBatfish.Smt
