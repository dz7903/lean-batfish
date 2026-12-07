import LeanBatfishLib.Smt.Eval

/-!
# More closed terms to evaluate in `simp`

`reduceClosedExtra` is `reduceClosed` for further functions of small values that are total and
structurally recursive (`extraHeads`), such as matching a literal prefix space, as the
redistribution policies of network statements do. Like `reduceClosed`, it replaces a closed
application by its value computed with the compiled code, and the kernel checks the step by
evaluating the term itself.
-/

namespace LeanBatfish.Smt

open Lean Meta Simp

/-- The functions whose closed applications `reduceClosedExtra` evaluates. -/
def extraHeads : List Name :=
  [``LeanBatfish.PrefixSpace.containsPrefix, ``LeanBatfish.AsPath.render,
   ``LeanBatfish.Bgp.AsPath.containsAs]

simproc_decl reduceClosedExtra (_) := fun e => do
  let some h := e.getAppFn.constName? | return .continue
  if e.hasFVar || e.hasMVar || e.hasLooseBVars then return .continue
  unless extraHeads.contains h do return .continue
  if ← isValue e then return .continue
  let some v ← evalToLiteral' e | return .continue
  return .done { expr := v }

end LeanBatfish.Smt
