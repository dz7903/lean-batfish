import Lean
import LeanBatfish
import LeanBatfishLib.Smt.Attr

/-!
# Evaluating closed terms in `simp`

`policy_unfold` runs a policy on a route that is a variable, in a context whose configuration
is a literal. Lookups in the configuration (`NameMap.find? cfg.routingPolicies "TO-CORE"`) are
then closed terms. The simproc `reduceClosed` evaluates such a term with the compiled code
and replaces it by its value, written out with `ToExpr`; the kernel checks the step by
evaluating the term itself (the step is definitional), so nothing is trusted beyond the
kernel. It applies to applications of the functions in `closedHeads` whose arguments have no
free variables.
-/

namespace LeanBatfish.Smt

open Lean Meta Simp

/-- The functions whose closed applications `reduceClosed` evaluates, whatever their type. -/
def closedHeads : List Name :=
  [``LeanBatfish.NameMap.find?, ``LeanBatfish.Policy.useOutputAttributesFor]

/-- The types of the closed terms `reduceClosed` evaluates when their head is a projection or
one of `smallHeads`: small values, such as the fields of a session. -/
def smallTypes : List Name :=
  [``Nat, ``Bool, ``String, ``Int, ``LeanBatfish.Ip, ``LeanBatfish.AllowRemoteAsOut,
   ``Option, ``LeanBatfish.Prefix, ``LeanBatfish.Policy.Session]

/-- Functions of small values that are total and structurally recursive, so that the kernel
can check their evaluation. -/
def smallHeads : List Name :=
  [``LeanBatfish.Bgp.adminCost, ``LeanBatfish.Bgp.clusterIds, ``LeanBatfish.Policy.toU32,
   ``LeanBatfish.Policy.OutputKind.hasBgpAttributes, ``LeanBatfish.Bgp.Session.forPolicy,
   ``toString, ``LeanBatfish.RouteFilterList.permits, ``Array.contains, ``bne, ``BEq.beq,
   ``LeanBatfish.Community.isStandard, ``LeanBatfish.Community.isTransitive]

/-- Whether `e` is already a value: a literal or a constructor applied to values. -/
partial def isValue (e : Expr) : MetaM Bool := do
  if e.isRawNatLit || e.isStringLit then return true
  if let some _ := e.nat? then return true
  let f := e.getAppFn
  let some c := f.constName? | return false
  let some (.ctorInfo _) := (← getEnv).find? c | return false
  e.getAppArgs.allM fun a => do
    if (← inferType a).isSort || (← isProp (← inferType a)) then return true
    isValue a

/-- The values of the closed terms evaluated so far in this file: the same lookups, flags and
memberships come back in every verification condition of a link. -/
initialize closedCache : IO.Ref (Std.HashMap Expr (Option Expr)) ← IO.mkRef {}

unsafe def evalToLiteral (e : Expr) : MetaM (Option Expr) := do
  if let some v := (← closedCache.get).get? e then return v
  let v ← (do
    let some _ ← (try some <$> synthInstance (← mkAppM ``ToExpr #[← inferType e]) catch _ => pure none)
      | return none
    let toExprFn ← mkAppM ``ToExpr.toExpr #[e]
    try
      some <$> evalExpr Expr (mkConst ``Expr) toExprFn
    catch _ => return none : MetaM (Option Expr))
  -- Terms that mention this file's own constants are not kept: in an editor the file is
  -- elaborated again after its definitions change.
  let env ← getEnv
  if e.getUsedConstants.all fun c => (env.getModuleIdxFor? c).isSome then
    closedCache.modify (·.insert e v)
  return v

@[implemented_by evalToLiteral]
opaque evalToLiteral' (e : Expr) : MetaM (Option Expr)

/-- Replace a closed application of a function of `closedHeads` by its value. -/
simproc_decl reduceClosed (_) := fun e => do
  let some h := e.getAppFn.constName? | return .continue
  if e.hasFVar || e.hasMVar || e.hasLooseBVars then return .continue
  unless closedHeads.contains h do
    -- The head first: it is the cheap test, and most closed terms (the parts of literals) fail it.
    unless smallHeads.contains h || (← isProjectionFn h) do return .continue
    let ty ← whnfR (← inferType e)
    let some tn := ty.getAppFn.constName? | return .continue
    unless smallTypes.contains tn do return .continue
    if ← isValue e then return .continue
  let some v ← evalToLiteral' e | return .continue
  return .done { expr := v }

/-- Write the community of a membership test as a literal, in one form, when it is a closed term
(`Bgp.noExport`, a definition of the specification such as `tag 7`): the residuals of the policies name
communities by their literals, and a test under another name would be another fact to `simp` and to the
solver. -/
simproc_decl closedCommunity (LeanBatfish.CommunitySet.contains _ _) := fun e => do
  let c := e.appArg!
  if c.hasFVar || c.hasMVar || c.hasLooseBVars then return .continue
  let some v ← evalToLiteral' c | return .continue
  if v == c then return .continue
  return .visit { expr := mkApp e.appFn! v }

/-- The same for the prefix list of a test (`RouteFilterList.permits`): a list that a specification or an
interface names is written out, as it is in the residuals of the policies. -/
simproc_decl closedFilter (LeanBatfish.RouteFilterList.permits _ _) := fun e => do
  let l := e.appFn!.appArg!
  if l.hasFVar || l.hasMVar || l.hasLooseBVars then return .continue
  let some v ← evalToLiteral' l | return .continue
  if v == l then return .continue
  return .visit { expr := mkApp (mkApp e.appFn!.appFn! v) e.appArg! }

end LeanBatfish.Smt
