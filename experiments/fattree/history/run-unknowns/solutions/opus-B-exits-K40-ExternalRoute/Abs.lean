import LeanBatfish
import experiments.fattree.runs.trial.Comm

/-!
# Running a policy on what is known of a route

The fabric's policies (Cisco route maps, as Batfish models them) only test whether the route
carries given communities, test the fabric's prefix list, add literal communities to the
route's own, and set the local preference and the MED. `absExec` runs a policy of that kind
knowing only some of the route's communities (`AEnv.kn`) and the outcome of some prefix
tests (`AEnv.pfx`): it gives the policy's result and the communities it adds, or `none` when
what is known does not decide, or the policy leaves this fragment. `Sound` relates it to the
interpreter.
-/

namespace FatTree.Exits.K40.Sol

open LeanBatfish LeanBatfish.Policy

/-- What is known when a policy runs. -/
structure AEnv where
  cfg : Configuration
  /-- Whether the route carries a community, where known. -/
  kn : Community → Option Bool
  /-- The outcome of a prefix test, where known. -/
  pfx : PrefixSetExpr → Option Bool

/-- First-match lines over known tests. -/
def absAcl (f : CommunitySetMatchExpr → Option Bool) :
    List (LineAction × CommunitySetMatchExpr) → Option Bool
  | [] => some false
  | (a, e) :: rest => match f e with
    | some true => some (a == .permit)
    | some false => absAcl f rest
    | none => none

/-- A test on the route's communities. -/
def absCSM (E : AEnv) : Nat → CommunitySetMatchExpr → Option Bool
  | 0, _ => none
  | f + 1, .hasCommunity (.is c) => match f with
    | 0 => none
    | _ + 1 => E.kn c
  | f + 1, .reference name => match E.cfg.communitySetMatchExprs.find? name with
    | some e => absCSM E f e
    | none => none
  | f + 1, .acl lines => absAcl (absCSM E f) lines.toList
  | _ + 1, _ => none

/-- The outcome of a statement and the communities added by the last `set community`. -/
abbrev AR := Option (Result × List Community)

def seqStmts (g : Statement → List Community → AR) :
    List Statement → List Community → Option (Option Result × List Community)
  | [], A => some (none, A)
  | st :: rest, A => match g st A with
    | some (r, A') => if r.exit || r.ret then some (some r, A') else seqStmts g rest A'
    | none => none

def callStmts (g : Statement → List Community → AR) : List Statement → List Community → AR
  | [], A => some ({ fallThrough := true, value := false }, A)
  | st :: rest, A => match g st A with
    | some (r, A') =>
      if r.exit then some (r, A') else if r.ret then some ({ r with ret := false }, A')
      else callStmts g rest A'
    | none => none

def conjLoop (g : BooleanExpr → List Community → AR) : List BooleanExpr → List Community → AR
  | [], A => some ({ value := true }, A)
  | c :: rest, A => match g c A with
    | some (r, A') =>
      if r.exit then some (r, A') else if !r.value then some ({ r with ret := false }, A')
      else conjLoop g rest A'
    | none => none

def finishAll : Option (Option Result × List Community) → AR
  | some (some r, A) => some (r, A)
  | some (none, A) => some ({ fallThrough := true }, A)
  | none => none

mutual

def absExec (E : AEnv) : Nat → Statement → List Community → AR
  | 0, _, _ => none
  | f + 1, .static t, A => match t with
    | .exitAccept => some ({ exit := true, value := true }, A)
    | .exitReject => some ({ exit := true, value := false }, A)
    | .returnFalse => some ({ ret := true, value := false }, A)
    | .returnTrue => some ({ ret := true, value := true }, A)
    | .returnLocalDefaultAction => some ({ ret := true, value := false }, A)
    | _ => none
  | f + 1, .ifThen g ts fs, A => match absEval E f g A with
    | some (gr, A') => if gr.exit then some (gr, A') else
        finishAll (absExecAll E f (if gr.value then ts else fs) A')
    | none => none
  | f + 1, .traceable inner, A => finishAll (absExecAll E f inner A)
  | _ + 1, .setCommunities e, _ => match e with
    | .union es => match es.toList with
      | [.input, .literal L] => some ({}, L.toList)
      | _ => none
    | _ => none
  | _ + 1, .setLocalPreference e, A => match e with
    | .literal _ => some ({}, A)
    | _ => none
  | _ + 1, .setMetric e, A => match e with
    | .literal _ => some ({}, A)
    | _ => none
  | _ + 1, .comment, A => some ({}, A)
  | _ + 1, _, _ => none

def absExecAll (E : AEnv) : Nat → Array Statement → List Community →
    Option (Option Result × List Community)
  | 0, _, _ => none
  | f + 1, sts, A => seqStmts (absExec E f) sts.toList A

def absCall (E : AEnv) : Nat → RoutingPolicy → List Community → AR
  | 0, _, _ => none
  | f + 1, p, A => callStmts (absExec E f) p.statements.toList A

def absEval (E : AEnv) : Nat → BooleanExpr → List Community → AR
  | 0, _, _ => none
  | _ + 1, .static .true, A => some ({ value := true }, A)
  | _ + 1, .static .false, A => some ({ value := false }, A)
  | f + 1, .call name, A => match E.cfg.routingPolicies.find? name with
    | some p => match absCall E f p A with
      | some (r, A') => some ({ r with ret := false }, A')
      | none => none
    | none => none
  | f + 1, .conjunction es, A => conjLoop (absEval E f) es.toList A
  | f + 1, .not e, A => match absEval E f e A with
    | some (r, A') => some (if r.exit then r else { value := !r.value }, A')
    | none => none
  | _ + 1, .matchPrefixSet ps, A => match E.pfx ps with
    | some b => some ({ value := b }, A)
    | none => none
  | _ + 1, .matchCommunities se me, A => match se with
    | .input => match absCSM E policyFuel me with
      | some b => some ({ value := b }, A)
      | none => none
    | _ => none
  | _ + 1, _, _ => none

end

/-- A policy run from the start: whether it accepts, and the communities it adds. -/
def absProcess (E : AEnv) (p : RoutingPolicy) : Option (Bool × List Community) :=
  match absCall E policyFuel p [] with
  | some (r, A) => some (r.value, A)
  | none => none

end FatTree.Exits.K40.Sol
