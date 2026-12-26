import experiments.fattree.runs.trial.Comm
import LeanBatfishLib
import experiments.fattree.spec.Spec

/-!
# A deterministic abstract interpreter of route maps

For the route maps of the fat tree, the run of a policy on a route depends on the route only
through which of a few *tracked* communities it carries (and, for the WAN import, on its
network being external). `aExec` and friends mirror `Policy.exec` and friends on that
abstraction: they compute the result of each statement and which tracked communities the
output route carries. They give up (`none`) on any construct they do not model.
-/

namespace FatTree.Exits.K4.Trial

open LeanBatfish LeanBatfish.Policy

/-- The communities the abstraction tracks. -/
def tracked : List Community :=
  [tenantTag 1, tenantTag 2, tenantTag 3, tenantTag 4, tenantTag 5, tenantTag 6, tenantTag 7,
   tenantTag 8, downTag, externalTag, Bgp.noExport, Bgp.noAdvertise]

/-- Which tracked communities a route carries. -/
abbrev Bits := Community → Bool

/-- What the abstraction knows: the configuration, and the tracked communities of the original
route. -/
structure AEnv where
  cfg : Configuration
  K : Bits

/-- First-match community-set ACL lines, given the value of each line's match. -/
def aclWith (g : CommunitySetMatchExpr → Option Bool) :
    List (LineAction × CommunitySetMatchExpr) → Option Bool
  | [] => some false
  | (act, e) :: rest =>
    match g e with
    | some true => some (act == .permit)
    | some false => aclWith g rest
    | none => none

/-- A community-set match on the original route's communities. -/
def aCsm (E : AEnv) : Nat → CommunitySetMatchExpr → Option Bool
  | _ + 2, .hasCommunity (.is c) => if c ∈ tracked then some (E.K c) else none
  | f + 1, .reference name =>
    match E.cfg.communitySetMatchExprs.find? name with
    | some e => aCsm E f e
    | none => none
  | f + 1, .acl lines => aclWith (aCsm E f) lines.toList
  | _, _ => none

/-- The prefix lists that only permit networks of the fabric's blocks: an external network
never matches them. -/
def fabricOnly (l : RouteFilterList) : Bool :=
  l.lines.all fun line => line.action != .permit ||
    fabricBlocks.any fun q => (NetRange.mk line.ipWildcard line.lengthRange).subset
      (NetRange.under q q.len.val 32)

/-- Run statements in order with `g`, stopping at the first that exits or returns. -/
def aSeq (g : Statement → Bits → Option (Result × Bits)) :
    List Statement → Bits → Option (Option Result × Bits)
  | [], a => some (none, a)
  | st :: rest, a =>
    match g st a with
    | some (r, a') => if r.exit || r.ret then some (some r, a') else aSeq g rest a'
    | none => none

/-- A conjunction of boolean expressions evaluated with `g`. -/
def aConj (g : BooleanExpr → Bits → Option (Result × Bits)) :
    List BooleanExpr → Bits → Option (Result × Bits)
  | [], a => some ({ value := true }, a)
  | e :: rest, a =>
    match g e a with
    | some (r, a') =>
      if r.exit then some (r, a')
      else if !r.value then some ({ r with ret := false }, a')
      else aConj g rest a'
    | none => none

/-- `union [input, literal L]`: the input communities and those of `L`. -/
def unionLit? : CommunitySetExpr → Option (Array Community)
  | .union es =>
    match es.toList with
    | [.input, .literal L] => some L
    | _ => none
  | _ => none

/-- The static statements the route maps use. -/
def aStatic : StaticStatementType → Option Result
  | .exitAccept => some { exit := true, value := true }
  | .exitReject => some { exit := true, value := false }
  | .returnTrue => some { ret := true, value := true }
  | .returnFalse => some { ret := true, value := false }
  | .returnLocalDefaultAction => some { ret := true, value := false }
  | _ => none

mutual

def aAll (E : AEnv) : Nat → Array Statement → Bits → Option (Option Result × Bits)
  | 0, _, _ => none
  | f + 1, stmts, a => aSeq (aExec E f) stmts.toList a

def aCall (E : AEnv) : Nat → RoutingPolicy → Bits → Option (Result × Bits)
  | 0, _, _ => none
  | f + 1, p, a =>
    match aSeq (aExec E f) p.statements.toList a with
    | some (some r, a') => some (if r.exit then r else { r with ret := false }, a')
    | some (none, a') => some ({ fallThrough := true, value := false }, a')
    | none => none

def aExec (E : AEnv) : Nat → Statement → Bits → Option (Result × Bits)
  | 0, _, _ => none
  | f + 1, st, a =>
    match st with
    | .static t => (aStatic t).map (·, a)
    | .ifThen g ts fs =>
      match aEval E f g a with
      | some (gr, a1) =>
        if gr.exit then some (gr, a1) else
        match aAll E f (if gr.value then ts else fs) a1 with
        | some (some r, a2) => some (r, a2)
        | some (none, a2) => some ({ fallThrough := true }, a2)
        | none => none
      | none => none
    | .traceable inner =>
      match aAll E f inner a with
      | some (some r, a2) => some (r, a2)
      | some (none, a2) => some ({ fallThrough := true }, a2)
      | none => none
    | .setLocalPreference (.literal _) => some ({}, a)
    | .setMetric (.literal _) => some ({}, a)
    | .setCommunities e =>
      match unionLit? e with
      | some L => some ({}, fun c => E.K c || decide (c ∈ L))
      | none => none
    | _ => none

def aEval (E : AEnv) : Nat → BooleanExpr → Bits → Option (Result × Bits)
  | 0, _, _ => none
  | f + 1, e, a =>
    match e with
    | .static .true => some ({ value := true }, a)
    | .static .false => some ({ value := false }, a)
    | .call name =>
      match E.cfg.routingPolicies.find? name with
      | some p => (aCall E f p a).map fun (r, a') => ({ r with ret := false }, a')
      | none => none
    | .conjunction es => aConj (aEval E f) es.toList a
    | .matchCommunities .input me => (aCsm E policyFuel me).map fun v => ({ value := v }, a)
    | .matchPrefixSet (.named name) =>
      match E.cfg.routeFilterLists.find? name with
      | some l => if fabricOnly l then some ({ value := false }, a) else none
      | none => none
    | _ => none

end

/-- The abstract run of a policy, from an output route that carries the original's tracked
communities: whether it accepts, and the tracked communities of the output. -/
def aProcess (E : AEnv) (p : RoutingPolicy) : Option (Bool × Bits) :=
  (aCall E policyFuel p E.K).map fun (r, a) => (r.value, a)

end FatTree.Exits.K4.Trial
