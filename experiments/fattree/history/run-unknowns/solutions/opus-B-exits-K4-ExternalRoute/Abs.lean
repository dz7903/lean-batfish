import LeanBatfishLib

/-!
# An exact abstract evaluator for a fragment of routing policies

For a policy in a small fragment (route maps that match communities, named prefix lists and
protocols, and set local preference, metric, weight, origin, and communities as the input's
plus a literal set), the outcome depends only on which of finitely many *tracked* communities
the original route carries, its protocol and the value of the named prefix lists on its
network. `absCall` computes the outcome from those; `absCall_sound` says the interpreter
agrees.
-/

namespace FatTree.Abs

open LeanBatfish LeanBatfish.Policy

/-- What the abstract evaluator knows of the original route. -/
structure AIn where
  config : Configuration
  tracked : List Community
  present : List Community
  proto : Option RoutingProtocol
  named : List (String × Bool)

/-- The abstract state: the flags of the interpreter that decide the outcome, and the
communities last set (`none`: not set). -/
structure AS where
  da : Bool := false
  lda : Bool := false
  cec : Bool := false
  csc : Bool := false
  supp : Option Bool := none
  comms : Option (Array Community) := none

def absHas (A : AIn) (c : Community) : Option Bool :=
  if A.tracked.contains c then some (A.present.contains c) else none

def absAcl (m : CommunitySetMatchExpr → Option Bool) :
    List (LineAction × CommunitySetMatchExpr) → Option Bool
  | [] => some false
  | (action, e) :: rest => do
    if ← m e then return action == .permit
    absAcl m rest

def absSetMatch (A : AIn) : Nat → CommunitySetMatchExpr → Option Bool
  | 0, _ => none
  | fuel + 1, e =>
    match e with
    | .hasCommunity (.is c) => if fuel = 0 then none else absHas A c
    | .reference name =>
      match A.config.communitySetMatchExprs.find? name with
      | some e => absSetMatch A fuel e
      | none => none
    | .acl lines => absAcl (absSetMatch A fuel) lines.toList
    | _ => none

def absStatic : StaticStatementType → AS → Option (Result × AS)
  | .defaultAction, a => some ({ exit := true, value := a.da }, a)
  | .exitAccept, a => some ({ exit := true, value := true }, a)
  | .exitReject, a => some ({ exit := true, value := false }, a)
  | .fallThrough, a => some ({ ret := true, fallThrough := true }, a)
  | .return, a => some ({ ret := true }, a)
  | .returnFalse, a => some ({ ret := true, value := false }, a)
  | .returnTrue, a => some ({ ret := true, value := true }, a)
  | .returnLocalDefaultAction, a => some ({ ret := true, value := a.lda }, a)
  | .setDefaultActionAccept, a => some ({}, { a with da := true })
  | .setDefaultActionReject, a => some ({}, { a with da := false })
  | .setLocalDefaultActionAccept, a => some ({}, { a with lda := true })
  | .setLocalDefaultActionReject, a => some ({}, { a with lda := false })
  | .suppress, a => some ({}, { a with supp := some true })
  | .unsuppress, a => some ({}, { a with supp := some false })
  | _, _ => none

/-- `execAll`'s loop. -/
def seqAll (ex : Statement → AS → Option (Result × AS)) :
    List Statement → AS → Option (Option Result × AS)
  | [], a => some (none, a)
  | st :: rest, a => do
    let (r, a1) ← ex st a
    if r.exit || r.ret then some (some r, a1) else seqAll ex rest a1

/-- `callPolicy`'s loop. -/
def seqCall (ex : Statement → AS → Option (Result × AS)) :
    List Statement → AS → Option (Result × AS)
  | [], a => some ({ fallThrough := true, value := a.da }, a)
  | st :: rest, a => do
    let (r, a1) ← ex st a
    if r.exit then some (r, a1)
    else if r.ret then some ({ r with ret := false }, a1)
    else seqCall ex rest a1

/-- `conjunction`'s loop. -/
def seqConj (ev : BooleanExpr → AS → Option (Result × AS)) :
    List BooleanExpr → AS → Option (Result × AS)
  | [], a => some ({ value := true }, a)
  | c :: rest, a => do
    let (r, a1) ← ev c a
    if r.exit then some (r, a1)
    else if !r.value then some ({ r with ret := false }, a1)
    else seqConj ev rest a1

def unionLit? (es : Array CommunitySetExpr) : Option (Array Community) :=
  match es.toList with
  | [.input, .literal L] => some L
  | _ => none

mutual

def absExecAll (A : AIn) : Nat → Array Statement → AS → Option (Option Result × AS)
  | 0, _, _ => none
  | fuel + 1, stmts, a => seqAll (absExec A fuel) stmts.toList a

def absCall (A : AIn) : Nat → RoutingPolicy → AS → Option (Result × AS)
  | 0, _, _ => none
  | fuel + 1, p, a => seqCall (absExec A fuel) p.statements.toList a

def absExec (A : AIn) : Nat → Statement → AS → Option (Result × AS)
  | 0, _, _ => none
  | fuel + 1, st, a =>
    match st with
    | .static t => absStatic t a
    | .ifThen g ts fs => do
      let (gr, a1) ← absEval A fuel g a
      if gr.exit then some (gr, a1) else do
        let (ro, a2) ← absExecAll A fuel (if gr.value then ts else fs) a1
        some (ro.getD { fallThrough := true }, a2)
    | .call name =>
      match A.config.routingPolicies.find? name with
      | none => some ({ value := false }, a)
      | some p => do
        let (r, a1) ← absCall A fuel p { a with csc := true }
        some ({ r with ret := false }, { a1 with csc := a.csc })
    | .comment => some ({}, a)
    | .setLocalPreference (.literal _) => some ({}, a)
    | .setMetric (.literal _) => some ({}, a)
    | .setWeight _ => some ({}, a)
    | .setOrigin _ => some ({}, a)
    | .setCommunities (.union es) => do
      let L ← unionLit? es
      some ({}, { a with comms := some L })
    | .traceable inner => do
      let (ro, a1) ← absExecAll A fuel inner a
      some (ro.getD { fallThrough := true }, a1)
    | _ => none

def absEval (A : AIn) : Nat → BooleanExpr → AS → Option (Result × AS)
  | 0, _, _ => none
  | fuel + 1, e, a =>
    match e with
    | .static t => some ({ value := match t with
        | .callExprContext => a.cec
        | .callStatementContext => a.csc
        | .false => false
        | .true => true }, a)
    | .call name =>
      match A.config.routingPolicies.find? name with
      | none => some ({ value := false }, a)
      | some p => do
        let (r, a1) ← absCall A fuel p { a with cec := true }
        some ({ r with ret := false }, { a1 with cec := a.cec, lda := a.lda })
    | .conjunction es => seqConj (absEval A fuel) es.toList a
    | .not e => do
      let (r, a1) ← absEval A fuel e a
      some (if r.exit then r else { value := !r.value }, a1)
    | .matchPrefixSet (.named nm) =>
      match A.config.routeFilterLists.find? nm with
      | none => some ({ value := false }, a)
      | some _ => do
        let b ← A.named.lookup nm
        some ({ value := b }, a)
    | .matchProtocol ps => do
      let pr ← A.proto
      some ({ value := ps.contains pr }, a)
    | .matchCommunities .input me => do
      let b ← absSetMatch A policyFuel me
      some ({ value := b }, a)
    | _ => none

end

/-- The outcome of a policy: whether it accepts, and the communities it last set. -/
def absProcess (A : AIn) (p : RoutingPolicy) : Option (Bool × Option (Array Community)) := do
  let (r, a) ← absCall A policyFuel p {}
  some (r.value && a.supp != some true, a.comms)

end FatTree.Abs
