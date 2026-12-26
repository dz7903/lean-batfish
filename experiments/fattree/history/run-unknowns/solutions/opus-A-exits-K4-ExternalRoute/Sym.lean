import experiments.fattree.runs.trial.Comm

/-!
# Symbolic evaluation of routing policies

A deterministic evaluator for a fragment of routing policies, given what is known of the
route a policy runs on: the membership of some communities in its community set, and some
route-filter lists that do not permit its network. Guards must be decided by what is known;
writes are recorded (`W`) and applied to the output route afterwards (`applyWs`).
-/

namespace FatTreeProof

open LeanBatfish LeanBatfish.Policy

/-- What is known of the route a policy runs on. -/
structure Know where
  config : Configuration
  comms : List (Community × Bool)
  noPfx : List String

def Know.comm? (K : Know) (c : Community) : Option Bool := (K.comms.find? (·.1 == c)).map (·.2)

/-- A write of a policy to the output route. -/
inductive W
  | lp (v : Int)
  | metric (v : Int)
  /-- The communities become the input route's, with these added. -/
  | comm (cs : Array Community)
  deriving DecidableEq, Repr

def applyW (orig : Route) : W → Route → Route
  | .lp v, r => r.modifyBgp ({ · with localPreference := toU32 v })
  | .metric v, r => { r with metric := v.toNat }
  | .comm cs, r => r.modifyBgp ({ · with
      communities := CommunitySet.ofArray (orig.communities.toArray ++ (CommunitySet.ofArray cs).toArray) })

def applyWs (orig : Route) (ws : List W) (r : Route) : Route := ws.foldl (fun r w => applyW orig w r) r

/-! ## Communities -/

def symCsme (K : Know) : Nat → CommunitySetMatchExpr → Option Bool
  | 0, _ => none
  | _ + 2, .hasCommunity (.is c) => K.comm? c
  | fuel + 1, .reference n =>
    match K.config.communitySetMatchExprs.find? n with
    | some e => symCsme K fuel e
    | none => none
  | fuel + 1, .acl lines => symAcl fuel lines.toList
  | _, _ => none
where
  symAcl (fuel : Nat) : List (LineAction × CommunitySetMatchExpr) → Option Bool
    | [] => some false
    | (a, e) :: rest => do
      let v ← symCsme K fuel e
      if v then some (a == .permit) else symAcl fuel rest

/-! ## Statements and expressions -/

/-- `input` with literal communities added. -/
def unionLit? : CommunitySetExpr → Option (Array Community)
  | .union es =>
    match es.toList with
    | [.input, .literal cs] => some cs
    | _ => none
  | _ => none

/-- Loops: what happens after a statement, and what a loop that runs out yields. -/
def symLoop {α β : Type} (f : α → Option (Result × List W)) (stop : Result → Option β) (tail : β) :
    List α → List W → Option (β × List W)
  | [], ws => some (tail, ws)
  | x :: xs, ws => do
    let (r, ws') ← f x
    match stop r with
    | some b => some (b, ws ++ ws')
    | none => symLoop f stop tail xs (ws ++ ws')

def allStop (r : Result) : Option (Option Result) := if r.exit || r.ret then some (some r) else none
def callStop (r : Result) : Option Result :=
  if r.exit then some r else if r.ret then some { r with ret := false } else none
def conjStop (r : Result) : Option Result :=
  if r.exit then some r else if !r.value then some { r with ret := false } else none

mutual

def symAll (K : Know) : Nat → Array Statement → Option (Option Result × List W)
  | 0, _ => none
  | fuel + 1, stmts => symLoop (symExec K fuel) allStop none stmts.toList []

def symCall (K : Know) : Nat → RoutingPolicy → Option (Result × List W)
  | 0, _ => none
  | fuel + 1, p => symLoop (symExec K fuel) callStop { fallThrough := true, value := false }
      p.statements.toList []

def symExec (K : Know) : Nat → Statement → Option (Result × List W)
  | 0, _ => none
  | fuel + 1, st =>
    match st with
    | .static .returnTrue => some ({ ret := true, value := true }, [])
    | .static .returnFalse => some ({ ret := true, value := false }, [])
    | .static .exitAccept => some ({ exit := true, value := true }, [])
    | .static .exitReject => some ({ exit := true, value := false }, [])
    | .static .returnLocalDefaultAction => some ({ ret := true, value := false }, [])
    | .ifThen g ts fs => do
      let (gr, ws) ← symEval K fuel g
      if gr.exit then some (gr, ws) else
      let (r, ws') ← symAll K fuel (if gr.value then ts else fs)
      match r with
      | some r => some (r, ws ++ ws')
      | none => some ({ fallThrough := true }, ws ++ ws')
    | .traceable inner => do
      let (r, ws) ← symAll K fuel inner
      match r with
      | some r => some (r, ws)
      | none => some ({ fallThrough := true }, ws)
    | .setLocalPreference (.literal v) => some ({}, [.lp v])
    | .setMetric (.literal v) => some ({}, [.metric v])
    | .setCommunities e =>
      match unionLit? e with
      | some cs => some ({}, [.comm cs])
      | none => none
    | _ => none

def symEval (K : Know) : Nat → BooleanExpr → Option (Result × List W)
  | 0, _ => none
  | fuel + 1, e =>
    match e with
    | .call name =>
      match K.config.routingPolicies.find? name with
      | some p => do
        let (r, ws) ← symCall K fuel p
        some ({ r with ret := false }, ws)
      | none => none
    | .conjunction es => symLoop (symEval K fuel) conjStop { value := true } es.toList []
    | .matchCommunities .input me => do
      let v ← symCsme K policyFuel me
      some ({ value := v }, [])
    | .matchPrefixSet (.named n) => if K.noPfx.contains n then some ({ value := false }, []) else none
    | _ => none

end

end FatTreeProof
