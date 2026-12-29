import LeanBatfish

/-!
# An abstract evaluator for the routing policies of the network

Routing policies of Cisco route maps, as Batfish translates them, use a small fragment of the
policy language. `ai` evaluates that fragment on what is known of the original route (an
`AEnv`): which communities it carries, which AS-path regexes it matches, which prefix-list
lines its network matches. Unknown facts branch. It returns every outcome the real
evaluation may have, each with the writes (`Edit`) made to the output route; `none` when the
policy leaves the fragment.
-/

namespace Company.Abs

open LeanBatfish LeanBatfish.Policy

/-- What is known of the original route. -/
structure AEnv where
  comm : Community → Option Bool
  aslist : AsPathAccessList → Option Bool
  rfl : RouteFilterList → Option Bool
  proto : RoutingProtocol

/-- A write to the output route. -/
inductive Edit
  | lp (v : Int)
  | metric (v : Int)
  | comms (L : Array Community)
  deriving Repr, DecidableEq

/-- The communities `SetCommunities (union [input, literal L])` writes. -/
def unionComms (input : CommunitySet) (L : Array Community) : CommunitySet :=
  CommunitySet.ofArray (#[input, CommunitySet.ofArray L].foldl (· ++ ·.toArray) #[])

def applyEdit (orig : Route) : Edit → Route → Route
  | .lp v, o => o.modifyBgp ({ · with localPreference := toU32 v })
  | .metric v, o => { o with metric := v.toNat }
  | .comms L, o => o.modifyBgp ({ · with communities := unionComms orig.communities L })

/-- Apply edits, oldest first (the list is kept newest first). -/
def applyEdits (orig : Route) : List Edit → Route → Route
  | [], o => o
  | e :: es, o => applyEdit orig e (applyEdits orig es o)

abbrev Outs (α : Type) := List (α × List Edit)

def bindO {α β : Type} : Outs α → (α → List Edit → Option (Outs β)) → Option (Outs β)
  | [], _ => some []
  | (a, es) :: rest, f =>
    match f a es, bindO rest f with
    | some x, some y => some (x ++ y)
    | _, _ => none

def aBool : Option Bool → List Bool
  | some b => [b]
  | none => [true, false]

/-- A community-set match expression of the forms the network uses. -/
def aSetMatchBase (E : AEnv) : CommunitySetMatchExpr → Option Bool
  | .hasCommunity (.is c) => E.comm c
  | _ => none

def aAcl (E : AEnv) : List (LineAction × CommunitySetMatchExpr) → Option Bool
  | [] => some false
  | (a, e) :: ls => do
    let v ← aSetMatchBase E e
    if v then pure (a == .permit) else aAcl E ls

def aSetMatch (c : Configuration) (E : AEnv) : CommunitySetMatchExpr → Option Bool
  | .reference name =>
    match c.communitySetMatchExprs.find? name with
    | some (.hasCommunity (.is x)) => E.comm x
    | some (.acl lines) => aAcl E lines.toList
    | _ => none
  | _ => none

/-- `union [input, literal L]`. -/
def unionLit : CommunitySetExpr → Option (Array Community)
  | .union es =>
    match es.toList with
    | [.input, .literal L] => some L
    | _ => none
  | _ => none

structure AI where
  execAll : List Statement → List Edit → Option (Outs (Option Result))
  call : RoutingPolicy → List Edit → Option (Outs Result)
  exec : Statement → List Edit → Option (Outs Result)
  eval : BooleanExpr → List Edit → Option (Outs Result)

def loopExecAll (ex : Statement → List Edit → Option (Outs Result)) :
    List Statement → List Edit → Option (Outs (Option Result))
  | [], es => some [(none, es)]
  | st :: sts, es => do
    let rs ← ex st es
    bindO rs fun r es' =>
      if r.exit || r.ret then some [(some r, es')] else loopExecAll ex sts es'

def loopCall (ex : Statement → List Edit → Option (Outs Result)) (dA : Bool) :
    List Statement → List Edit → Option (Outs Result)
  | [], es => some [({ fallThrough := true, value := dA }, es)]
  | st :: sts, es => do
    let rs ← ex st es
    bindO rs fun r es' =>
      if r.exit then some [(r, es')]
      else if r.ret then some [({ r with ret := false }, es')]
      else loopCall ex dA sts es'

def loopConj (ev : BooleanExpr → List Edit → Option (Outs Result)) :
    List BooleanExpr → List Edit → Option (Outs Result)
  | [], es => some [({ value := true }, es)]
  | e :: rest, es => do
    let rs ← ev e es
    bindO rs fun r es' =>
      if r.exit then some [(r, es')]
      else if !r.value then some [({ r with ret := false }, es')]
      else loopConj ev rest es'

def staticA (dA : Bool) : StaticStatementType → Option Result
  | .defaultAction => some { exit := true, value := dA }
  | .exitAccept => some { exit := true, value := true }
  | .exitReject => some { exit := true, value := false }
  | .fallThrough => some { ret := true, fallThrough := true }
  | .return => some { ret := true }
  | .returnFalse => some { ret := true, value := false }
  | .returnTrue => some { ret := true, value := true }
  | .returnLocalDefaultAction => some { ret := true, value := false }
  | _ => none

def unwrap (o : Option Result) : Result :=
  match o with
  | some r => r
  | none => { fallThrough := true }

def ai (c : Configuration) (E : AEnv) (dA : Bool) : Nat → AI
  | 0 => { execAll := fun _ _ => none, call := fun _ _ => none, exec := fun _ _ => none,
           eval := fun _ _ => none }
  | f + 1 =>
    let I := ai c E dA f
    { execAll := fun sts es => loopExecAll I.exec sts es
      call := fun p es => loopCall I.exec dA p.statements.toList es
      exec := fun st es =>
        match st with
        | .static t => (staticA dA t).map fun r => [(r, es)]
        | .ifThen g ts fs => do
          let gs ← I.eval g es
          bindO gs fun gr es' =>
            if gr.exit then some [(gr, es')]
            else do
              let rs ← I.execAll (if gr.value then ts else fs).toList es'
              pure (rs.map fun (o, es'') => (unwrap o, es''))
        | .comment => some [({}, es)]
        | .setLocalPreference (.literal v) => some [({}, .lp v :: es)]
        | .setMetric (.literal v) => some [({}, .metric v :: es)]
        | .setCommunities e => (unionLit e).map fun L => [({}, .comms L :: es)]
        | .traceable inner => do
          let rs ← I.execAll inner.toList es
          pure (rs.map fun (o, es') => (unwrap o, es'))
        | _ => none
      eval := fun e es =>
        match e with
        | .static .true => some [({ value := true }, es)]
        | .static .false => some [({ value := false }, es)]
        | .call name =>
          match c.routingPolicies.find? name with
          | none => none
          | some p => do
            let rs ← I.call p es
            pure (rs.map fun (r, es') => ({ r with ret := false }, es'))
        | .conjunction cs => loopConj I.eval cs.toList es
        | .not e => do
          let rs ← I.eval e es
          pure (rs.map fun (r, es') => (if r.exit then r else { value := !r.value }, es'))
        | .matchCommunities .input me => do
          let v ← aSetMatch c E me
          pure [({ value := v }, es)]
        | .legacyMatchAsPath name =>
          match c.asPathAccessLists.find? name with
          | none => none
          | some l => some ((aBool (E.aslist l)).map fun v => ({ value := v }, es))
        | .matchPrefixSet (.named name) =>
          match c.routeFilterLists.find? name with
          | none => none
          | some l => some ((aBool (E.rfl l)).map fun v => ({ value := v }, es))
        | .matchProtocol ps => some [({ value := ps.contains E.proto }, es)]
        | _ => none }

/-- The outcomes of running a policy from no edits: whether it accepts, and the edits. -/
def outcomes (c : Configuration) (E : AEnv) (p : RoutingPolicy) : Option (List (Bool × List Edit)) :=
  ((ai c E false policyFuel).call p []).map fun rs => rs.map fun (r, es) => (r.value, es)

end Company.Abs
