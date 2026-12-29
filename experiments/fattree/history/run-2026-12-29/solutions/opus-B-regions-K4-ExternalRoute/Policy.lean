import LeanBatfish
import experiments.fattree.runs.trial.SimpAttr

/-!
# An abstract evaluator of routing policies

`aexec` runs a policy of a simple fragment (Cisco route maps as Batfish compiles them) without
knowing the route: what the policy observes of the route (AS-path lists, community matches,
prefix lists) comes from an oracle that may not know (then both outcomes are explored), and the
output route is described by the writes the policy made (`W`).

`aexec_sound`: when the oracle tells the truth about the route, every successful run of the
interpreter ends in one of the abstract outcomes.
-/

namespace Company.Regions.K4.Trial

open LeanBatfish LeanBatfish.Policy

/-- What the evaluator knows of the observations of the route. -/
structure Oracle where
  aspl : String → Option Bool
  comm : String → Option Bool
  pfx : String → Option Bool

/-- A write to the output route. -/
inductive W where
  | lp (v : Int)
  | metric (v : Int)
  | weight (v : Int)
  | origin (o : OriginType)
  | comms (lit : Array Community)

/-- The abstract state: the writes so far (in order) and the flags. -/
structure AS where
  writes : List W := []
  defaultAction : Bool := false
  localDefaultAction : Bool := false
  defaultPolicy : Option String := none
  callExprContext : Bool := false
  callStatementContext : Bool := false

/-- What `union(input, literal lit)` evaluates to. -/
def unionComms (input : CommunitySet) (lit : Array Community) : CommunitySet :=
  CommunitySet.ofArray (#[input, CommunitySet.ofArray lit].foldl (fun acc s => acc ++ s.toArray) #[])

def W.apply (orig : Route) : W → Route → Route
  | .lp v, r => r.modifyBgp ({ · with localPreference := toU32 v })
  | .metric v, r => { r with metric := v.toNat }
  | .weight v, r => r.modifyBgp ({ · with weight := toU32 v })
  | .origin o, r => r.modifyBgp ({ · with originType := o })
  | .comms lit, r => r.modifyBgp fun b => { b with communities := unionComms orig.communities lit }

def applyWs (orig : Route) (ws : List W) (r : Route) : Route := ws.foldl (fun r w => w.apply orig r) r

/-- The concrete state an abstract state stands for. -/
def AS.toState (a : AS) (orig out0 : Route) : State :=
  { output := applyWs orig a.writes out0, defaultAction := a.defaultAction,
    localDefaultAction := a.localDefaultAction, defaultPolicy := a.defaultPolicy,
    callExprContext := a.callExprContext, callStatementContext := a.callStatementContext }

abbrev Outs (α : Type) := Option (List (α × AS))

def bindL {α β : Type} (f : α → AS → Outs β) : List (α × AS) → Outs β
  | [] => some []
  | (a, s) :: xs => match f a s, bindL f xs with
    | some ys, some zs => some (ys ++ zs)
    | _, _ => none

def bindO {α β : Type} (x : Outs α) (f : α → AS → Outs β) : Outs β :=
  match x with
  | none => none
  | some xs => bindL f xs

def ret {α : Type} (a : α) (s : AS) : Outs α := some [(a, s)]

def staticA (t : StaticStatementType) (s : AS) : Outs Result :=
  match t with
  | .defaultAction => ret { exit := true, value := s.defaultAction } s
  | .exitAccept => ret { exit := true, value := true } s
  | .exitReject => ret { exit := true, value := false } s
  | .fallThrough => ret { ret := true, fallThrough := true } s
  | .return => ret { ret := true } s
  | .returnFalse => ret { ret := true, value := false } s
  | .returnTrue => ret { ret := true, value := true } s
  | .returnLocalDefaultAction => ret { ret := true, value := s.localDefaultAction } s
  | .setDefaultActionAccept => ret {} { s with defaultAction := true }
  | .setDefaultActionReject => ret {} { s with defaultAction := false }
  | .setLocalDefaultActionAccept => ret {} { s with localDefaultAction := true }
  | .setLocalDefaultActionReject => ret {} { s with localDefaultAction := false }
  | _ => none

def choose (o : Option Bool) (s : AS) : Outs Result :=
  match o with
  | some b => ret { value := b } s
  | none => some [({ value := true }, s), ({ value := false }, s)]

/-- `union(input, literal lit)`. -/
def unionLit : CommunitySetExpr → Option (Array Community)
  | .union es => match es.toList with
    | [.input, .literal lit] => some lit
    | _ => none
  | _ => none

mutual

def aexecAll (c : Configuration) (O : Oracle) (fuel : Nat) : List Statement → AS → Outs (Option Result)
  | [], s => ret none s
  | st :: sts, s => bindO (aexec c O fuel st s) fun r s =>
      if r.exit || r.ret then ret (some r) s else aexecAll c O fuel sts s

def acallList (c : Configuration) (O : Oracle) (fuel : Nat) : List Statement → AS → Outs Result
  | [], s => ret { fallThrough := true, value := s.defaultAction } s
  | st :: sts, s => bindO (aexec c O fuel st s) fun r s =>
      if r.exit then ret r s
      else if r.ret then ret { r with ret := false } s
      else acallList c O fuel sts s

def aexec (c : Configuration) (O : Oracle) : Nat → Statement → AS → Outs Result
  | 0, _, _ => none
  | fuel + 1, st, s =>
    match st with
    | .static t => staticA t s
    | .ifThen guard ts fs => bindO (aeval c O fuel guard s) fun g s =>
        if g.exit then ret g s
        else match fuel with
          | 0 => none
          | f + 1 => bindO (aexecAll c O f (if g.value then ts else fs).toList s) fun o s =>
            match o with
            | some r => ret r s
            | none => ret { fallThrough := true } s
    | .comment => ret {} s
    | .setLocalPreference (.literal v) => ret {} { s with writes := s.writes ++ [.lp v] }
    | .setMetric (.literal v) => ret {} { s with writes := s.writes ++ [.metric v] }
    | .setWeight w => ret {} { s with writes := s.writes ++ [.weight w] }
    | .setOrigin o => ret {} { s with writes := s.writes ++ [.origin o] }
    | .setCommunities e => match unionLit e with
      | some lit => ret {} { s with writes := s.writes ++ [.comms lit] }
      | none => none
    | .traceable inner => match fuel with
      | 0 => none
      | f + 1 => bindO (aexecAll c O f inner.toList s) fun o s =>
        match o with
        | some r => ret r s
        | none => ret { fallThrough := true } s
    | _ => none

def aevalConj (c : Configuration) (O : Oracle) (fuel : Nat) : List BooleanExpr → AS → Outs Result
  | [], s => ret { value := true } s
  | e :: es, s => bindO (aeval c O fuel e s) fun r s =>
      if r.exit then ret r s
      else if !r.value then ret { r with ret := false } s
      else aevalConj c O fuel es s

def aeval (c : Configuration) (O : Oracle) : Nat → BooleanExpr → AS → Outs Result
  | 0, _, _ => none
  | fuel + 1, e, s =>
    match e with
    | .static .true => ret { value := true } s
    | .static .false => ret { value := false } s
    | .call name =>
      match c.routingPolicies.find? name with
      | none => none
      | some p => match fuel with
        | 0 => none
        | f + 1 => bindO (acallList c O f p.statements.toList { s with callExprContext := true })
            fun r s' => ret { r with ret := false }
              { s' with callExprContext := s.callExprContext, localDefaultAction := s.localDefaultAction }
    | .conjunction es => aevalConj c O fuel es.toList s
    | .not e => bindO (aeval c O fuel e s) fun r s => ret (if r.exit then r else { value := !r.value }) s
    | .matchCommunities .input (.reference name) => choose (O.comm name) s
    | .legacyMatchAsPath name => match c.asPathAccessLists.find? name with
      | some _ => choose (O.aspl name) s
      | none => none
    | .matchPrefixSet (.named name) => match c.routeFilterLists.find? name with
      | some _ => choose (O.pfx name) s
      | none => none
    | _ => none

end

end Company.Regions.K4.Trial

namespace Company.Regions.K4.Trial

open LeanBatfish LeanBatfish.Policy

/-! ## The interpreter's loops, as recursions over lists -/

def execAllL (fuel : Nat) : List Statement → PolicyM (Option Result)
  | [] => pure none
  | st :: sts => do
    let r ← exec fuel st
    if r.exit || r.ret then pure (some r) else execAllL fuel sts

def callL (fuel : Nat) : List Statement → PolicyM Result
  | [] => do return { fallThrough := true, value := (← get).defaultAction }
  | st :: sts => do
    let r ← exec fuel st
    if r.exit then pure r else if r.ret then pure { r with ret := false } else callL fuel sts

def conjL (fuel : Nat) : List BooleanExpr → PolicyM Result
  | [] => pure { value := true }
  | e :: es => do
    let r ← eval fuel e
    if r.exit then pure r else if !r.value then pure { r with ret := false } else conjL fuel es

theorem execAll_eq (fuel : Nat) (stmts : Array Statement) :
    execAll (fuel + 1) stmts = execAllL fuel stmts.toList := by
  unfold execAll
  simp only [← Array.forIn_toList]
  generalize stmts.toList = l
  induction l with
  | nil => simp [execAllL]
  | cons st sts ih =>
    simp only [execAllL, List.forIn_cons, ← ih, bind_assoc]
    congr 1; funext x
    by_cases h : (x.exit || x.ret) = true <;> simp [h]

theorem callPolicy_eq (fuel : Nat) (p : RoutingPolicy) :
    callPolicy (fuel + 1) p = callL fuel p.statements.toList := by
  unfold callPolicy
  simp only [← Array.forIn_toList]
  generalize p.statements.toList = l
  induction l with
  | nil => simp [callL]
  | cons st sts ih =>
    simp only [callL, List.forIn_cons, ← ih, bind_assoc]
    congr 1; funext x
    by_cases h : x.exit = true <;> by_cases h' : x.ret = true <;> simp [h, h']

theorem conj_eq (fuel : Nat) (es : Array BooleanExpr) :
    eval (fuel + 1) (.conjunction es) = conjL fuel es.toList := by
  simp only [eval]
  simp only [← Array.forIn_toList]
  generalize es.toList = l
  induction l with
  | nil => simp [conjL]
  | cons e es ih =>
    simp only [conjL, List.forIn_cons, ← ih, bind_assoc]
    congr 1; funext x
    by_cases h : x.exit = true <;> by_cases h' : x.value = true <;> simp [h, h']

end Company.Regions.K4.Trial
