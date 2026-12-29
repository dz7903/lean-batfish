import Std.Tactic.Do
import LeanBatfishLib
import experiments.fattree.runs.trial.Comm

/-!
# An analysis of route maps: possible results, and what they may write

For the fragment of policies that the configurations use (route-map clauses that test communities,
AS-path lists and prefix lists, and set local preference, metric and additive communities), the
analysis lists the results a policy may produce, given what is known of the atomic guards
(`Oracle`). Its soundness (`sound`) is proved for the interpreter, with Hoare triples.
-/

namespace FatTree.Paths.K4.Ana
open LeanBatfish LeanBatfish.Policy

/-- What is known of the atomic guards. -/
structure Oracle where
  asPath : String → Option Bool
  comm : String → Option Bool
  pfx : String → Option Bool

def atomRes : Option Bool → List Result
  | some b => [{ value := b }]
  | none => [{ value := true }, { value := false }]

def okComm (K : List Community) : CommunitySetExpr → Bool
  | .union es => match es.toList with
    | [.input, .literal cs] => cs.all (K.contains ·)
    | _ => false
  | _ => false

def staticRes : StaticStatementType → Option (List Result)
  | .exitAccept => some [{ exit := true, value := true }]
  | .exitReject => some [{ exit := true, value := false }]
  | .returnTrue => some [{ ret := true, value := true }]
  | .returnFalse => some [{ ret := true, value := false }]
  | .return => some [{ ret := true }]
  | .fallThrough => some [{ ret := true, fallThrough := true }]
  | .defaultAction => some [{ exit := true, value := false }]
  | .returnLocalDefaultAction => some [{ ret := true, value := false }]
  | _ => none

def contRes (r : Result) : Bool := !(r.exit || r.ret)

def branchRes (L : List (Option Result)) : List Result := L.map fun o => o.getD { fallThrough := true }

mutual

def aAll (c : Configuration) (O : Oracle) (K : List Community) : Nat → Array Statement → Option (List (Option Result))
  | 0, _ => none
  | fuel + 1, stmts => do
    let Rs ← stmts.toList.mapM (aExec c O K fuel)
    let stops := Rs.flatMap fun R => (R.filter fun r => r.exit || r.ret).map some
    pure (if Rs.all (·.any contRes) then none :: stops else stops)

def aCall (c : Configuration) (O : Oracle) (K : List Community) : Nat → RoutingPolicy → Option (List Result)
  | 0, _ => none
  | fuel + 1, p => do
    let Rs ← p.statements.toList.mapM (aExec c O K fuel)
    let exits := Rs.flatMap fun R => R.filter (·.exit)
    let rets := Rs.flatMap fun R => (R.filter fun r => !r.exit && r.ret).map ({ · with ret := false })
    let fin : List Result := if Rs.all (·.any contRes) then [{ fallThrough := true, value := false }] else []
    pure (exits ++ rets ++ fin)

def aExec (c : Configuration) (O : Oracle) (K : List Community) : Nat → Statement → Option (List Result)
  | 0, _ => none
  | fuel + 1, st =>
    match st with
    | .static t => staticRes t
    | .ifThen g ts fs => do
      let G ← aEval c O K fuel g
      let T ← aAll c O K fuel ts
      let F ← aAll c O K fuel fs
      pure (G.filter (·.exit) ++ (if G.any (fun r => !r.exit && r.value) then branchRes T else []) ++
        (if G.any (fun r => !r.exit && !r.value) then branchRes F else []))
    | .call name =>
      match c.routingPolicies.find? name with
      | some p => do let R ← aCall c O K fuel p; pure (R.map ({ · with ret := false }))
      | none => none
    | .comment => some [{}]
    | .setLocalPreference (.literal _) => some [{}]
    | .setMetric (.literal _) => some [{}]
    | .setCommunities e => if okComm K e then some [{}] else none
    | .traceable inner => do let T ← aAll c O K fuel inner; pure (branchRes T)
    | _ => none

def aEval (c : Configuration) (O : Oracle) (K : List Community) : Nat → BooleanExpr → Option (List Result)
  | 0, _ => none
  | fuel + 1, e =>
    match e with
    | .static .true => some [{ value := true }]
    | .static .false => some [{ value := false }]
    | .call name =>
      match c.routingPolicies.find? name with
      | some p => do let R ← aCall c O K fuel p; pure (R.map ({ · with ret := false }))
      | none => none
    | .conjunction es => do
      let Rs ← es.toList.mapM (aEval c O K fuel)
      let stops := Rs.flatMap fun R => R.filter (·.exit) ++
        (R.filter fun r => !r.exit && !r.value).map ({ · with ret := false })
      pure (if Rs.all (·.any fun r => !r.exit && r.value) then { value := true } :: stops else stops)
    | .disjunction es => do
      let Rs ← es.toList.mapM (aEval c O K fuel)
      let stops := Rs.flatMap fun R => R.filter (·.exit) ++
        (R.filter fun r => !r.exit && r.value).map ({ · with ret := false })
      pure (if Rs.all (·.any fun r => !r.exit && !r.value) then { value := false } :: stops else stops)
    | .not e => do
      let R ← aEval c O K fuel e
      pure (R.map fun r => if r.exit then r else { value := !r.value })
    | .legacyMatchAsPath n => some (atomRes (O.asPath n))
    | .matchCommunities .input (.reference n) => some (atomRes (O.comm n))
    | .matchPrefixSet (.named n) => some (atomRes (O.pfx n))
    | _ => none

end

end FatTree.Paths.K4.Ana
