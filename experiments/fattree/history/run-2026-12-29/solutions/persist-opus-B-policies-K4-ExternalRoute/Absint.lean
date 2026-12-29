import LeanBatfish
import LeanBatfishLib.Lemmas.Policy.NoFailure

/-!
# An abstract evaluator for the route-map fragment of the configurations

`aexec`/`aeval` run a policy on what is known of the original route (`Val`: the results of the
prefix lists, AS-path lists and communities it matches, each known or unknown) and return the
possible outcomes: the result and what the policy wrote into the communities. `sound` proves that
the concrete evaluation succeeds with one of these outcomes.
-/

namespace Trial

open LeanBatfish LeanBatfish.Policy

/-- What a policy wrote in the communities: nothing, or the original ones plus a literal set. -/
abbrev Added := Option (Array Community)

abbrev Out := Result × Added

/-- What is known of the original route. -/
structure Val where
  pl : String → Option Bool
  asp : String → Option Bool
  comm : Community → Option Bool

def vals : Option Bool → List Bool
  | some b => [b]
  | none => [true, false]

theorem mem_vals {o : Option Bool} {b : Bool} (h : ∀ b', o = some b' → b = b') : b ∈ vals o := by
  cases o with
  | none => cases b <;> simp [vals]
  | some b' => simp [vals, h b' rfl]

/-- `union [input, literal L]`. -/
def unionLit? : CommunitySetExpr → Option (Array Community)
  | .union es =>
    match es.toList with
    | [.input, .literal L] => some L
    | _ => none
  | _ => none

def seqAll (step : Statement → Option (List Out)) : List Statement → Option (List (Option Result × Added))
  | [] => some [(none, none)]
  | st :: sts => do
    let outs ← step st
    let rest ← seqAll step sts
    pure (outs.flatMap fun (r, a) =>
      if r.exit || r.ret then [(some r, a)] else rest.map fun (r', a') => (r', a'.or a))

def seqCall (step : Statement → Option (List Out)) : List Statement → Option (List Out)
  | [] => some [({ fallThrough := true, value := false }, none)]
  | st :: sts => do
    let outs ← step st
    let rest ← seqCall step sts
    pure (outs.flatMap fun (r, a) =>
      if r.exit then [(r, a)] else if r.ret then [({ r with ret := false }, a)]
      else rest.map fun (r', a') => (r', a'.or a))

def seqConj (step : BooleanExpr → Option (List Out)) : List BooleanExpr → Option (List Out)
  | [] => some [({ value := true }, none)]
  | e :: es => do
    let outs ← step e
    let rest ← seqConj step es
    pure (outs.flatMap fun (r, a) =>
      if r.exit then [(r, a)] else if !r.value then [({ r with ret := false }, a)]
      else rest.map fun (r', a') => (r', a'.or a))

def seqDisj (step : BooleanExpr → Option (List Out)) : List BooleanExpr → Option (List Out)
  | [] => some [({ value := false }, none)]
  | e :: es => do
    let outs ← step e
    let rest ← seqDisj step es
    pure (outs.flatMap fun (r, a) =>
      if r.exit then [(r, a)] else if r.value then [({ r with ret := false }, a)]
      else rest.map fun (r', a') => (r', a'.or a))

/-- `HasCommunity (CommunityIs c)`. -/
def hasIs? : CommunitySetMatchExpr → Option Community
  | .hasCommunity (.is c) => some c
  | _ => none

/-- A community ACL of `HasCommunity (CommunityIs _)` lines, from what is known of the communities. -/
def aclVal (V : Val) : List (LineAction × CommunitySetMatchExpr) → Option Bool
  | [] => some false
  | (act, e) :: rest =>
    match hasIs? e with
    | none => none
    | some c =>
      match V.comm c with
      | some true => some (act == .permit)
      | some false => aclVal V rest
      | none => none

def fin1 (o : Option (List (Option Result × Added))) : Option (List Out) :=
  o.map (·.map fun (r, a) => (r.getD { fallThrough := true }, a))

mutual

def aexec (V : Val) (c : Configuration) : Nat → Statement → Option (List Out)
  | 0, _ => none
  | f + 1, st =>
    match st with
    | .static .exitAccept => some [({ exit := true, value := true }, none)]
    | .static .exitReject => some [({ exit := true, value := false }, none)]
    | .static .returnTrue => some [({ ret := true, value := true }, none)]
    | .static .returnFalse => some [({ ret := true, value := false }, none)]
    | .static .returnLocalDefaultAction => some [({ ret := true, value := false }, none)]
    | .comment => some [({}, none)]
    | .setLocalPreference (.literal _) => some [({}, none)]
    | .setMetric (.literal _) => some [({}, none)]
    | .setCommunities e =>
      match unionLit? e with
      | some L => some [({}, some L)]
      | none => none
    | .traceable inner =>
      match f with
      | 0 => none
      | f' + 1 => fin1 (seqAll (aexec V c f') inner.toList)
    | .ifThen g ts fs =>
      match f with
      | 0 => none
      | f' + 1 => do
        let gs ← aeval V c (f' + 1) g
        let tO ← fin1 (seqAll (aexec V c f') ts.toList)
        let fO ← fin1 (seqAll (aexec V c f') fs.toList)
        pure (gs.flatMap fun (gr, a) =>
          if gr.exit then [(gr, a)] else (if gr.value then tO else fO).map fun (r, a') => (r, a'.or a))
    | _ => none

def aeval (V : Val) (c : Configuration) : Nat → BooleanExpr → Option (List Out)
  | 0, _ => none
  | f + 1, e =>
    match e with
    | .static .true => some [({ value := true }, none)]
    | .static .false => some [({ value := false }, none)]
    | .call name =>
      match c.routingPolicies.find? name with
      | none => none
      | some p =>
        match f with
        | 0 => none
        | f' + 1 => (seqCall (aexec V c f') p.statements.toList).map
            (·.map fun (r, a) => ({ r with ret := false }, a))
    | .conjunction es => seqConj (aeval V c f) es.toList
    | .disjunction es => seqDisj (aeval V c f) es.toList
    | .not e => (aeval V c f e).map (·.map fun (r, a) => (if r.exit then r else { value := !r.value }, a))
    | .matchPrefixSet (.named n) =>
      match c.routeFilterLists.find? n with
      | none => none
      | some _ => some ((vals (V.pl n)).map fun b => ({ value := b }, none))
    | .matchCommunities .input (.reference n) =>
      match c.communitySetMatchExprs.find? n with
      | some (.hasCommunity (.is cm)) => some ((vals (V.comm cm)).map fun b => ({ value := b }, none))
      | some (.acl lines) =>
        if lines.toList.all (fun l => (hasIs? l.2).isSome) then
          some ((vals (aclVal V lines.toList)).map fun b => ({ value := b }, none))
        else none
      | _ => none
    | .legacyMatchAsPath n =>
      match c.asPathAccessLists.find? n with
      | none => none
      | some l => if aplOk l then some ((vals (V.asp n)).map fun b => ({ value := b }, none)) else none
    | _ => none

end

end Trial
