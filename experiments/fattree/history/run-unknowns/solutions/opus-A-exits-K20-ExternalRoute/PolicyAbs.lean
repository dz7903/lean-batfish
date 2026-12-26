import LeanBatfish

/-!
# Abstract evaluation of routing policies

An abstract interpreter for the fragment of routing policies that Cisco route maps of the fat
trees use. The abstract interpreter mirrors `LeanBatfish.Policy` statement by statement, with
the same fuel. It knows, of the original route, only whether some communities are present
(`AEnv.comm`) and whether some route-filter lists permit its network (`AEnv.pfx`); where it does
not know, it follows both branches. It tracks of the output route only the last literal that
`setCommunities (input ∪ literal)` added (`W`). A result `none` means: outside the fragment.
-/

namespace FatTree.Proof

open LeanBatfish LeanBatfish.Policy

/-- What the abstract interpreter knows of the communities of the output route: `none` if no
statement set them, `some lit` if the last statement that set them set them to the input's
communities and `lit`. -/
abbrev W := Option (Array Community)

/-- What the abstract interpreter knows of the original route. -/
structure AEnv where
  comm : Community → Option Bool
  pfx : String → Option Bool

abbrev Outs := List (W × Result)

/-- First-match community lines. -/
def aclA : List (LineAction × Option (Option Bool)) → Option (Option Bool)
  | [] => some (some false)
  | (_, none) :: _ => none
  | (a, some (some true)) :: _ => some (some (a == .permit))
  | (_, some (some false)) :: rest => aclA rest
  | (_, some none) :: rest => (aclA rest).map fun _ => none

def aCSM (c : Configuration) (k : AEnv) : Nat → CommunitySetMatchExpr → Option (Option Bool)
  | fuel + 2, .hasCommunity (.is x) => some (k.comm x)
  | fuel + 1, .reference name =>
    match c.communitySetMatchExprs.find? name with
    | some e => aCSM c k fuel e
    | none => none
  | fuel + 1, .acl lines => aclA (lines.toList.map fun (a, e) => (a, aCSM c k fuel e))
  | _, _ => none

/-- A loop of the interpreter: run `step` on each element, stop at the first result that `stop`
maps to `some`. -/
def loopA {α : Type} (step : α → W → Option Outs) (stop : Result → Option Result) :
    List α → W → Option (List (W × Option Result))
  | [], w => some [(w, none)]
  | x :: xs, w => do
    let outs ← step x w
    let rs ← outs.mapM fun (w', r) => match stop r with
      | some r' => some [(w', some r')]
      | none => loopA step stop xs w'
    pure rs.flatten

def stopAll (r : Result) : Option Result := if (r.exit || r.ret) = true then some r else none

def stopCall (r : Result) : Option Result :=
  if r.exit = true then some r
  else if r.ret = true then some { value := r.value, exit := r.exit, fallThrough := r.fallThrough }
  else none

def stopConj (r : Result) : Option Result :=
  if r.exit = true then some r
  else if (!r.value) = true then some { value := r.value, exit := r.exit, fallThrough := r.fallThrough }
  else none

def staticA : StaticStatementType → Option Result
  | .exitAccept => some { exit := true, value := true }
  | .exitReject => some { exit := true, value := false }
  | .returnFalse => some { ret := true, value := false }
  | .returnTrue => some { ret := true, value := true }
  | .returnLocalDefaultAction => some { ret := true, value := false }
  | _ => none

/-- Both values when unknown. -/
def branch (w : W) : Option Bool → Outs
  | some b => [(w, { value := b })]
  | none => [(w, { value := true }), (w, { value := false })]

/-- The literal of `input ∪ literal`. -/
def unionLitOf : CommunitySetExpr → Option (Array Community)
  | .union es => match es.toList with
    | [.input, .literal lit] => some lit
    | _ => none
  | _ => none

theorem unionLitOf_eq {e : CommunitySetExpr} {lit : Array Community} (h : unionLitOf e = some lit) :
    e = .union #[.input, .literal lit] := by
  cases e with
  | union es =>
    simp only [unionLitOf] at h
    split at h
    · rename_i heq
      cases h
      have : es = #[.input, .literal lit] := by
        apply Array.toList_inj.1; rw [heq]
      rw [this]
    · cases h
  | _ => simp [unionLitOf] at h

mutual

def aExecAll (c : Configuration) (k : AEnv) : Nat → Array Statement → W →
    Option (List (W × Option Result))
  | 0, _, _ => none
  | fuel + 1, stmts, w => loopA (fun st w => aExec c k fuel st w) stopAll stmts.toList w

def aCallPolicy (c : Configuration) (k : AEnv) : Nat → RoutingPolicy → W → Option Outs
  | 0, _, _ => none
  | fuel + 1, p, w => do
    let outs ← loopA (fun st w => aExec c k fuel st w) stopCall p.statements.toList w
    pure (outs.map fun (w, o) => (w, o.getD { value := false, fallThrough := true }))

def aExec (c : Configuration) (k : AEnv) : Nat → Statement → W → Option Outs
  | 0, _, _ => none
  | fuel + 1, st, w =>
    match st with
    | .static t => (staticA t).map fun r => [(w, r)]
    | .ifThen guard ts fs => do
      let gs ← aEval c k fuel guard w
      let rs ← gs.mapM fun (w', g) =>
        if g.exit = true then some [(w', g)]
        else (aExecAll c k fuel (if g.value then ts else fs) w').map fun os =>
          os.map fun (w'', o) => (w'', o.getD { fallThrough := true })
      pure rs.flatten
    | .comment => some [(w, {})]
    | .setLocalPreference (.literal _) => some [(w, {})]
    | .setMetric (.literal _) => some [(w, {})]
    | .setWeight _ => some [(w, {})]
    | .setOrigin _ => some [(w, {})]
    | .setCommunities e => (unionLitOf e).map fun lit => [(some lit, {})]
    | .traceable inner =>
      (aExecAll c k fuel inner w).map fun os =>
        os.map fun (w', o) => (w', o.getD { fallThrough := true })
    | _ => none

def aEval (c : Configuration) (k : AEnv) : Nat → BooleanExpr → W → Option Outs
  | 0, _, _ => none
  | fuel + 1, e, w =>
    match e with
    | .static .true => some [(w, { value := true })]
    | .static .false => some [(w, { value := false })]
    | .call name =>
      match c.routingPolicies.find? name with
      | none => none
      | some p => (aCallPolicy c k fuel p w).map fun os =>
          os.map fun (w', r) => (w', { value := r.value, exit := r.exit, fallThrough := r.fallThrough })
    | .conjunction es => do
      let outs ← loopA (fun e w => aEval c k fuel e w) stopConj es.toList w
      pure (outs.map fun (w', o) => (w', o.getD { value := true }))
    | .matchCommunities .input me =>
      (aCSM c k policyFuel me).map (branch w)
    | .matchPrefixSet (.named name) =>
      match c.routeFilterLists.find? name with
      | none => none
      | some _ => some (branch w (k.pfx name))
    | _ => none

end

end FatTree.Proof
