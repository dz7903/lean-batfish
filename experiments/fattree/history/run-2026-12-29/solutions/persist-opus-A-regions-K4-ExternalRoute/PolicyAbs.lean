import LeanBatfishLib

/-!
# An abstract interpreter of routing policies

The routes a policy runs on are only partly known: some guards have a known value (`Facts`),
others may go either way. `aExec` and friends follow the interpreter and say, for each way a
statement can end (exit or return with true or false, or go on), whether it can happen and,
if so, whether the output route then surely carries the community `extTag`. Every statement
they accept keeps the AS path of the output route and the communities of the original route.
-/

namespace Company.Trial

open LeanBatfish LeanBatfish.Policy Std.Do

/-- `65003:1`. -/
def extTag : Community := .standard (UInt32.ofNat (65003 * 65536 + 1))

/-- Join of guarantees: `none` is impossible, `some g` is possible with guarantee `g`. -/
def oj : Option Bool → Option Bool → Option Bool
  | none, b => b
  | a, none => a
  | some a, some b => some (a && b)

structure SOut where
  exT : Option Bool := none
  exF : Option Bool := none
  rtT : Option Bool := none
  rtF : Option Bool := none
  ct : Option Bool := none

structure EOut where
  exT : Option Bool := none
  exF : Option Bool := none
  vT : Option Bool := none
  vF : Option Bool := none

/-- Known values of atomic guards: AS-path access lists, community-set match expressions,
route-filter lists, by name. -/
structure Facts where
  asl : String → Option Bool
  csm : String → Option Bool
  pfx : String → Option Bool

def aStatic (e : Bool) : StaticStatementType → Option SOut
  | .exitAccept => some { exT := some e }
  | .exitReject => some { exF := some e }
  | .returnTrue => some { rtT := some e }
  | .returnFalse => some { rtF := some e }
  | .returnLocalDefaultAction => some { rtF := some e }
  | _ => none

def litUnion : CommunitySetExpr → Option (Array Community)
  | .union es => match es.toList with
    | [.input, .literal cs] => some cs
    | _ => none
  | _ => none

def seqStep (acc o : SOut) : SOut :=
  { exT := oj acc.exT o.exT, exF := oj acc.exF o.exF, rtT := oj acc.rtT o.rtT,
    rtF := oj acc.rtF o.rtF, ct := o.ct }

def seqOut (f : Statement → Bool → Option SOut) : List Statement → SOut → Option SOut
  | [], acc => some acc
  | st :: rest, acc => match acc.ct with
    | none => some acc
    | some g => match f st g with
      | some o => seqOut f rest (seqStep acc o)
      | none => none

def conjStep (acc o : EOut) : EOut :=
  { exT := oj acc.exT o.exT, exF := oj acc.exF o.exF, vF := oj acc.vF o.vF, vT := o.vT }

def conjOut (f : BooleanExpr → Bool → Option EOut) : List BooleanExpr → EOut → Option EOut
  | [], acc => some acc
  | x :: rest, acc => match acc.vT with
    | none => some acc
    | some g => match f x g with
      | some o => conjOut f rest (conjStep acc o)
      | none => none

def atomOut : Option Bool → Bool → EOut
  | some true, x => { vT := some x }
  | some false, x => { vF := some x }
  | none, x => { vT := some x, vF := some x }

def callOut (o : SOut) : EOut := { exT := o.exT, exF := o.exF, vT := o.rtT, vF := oj o.rtF o.ct }

def ifOut (ge : EOut) (ot of : SOut) : SOut :=
  { exT := oj ge.exT (oj ot.exT of.exT), exF := oj ge.exF (oj ot.exF of.exF),
    rtT := oj ot.rtT of.rtT, rtF := oj ot.rtF of.rtF, ct := oj ot.ct of.ct }

mutual

def aAll (c : Configuration) (F : Facts) (eo : Bool) (L : List Community) : Nat → Array Statement → Bool → Option SOut
  | 0, _, _ => some {}
  | fuel + 1, stmts, e => seqOut (aExec c F eo L fuel) stmts.toList { ct := some e }

def aCall (c : Configuration) (F : Facts) (eo : Bool) (L : List Community) : Nat → RoutingPolicy → Bool → Option EOut
  | 0, _, _ => some {}
  | fuel + 1, p, e => (seqOut (aExec c F eo L fuel) p.statements.toList { ct := some e }).map callOut

def aExec (c : Configuration) (F : Facts) (eo : Bool) (L : List Community) : Nat → Statement → Bool → Option SOut
  | 0, _, _ => some {}
  | fuel + 1, st, e =>
    match st with
    | .static t => aStatic e t
    | .ifThen g ts fs =>
      match aEval c F eo L fuel g e with
      | none => none
      | some ge =>
        let ot := match ge.vT with
          | some x => aAll c F eo L fuel ts x
          | none => some {}
        let of := match ge.vF with
          | some x => aAll c F eo L fuel fs x
          | none => some {}
        match ot, of with
        | some ot, some of => some (ifOut ge ot of)
        | _, _ => none
    | .call name =>
      match c.routingPolicies.find? name with
      | some p => (aCall c F eo L fuel p e).map fun o => { exT := o.exT, exF := o.exF, ct := oj o.vT o.vF }
      | none => some { ct := some e }
    | .traceable inner => aAll c F eo L fuel inner e
    | .comment => some { ct := some e }
    | .setLocalPreference _ => some { ct := some e }
    | .setMetric _ => some { ct := some e }
    | .setCommunities x =>
      match litUnion x with
      | some cs => if cs.all (fun x => L.contains x) then some { ct := some (eo || cs.contains extTag) } else none
      | none => none
    | _ => none

def aEval (c : Configuration) (F : Facts) (eo : Bool) (L : List Community) : Nat → BooleanExpr → Bool → Option EOut
  | 0, _, _ => some {}
  | fuel + 1, ex, x =>
    match ex with
    | .static .true => some { vT := some x }
    | .static .false => some { vF := some x }
    | .call name =>
      match c.routingPolicies.find? name with
      | some p => aCall c F eo L fuel p x
      | none => some { vF := some x }
    | .conjunction es => conjOut (aEval c F eo L fuel) es.toList { vT := some x }
    | .not e' => (aEval c F eo L fuel e' x).map fun o => { exT := o.exT, exF := o.exF, vT := o.vF, vF := o.vT }
    | .legacyMatchAsPath name => some (atomOut (F.asl name) x)
    | .matchCommunities .input (.reference name) => some (atomOut (F.csm name) x)
    | .matchPrefixSet (.named name) => some (atomOut (F.pfx name) x)
    | _ => none

end

/-! ## Soundness -/

def G (x : Option Bool) (s : State) : Prop :=
  ∃ g, x = some g ∧ (g = true → s.output.communities.contains extTag = true)

def SatS (o : SOut) (r : Result) (s : State) : Prop :=
  if r.exit then (if r.value then G o.exT s else G o.exF s)
  else if r.ret then (if r.value then G o.rtT s else G o.rtF s)
  else G o.ct s

def SatE (o : EOut) (r : Result) (s : State) : Prop :=
  if r.exit then (if r.value then G o.exT s else G o.exF s)
  else (if r.value then G o.vT s else G o.vF s)

def SatA (o : SOut) : Option Result → State → Prop
  | some r, s => SatS o r s ∧ (r.exit = true ∨ r.ret = true)
  | none, s => G o.ct s

/-- What the facts say of the original route. -/
def FactsOk (c : Configuration) (F : Facts) (ctx : Context) : Prop :=
  (∀ name b, F.asl name = some b →
    ∃ l, c.asPathAccessLists.find? name = some l ∧ l.permits ctx.original.asPath = .ok b) ∧
  (∀ name b, F.csm name = some b →
    (CommunitySetMatchExpr.reference name).eval { config := c, input := ctx.original.communities }
      policyFuel ctx.original.communities = .ok b) ∧
  (∀ name b, F.pfx name = some b →
    ∃ l, c.routeFilterLists.find? name = some l ∧ l.permits ctx.original.network = b)

/-- What every accepted statement keeps. -/
def Base (c : Configuration) (F : Facts) (eo : Bool) (L : List Community) (A : AsPath × NextHop × Bool) (ctx : Context) (s : State) :
    Prop :=
  ctx.config = c ∧ ctx.useOutputAttributes = false ∧ ctx.outputKind = .bgp ∧
  s.readFromIntermediate = false ∧ s.writeToIntermediate = false ∧
  s.defaultAction = false ∧ s.localDefaultAction = false ∧ s.suppressed = none ∧
  (eo = true → ctx.original.communities.contains extTag = true) ∧
  ((∀ x, ctx.original.communities.contains x = true → s.output.communities.contains x = true) ∧
    (∀ x, s.output.communities.contains x = true → ctx.original.communities.contains x = true ∨ x ∈ L)) ∧
  (s.output.asPath, s.output.nextHop, s.output.generated) = A ∧ s.output.bgp.isSome = true ∧ FactsOk c F ctx

end Company.Trial
