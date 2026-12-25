import LeanBatfishLib.Smt.Staged.Residual

/-!
# Computing residual programs

The resolver runs the policy interpreter (`LeanBatfish.Semantics.Policy.Eval`) on a policy
without the route: it follows the interpreter statement by statement, with the same fuel,
computes what depends only on the configuration, the session and the policy (calls, default
actions, flags, static values), and leaves a test (`Cond`) or a write (`Act`) of the residual
program where the interpreter reads or writes the route. Constructs it does not handle (the
intermediate BGP attributes of Juniper policy chains, values computed from the route) give
`Tree.unsupported`.

The functions mirror the interpreter's, in the monad `RM`: a state of flags over decision
trees. `Sound` proves that the residual program runs as the interpreter does.
-/

namespace LeanBatfish.Staged

open LeanBatfish LeanBatfish.Policy

/-- What a policy's context fixes besides the route. -/
structure CtxInfo where
  config : Configuration
  direction : Direction := .out
  useOutputAttributes : Bool
  session : Option Session := none
  outputKind : OutputKind
  /-- The network of the route the policy runs on, when it is known: tests of the network are
  then computed. -/
  net : Option Prefix := none

/-- The context of a run on `orig`. -/
def CtxInfo.ctx (ci : CtxInfo) (orig : Route) : Context :=
  { config := ci.config, original := orig, direction := ci.direction
    useOutputAttributes := ci.useOutputAttributes, session := ci.session
    outputKind := ci.outputKind }

/-- The route has the network the resolver was told. -/
def CtxInfo.netOk (ci : CtxInfo) (orig : Route) : Prop := ∀ p, ci.net = some p → orig.network = p

/-- The flags of a policy's state: everything but the routes and the two flags of the
intermediate attributes, which stay off in what the resolver handles. -/
structure Flags where
  defaultAction : Bool := false
  localDefaultAction : Bool := false
  defaultPolicy : Option String := none
  callExprContext : Bool := false
  callStatementContext : Bool := false
  tagExplicitlySet : Bool := false
  suppressed : Option Bool := none
  error : Bool := false
  deriving DecidableEq, Inhabited, Repr

/-- The state with these flags, output route `out` and intermediate attributes `inter`. -/
def Flags.state (φ : Flags) (out : Route) (inter : Option Route) : State :=
  { output := out, intermediate := inter, defaultAction := φ.defaultAction
    localDefaultAction := φ.localDefaultAction, defaultPolicy := φ.defaultPolicy
    callExprContext := φ.callExprContext, callStatementContext := φ.callStatementContext
    readFromIntermediate := false, writeToIntermediate := false
    tagExplicitlySet := φ.tagExplicitlySet, suppressed := φ.suppressed, error := φ.error }

/-- The resolver's monad. -/
abbrev RM := StateT Flags Tree

def failR {α : Type} (msg : String) : RM α := fun _ => .fail msg
def unsup {α : Type} (why : String) : RM α := fun _ => .unsupported why
/-- Test the route. -/
def branch (c : Cond) : RM Bool := fun φ => .ite c (.ret (true, φ)) (.ret (false, φ))
/-- Write the route. -/
def emit (a : Act) : RM Unit := fun φ => .act a (.ret ((), φ))
/-- Write the route if `c`. -/
def emitIf (c : Bool) (a : Act) : RM Unit := if c then emit a else pure ()

/-! ## Static values -/

def rSession (ci : CtxInfo) : RM Session :=
  match ci.session with
  | some s => pure s
  | none => failR "expected BGP session properties"

def rAs (ci : CtxInfo) : AsExpr → RM Nat
  | .explicit asn => pure asn
  | .localAs => do return (← rSession ci).localAs
  | .remoteAs => do return (← rSession ci).remoteAs
  | .autoAs =>
    if ci.direction == .out then do return (← rSession ci).localAs
    else unsup "AutoAs on import reads the AS path"
  | .lastAs => unsup "LastAs reads the AS path"

def rLong (ci : CtxInfo) : LongExpr → RM Int
  | .literal v => pure v
  | .asnValue e => do return (← rAs ci e)
  | .uint32HighLow .. => failR "Uint32HighLowExpr cannot be evaluated"
  | _ => unsup "a value computed from the route's metric or local preference"

/-- `rLong` where it succeeds without the route. -/
def rLongPure (ci : CtxInfo) : LongExpr → Option Int
  | .literal v => some v
  | .asnValue (.explicit asn) => some asn
  | .asnValue .localAs => ci.session.map (·.localAs)
  | .asnValue .remoteAs => ci.session.map (·.remoteAs)
  | _ => none

/-- `List.mapM` in the resolver's monad, by plain recursion. -/
def mapL {α β : Type} (f : α → RM β) : List α → RM (List β)
  | [] => pure []
  | a :: l => do
    let b ← f a
    let bs ← mapL f l
    pure (b :: bs)

def rAsList (ci : CtxInfo) : AsPathListExpr → RM (Array Nat)
  | .literal es => do return (← mapL (rAs ci) es.toList).toArray
  | .multiplied e n => do
    let asn ← rAs ci e
    return Array.replicate n.toNat asn

def rNextHop (ci : CtxInfo) : NextHopExpr → RM (Option NextHop)
  | .discard => pure (some .discard)
  | .ip ips =>
    if h : ips.size = 1 then pure (some (.ip ips[0]))
    else failR "setting more than one next-hop IP is not supported"
  | .self => pure (ci.session.map (.ip ·.localIp))
  | .unchanged => unsup "an unchanged next hop reads the route"
  | .bgpPeerAddress => do return some (.ip (← rSession ci).remoteIp)

def rAdmin : AdminCostExpr → RM Nat
  | .literal v => pure v
  | _ => unsup "an administrative cost computed from the route's"

/-! ## Communities and AS paths -/

/-- The community a `CommunityMatchExpr` compares with, if that is all it does. -/
def rCommMatch (c : Configuration) : Nat → CommunityMatchExpr → Option Community
  | 0, _ => none
  | fuel + 1, e =>
    match e with
    | .is c' => some c'
    | .reference name =>
      match c.communityMatchExprs.find? name with
      | some e => rCommMatch c fuel e
      | none => none
    | _ => none

/-- The first-match lines of a community-set access list (a community list with several
entries), with `f` resolving a line's expression: a line that matches decides by its action,
otherwise the rest does, and a set that no line matches is refused. -/
def rSetLines (f : CommunitySetMatchExpr → Option CTest) :
    List (LineAction × CommunitySetMatchExpr) → Option CTest
  | [] => some .ff
  | (action, e) :: rest =>
    match f e, rSetLines f rest with
    | some t, some r => some (if action == .permit then .or t r else .and (.not t) r)
    | _, _ => none

def rSetMatch (c : Configuration) : Nat → CommunitySetMatchExpr → Option CTest
  | 0, _ => none
  | fuel + 1, e =>
    match e with
    | .hasCommunity m => (rCommMatch c fuel m).map .has
    | .not e => (rSetMatch c fuel e).map .not
    | .reference name =>
      match c.communitySetMatchExprs.find? name with
      | some e => rSetMatch c fuel e
      | none => none
    | .acl lines => rSetLines (rSetMatch c fuel) lines.toList
    | _ => none

def rSetExpr (c : Configuration) : Nat → CommunitySetExpr → Option CSet
  | 0, _ => none
  | fuel + 1, e =>
    match e with
    | .input => some .input
    | .literal cs => some (.lit cs)
    | .union es => do
      let parts ← es.toList.mapM (rSetExpr c fuel)
      pure (.union (parts.foldr .cons .nil))
    | .exprReference name =>
      match c.communitySetExprs.find? name with
      | some e => rSetExpr c fuel e
      | none => none
    | .setReference name => (c.communitySets.find? name).map .lit
    | _ => none

/-- The lines of an AS-path access list, when their regexes parse. -/
def rAcl : List AsPathAccessListLine → Option PTest
  | [] => some .ff
  | line :: rest =>
    match Regex.parse line.regex with
    | .ok r => (rAcl rest).map (.acl r (line.action == .permit))
    | .error _ => none

/-! ## Statements and boolean expressions -/

def rLookup (ci : CtxInfo) (name : String) : RM (Option RoutingPolicy) :=
  pure (ci.config.routingPolicies.find? name)

mutual

def rExecAll (ci : CtxInfo) (fuel : Nat) (stmts : Array Statement) : RM (Option Result) :=
  match fuel with
  | 0 => failR "routing policy evaluation nests too deeply"
  | fuel + 1 => do
    for st in stmts do
      let r ← rExec ci fuel st
      if r.exit || r.ret then return some r
    return none

def rCall (ci : CtxInfo) (fuel : Nat) (p : RoutingPolicy) : RM Result :=
  match fuel with
  | 0 => failR "routing policy evaluation nests too deeply"
  | fuel + 1 => do
    for st in p.statements do
      let r ← rExec ci fuel st
      if r.exit then return r
      if r.ret then return { r with ret := false }
    return { fallThrough := true, value := (← get).defaultAction }

def rExec (ci : CtxInfo) (fuel : Nat) (st : Statement) : RM Result :=
  match fuel with
  | 0 => failR "routing policy evaluation nests too deeply"
  | fuel + 1 =>
    match st with
    | .static t =>
      match t with
      | .defaultAction => do return { exit := true, value := (← get).defaultAction }
      | .exitAccept => pure { exit := true, value := true }
      | .exitReject => pure { exit := true, value := false }
      | .fallThrough => pure { ret := true, fallThrough := true }
      | .return => pure { ret := true }
      | .returnFalse => pure { ret := true, value := false }
      | .returnTrue => pure { ret := true, value := true }
      | .returnLocalDefaultAction => do
        return { ret := true, value := (← get).localDefaultAction }
      | .setDefaultActionAccept => do modify ({ · with defaultAction := true }); return {}
      | .setDefaultActionReject => do modify ({ · with defaultAction := false }); return {}
      | .setLocalDefaultActionAccept => do
        modify ({ · with localDefaultAction := true }); return {}
      | .setLocalDefaultActionReject => do
        modify ({ · with localDefaultAction := false }); return {}
      | .suppress => do modify ({ · with suppressed := some true }); return {}
      | .unsuppress => do modify ({ · with suppressed := some false }); return {}
      | _ => unsup "intermediate BGP attributes, or removing private ASes"
    | .ifThen guard ts fs => do
      let g ← rEval ci fuel guard
      if g.exit then return g
      match ← rExecAll ci fuel (if g.value then ts else fs) with
      | some r => pure r
      | none => pure { fallThrough := true }
    | .call name => do
      match ← rLookup ci name with
      | none => modify ({ · with error := true }); return { value := false }
      | some p =>
        let old := (← get).callStatementContext
        modify ({ · with callStatementContext := true })
        let r ← rCall ci fuel p
        modify ({ · with callStatementContext := old })
        return { r with ret := false }
    | .comment => pure {}
    | .setDefaultPolicy name => do modify ({ · with defaultPolicy := some name }); return {}
    | .setLocalPreference e => do
      let v ← rLong ci e
      emitIf ci.outputKind.hasBgpAttributes (.setLocalPref (toU32 v))
      return {}
    | .setMetric e => do
      let v ← rLong ci e
      emit (.setMetric v.toNat)
      return {}
    | .setTag e => do
      let v ← rLong ci e
      emit (.setTag v)
      modify ({ · with tagExplicitlySet := true })
      return {}
    | .setDefaultTag e => do
      if !(← get).tagExplicitlySet then
        let v ← rLong ci e
        emit (.setTag v)
      return {}
    | .setWeight w => do
      emitIf ci.outputKind.hasBgpAttributes (.setWeight (toU32 w))
      return {}
    | .setOrigin o => do
      emitIf ci.outputKind.hasBgpAttributes (.setOrigin o)
      return {}
    | .setNextHop e => do
      if ci.outputKind == .bgp then
        if let some nh ← rNextHop ci e then emit (.setNextHop nh)
      return {}
    | .setAdministrativeCost e => do
      let v ← rAdmin e
      emit (.setAdmin v)
      return {}
    | .setOspfMetricType t => do
      emitIf (ci.outputKind == .ospfExternal) (.setOspfType t)
      return {}
    | .setCommunities e => do
      if ci.outputKind.hasBgpAttributes then
        match rSetExpr ci.config policyFuel e with
        | some cs => emit (.setComm ci.useOutputAttributes cs)
        | none => unsup "a community set expression"
      return {}
    | .prependAsPath e => do
      if ci.outputKind.hasBgpAttributes then
        let asns ← rAsList ci e
        emit (.prepend asns)
      return {}
    | .excludeAsPath _ => unsup "excluding ASes from the path"
    | .traceable inner => do
      match ← rExecAll ci fuel inner with
      | some r => pure r
      | none => pure { fallThrough := true }

def rEval (ci : CtxInfo) (fuel : Nat) (e : BooleanExpr) : RM Result :=
  match fuel with
  | 0 => failR "routing policy evaluation nests too deeply"
  | fuel + 1 =>
    match e with
    | .static t => do
      let s ← get
      return { value := match t with
        | .callExprContext => s.callExprContext
        | .callStatementContext => s.callStatementContext
        | .false => false
        | .true => true }
    | .call name => do
      match ← rLookup ci name with
      | none => modify ({ · with error := true }); return { value := false }
      | some p =>
        let s ← get
        modify ({ · with callExprContext := true })
        let r ← rCall ci fuel p
        modify ({ · with callExprContext := s.callExprContext,
                         localDefaultAction := s.localDefaultAction })
        return { r with ret := false }
    | .conjunction es => do
      for c in es do
        let r ← rEval ci fuel c
        if r.exit then return r
        if !r.value then return { r with ret := false }
      return { value := true }
    | .disjunction es => do
      for d in es do
        let r ← rEval ci fuel d
        if r.exit then return r
        if r.value then return { r with ret := false }
      return { value := false }
    | .not e => do
      let r ← rEval ci fuel e
      return if r.exit then r else { value := !r.value }
    | .conjunctionChain subs => do
      let mut last : Result := { fallThrough := true }
      for sub in subs do
        last ← rEval ci fuel sub
        if last.exit then return last
        if !last.fallThrough && !last.value then return { last with ret := false }
      if !last.fallThrough then return { last with ret := false }
      rDefault ci fuel
    | .firstMatchChain subs => do
      for sub in subs do
        let r ← rEval ci fuel sub
        if r.exit then return r
        if !r.fallThrough then return { r with ret := false }
      rDefault ci fuel
    | .withEnvironment .. => unsup "intermediate BGP attributes"
    | .matchPrefixSet ps =>
      match ps with
      | .explicit space =>
        match ci.net with
        | some p => pure { value := space.containsPrefix p }
        | none => do return { value := ← branch (.prefixIn space) }
      | .named name =>
        match ci.config.routeFilterLists.find? name with
        | some l =>
          match ci.net with
          | some p => pure { value := l.permits p }
          | none => do return { value := ← branch (.filterPermits l) }
        | none => do modify ({ · with error := true }); return { value := false }
    | .matchProtocol ps => do return { value := ← branch (.protocolIn ps) }
    | .matchSourceProtocol ps => do return { value := ← branch (.srcProtocolIn ps) }
    | .matchTag c e =>
      match rLongPure ci e with
      | some v => do return { value := ← branch (.tagCmp ci.useOutputAttributes c v) }
      | none => unsup "a tag compared with a value computed from the route"
    | .matchMetric .. => unsup "matching the metric"
    | .matchLocalPreference .. => unsup "matching the local preference"
    | .matchBgpSessionType types =>
      match ci.session with
      | none => pure { value := false }
      | some s => pure { value := types.any fun t =>
          if s.isEbgp then t != .ibgp && t != .ibgpUnnumbered
          else t == .ibgp || t == .ibgpUnnumbered }
    | .matchCommunities se me =>
      match rSetExpr ci.config policyFuel se, rSetMatch ci.config policyFuel me with
      | some cs, some t => do
        let b ← branch
          (.comm (ci.useOutputAttributes && ci.outputKind.hasBgpAttributes) cs t)
        return { value := b }
      | _, _ => unsup "a community match expression"
    | .matchAsPath .. => unsup "an AS-path match expression"
    | .legacyMatchAsPath name =>
      match ci.config.asPathAccessLists.find? name with
      | none => do modify ({ · with error := true }); return { value := false }
      | some l =>
        match rAcl l.lines.toList with
        | some t => do
          let b ← branch (.legacyPath
            (if ci.useOutputAttributes then some ci.outputKind.hasBgpAttributes else none) t)
          return { value := b }
        | none => unsup "a regex that does not parse"
    | .matchInterface names => do
      return { value := ← branch (.ifaceIn ci.useOutputAttributes names) }
    | .matchPeerAddress peers =>
      match ci.session with
      | none => pure { value := false }
      | some s => pure { value := peers.contains s.remoteIp }
    | .matchProcessAsn _ => pure { value := false }
    | .matchClusterListLength c n => do
      let b ← branch
        (.clusterLen (ci.useOutputAttributes && ci.outputKind == .bgp) c n)
      return { value := b }
    | .matchIpv4 => pure { value := true }
    | .routeIsClassful => do return { value := ← branch .classful }

def rDefault (ci : CtxInfo) (fuel : Nat) : RM Result :=
  match fuel with
  | 0 => failR "routing policy evaluation nests too deeply"
  | fuel + 1 => do
    match (← get).defaultPolicy with
    | none => failR "default policy is not set"
    | some name => do
      let r ← rEval ci fuel (.call name)
      return { r with ret := false }

end

/-- The residual program of `Policy.process` with `policy`: whether the route is accepted. -/
def resolvePolicy (ci : CtxInfo) (policy : RoutingPolicy) : Tree Bool :=
  ((rCall ci policyFuel policy).run {}).map fun p =>
    p.1.value && p.2.suppressed != some true

end LeanBatfish.Staged
