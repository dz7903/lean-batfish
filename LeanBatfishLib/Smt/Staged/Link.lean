import LeanBatfishLib.Smt.Staged.Sound
import LeanBatfishLib.Smt.Vc
import LeanBatfishLib.Lemmas.Routing.Transfer

/-!
# Residual programs of a BGP link

What a route becomes over a BGP session (`LeanBatfish.Smt.transfer`: the sender's export, then
the receiver's import) once the two configurations and the session are known: the few values
of the session that pre-export, post-export and import use (`PreInfo`, `PostInfo`,
`ImportInfo`), and the residual programs of the export and import policies. A `LinkRes` is
first-order data; `resolveLink` computes it with compiled code, `LinkRes.vc` states a
verification condition of the link as a proposition about the route that unfolds by
definition, and `link_triple` proves the triple about `transfer` from it.
-/

namespace LeanBatfish.Staged

open LeanBatfish LeanBatfish.Bgp LeanBatfish.Policy Lean Std.WP

/-! ## Agreement with a run that may be unsupported -/

/-- `x` is what `y` says, where `y` says something. -/
def Agree {α : Type} (x : EvalM α) (y : Except (Option String) α) : Prop :=
  match y with
  | .ok a => x = .ok a
  | .error (some e) => x = .error e
  | .error none => True

/-- `Q` holds of what `x` computes, `E` of its failure. -/
def Holds {α : Type} (x : EvalM α) (Q : α → Prop) (E : String → Prop) : Prop :=
  match x with
  | .ok a => Q a
  | .error m => E m

/-- `Policy.process` runs as the policy's residual program. -/
theorem process_sound (ci : CtxInfo) (policy : RoutingPolicy) (orig out : Route)
    (hn : ci.netOk orig) :
    match (resolvePolicy ci policy).den orig out with
    | .ok p => process (ci.ctx orig) policy out = .ok ⟨p.1, p.2⟩
    | .error (some e) => process (ci.ctx orig) policy out = .error e
    | .error none => True := by
  have h := (sim ci policyFuel).2.1 policy {} orig out none hn
  have e1 : (resolvePolicy ci policy).den orig out =
      (((rCall ci policyFuel policy).run {}).den orig out >>= fun q =>
        .ok (q.1.1.value && q.1.2.suppressed != some true, q.2)) := Tree.den_bind _ _ _ _
  have e2 : process (ci.ctx orig) policy out =
      (((callPolicy policyFuel policy).run (ci.ctx orig)).run (({} : Flags).state out none) >>=
        fun p => pure { accepted := p.1.value && p.2.suppressed != some true, output := p.2.output }) :=
    rfl
  rw [e1, e2]
  generalize ((callPolicy policyFuel policy).run (ci.ctx orig)).run (({} : Flags).state out none) = cx at h
  generalize ((rCall ci policyFuel policy).run {}).den orig out = cy at h
  cases cy with
  | error e' =>
    cases e' with
    | none => trivial
    | some e' =>
      cases cx with
      | error e => cases h; rfl
      | ok p => exact h.elim
  | ok q =>
    cases cx with
    | error e => exact h.elim
    | ok p =>
      obtain ⟨hR, hs⟩ := h
      show Except.ok _ = Except.ok _
      rw [hs, hR]
      rfl

/-! ## Pre-export, post-export and import, on the values of the session they use -/

structure PreInfo where
  isEbgp : Bool
  mode : AllowRemoteAsOut
  remoteAs : Nat
  remoteIp : Ip
  remoteRouterId : Ip
  localRouterId : Ip
  clientToClient : Bool
  rrClient : Bool
  receiverIds : Array Nat
  clusterId : Option Nat
  admin : Nat
  deriving DecidableEq, Inhabited, Repr, ToExpr

def PreInfo.of (s : Bgp.Session) : PreInfo :=
  { isEbgp := s.isEbgp, mode := s.localEnd.af.capabilities.allowRemoteAsOut
    remoteAs := s.remoteAs, remoteIp := s.remoteIp
    remoteRouterId := s.remoteEnd.process.routerId, localRouterId := s.localEnd.process.routerId
    clientToClient := s.localEnd.process.clientToClientReflection
    rrClient := s.localEnd.af.routeReflectorClient
    receiverIds := clusterIds s.remoteEnd.process, clusterId := s.localEnd.peer.clusterId
    admin := adminCost s.remoteEnd.process (if s.isEbgp then .bgp else .ibgp) }

private def sortedNats (xs : Array Nat) : Array Nat :=
  ((xs.qsort (· < ·)).toList.eraseDups).toArray

/-- `Bgp.preExport.reflectedClusterList`. -/
def reflectedI (i : PreInfo) (r : Route) (attrs : BgpAttrs) (originatedLocally : Bool) :
    Option (Array Nat) := do
  if !(r.protocol == .ibgp && !i.isEbgp) then return #[]
  guard ((!i.isEbgp && r.protocol == .ibgp &&
      if (r.bgp.map (·.receivedFromRouteReflectorClient)).getD false then
        i.clientToClient || !i.rrClient
      else i.rrClient) || originatedLocally)
  guard (!attrs.clusterList.any i.receiverIds.contains)
  if originatedLocally then return attrs.clusterList
  match i.clusterId with
  | none => return attrs.clusterList
  | some cid =>
    guard (!i.receiverIds.contains cid)
    return sortedNats (attrs.clusterList.push cid)

/-- `Bgp.preExport`. -/
def preExportI (i : PreInfo) (r : Route) : Option Route := do
  let attrs ← r.bgp
  let outProto : RoutingProtocol := if i.isEbgp then .bgp else .ibgp
  let originatedLocally := attrs.receivedFrom == .self
  let comms := attrs.communities
  guard (!comms.contains noAdvertise)
  guard (!i.isEbgp || allowAsPathOut attrs.asPath i.remoteAs i.mode)
  guard (!(i.isEbgp && i.mode == .exceptReceivedFrom && attrs.receivedFrom == .ip i.remoteIp))
  guard (!(comms.contains noExport && i.isEbgp))
  guard (i.isEbgp || i.remoteRouterId != attrs.originatorIp)
  let originatorIp :=
    if i.isEbgp || r.protocol != .ibgp then i.localRouterId else attrs.originatorIp
  let clusterList ← reflectedI i r attrs originatedLocally
  let metric := if i.isEbgp && !originatedLocally then 0 else r.metric
  pure { r with
    nextHop := .discard, protocol := outProto, nonRouting := false, nonForwarding := false
    admin := i.admin, tag := unsetRouteTag, metric
    bgp := some { attrs with srcProtocol := some r.protocol, originatorIp, clusterList } }

theorem preExport_eq (s : Bgp.Session) (r : Route) : preExport s r = preExportI (.of s) r := by
  unfold preExport preExportI preExport.reflectedClusterList reflectedI isReflectable
  rfl

/-- The guards of pre-export on a route with BGP attributes `attrs`. -/
def preOk (i : PreInfo) (attrs : BgpAttrs) : Bool :=
  !attrs.communities.contains noAdvertise &&
  (!i.isEbgp || allowAsPathOut attrs.asPath i.remoteAs i.mode) &&
  !(i.isEbgp && i.mode == .exceptReceivedFrom && attrs.receivedFrom == .ip i.remoteIp) &&
  !(attrs.communities.contains noExport && i.isEbgp) &&
  (i.isEbgp || i.remoteRouterId != attrs.originatorIp)

/-- The route pre-export gives, with cluster list `clusterList`. -/
def preRoute (i : PreInfo) (r : Route) (attrs : BgpAttrs) (clusterList : Array Nat) : Route :=
  { r with
    nextHop := .discard, protocol := if i.isEbgp then .bgp else .ibgp, nonRouting := false
    nonForwarding := false, admin := i.admin, tag := unsetRouteTag
    metric := if i.isEbgp && !(attrs.receivedFrom == .self) then 0 else r.metric
    bgp := some { attrs with
      srcProtocol := some r.protocol
      originatorIp := if i.isEbgp || r.protocol != .ibgp then i.localRouterId else attrs.originatorIp
      clusterList } }

theorem preExportI_eq (i : PreInfo) (r : Route) :
    preExportI i r =
      match r.bgp with
      | none => none
      | some attrs =>
        if preOk i attrs then
          (reflectedI i r attrs (attrs.receivedFrom == .self)).map (preRoute i r attrs)
        else none := by
  unfold preExportI
  cases hb : r.bgp with
  | none => rfl
  | some attrs =>
    simp only [preOk, Option.bind_eq_bind, Option.bind_some, guard, Bool.and_eq_true,
      Bool.not_eq_true', Option.pure_def]
    by_cases h1 : attrs.communities.contains noAdvertise = false <;>
      by_cases h2 : (!i.isEbgp || allowAsPathOut attrs.asPath i.remoteAs i.mode) = true <;>
      by_cases h3 : (i.isEbgp && i.mode == .exceptReceivedFrom &&
        attrs.receivedFrom == .ip i.remoteIp) = false <;>
      by_cases h4 : (attrs.communities.contains noExport && i.isEbgp) = false <;>
      by_cases h5 : (i.isEbgp || i.remoteRouterId != attrs.originatorIp) = true <;>
      simp [h1, h2, h3, h4, h5, preRoute, Option.map, Option.bind]
    all_goals (cases reflectedI i r attrs (attrs.receivedFrom == .self) <;> rfl)

/-- The verification condition of pre-export: `N` where the route is not sent, `K` of the
route it gives. -/
def preVc (i : PreInfo) (r : Route) (N : Prop) (K : Route → Prop) : Prop :=
  match r.bgp with
  | none => N
  | some attrs =>
    if preOk i attrs then
      match reflectedI i r attrs (attrs.receivedFrom == .self) with
      | none => N
      | some cl => K (preRoute i r attrs cl)
    else N

theorem preVc_iff (i : PreInfo) (r : Route) (N : Prop) (K : Route → Prop) :
    preVc i r N K ↔
      match preExportI i r with
      | none => N
      | some pre => K pre := by
  rw [preExportI_eq, preVc]
  cases r.bgp with
  | none => rfl
  | some attrs =>
    by_cases h : preOk i attrs = true
    · simp only [h, ↓reduceIte]
      cases reflectedI i r attrs (attrs.receivedFrom == .self) <;> rfl
    · simp only [h, Bool.false_eq_true, ↓reduceIte]

structure PostInfo where
  isEbgp : Bool
  localAs : Nat
  localIp : Ip
  sendCommunity : Bool
  sendExtendedCommunity : Bool
  deriving DecidableEq, Inhabited, Repr, ToExpr

def PostInfo.of (s : Bgp.Session) : PostInfo :=
  { isEbgp := s.isEbgp, localAs := s.localAs, localIp := s.localIp
    sendCommunity := s.localEnd.af.capabilities.sendCommunity
    sendExtendedCommunity := s.localEnd.af.capabilities.sendExtendedCommunity }

/-- `Bgp.postExport`. -/
def postExportI (i : PostInfo) (originalNextHopIp : Option Ip) (r : Route) : Route :=
  let attrs := r.bgp.getD {}
  let asPath := if i.isEbgp then #[AsSet.single i.localAs] ++ attrs.asPath else attrs.asPath
  let comms := attrs.communities
  let comms :=
    if !i.sendCommunity then
      if i.sendExtendedCommunity then comms.filter Community.isExtended else {}
    else if !i.sendExtendedCommunity then comms.filter Community.isStandard
    else comms
  let comms := if i.isEbgp then dropNonTransitive comms else comms
  let nextHop := match r.nextHopIp? with
    | some _ => r.nextHop
    | none => if i.isEbgp then .ip i.localIp else .ip (originalNextHopIp.getD i.localIp)
  let protocol := if r.protocol == .aggregate then (if i.isEbgp then .bgp else .ibgp)
    else r.protocol
  { r with
    nextHop, protocol, tag := unsetRouteTag
    bgp := some { attrs with
      asPath, weight := 0, communities := comms
      localPreference := if i.isEbgp then BgpAttrs.defaultLocalPreference else attrs.localPreference
      pathId := none } }

theorem postExport_eq (s : Bgp.Session) (nh : Option Ip) (r : Route) :
    postExport s nh r = postExportI (.of s) nh r := rfl

structure ImportInfo where
  isEbgp : Bool
  localAs : Nat
  remoteIp : Ip
  admin : Nat
  rrClient : Bool
  deriving DecidableEq, Inhabited, Repr, ToExpr

def ImportInfo.of (s : Bgp.Session) : ImportInfo :=
  { isEbgp := s.isEbgp, localAs := s.localAs, remoteIp := s.remoteIp
    admin := adminCost s.localEnd.process (if s.isEbgp then .bgp else .ibgp)
    rrClient := s.localEnd.af.routeReflectorClient }

/-- The route the receiver's import policy starts from (`Bgp.importRoute`). -/
def importBase (i : ImportInfo) (r : Route) (attrs : BgpAttrs) (nhip : Ip) : Route :=
  let proto : RoutingProtocol := if i.isEbgp then .bgp else .ibgp
  { r with
    admin := i.admin, nextHop := .ip nhip, protocol := proto
    bgp := some { attrs with
      receivedFrom := .ip i.remoteIp, srcProtocol := some proto, originMechanism := .learned
      receivedFromRouteReflectorClient := !i.isEbgp && i.rrClient } }

structure MainInfo where
  isEbgp : Bool
  routerId : Ip
  localIp : Ip
  admin : Nat
  deriving DecidableEq, Inhabited, Repr, ToExpr

def MainInfo.of (s : Bgp.Session) : MainInfo :=
  { isEbgp := s.isEbgp, routerId := s.localEnd.process.routerId, localIp := s.localIp
    admin := adminCost s.localEnd.process (if s.isEbgp then .bgp else .ibgp) }

/-- The route the export policy starts from when a main-RIB route is exported directly
(`Bgp.exportMainRibRoute`, with no attribute policy for generated routes). -/
def mainBase (i : MainInfo) (r : Route) : Route :=
  if r.generated then
    { network := r.network, nextHop := .ip i.localIp, protocol := .aggregate, admin := r.admin
      metric := r.metric
      bgp := some { asPath := (r.bgp.getD {}).asPath, communities := (r.bgp.getD {}).communities
                    srcProtocol := some .aggregate
                    localPreference := BgpAttrs.defaultLocalPreference
                    originatorIp := i.routerId, originMechanism := .generated
                    originType := (r.bgp.getD {}).originType, receivedFrom := .self } }
  else
    fromMainRib r i.routerId (some i.localIp) i.admin (if i.isEbgp then .bgp else .ibgp)
      .redistribute

theorem mainBase_network (i : MainInfo) (r : Route) : (mainBase i r).network = r.network := by
  unfold mainBase
  split <;> rfl

/-! ## Export, import and transfer -/

/-- The verification condition of a policy's residual program: `Qacc` of the output route
where it accepts, `Qrej` where it rejects. -/
def Tree.vcAcc (t : Tree Bool) (orig out : Route) (Qacc : Route → Prop) (Qrej : Prop)
    (E : String → Prop) : Prop :=
  t.vc orig out (fun acc o => if acc then Qacc o else Qrej) E

def exportCtx (net : Option Prefix) (c : Configuration) (s : Bgp.Session) : CtxInfo :=
  { config := c, direction := .out, useOutputAttributes := useOutputAttributesFor c
    session := some s.forPolicy, outputKind := .bgp, net }

def importCtx (net : Option Prefix) (c : Configuration) (s : Bgp.Session) : CtxInfo :=
  { config := c, direction := .in, useOutputAttributes := useOutputAttributesFor c
    session := some s.forPolicy, outputKind := .bgp, net }

/-- The residual of a link: of the sender's export and of the receiver's import. -/
structure LinkRes where
  pre : PreInfo
  main : MainInfo
  exp : Tree Bool
  post : PostInfo
  imp : ImportInfo
  impPolicy : Option (Tree Bool)
  deriving DecidableEq, Inhabited, Repr, ToExpr

/-- The residual of the link over session `s`, seen from the receiver with configuration `cv`;
`cu` is the sender's; `net` is the route's network, when it is known. -/
def resolveLink (net : Option Prefix) (cu cv : Configuration) (s : Bgp.Session) : LinkRes :=
  { pre := .of s.reverse
    main := .of s.reverse
    exp := match cu.routingPolicies.find? s.reverse.localEnd.af.exportPolicy with
      | some p => resolvePolicy (exportCtx net cu s.reverse) p
      | none => .fail s!"undefined BGP export policy {s.reverse.localEnd.af.exportPolicy}"
    post := .of s.reverse
    imp := .of s
    impPolicy := (s.localEnd.af.importPolicy.bind cv.routingPolicies.find?).map
      (resolvePolicy (importCtx net cv s)) }

def LinkRes.supported (L : LinkRes) : Bool :=
  L.exp.supported && match L.impPolicy with
    | some t => t.supported
    | none => true

/-- The verification condition of the receiver's import of route `e`. -/
def LinkRes.vcImport (L : LinkRes) (e : Route) (Q : Option Route → Prop) (E : String → Prop) :
    Prop :=
  match e.bgp with
  | none => Q none
  | some attrs =>
    if AsPath.containsAs attrs.asPath L.imp.localAs then Q none
    else match e.nextHopIp? with
      | none => E "received a BGP route without a next-hop IP"
      | some nhip =>
        match L.impPolicy with
        | none => Q (some (importBase L.imp e attrs nhip))
        | some t => t.vcAcc e (importBase L.imp e attrs nhip) (fun o => Q (some o)) (Q none) E

/-- The verification condition of the link on route `r`: `Q` of what the receiver gets (`none`
when the route is not sent or not accepted), `E` of a failure. -/
def LinkRes.vc (L : LinkRes) (r : Route) (Q : Option Route → Prop) (E : String → Prop) : Prop :=
  preVc L.pre r (Q none) fun pre =>
    L.exp.vcAcc r pre (fun o => L.vcImport (postExportI L.post r.nextHopIp? o) Q E) (Q none) E

/-- The verification condition of the link on a main-RIB route `r` that the sender exports
directly (`transferMain`). -/
def LinkRes.vcMain (L : LinkRes) (r : Route) (Q : Option Route → Prop) (E : String → Prop) :
    Prop :=
  L.exp.vcAcc r (mainBase L.main r)
    (fun o => L.vcImport (postExportI L.post none o) Q E) (Q none) E

/-- The verification condition of the sender's export of route `r`. -/
def LinkRes.vcExport (L : LinkRes) (r : Route) (Q : Option Route → Prop) (E : String → Prop) : Prop :=
  preVc L.pre r (Q none) fun pre =>
    L.exp.vcAcc r pre (fun o => Q (some (postExportI L.post r.nextHopIp? o))) (Q none) E

/-- What a condition of a link table is about: a route the sender holds in its BGP RIB
(`link`), a route it exports directly from its main RIB (`mainRib`), a route that a neighbor
outside the network announces, of which only the receiver's import is known (`external`), or the sender's
export alone (`export`), for links that send nothing. -/
inductive Hop where
  | link
  | mainRib
  | external
  | export
  deriving DecidableEq, Inhabited, Repr, Hashable, ToExpr

/-- The verification condition of a link's residual, by kind. -/
def LinkRes.vcOf : Hop → LinkRes → Route → (Option Route → Prop) → (String → Prop) → Prop
  | .link, L => L.vc
  | .mainRib, L => L.vcMain
  | .external, L => L.vcImport
  | .export, L => L.vcExport

/-- The residual of a hop. An external one has the receiver's import only, an export the sender's part
only. -/
def resolveHop : Hop → Option Prefix → Configuration → Configuration → Bgp.Session → LinkRes
  | .external, net, _, cv, s =>
    { resolveLink net cv cv s with
      pre := default, main := default, exp := .ret false, post := default }
  | .export, net, cu, cv, s =>
    { resolveLink net cu cv s with
      imp := { (default : ImportInfo) with remoteIp := s.remoteIp }, impPolicy := none }
  | _, net, cu, cv, s => resolveLink net cu cv s

/-! ## Soundness -/

/-- A policy's verification condition gives the outcome of `Policy.process`. -/
theorem process_vc {ci : CtxInfo} {policy : RoutingPolicy} {orig out : Route}
    {Qacc : Route → Prop} {Qrej : Prop} {E : String → Prop} (hn : ci.netOk orig)
    (h : (resolvePolicy ci policy).vcAcc orig out Qacc Qrej E) :
    Holds (process (ci.ctx orig) policy out)
      (fun o => if o.accepted then Qacc o.output else Qrej) E := by
  have h1 := Tree.vc_den h
  have h2 := process_sound ci policy orig out hn
  generalize (resolvePolicy ci policy).den orig out = d at h1 h2
  cases d with
  | ok p => simp only at h2; rw [h2]; exact h1
  | error e =>
    cases e with
    | none => exact h1.elim
    | some e => simp only at h2; rw [h2]; exact h1

/-- `Bgp.importRoute`, with its steps spelled out. -/
theorem importRoute_eq (c : Configuration) (s : Bgp.Session) (e : Route) :
    importRoute c s e =
      match e.bgp with
      | none => .ok none
      | some attrs =>
        if AsPath.containsAs attrs.asPath s.localAs then .ok none
        else match e.nextHopIp? with
          | none => .error "received a BGP route without a next-hop IP"
          | some nhip =>
            match s.localEnd.af.importPolicy.bind c.routingPolicies.find? with
            | none => .ok (some (importBase (.of s) e attrs nhip))
            | some policy =>
              match process (policyContext c s .in e) policy (importBase (.of s) e attrs nhip) with
              | .ok o => .ok (if o.accepted then some o.output else none)
              | .error m => .error m := by
  unfold importRoute
  cases hb : e.bgp with
  | none => rfl
  | some attrs =>
    by_cases hc : AsPath.containsAs attrs.asPath s.localAs = true
    · simp only [hc, ↓reduceIte]; rfl
    · simp only [hc, Bool.false_eq_true, ↓reduceIte]
      cases hn : e.nextHopIp? with
      | none => rfl
      | some nhip =>
        cases hp : s.localEnd.af.importPolicy.bind c.routingPolicies.find? with
        | none => rfl
        | some policy =>
          change (process (policyContext c s .in e) policy (importBase (.of s) e attrs nhip) >>=
            fun o => pure (if o.accepted then some o.output else none)) =
            match process (policyContext c s .in e) policy (importBase (.of s) e attrs nhip) with
            | .ok o => .ok (if o.accepted then some o.output else none)
            | .error m => .error m
          cases process (policyContext c s .in e) policy (importBase (.of s) e attrs nhip) <;> rfl

theorem import_sound (net : Option Prefix) (cu cv : Configuration) (s : Bgp.Session) (e : Route)
    (Q : Option Route → Prop) (E : String → Prop) (hnet : ∀ p, net = some p → e.network = p)
    (h : (resolveLink net cu cv s).vcImport e Q E) :
    Holds (importRoute cv s e) Q E := by
  rw [importRoute_eq]
  change (match e.bgp with
    | none => Q none
    | some attrs =>
      if AsPath.containsAs attrs.asPath s.localAs then Q none
      else match e.nextHopIp? with
        | none => E "received a BGP route without a next-hop IP"
        | some nhip =>
          match (s.localEnd.af.importPolicy.bind cv.routingPolicies.find?).map
              (resolvePolicy (importCtx net cv s)) with
          | none => Q (some (importBase (.of s) e attrs nhip))
          | some t => t.vcAcc e (importBase (.of s) e attrs nhip) (fun o => Q (some o)) (Q none) E)
    at h
  cases hb : e.bgp with
  | none => simp only [hb] at h; exact h
  | some attrs =>
    simp only [hb] at h ⊢
    by_cases hc : AsPath.containsAs attrs.asPath s.localAs = true
    · simp only [hc, ↓reduceIte] at h ⊢; exact h
    · simp only [hc, Bool.false_eq_true, ↓reduceIte] at h ⊢
      cases hn : e.nextHopIp? with
      | none => simp only [hn] at h; exact h
      | some nhip =>
        simp only [hn] at h ⊢
        cases hp : s.localEnd.af.importPolicy.bind cv.routingPolicies.find? with
        | none => simp only [hp, Option.map_none] at h; exact h
        | some policy =>
          simp only [hp, Option.map_some] at h
          have := process_vc (ci := importCtx net cv s) hnet h
          revert this
          show Holds (process (policyContext cv s .in e) policy
              (importBase (.of s) e attrs nhip))
              (fun o => if o.accepted then Q (some o.output) else Q none) E →
            Holds (match process (policyContext cv s .in e) policy
                (importBase (.of s) e attrs nhip) with
              | .ok o => Except.ok (if o.accepted then some o.output else none)
              | .error m => .error m) Q E
          cases process (policyContext cv s .in e) policy (importBase (.of s) e attrs nhip) with
          | error m => exact id
          | ok o =>
            intro this
            show Q (if o.accepted then some o.output else none)
            simp only [Holds] at this
            split <;> simp_all

/-- `Bgp.exportRoute`, with its steps spelled out. -/
theorem exportRoute_eq (c : Configuration) (s : Bgp.Session) (r : Route) :
    exportRoute c s r =
      match preExportI (.of s) r with
      | none => .ok none
      | some pre =>
        match c.routingPolicies.find? s.localEnd.af.exportPolicy with
        | none => .error s!"undefined BGP export policy {s.localEnd.af.exportPolicy}"
        | some policy =>
          match process (policyContext c s .out r) policy pre with
          | .ok o => .ok (if o.accepted then some (postExportI (.of s) r.nextHopIp? o.output) else none)
          | .error m => .error m := by
  unfold exportRoute
  rw [preExport_eq]
  cases preExportI (.of s) r with
  | none => rfl
  | some pre =>
    cases hp : c.routingPolicies.find? s.localEnd.af.exportPolicy with
    | none => simp only [hp]; rfl
    | some policy =>
      simp only [hp]
      change (process (policyContext c s .out r) policy pre >>= fun o =>
          if (!o.accepted) = true then pure none
          else pure (some (postExport s r.nextHopIp? o.output))) =
        match process (policyContext c s .out r) policy pre with
        | .ok o => .ok (if o.accepted then some (postExportI (.of s) r.nextHopIp? o.output) else none)
        | .error m => .error m
      cases process (policyContext c s .out r) policy pre with
      | error m => rfl
      | ok o => rcases o with ⟨acc, out⟩; cases acc <;> rfl

/-- The verification condition of a link gives what `transfer` does. -/
theorem link_sound (net : Option Prefix) (cu cv : Configuration) (s : Bgp.Session) (r : Route)
    (Q : Option Route → Prop) (E : String → Prop) (hn : ∀ p, net = some p → r.network = p)
    (h : (resolveLink net cu cv s).vc r Q E) :
    Holds (LeanBatfish.Smt.transfer cu cv s r) Q E := by
  have ht : LeanBatfish.Smt.transfer cu cv s r =
      (exportRoute cu s.reverse r >>= fun o =>
        match o with
        | none => pure none
        | some e => importRoute cv s e) := rfl
  rw [ht, exportRoute_eq]
  rw [LinkRes.vc, preVc_iff] at h
  change (match preExportI (.of s.reverse) r with
    | none => Q none
    | some pre =>
      Tree.vcAcc (match cu.routingPolicies.find? s.reverse.localEnd.af.exportPolicy with
          | some p => resolvePolicy (exportCtx net cu s.reverse) p
          | none => .fail s!"undefined BGP export policy {s.reverse.localEnd.af.exportPolicy}")
        r pre (fun o => (resolveLink net cu cv s).vcImport
          (postExportI (.of s.reverse) r.nextHopIp? o) Q E) (Q none) E) at h
  cases hpre : preExportI (.of s.reverse) r with
  | none => simp only [hpre] at h; exact h
  | some pre =>
    simp only [hpre] at h ⊢
    cases hp : cu.routingPolicies.find? s.reverse.localEnd.af.exportPolicy with
    | none => simp only [hp] at h; exact h
    | some policy =>
      simp only [hp] at h ⊢
      have := process_vc (ci := exportCtx net cu s.reverse) hn h
      revert this
      change Holds (process (policyContext cu s.reverse .out r) policy pre)
        (fun o => if o.accepted then (resolveLink net cu cv s).vcImport
            (postExportI (.of s.reverse) r.nextHopIp? o.output) Q E else Q none) E → _
      cases hproc : process (policyContext cu s.reverse .out r) policy pre with
      | error m => exact id
      | ok o =>
        have hnet : o.output.network = r.network := by
          rw [process_network hproc]
          exact Reasoning.preExport_network (s := s.reverse) (by rw [preExport_eq]; exact hpre)
        rcases o with ⟨acc, out⟩
        cases acc
        · exact id
        · intro h'
          simp only [Holds, ↓reduceIte] at h'
          exact import_sound net cu cv s (postExportI (.of s.reverse) r.nextHopIp? out) Q E
            (fun p hp => (hnet.trans (hn p hp) : out.network = p)) h'

/-- The verification condition of an export gives what the sender sends. -/
theorem export_sound (net : Option Prefix) (cu cv : Configuration) (s : Bgp.Session) (r : Route)
    (Q : Option Route → Prop) (E : String → Prop) (hn : ∀ p, net = some p → r.network = p)
    (h : (resolveHop .export net cu cv s).vcExport r Q E) :
    Holds (exportRoute cu s.reverse r) Q E := by
  rw [exportRoute_eq]
  rw [LinkRes.vcExport, preVc_iff] at h
  change (match preExportI (.of s.reverse) r with
    | none => Q none
    | some pre =>
      Tree.vcAcc (match cu.routingPolicies.find? s.reverse.localEnd.af.exportPolicy with
          | some p => resolvePolicy (exportCtx net cu s.reverse) p
          | none => .fail s!"undefined BGP export policy {s.reverse.localEnd.af.exportPolicy}")
        r pre (fun o => Q (some (postExportI (.of s.reverse) r.nextHopIp? o))) (Q none) E) at h
  cases hpre : preExportI (.of s.reverse) r with
  | none => simp only [hpre] at h; exact h
  | some pre =>
    simp only [hpre] at h ⊢
    cases hp : cu.routingPolicies.find? s.reverse.localEnd.af.exportPolicy with
    | none => simp only [hp] at h; exact h
    | some policy =>
      simp only [hp] at h ⊢
      have := process_vc (ci := exportCtx net cu s.reverse) hn h
      revert this
      change Holds (process (policyContext cu s.reverse .out r) policy pre)
        (fun o => if o.accepted then Q (some (postExportI (.of s.reverse) r.nextHopIp? o.output))
          else Q none) E → _
      cases process (policyContext cu s.reverse .out r) policy pre with
      | error m => exact id
      | ok o => rcases o with ⟨acc, out⟩; cases acc <;> exact id

/-- A triple about a computation follows from what it computes. -/
theorem triple_of_match {α : Type} {x : EvalM α} {Q : α → Prop} {E : String → Prop}
    (h : Holds x Q E) : Triple x True Q E := by
  cases x with
  | ok a => apply Triple.iff.mpr; intro _; exact h
  | error m => apply Triple.iff.mpr; intro _; exact h

/-- **A verification condition of a link from its residual**: when `L` is the residual of the
link (checked by evaluation), the triple about `transfer` follows from `L.vc`, a proposition
about the route that unfolds by definition. -/
theorem link_triple {net : Option Prefix} {cu cv : Configuration} {s : Bgp.Session} {L : LinkRes}
    (hL : resolveLink net cu cv s = L) {r : Route} (hn : ∀ p, net = some p → r.network = p)
    {Q : Option Route → Prop} {E : String → Prop}
    (h : L.vc r Q E) : Triple (LeanBatfish.Smt.transfer cu cv s r) True Q E :=
  triple_of_match (link_sound net cu cv s r Q E hn (hL ▸ h))

/-! ## Imports that accept nothing -/

/-- A residual program that never accepts: every run ends in a rejection or a failure. -/
def Tree.rejects : Tree Bool → Bool
  | .ret a => !a
  | .fail _ => true
  | .ite _ t f => t.rejects && f.rejects
  | .act _ k => k.rejects
  | .unsupported _ => false

theorem Tree.vcAcc_of_rejects {t : Tree Bool} (h : t.rejects = true) (orig out : Route)
    (Qacc : Route → Prop) {Qrej : Prop} (hrej : Qrej) {E : String → Prop} (hE : ∀ m, E m) :
    t.vcAcc orig out Qacc Qrej E := by
  unfold Tree.vcAcc
  induction t generalizing out with
  | ret a =>
    simp only [Tree.rejects, Bool.not_eq_true'] at h
    subst h
    simpa [Tree.vc] using hrej
  | fail m => exact hE m
  | ite c t f iht ihf =>
    simp only [Tree.rejects, Bool.and_eq_true] at h
    exact ⟨fun _ => iht h.1 out, fun _ => ihf h.2 out⟩
  | act a k ih => exact ih h _
  | unsupported w => cases h

/-- Whether the import policy of session `s`, at a router with configuration `c`, rejects every
route for network `p`: the policy's residual for `p` never accepts. A session without an import
policy accepts everything. A check on the configuration alone: the resolver evaluates what
depends on the network only, and no route is involved. -/
def rejectsNet (p : Prefix) (c : Configuration) (s : Bgp.Session) : Bool :=
  match (resolveLink (some p) c c s).impPolicy with
  | some t => t.rejects
  | none => false

/-- **An import that rejects a network**: when `rejectsNet` holds, no route for the network is
imported, whatever its attributes. -/
theorem import_none_of_rejects {p : Prefix} {c : Configuration} {s : Bgp.Session}
    (h : rejectsNet p c s = true) {x y : Route} (hx : x.network = p) :
    Bgp.importRoute c s x ≠ .ok (some y) := by
  intro hy
  have hs : Holds (Bgp.importRoute c s x) (fun o => o = none) (fun _ => True) := by
    refine import_sound (some p) c c s x _ _ (fun q hq => by cases hq; exact hx) ?_
    unfold rejectsNet at h
    unfold LinkRes.vcImport
    split
    · rfl
    · split
      · rfl
      · split
        · trivial
        · split at h
          · rename_i t ht
            rw [ht]
            exact Tree.vcAcc_of_rejects h _ _ _ rfl (fun _ => trivial)
          · cases h
  rw [hy] at hs
  cases hs

/-- The export policy on a route `b`, and post-export: what `exportRoute` and
`exportMainRibRoute` do once they have the route the policy starts from. -/
theorem exportTail_eq (c : Configuration) (s : Bgp.Session) (r b : Route) (nh : Option Ip) :
    (match c.routingPolicies.find? s.localEnd.af.exportPolicy with
      | some policy => do
        let o ← process (policyContext c s .out r) policy b
        if (!o.accepted) = true then pure none else pure (some (postExport s nh o.output))
      | none => throw s!"undefined BGP export policy {s.localEnd.af.exportPolicy}") =
      match c.routingPolicies.find? s.localEnd.af.exportPolicy with
      | none => .error s!"undefined BGP export policy {s.localEnd.af.exportPolicy}"
      | some policy =>
        match process (policyContext c s .out r) policy b with
        | .ok o => .ok (if o.accepted then some (postExportI (.of s) nh o.output) else none)
        | .error m => .error m := by
  cases c.routingPolicies.find? s.localEnd.af.exportPolicy with
  | none => rfl
  | some policy =>
    change (process (policyContext c s .out r) policy b >>= fun o =>
        if (!o.accepted) = true then pure none else pure (some (postExport s nh o.output))) =
      match process (policyContext c s .out r) policy b with
      | .ok o => .ok (if o.accepted then some (postExportI (.of s) nh o.output) else none)
      | .error m => .error m
    cases process (policyContext c s .out r) policy b with
    | error m => rfl
    | ok o => rcases o with ⟨acc, out⟩; cases acc <;> rfl

/-- `Bgp.exportMainRibRoute`, with its steps spelled out. -/
theorem exportMainRibRoute_eq (c : Configuration) (s : Bgp.Session) (r : Route) :
    exportMainRibRoute c s r =
      match c.routingPolicies.find? s.localEnd.af.exportPolicy with
      | none => .error s!"undefined BGP export policy {s.localEnd.af.exportPolicy}"
      | some policy =>
        match process (policyContext c s .out r) policy (mainBase (.of s) r) with
        | .ok o => .ok (if o.accepted then some (postExportI (.of s) none o.output) else none)
        | .error m => .error m := by
  rw [← exportTail_eq]
  unfold exportMainRibRoute mainBase
  by_cases hg : r.generated = true
  · simp only [hg, ↓reduceIte]
    cases c.routingPolicies.find? s.localEnd.af.exportPolicy <;> rfl
  · simp only [hg, Bool.false_eq_true, ↓reduceIte]
    cases c.routingPolicies.find? s.localEnd.af.exportPolicy <;> rfl

/-- The verification condition of a link on a main-RIB route gives what `transferMain` does. -/
theorem main_sound (net : Option Prefix) (cu cv : Configuration) (s : Bgp.Session) (r : Route)
    (Q : Option Route → Prop) (E : String → Prop) (hn : ∀ p, net = some p → r.network = p)
    (h : (resolveLink net cu cv s).vcMain r Q E) :
    Holds (LeanBatfish.Smt.transferMain cu cv s r) Q E := by
  have ht : LeanBatfish.Smt.transferMain cu cv s r =
      (exportMainRibRoute cu s.reverse r >>= fun o =>
        match o with
        | none => pure none
        | some e => importRoute cv s e) := rfl
  rw [ht, exportMainRibRoute_eq]
  change Tree.vcAcc (match cu.routingPolicies.find? s.reverse.localEnd.af.exportPolicy with
        | some p => resolvePolicy (exportCtx net cu s.reverse) p
        | none => .fail s!"undefined BGP export policy {s.reverse.localEnd.af.exportPolicy}")
      r (mainBase (.of s.reverse) r) (fun o => (resolveLink net cu cv s).vcImport
        (postExportI (.of s.reverse) none o) Q E) (Q none) E at h
  cases hp : cu.routingPolicies.find? s.reverse.localEnd.af.exportPolicy with
  | none => simp only [hp] at h; exact h
  | some policy =>
    simp only [hp] at h ⊢
    have := process_vc (ci := exportCtx net cu s.reverse) hn h
    revert this
    change Holds (process (policyContext cu s.reverse .out r) policy (mainBase (.of s.reverse) r))
      (fun o => if o.accepted then (resolveLink net cu cv s).vcImport
          (postExportI (.of s.reverse) none o.output) Q E else Q none) E → _
    cases hproc : process (policyContext cu s.reverse .out r) policy
        (mainBase (.of s.reverse) r) with
    | error m => exact id
    | ok o =>
      have hnet : o.output.network = r.network := by
        rw [process_network hproc, mainBase_network]
      rcases o with ⟨acc, out⟩
      cases acc
      · exact id
      · intro h'
        simp only [Holds, ↓reduceIte] at h'
        exact import_sound net cu cv s (postExportI (.of s.reverse) none out) Q E
          (fun p hp => (hnet.trans (hn p hp) : out.network = p)) h'

theorem main_triple {net : Option Prefix} {cu cv : Configuration} {s : Bgp.Session} {L : LinkRes}
    (hL : resolveLink net cu cv s = L) {r : Route} (hn : ∀ p, net = some p → r.network = p)
    {Q : Option Route → Prop} {E : String → Prop}
    (h : L.vcMain r Q E) : Triple (LeanBatfish.Smt.transferMain cu cv s r) True Q E :=
  triple_of_match (main_sound net cu cv s r Q E hn (hL ▸ h))

/-- The route's network is the one the resolver was told. -/
theorem net_some {r : Route} {p : Prefix} (h : r.network = p) :
    ∀ q, some p = some q → r.network = q := fun _ hq => Option.some.inj hq ▸ h

/-- The resolver was told no network. -/
theorem net_none (r : Route) : ∀ q, (none : Option Prefix) = some q → r.network = q :=
  fun _ hq => nomatch hq

/-- A line of an access list, as a proposition. -/
theorem ite_bool_eq_true (c : Prop) [Decidable c] (a b : Bool) :
    ((if c then a else b) = true) = if c then a = true else b = true := by
  split <;> rfl

theorem ite_bool_eq_false (c : Prop) [Decidable c] (a b : Bool) :
    ((if c then a else b) = false) = if c then a = false else b = false := by
  split <;> rfl

theorem ite_true_false (c : Prop) [Decidable c] : (if c then True else False) = c := by
  split <;> simp_all

theorem ite_false_true (c : Prop) [Decidable c] : (if c then False else True) = ¬ c := by
  split <;> simp_all

attribute [staged_vc] ite_true_false ite_false_true

attribute [staged_vc] ite_bool_eq_true ite_bool_eq_false Bool.or_eq_true Bool.and_eq_true
  Bool.not_eq_true' Bool.or_eq_false_iff Bool.and_eq_false_imp Bool.not_eq_false'
  if_true if_false ite_self

attribute [staged_vc] LinkRes.vcMain mainBase Bgp.fromMainRib

attribute [staged_vc] LinkRes.vc preVc preOk preRoute reflectedI LinkRes.vcImport Tree.vcAcc Tree.vc
  Cond.holds Act.apply CSet.eval CTest.holds PTest.holds postExportI importBase
  Bool.not_true Bool.not_false Bool.or_true Bool.true_or Bool.false_or Bool.or_false Bool.and_true
  Bool.true_and Bool.false_and Bool.and_false true_and and_true Bool.false_eq_true
  Bool.true_eq_false false_implies true_implies implies_true

end LeanBatfish.Staged
