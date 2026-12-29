import experiments.fattree.spec.policies.k4.Model
import experiments.fattree.spec.Properties.External
import LeanBatfishLib
import experiments.fattree.runs.trial.RouteFacts

/-!
# The network's facts, computed

Checks on the network, decided by `native_decide`, and the abstract environments of routes.
-/

namespace Company.Policies.K4

open LeanBatfish LeanBatfish.Model LeanBatfish.Theory Company Company.Abs

/-- The ASes of the network's BGP sessions. -/
def netAsns : List Nat :=
  network.routers.toList.flatMap fun r => r.bgpLinks.toList.flatMap fun l => [l.session.localAs, l.session.remoteAs]

def isSvc (c : Community) : Bool := c == serviceTag 1 || c == serviceTag 2 || c == serviceTag 3

/-- Communities that must never be added: the services, `NO_EXPORT`, `NO_ADVERTISE`. -/
def isBad (c : Community) : Bool := isSvc c || c == Bgp.noExport || c == Bgp.noAdvertise

/-- The tier of router `i` (9 if unknown). -/
def tierOf (i : Nat) : Nat := (tier (network.routers[i]!.config.hostname)).getD 9

/-- The tier of the router of an AS of the network. -/
def asTier (a : Nat) : Nat := if 4200100000 ≤ a then 3 else 3 - ((a - 4200000000) % 1000) / 100

/-- What the abstract evaluator knows of a route for `p`: whether it carries `downTag` and
`externalTag`, its service, and possibly AS-path lists and prefix lists. -/
def envC (down ext : Bool) (s : Nat) (asl : AsPathAccessList → Option Bool)
    (rfl : RouteFilterList → Option Bool) : AEnv :=
  { comm := fun c => if c == downTag then some down else if c == externalTag then some ext
      else if c == serviceTag 1 then some (s == 1) else if c == serviceTag 2 then some (s == 2)
      else if c == serviceTag 3 then some (s == 3) else none
    aslist := asl, rfl := rfl, proto := .bgp }

def safeEdits (es : List Edit) : Bool :=
  match lastComms es with
  | some L => !L.any isBad
  | none => true

/-- Whether `downTag` is on the route after edits, from whether it was before. -/
def downAfter (down : Bool) (es : List Edit) : Bool :=
  match lastComms es with
  | some L => down || L.contains downTag
  | none => down

/-- No accepted outcome of the import policy adds a service. -/
def importSafe (c : Configuration) (ses : Bgp.Session) (down : Bool) (s : Nat) : Bool :=
  match ses.localEnd.af.importPolicy.bind c.routingPolicies.find? with
  | none => true
  | some pol =>
    match outcomes c (envC down true s (fun _ => none) (fun _ => none)) pol with
    | none => false
    | some outs => outs.all fun (acc, es) => !acc || safeEdits es

/-- Accepted outcomes of the import policy: all carry `downTag` after it (`dn`), or there are none (`none_`). -/
def importAll (c : Configuration) (ses : Bgp.Session) (down : Bool) (s : Nat) (q : Bool → List Edit → Bool) : Bool :=
  match ses.localEnd.af.importPolicy.bind c.routingPolicies.find? with
  | none => q true []
  | some pol =>
    match outcomes c (envC down true s (fun _ => none) (fun _ => none)) pol with
    | none => false
    | some outs => outs.all fun (acc, es) => q acc es

/-- Over a link going down, every accepted route carries `downTag`; over a link going up, no
route carrying `downTag` gets through. -/
def linkDir (jc : Configuration) (ji : Nat) (l : BgpLink) : Bool :=
  [true, false].all fun down => [1, 2, 3].all fun s =>
    match network.routers[l.sender]? with
    | none => true
    | some k =>
      let ses := l.session.reverse
      match k.config.routingPolicies.find? ses.localEnd.af.exportPolicy with
      | none => true
      | some pol =>
        match outcomes k.config (envC down true s (fun _ => none) (fun _ => none)) pol with
        | none => false
        | some outs => outs.all fun (acc, es) =>
            !acc ||
            (if tierOf ji < tierOf l.sender then
              importAll jc l.session (downAfter down es) s (fun acc' es' => !acc' || downAfter (downAfter down es) es')
            else if tierOf l.sender < tierOf ji then
              !down || importAll jc l.session (downAfter down es) s (fun acc' _ => !acc')
            else false)

/-- No accepted outcome of export then import adds a service, for a route that may or may
not carry `downTag`. -/
def linkSafe (jc : Configuration) (l : BgpLink) : Bool :=
  [true, false].all fun down => [1, 2, 3].all fun s =>
    match network.routers[l.sender]? with
    | none => true
    | some k =>
      let ses := l.session.reverse
      match k.config.routingPolicies.find? ses.localEnd.af.exportPolicy with
      | none => true
      | some pol =>
        match outcomes k.config (envC down true s (fun _ => none) (fun _ => none)) pol with
        | none => false
        | some outs => outs.all fun (acc, es) =>
            !acc || (safeEdits es && importSafe jc l.session (downAfter down es) s)

def sessionOk (s : Bgp.Session) : Bool :=
  s.isEbgp && s.localEnd.af.capabilities.sendCommunity && !s.additionalPaths &&
    s.localEnd.peer.generatedRoutes.isEmpty

def configOk (c : Configuration) : Bool :=
  !Policy.useOutputAttributesFor c && c.exportBgpFromBgpRib

def routerSafe (r : Router) : Bool :=
  configOk r.config && r.bgpLinks.all (fun l => linkSafe r.config l && linkDir r.config r.index l &&
    asTier l.session.reverse.localAs == tierOf l.sender && asTier l.session.localAs == tierOf r.index &&
    l.session.reverse.localEnd.af.capabilities.allowRemoteAsOut == .always && sessionOk l.session &&
    sessionOk l.session.reverse && (netAsns.contains l.session.reverse.localAs) &&
    (match network.routers[l.sender]? with | some k => configOk k.config | none => true))



theorem routers_safe : network.routers.all routerSafe = true := by native_decide

theorem routers_index : (List.range network.size).all (fun i => (network.routers[i]!).index == i) = true := by
  native_decide

theorem index_eq (i : Fin network.size) : network.routers[i].index = i.val := by
  have := routers_index
  simp only [List.all_eq_true, List.mem_range, beq_iff_eq] at this
  have h := this i.val i.isLt
  simpa [getElem!_pos, i.isLt] using h

end Company.Policies.K4
