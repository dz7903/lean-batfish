import experiments.fattree.spec.plain.k20.Model
import experiments.fattree.spec.Properties.EdgeValleyFree
import LeanBatfishLib

/-! Facts about the 20-pod `plain` fat tree, checked by evaluation. -/

namespace FatTree.Plain.K20.Sol
open LeanBatfish LeanBatfish.Model

/-- `edge0_0`. -/
def e0 : Nat := 300

def rt (i : Nat) : Router := network.routers[i]!

/-- The AS of router `i`. -/
def asnOf (i : Nat) : Nat := (((rt i).bgpLinks[0]?).map (·.session.localAs)).getD 0

/-- The single AS of a path segment. -/
def segAs (s : AsSet) : Option Nat :=
  match s.asns.toList, s.confederation with
  | [a], false => some a
  | _, _ => none

/-- Shortest distances to `e0`, by Bellman-Ford rounds. -/
def distStep (d : Array Nat) : Array Nat :=
  (Array.range 500).map fun i =>
    (rt i).bgpLinks.foldl (fun m l => min m (d[l.sender]! + 1)) d[i]!

def distArr : Array Nat :=
  (List.range 12).foldl (fun d _ => distStep d) ((Array.replicate 500 1000).set! e0 0)

def D (i : Nat) : Nat := distArr[i]!

def tierN (i : Nat) : Nat := (FatTree.tier (rt i).config.hostname).getD 7

/-- The parents of `i`: the senders one step closer to `e0`. -/
def parents (i : Nat) : List Nat :=
  ((rt i).bgpLinks.toList.map (·.sender)).filter fun k => D k + 1 == D i

/-- Every shortest walk to `i` climbs (`up`), or climbs then descends (`vf`). Computed layer by
layer. -/
def layerStep (uv : Array (Bool × Bool)) : Array (Bool × Bool) :=
  (Array.range 500).map fun i =>
    if i = e0 then (true, true) else
    ((parents i).all fun k => uv[k]!.1 && tierN k ≤ tierN i,
     (parents i).all fun k => if tierN k < tierN i then uv[k]!.1 else uv[k]!.2)

def uvArr : Array (Bool × Bool) :=
  (List.range 12).foldl (fun a _ => layerStep a) (Array.replicate 500 (false, false))

def UP (i : Nat) : Bool := uvArr[i]!.1
def VF (i : Nat) : Bool := uvArr[i]!.2

/-! ## Policies -/

def isExportShape (c : Configuration) (pol : RoutingPolicy) : Bool :=
  match pol.statements.toList with
  | [.ifThen (.call cname) ts fs] =>
    match ts.toList, fs.toList with
    | [.static .exitAccept], [.static .exitReject] =>
      match c.routingPolicies.find? cname with
      | some common => match common.statements.toList with
        | [.static .returnTrue] => true
        | _ => false
      | none => false
    | _, _ => false
  | _ => false

/-- The prefix space and protocols of a redistribution policy of the usual shape. -/
def ifShape (st : Statement) : Option (PrefixSpace × Array RoutingProtocol) :=
  match st with
  | .ifThen (.conjunction cs) ts fs =>
    match cs.toList, ts.toList, fs.toList with
    | [.matchPrefixSet (.explicit space), .not (.matchProtocol ps)],
      [.setOrigin _, .static .exitAccept], [] => some (space, ps)
    | _, _, _ => none
  | _ => none

/-- The prefix spaces and protocols of a redistribution policy of the usual shapes, with one or
two network statements. -/
def redistShape (pol : RoutingPolicy) : Option (List (PrefixSpace × Array RoutingProtocol)) :=
  match pol.statements.toList with
  | [.setWeight _, s1, .static .exitReject] => (ifShape s1).map fun a => [a]
  | [.setWeight _, s1, s2, .static .exitReject] =>
    match ifShape s1, ifShape s2 with
    | some a, some b => some [a, b]
    | _, _ => none
  | _ => none

/-! ## Checks -/

def linkOk (i : Nat) (l : BgpLink) : Bool :=
  let k := rt l.sender
  l.sender < 500 && l.session.isEbgp && l.session.localAs == asnOf i &&
  l.session.remoteAs == asnOf l.sender &&
  l.session.localEnd.af.importPolicy.isNone &&
  !l.session.reverse.additionalPaths && l.session.reverse.advertiseInactive &&
  !l.session.remoteEnd.af.capabilities.sendCommunity &&
  !l.session.remoteEnd.af.capabilities.sendExtendedCommunity &&
  l.session.remoteEnd.af.capabilities.allowRemoteAsOut == .always &&
  l.session.remoteEnd.peer.generatedRoutes.isEmpty &&
  (match k.config.routingPolicies.find? l.session.remoteEnd.af.exportPolicy with
    | some pol => isExportShape k.config pol
    | none => false) &&
  k.bgp.isSome && k.config.exportBgpFromBgpRib &&
  (rt i).base.any (fun b => !b.nonRouting && !b.nonForwarding && b.admin == 0 && b.metric == 0 &&
    b.network == Prefix.make l.session.remoteIp ⟨31, by decide⟩) &&
  D i ≤ D l.sender + 1 &&
  ((rt i).bgpLinks.all fun l' => l'.session.remoteIp == l.session.remoteIp → l'.sender == l.sender)

def routerOk (i : Nat) : Bool :=
  let r := rt i
  r.index == i && r.announcements.isEmpty && r.config.exportBgpFromBgpRib && !r.bgpLinks.isEmpty &&
  (match r.bgp with
    | some p => p.aggregates.isEmpty && p.independentNetworkPolicy.isNone &&
      (match p.redistributionPolicy.bind r.config.routingPolicies.find? with
        | some pol => match redistShape pol with
          | some l => (i == e0 || l.all fun (space, _) => !space.containsPrefix FatTree.dst) &&
              (i != e0 || (match l with
                | [_, (space, ps)] => space.containsPrefix FatTree.dst && !ps.contains .connected
                | _ => false))
          | none => false
        | none => false)
    | none => false) &&
  r.bgpLinks.all (linkOk i) &&
  FatTree.tierOfAs network (asnOf i) == FatTree.tier r.config.hostname &&
  (FatTree.tier r.config.hostname).isSome &&
  (i == e0 || ((parents i) != [])) &&
  (D i == 0) == (i == e0) &&
  (!UP i || (i == e0) || (parents i).all fun k => UP k && tierN k ≤ tierN i) &&
  (!VF i || (i == e0) || (parents i).all fun k => if tierN k < tierN i then UP k else VF k) &&
  (FatTree.tier r.config.hostname != some 0 || VF i)

def allOk : Bool := network.size == 500 && (List.range 500).all routerOk && UP e0 && VF e0 &&
  (rt e0).base.any (fun b => !b.nonRouting && b.admin == 0 && b.metric == 0 && b.network == FatTree.dst &&
    b.protocol == .connected && !b.isBgpRoute) &&
  decide (((List.range 500).map asnOf).Nodup)



theorem allOk_true : allOk = true := by native_decide
theorem stepCheck_true : network.stepCheck = true := by native_decide

end FatTree.Plain.K20.Sol
