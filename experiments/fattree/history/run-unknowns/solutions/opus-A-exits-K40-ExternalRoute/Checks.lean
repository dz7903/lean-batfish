import experiments.fattree.runs.trial.Abs
import experiments.fattree.spec.Spec
import LeanBatfishLib
import experiments.fattree.runs.trial.StepOkAcl

/-!
# Checks computed on a fat tree

The facts about the configurations the proof needs, as boolean checks on a network, for one
tenant set `S`. `netCheck N S` passes when:

* every router's update never fails (`Network.stepCheck`), keeps routes usable for forwarding
  (`fwdRouterB`), has a BGP process and none of the other sources of routes;
* every route of a router's own (`base`) is for a network of the fabric;
* over every session, the export and import policies, run by the abstract evaluator on a route
  of the class of its tier (`classOf`), reject it or give a route of the class of the receiver's
  tier, and only down the tree;
* every aggregation router has a core whose route crosses to it, and every edge router an
  aggregation router;
* the cores take a WAN announcement for the tenants `S` with `externalTag`.
-/

namespace FatTreeProof

open LeanBatfish LeanBatfish.Model FatTree

/-- The communities whose presence the proof follows. -/
def tracked : List Community :=
  [downTag, externalTag, Bgp.noExport, Bgp.noAdvertise] ++ (List.range 8).map fun t => tenantTag (t + 1)

/-- The tracked communities of a route for the tenants `S`, below the cores (`down`) or not. -/
def classOf (S : List Nat) (down : Bool) : List Community :=
  externalTag :: ((if down then [downTag] else []) ++ S.map tenantTag)

/-- The tracked communities of a WAN announcement for the tenants `S`. -/
def wanClass (S : List Nat) : List Community := S.map tenantTag

/-- The two sets agree on the tracked communities. -/
def sameClass (a b : List Community) : Bool := tracked.all fun x => a.contains x == b.contains x

/-- Every permit line of the list is inside a block of the fabric. -/
def lineInFabric (line : RouteFilterLine) : Bool :=
  line.action != .permit ||
    fabricBlocks.any fun q => line.ipWildcard == IpWildcard.ofPrefix q && q.len.val ≤ line.lengthRange.lo

def fabricListB (c : Configuration) (n : String) : Bool :=
  match c.routeFilterLists.find? n with
  | some l => l.lines.all lineInFabric
  | none => false

def oracle (c : Configuration) (present : List Community) : Oracle :=
  { mem := fun x => if tracked.contains x then some (present.contains x) else none
    pfx := fun n => if fabricListB c n then some false else none }

/-- The last `set community` of a list of writes. -/
def lastComms : List Wr → Option (Array Community)
  | [] => none
  | w :: ws => match lastComms ws with
    | some L => some L
    | none => match w with
      | .comms L => some L
      | _ => none

/-- The tracked communities after the writes `ws`. -/
def after (present : List Community) (ws : List Wr) : List Community :=
  match lastComms ws with
  | none => present
  | some L => present ++ tracked.filter L.contains

/-- Tier of router `i`: 0 edge, 1 aggregation, 2 core, 3 other. -/
def tierOf (N : Network) (i : Nat) : Nat :=
  match N.routers[i]? with
  | some r => (tier r.config.hostname).getD 3
  | none => 3

def isCoreAs (a : Nat) : Bool := 4200100000 ≤ a && a < 4200200000
def isAggrAs (a : Nat) : Bool := 4200000000 ≤ a && a < 4200100000 && a % 1000 / 100 == 1

/-- The AS numbers a route at a router of tier `t` may have on its path. -/
def asAllowed (t : Nat) (a : Nat) : Bool :=
  a < 4200000000 || (t ≤ 1 && isCoreAs a) || (t == 0 && isAggrAs a)

/-- A base route that resolves `nh`. -/
def resolvesB (r : Router) (nh : Ip) : Bool :=
  r.base.any fun b => b.nonRouting == false && Prefix.make nh b.network.len == b.network

/-- What a route of the sender's class becomes over link `l` of router `i`: `none` if the
abstract evaluator cannot tell, `some (false, _)` if a policy rejects it. -/
def linkOutcome (N : Network) (S : List Nat) (i : Nat) (l : BgpLink) : Option (Bool × List Community) := do
  let k ← N.routers[l.sender]?
  let r ← N.routers[i]?
  let sOut := l.session.reverse
  let pres := classOf S (tierOf N l.sender != 2)
  let pol ← k.config.routingPolicies.find? sOut.localEnd.af.exportPolicy
  let (a1, ws1) ← absPolicy k.config (oracle k.config pres) pol
  if !a1 then some (false, []) else
  let pres2 := after pres ws1
  match l.session.localEnd.af.importPolicy with
  | none => some (true, pres2)
  | some name => do
    let pol2 ← r.config.routingPolicies.find? name
    let (a2, ws2) ← absPolicy r.config (oracle r.config pres2) pol2
    some (a2, after pres2 ws2)

/-- Whether routes cross link `l` of router `i` down the tree. -/
def crosses (N : Network) (S : List Nat) (i : Nat) (l : BgpLink) : Bool :=
  match linkOutcome N S i l with
  | some (true, _) => true
  | _ => false

/-- The checks on link `l` of router `i`. -/
def linkCheck (N : Network) (S : List Nat) (i : Nat) (l : BgpLink) : Bool :=
  let ti := tierOf N i
  let tk := tierOf N l.sender
  let s := l.session
  let sOut := l.session.reverse
  let caps := sOut.localEnd.af.capabilities
  s.isEbgp && !sOut.additionalPaths && sOut.advertiseInactive &&
  caps.allowRemoteAsOut == .always && caps.sendCommunity &&
  sOut.localEnd.peer.generatedRoutes.isEmpty &&
  (match linkOutcome N S i l with
    | some (false, _) => true
    | some (true, pres) => tk == ti + 1 && sameClass pres (classOf S (ti != 2)) &&
      (match N.routers[i]? with
        | some r => resolvesB r sOut.localIp
        | none => false) &&
      asAllowed ti sOut.localAs && !asAllowed tk s.localAs && s.localAs != sOut.localAs
    | none => false)

/-- The checks on the session with a WAN router of core `r`. -/
def wanCheck (S : List Nat) (r : Router) (e : Ip × Bgp.Session) : Bool :=
  resolvesB r e.1 && !(e.2.localAs < 4200000000) &&
  match e.2.localEnd.af.importPolicy.bind r.config.routingPolicies.find? with
  | some pol =>
    match absPolicy r.config (oracle r.config (wanClass S)) pol with
    | some (true, ws) => sameClass (after (wanClass S) ws) (classOf S false)
    | _ => false
  | none => false

/-- The checks on router `i`. -/
def routerCheck (N : Network) (S : List Nat) (i : Nat) (r : Router) : Bool :=
  let t := tierOf N i
  t ≤ 2 && r.index == i && fwdRouterB r && !Policy.useOutputAttributesFor r.config &&
  (match r.bgp with
    | some p => p.aggregates.isEmpty
    | none => false) &&
  r.announcements.isEmpty && r.isis.isNone && r.conditionalStatics.isEmpty &&
  r.vrf.generatedRoutes.isEmpty &&
  r.base.all (fun b => fabricBlocks.any (·.containsPrefix b.network)) &&
  r.bgpLinks.all (linkCheck N S i) &&
  (if t == 2 then r.externalPeers.all (wanCheck S r) else r.externalPeers.isEmpty) &&
  (if t == 1 then r.bgpLinks.any fun l => tierOf N l.sender == 2 && crosses N S i l
   else if t == 0 then r.bgpLinks.any fun l => tierOf N l.sender == 1 && crosses N S i l
   else true)

def netCheckS (N : Network) (S : List Nat) : Bool :=
  N.routers.zipIdx.all fun (r, i) => routerCheck N S i r

/-- The tenant sets of the property: one or two tenants out of 8. -/
def allS : List (List Nat) :=
  ((List.range 8).map fun a => [a + 1]) ++
  ((List.range 8).flatMap fun a => (List.range 8).map fun b => [a + 1, b + 1])

def netCheck (N : Network) : Bool :=
  AclOk.Model.stepCheck' N && allS.all (netCheckS N)

end FatTreeProof
