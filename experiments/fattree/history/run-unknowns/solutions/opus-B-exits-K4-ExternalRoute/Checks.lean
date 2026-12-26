import experiments.fattree.runs.trial.Graph
import experiments.fattree.runs.trial.Sound
import experiments.fattree.runs.trial.Comm

/-!
# Checks on the network, by computation

The facts about the configurations the proof needs, as Boolean checks that `native_decide`
evaluates. Policies are run on the abstract routes of `Abs`: the communities tracked are the
fabric's marks, `NO_EXPORT`, `NO_ADVERTISE` and the tenants', and a route is abstracted by which
of them it carries.
-/

namespace FatTree.Exits.K4

open LeanBatfish LeanBatfish.Model FatTree.Abs

/-- The tenants' communities. -/
def tenantTags : List Community := (List.range 8).map fun t => tenantTag (t + 1)

/-- The tracked communities. -/
def T : List Community := [downTag, externalTag, Bgp.noExport, Bgp.noAdvertise] ++ tenantTags

/-- All sublists. -/
def subs {α : Type} : List α → List (List α)
  | [] => [[]]
  | x :: xs => (subs xs) ++ (subs xs).map (x :: ·)

/-- The tracked communities of a set. -/
def bitsOf (C : CommunitySet) : List Community := T.filter (C.contains ·)

/-- The tracked communities after the policy set `L` (if any). -/
def plus (P : List Community) : Option (Array Community) → List Community
  | none => P
  | some L => T.filter fun c => P.contains c || L.contains c

/-- What the tracked communities of a route for `p` at a router of tier `t` satisfy. -/
def goodBits (t : Option Nat) (P : List Community) : Bool :=
  P.contains externalTag && !P.contains Bgp.noExport && !P.contains Bgp.noAdvertise &&
    (t == some 2 || P.contains downTag)

/-- The tenants are the same. -/
def sameTenants (P Q : List Community) : Bool := tenantTags.all fun c => P.contains c == Q.contains c

/-- What an announcement in order carries. -/
def wanBits (P : List Community) : Bool :=
  !P.contains externalTag && !P.contains downTag && !P.contains Bgp.noExport &&
    !P.contains Bgp.noAdvertise

def absIn (c : Configuration) (P : List Community) (named : List (String × Bool) := []) : AIn :=
  { config := c, tracked := T, present := P, proto := none, named }

/-- The export policy of `s` at `k` and the import policy of `l` at `r`, run on a route with the
tracked communities `P`: whether both accept, and the tracked communities of the result. -/
def transfer (k r : Router) (l : BgpLink) (P : List Community) : Option (Bool × List Community) := do
  let s := l.session.reverse
  let pe ← k.config.routingPolicies.find? s.localEnd.af.exportPolicy
  let pi ← l.session.localEnd.af.importPolicy.bind r.config.routingPolicies.find?
  let (acc1, L1) ← absProcess (absIn k.config P) pe
  let P' := plus P L1
  let (acc2, L2) ← absProcess (absIn r.config P') pi
  return (acc1 && acc2, plus P' L2)

/-- Links into a core, and from an edge router to an aggregation router, take no route that
went down. -/
def mustReject (tk tv : Option Nat) : Bool := tv == some 2 || (tv == some 1 && tk == some 0)

/-- The policies on the link `l` into router `v` keep routes for `p` good. -/
def linkSafe (v : Fin network.size) (l : BgpLink) : Bool :=
  match network.routers[l.sender]? with
  | none => false
  | some k =>
    let tk := tier k.config.hostname
    let tv := tierOf v
    (subs T).all fun P => !goodBits tk P ||
      match transfer k network.routers[v] l P with
      | none => false
      | some (acc, Q) => !acc || (!mustReject tk tv && goodBits tv Q && sameTenants P Q)

/-- The WAN import policies of core `v` keep announcements good. -/
def wanSafe (v : Fin network.size) : Bool :=
  network.routers[v].externalPeers.all fun e =>
    match e.2.localEnd.af.importPolicy.bind network.routers[v].config.routingPolicies.find? with
    | none => false
    | some pi => (subs T).all fun P => !wanBits P || [true, false].all fun fab =>
      match absProcess (absIn network.routers[v].config P [("FABRIC", fab)]) pi with
      | none => false
      | some (acc, L) => (!acc || (goodBits (some 2) (plus P L) && sameTenants P (plus P L))) &&
          (fab || !(tenantTags.any P.contains) || acc)

/-- The policies on the link from `k` to `v` take every good route for `p`. -/
def linkLive (k v : Fin network.size) : Bool :=
  network.routers[v].bgpLinks.any fun l => l.sender == k.val &&
    (subs T).all fun P => !goodBits (tierOf k) P ||
      match transfer network.routers[k] network.routers[v] l P with
      | some (acc, _) => acc
      | none => false

/-- A connected route of router `r` covers `ip`. -/
def covered (r : Router) (ip : Ip) : Bool :=
  r.base.any fun b => !b.nonRouting && b.network == Prefix.make ip b.network.len

/-- The sessions of router `v` with routers of the network. -/
def linkStruct (v : Fin network.size) (l : BgpLink) : Bool :=
  let s := l.session.reverse
  let tk := (network.routers[l.sender]?.map (tier ·.config.hostname)).getD none
  decide (l.sender < network.size) && l.session.isEbgp && !s.additionalPaths && s.advertiseInactive &&
    s.localEnd.peer.generatedRoutes.isEmpty && s.localEnd.af.capabilities.sendCommunity &&
    s.localEnd.af.capabilities.allowRemoteAsOut == .always &&
    l.session.remoteAs != l.session.localAs && decide (4200000000 ≤ l.session.localAs) &&
    (tk != some 2 || decide (4200100000 ≤ l.session.remoteAs)) &&
    (tk != some 1 || tierOf v != some 0 || decide (l.session.localAs < 4200100000)) &&
    (tierOf v != some 1 || tk == some 2 || tk == some 0) &&
    covered network.routers[v] l.session.remoteIp

/-- The checks on router `v`. -/
def routerOk (v : Fin network.size) : Bool :=
  let r := network.routers[v]
  r.index == v.val && fwdRouterB r && r.ospf.isNone && r.isis.isNone &&
    r.conditionalStatics.isEmpty && r.vrf.generatedRoutes.isEmpty && r.announcements.isEmpty &&
    r.config.exportBgpFromBgpRib && !Policy.useOutputAttributesFor r.config &&
    (match r.bgp with | some p => p.aggregates.isEmpty | none => false) &&
    r.base.all (fun b => fabricBlocks.any (·.containsPrefix b.network)) &&
    (r.externalPeers.isEmpty || tierOf v == some 2) &&
    r.externalPeers.all (fun e => e.2.isEbgp && decide (4200000000 ≤ e.2.localAs) && covered r e.1) &&
    r.bgpLinks.all (linkStruct v) && r.bgpLinks.all (linkSafe v) && wanSafe v

theorem routers_ok : (List.finRange network.size).all routerOk = true := by native_decide

theorem edges_live : cbEdges.all (fun e => linkLive e.src e.dst &&
    (tierOf e.src == some 2 || (tierOf e.src == some 1 && tierOf e.dst == some 0))) = true := by
  native_decide



end FatTree.Exits.K4
