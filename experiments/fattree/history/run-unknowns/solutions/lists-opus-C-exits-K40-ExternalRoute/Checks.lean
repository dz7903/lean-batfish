import experiments.fattree.runs.trial.Wan
import experiments.fattree.spec.Spec

/-!
# Facts about the structure of the network, checked by evaluation

Nothing here mentions a route of the destination: the routers' indices, hostnames and
configurations, which tables and processes are empty, the sessions' flags, the connected
routes of the links, and that each core's WAN import policy is one of the three residual
programs of `Wan`.
-/

namespace FatTree.Exits.K40.Sol

open LeanBatfish LeanBatfish.Model LeanBatfish.Staged FatTree

/-- The addresses router `r` hears its BGP neighbors from: its links and its WAN peers. -/
def nbrIps (r : Router) : List Ip :=
  r.bgpLinks.toList.map (·.session.remoteIp) ++ r.externalPeers.toList.map (·.1)

/-- A connected route of the router's own that resolves `ip`, preferred to every other route. -/
def connFor (r : Router) (ip : Ip) : Bool :=
  r.base.any fun y => y.nonRouting == false && y.nonForwarding == false && y.admin == 0 &&
    y.metric == 0 && y.network == Prefix.make ip y.network.len

/-- The WAN residual programs a session of core `i` may run. -/
def wanOk (i : Nat) (s : Bgp.Session) : Bool :=
  let L := resolveLink none (configAt snapshot i) (configAt snapshot i) s
  (wanTrees.map some).contains L.impPolicy && decide (4200000000 ≤ (ImportInfo.of s).localAs)

def routerCheck (i : Nat) (r : Router) : Bool :=
  r.index == i &&
  decide (i < snapshot.configs.size) &&
  r.config.hostname == (configAt snapshot i).hostname &&
  uniqueHost snapshot (configAt snapshot i).hostname &&
  r.base.all (fun y => fabricBlocks.any (·.containsPrefix y.network)) &&
  r.conditionalStatics.isEmpty && r.vrf.generatedRoutes.isEmpty && r.ospfLocal.isEmpty &&
  r.isisLocal1.isEmpty && r.isisLocal2.isEmpty && r.ospf.isNone && r.isis.isNone &&
  r.announcements.isEmpty &&
  r.bgp.isSome && r.bgp.all (fun p => p.aggregates.isEmpty && !(Bgp.ribSettings p).multipath) &&
  r.bgpLinks.all (fun l => decide (l.sender < network.size) && l.sender != i &&
    tierOf (configAt snapshot l.sender).hostname != tierOf (configAt snapshot i).hostname &&
    !l.session.reverse.additionalPaths &&
    l.session.reverse.localEnd.peer.generatedRoutes.isEmpty) &&
  (nbrIps r).all (connFor r) &&
  (if tierOf (configAt snapshot i).hostname == 2 then
    r.externalPeers.all (fun e => wanOk i e.2) && !r.externalPeers.isEmpty
  else r.externalPeers.isEmpty) &&
  tier (configAt snapshot i).hostname == some (tierOf (configAt snapshot i).hostname)

def structCheck : Bool :=
  network.stepCheck && (List.finRange network.routers.size).all fun i => routerCheck i.val network.routers[i]

theorem structCheck_ok : structCheck = true := by native_decide

end FatTree.Exits.K40.Sol
