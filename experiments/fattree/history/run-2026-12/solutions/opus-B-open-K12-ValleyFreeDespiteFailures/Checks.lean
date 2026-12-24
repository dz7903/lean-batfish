import experiments.fattree.runs.trial.Defs
import experiments.fattree.runs.trial.Wan

/-!
# Facts about the network, checked by evaluation

Each fact is a Boolean check on the network and the data of `Defs.lean`, settled by
`native_decide`.
-/

namespace FatTree.Open.K12.VF

open LeanBatfish LeanBatfish.Model LeanBatfish.Theory IndexedCBGraph

/-- The configuration of a router, as the proofs need it: BGP without multipath, no aggregates,
announcements, conditional statics, generated routes, OSPF or IS-IS; BGP exports from its RIB;
no add-path. -/
def cfgOkB (r : Router) : Bool :=
  (match r.bgp with
    | some p => !(Bgp.ribSettings p).multipath && p.aggregates.isEmpty
    | none => false) &&
  r.config.exportBgpFromBgpRib && r.announcements.isEmpty && r.conditionalStatics.isEmpty &&
  r.vrf.generatedRoutes.isEmpty && r.ospf.isNone && r.isis.isNone && r.addPathSessions.isEmpty

/-- What router `i` may hold for the destination. -/
def uOkB (i : Fin network.size) : Bool :=
  (U i.val).all fun x => !blk x.network ||
    (valleyB i x && if (K i.val).isEmpty then !x.nonRouting && isBgpProto x
      else ((K i.val).contains x || x.nonRouting) &&
        (!isBgpProto x || x.bgp.map (·.receivedFrom) == some .self))

/-- The base routes for the destination are the only base routes for their networks, and the
next hops of `NH` are covered by base routes. -/
def baseOkB (i : Fin network.size) : Bool :=
  (K i.val).all (fun c => !c.nonRouting && (rt network i).base.all fun y =>
    y.network != c.network || y == c) &&
  (NH i.val).all fun nh => (rt network i).base.any fun cr =>
    !cr.nonRouting && cr.network == Prefix.make nh cr.network.len

/-- The base routes for the destination are redistributed into BGP. -/
def origOkB (i : Fin network.size) : Bool :=
  (K i.val).all fun c => match (rt network i).bgp with
    | some p => (bgpOrigination (rt network i).config p).any fun (name, mech) =>
      match name.bind (rt network i).config.routingPolicies.find? with
      | some pol => match Bgp.redistribute (rt network i).config p pol mech c with
        | .ok (some y) => blk y.network
        | _ => false
      | none => false
    | none => false

def routerOkB (i : Fin network.size) : Bool :=
  (rt network i).index == i.val &&
  network.blockRouterCheck blk U menu (rt network i) &&
  fwdRouterB (rt network i) && cfgOkB (rt network i) &&
  (rt network i).externalPeers.all (fun e => importRejectsB (rt network i).config e.2 FatTree.dst) &&
  (rt network i).bgpLinks.all (fun l => l.sender != i.val && l.sender < network.size) &&
  uOkB i && baseOkB i && origOkB i

theorem step_check : network.stepCheck = true := by native_decide

theorem routers_check : ∀ i : Fin network.size, routerOkB i = true := by native_decide

theorem e00_lt : e00 < network.size := by native_decide

theorem e00_K : (K e00).isEmpty = false := by native_decide

theorem edges_check :
    ∀ e ∈ edgesL, edgeOkB e.src.val e.dst.val && (K e.dst.val).isEmpty = true := by native_decide

theorem chains_check :
    ∀ f ∈ targets, chainsOk rootsL edgesL 5 f.1 f.2 (cert f) = true := by native_decide

end FatTree.Open.K12.VF
