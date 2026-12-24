import experiments.fattree.runs.trial.Defs
import experiments.fattree.runs.trial.Lemmas

/-!
# Facts about the network's structure, checked by computation

None of them mentions a route of a run: they are about the topology, the sessions and the
configurations (and the connected routes they define).
-/

namespace FatTree.Irregular.K4.Sol

open LeanBatfish LeanBatfish.Model LeanBatfish.Smt

/-- The block of the proof: the destination's prefix. -/
def block (p : Prefix) : Bool := p == dst

theorem size_eq : network.size = 20 := by native_decide

theorem stepCheck_ok : network.stepCheck = true := by native_decide

theorem index_eq : ∀ v : Fin network.size, network.routers[v].index = v.val := by native_decide

theorem base_ok : ∀ v : Fin network.size, network.routers[v].base.all
    (fun y => outsideB block y.network || (v.val == 12 && y.bgp.isNone && !y.generated)) = true := by
  native_decide

theorem base_zero : ∀ v : Fin network.size, network.routers[v].base.all
    (fun y => !y.nonRouting && y.admin == 0 && y.metric == 0) = true := by native_decide

theorem statics_ok : ∀ v : Fin network.size,
    network.routers[v].conditionalStatics.all (outsideB block ·.network) = true := by native_decide

theorem generated_ok : ∀ v : Fin network.size,
    network.routers[v].vrf.generatedRoutes.all (outsideB block ·.network) = true := by native_decide

theorem ospfLocal_ok : ∀ v : Fin network.size,
    network.routers[v].ospfLocal.all (outsideB block ·.network) = true := by native_decide

theorem isisLocal1_ok : ∀ v : Fin network.size,
    network.routers[v].isisLocal1.all (outsideB block ·.network) = true := by native_decide

theorem isisLocal2_ok : ∀ v : Fin network.size,
    network.routers[v].isisLocal2.all (outsideB block ·.network) = true := by native_decide

theorem ospf_none : ∀ v : Fin network.size, network.routers[v].ospf.isNone = true := by native_decide

theorem isis_none : ∀ v : Fin network.size, network.routers[v].isis.isNone = true := by native_decide

theorem ann_ok : ∀ v : Fin network.size,
    network.routers[v].announcements.all (outsideB block ·.network) = true := by native_decide

theorem aggs_ok : ∀ v : Fin network.size, (match network.routers[v].bgp with
    | some p => p.aggregates.all (outsideB block ·.network)
    | none => false) = true := by native_decide

theorem ext_empty : ∀ v : Fin network.size, network.routers[v].externalPeers.isEmpty = true := by
  native_decide

/-- What the CB-graph needs of a router's sessions. -/
def linkChk (v : Nat) (r : Router) (l : BgpLink) : Bool :=
  l.sender != v && decide (l.sender < network.size) &&
    !l.session.reverse.additionalPaths && l.session.reverse.advertiseInactive &&
    l.session.reverse.localEnd.peer.generatedRoutes.all (outsideB block ·.network) &&
    (!delivers l.sender v || (r.base.any fun c => !c.nonForwarding &&
      c.network == Prefix.make l.session.remoteIp ⟨31, by decide⟩))

theorem links_chk : ∀ v : Fin network.size,
    network.routers[v].bgpLinks.all (linkChk v.val network.routers[v]) = true := by native_decide

/-- What edge0_0 originates: its connected route for `dst`, by the redistribution policy. -/
def originChk (r : Router) : Bool :=
  r.config.hostname == "edge0_0" &&
  r.config.exportBgpFromBgpRib &&
  (match r.bgp with
    | some p => p.redistributionPolicy == some "~BGP_REDISTRIBUTION_POLICY:default~" &&
        p.independentNetworkPolicy.isNone
    | none => false) &&
  r.base.any (fun c => c.network == dst && c.bgp.isNone && !c.generated &&
    c.protocol == .connected)

theorem originChk_ok : ∀ v : Fin network.size, v.val = 12 → originChk network.routers[v] = true := by
  native_decide

theorem hostname_12 : uniqueHost snapshot (snapshot.configs[12]'(by native_decide)).hostname = true ∧
    (snapshot.configs[12]'(by native_decide)).hostname = "edge0_0" := by
  native_decide

/-- Edge routers are the routers whose hostname starts with `edge`. -/
def edgeRouters : List (Fin network.size) :=
  (List.finRange network.size).filter fun i => FatTree.tier (FatTree.hostOf network i) == some 0

end FatTree.Irregular.K4.Sol
