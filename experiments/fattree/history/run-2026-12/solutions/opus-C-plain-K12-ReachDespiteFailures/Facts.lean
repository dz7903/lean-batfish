import experiments.fattree.runs.trial.Defs

/-!
# Facts about the topology and the configurations, by computation

None of these mentions a route that BGP carries: they are about sessions, addresses, the
configured connected routes and the settings of the processes.
-/

namespace FatTree.Plain.K12.Sol

open LeanBatfish LeanBatfish.Model

/-- `edge0_0`, the origin. -/
def e00 : Nat := 108

/-- Is the network of `p` outside the destination. -/
def outside (p : Prefix) : Bool := p != FatTree.dst

/-- A connected route of the router that makes address `ip` resolvable. -/
def coversB (b : Route) (ip : Ip) : Bool :=
  b.protocol == .connected && b.admin == 0 && b.metric == 0 && !b.nonRouting &&
    !b.nonForwarding && b.network == Prefix.make ip b.network.len

/-- What is checked of each router. -/
def routerFacts (i : Nat) (r : Router) : Bool :=
  r.index == i &&
  r.conditionalStatics.isEmpty && r.vrf.generatedRoutes.isEmpty && r.ospfLocal.isEmpty &&
  r.isisLocal1.isEmpty && r.isisLocal2.isEmpty && r.ospf.isNone && r.isis.isNone &&
  r.ospfLinks.isEmpty && r.isisLinks.isEmpty && r.announcements.isEmpty &&
  r.externalPeers.isEmpty && r.addPathSessions.isEmpty &&
  r.config.exportBgpFromBgpRib && !r.config.generateBgpAggregatesFromMainRib &&
  (match r.bgp with
    | some p => !(Bgp.ribSettings p).multipath && p.aggregates.isEmpty &&
        p.independentNetworkPolicy.isNone
    | none => false) &&
  -- the base routes in the destination: only the origin's connected route
  r.base.all (fun b => outside b.network ||
    (i == e00 && b.bgp.isNone && !b.generated && !b.nonRouting && b.admin == 0)) &&
  (i == e00 → r.base.any (fun b => b.network == FatTree.dst && b.bgp.isNone && !b.generated &&
    !b.nonRouting && b.admin == 0 && b.metric == 0 && b.protocol == .connected)) &&
  r.bgpLinks.all (fun l =>
    decide (l.sender < network.size) && l.sender != i &&
    (network.routers[l.sender]!).bgp.isSome &&
    !l.session.reverse.additionalPaths && l.session.reverse.advertiseInactive &&
    l.session.reverse.localEnd.peer.generatedRoutes.isEmpty &&
    r.base.any (coversB · l.session.remoteIp) &&
    r.bgpLinks.all (fun l' => l'.session.remoteIp != l.session.remoteIp || l'.sender == l.sender))

def allFacts : Bool :=
  network.stepCheck && (network.routers[e00]!).config.hostname == "edge0_0" &&
  (List.range network.size).all fun i => routerFacts i network.routers[i]!

theorem allFacts_ok : allFacts = true := by native_decide

end FatTree.Plain.K12.Sol

namespace FatTree.Plain.K12.Sol

open LeanBatfish LeanBatfish.Model

set_option maxRecDepth 100000

theorem facts (i : Fin network.size) : routerFacts i.val network.routers[i.val]! = true := by
  have h := allFacts_ok
  unfold allFacts at h
  rw [Bool.and_eq_true, Bool.and_eq_true] at h
  exact List.all_eq_true.mp h.2 i.val (List.mem_range.mpr i.isLt)

theorem getElem_fin {N : Network} (i : Fin N.size) : N.routers[i] = N.routers[i.val]! :=
  (getElem!_pos N.routers i.val i.isLt).symm

theorem link_ne {i j : Fin network.size} (h : FatTree.Link network i j) : i ≠ j := by
  obtain ⟨l, hl, hs⟩ := h
  have hf := facts i
  rw [← getElem_fin] at hf
  unfold routerFacts at hf
  simp only [Bool.and_eq_true, Array.all_eq_true'] at hf
  have := hf.2 l hl
  simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at this
  intro hij
  subst hij
  exact this.1.1.1.1.1.1.2 hs

end FatTree.Plain.K12.Sol

namespace FatTree.Plain.K12.Sol

/-- Only the origin is at distance 0. -/
theorem dist_zero_ok :
    ((List.range network.size).all fun i => dist i != 0 || i == e00) = true := by native_decide

theorem dist_e00 : dist e00 = 0 := by native_decide

theorem e00_lt : e00 < network.size := by native_decide

theorem eq_e00_of_dist {i : Nat} (hi : i < network.size) (h : dist i = 0) : i = e00 := by
  have := List.all_eq_true.mp dist_zero_ok i (List.mem_range.mpr hi)
  simp only [Bool.or_eq_true, bne_iff_ne, ne_eq, beq_iff_eq] at this
  exact this.resolve_left (by simpa using h)

end FatTree.Plain.K12.Sol
