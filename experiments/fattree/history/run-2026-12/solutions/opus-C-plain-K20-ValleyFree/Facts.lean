import experiments.fattree.runs.trial.Defs

/-!
# Facts about the topology and the configurations, by computation

None of these mentions a route a router may hold: they are about the routers, their sessions,
their configured (connected) routes and their roles.
-/

namespace FatTree.Plain.K20.Sol

open LeanBatfish LeanBatfish.Model LeanBatfish.Smt LeanBatfish.Staged

/-- The checks on one router. -/
def fIndex (i : Nat) (r : Router) : Bool := r.index == i
def fNoIgp (r : Router) : Bool :=
  r.ospf.isNone && r.isis.isNone && r.ospfLinks.isEmpty && r.isisLinks.isEmpty &&
  r.ospfLocal.isEmpty && r.isisLocal1.isEmpty && r.isisLocal2.isEmpty
def fNoExt (r : Router) : Bool :=
  r.externalPeers.isEmpty && r.announcements.isEmpty && r.addPathSessions.isEmpty &&
  r.conditionalStatics.isEmpty && r.vrf.generatedRoutes.isEmpty
def fCfg (r : Router) : Bool :=
  r.config.exportBgpFromBgpRib && !Policy.useOutputAttributesFor r.config
def fBgp (r : Router) : Bool :=
  match r.bgp with
  | some p => p.aggregates.isEmpty && !(Bgp.ribSettings p).multipath
  | none => false
def fLink (i : Nat) (r : Router) (l : BgpLink) : Bool :=
  decide (l.sender < network.size) && l.sender != i &&
    !l.session.reverse.additionalPaths && l.session.reverse.localEnd.peer.generatedRoutes.isEmpty &&
    r.base.any (fun y => !y.nonRouting &&
      y.network == Prefix.make l.session.remoteIp ⟨31, by decide⟩) &&
    r.bgpLinks.all (fun l' => l.session.remoteIp != l'.session.remoteIp || l.sender == l'.sender)
def fBase (i : Nat) (r : Router) : Bool :=
  r.base.all (fun y => y.network != FatTree.dst ||
    (i == 300 && y.bgp.isNone && y.protocol == .connected && !y.generated && !y.nonRouting)) &&
  (i != 300 || r.base.any (fun y => y.network == FatTree.dst))
def fRole (i : Nat) : Bool := (roleOf i == .e00) == (i == 300)

def routerFacts (i : Nat) (r : Router) : Bool :=
  fIndex i r && fNoIgp r && fNoExt r && fCfg r && fBgp r && r.bgpLinks.all (fLink i r) &&
    fBase i r && fRole i
theorem routerFacts_all :
    (List.range network.size).all (fun i => routerFacts i (network.routers[i]!)) = true := by
  native_decide

theorem stepCheck_ok : network.stepCheck = true := by native_decide

theorem fwd_ok : network.routers.all fwdRouterB = true := by native_decide

/-- The redistribution of `edge0_0`. -/
theorem red300 :
    ((network.routers[300]!).bgp.map fun p =>
      p.redistributionPolicy == some "~BGP_REDISTRIBUTION_POLICY:default~" &&
        p.independentNetworkPolicy.isNone) = some true := by
  native_decide

/-- The edge routers have the roles of edge routers. -/
theorem edge_roles : (List.finRange network.size).all (fun i =>
    FatTree.tier (FatTree.hostOf network i) != some 0 || roleOf i.val == .e00 || roleOf i.val == .e0 ||
      roleOf i.val == .eP) = true := by
  native_decide

theorem host300 : FatTree.tier (FatTree.hostOf network ⟨300, by native_decide⟩) = some 0 := by
  native_decide

theorem tier_origin : FatTree.tierOfAs network 4200000200 = some 0 := by native_decide
theorem tier_a0 : ∀ i < 10, FatTree.tierOfAs network (4200000100 + i) = some 1 := by
  native_decide
theorem tier_core : ∀ c < 100, FatTree.tierOfAs network (4200100000 + c) = some 2 := by
  native_decide
theorem tier_aP : ∀ p < 20, ∀ i < 10,
    FatTree.tierOfAs network (4200000100 + 1000 * p + i) = some 1 := by
  native_decide

end FatTree.Plain.K20.Sol

namespace FatTree.Plain.K20.Sol
open LeanBatfish LeanBatfish.Model


end FatTree.Plain.K20.Sol

namespace FatTree.Plain.K20.Sol
open LeanBatfish LeanBatfish.Model

/-- The network, as a constant that elaboration does not unfold. -/
@[irreducible] def net : Network := network

theorem net_eq : net = network := by unfold net; rfl

theorem facts (v : Fin net.size) : routerFacts v.val net.routers[v] = true := by
  have hv : v.val < network.size := by rw [← net_eq]; exact v.isLt
  have h := List.all_eq_true.mp routerFacts_all v.val (List.mem_range.mpr hv)
  rw [← net_eq, getElem!_pos net.routers v.val v.isLt] at h
  exact h

theorem facts_and (v : Fin net.size) :
    fIndex v.val net.routers[v] = true ∧ fNoIgp net.routers[v] = true ∧
    fNoExt net.routers[v] = true ∧ fCfg net.routers[v] = true ∧
    fBgp net.routers[v] = true ∧
    (∀ l ∈ net.routers[v].bgpLinks, fLink v.val net.routers[v] l = true) ∧
    fBase v.val net.routers[v] = true ∧ fRole v.val = true := by
  have h := facts v
  simp only [routerFacts, Bool.and_eq_true, Array.all_eq_true'] at h
  exact ⟨h.1.1.1.1.1.1.1, h.1.1.1.1.1.1.2, h.1.1.1.1.1.2, h.1.1.1.1.2, h.1.1.1.2, h.1.1.2,
    h.1.2, h.2⟩

end FatTree.Plain.K20.Sol
