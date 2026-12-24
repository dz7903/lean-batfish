import experiments.fattree.runs.trial.Iface

/-!
# Facts about the network that mention no route

The topology and the configuration literals, checked by `native_decide`, and the bridge from the
routers' configurations to the snapshot's (`cfg_eq`).
-/

namespace FatTree.Open.K4.Sol

open LeanBatfish LeanBatfish.Model LeanBatfish.Staged

theorem size_eq : network.size = 20 := by native_decide

theorem index_eq : ∀ i : Fin network.size, network.routers[i].index = i.val := by native_decide

theorem hosts_ok : ∀ i : Fin network.size, ∃ h : i.val < snapshot.configs.size,
    uniqueHost snapshot snapshot.configs[i.val].hostname = true ∧
    network.routers[i].config.hostname = snapshot.configs[i.val].hostname := by
  native_decide

/-- Router `i`'s configuration is the snapshot's `i`-th. -/
theorem cfg_eq (i : Fin network.size) : network.routers[i].config = configAt snapshot i := by
  obtain ⟨h, hu, hn⟩ := hosts_ok i
  rw [configAt_eq, getElem!_pos snapshot.configs i.val h]
  exact config_eq_of_hostname snapshot (config_mem_of_ofSnapshot snapshot i) h hu hn

theorem cfg_eq' {k : Router} {u : Nat} (h : network.routers[u]? = some k) :
    k.config = configAt snapshot u := by
  obtain ⟨hu, rfl⟩ := Array.getElem?_eq_some_iff.mp h
  exact cfg_eq ⟨u, hu⟩

theorem stepCheck_ok : network.stepCheck = true := by native_decide

theorem fwd_ok : ∀ i : Fin network.size, fwdRouterB network.routers[i] = true := by native_decide

/-- What a router runs and holds besides BGP, and the BGP settings the proof relies on. -/
def structB (r : Router) : Bool :=
  r.conditionalStatics.isEmpty && r.vrf.generatedRoutes.isEmpty && r.ospfLocal.isEmpty &&
  r.isisLocal1.isEmpty && r.isisLocal2.isEmpty && r.ospf.isNone && r.isis.isNone &&
  r.ospfLinks.isEmpty && r.isisLinks.isEmpty && r.announcements.isEmpty &&
  (match r.bgp with
    | some p => p.aggregates.isEmpty && p.redistributionPolicy == some "~BGP_REDISTRIBUTION_POLICY:default~" &&
        p.independentNetworkPolicy.isNone
    | none => false) &&
  r.config.exportBgpFromBgpRib &&
  r.bgpLinks.all (fun l => l.sender < 20 && l.sender != r.index &&
    !l.session.reverse.additionalPaths && l.session.reverse.advertiseInactive &&
    l.session.reverse.localEnd.peer.generatedRoutes.isEmpty) &&
  (if 8 ≤ r.index && r.index < 12 then
    r.externalPeers.all (fun (_, s) => s.localEnd.af.importPolicy == some "FROM-WAN")
   else r.externalPeers.isEmpty) &&
  (if r.index == 12 then
    r.base.all (fun y => y.network != dstP || (y.bgp.isNone && !y.generated &&
      y.protocol == .connected))
   else r.base.all (·.network != dstP))

theorem struct_ok : ∀ i : Fin network.size, structB network.routers[i] = true := by native_decide

def i12 : Fin network.size := ⟨12, by rw [size_eq]; decide⟩

/-- The connected route of `edge0_0` for the destination. -/
theorem base12 : ∃ y ∈ network.routers[i12].base,
    y.network = dstP ∧ y.protocol = .connected ∧ y.bgp = none ∧ y.nonRouting = false := by
  have h : (network.routers[i12].base.any fun y => y.network == dstP &&
      y.protocol == .connected && y.bgp.isNone && !y.nonRouting) = true := by native_decide
  obtain ⟨y, hy, h⟩ := Array.any_eq_true'.mp h
  simp only [Bool.and_eq_true, beq_iff_eq, Option.isNone_iff_eq_none, Bool.not_eq_true'] at h
  exact ⟨y, hy, h.1.1.1, h.1.1.2, h.1.2, h.2⟩

end FatTree.Open.K4.Sol
