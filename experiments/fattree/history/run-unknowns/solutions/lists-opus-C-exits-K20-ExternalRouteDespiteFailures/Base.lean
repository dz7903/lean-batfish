import experiments.fattree.runs.trial.Defs

/-!
# Facts about the network's structure

Checked by computation (`native_decide`): the topology, the configurations' literals, which
router has which configuration. None of them mentions a route of the routing system; the base
routes of a router are the connected and local routes of its configured interfaces.
-/

namespace FatTree.Exits.K20.Trial

open LeanBatfish LeanBatfish.Model LeanBatfish.Staged

set_option maxRecDepth 100000
theorem network_def : network = Network.ofSnapshot snapshot := rfl

theorem mem_of_def {s : Snapshot} {N : Network} (hN : N = Network.ofSnapshot s) (i : Fin N.size) :
    N.routers[i].config ∈ s.configs := by
  subst hN; exact config_mem_of_ofSnapshot s i

attribute [local irreducible] FatTree.Exits.K20.network FatTree.Exits.K20.snapshot

theorem size_eq : network.size = 500 := by native_decide

theorem lt500 (i : Fin network.size) : i.val < 500 := lt_of_lt_of_eq i.isLt size_eq

/-- A fact about every router, checked by computation. -/
def allR (f : Nat → Router → Bool) : Bool :=
  (List.range 500).all fun i => f i network.routers[i]!

theorem getElem!_fin (i : Fin network.size) : network.routers[i.val]! = network.routers[i] := by
  simp

theorem of_allR {f : Nat → Router → Bool} (h : allR f = true) (i : Fin network.size) :
    f i.val network.routers[i] = true := by
  have := List.all_eq_true.mp h i.val (List.mem_range.mpr (lt500 i))
  rwa [getElem!_fin] at this

theorem stepCheck_ok : network.stepCheck = true := by native_decide

theorem snap_size : snapshot.configs.size = 500 := by native_decide

theorem host_ok : allR (fun i r => r.config.hostname == (snapshot.configs[i]!).hostname &&
    uniqueHost snapshot (snapshot.configs[i]!).hostname) = true := by native_decide

/-- Router `i` has the snapshot's configuration `i`. -/
theorem config_eq (i : Fin network.size) : network.routers[i].config = configAt snapshot i.val := by
  have h := of_allR host_ok i
  have hlt : i.val < snapshot.configs.size := by rw [snap_size]; exact lt500 i
  simp only [Bool.and_eq_true, beq_iff_eq, getElem!_pos snapshot.configs i.val hlt] at h
  rw [configAt_eq, getElem!_pos snapshot.configs i.val hlt]
  have hmem : network.routers[i].config ∈ snapshot.configs := mem_of_def network_def i
  exact config_eq_of_hostname snapshot hmem hlt h.2 h.1

theorem index_ok : allR (fun i r => r.index == i) = true := by native_decide

theorem index_eq (i : Fin network.size) : network.routers[i].index = i.val := by
  simpa using of_allR index_ok i

theorem empties_ok : allR (fun _ r => r.conditionalStatics.isEmpty && r.vrf.generatedRoutes.isEmpty &&
    r.ospfLocal.isEmpty && r.isisLocal1.isEmpty && r.isisLocal2.isEmpty && r.ospf.isNone &&
    r.isis.isNone && r.announcements.isEmpty && r.ospfLinks.isEmpty && r.isisLinks.isEmpty &&
    r.addPathSessions.isEmpty && fwdRouterB r) = true := by native_decide

theorem bgp_ok : allR (fun _ r => match r.bgp with
    | some p => p.aggregates.isEmpty && !(Bgp.ribSettings p).multipath
    | none => false) = true := by native_decide

theorem base_ok : allR (fun _ r => r.base.all (fun y => fabricBlocks.any (·.containsPrefix y.network)))
    = true := by native_decide

theorem links_ok : allR (fun i r => r.bgpLinks.all (fun l => decide (l.sender < 500) && l.sender != i &&
    !l.session.reverse.additionalPaths && l.session.reverse.localEnd.peer.generatedRoutes.isEmpty &&
    (role l.sender != 2 || role i == 1))) = true := by native_decide

theorem resolve_ok : allR (fun _ r => r.bgpLinks.all (fun l => r.base.any fun y => !y.nonRouting &&
    !y.nonForwarding && y.network == Prefix.make l.session.remoteIp y.network.len) &&
    r.externalPeers.all (fun e => r.base.any fun y => !y.nonRouting && !y.nonForwarding &&
      y.network == Prefix.make e.1 y.network.len)) = true := by native_decide

theorem peers_ok : allR (fun i r => role i == 2 || r.externalPeers.isEmpty) = true := by native_decide

theorem tier_ok : allR (fun i r => ((FatTree.tier r.config.hostname == some 0) == decide (300 ≤ i)) &&
    ((FatTree.tier r.config.hostname == some 2) == decide (200 ≤ i ∧ i < 300))) = true := by
  native_decide

end FatTree.Exits.K20.Trial
