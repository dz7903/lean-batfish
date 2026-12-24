import experiments.fattree.runs.trial.Graph

/-!
# Facts about the structure of the network, checked by computation

None of them mentions a route of the BGP links: indices, adjacencies, sessions, hostnames, the
prefixes of the routes the configurations themselves give (connected and local routes,
statics, aggregates), and whether imports from the WAN reject the destination's network
(`rejectsNet`, a check on the configuration alone).
-/

namespace FatTree.Open.K4.Trial

open LeanBatfish LeanBatfish.Model LeanBatfish.Staged

theorem index_eq : ∀ v : Fin n, network.routers[v].index = v.val := by native_decide

theorem sender_lt : ∀ v : Fin n, ∀ l ∈ network.routers[v].bgpLinks, l.sender < n := by
  have : (List.finRange n).all (fun v => network.routers[v].bgpLinks.all (·.sender < n)) = true := by
    native_decide
  intro v l hl
  have h1 := List.all_eq_true.mp this v (List.mem_finRange v)
  simpa using Array.all_eq_true'.mp h1 l hl


theorem stepCheck_ok : network.stepCheck = true := by native_decide

theorem uniqueHosts : ∀ v : Fin n, v.val < snapshot.configs.size ∧
    uniqueHost snapshot snapshot.configs[v.val]!.hostname = true ∧
    network.routers[v].config.hostname = snapshot.configs[v.val]!.hostname := by
  native_decide

theorem config_eq (v : Fin n) : network.routers[v].config = configAt snapshot v := by
  obtain ⟨hlt, hu, hn⟩ := uniqueHosts v
  have hc : network.routers[v].config ∈ snapshot.configs := config_mem_of_ofSnapshot snapshot v
  rw [configAt_eq, getElem!_pos snapshot.configs v.val hlt] at *
  exact config_eq_of_hostname snapshot hc hlt hu hn


theorem size_eq : n = 20 := by native_decide

/-- `edge0_0`. -/
def i12 : Fin n := ⟨12, by rw [size_eq]; decide⟩


/-! ## Per router, the checks that mention no route of the BGP links -/

theorem base_ok : ∀ v : Fin n, network.routers[v].base.all
    (fun y => !blk y.network || (v.val == 12 && y.bgp.isNone && !y.generated)) = true := by
  native_decide
theorem statics_ok : ∀ v : Fin n,
    network.routers[v].conditionalStatics.all (outsideB blk ·.network) = true := by native_decide
theorem gen_ok : ∀ v : Fin n,
    network.routers[v].vrf.generatedRoutes.all (outsideB blk ·.network) = true := by native_decide
theorem ospfLocal_ok : ∀ v : Fin n,
    network.routers[v].ospfLocal.all (outsideB blk ·.network) = true := by native_decide
theorem isis1_ok : ∀ v : Fin n,
    network.routers[v].isisLocal1.all (outsideB blk ·.network) = true := by native_decide
theorem isis2_ok : ∀ v : Fin n,
    network.routers[v].isisLocal2.all (outsideB blk ·.network) = true := by native_decide
theorem ann_ok : ∀ v : Fin n,
    network.routers[v].announcements.all (outsideB blk ·.network) = true := by native_decide
theorem ospf_none' : ∀ v : Fin n, network.routers[v].ospf.isNone = true := by native_decide
theorem isis_none' : ∀ v : Fin n, network.routers[v].isis.isNone = true := by native_decide
theorem ospfLinks_empty' : ∀ v : Fin n, network.routers[v].ospfLinks.isEmpty = true := by
  native_decide
theorem isisLinks_empty' : ∀ v : Fin n, network.routers[v].isisLinks.isEmpty = true := by
  native_decide
theorem ext_ok : ∀ v : Fin n,
    network.routers[v].externalPeers.all (fun e => rejectsNet FatTree.dst network.routers[v].config e.2)
      = true := by native_decide
theorem links_ok : ∀ v : Fin n, network.routers[v].bgpLinks.all (fun l =>
    !l.session.reverse.additionalPaths && l.session.reverse.advertiseInactive &&
    l.session.reverse.localEnd.peer.generatedRoutes.all (outsideB blk ·.network)) = true := by
  native_decide
theorem export_ok : ∀ v : Fin n, network.routers[v].config.exportBgpFromBgpRib = true := by
  native_decide
theorem bgp_ok : ∀ v : Fin n, (match network.routers[v].bgp with
    | some p => p.aggregates.all (outsideB blk ·.network) && p.independentNetworkPolicy.isNone
    | none => false) = true := by native_decide

theorem ospf_none (v : Fin n) : network.routers[v].ospf = none := by
  simpa using ospf_none' v
theorem isis_none (v : Fin n) : network.routers[v].isis = none := by
  simpa using isis_none' v
theorem ospfLinks_empty (v : Fin n) : network.routers[v].ospfLinks = #[] := by
  simpa using ospfLinks_empty' v
theorem isisLinks_empty (v : Fin n) : network.routers[v].isisLinks = #[] := by
  simpa using isisLinks_empty' v

theorem bgp_some (v : Fin n) : ∃ p, network.routers[v].bgp = some p ∧
    p.aggregates.all (outsideB blk ·.network) = true := by
  have := bgp_ok v
  split at this
  · rename_i p hp
    simp only [Bool.and_eq_true] at this
    exact ⟨p, hp, this.1⟩
  · cases this

end FatTree.Open.K4.Trial
