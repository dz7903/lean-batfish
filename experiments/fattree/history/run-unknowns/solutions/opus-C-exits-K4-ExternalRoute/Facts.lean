import experiments.fattree.runs.trial.Dispatch
import experiments.fattree.runs.trial.Wan
import experiments.fattree.runs.trial.StepOk2

/-!
# Facts about the network that mention no route

Checked by evaluation (`native_decide`): the topology, the configuration literals, the routers'
processes, their connected routes. And general lemmas about tables.
-/

namespace FatTree.Exits.K4.Trial

open LeanBatfish LeanBatfish.Model LeanBatfish.Smt Std.WP

theorem size_eq : network.size = 20 := by native_decide

theorem configs_size : snapshot.configs.size = 20 := by native_decide

theorem routers_get (v : Fin network.size) : network.routers[v.val]! = network.routers[v] := by
  simp [getElem!_pos, v.isLt]

theorem f_idx : ∀ i : Fin network.size, network.routers[i].index = i.val := by native_decide
theorem f_statics : ∀ i : Fin network.size, network.routers[i].conditionalStatics.isEmpty = true := by native_decide
theorem f_gen : ∀ i : Fin network.size, network.routers[i].vrf.generatedRoutes.isEmpty = true := by native_decide
theorem f_ospfLocal : ∀ i : Fin network.size, network.routers[i].ospfLocal.isEmpty = true := by native_decide
theorem f_isisLocal1 : ∀ i : Fin network.size, network.routers[i].isisLocal1.isEmpty = true := by native_decide
theorem f_isisLocal2 : ∀ i : Fin network.size, network.routers[i].isisLocal2.isEmpty = true := by native_decide
theorem f_ospf : ∀ i : Fin network.size, network.routers[i].ospf.isNone = true := by native_decide
theorem f_isis : ∀ i : Fin network.size, network.routers[i].isis.isNone = true := by native_decide
theorem f_ospfLinks : ∀ i : Fin network.size, network.routers[i].ospfLinks.isEmpty = true := by native_decide
theorem f_isisLinks : ∀ i : Fin network.size, network.routers[i].isisLinks.isEmpty = true := by native_decide
theorem f_ann : ∀ i : Fin network.size, network.routers[i].announcements.isEmpty = true := by native_decide
theorem f_bgp : ∀ i : Fin network.size, (match network.routers[i].bgp with
    | some p => p.aggregates.isEmpty && !(Bgp.ribSettings p).multipath
    | none => false) = true := by native_decide
theorem f_links : ∀ i : Fin network.size, network.routers[i].bgpLinks.all (fun l =>
    decide (l.sender < network.size) && !l.session.reverse.additionalPaths &&
    l.session.reverse.localEnd.peer.generatedRoutes.isEmpty) = true := by native_decide
theorem f_base : ∀ i : Fin network.size,
    network.routers[i].base.all (fun y => fabricBlocks.any (·.containsPrefix y.network)) = true := by
  native_decide
theorem f_ext : ∀ i : Fin network.size,
    (if 8 ≤ i.val ∧ i.val < 12 then network.routers[i].externalPeers.size = 1
      else network.routers[i].externalPeers.size = 0) := by native_decide
/-- The next hops a router learns routes with resolve through its connected routes. -/
theorem f_conn : ∀ i : Fin network.size,
    ((network.routers[i].bgpLinks.map (·.session.remoteIp)) ++
      network.routers[i].externalPeers.map (·.1)).all (fun nh =>
    network.routers[i].base.any fun c => c.network == Prefix.make nh ⟨31, by decide⟩ &&
      !c.nonForwarding && !c.nonRouting && c.admin == 0 && c.metric == 0) = true := by native_decide

theorem routerOk2_ok : ∀ i : Fin network.size, routerOk2B network.routers network.routers[i] = true := by
  native_decide

theorem hostnames : ∀ i : Fin network.size,
    network.routers[i].config.hostname = (snapshot.configs[i.val]!).hostname ∧
    uniqueHost snapshot (snapshot.configs[i.val]!).hostname = true := by
  native_decide

theorem edges_tier : ∀ i : Fin network.size, tier (hostOf network i) = some 0 → 12 ≤ i.val := by
  native_decide

theorem cfg_eq (v : Fin network.size) : network.routers[v].config = cfg v.val := by
  have hj : v.val < snapshot.configs.size := by
    rw [configs_size]; have := v.isLt; have := size_eq; omega
  obtain ⟨hn, hu⟩ := hostnames v
  have hmem := config_mem_of_ofSnapshot snapshot (m := fun _ => true) v
  unfold cfg
  rw [getElem!_pos snapshot.configs v.val hj] at hn hu ⊢
  exact config_eq_of_hostname snapshot hmem hj hu hn

theorem sender_lt {v : Fin network.size} {l : BgpLink} (hl : l ∈ network.routers[v].bgpLinks) :
    l.sender < network.size := by
  have h := f_links v
  simp only [Array.all_eq_true', Bool.and_eq_true, decide_eq_true_eq] at h
  exact (h l hl).1.1

end FatTree.Exits.K4.Trial
