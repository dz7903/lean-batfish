import experiments.fattree.runs.trial.Checks
import experiments.fattree.runs.trial.Vcs

/-!
# The facts about each router that the CB-graph uses
-/

namespace FatTree.Plain.K40.Sol

open LeanBatfish LeanBatfish.Model LeanBatfish.Smt LeanBatfish.Staged Std.WP

theorem network_eq : network = Network.ofSnapshot snapshot := rfl

attribute [local irreducible] network snapshot

theorem cfg_mem (i : Fin network.size) : network.routers[i].config ∈ snapshot.configs := by
  have h := @config_mem_of_ofSnapshot snapshot (fun _ => true)
  rw [← network_eq] at h
  exact h i

theorem cfg_eq (i : Fin network.size) : network.routers[i].config = configAt snapshot i.val := by
  have hc := routerChk_of i
  simp only [routerChk, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hc
  have hmem := cfg_mem i
  rw [configAt_eq, getElem!_pos snapshot.configs i.val hc.1.1.1.2]
  rw [getElem!_pos snapshot.configs i.val hc.1.1.1.2] at hc
  exact config_eq_of_hostname snapshot hmem hc.1.1.1.2 hc.1.1.2 hc.1.2

end FatTree.Plain.K40.Sol

namespace FatTree.Plain.K40.Sol

open LeanBatfish LeanBatfish.Model LeanBatfish.Smt LeanBatfish.Staged Std.WP

attribute [local irreducible] network snapshot

section
variable (i : Fin network.size)

theorem f_index : network.routers[i].index = i.val := by
  have hc := routerChk_of i; simp only [routerChk, Bool.and_eq_true, beq_iff_eq] at hc
  exact hc.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1

theorem f_bgp : ∃ p, network.routers[i].bgp = some p ∧ (Bgp.ribSettings p).multipath = false ∧
    p.aggregates.all (outsideB blk ·.network) = true := by
  have hc := routerChk_of i; simp only [routerChk, Bool.and_eq_true] at hc
  have h := hc.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2
  revert h
  cases network.routers[i].bgp with
  | none => simp
  | some p => simp only [Bool.and_eq_true, Bool.not_eq_true']; exact fun h => ⟨p, rfl, h⟩

theorem f_ospf : network.routers[i].ospf = none := by
  have hc := routerChk_of i; simp only [routerChk, Bool.and_eq_true] at hc
  simpa using hc.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2

theorem f_isis : network.routers[i].isis = none := by
  have hc := routerChk_of i; simp only [routerChk, Bool.and_eq_true] at hc
  simpa using hc.1.1.1.1.1.1.1.1.1.1.1.1.1.2

theorem f_ext : network.routers[i].externalPeers = #[] := by
  have hc := routerChk_of i; simp only [routerChk, Bool.and_eq_true] at hc
  simpa using hc.1.1.1.1.1.1.1.1.1.1.1.1.2

theorem f_statics : network.routers[i].conditionalStatics.all (outsideB blk ·.network) = true := by
  have hc := routerChk_of i; simp only [routerChk, Bool.and_eq_true] at hc
  exact hc.1.1.1.1.1.1.1.1.1.1.1.2

theorem f_gen : network.routers[i].vrf.generatedRoutes.all (outsideB blk ·.network) = true := by
  have hc := routerChk_of i; simp only [routerChk, Bool.and_eq_true] at hc
  exact hc.1.1.1.1.1.1.1.1.1.1.2

theorem f_ospfLocal : network.routers[i].ospfLocal.all (outsideB blk ·.network) = true := by
  have hc := routerChk_of i; simp only [routerChk, Bool.and_eq_true] at hc
  exact hc.1.1.1.1.1.1.1.1.1.2

theorem f_isis1 : network.routers[i].isisLocal1.all (outsideB blk ·.network) = true := by
  have hc := routerChk_of i; simp only [routerChk, Bool.and_eq_true] at hc
  exact hc.1.1.1.1.1.1.1.1.2

theorem f_isis2 : network.routers[i].isisLocal2.all (outsideB blk ·.network) = true := by
  have hc := routerChk_of i; simp only [routerChk, Bool.and_eq_true] at hc
  exact hc.1.1.1.1.1.1.1.2

theorem f_ann : network.routers[i].announcements.all (outsideB blk ·.network) = true := by
  have hc := routerChk_of i; simp only [routerChk, Bool.and_eq_true] at hc
  exact hc.1.1.1.1.1.1.2

theorem f_base : ∀ y ∈ network.routers[i].base, outsideB blk y.network = true ∨
    (i.val = 1200 ∧ y.bgp = none ∧ y.generated = false ∧ y.protocol = .connected ∧ y.admin = 0 ∧
      y.metric = 0 ∧ y.nonRouting = false) := by
  have hc := routerChk_of i; simp only [routerChk, Bool.and_eq_true] at hc
  have h := hc.1.1.1.1.1.2
  simp only [Array.all_eq_true', Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, Option.isNone_iff_eq_none,
    Bool.not_eq_true'] at h
  intro y hy
  rcases h y hy with h | h
  · exact Or.inl h
  · exact Or.inr ⟨h.1.1.1.1.1.1, h.1.1.1.1.1.2, h.1.1.1.1.2, h.1.1.1.2, h.1.1.2, h.1.2, h.2⟩

theorem f_links : ∀ l ∈ network.routers[i].bgpLinks, l.sender < network.size ∧ l.sender ≠ i.val ∧
    l.session.reverse.additionalPaths = false ∧ l.session.reverse.advertiseInactive = true ∧
    l.session.reverse.localEnd.peer.generatedRoutes.all (outsideB blk ·.network) = true ∧
    (∃ c ∈ network.routers[i].base, c.admin = 0 ∧ c.metric = 0 ∧ c.nonRouting = false ∧
      c.nonForwarding = false ∧ c.network = Prefix.make l.session.remoteIp ⟨31, by decide⟩) ∧
    (∀ l' ∈ network.routers[i].bgpLinks, l'.session.remoteIp = l.session.remoteIp →
      l'.sender = l.sender) := by
  have hc := routerChk_of i; simp only [routerChk, Bool.and_eq_true] at hc
  have h := hc.1.1.1.1.2
  simp only [Array.all_eq_true', Array.any_eq_true', Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq,
    bne_iff_ne, ne_eq, decide_eq_true_eq, Bool.not_eq_true'] at h
  intro l hl
  obtain ⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, ⟨c, hc, ⟨⟨⟨⟨c1, c2⟩, c3⟩, c4⟩, c5⟩⟩⟩, h7⟩ := h l hl
  refine ⟨h1, h2, h3, h4, Array.all_eq_true'.mpr h5, ⟨c, hc, c1, c2, c3, c4, c5⟩, fun l' hl' he => ?_⟩
  rcases h7 l' hl' with h | h
  · exact absurd he h
  · exact h

theorem f_kind : (kind i.val = 0) ↔ i.val = 1200 := by
  have hc := routerChk_of i; simp only [routerChk, Bool.and_eq_true] at hc
  have h := hc.2
  simp only [Bool.beq_eq_decide_eq, decide_eq_decide] at h
  exact of_decide_eq_true h

end

end FatTree.Plain.K40.Sol
