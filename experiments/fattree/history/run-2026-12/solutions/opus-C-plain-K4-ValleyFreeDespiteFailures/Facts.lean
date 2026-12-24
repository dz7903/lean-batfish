import experiments.fattree.runs.trial.VcOrigin

/-!
# Facts about the topology and the configurations, by computation

None of these mentions a route of the destination: sizes, indices, configurations, sessions,
and which tables are outside the block (prefix checks).
-/

namespace FatTree.Plain.K4.Sol

open LeanBatfish LeanBatfish.Model LeanBatfish.Staged

theorem size_eq : network.size = 20 := by native_decide

theorem stepCheck_ok : network.stepCheck = true := by native_decide

theorem idx_eq : ∀ i : Fin network.size, network.routers[i].index = i.val := by native_decide

theorem outside_checks : ∀ i : Fin network.size,
    network.routers[i].conditionalStatics.all (outsideB blk ·.network) = true ∧
    network.routers[i].vrf.generatedRoutes.all (outsideB blk ·.network) = true ∧
    network.routers[i].ospfLocal.all (outsideB blk ·.network) = true ∧
    network.routers[i].isisLocal1.all (outsideB blk ·.network) = true ∧
    network.routers[i].isisLocal2.all (outsideB blk ·.network) = true := by native_decide

theorem proc_checks : ∀ i : Fin network.size,
    network.routers[i].ospf = none ∧ network.routers[i].isis = none ∧
    network.routers[i].ospfLinks = #[] ∧ network.routers[i].isisLinks = #[] ∧
    network.routers[i].announcements = #[] ∧ network.routers[i].externalPeers = #[] ∧
    network.routers[i].config.exportBgpFromBgpRib = true := by native_decide

theorem bgp_checks : ∀ i : Fin network.size, ∃ p, network.routers[i].bgp = some p ∧
    p.aggregates = #[] ∧ (Bgp.ribSettings p).multipath = false := by
  intro i
  have h : ∀ i : Fin network.size, (match network.routers[i].bgp with
    | some p => p.aggregates.isEmpty && !(Bgp.ribSettings p).multipath
    | none => false) = true := by native_decide
  have := h i
  split at this
  · rename_i p hp
    simp only [Bool.and_eq_true, Array.isEmpty_iff, Bool.not_eq_true'] at this
    exact ⟨p, hp, this⟩
  · cases this

theorem link_checks : ∀ i : Fin network.size, ∀ l ∈ network.routers[i].bgpLinks,
    l.sender < 20 ∧ l.sender ≠ i.val ∧ l.session.reverse.additionalPaths = false ∧
    l.session.reverse.localEnd.peer.generatedRoutes.all (outsideB blk ·.network) = true := by
  have h : ∀ i : Fin network.size, network.routers[i].bgpLinks.all (fun l =>
      decide (l.sender < 20) && decide (l.sender ≠ i.val) && !l.session.reverse.additionalPaths &&
      l.session.reverse.localEnd.peer.generatedRoutes.all (outsideB blk ·.network)) = true := by
    native_decide
  intro i l hl
  have := (Array.all_eq_true'.mp (h i)) l hl
  simpa only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', and_assoc] using this

theorem base_checks : ∀ i : Fin network.size,
    (if i.val = 12 then network.routers[i].base.all (fun y => outsideB blk y.network || (y.bgp.isNone && !y.generated))
     else network.routers[i].base.all (outsideB blk ·.network)) = true := by native_decide

/-- Every router's configuration is the snapshot's configuration at its index. -/
def configChecks : Bool :=
  (List.finRange network.size).all fun i =>
    if h : i.val < snapshot.configs.size then
      uniqueHost snapshot snapshot.configs[i.val].hostname &&
        network.routers[i].config.hostname == snapshot.configs[i.val].hostname
    else false

theorem config_checks : configChecks = true := by native_decide

theorem config_eq (i : Fin network.size) : network.routers[i].config = configAt snapshot i.val := by
  have h := config_checks
  simp only [configChecks, List.all_eq_true, List.mem_finRange, true_implies] at h
  have hi := h i
  split at hi
  · rename_i hlt
    simp only [Bool.and_eq_true, beq_iff_eq] at hi
    rw [configAt_eq, getElem!_pos snapshot.configs i.val hlt]
    exact config_eq_of_hostname snapshot (config_mem_of_ofSnapshot snapshot i) hlt hi.1 hi.2
  · cases hi

theorem config_eq' {k : Nat} {r : Router} (h : network.routers[k]? = some r) :
    r.config = configAt snapshot k := by
  obtain ⟨hk, rfl⟩ := Array.getElem?_eq_some_iff.mp h
  exact config_eq ⟨k, hk⟩

theorem bgp12 : ∀ i : Fin network.size, i.val = 12 → network.routers[i].bgp = some proc12 := by
  native_decide

theorem proc12_facts : proc12.redistributionPolicy = some "~BGP_REDISTRIBUTION_POLICY:default~" ∧
    proc12.independentNetworkPolicy = none ∧
    (configAt snapshot 12).routingPolicies.find? "~BGP_REDISTRIBUTION_POLICY:default~" = some pol12 := by
  have h1 : proc12.redistributionPolicy = some "~BGP_REDISTRIBUTION_POLICY:default~" ∧
    proc12.independentNetworkPolicy = none := by native_decide
  have h2 : ((configAt snapshot 12).routingPolicies.find? "~BGP_REDISTRIBUTION_POLICY:default~").isSome = true := by
    native_decide
  refine ⟨h1.1, h1.2, ?_⟩
  unfold pol12
  cases hf : (configAt snapshot 12).routingPolicies.find? "~BGP_REDISTRIBUTION_POLICY:default~" with
  | none => simp [hf] at h2
  | some q => rfl

theorem base_zero : ∀ i : Fin network.size, ∀ b ∈ network.routers[i].base,
    b.nonRouting = false ∧ b.admin = 0 ∧ b.metric = 0 := by
  have h : ∀ i : Fin network.size, network.routers[i].base.all
      (fun b => !b.nonRouting && b.admin == 0 && b.metric == 0) = true := by native_decide
  intro i b hb
  have := (Array.all_eq_true'.mp (h i)) b hb
  simpa only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq, and_assoc] using this

theorem ip_distinct : ∀ i : Fin network.size, ∀ l1 ∈ network.routers[i].bgpLinks,
    ∀ l2 ∈ network.routers[i].bgpLinks, l1.session.remoteIp = l2.session.remoteIp →
      l1.sender = l2.sender := by
  have h : ∀ i : Fin network.size, network.routers[i].bgpLinks.all (fun l1 =>
      network.routers[i].bgpLinks.all fun l2 =>
        l1.session.remoteIp != l2.session.remoteIp || l1.sender == l2.sender) = true := by
    native_decide
  intro i l1 h1 l2 h2 heq
  have := (Array.all_eq_true'.mp ((Array.all_eq_true'.mp (h i)) l1 h1)) l2 h2
  simpa [heq] using this

theorem resolve_checks : ∀ i : Fin network.size, ∀ l ∈ network.routers[i].bgpLinks,
    ∃ b ∈ network.routers[i].base, b.nonForwarding = false ∧
      b.network = Prefix.make l.session.remoteIp b.network.len := by
  have h : ∀ i : Fin network.size, network.routers[i].bgpLinks.all (fun l =>
      network.routers[i].base.any fun b =>
        !b.nonForwarding && b.network == Prefix.make l.session.remoteIp b.network.len) = true := by
    native_decide
  intro i l hl
  have := (Array.all_eq_true'.mp (h i)) l hl
  simp only [Array.any_eq_true', Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at this
  exact this

/-- `edge0_0`'s connected route for the destination. -/
theorem base12 : ∀ i : Fin network.size, i.val = 12 → ∃ b ∈ network.routers[i].base,
    b.network = FatTree.dst ∧ b.bgp = none ∧ b.protocol = .connected ∧ b.generated = false := by
  have h : ∀ i : Fin network.size, i.val = 12 → network.routers[i].base.any (fun b =>
      b.network == FatTree.dst && b.bgp.isNone && b.protocol == .connected && !b.generated) = true := by
    native_decide
  intro i hi
  have := h i hi
  simp only [Array.any_eq_true', Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq,
    Option.isNone_iff_eq_none] at this
  obtain ⟨b, hb, ⟨⟨h1, h2⟩, h3⟩, h4⟩ := this
  exact ⟨b, hb, h1, h2, h3, h4⟩

end FatTree.Plain.K4.Sol
