import experiments.fattree.runs.trial.Wan

/-!
# Checks on the routers that do not depend on the tenants

`routerStruct` checks, by computation, what the proof needs of each router: its index, its
vendor, which processes and routes it has (BGP only, no aggregates, no multipath, no
announcements), that its own routes are within the fabric's blocks, and that its connected
routes cover the addresses of its peers. `RouterFacts` states the same.
-/

namespace FatTree.Exits.K40.Sol

open LeanBatfish LeanBatfish.Model LeanBatfish.Theory

section
variable (N : Network)

def linkStruct (v : Fin N.size) (l : BgpLink) : Bool :=
  decide (l.sender < N.size) && !l.session.reverse.additionalPaths &&
  l.session.reverse.localEnd.peer.generatedRoutes.isEmpty &&
  N.routers[v].base.any (fun b => !b.nonRouting && Prefix.make l.session.remoteIp b.network.len == b.network)

def extStruct (v : Fin N.size) (e : Ip × Bgp.Session) : Bool :=
  N.routers[v].base.any (fun b => !b.nonRouting && Prefix.make e.1 b.network.len == b.network)

def bgpStruct : Option BgpProcess → Bool
  | some p => p.aggregates.isEmpty && !(Bgp.ribSettings p).multipath
  | none => false

def routerStruct (v : Fin N.size) : Bool :=
  N.routers[v].index == v.1 && !Policy.useOutputAttributesFor N.routers[v].config &&
  N.routers[v].ospf.isNone && N.routers[v].isis.isNone &&
  N.routers[v].conditionalStatics.isEmpty && N.routers[v].vrf.generatedRoutes.isEmpty &&
  N.routers[v].announcements.isEmpty && N.routers[v].config.exportBgpFromBgpRib &&
  bgpStruct N.routers[v].bgp && fwdRouterB N.routers[v] &&
  N.routers[v].base.all (fun b => fabricBlocks.any (·.containsPrefix b.network)) &&
  N.routers[v].bgpLinks.all (linkStruct N v) && N.routers[v].externalPeers.all (extStruct N v) &&
  (N.routers[v].externalPeers.isEmpty || fabricOk N.routers[v].config)

def netOk : Bool := (List.finRange N.size).all (routerStruct N)

end

structure RouterFacts (N : Network) (v : Fin N.size) : Prop where
  index : N.routers[v].index = v.1
  use : Policy.useOutputAttributesFor N.routers[v].config = false
  ospf : N.routers[v].ospf = none
  isis : N.routers[v].isis = none
  statics : N.routers[v].conditionalStatics = #[]
  gens : N.routers[v].vrf.generatedRoutes = #[]
  ann : N.routers[v].announcements = #[]
  exportRib : N.routers[v].config.exportBgpFromBgpRib = true
  bgp : ∃ p, N.routers[v].bgp = some p ∧ p.aggregates = #[] ∧ (Bgp.ribSettings p).multipath = false
  fwd : fwdRouterB N.routers[v] = true
  base : ∀ b ∈ N.routers[v].base, ∃ q ∈ fabricBlocks, q.containsPrefix b.network = true
  links : ∀ l ∈ N.routers[v].bgpLinks, ∃ h : l.sender < N.size,
    l.session.reverse.additionalPaths = false ∧ l.session.reverse.localEnd.peer.generatedRoutes = #[] ∧
    ∃ b ∈ N.routers[v].base, b.nonRouting = false ∧ Prefix.make l.session.remoteIp b.network.len = b.network
  ext : ∀ e ∈ N.routers[v].externalPeers,
    ∃ b ∈ N.routers[v].base, b.nonRouting = false ∧ Prefix.make e.1 b.network.len = b.network
  fabric : N.routers[v].externalPeers ≠ #[] → fabricOk N.routers[v].config = true

theorem routerFacts_of {N : Network} {v : Fin N.size} (h : routerStruct N v = true) :
    RouterFacts N v := by
  simp only [routerStruct, Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true', Option.isNone_iff_eq_none,
    Array.isEmpty_iff, Array.all_eq_true', Bool.or_eq_true, List.any_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hidx, huse⟩, hospf⟩, hisis⟩, hst⟩, hgen⟩, hann⟩, hexp⟩, hbgp⟩, hfwd⟩,
    hbase⟩, hlinks⟩, hext⟩, hfab⟩ := h
  refine ⟨hidx, huse, hospf, hisis, hst, hgen, hann, hexp, ?_, hfwd, ?_, ?_, ?_, ?_⟩
  · unfold bgpStruct at hbgp
    split at hbgp
    · rename_i p hp
      simp only [Bool.and_eq_true, Array.isEmpty_iff, Bool.not_eq_true'] at hbgp
      exact ⟨p, hp, hbgp.1, hbgp.2⟩
    · cases hbgp
  · intro b hb
    have := hbase b hb
    simpa [List.any_eq_true] using this
  · intro l hl
    have := hlinks l hl
    simp only [linkStruct, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', Array.isEmpty_iff,
      Array.any_eq_true, beq_iff_eq] at this
    obtain ⟨⟨⟨hs, hadd⟩, hg⟩, i, hi, hb⟩ := this
    try simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at hb
    exact ⟨hs, hadd, hg, _, Array.getElem_mem hi, hb.1, hb.2⟩
  · intro e he
    have := hext e he
    simp only [extStruct, Array.any_eq_true, Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at this
    obtain ⟨i, hi, hb⟩ := this
    exact ⟨_, Array.getElem_mem hi, hb.1, hb.2⟩
  · intro hne
    rcases hfab with h | h
    · exact absurd h hne
    · exact h

theorem netOk_facts {N : Network} (h : netOk N = true) : ∀ v, RouterFacts N v := by
  simp only [netOk, List.all_eq_true] at h
  exact fun v => routerFacts_of (h v (List.mem_finRange v))

end FatTree.Exits.K40.Sol
