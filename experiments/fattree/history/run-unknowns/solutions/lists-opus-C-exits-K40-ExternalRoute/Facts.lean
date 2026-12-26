import experiments.fattree.runs.trial.Checks
import LeanBatfishLib

/-! What the structural checks say of each router, as propositions. -/

namespace FatTree.Exits.K40.Sol

open LeanBatfish LeanBatfish.Model LeanBatfish.Staged FatTree

attribute [local irreducible] network snapshot

abbrev N : Network := network

theorem network_eq : network = Network.ofSnapshot snapshot := by with_unfolding_all rfl

/-- The facts the checks establish about router `i`. -/
structure Facts (i : Fin N.size) : Prop where
  index : N.routers[i].index = i.val
  config : N.routers[i].config = configAt snapshot i.val
  base : ∀ y ∈ N.routers[i].base, ∃ q ∈ fabricBlocks, q.containsPrefix y.network = true
  statics : N.routers[i].conditionalStatics = #[]
  generated : N.routers[i].vrf.generatedRoutes = #[]
  ospfLocal : N.routers[i].ospfLocal = #[]
  isisLocal1 : N.routers[i].isisLocal1 = #[]
  isisLocal2 : N.routers[i].isisLocal2 = #[]
  ospf : N.routers[i].ospf = none
  isis : N.routers[i].isis = none
  announcements : N.routers[i].announcements = #[]
  bgp : ∃ p, N.routers[i].bgp = some p ∧ p.aggregates = #[] ∧ (Bgp.ribSettings p).multipath = false
  links : ∀ l ∈ N.routers[i].bgpLinks, l.sender < N.size ∧ l.sender ≠ i.val ∧
    tierOf (configAt snapshot l.sender).hostname ≠ tierOf (configAt snapshot i.val).hostname ∧
    l.session.reverse.additionalPaths = false ∧ l.session.reverse.localEnd.peer.generatedRoutes = #[]
  conn : ∀ ip ∈ nbrIps N.routers[i], connFor N.routers[i] ip = true
  ext : (tierOf (configAt snapshot i.val).hostname = 2 →
      (∀ e ∈ N.routers[i].externalPeers, wanOk i.val e.2 = true) ∧ N.routers[i].externalPeers ≠ #[]) ∧
    (tierOf (configAt snapshot i.val).hostname ≠ 2 → N.routers[i].externalPeers = #[])
  tierEq : tier (configAt snapshot i.val).hostname = some (tierOf (configAt snapshot i.val).hostname)

theorem stepCheck_ok : N.stepCheck = true := by
  have := structCheck_ok
  simp only [structCheck, Bool.and_eq_true] at this
  exact this.1

theorem facts (i : Fin N.size) : Facts i := by
  have h0 := structCheck_ok
  simp only [structCheck, Bool.and_eq_true, List.all_eq_true] at h0
  have h := h0.2 i (List.mem_finRange i)
  simp only [routerCheck, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, Array.isEmpty_iff,
    Option.isNone_iff_eq_none, Array.all_eq_true', List.all_eq_true, Array.any_eq_true',
    Option.isSome_iff_exists, Option.all_eq_true_iff_get, bne_iff_ne, ne_eq, Bool.not_eq_true',
    List.any_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hidx, hsz⟩, hhost⟩, huniq⟩, hbase⟩, hst⟩, hgen⟩, hol⟩, hi1⟩, hi2⟩,
    hospf⟩, hisis⟩, hann⟩, ⟨p, hp⟩⟩, hagg⟩, hlinks⟩, hconn⟩, hext⟩, htier⟩ := h
  refine ⟨hidx, ?_, hbase, hst, hgen, hol, hi1, hi2, hospf, hisis, hann, ?_, ?_, hconn, ?_, htier⟩
  · have key : ∀ M : Network, M = Network.ofSnapshot snapshot → ∀ j : Fin M.size,
        M.routers[j].config ∈ snapshot.configs := by
      intro M hM j; subst hM; exact config_mem_of_ofSnapshot snapshot j
    have hmem : N.routers[i].config ∈ snapshot.configs := key network network_eq i
    have hcfg : configAt snapshot i.val = snapshot.configs[i.val] := by
      simp [configAt, getElem!_pos, hsz]
    rw [hcfg] at hhost huniq ⊢
    exact config_eq_of_hostname snapshot hmem hsz huniq hhost
  · refine ⟨p, hp, ?_⟩
    have := hagg ⟨p, hp⟩
    simp only [hp, Option.get_some, Bool.and_eq_true, Array.isEmpty_iff, Bool.not_eq_true'] at this
    exact this
  · intro l hl
    have := hlinks l hl
    exact ⟨this.1.1.1.1, this.1.1.1.2, this.1.1.2, this.1.2, this.2⟩
  · by_cases hc : tierOf (configAt snapshot i.val).hostname = 2
    · simp only [hc, ↓reduceIte, Bool.and_eq_true, Array.all_eq_true', Bool.not_eq_true',
        Array.isEmpty_eq_false_iff] at hext
      exact ⟨fun _ => hext, fun h => absurd hc h⟩
    · simp only [hc, ↓reduceIte, Array.isEmpty_iff] at hext
      exact ⟨fun h => absurd h hc, fun _ => hext⟩

end FatTree.Exits.K40.Sol
