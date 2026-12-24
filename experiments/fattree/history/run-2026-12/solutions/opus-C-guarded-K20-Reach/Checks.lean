import experiments.fattree.runs.trial.Defs
import experiments.fattree.runs.trial.Lemmas

open LeanBatfish LeanBatfish.Model LeanBatfish.Staged LeanBatfish.Theory LeanBatfish.Smt
  LeanBatfish.Reasoning Std.WP

namespace FatTree.Guarded.K20.Sol

attribute [local irreducible] network snapshot e00cfg role


/-! ## Structure of the network, checked by computation -/

/-- The destination as a block. -/
def blk (p : Prefix) : Bool := decide (p = FatTree.dst)

theorem inBlock_iff {r : Route} : InBlock blk r ↔ r.network = FatTree.dst := by
  simp [InBlock, blk]

/-- An address of a session resolves through a connected route of the router. -/
def linkResolvesB (r : Router) (l : BgpLink) : Bool :=
  r.base.any fun x => !x.nonRouting && decide (x.network = Prefix.make l.session.remoteIp x.network.len)

/-- The base routes: outside the destination, except `edge0_0`'s connected route. -/
def baseB (r : Router) (v : Nat) : Bool :=
  if role v = 0 then
    (r.base.all fun x => !decide (x.network = FatTree.dst) ||
      (x.bgp.isNone && !x.generated && decide (x.protocol = .connected))) &&
    r.base.any fun x => decide (x.network = FatTree.dst) && !x.nonRouting
  else r.base.all fun x => !decide (x.network = FatTree.dst)

def procB (r : Router) : Bool :=
  match r.bgp with
  | some p => !(Bgp.ribSettings p).multipath && p.aggregates.isEmpty
  | none => false

def linkB (r : Router) (l : BgpLink) : Bool :=
  decide (l.sender < network.size) && !l.session.reverse.additionalPaths &&
    l.session.reverse.localEnd.peer.generatedRoutes.isEmpty && linkResolvesB r l

/-- `edge0_0`: its redistribution policy, and its hostname. -/
def e00RouterB (r : Router) : Bool :=
  (match r.bgp with
    | some p => p.redistributionPolicy == some redistName && p.independentNetworkPolicy.isNone
    | none => false) &&
  r.config.hostname == (snapshot.configs[e00cfg]!).hostname

/-- What is checked of each router. -/
def routerB (v : Nat) (r : Router) : Bool :=
  r.index == v && procB r && r.ospfLinks.isEmpty && r.isisLinks.isEmpty && r.ospf.isNone &&
  r.isis.isNone && r.conditionalStatics.isEmpty && r.vrf.generatedRoutes.isEmpty &&
  r.ospfLocal.isEmpty && r.isisLocal1.isEmpty && r.isisLocal2.isEmpty && r.announcements.isEmpty &&
  r.externalPeers.isEmpty && r.config.exportBgpFromBgpRib && fwdRouterB r &&
  r.bgpLinks.all (linkB r) && baseB r v &&
  (role v == 0 || r.bgpLinks.any fun l => deliverB (role l.sender) (role v)) &&
  (role v != 0 || e00RouterB r)

def allB : Bool := (List.range network.size).all fun v => routerB v network.routers[v]!

/-- The snapshot's configuration of `edge0_0`: unique by its hostname, with its redistribution
policy. -/
def e00B : Bool :=
  decide (e00cfg < snapshot.configs.size) &&
  uniqueHost snapshot (snapshot.configs[e00cfg]!).hostname &&
  ((snapshot.configs[e00cfg]!).routingPolicies.find? redistName).isSome

theorem allB_ok : allB = true := by native_decide
theorem e00B_ok : e00B = true := by native_decide
theorem stepCheck_ok : network.stepCheck = true := by native_decide

abbrev n : Nat := network.size

theorem routerB_of (v : Fin n) : routerB v network.routers[v] = true := by
  have h := allB_ok
  simp only [allB, List.all_eq_true, List.mem_range] at h
  have := h v.val v.isLt
  rwa [getElem!_pos network.routers v.val v.isLt] at this

theorem config_mem (i : Fin n) : network.routers[i].config ∈ snapshot.configs := by
  have h := config_mem_of_ofSnapshot snapshot (m := fun _ => true)
  have e : network = Network.ofSnapshot snapshot := by unfold network; rfl
  rw [← e] at h
  exact h i

theorem e00cfg_facts : ∃ h : e00cfg < snapshot.configs.size,
    uniqueHost snapshot snapshot.configs[e00cfg].hostname = true ∧
    ∃ pol, (snapshot.configs[e00cfg]!).routingPolicies.find? redistName = some pol := by
  have h := e00B_ok
  simp only [e00B, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  rw [getElem!_pos snapshot.configs e00cfg h1] at h2
  exact ⟨h1, h2, Option.isSome_iff_exists.mp h3⟩

/-- What the check says of `edge0_0`. -/
theorem e00_facts {v : Fin n} {r : Router} (hr : network.routers[v] = r)
    (h : e00RouterB r = true) :
    (∃ p, r.bgp = some p ∧ p.redistributionPolicy = some redistName ∧
      p.independentNetworkPolicy = none) ∧ r.config = snapshot.configs[e00cfg]! := by
  simp only [e00RouterB, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨h3, h6⟩ := h
  obtain ⟨h4, h5, -⟩ := e00cfg_facts
  refine ⟨?_, ?_⟩
  · split at h3
    · rename_i p hp
      simp only [Bool.and_eq_true, beq_iff_eq, Option.isNone_iff_eq_none] at h3
      exact ⟨p, hp, h3⟩
    · cases h3
  · rw [getElem!_pos snapshot.configs e00cfg h4] at h6 ⊢
    have hm := config_mem v
    rw [hr] at hm
    exact config_eq_of_hostname snapshot hm h4 h5 h6


/-- What the check says of a router. -/
structure Facts (v : Nat) (r : Router) : Prop where
  index : r.index = v
  proc : ∃ p, r.bgp = some p ∧ (Bgp.ribSettings p).multipath = false ∧ p.aggregates = #[]
  ospfLinks : r.ospfLinks = #[]
  isisLinks : r.isisLinks = #[]
  ospf : r.ospf = none
  isis : r.isis = none
  statics : r.conditionalStatics = #[]
  generated : r.vrf.generatedRoutes = #[]
  ospfLocal : r.ospfLocal = #[]
  isisLocal1 : r.isisLocal1 = #[]
  isisLocal2 : r.isisLocal2 = #[]
  announcements : r.announcements = #[]
  externalPeers : r.externalPeers = #[]
  fromRib : r.config.exportBgpFromBgpRib = true
  fwd : fwdRouterB r = true
  links : ∀ l ∈ r.bgpLinks, linkB r l = true
  base : baseB r v = true
  feeds : role v = 0 ∨ ∃ l ∈ r.bgpLinks, deliverB (role l.sender) (role v) = true
  e00 : role v = 0 → e00RouterB r = true

theorem facts (v : Fin n) : Facts v network.routers[v] := by
  have h := routerB_of v
  simp only [routerB, Bool.and_eq_true, beq_iff_eq, Bool.or_eq_true, bne_iff_ne, ne_eq,
    Array.isEmpty_iff, Option.isNone_iff_eq_none, Array.all_eq_true', Array.any_eq_true'] at h
  simp only [and_assoc] at h
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13,
    h14, h15, h16, h17, h18, h19⟩ := h
  refine ⟨h1, ?_, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, ?_, ?_⟩
  · unfold procB at h2
    split at h2
    · rename_i p hp
      simp only [Bool.and_eq_true, Bool.not_eq_true', Array.isEmpty_iff] at h2
      exact ⟨p, hp, h2⟩
    · cases h2
  · rcases h18 with h | ⟨l, hl, h⟩
    · exact Or.inl h
    · exact Or.inr ⟨l, hl, h⟩
  · intro h0
    rcases h19 with h | h
    · exact absurd h0 h
    · exact h


end FatTree.Guarded.K20.Sol
