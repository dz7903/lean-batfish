import experiments.fattree.runs.trial.Vcs
import experiments.fattree.runs.trial.Facts
import experiments.fattree.runs.trial.Lemmas

/-!
# What the structural checks give
-/

namespace FatTree.Irregular.K20.Sol

open LeanBatfish LeanBatfish.Model LeanBatfish.Staged LeanBatfish.Smt Std.WP

set_option maxRecDepth 100000
attribute [local irreducible] snapshot

/-- Every router has one of the snapshot's configurations. -/
theorem config_mem_gen {M : Network} (hM : M = Network.ofSnapshot snapshot) (i : Fin M.size) :
    M.routers[i].config ∈ snapshot.configs := by
  subst hM; exact config_mem_of_ofSnapshot snapshot i

theorem network_eq : network = Network.ofSnapshot snapshot := by unfold network; rfl

set_option maxRecDepth 100000
attribute [local irreducible] network

theorem allOk_parts : network.size = 500 ∧ (∀ i, i < network.size → routerOk i = true) ∧
    originOk = true ∧ edgeOk = true ∧ network.stepCheck = true := by
  have h := allOk_eq
  simp only [allOk, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range] at h
  exact ⟨h.1.1.1.1, h.1.1.1.2, h.1.1.2, h.1.2, h.2⟩

theorem size_eq : network.size = 500 := allOk_parts.1

theorem get!_eq (i : Fin network.size) : network.routers[i.val]! = network.routers[i] := by
  exact getElem!_pos network.routers i.val i.isLt

theorem routerOk_of (i : Fin network.size) : routerOk i = true := allOk_parts.2.1 i i.isLt

/-- What `routerOk` says. -/
theorem routerOk_parts (i : Fin network.size) :
    let r := network.routers[i]
    r.index = i ∧ r.ospfLinks = #[] ∧ r.isisLinks = #[] ∧ r.ospf = none ∧ r.isis = none ∧
    r.externalPeers = #[] ∧ r.announcements = #[] ∧
    r.conditionalStatics.all (outsideB block ·.network) = true ∧
    r.vrf.generatedRoutes.all (outsideB block ·.network) = true ∧
    r.ospfLocal.all (outsideB block ·.network) = true ∧
    r.isisLocal1.all (outsideB block ·.network) = true ∧
    r.isisLocal2.all (outsideB block ·.network) = true ∧
    (∀ y ∈ r.base, outsideB block y.network = true ∨ (i.val = o ∧ y.bgp = none ∧ y.generated = false)) ∧
    (∃ p, r.bgp = some p ∧ p.aggregates.all (outsideB block ·.network) = true ∧
      (Bgp.ribSettings p).multipath = false) ∧
    (∀ l ∈ r.bgpLinks, linkOk i l = true) ∧
    i.val < snapshot.configs.size ∧ r.config.hostname = (snapshot.configs[i.val]!).hostname ∧
    uniqueHost snapshot (snapshot.configs[i.val]!).hostname = true := by
  have h := routerOk_of i
  simp only [routerOk, get!_eq, Bool.and_eq_true, beq_iff_eq, Array.isEmpty_iff, Option.isNone_iff_eq_none,
    decide_eq_true_eq, and_assoc] at h
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h17, h18, h19⟩ := h
  refine ⟨h1, h2, h3, h4, h5, h6, h7, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, h17, h18, h19⟩
  · exact h8
  · exact h9
  · exact h10
  · exact h11
  · exact h12
  · intro y hy
    have := Array.all_eq_true'.mp h13 y hy
    simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, Option.isNone_iff_eq_none,
      Bool.not_eq_true'] at this
    rcases this with h | ⟨⟨h, h'⟩, h''⟩
    · exact Or.inl h
    · exact Or.inr ⟨h, h', h''⟩
  · split at h14
    · rename_i p hp
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at h14
      exact ⟨p, hp, h14.1, h14.2⟩
    · cases h14
  · intro l hl; exact Array.all_eq_true'.mp h15 l hl


end FatTree.Irregular.K20.Sol

namespace FatTree.Irregular.K20.Sol

open LeanBatfish LeanBatfish.Model LeanBatfish.Staged LeanBatfish.Smt Std.WP

set_option maxRecDepth 100000
attribute [local irreducible] network snapshot

theorem config_eq (i : Fin network.size) : network.routers[i].config = configAt snapshot i := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hlt, hname, huniq⟩ := routerOk_parts i
  have hmem : network.routers[i].config ∈ snapshot.configs := config_mem_gen network_eq i
  have e1 : configAt snapshot i = snapshot.configs[i.val] :=
    (configAt_eq snapshot i).trans (getElem!_pos snapshot.configs i.val hlt)
  have e2 := getElem!_pos snapshot.configs i.val hlt
  rw [e2] at hname huniq
  exact (config_eq_of_hostname snapshot hmem hlt huniq hname).trans e1.symm

theorem index_eq (i : Fin network.size) : network.routers[i].index = i := (routerOk_parts i).1

theorem link_parts {i : Fin network.size} {l : BgpLink} (hl : l ∈ network.routers[i].bgpLinks) :
    ∃ h : l.sender < network.size, l.sender ≠ i.val ∧
      network.routers[l.sender].bgp.isSome = true ∧
      l.session.reverse.additionalPaths = false ∧
      l.session.reverse.localEnd.peer.generatedRoutes.all (outsideB block ·.network) = true ∧
      ∃ y ∈ network.routers[i].base, y.nonRouting = false ∧ y.nonForwarding = false ∧
        y.admin = 0 ∧ y.metric = 0 ∧ y.network = Prefix.make l.session.remoteIp y.network.len := by
  have h := (routerOk_parts i).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 l hl
  unfold linkOk at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne, ne_eq, beq_iff_eq, and_assoc] at h
  obtain ⟨hlt, hne, hbgp, hadd, hgen, hany⟩ := h
  rw [get!_eq] at hany
  obtain ⟨y, hy, hres⟩ := Array.any_eq_true'.mp hany
  simp only [resolves, Bool.and_eq_true, beq_iff_eq, and_assoc] at hres
  obtain ⟨h1, h2, h3, h4, h5⟩ := hres
  refine ⟨hlt, hne, ?_, hadd, hgen, y, hy, h1, h2, h3, h4, h5⟩
  rw [getElem!_pos network.routers l.sender hlt] at hbgp
  exact hbgp


theorem o_lt : o < network.size := by rw [size_eq]; decide

/-- `edge0_0`. -/
def oF : Fin network.size := ⟨o, o_lt⟩

theorem role_fin (i : Fin network.size) :
    role i = roleOfHost network.routers[i].config.hostname := by
  simp only [role, get!_eq]

theorem origin_parts :
    role o = .origin ∧ (∀ i, i < network.size → role i = .origin → i = o) ∧
    network.routers[oF].config.exportBgpFromBgpRib = true ∧
    (∃ p, network.routers[oF].bgp = some p ∧ p.redistributionPolicy = some redistName ∧
      p.independentNetworkPolicy = none) ∧
    (configAt snapshot o).routingPolicies.find? redistName = some redistPol ∧
    (∃ y ∈ network.routers[oF].base, y.bgp = none ∧ y.generated = false ∧
      y.protocol = .connected ∧ y.network = FatTree.dst ∧ y.nonRouting = false ∧ y.admin = 0 ∧
      y.metric = 0) := by
  have h := allOk_parts.2.2.1
  unfold originOk at h
  simp only [Bool.and_eq_true, beq_iff_eq, and_assoc] at h
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  have e : network.routers[o]! = network.routers[oF] := get!_eq oF
  rw [e] at h3 h4 h6
  refine ⟨h1, ?_, h3, ?_, ?_, ?_⟩
  · intro i hi hr
    have := List.all_eq_true.mp h2 i (List.mem_range.mpr hi)
    simp only [Bool.or_eq_true, bne_iff_ne, ne_eq, beq_iff_eq] at this
    exact this.resolve_left (by simpa using hr)
  · split at h4
    · rename_i p hp
      simp only [Bool.and_eq_true, beq_iff_eq] at h4
      exact ⟨p, hp, h4.1, h4.2⟩
    · cases h4
  · obtain ⟨pol, hpol⟩ := Option.isSome_iff_exists.mp h5
    have : redistPol = pol := by
      unfold redistPol
      rw [show (configAt snapshot 300).routingPolicies.find? "~BGP_REDISTRIBUTION_POLICY:default~"
        = some pol from hpol]
      rfl
    rw [this]; exact hpol
  · obtain ⟨y, hy, hres⟩ := Array.any_eq_true'.mp h6
    simp only [Bool.and_eq_true, beq_iff_eq, Option.isNone_iff_eq_none, Bool.not_eq_true',
      and_assoc] at hres
    exact ⟨y, hy, hres⟩

theorem edge_role (i : Fin network.size) (h : FatTree.IsEdge network i) :
    role i = .edge ∨ role i = .origin := by
  have h0 := allOk_parts.2.2.2.1
  unfold edgeOk at h0
  have := List.all_eq_true.mp h0 i (List.mem_range.mpr i.isLt)
  rw [get!_eq] at this
  simp only [Bool.or_eq_true, bne_iff_ne, ne_eq, beq_iff_eq] at this
  unfold FatTree.IsEdge FatTree.hostOf at h
  rcases this with (h1 | h1) | h1
  · exact absurd h h1
  · exact Or.inl h1
  · exact Or.inr h1

theorem mem_allLinks {i : Fin network.size} {l : BgpLink} (hl : l ∈ network.routers[i].bgpLinks) :
    ({ sender := l.sender, receiver := i, session := l.session,
       label := (role l.sender, role i, false) } : LinkSpec (Role × Role × Bool)) ∈ allLinks ∧
    (role l.sender = .origin →
      ({ sender := l.sender, receiver := i, session := l.session, main := true,
         label := (role l.sender, role i, true) } : LinkSpec (Role × Role × Bool)) ∈ allLinks) := by
  have hi := index_eq i
  have hr : network.routers[i] ∈ network.routers.toList :=
    Array.mem_toList_iff.mpr (Array.getElem_mem _)
  have hl' : l ∈ network.routers[i].bgpLinks.toList := Array.mem_toList_iff.mpr hl
  constructor
  · unfold allLinks
    refine List.mem_flatMap.mpr ⟨_, hr, List.mem_flatMap.mpr ⟨l, hl', ?_⟩⟩
    rw [hi]
    split <;> simp
  · intro ho
    unfold allLinks
    refine List.mem_flatMap.mpr ⟨_, hr, List.mem_flatMap.mpr ⟨l, hl', ?_⟩⟩
    rw [hi]
    simp [ho]

theorem allLinks_inv {s : LinkSpec (Role × Role × Bool)} (hs : s ∈ allLinks) :
    ∃ i : Fin network.size, ∃ l ∈ network.routers[i].bgpLinks, s.sender = l.sender ∧
      s.receiver = i ∧ s.session = l.session ∧ s.label = (role l.sender, role i, s.main) := by
  unfold allLinks at hs
  obtain ⟨r, hr, hs⟩ := List.mem_flatMap.mp hs
  obtain ⟨l, hl, hs⟩ := List.mem_flatMap.mp hs
  obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hr
  simp only [Array.length_toList] at hj
  let i : Fin network.size := ⟨j, hj⟩
  have hi : network.routers.toList[j] = network.routers[i] := by simp [i]
  rw [hi] at hl hs
  have hidx := index_eq i
  refine ⟨i, l, Array.mem_toList_iff.mp hl, ?_⟩
  rw [hidx] at hs
  split at hs
  · rename_i ho
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl <;> simp
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    subst hs; simp


theorem export_fin (i : Fin network.size) : network.routers[i].config.exportBgpFromBgpRib = true := by
  have := List.all_eq_true.mp exportOk_eq i (List.mem_range.mpr i.isLt)
  rwa [get!_eq] at this

end FatTree.Irregular.K20.Sol
