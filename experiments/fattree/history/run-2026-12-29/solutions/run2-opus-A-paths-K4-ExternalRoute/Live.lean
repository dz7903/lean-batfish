import experiments.fattree.runs.trial.InvStep

/-!
# Routes spread down the fabric

`core_step`, `aggr_step`, `edge_step`, from the facts about single sessions:
* `wan_passes`: a core's import policy accepts what the WAN announces for `p`;
* `aggr_link`, `edge_link`: every aggregation router has a session with a core, and every
  edge router one with an aggregation router of its pod, that lets good routes of class `t`
  through.
-/

namespace FatTree.Paths.K4.Trial

open LeanBatfish LeanBatfish.Model LeanBatfish.Reasoning FatTree

variable {p : Prefix} {t : Nat}

/-- A session lets the good routes for `p` through. -/
def Passes (p : Prefix) (t : Nat) (i : Fin network.size) (l : BgpLink) : Prop :=
  ∀ (hk : l.sender < network.size) k, network.routers[l.sender]? = some k → ∀ r, Good t r →
    Held ⟨l.sender, hk⟩ r → r.network = p →
    ∃ e z, Bgp.exportRoute k.config l.session.reverse r = .ok (some e) ∧
      Bgp.importRoute network.routers[i].config l.session e = .ok (some z) ∧
      z.nextHop = .ip l.session.remoteIp

/-- **A core takes what the WAN announces for `p`.** -/
theorem wan_passes (hp : External p) (h1 : 1 ≤ t) (h8 : t ≤ 8) (i : Fin network.size)
    (hi : IsCore network i) {a : Ip × Route} (ha : InOrder t a.2) (han : a.2.network = p)
    (hann : ∃ n ap c m o, a.2 = announcement a.1 n ap c m o)
    {e : Ip × Bgp.Session} (he : e ∈ network.routers[i].externalPeers) (hea : e.1 = a.1) :
    ∃ z, Bgp.importRoute network.routers[i].config e.2 a.2 = .ok (some z) ∧ z.nextHop = .ip a.1 := by
  sorry

/-- **Every aggregation router has a session with a core open to class `t`.** -/
theorem aggr_link (hp : External p) (h1 : 1 ≤ t) (h8 : t ≤ 8) (i : Fin network.size)
    (hi : IsAggr i) : ∃ l ∈ network.routers[i].bgpLinks, ∃ hk : l.sender < network.size,
      IsCore network ⟨l.sender, hk⟩ ∧ Passes p t i l := by
  sorry

/-- **Every edge router has a session with an aggregation router open to class `t`.** -/
theorem edge_link (hp : External p) (h1 : 1 ≤ t) (h8 : t ≤ 8) (i : Fin network.size)
    (hi : IsEdge network i) : ∃ l ∈ network.routers[i].bgpLinks, ∃ hk : l.sender < network.size,
      IsAggr ⟨l.sender, hk⟩ ∧ Passes p t i l := by
  sorry

/-- A router whose candidates include a route for `p` selects one. -/
theorem has_of_cand {i : Fin network.size} {Y : Fin network.size → RouterState} {x : Input}
    (hx : ∀ a ∈ x, a.2.nextHopIp?.isSome = true)
    (h : ∀ pr, network.routers[i].bgp = some pr → ∀ cands,
      network.routers[i].bgpCandidates network.routers pr (network.states Y)
        (network.states Y network.routers[i].index)
        (Rib.ofRoutes (network.states Y network.routers[i].index).main) x = .ok cands →
      ∃ y ∈ cands, y.network = p) :
    Has p (network.system.update i Y x) := by
  obtain ⟨st, pr, hup, hpr, _, hbgp, _⟩ := update_parts (i := i) (Y := Y) hx
  rw [hup]
  obtain ⟨cands, hc, hsel⟩ := Router.bgpStep_cands hpr hbgp
  obtain ⟨y, hy, hyn⟩ := h pr hpr cands hc
  obtain ⟨b, hb, hbn⟩ := selectBgp_nonempty (st := Bgp.ribSettings pr)
    (main := Rib.ofRoutes (network.states Y network.routers[i].index).main)
    (old := (network.states Y network.routers[i].index).bgp) hy
  have he := congrArg Prod.snd hsel
  simp only [] at he
  exact ⟨b, he ▸ hb, hbn.trans hyn⟩

/-- **A router with a session that lets good routes through, from a router that selects a
route for `p`, selects one.** -/
theorem has_of_link (i : Fin network.size) {Y : Fin network.size → RouterState} {x : Input}
    (hx : ∀ a ∈ x, a.2.nextHopIp?.isSome = true) (hYi : Post p i (Y i))
    {l : BgpLink} (hl : l ∈ network.routers[i].bgpLinks) (hk : l.sender < network.size)
    (hpass : Passes p t i l)
    (hkY : Inv p t ⟨l.sender, hk⟩ (Y ⟨l.sender, hk⟩) ∧ Post p ⟨l.sender, hk⟩ (Y ⟨l.sender, hk⟩) ∧
      Has p (Y ⟨l.sender, hk⟩)) :
    Has p (network.system.update i Y x) := by
  apply has_of_cand hx
  intro pr hpr cands hc
  obtain ⟨hinv, hpost, r, hr, hrn⟩ := hkY
  have hk' : network.routers[l.sender]? = some network.routers[l.sender] :=
    Array.getElem?_eq_getElem hk
  obtain ⟨xs, hxs⟩ := bgpCandidates_exports hc hl hk'
  obtain ⟨hrg, hrh⟩ := hinv.2.1 r hr hrn
  obtain ⟨e, z, he, hz, hznh⟩ := hpass hk _ hk' r hrg hrh hrn
  have hsd := sends
  simp only [Array.all_eq_true'] at hsd
  have hsd := hsd _ (Array.getElem_mem (i := i.val) i.isLt)
  simp only [sendsB, Array.all_eq_true', Bool.and_eq_true, Bool.not_eq_true'] at hsd
  obtain ⟨⟨hadd, _⟩, hkb⟩ := hsd l hl
  rw [hk'] at hkb
  obtain ⟨kp, hkp⟩ := Option.isSome_iff_exists.mp hkb
  rw [states_of Y hk] at hxs
  have hem := exports_mem hxs hkp hadd hr (hpost.1 r hr hrn) he
  have hres : resolvedIn (Rib.ofRoutes (network.states Y network.routers[i].index).main) z = true := by
    unfold resolvedIn
    rw [hznh, states_self]
    simp [hYi.2.1 l hl]
  obtain ⟨y, hy, hyk⟩ := (bgpCandidates_mem hc).2 l hl _ hk' xs (by rw [states_of Y hk]; exact hxs)
    e hem z hz hres
  refine ⟨y, hy, ?_⟩
  have := congrArg Prod.fst hyk
  simp only [sourceKey] at this
  rw [this, (importRoute_network hz).1, (exportRoute_network he).1, hrn]

theorem core_has (hp : External p) (h1 : 1 ≤ t) (h8 : t ≤ 8) (i : Fin network.size)
    (Y : Fin network.size → RouterState) (x : Input) (hx : Announced network p t i x)
    (hYi : Post p i (Y i)) (hi : IsCore network i) :
    Has p (network.system.update i Y x) := by
  apply has_of_cand (announced_nh hx)
  intro pr hpr cands hc
  obtain ⟨a, ha, han, e, he, hea⟩ := hx.2.2 hi
  obtain ⟨e', hfind⟩ : ∃ e', network.routers[i].externalPeers.find? (·.1 == a.1) = some e' := by
    cases h : network.routers[i].externalPeers.find? (·.1 == a.1) with
    | some e' => exact ⟨e', rfl⟩
    | none =>
      have := Array.find?_eq_none.mp h e he
      simp [hea] at this
  have he' := Array.mem_of_find?_eq_some hfind
  have hea' : e'.1 = a.1 := by simpa using Array.find?_some hfind
  obtain ⟨z, hz, hznh⟩ := wan_passes hp h1 h8 i hi (hx.2.1 a ha han) han (hx.1 a ha) he' hea'
  have hres : resolvedIn (Rib.ofRoutes (network.states Y network.routers[i].index).main) z = true := by
    unfold resolvedIn
    rw [hznh, states_self]
    have := hYi.2.2 e' he'
    rw [hea'] at this
    simp [this]
  obtain ⟨y, hy, hyk⟩ := (bgpCandidates_mem hc).1 a ha e' hfind z hz hres
  refine ⟨y, hy, ?_⟩
  have := congrArg Prod.fst hyk
  simp only [sourceKey] at this
  rw [this, (importRoute_network hz).1, han]

theorem core_step' (hp : External p) (h1 : 1 ≤ t) (h8 : t ≤ 8) (i : Fin network.size)
    (Y : network.system.States) (x : Input) (hx : Announced network p t i x)
    (hY : ∀ k, Inv p t k (Y k) ∧ Post p k (Y k)) (hi : IsCore network i) :
    Has p (network.system.update i Y x) :=
  core_has hp h1 h8 i Y x hx (hY i).2 hi

theorem aggr_step' (hp : External p) (h1 : 1 ≤ t) (h8 : t ≤ 8) (i : Fin network.size)
    (Y : network.system.States) (x : Input) (hx : Announced network p t i x)
    (hY : ∀ k, Inv p t k (Y k) ∧ Post p k (Y k) ∧ (IsCore network k → Has p (Y k)))
    (hi : IsAggr i) : Has p (network.system.update i Y x) := by
  obtain ⟨l, hl, hk, hcore, hpass⟩ := aggr_link hp h1 h8 i hi
  obtain ⟨a, b, c⟩ := hY ⟨l.sender, hk⟩
  exact has_of_link (Y := Y) i (announced_nh hx) (hY i).2.1 hl hk hpass ⟨a, b, c hcore⟩

theorem edge_step' (hp : External p) (h1 : 1 ≤ t) (h8 : t ≤ 8) (i : Fin network.size)
    (Y : network.system.States) (x : Input) (hx : Announced network p t i x)
    (hY : ∀ k, Inv p t k (Y k) ∧ Post p k (Y k) ∧ (IsAggr k → Has p (Y k)))
    (hi : IsEdge network i) : Has p (network.system.update i Y x) := by
  obtain ⟨l, hl, hk, haggr, hpass⟩ := edge_link hp h1 h8 i hi
  obtain ⟨a, b, c⟩ := hY ⟨l.sender, hk⟩
  exact has_of_link (Y := Y) i (announced_nh hx) (hY i).2.1 hl hk hpass ⟨a, b, c haggr⟩

end FatTree.Paths.K4.Trial
