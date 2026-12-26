import experiments.fattree.runs.trial.Conds

/-!
# Where a router's candidate for the prefix comes from

A core outside `W` imports the WAN's announcement (`core_cand`); a router below imports what a
neighbor that selects a route sends it over a link open to the tenants (`edge_cand`). Both
conditions on routes are the solver's.
-/

namespace FatTree.Exits.K4.Sol

open LeanBatfish LeanBatfish.Model LeanBatfish.Smt LeanBatfish.Staged Std.WP

theorem someTenant_of {S : List Nat} (hS : ∀ t ∈ S, 1 ≤ t ∧ t ≤ 8) (hne : S ≠ []) {x : Route}
    (hx : Ten S x) : SomeTenant x := by
  obtain ⟨t, ht⟩ := List.exists_mem_of_ne_nil S hne
  have h18 := hS t ht
  have htl : t ∈ [1, 2, 3, 4, 5, 6, 7, 8] := by simp; omega
  have := hx t htl
  simp only [ht, decide_true] at this
  simp only [SomeTenant, List.any_eq_true]
  exact ⟨t, htl, this⟩

/-- The candidate of a core from the WAN, for a core whose session is described by `wanShape`
and whose WAN import is shown to deliver. -/
theorem core_cand_of {p : Prefix} {S : List Nat} {W : List (Fin network.size)} (hp : External p)
    (hS : ∀ t ∈ S, 1 ≤ t ∧ t ≤ 8) (hne : S ≠ []) (c : Fin network.size) (hc8 : 8 ≤ c.val)
    (hc11 : c.val ≤ 11) (hW : c ∉ W) {asn : Nat} {lip rip : Ip}
    (hshape : wanShape network.routers[c] asn lip rip = true)
    (hdel : ∀ s, WanSession s asn lip rip → ∀ x, Menu c.val rip x ∧ SomeTenant x →
      Triple (Bgp.importRoute snapshot.configs[c.val]! s x) True
        (fun o => ∃ z, o = some z ∧ z.nextHop = .ip rip) (fun _ => False))
    (Y : Fin network.size → RouterState) (x : Input) (hadm : Announced network p S W c x)
    (hconn : Q p c 0 (Y c)) :
    ∀ q cands, network.routers[c].bgp = some q →
      network.routers[c].bgpCandidates network.routers q (network.states Y) (Y c)
        (Rib.ofRoutes (Y c).main) x = .ok cands → ∃ y ∈ cands, y.network = p := by
  intro q cands _ hcands
  obtain ⟨a, ha, hap, e, he, hea⟩ := hadm.2.2 (cores_are_cores c hc8 hc11) hW
  obtain ⟨e', hfind⟩ : ∃ e', network.routers[c].externalPeers.find? (·.1 == a.1) = some e' := by
    apply Option.isSome_iff_exists.mp
    rw [Array.find?_isSome]
    exact ⟨e, he, by simp [hea]⟩
  have he'm := Array.mem_of_find?_eq_some hfind
  have he'a : e'.1 = a.1 := by simpa using Array.find?_some hfind
  obtain ⟨hrip, hs⟩ := wanSession_of hshape (ip := e'.1) (s := e'.2) he'm
  have hmn := menu_of_announced hp hadm ⟨c.val, by have := size_eq; omega⟩ a ha
    (by simp [InBlock, block, hap])
  rw [← he'a, hrip] at hmn
  obtain ⟨o, ho, z, rfl, hzn⟩ := of_triple_ok (hdel e'.2 hs a.2 ⟨hmn.1, someTenant_of hS hne hmn.2⟩)
  rw [← configAt_eq snapshot c.val, ← config_eq c] at ho
  obtain ⟨y, hy, hkey⟩ := (bgpCandidates_mem hcands).1 a ha e' hfind z ho (by
    unfold resolvedIn
    rw [hzn]
    have := hconn
    simp only [Q, if_pos] at this
    have h2 := this.2 e' he'm
    rw [hrip] at h2
    simp [h2])
  refine ⟨y, hy, ?_⟩
  have := congrArg Prod.fst hkey
  simp only [sourceKey] at this
  rw [this, (Reasoning.importRoute_network ho).1, hap]

/-- **The candidate of a core outside `W`.** -/
theorem core_cand {p : Prefix} {S : List Nat} {W : List (Fin network.size)} (hp : External p)
    (hS : ∀ t ∈ S, 1 ≤ t ∧ t ≤ 8) (hne : S ≠ []) (c : Fin network.size) (hc8 : 8 ≤ c.val)
    (hc11 : c.val ≤ 11) (hW : c ∉ W)
    (Y : Fin network.size → RouterState) (x : Input) (hadm : Announced network p S W c x)
    (hconn : Q p c 0 (Y c)) :
    ∀ q cands, network.routers[c].bgp = some q →
      network.routers[c].bgpCandidates network.routers q (network.states Y) (Y c)
        (Rib.ofRoutes (Y c).main) x = .ok cands → ∃ y ∈ cands, y.network = p := by
  by_cases h8 : c.val = 8
  · have hs := wan8; rw [← getElem_lit c h8] at hs
    exact core_cand_of hp hS hne c hc8 hc11 hW hs (by rw [h8]; exact fun s h => wan_delivers8 h)
      Y x hadm hconn
  by_cases h9 : c.val = 9
  · have hs := wan9; rw [← getElem_lit c h9] at hs
    exact core_cand_of hp hS hne c hc8 hc11 hW hs (by rw [h9]; exact fun s h => wan_delivers9 h)
      Y x hadm hconn
  by_cases h10 : c.val = 10
  · have hs := wan10; rw [← getElem_lit c h10] at hs
    exact core_cand_of hp hS hne c hc8 hc11 hW hs (by rw [h10]; exact fun s h => wan_delivers10 h)
      Y x hadm hconn
  have h11 : c.val = 11 := by omega
  have hs := wan11; rw [← getElem_lit c h11] at hs
  exact core_cand_of hp hS hne c hc8 hc11 hW hs (by rw [h11]; exact fun s h => wan_delivers11 h)
    Y x hadm hconn

/-- **The candidate of a router below a neighbor that selects a route.** -/
theorem edge_cand {p : Prefix} {S : List Nat} (v : Fin network.size) {l : BgpLink}
    (hl : l ∈ network.routers[v].bgpLinks) (hlt : l.sender < network.size)
    (hdown : tierOf v.val < tierOf l.sender) (hopen : ∀ t ∈ closed l.sender v.val, t ∉ S)
    (Y : Fin network.size → RouterState) (x : Input) (hY : ∀ w, Inv p S w (Y w))
    (hprem : Q p ⟨l.sender, hlt⟩ 1 (Y ⟨l.sender, hlt⟩)) (hconn : Q p v 0 (Y v)) :
    ∀ q cands, network.routers[v].bgp = some q →
      network.routers[v].bgpCandidates network.routers q (network.states Y) (Y v)
        (Rib.ofRoutes (Y v).main) x = .ok cands → ∃ y ∈ cands, y.network = p := by
  intro q cands _ hcands
  have hk : network.routers[l.sender]? = some network.routers[l.sender] :=
    Array.getElem?_eq_getElem hlt
  obtain ⟨xs, hxs⟩ := bgpCandidates_exports hcands hl hk
  have hst : network.states Y l.sender = Y ⟨l.sender, hlt⟩ := by simp [Network.states, hlt]
  have hxs0 := hxs
  rw [hst] at hxs
  have hprem' := hprem
  simp only [Q, if_neg (show (1 : Nat) ≠ 0 by decide)] at hprem'
  obtain ⟨b, hb, hbn, hact⟩ := hprem'
  have hbP : PS S l.sender b := (Every.ofKeepsP (hY ⟨l.sender, hlt⟩).1).2.2.1 b hb
    (show block p b.network = true by simp [block, hbn])
  have hkd : Kind.deliver ∈ kinds l.sender v.val := by simp [kinds, hdown]
  have hpre : Pre ⟨Kind.deliver, l.sender, v.val⟩ b := by
    refine ⟨hbP.1, fun t ht => ?_⟩
    have h1 : t ∈ [1, 2, 3, 4, 5, 6, 7, 8] := by
      simp only [closed] at ht; split at ht <;> (try split at ht) <;> simp at ht ⊢ <;> omega
    rw [hbP.2 t h1]
    simp [hopen t ht]
  obtain ⟨e, he, z, hz, hzn⟩ := through_of_triple (by exact link_post hl hkd hpre)
  rw [← sender_config hl hk] at he
  rw [← config_eq v] at hz
  have hem := exports_mem hxs (Option.eq_some_of_isSome (bgp_some ⟨l.sender, hlt⟩))
    ((shape_of v).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 l hl).2.2.1
    hb hact he
  obtain ⟨y, hy, hkey⟩ := (bgpCandidates_mem hcands).2 l hl _ hk xs hxs0 e hem z hz (by
    unfold resolvedIn
    rw [hzn]
    have := hconn
    simp only [Q, if_pos] at this
    simp [this.1 l hl])
  refine ⟨y, hy, ?_⟩
  have := congrArg Prod.fst hkey
  simp only [sourceKey] at this
  rw [this, (Reasoning.importRoute_network hz).1, (Reasoning.exportRoute_network he).1, hbn]

end FatTree.Exits.K4.Sol
