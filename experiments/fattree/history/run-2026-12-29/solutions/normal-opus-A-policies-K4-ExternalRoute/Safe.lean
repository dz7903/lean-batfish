import experiments.fattree.runs.trial.Live

/-!
# Safety of one update, from the transfer of routes over sessions

An update keeps every route for an external prefix `p` good (`GoodAt`) when every session
turns a good route of the sender into a good route of the receiver (`LinkGood`), and every
gateway turns what its WAN peer may announce into good routes (`WanGood`). Routes for `p` are
never originated: redistribution takes no BGP route, and the routers have no aggregates and
no configured announcements.
-/

namespace Company.Policies.K4.Trial

open LeanBatfish LeanBatfish.Model Company

/-- The session `l` of router `i` turns every route for `p` the sender may hold, exported and
imported, into a route `i` may hold. -/
def LinkGood (p : Prefix) (t s : Nat) (i : Fin network.size) (l : BgpLink) : Prop :=
  ∀ k : Fin network.size, l.sender = k.val → ∀ x, GoodAt t s k x → x.network = p → ∀ e,
    Bgp.exportRoute network.routers[k].config l.session.reverse x = .ok (some e) → ∀ z,
    Bgp.importRoute network.routers[i].config l.session e = .ok (some z) → GoodAt t s i z

/-- Router `g` turns every announcement of `p` its WAN peers may make into a route it may hold
(vacuous for routers without external peers). -/
def WanGood (p : Prefix) (t s : Nat) (g : Fin network.size) : Prop :=
  ∀ e ∈ network.routers[g].externalPeers, ∀ a : Ip × Route, a.1 = e.1 → a.2.network = p →
    (∃ network asPath communities med origin,
      a.2 = announcement a.1 network asPath communities med origin) → InOrder t s a.2 →
    ∀ z, Bgp.importRoute network.routers[g].config e.2 a.2 = .ok (some z) → GoodAt t s g z

/-- No configured announcements or aggregates, and no routes generated for a neighbor. -/
def originB (i : Fin network.size) : Bool :=
  let r := network.routers[i]
  r.announcements.isEmpty &&
    (match r.bgp with | some p => p.aggregates.isEmpty | none => true) &&
    r.bgpLinks.all (fun l => l.session.reverse.localEnd.peer.generatedRoutes.isEmpty)

def originCheck : Bool := (List.finRange network.size).all originB

theorem originCheck_ok : originCheck = true := by native_decide

theorem origin (i : Fin network.size) :
    network.routers[i].announcements = #[] ∧
    (∀ p, network.routers[i].bgp = some p → p.aggregates = #[]) ∧
    ∀ l ∈ network.routers[i].bgpLinks, l.session.reverse.localEnd.peer.generatedRoutes = #[] := by
  have h : originB i = true := by
    have := originCheck_ok
    simp only [originCheck, List.all_eq_true] at this
    exact this i (List.mem_finRange i)
  simp only [originB, Bool.and_eq_true, Array.isEmpty_iff, Array.all_eq_true'] at h
  obtain ⟨⟨ha, hg⟩, hl⟩ := h
  refine ⟨ha, fun p hp => ?_, hl⟩
  rw [hp] at hg
  simpa using hg

theorem safe_of_transfers {p : Prefix} (hp : External p) {t s : Nat}
    (hlinks : ∀ i, ∀ l ∈ network.routers[i].bgpLinks, LinkGood p t s i l)
    (hwan : ∀ g, WanGood p t s g)
    (i : Fin network.size) (Y : Fin network.size → RouterState) (x : Input)
    (hx : Announced network p t s i x) (hY : ∀ k, Inv p t s k (Y k)) :
    ∀ r, (r ∈ (network.system.update i Y x).bgp ∨ r ∈ (network.system.update i Y x).bgpBest ∨
      r ∈ (network.system.update i Y x).main) → r.network = p → GoodAt t s i r := by
  have hok : ∀ a ∈ x, a.2.nextHopIp?.isSome = true := by
    intro a ha
    obtain ⟨_, _, _, _, _, h⟩ := hx.1 a ha
    rw [h]; exact (announcement_ok ..).1
  obtain ⟨st, hst, heq⟩ := update_ok network stepCheck_ok i Y x hok
  rw [heq]
  intro r hr hrp
  have sh := shape i
  have hr' : r ∈ st.bgp ∨ r ∈ st.bgpBest := by
    rcases hr with h | h | h
    · exact Or.inl h
    · exact Or.inr h
    · exact Or.inr (main_bgp hp hst h hrp)
  obtain ⟨_, _, _, _, _, _, hbgp, _⟩ := step_parts hst
  obtain ⟨p0, hp0, _⟩ := sh.bgp
  obtain ⟨cands, hc, hres⟩ := Router.bgpStep_cands hp0 hbgp
  have hrc : r ∈ cands := by
    apply mem_selectBgp (st := Bgp.ribSettings p0)
      (main := Rib.ofRoutes (network.states Y network.routers[i].index).main)
      (old := (network.states Y network.routers[i].index).bgp)
    rw [← hres]; exact hr'
  have hold : network.states Y network.routers[i].index = Y i := by
    rw [sh.index, states_eq]
  rcases bgpCandidates_from hc hrc with
    ⟨pol, mech, y, hy, hred⟩ | ⟨a, ha, _⟩ | ⟨l, hl, k', hk', xs, hxs, y, hy, himp⟩ |
    ⟨a, ha, e, hfind, himp⟩ | ⟨ys, hagg, hys⟩
  · -- Redistribution takes no BGP route, and routes for `p` in the main RIB are BGP routes.
    rw [hold] at hy
    have hyn : y.network = p := (Reasoning.redistribute_network hred).symm.trans hrp
    have hgy := (hY i).2 y (Or.inr (Or.inr hy)) hyn
    have hbgp : y.isBgpRoute = true := hgy.1.2.2.2.2.2.2.2
    rw [redistribute_bgpRoute hbgp] at hred
    cases hred
  · rw [(origin i).1] at ha; simp at ha
  · -- Received from a neighbor: the export of one of its routes for `p`.
    have hlt := ((shape i).links l hl).2
    have hk'' : k' = network.routers[(⟨l.sender, hlt⟩ : Fin network.size)] := by
      have : network.routers[l.sender]? = some network.routers[(⟨l.sender, hlt⟩ : Fin network.size)] := by
        simp [hlt]
      rw [this] at hk'; exact (Option.some.inj hk').symm
    subst hk''
    have hyn : y.network = p := (Reasoning.importRoute_network himp).1.symm.trans hrp
    rw [states_eq Y ⟨l.sender, hlt⟩] at hxs
    obtain ⟨y0, hy0, hin, hexp⟩ := exports_inBlock (block := (· == p))
      (U := (Y ⟨l.sender, hlt⟩).bgpBest ++ (Y ⟨l.sender, hlt⟩).main) hxs
      (fun z hz _ => Array.mem_append_left _ hz) (fun z hz _ => Array.mem_append_right _ hz)
      ((shape i).links l hl).1
      (fun g hg => by rw [(origin i).2.2 l hl] at hg; simp at hg) hy (by simp [hyn])
    have hy0n : y0.network = p := by simpa using hin
    have hg0 : GoodAt t s ⟨l.sender, hlt⟩ y0 := by
      rcases Array.mem_append.mp hy0 with h | h
      · exact (hY _).2 y0 (Or.inr (Or.inl h)) hy0n
      · exact (hY _).2 y0 (Or.inr (Or.inr h)) hy0n
    rcases hexp with hexp | ⟨hnb, _⟩
    · exact hlinks i l hl ⟨l.sender, hlt⟩ rfl y0 hg0 hy0n y hexp r himp
    · rw [hg0.1.2.2.2.2.2.2.2] at hnb; cases hnb
  · -- From a peer outside the network.
    have hemem := Array.mem_of_find?_eq_some hfind
    have hee : e.1 = a.1 := by
      have := Array.find?_some hfind
      simpa using this
    have han : a.2.network = p := (Reasoning.importRoute_network himp).1.symm.trans hrp
    exact hwan i e hemem a hee.symm han (hx.1 a ha) (hx.2.1 a ha han) r himp
  · obtain ⟨b, hb, _⟩ := Reasoning.aggregateRoutes_network hagg r hys
    rw [(origin i).2.1 p0 hp0] at hb; simp at hb

end Company.Policies.K4.Trial
